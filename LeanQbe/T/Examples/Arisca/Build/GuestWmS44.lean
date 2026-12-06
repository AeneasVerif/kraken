/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S44 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS44

open LeanQbe.T.Wasm

@[expose] def wf_302_s0 : List WInstr := [.i32_const 0#32, .local_get 0, .i32_const 1050736#32,
  .local_get 0, .i32_const 1050736#32, .relop .i32 .gt_u, .select, .i32_const 15#32,
  .binop .i32 .add, .i32_const 4294967280#32, .binop .i32 .and, .i32_const 8#32,
  .binop .i32 .or, .local_tee 0, .store .i32 .w32 ⟨1728, 2⟩, .i32_const 0#32, .local_get 0,
  .store .i32 .w32 ⟨1732, 2⟩, .memory_size, .local_set 0, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2072, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2064, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2056, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2048, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2040, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2032, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2024, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2016, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2008, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2000, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1992, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1984, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1976, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1968, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1960, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1952, 3⟩, .i32_const 0#32, .local_get 0, .i32_const 16#32,
  .binop .i32 .shl, .store .i32 .w32 ⟨2152, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .store .i32 .w32 ⟨1940, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2136, 3⟩,
  .i32_const 0#32]

@[expose] def wf_302_s1 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨2128, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2120, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2112, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2104, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2096, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2088, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2080, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1928, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1920, 2⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1912, 2⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1904, 2⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1896, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1888, 2⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1880, 2⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1872, 2⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1864, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1856, 2⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1848, 2⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1840, 2⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1832, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1824, 2⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1816, 2⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1808, 2⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1800, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1792, 2⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1784, 2⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1776, 2⟩]

@[expose] def wf_302_s2 : List WInstr := [.i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1768, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1760, 2⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1752, 2⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1744, 2⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1736, 2⟩, .i32_const 0#32, .i32_const 0#32, .store .i32 .w32 ⟨1936, 2⟩]

@[expose] def wf_302_s3 : List WInstr :=
  wf_302_s0 ++ wf_302_s1 ++ wf_302_s2

@[expose] def wf_302 : WFunc where
  name := "wasm_fn_301"
  typeIdx := 8
  locals := []
  body := wf_302_s3

@[expose] def wf_303_s0 : List WInstr := [.local_get 0, .br_if 0, .local_get 1, .call 294,
  .return_]

@[expose] def wf_303_s1 : List WInstr := [.local_get 1, .br_if 0, .local_get 0, .call 295,
  .i32_const 0#32, .return_]

@[expose] def wf_303_s2 : List WInstr := [.local_get 0, .i32_const 7#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 1, .call 294, .return_]

@[expose] def wf_303_s3 : List WInstr := [.local_get 0, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 2, .i32_const 0#32, .load .i32 .w32 false ⟨1732, 2⟩,
  .relop .i32 .lt_u, .br_if 0, .local_get 2, .i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩,
  .relop .i32 .lt_u, .br_if 1]

@[expose] def wf_303_s4 : List WInstr := [.block (.empty) (wf_303_s3), .local_get 0,
  .local_get 2, .local_get 1, .call 298, .return_]

@[expose] def wf_303_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 0,
  .local_get 3, .local_get 1, .call 299, .return_]

@[expose] def wf_303_s6 : List WInstr := [.local_get 1, .i32_const 2147418113#32,
  .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_303_s2), .block (.empty) (wf_303_s4),
  .block (.empty) (wf_303_s5), .local_get 0, .local_get 2, .local_get 3, .local_get 1,
  .call 301, .return_]

@[expose] def wf_303_s7 : List WInstr := [.block (.empty) (wf_303_s0),
  .block (.empty) (wf_303_s1), .block (.empty) (wf_303_s6), .unreachable]

@[expose] def wf_303 : WFunc where
  name := "wasm_fn_302"
  typeIdx := 6
  locals := [.i32, .i32]
  body := wf_303_s7

@[expose] def wf_304_s0 : List WInstr := [.i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩,
  .local_tee 1, .br_if 0, .i32_const 0#32, .call 302, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .local_set 1]

@[expose] def wf_304_s1 : List WInstr := [.local_get 0, .i32_const 1876#32, .binop .i32 .add,
  .local_get 0, .i32_const 2080#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 0,
  .br_if 0]

@[expose] def wf_304_s2 : List WInstr := [
  .block (.empty) [.local_get 0, .br_table [0, 1, 3, 2] 3], .block (.empty) (wf_304_s0),
  .i32_const 0#32, .local_get 1, .store .i32 .w32 ⟨1736, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i32 .w32 false ⟨1732, 2⟩, .store .i32 .w32 ⟨1740, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i32 .w32 false ⟨1940, 2⟩, .store .i32 .w32 ⟨1744, 2⟩, .i32_const 4294967168#32,
  .local_set 0, .loop (.empty) (wf_304_s1), .i32_const 0#32, .i32_const 0#32,
  .load .i32 .w32 false ⟨2080, 2⟩, .store .i32 .w32 ⟨1876, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2084, 2⟩, .store .i64 .w64 ⟨1880, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2092, 2⟩, .store .i64 .w64 ⟨1888, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2100, 2⟩, .store .i64 .w64 ⟨1896, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2108, 2⟩, .store .i64 .w64 ⟨1904, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2116, 2⟩, .store .i64 .w64 ⟨1912, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2124, 2⟩, .store .i64 .w64 ⟨1920, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i64 .w64 false ⟨2132, 2⟩, .store .i64 .w64 ⟨1928, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i32 .w32 false ⟨2140, 2⟩, .store .i32 .w32 ⟨1936, 2⟩, .i32_const 0#32, .local_get 1,
  .store .i32 .w32 ⟨1732, 2⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2072, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2064, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2056, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2048, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2040, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2032, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2024, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2016, 3⟩, .i32_const 0#32]

@[expose] def wf_304_s3 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨2008, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2000, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1992, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1984, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1976, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1968, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1960, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1952, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2136, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2128, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2120, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2112, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2104, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2096, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2088, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2080, 3⟩, .i32_const 0#32, .i32_const 0#32, .store .i32 .w32 ⟨1940, 2⟩,
  .return_]

@[expose] def wf_304_s4 : List WInstr :=
  wf_304_s2 ++ wf_304_s3

@[expose] def wf_304_s5 : List WInstr := [.block (.empty) (wf_304_s4), .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2072, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2064, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2056, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2048, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2040, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2032, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2024, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2016, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2008, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2000, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1992, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1984, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨1976, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨1968, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1960, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨1952, 3⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i32 .w32 false ⟨1732, 2⟩, .store .i32 .w32 ⟨1728, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .store .i32 .w32 ⟨1940, 2⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2136, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2128, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2120, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2112, 3⟩, .i32_const 0#32, .i64_const 0#64,
  .store .i64 .w64 ⟨2104, 3⟩, .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2096, 3⟩,
  .i32_const 0#32, .i64_const 0#64, .store .i64 .w64 ⟨2088, 3⟩, .i32_const 0#32,
  .i64_const 0#64, .store .i64 .w64 ⟨2080, 3⟩]

@[expose] def wf_304_s6 : List WInstr := [.return_]

@[expose] def wf_304_s7 : List WInstr :=
  wf_304_s5 ++ wf_304_s6

@[expose] def wf_304_s8 : List WInstr := [.block (.empty) (wf_304_s7), .i32_const 0#32,
  .load .i32 .w32 false ⟨2144, 2⟩, .local_tee 0, .i32_const 0#32,
  .load .i32 .w32 false ⟨2148, 2⟩, .local_tee 1, .local_get 0, .local_get 1, .relop .i32 .gt_u,
  .select, .call 302, .return_]

@[expose] def wf_304_s9 : List WInstr := [.local_get 0, .i32_const 2080#32, .binop .i32 .add,
  .local_get 0, .i32_const 1876#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 0,
  .br_if 0]

@[expose] def wf_304_s10 : List WInstr := [.block (.empty) (wf_304_s8), .i32_const 0#32,
  .i32_const 0#32, .load .i32 .w32 false ⟨1736, 2⟩, .store .i32 .w32 ⟨1728, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i32 .w32 false ⟨1740, 2⟩, .store .i32 .w32 ⟨1732, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i32 .w32 false ⟨1744, 2⟩, .store .i32 .w32 ⟨1940, 2⟩,
  .i32_const 4294967168#32, .local_set 0, .loop (.empty) (wf_304_s9), .i32_const 0#32,
  .i32_const 0#32, .load .i32 .w32 false ⟨1876, 2⟩, .store .i32 .w32 ⟨2080, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1880, 2⟩, .store .i64 .w64 ⟨2084, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1888, 2⟩, .store .i64 .w64 ⟨2092, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1896, 2⟩, .store .i64 .w64 ⟨2100, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1904, 2⟩, .store .i64 .w64 ⟨2108, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1912, 2⟩, .store .i64 .w64 ⟨2116, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1920, 2⟩, .store .i64 .w64 ⟨2124, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i64 .w64 false ⟨1928, 2⟩, .store .i64 .w64 ⟨2132, 2⟩, .i32_const 0#32,
  .i32_const 0#32, .load .i32 .w32 false ⟨1936, 2⟩, .store .i32 .w32 ⟨2140, 2⟩]

@[expose] def wf_304 : WFunc where
  name := "wasm_fn_303"
  typeIdx := 8
  locals := [.i32]
  body := wf_304_s10

@[expose] def wf_305_s0 : List WInstr := [.i32_const 1016#32, .load .i32 .w32 false ⟨0, 2⟩,
  .br_if 0, .call 0]

@[expose] def wf_305_s1 : List WInstr := [.block (.empty) (wf_305_s0), .i32_const 1020#32,
  .i32_const 1050736#32, .store .i32 .w32 ⟨0, 2⟩, .i32_const 1050736#32, .i32_const 15#32,
  .binop .i32 .add, .i32_const 4294967280#32, .binop .i32 .and]

@[expose] def wf_305 : WFunc where
  name := "arisca_wasm_heap_base"
  typeIdx := 14
  locals := []
  body := wf_305_s1

@[expose] def wf_306_s0 : List WInstr := [.i32_const 1016#32, .load .i32 .w32 false ⟨0, 2⟩,
  .br_if 0, .call 0]

@[expose] def wf_306_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 0⟩,
  .local_tee 7, .i32_const 1414090049#32, .relop .i32 .eq, .br_if 0, .local_get 7,
  .i32_const 826755393#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 809978177#32,
  .relop .i32 .ne, .br_if 2, .local_get 6, .i32_const 28#32, .relop .i32 .lt_u, .br_if 2,
  .local_get 0, .load .i32 .w32 false ⟨4, 0⟩, .local_tee 8, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 2, .local_get 5, .local_get 0, .load .i32 .w32 false ⟨20, 0⟩, .local_tee 6,
  .relop .i32 .lt_u, .br_if 2, .local_get 5, .local_get 0, .load .i32 .w32 false ⟨24, 0⟩,
  .local_tee 7, .relop .i32 .lt_u, .br_if 2, .local_get 0, .load .i32 .w32 false ⟨8, 0⟩,
  .local_tee 9, .extend_i32_u, .local_tee 10, .local_get 0, .load .i32 .w32 false ⟨12, 0⟩,
  .local_tee 11, .extend_i32_u, .local_tee 12, .binop .i64 .add, .i64_const 3#64,
  .binop .i64 .shl, .i64_const 8#64, .binop .i64 .add, .local_tee 13, .local_get 5,
  .local_get 6, .binop .i32 .sub, .extend_i32_u, .relop .i64 .gt_u, .br_if 2, .local_get 0,
  .load .i32 .w32 false ⟨16, 0⟩, .local_tee 14, .extend_i32_u, .i64_const 2#64,
  .binop .i64 .shl, .local_tee 15, .local_get 5, .local_get 7, .binop .i32 .sub, .extend_i32_u,
  .relop .i64 .gt_u, .br_if 2, .local_get 7, .local_get 15, .wrap_i64, .binop .i32 .add,
  .local_tee 5, .local_get 6, .local_get 13, .wrap_i64, .binop .i32 .add]

@[expose] def wf_306_s2 : List WInstr := [.local_tee 16, .local_get 0, .i32_const 28#32,
  .binop .i32 .add, .local_tee 0, .local_get 1, .local_get 0, .local_get 1, .relop .i32 .gt_u,
  .select, .local_tee 0, .local_get 16, .local_get 0, .relop .i32 .gt_u, .select, .local_tee 0,
  .local_get 5, .local_get 0, .relop .i32 .gt_u, .select, .local_set 17, .local_get 9,
  .i32_const 3#32, .binop .i32 .shl, .local_get 6, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_306_s3 : List WInstr :=
  wf_306_s1 ++ wf_306_s2

@[expose] def wf_306_s4 : List WInstr := [.local_get 7, .i32_const 1414090049#32,
  .relop .i32 .ne, .br_if 0, .local_get 14, .i32_const 128#32, .relop .i32 .gt_u, .br_if 2,
  .local_get 14, .i32_const 1#32, .binop .i32 .shl, .local_set 14]

@[expose] def wf_306_s5 : List WInstr := [.block (.empty) (wf_306_s3), .local_get 0,
  .load .i32 .w32 false ⟨12, 0⟩, .local_set 14, .local_get 0, .load .i32 .w32 false ⟨8, 0⟩,
  .local_set 11, .local_get 0, .load .i32 .w32 false ⟨4, 0⟩, .local_set 9,
  .block (.empty) (wf_306_s4), .local_get 11, .extend_i32_u, .local_tee 12, .i64_const 3#64,
  .binop .i64 .shl, .local_tee 10, .local_get 14, .extend_i32_u, .i64_const 2#64,
  .binop .i64 .shl, .binop .i64 .add, .i64_const 16#64, .binop .i64 .add, .local_tee 13,
  .local_get 6, .extend_i32_u, .relop .i64 .gt_u, .br_if 1, .local_get 0, .local_get 13,
  .wrap_i64, .binop .i32 .add, .local_tee 5, .local_get 1, .local_get 5, .local_get 1,
  .relop .i32 .gt_u, .select, .local_set 17, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .local_tee 5, .local_get 10, .wrap_i64, .binop .i32 .add, .local_set 7, .local_get 9,
  .extend_i32_u, .local_set 10, .i32_const 2#32, .local_set 8]

@[expose] def wf_306_s6 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 0⟩,
  .local_tee 0, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .relop .i32 .lt_u, .br_if 0,
  .i32_const 0#32, .local_set 16, .br 3]

@[expose] def wf_306_s7 : List WInstr := [.local_get 0, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_306_s8 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_306_s9 : List WInstr := [.block (.empty) (wf_306_s7),
  .block (.empty) (wf_306_s8), .local_get 4, .i32_const 2#32, .binop .i32 .shr_u, .local_set 0]

@[expose] def wf_306_s10 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨80, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 4, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32, .binop .i32 .add,
  .local_set 16, .block (.empty) (wf_306_s9), .local_get 19, .local_get 0, .local_get 16,
  .local_get 0, .local_get 16, .relop .i32 .gt_u, .select, .call 307, .local_get 3,
  .load .i32 .w32 false ⟨76, 2⟩, .local_set 0]

@[expose] def wf_306_s11 : List WInstr := [.i32_const 0#32, .local_set 9,
  .block (.empty) (wf_306_s6), .i32_const 0#32, .local_set 16, .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 0⟩, .local_tee 4, .i32_const 1#32,
  .binop .i32 .shr_u, .local_get 6, .relop .i32 .ge_u, .br_if 2, .local_get 0, .local_get 4,
  .local_get 0, .local_get 4, .relop .i32 .lt_u, .select, .extend_i32_u, .i64_const 32#64,
  .binop .i64 .shl, .local_get 0, .local_get 4, .local_get 0, .local_get 4, .relop .i32 .gt_u,
  .select, .extend_i32_u, .binop .i64 .or, .local_set 12, .block (.empty) (wf_306_s10),
  .local_get 0, .local_get 12, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨76, 2⟩, .i32_const 8#32, .binop .i32 .add, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_set 5, .local_get 6, .i32_const 1#32,
  .binop .i32 .add, .local_set 6, .local_get 11, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 11, .br_if 0]

@[expose] def wf_306_s12 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 19,
  .local_get 11, .call 307, .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .loop (.empty) (wf_306_s11)]

@[expose] def wf_306_s13 : List WInstr := [.local_get 14, .local_get 3,
  .load .i32 .w32 false ⟨92, 2⟩, .local_get 3, .load .i32 .w32 false ⟨84, 2⟩, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .local_get 18,
  .local_get 14, .call 308, .br 1]

@[expose] def wf_306_s14 : List WInstr := [.block (.empty) (wf_306_s13), .local_get 14,
  .eqz .i32, .br_if 1]

@[expose] def wf_306_s15 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 0⟩,
  .local_tee 4, .local_get 5, .relop .i32 .le_u, .br_if 0, .i32_const 0#32, .local_set 9,
  .i32_const 0#32, .local_set 16, .br 3]

@[expose] def wf_306_s16 : List WInstr := [.local_get 0, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_306_s17 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .shr_u, .local_get 16, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_306_s18 : List WInstr := [.block (.empty) (wf_306_s16),
  .block (.empty) (wf_306_s17), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 0]

@[expose] def wf_306_s19 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨88, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨92, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 6, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 16, .i32_const 1#32, .binop .i32 .add,
  .local_set 9, .block (.empty) (wf_306_s18), .local_get 18, .local_get 0, .local_get 9,
  .local_get 0, .local_get 9, .relop .i32 .gt_u, .select, .call 308, .local_get 3,
  .load .i32 .w32 false ⟨88, 2⟩, .local_set 0]

@[expose] def wf_306_s20 : List WInstr := [.block (.empty) (wf_306_s15),
  .block (.empty) (wf_306_s19), .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 0, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 14,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_306_s21 : List WInstr := [.block (.empty) (wf_306_s14), .local_get 10,
  .wrap_i64, .i32_const 1#32, .binop .i32 .shl, .i32_const 1#32, .binop .i32 .or, .local_set 5,
  .loop (.empty) (wf_306_s20)]

@[expose] def wf_306_s22 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .local_get 3,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 0, .local_get 0,
  .i32_const 16#32, .binop .i32 .shl, .local_tee 6, .local_get 1, .relop .i32 .lt_u, .br_if 0,
  .local_get 5, .local_get 4, .binop .i32 .sub, .local_tee 0, .local_get 2, .relop .i32 .gt_u,
  .br_if 0, .local_get 0, .local_get 6, .local_get 1, .binop .i32 .sub, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩,
  .store .i32 .w32 ⟨1732, 2⟩, .local_get 1, .local_get 4, .local_get 0, .call 296, .drop,
  .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .binop .i32 .sub, .local_set 9]

@[expose] def wf_306_s23 : List WInstr := [.block (.empty) (wf_306_s12),
  .block (.empty) (wf_306_s21), .i32_const 0#32, .local_set 9, .i32_const 0#32, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .i32_const 15#32, .binop .i32 .add, .i32_const 4294967280#32,
  .binop .i32 .and, .store .i32 .w32 ⟨2144, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w8 ⟨60, 0⟩, .local_get 3, .i64_const 10000#64, .store .i64 .w64 ⟨40, 3⟩,
  .i32_const 1#32, .local_set 16, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 3, .i64_const 8589934593000000#64, .store .i64 .w64 ⟨48, 3⟩, .local_get 3,
  .local_get 8, .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 3, .i32_const 68#32,
  .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add, .call 282, .memory_size,
  .local_set 0, .block (.empty) (wf_306_s22), .local_get 3, .i32_const 4#32, .binop .i32 .or,
  .call 309, .drop]

@[expose] def wf_306_s24 : List WInstr := [.memory_size, .i32_const 16#32, .binop .i32 .shl,
  .local_tee 5, .local_get 0, .relop .i32 .lt_u, .br_if 0, .local_get 5, .local_get 0,
  .binop .i32 .sub, .local_tee 6, .i32_const 16#32, .relop .i32 .lt_u, .br_if 0, .local_get 5,
  .local_get 1, .relop .i32 .lt_u, .br_if 0, .local_get 2, .local_get 5, .local_get 1,
  .binop .i32 .sub, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_306_s5), .local_get 10,
  .local_get 12, .binop .i64 .add, .local_tee 10, .i64_const 1073741808#64, .relop .i64 .gt_u,
  .br_if 0, .i32_const 0#32, .local_get 17, .store .i32 .w32 ⟨2148, 2⟩, .local_get 17,
  .call 302, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨88, 2⟩, .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨72, 2⟩, .local_get 3, .local_get 9, .store .i32 .w32 ⟨68, 2⟩, .local_get 3,
  .i32_const 84#32, .binop .i32 .add, .local_set 18, .local_get 3, .i32_const 68#32,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .local_set 19,
  .block (.empty) (wf_306_s23), .local_get 18, .call 309, .drop, .local_get 19, .call 309,
  .drop, .i32_const 0#32, .local_set 4, .local_get 16, .eqz .i32, .br_if 0, .local_get 9,
  .local_get 1, .binop .i32 .add, .local_tee 0, .local_get 17, .local_get 0, .local_get 17,
  .relop .i32 .gt_u, .select]

@[expose] def wf_306_s25 : List WInstr := [.call 302, .local_get 9, .local_set 4]

@[expose] def wf_306_s26 : List WInstr :=
  wf_306_s24 ++ wf_306_s25

@[expose] def wf_306_s27 : List WInstr := [.block (.empty) (wf_306_s0), .i32_const 1020#32,
  .i32_const 1050736#32, .store .i32 .w32 ⟨0, 2⟩, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 96#32, .binop .i32 .sub, .local_tee 3, .local_set 21,
  .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4,
  .block (.empty) (wf_306_s26), .local_get 3, .i32_const 96#32, .binop .i32 .add, .local_set 21,
  .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 4]

@[expose] def wf_306 : WFunc where
  name := "arisca_wasm_solve_aig"
  typeIdx := 7
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i64, .i64, .i32, .i64, .i32,
    .i32, .i32, .i32, .i32, .i32]
  body := wf_306_s27

@[expose] def wf_307_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .local_get 2, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_307_s1 : List WInstr := [.block (.empty) (wf_307_s0), .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .local_get 2, .store .i32 .w32 ⟨2080, 2⟩]

@[expose] def wf_307_s2 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 2, .block (.empty) (wf_307_s1), .local_get 2,
  .eqz .i32, .br_if 0, .local_get 2, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_307_s3 : List WInstr := [.local_get 2, .br_if 0, .block (.empty) (wf_307_s2),
  .local_get 1, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .call 293, .br 2]

@[expose] def wf_307_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_307_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 1,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .local_tee 1, .local_get 3,
  .relop .i32 .lt_u, .br_if 1, .local_get 4, .i32_const 4#32, .binop .i32 .shr_u,
  .i32_const 15#32, .binop .i32 .and, .local_set 4, .local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_307_s3), .local_get 3, .br_if 1, .local_get 1,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 3,
  .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 2, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 2080#32, .binop .i32 .add,
  .local_set 3, .block (.empty) (wf_307_s4), .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_307_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 8#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 1, .i32_const 0#32, .load .i32 .w32 false ⟨1732, 2⟩,
  .local_tee 3, .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_307_s5),
  .local_get 1, .local_get 4, .call 293]

@[expose] def wf_307_s7 : List WInstr := [.local_get 1, .br_if 0, .block (.empty) (wf_307_s6),
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .return_]

@[expose] def wf_307_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .block (.empty) (wf_307_s7), .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .local_get 0, .local_get 2, .local_get 1, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 4, .call 303, .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .local_get 4, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1,
  .local_get 3, .local_get 2, .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_307 : WFunc where
  name := "wasm_fn_306"
  typeIdx := 4
  locals := [.i32, .i32, .i32]
  body := wf_307_s8

@[expose] def wf_308_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .local_get 2, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_308_s1 : List WInstr := [.block (.empty) (wf_308_s0), .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .local_get 2, .store .i32 .w32 ⟨2080, 2⟩]

@[expose] def wf_308_s2 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 2, .block (.empty) (wf_308_s1), .local_get 2,
  .eqz .i32, .br_if 0, .local_get 2, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_308_s3 : List WInstr := [.local_get 2, .br_if 0, .block (.empty) (wf_308_s2),
  .local_get 1, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .call 293, .br 2]

@[expose] def wf_308_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_308_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 1,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .local_tee 1, .local_get 3,
  .relop .i32 .lt_u, .br_if 1, .local_get 4, .i32_const 4#32, .binop .i32 .shr_u,
  .i32_const 15#32, .binop .i32 .and, .local_set 4, .local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_308_s3), .local_get 3, .br_if 1, .local_get 1,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 3,
  .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 2, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 2080#32, .binop .i32 .add,
  .local_set 3, .block (.empty) (wf_308_s4), .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_308_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 8#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 1, .i32_const 0#32, .load .i32 .w32 false ⟨1732, 2⟩,
  .local_tee 3, .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_308_s5),
  .local_get 1, .local_get 4, .call 293]

@[expose] def wf_308_s7 : List WInstr := [.local_get 1, .br_if 0, .block (.empty) (wf_308_s6),
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .return_]

@[expose] def wf_308_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .block (.empty) (wf_308_s7), .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .local_get 0, .local_get 2, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 4, .call 303, .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .local_get 4, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1,
  .local_get 3, .local_get 2, .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_308 : WFunc where
  name := "wasm_fn_307"
  typeIdx := 4
  locals := [.i32, .i32, .i32]
  body := wf_308_s8

@[expose] def wf_309_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_309_s1 : List WInstr := [.block (.empty) (wf_309_s0), .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .local_get 1, .store .i32 .w32 ⟨2080, 2⟩]

@[expose] def wf_309_s2 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 1, .block (.empty) (wf_309_s1), .local_get 1,
  .eqz .i32, .br_if 0, .local_get 1, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_309_s3 : List WInstr := [.local_get 1, .br_if 0, .block (.empty) (wf_309_s2),
  .local_get 2, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 1, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .call 293, .local_get 0, .return_]

@[expose] def wf_309_s4 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_309_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .local_tee 2, .local_get 3,
  .relop .i32 .lt_u, .br_if 1, .local_get 4, .i32_const 4#32, .binop .i32 .shr_u,
  .i32_const 15#32, .binop .i32 .and, .local_set 4, .local_get 1, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_309_s3), .local_get 3, .br_if 1, .local_get 2,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 3,
  .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 2,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 2080#32, .binop .i32 .add,
  .local_set 3, .block (.empty) (wf_309_s4), .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .return_]

@[expose] def wf_309_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .i32_const 8#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 1, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 2, .i32_const 0#32,
  .load .i32 .w32 false ⟨1732, 2⟩, .local_tee 3, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ge_u, .br_if 0,
  .block (.empty) (wf_309_s5), .local_get 2, .local_get 4, .call 293]

@[expose] def wf_309_s7 : List WInstr := [.block (.empty) (wf_309_s6), .local_get 0]

@[expose] def wf_309 : WFunc where
  name := "wasm_fn_308"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32]
  body := wf_309_s7

@[expose] def funcsS44 : List WFunc := [wf_302, wf_303, wf_304, wf_305, wf_306, wf_307, wf_308,
  wf_309]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS44
