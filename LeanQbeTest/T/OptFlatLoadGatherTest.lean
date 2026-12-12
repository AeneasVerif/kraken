/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.OptFlatLoadGather
import LeanQbe.T.OptFlatLoadGatherLemmas
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.FastInterp.LoadGatherPass
import LeanQbe.T.MainFlat
import LeanQbe.T.FlatDirect
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.OptFlatLoadGather
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.FlatDirect
meta import LeanQbe.T.Examples.Bitblast.Src.Full

/-!
# Unit & Corpus Tests for `OptFlatLoadGather` (`OptFlatLoadGatherTest`)

Verifies little-endian multi-byte load-gather coalescing (`loadGatherFlat` / `loadGatherFlatFn`)
and its `TFlatPass` preservation proof (`loadGatherFlat_tflatPass`):
- Positive tests: 2-byte (`loaduh`), 4-byte (`loadw`) via `or` (right/left associated) and `add`
  trees, `zext` to `i64`, `extub`-style masks/copies, 8-byte (`loadl`), and base offset `p+k`.
- Negative tests: intervening `.store`, intervening `.call`, non-contiguous offsets, big-endian
  shift order, and cross-block `.jnz` all block coalescing.
- C0 wire parser check on `bitblastModule` (`bv_read_u32`, `bv_validate_node`) and axiom audit.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.OptFlatLoadGatherTest

open LeanQbe.T
open LeanQbe.T.OptFlatLoadGather

mutual
private def countLoadsT : {rs : List Ty} → Ty → TFlat rs → Nat
  | _, target, .let_ _ k => countLoadsT target k
  | _, target, .load t _ k => (if t == target then 1 else 0) + countLoadsT target k
  | _, target, .store _ _ k => countLoadsT target k
  | _, target, .call _ _ _ k _ => countLoadsT target k
  | _, target, .jnz _ t e => countLoadsT target t + countLoadsT target e
  | _, _, .jump _ _ => 0
  | _, _, .ret _ => 0
  | _, _, .exit _ _ => 0
  | _, _, .hlt => 0
  | _, target, .group bs k => countLoadsB target bs + countLoadsT target k
  | _, target, .roAddr _ k | _, target, .fnAddr _ k | _, target, .callTable _ _ _ _ k
  | _, target, .callInd _ _ _ k => countLoadsT target k
  | _, target, .stackalloc _ _ _ body k => countLoadsT target body + countLoadsT target k

private def countLoadsB : {rs : List Ty} → {sig : List (List Ty)} → Ty → TBlocks rs sig → Nat
  | _, _, _, .nil => 0
  | _, _, target, .cons b bs => countLoadsT target b + countLoadsB target bs
end

private def countLoadsFn (target : Ty) (f : TFlatFn) : Nat :=
  countLoadsT target f.body

/-- Positive 2-byte LE gather: `b0 | (b1 << 8)` -> `loaduh` (`.bits 16`). -/
private def posGather2OrFn : TFlatFn :=
  { name := "pos_gather2_or"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 2, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 1, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Positive 4-byte LE gather with right-associated `or` tree -> `loadw` (`.bits 32`). -/
private def posGather4OrRightFn : TFlatFn :=
  { name := "pos_gather4_or_right"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 3#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 5, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 8, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Positive 4-byte LE gather with left-associated `add` tree (`+`) -> `loadw` (`.bits 32`). -/
private def posGather4AddLeftFn : TFlatFn :=
  { name := "pos_gather4_add_left"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 3#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.add i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.add i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 7, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.add i32, (.var 2, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Positive 4-byte LE gather assembled in `i64` with `0xff` mask and non-zero offset `p + 4`
(`bv_read_u32` idiom) -> `load (.bits 32)` + `zext 32 64`. -/
private def posGather4Zext64OffsetFn : TFlatFn :=
  { name := "pos_gather4_zext64_offset"
    as := [i64]
    rs := [i64]
    body :=
      .let_ ⟨.add i64, (.var 0, .imm 4#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 2, .imm 5#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 6, .imm 7#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 64, (.var 6, ())⟩ <|
      .let_ ⟨.and i64, (.var 0, .imm 255#64, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 6, ())⟩ <|
      .let_ ⟨.copy i64, (.var 0, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 8#64, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 7, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 16#64, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 7, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 24#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 7, .var 4, ())⟩ <|
      .let_ ⟨.add i64, (.var 0, .var 3, ())⟩ <|
      .let_ ⟨.or i64, (.var 0, .var 2, ())⟩ <|
      .ret (.var 0, ()) }

/-- Positive 8-byte LE gather across `p + 8 .. p + 15` -> `loadl` (`.bits 64`). -/
private def posGather8Fn : TFlatFn :=
  { name := "pos_gather8"
    as := [i64]
    rs := [i64]
    body :=
      .let_ ⟨.add i64, (.var 0, .imm 8#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 2, .imm 9#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 4, .imm 10#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 6, .imm 11#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 8, .imm 12#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 10, .imm 13#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 12, .imm 14#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 14, .imm 15#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 64, (.var 14, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 13, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 8#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 14, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 16#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 15, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 24#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 16, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 32#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 17, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 40#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 18, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 48#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.zext 8 64, (.var 19, ())⟩ <|
      .let_ ⟨.shl i64, (.var 0, .imm 56#64, ())⟩ <|
      .let_ ⟨.or i64, (.var 2, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Negative: intervening `.store` clears byte-gather map and blocks coalescing. -/
private def negStoreBlocksFn : TFlatFn :=
  { name := "neg_store_blocks"
    as := [i64, i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .store (t := i32) (.imm 0#32) (.var 4) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 3#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 5, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 8, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Negative: intervening `.call` clears byte-gather map and blocks coalescing. -/
private def negCallBlocksFn : TFlatFn :=
  { name := "neg_call_blocks"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .call "barrier" (as := []) [] () <|
      .let_ ⟨.zext 8 32, (.var 2, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 1, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Negative: non-contiguous offsets `p+0, p+1, p+2, p+4` block coalescing. -/
private def negNonContigFn : TFlatFn :=
  { name := "neg_non_contig"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 4#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 5, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 8, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Negative: big-endian byte order `(b0<<24) | (b1<<16) | (b2<<8) | b3` blocks coalescing. -/
private def negBigEndianFn : TFlatFn :=
  { name := "neg_big_endian"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 3#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 5, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 8, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

/-- Negative: `.jnz` across basic blocks clears gather map and blocks coalescing. -/
private def negCrossBlockFn : TFlatFn :=
  { name := "neg_cross_block"
    as := [i64, .bool]
    rs := [i32]
    body :=
      .load i8 (.var 1) <|
      .jnz (.var 1)
        (.let_ ⟨.add i64, (.var 2, .imm 1#64, ())⟩ <|
         .load i8 (.var 0) <|
         .let_ ⟨.zext 8 32, (.var 2, ())⟩ <|
         .let_ ⟨.zext 8 32, (.var 1, ())⟩ <|
         .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
         .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
         .ret (.var 0, ()))
        (.ret (.imm 0#32, ())) }

-- Kernel-checked well-typedness of all fixtures
example : posGather2OrFn.wfCheck = true := by decide
example : posGather4OrRightFn.wfCheck = true := by decide
example : posGather4AddLeftFn.wfCheck = true := by decide
example : posGather4Zext64OffsetFn.wfCheck = true := by decide
example : posGather8Fn.wfCheck = true := by decide
example : negStoreBlocksFn.wfCheck = true := by decide
example : negCallBlocksFn.wfCheck = true := by decide
example : negNonContigFn.wfCheck = true := by decide
example : negBigEndianFn.wfCheck = true := by decide
example : negCrossBlockFn.wfCheck = true := by decide

/-- Witness exporting the verified `TFlatPass` contract for `loadGatherFlat`. -/
example : FastInterp.TFlatPass loadGatherFlat :=
  loadGatherFlat_tflatPass

private def assertCase (name : String) (f : TFlatFn) (targetTy : Ty)
    (expTarget expU8 : Nat) : IO Unit := do
  if !f.wfCheck then
    throw <| IO.userError s!"{name}: input wfCheck failed"
  let out := loadGatherFlatFn f
  if !out.wfCheck then
    throw <| IO.userError s!"{name}: output wfCheck failed"
  let gotT := countLoadsFn targetTy out
  let got8 := countLoadsFn i8 out
  if gotT != expTarget || got8 != expU8 then
    throw <| IO.userError
      s!"{name}: expected ({repr targetTy} -> {expTarget}, i8 -> {expU8}), got ({gotT}, {got8})"

private def checkUnitAndBitblast : IO Unit := do
  assertCase "pos_gather2_or" posGather2OrFn i16 1 0
  assertCase "pos_gather4_or_right" posGather4OrRightFn i32 1 0
  assertCase "pos_gather4_add_left" posGather4AddLeftFn i32 1 0
  assertCase "pos_gather4_zext64_offset" posGather4Zext64OffsetFn i32 1 0
  assertCase "pos_gather8" posGather8Fn i64 1 0
  assertCase "neg_store_blocks" negStoreBlocksFn i32 0 4
  assertCase "neg_call_blocks" negCallBlocksFn i16 0 2
  assertCase "neg_non_contig" negNonContigFn i32 0 4
  assertCase "neg_big_endian" negBigEndianFn i32 0 4
  assertCase "neg_cross_block" negCrossBlockFn i16 0 2

  let mut rwFns := 0
  let mut u8Before := 0
  let mut u8After := 0
  let mut u32Before := 0
  let mut u32After := 0
  let mut bvReadU32Before := 0
  let mut bvReadU32After := 0
  let mut bvValNodeU8Before := 0
  let mut bvValNodeU8After := 0
  let mut bvValNodeU32Before := 0
  let mut bvValNodeU32After := 0
  for fn in LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns do
    let f0 : TFlatFn := ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
    let f := earlyOptFlat f0
    let g := loadGatherFlatFn f
    if !g.wfCheck then
      throw <| IO.userError s!"loadGatherFlatFn wfCheck failed on {f.name}"
    let b8 := countLoadsFn i8 f
    let a8 := countLoadsFn i8 g
    let b32 := countLoadsFn i32 f
    let a32 := countLoadsFn i32 g
    u8Before := u8Before + b8
    u8After := u8After + a8
    u32Before := u32Before + b32
    u32After := u32After + a32
    let d16 := countLoadsFn i16 g > countLoadsFn i16 f
    let d64 := countLoadsFn i64 g > countLoadsFn i64 f
    if a32 > b32 || d16 || d64 then
      rwFns := rwFns + 1
    if f.name == "bv_read_u32" then
      bvReadU32Before := b8
      bvReadU32After := a8
    if f.name == "bv_validate_node" then
      bvValNodeU8Before := b8
      bvValNodeU8After := a8
      bvValNodeU32Before := b32
      bvValNodeU32After := a32
  if bvReadU32Before != 4 || bvReadU32After != 0 then
    throw <| IO.userError
      s!"unexpected bv_read_u32 loadub delta: {bvReadU32Before} -> {bvReadU32After}"
  if u32After <= u32Before then
    throw <| IO.userError s!"expected bitblast loadw growth, got {u32Before} -> {u32After}"
  let nFns := LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns.length
  let u32Msg := s!"bv_read_u32={bvReadU32Before}->{bvReadU32After}"
  let vnU8 := s!"u8={bvValNodeU8Before}->{bvValNodeU8After}"
  let vnU32 := s!"u32={bvValNodeU32Before}->{bvValNodeU32After}"
  IO.println s!"OK (OptFlatLoadGatherTest): unit=10/10 Bitblast fns={nFns} rwFns={rwFns}"
  IO.println s!"  loadub={u8Before}->{u8After} loadw={u32Before}->{u32After} {u32Msg}"
  IO.println s!"  bv_validate_node({vnU8},{vnU32})"

#eval checkUnitAndBitblast

#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherCoreFlat_tflatPass
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherFlat_tflatPass
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherFlatFn_wfCheck

end LeanQbeTest.T.OptFlatLoadGatherTest

end
