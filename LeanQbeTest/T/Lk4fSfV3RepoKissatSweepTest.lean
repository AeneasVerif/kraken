/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.Claims.Core.Bitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
meta import LeanQbe.Claims.Core.Bitblast
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-3 `KernelV3` `LKSF v2` Repo Kissat & `bv_decide_qbe.inKernel` Sweep (`S3-I`)

Standalone arch-free `[M6]` leaf test (`0` `public import`s, `0` X64/Arm64 imports, `<= std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` new non-meta
`structure`/`inductive`/`class`) sweeping real `bv_decide_qbe.inKernel = true`-style
`BvSolveInKernelBridge` / `bv_solve_buf_packed` theorems AND representative real Kissat-using
repo theorem closures from `LeanQbe` live through `KernelV3` (`lk_sf_v3_check_single_file_std3` /
`*_budget`):

1. **Suite 0 — Live Repo Kissat-Using File Inventory:**
   - Scans `.lean` files across the repo's Kissat-using subtrees (`bv_decide_qbe`, `LeanQbe/Claims`,
     `Bitblast`, `Kissat`, `Native`, `LeanKernel/SingleFile`, `Cec`, `Amd64`/`Arm64` native-solve,
     and `LeanQbeTest/T`) and asserts live counts of Kissat/in-kernel consumer files.
2. **Suite 1 — Live `KernelV3` Sweep of Real `bv_decide_qbe.inKernel`-Style Packed-`Nat` Theorems:**
   - `17` UNSAT + `5` SAT real BitVec circuits/identities (`4..64`-bit: RCA, CLA, CSel, CSkip,
     Kogge-Stone, Brent-Kung, 3-op CSA, `UnitTest` `a1`/`a2`/`a3`/`d6`, DeMorgan, shift-mask,
     mul, plus buggy adder & arithmetic SAT rejections) checked live in `nb4`
     (`bv_solve_buf_packed`-style `decodeByteArray`), a single-file `10`-theorem diverse UNSAT
     bundle (with exact `(fuel, rec_depth)` HWM), and `nb5` (`evalNativeBinRc` symbol-arg style).
   - Asserts exact `rc`, `hits`, `leaked = 0`, `decl_count`, and `max_expr_depth`.
3. **Suite 2 — Live `KernelV3` `LKSF v2` Closure Sweep Across Real Kissat-Using `LeanQbe` Files:**
   - Exports `18` real theorem/definition closures spanning `Claims.Core.Bitblast`,
     `SingleFile.KissatWitness`, `Bitblast.Proofs.BVProgInitBridge`, `Kissat.Spec.Core`,
     `Native.BvSolveInKernelBridge` (transitively closing `Native.NativeBvSolveProc`),
     `SingleFile.NativeBinCb`, and `Bitblast.Ref.BVProgInit` to `LKSF v2` (`"LKS2"` with exact
     Lean 4.38 `IndFlags`).
   - Measures exact `rc`, `hits`, `decl_count`, `max_expr_depth`, `(fuel, rec_depth)` HWM on passes,
     and bisects first failing declaration + classifies exact remaining Stage-3/4 blockers via
     `classifyStageBlocker` (`fuel_exhausted`, `deep_recursion`, `oom`, `opaque_decl`,
     `non_std3_axiom`, `axiom_rc*`, `nested_inductive`, `mutual_inductive`, `induct_rc*`,
     `mutual_def_rc*`, `type_or_def_mismatch(*)`, `<decodeKernelErr>`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3RepoKissatSweepTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open Std.Tactic.BVDecide

meta section

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV3RepoKissatSweepTest leaked arch imports: {arch.toList}"

/-! ## 1. Real BitVec Hardware Adder & Identity Circuit Suite (`4..64`-bit) -/

private abbrev W1 := BVExpr 1
private def w0 : W1 := .const 0#1
private def w1 : W1 := .const 1#1
private def wNot (x : W1) : W1 := .un .not x
private def wAnd (x y : W1) : W1 := .bin x .and y
private def wOr (x y : W1) : W1 := .bin x .or y
private def wXor (x y : W1) : W1 := .bin x .xor y

private def extractBits {w : Nat} (e : BVExpr w) : Array W1 :=
  (Array.range w).map fun i => .extract i 1 e

private def joinBitsAux (bits : Array W1) (lo len : Nat) : BVExpr len :=
  if h0 : len = 0 then h0 ▸ (.const 0#0)
  else if h1 : len = 1 then h1 ▸ bits.getD lo w0
  else
    let half := len / 2
    let loE := joinBitsAux bits lo half
    let hiE := joinBitsAux bits (lo + half) (len - half)
    have hEq : (len - half) + half = len := by omega
    hEq ▸ (.append hiE loE rfl)

private def joinBits (w : Nat) (bits : Array W1) : BVExpr w := joinBitsAux bits 0 w

private def fullAdder (a b cin : W1) : W1 × W1 :=
  let p := wXor a b
  (wXor p cin, wOr (wAnd a b) (wAnd p cin))

private def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) c
    out := out.push s; c := c'
  return joinBits w out

private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 3) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) (if i == bugBit then w0 else c)
    out := out.push s; c := c'
  return joinBits w out

private def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w; let mut off := 0
  while off < w do
    let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len; let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      ps := ps.push (wXor (xs.getD (off + j) w0) (ys.getD (off + j) w0))
      gs := gs.push (wAnd (xs.getD (off + j) w0) (ys.getD (off + j) w0))
    let mut cs := #[c]
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      cs := cs.push (wOr curG term)
    for j in [:len] do out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
    c := cs.getD len w0; off := off + len
  return joinBits w out

private def bvClaAddBug {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w; let mut off := 0
  while off < w do
    let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len; let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      ps := ps.push (wXor (xs.getD (off + j) w0) (ys.getD (off + j) w0))
      gs := gs.push (wAnd (xs.getD (off + j) w0) (ys.getD (off + j) w0))
    let mut cs := #[c]
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      let isBug := (off + len == w) && (j == 0) && len >= 2
      cs := cs.push (if isBug then curG else wOr curG term)
    for j in [:len] do out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
    c := cs.getD len w0; off := off + len
  return joinBits w out

private def wMux (sel t f : W1) : W1 := wOr (wAnd sel t) (wAnd (wNot sel) f)

private def bvCselAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w; let mut off := 0
  while off < w do
    let len := min blk (w - off)
    let mut c0 := w0; let mut c1 := w1
    let mut s0 := Array.emptyWithCapacity len; let mut s1 := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      let (a0, nc0) := fullAdder xi yi c0; let (a1, nc1) := fullAdder xi yi c1
      s0 := s0.push a0; c0 := nc0; s1 := s1.push a1; c1 := nc1
    for j in [:len] do out := out.push (wMux c (s1.getD j w0) (s0.getD j w0))
    c := wMux c c1 c0; off := off + len
  return joinBits w out

private def bvCskipAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w; let mut off := 0
  while off < w do
    let len := min blk (w - off)
    let mut curC := c; let mut pAll := w1
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      let (s, nc) := fullAdder xi yi curC
      out := out.push s; curC := nc; pAll := wAnd pAll (wXor xi yi)
    c := wMux pAll c curC; off := off + len
  return joinBits w out

private def gpOp (hi lo : W1 × W1) : W1 × W1 := (wOr hi.1 (wAnd hi.2 lo.1), wAnd hi.2 lo.2)

private def bvKoggeStoneAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut p0 := Array.emptyWithCapacity w
  let mut gp := Array.emptyWithCapacity w
  for i in [:w] do
    let pi := wXor (xs.getD i w0) (ys.getD i w0)
    let gi := wAnd (xs.getD i w0) (ys.getD i w0)
    p0 := p0.push pi; gp := gp.push (gi, pi)
  let mut dist := 1
  while dist < w do
    let mut nxt := gp
    for i in [dist : w] do
      nxt := nxt.set! i (gpOp (gp.getD i (w0, w1)) (gp.getD (i - dist) (w0, w1)))
    gp := nxt; dist := dist * 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w1)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBits w out

private def bvBrentKungAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut p0 := Array.emptyWithCapacity w; let mut gp := Array.emptyWithCapacity w
  for i in [:w] do
    let pi := wXor (xs.getD i w0) (ys.getD i w0)
    let gi := wAnd (xs.getD i w0) (ys.getD i w0)
    p0 := p0.push pi; gp := gp.push (gi, pi)
  let mut step := 2
  while step <= w do
    let half := step / 2
    let mut idx := step - 1
    while idx < w do
      gp := gp.set! idx (gpOp (gp.getD idx (w0, w1)) (gp.getD (idx - half) (w0, w1)))
      idx := idx + step
    step := step * 2
  let mut dstep := step / 4
  while dstep >= 1 do
    let mut idx := 2 * dstep + dstep - 1
    while idx < w do
      gp := gp.set! idx (gpOp (gp.getD idx (w0, w1)) (gp.getD (idx - dstep) (w0, w1)))
      idx := idx + 2 * dstep
    dstep := dstep / 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w1)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBits w out

private def bvCsaRcaAdd3 {w : Nat} (a b c : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b; let zs := extractBits c
  let mut ss := Array.emptyWithCapacity w
  let mut cs := #[w0]
  for i in [:w] do
    let (s, co) := fullAdder (xs.getD i w0) (ys.getD i w0) (zs.getD i w0)
    ss := ss.push s
    if i + 1 < w then cs := cs.push co
  return bvRcaAdd (joinBits w ss) (joinBits w cs)

private def bvCsaRcaBug3 {w : Nat} (a b c : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b; let zs := extractBits c
  let mut ss := Array.emptyWithCapacity w
  let mut cs := #[w0]
  for i in [:w] do
    let (s, co) := fullAdder (xs.getD i w0) (ys.getD i w0) (zs.getD i w0)
    ss := ss.push (if i + 1 == w then wNot s else s)
    if i + 1 < w then cs := cs.push co
  return bvRcaAdd (joinBits w ss) (joinBits w cs)

private structure BvBenchCase where
  name : String
  bits : Nat
  expr : BVLogicalExpr
  expectUnsat : Bool

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (.bin lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private def sweepBvCases : List BvBenchCase :=
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1; let z8 : BVExpr 8 := .var 2
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1; let z32 : BVExpr 32 := .var 2
  let x64 : BVExpr 64 := .var 0; let y64 : BVExpr 64 := .var 1; let z64 : BVExpr 64 := .var 2
  [ { name := "rca_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8) }
  , { name := "cla_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvClaAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "csel_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvCselAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "cskip_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvCskipAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "kogge_stone_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvKoggeStoneAdd x8 y8) (.bin x8 .add y8) }
  , { name := "brent_kung_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvBrentKungAdd x8 y8) (.bin x8 .add y8) }
  , { name := "csa_rca_eq_add3_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvCsaRcaAdd3 x8 y8 z8) (.bin (.bin x8 .add y8) .add z8) }
  , { name := "rca_eq_add_16", bits := 16, expectUnsat := true
    , expr := bvNotEq (bvRcaAdd x16 y16) (.bin x16 .add y16) }
  , { name := "unit_a1_xor_and_or_32", bits := 32, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin (.bin x32 .and y32) .or (.bin x32 .and (.un .not y32))) .xor z32)
        (.bin x32 .xor z32) }
  , { name := "unit_a2_add_xor_carry_16", bits := 16, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin x16 .xor y16) .add (.shiftLeft (.bin x16 .and y16) (.const 1#16)))
        (.bin x16 .add y16) }
  , { name := "unit_a3_or_sub_and_16", bits := 16, expectUnsat := true
    , expr := bvNotEq (bvSub (.bin x16 .or y16) (.bin x16 .and y16)) (.bin x16 .xor y16) }
  , { name := "demorgan_32", bits := 32, expectUnsat := true
    , expr := bvNotEq (.un .not (.bin x32 .and y32)) (.bin (.un .not x32) .or (.un .not y32)) }
  , { name := "shift_mask_32", bits := 32, expectUnsat := true
    , expr := bvNotEq (.shiftRight (.shiftLeft x32 (.const 3#32)) (.const 3#32))
        (.bin x32 .and (.const 0x1fffffff#32)) }
  , { name := "unit_a1_xor_and_or_64", bits := 64, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin (.bin x64 .and y64) .or (.bin x64 .and (.un .not y64))) .xor z64)
        (.bin x64 .xor z64) }
  , { name := "demorgan_64", bits := 64, expectUnsat := true
    , expr := bvNotEq (.un .not (.bin x64 .or y64)) (.bin (.un .not x64) .and (.un .not y64)) }
  , { name := "mul_comm_4", bits := 4, expectUnsat := true
    , expr := bvNotEq (.bin x4 .mul y4) (.bin y4 .mul x4) }
  , { name := "unit_d6_multi_var_4", bits := 4, expectUnsat := true
    , expr :=
        let h0 := BVLogicalExpr.literal (@BVPred.bin 4 x4 .ult (.const 2#4))
        let h1 := BVLogicalExpr.literal (@BVPred.bin 4 y4 .ult (.const 2#4))
        let hne := BVLogicalExpr.not (.literal (@BVPred.bin 4 x4 .eq y4))
        .gate .and (.gate .and h0 h1) (.gate .and hne (bvNotEq (.bin x4 .xor y4) (.const 1#4))) }
  , { name := "sat_rca_bug_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (bvRcaAddBug x8 y8 3) (.bin x8 .add y8) }
  , { name := "sat_cla_bug_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (bvClaAddBug x8 y8 4) (.bin x8 .add y8) }
  , { name := "sat_csa_bug_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (bvCsaRcaBug3 x8 y8 z8) (.bin (.bin x8 .add y8) .add z8) }
  , { name := "sat_add_neq_xor_16", bits := 16, expectUnsat := false
    , expr := bvNotEq (.bin x16 .add y16) (.bin x16 .xor y16) }
  , { name := "sat_mul_neq_add_4", bits := 4, expectUnsat := false
    , expr := bvNotEq (.bin x4 .mul y4) (.bin x4 .add y4) }
  ]

/-! ## 2. `LKSF v2` Exporter with Exact `max_expr_depth` & Stage-3/4 Feature Scanner -/

open Lean

private def lkSfV1Magic : Nat := 0x46534B4C
private def lkSfV2Magic : Nat := 0x32534B4C

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray := bs.push (UInt8.ofNat (v &&& 0xFF))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU8 (pushU8 (pushU8 (pushU8 bs v) (v >>> 8)) (v >>> 16)) (v >>> 24)

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs v) (v >>> 32)

private def pushStrBytes (bs : ByteArray) (s : String) : ByteArray :=
  s.toUTF8.data.foldl (fun b c => b.push c) (pushU32LE bs s.toUTF8.size)

private def pushIdxList (bs : ByteArray) (idxs : List Nat) : ByteArray :=
  idxs.foldl pushU32LE (pushU32LE bs idxs.length)

private partial def natToLimbs64 (n : Nat) : List Nat :=
  if n == 0 then [] else (n % (2 ^ 64)) :: natToLimbs64 (n / (2 ^ 64))

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECLARED" | 3 => "DEF_TYPE_MISMATCH"
  | 4 => "DUP_UNIV_PARAM" | 5 => "EXPR_TYPE_MISMATCH" | 6 => "APP_TYPE_MISMATCH"
  | 7 => "TYPE_EXPECTED" | 8 => "FUNCTION_EXPECTED" | 9 => "DEEP_RECURSION"
  | 10 => "UNDEF_UNIV" | 11 => "IND_ERR" | 12 => "QUOT_ERR" | 13 => "OTHER_OR_GATE"
  | 14 => "FUEL_EXHAUSTED" | 15 => "OOM" | n => s!"ERR_{n}"

private inductive EncExprKey where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (n : Nat) (ls : List Nat)
  | app (f a : Nat)
  | lam (n t b bi : Nat)
  | forallE (n t b bi : Nat)
  | letE (n t v b nd : Nat)
  | nat64 (v : Nat)
  | natBig (v : Nat)
  | strLit (s : String)
  | proj (n i s : Nat)
  | mdata (e : Nat)
  deriving BEq, Hashable

private structure LksfEncSt where
  names : Array ByteArray := #[]
  nameMap : Std.HashMap Name Nat := {}
  levels : Array ByteArray := #[]
  levelMap : Std.HashMap Level Nat := {}
  exprs : Array ByteArray := #[]
  exprDepths : Array Nat := #[]
  maxExprDepth : Nat := 0
  exprKeyMap : Std.HashMap EncExprKey Nat := {}
  exprMemo : Std.HashMap ExprStructEq Nat := {}
  mdataStripped : Nat := 0

private abbrev LksfEncM := StateT LksfEncSt (Except String)

private partial def internName (n : Name) : LksfEncM Nat := do
  if let some idx := (← get).nameMap[n]? then return idx
  let bytes ← match n with
    | .anonymous => pure (pushU8 ByteArray.empty 0)
    | .str pre s =>
      let pi ← internName pre
      pure (pushStrBytes (pushU32LE (pushU8 ByteArray.empty 1) pi) s)
    | .num pre k =>
      let pi ← internName pre
      pure (pushU64LE (pushU32LE (pushU8 ByteArray.empty 2) pi) k)
  let st ← get; let idx := st.names.size
  set { st with names := st.names.push bytes, nameMap := st.nameMap.insert n idx }
  return idx

private partial def internLevel (lv : Level) : LksfEncM Nat := do
  if let some idx := (← get).levelMap[lv]? then return idx
  let bytes ← match lv with
    | .zero => pure (pushU8 ByteArray.empty 0)
    | .succ u => pure (pushU32LE (pushU8 ByteArray.empty 1) (← internLevel u))
    | .max u v =>
      let ui ← internLevel u; let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 2) ui) vi)
    | .imax u v =>
      let ui ← internLevel u; let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 3) ui) vi)
    | .param nm => pure (pushU32LE (pushU8 ByteArray.empty 4) (← internName nm))
    | .mvar _ => throw s!"LKSF encoder encountered Level.mvar: {lv}"
  let st ← get; let idx := st.levels.size
  set { st with levels := st.levels.push bytes, levelMap := st.levelMap.insert lv idx }
  return idx

private def encodeBinderInfo : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

private def internExprKey (key : EncExprKey) (bytes : ByteArray) (depth : Nat) : LksfEncM Nat := do
  let st ← get
  if let some idx := st.exprKeyMap[key]? then return idx
  let idx := st.exprs.size
  set { st with
    exprs := st.exprs.push bytes
    exprDepths := st.exprDepths.push depth
    maxExprDepth := max st.maxExprDepth depth
    exprKeyMap := st.exprKeyMap.insert key idx }
  return idx

private def exprDepthOf (idx : Nat) : LksfEncM Nat := do
  return (← get).exprDepths.getD idx 1

private partial def internExpr (stripMData : Bool) (e : Expr) : LksfEncM Nat := do
  let se : ExprStructEq := ⟨e⟩
  if let some idx := (← get).exprMemo[se]? then return idx
  let idx ← match e with
    | .bvar bv => internExprKey (.bvar bv) (pushU64LE (pushU8 ByteArray.empty 0) bv) 1
    | .sort lv =>
      let li ← internLevel lv
      internExprKey (.sort li) (pushU32LE (pushU8 ByteArray.empty 3) li) 1
    | .const nm lvs =>
      let ni ← internName nm; let lis ← lvs.mapM internLevel
      internExprKey (.const ni lis) (pushIdxList (pushU32LE (pushU8 ByteArray.empty 4) ni) lis) 1
    | .app f a =>
      let fi ← internExpr stripMData f; let ai ← internExpr stripMData a
      let d := 1 + max (← exprDepthOf fi) (← exprDepthOf ai)
      internExprKey (.app fi ai) (pushU32LE (pushU32LE (pushU8 ByteArray.empty 5) fi) ai) d
    | .lam nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      let d := 1 + max (← exprDepthOf ti) (← exprDepthOf bdi)
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 6) ni) ti) bdi) biN
      internExprKey (.lam ni ti bdi biN) bs d
    | .forallE nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      let d := 1 + max (← exprDepthOf ti) (← exprDepthOf bdi)
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 7) ni) ti) bdi) biN
      internExprKey (.forallE ni ti bdi biN) bs d
    | .letE nm ty val bd nd =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let vi ← internExpr stripMData val; let bdi ← internExpr stripMData bd
      let ndN := if nd then 1 else 0
      let d := 1 + max (← exprDepthOf ti) (max (← exprDepthOf vi) (← exprDepthOf bdi))
      let bs := pushU8
        (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 8) ni) ti) vi) bdi) ndN
      internExprKey (.letE ni ti vi bdi ndN) bs d
    | .lit (.natVal v) =>
      if v < 2 ^ 64 then
        internExprKey (.nat64 v) (pushU64LE (pushU8 ByteArray.empty 9) v) 1
      else
        let ls := natToLimbs64 v
        internExprKey (.natBig v)
          (ls.foldl pushU64LE (pushU32LE (pushU8 ByteArray.empty 12) ls.length)) 1
    | .lit (.strVal s) => internExprKey (.strLit s) (pushStrBytes (pushU8 ByteArray.empty 10) s) 1
    | .proj nm fidx s =>
      let ni ← internName nm; let si ← internExpr stripMData s
      let d := 1 + (← exprDepthOf si)
      internExprKey (.proj ni fidx si)
        (pushU32LE (pushU64LE (pushU32LE (pushU8 ByteArray.empty 11) ni) fidx) si) d
    | .mdata _ inner =>
      if stripMData then
        modify fun st => { st with mdataStripped := st.mdataStripped + 1 }
        internExpr stripMData inner
      else
        let ei ← internExpr stripMData inner
        let d := 1 + (← exprDepthOf ei)
        internExprKey (.mdata ei) (pushU32LE (pushU8 ByteArray.empty 13) ei) d
    | .fvar _ => throw "LKSF encoder encountered Expr.fvar"
    | .mvar _ => throw "LKSF encoder encountered Expr.mvar"
  modify fun st => { st with exprMemo := st.exprMemo.insert se idx }
  return idx

private def encodeIndFlags (iv : InductiveVal) : Nat :=
  (if iv.isImpredicative then 1 else 0) |||
  (if iv.isK then 2 else 0) |||
  (if iv.hasProjections then 4 else 0) |||
  (if iv.hasEta then 8 else 0) |||
  (if iv.hasLargeElim then 16 else 0)

private inductive DeclUnit where
  | axU (name : Name) (lparams : List Name) (type : Expr) (isUnsafe : Bool)
  | defnU (v : DefinitionVal)
  | thmU (v : TheoremVal)
  | opaqueU (v : OpaqueVal)
  | quotU
  | mutualDefU (vs : List DefinitionVal)
  | inductU (lparams : List Name) (numParams : Nat) (isUnsafe : Bool)
      (types : List (InductiveVal × List ConstructorVal))

private def DeclUnit.repName : DeclUnit → Name
  | .axU nm _ _ _ => nm | .defnU v => v.name | .thmU v => v.name | .opaqueU v => v.name
  | .quotU => `Quot | .mutualDefU vs => (vs.head?.map (·.name)).getD .anonymous
  | .inductU _ _ _ ts => (ts.head?.map (·.1.name)).getD .anonymous

private def DeclUnit.kindTag : DeclUnit → String
  | .axU .. => "axiom" | .defnU _ => "defn" | .thmU _ => "thm" | .opaqueU _ => "opaque"
  | .quotU => "quot" | .mutualDefU _ => "mutualDef" | .inductU _ _ _ ts =>
    let anyNested := ts.any (·.1.isNested)
    if ts.length > 1 then "mutualInduct"
    else if anyNested then "nestedInduct"
    else "induct"

private structure ClosureFeatures where
  nNestedInd : Nat := 0
  nMutualInd : Nat := 0
  nOpaques : Nat := 0
  nQuots : Nat := 0
  nNonStd3Ax : Nat := 0
  nEvalNativeBin : Nat := 0

private def isStd3Axiom (nm : Name) : Bool :=
  nm == ``propext || nm == ``Classical.choice || nm == ``Quot.sound

private def scanClosureFeatures (units : Array DeclUnit) : ClosureFeatures := Id.run do
  let mut f : ClosureFeatures := {}
  for u in units do
    match u with
    | .axU nm _ _ _ =>
      if !isStd3Axiom nm then f := { f with nNonStd3Ax := f.nNonStd3Ax + 1 }
    | .opaqueU _ => f := { f with nOpaques := f.nOpaques + 1 }
    | .quotU => f := { f with nQuots := f.nQuots + 1 }
    | .inductU _ _ _ ts =>
      if ts.length > 1 then f := { f with nMutualInd := f.nMutualInd + 1 }
      if ts.any (·.1.isNested) then f := { f with nNestedInd := f.nNestedInd + 1 }
    | .defnU v =>
      let s := v.name.toString
      if (s.splitOn "evalNativeBinRc").length > 1 || (s.splitOn "evalQbe3Wp").length > 1 then
        f := { f with nEvalNativeBin := f.nEvalNativeBin + 1 }
    | _ => pure ()
  return f

private def classifyStageBlocker (rc : Nat) (failU : DeclUnit) : String :=
  if rc == 14 || rc == 99 then "fuel_exhausted"
  else if rc == 9 then "deep_recursion"
  else if rc == 15 then "oom"
  else match failU with
    | .opaqueU _ => "opaque_decl"
    | .axU nm _ _ _ => if !isStd3Axiom nm then "non_std3_axiom" else s!"axiom_rc{rc}"
    | .inductU _ _ _ ts =>
      if ts.any (·.1.isNested) then "nested_inductive"
      else if ts.length > 1 then "mutual_inductive"
      else s!"induct_rc{rc}({decodeKernelErr rc})"
    | .mutualDefU _ => s!"mutual_def_rc{rc}({decodeKernelErr rc})"
    | _ =>
      if rc == 3 || rc == 5 || rc == 6 || rc == 7 || rc == 8 then
        s!"type_or_def_mismatch({decodeKernelErr rc})"
      else s!"{decodeKernelErr rc}"

private def collectExprsDeps (es : List Expr) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for e in es do
    for c in e.getUsedConstants do
      if !seen.contains c then
        seen := seen.insert c; out := out.push c
  return out

private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 then
      let vs ← v.all.mapM fun n => do
        match env.find? n with | some (.defnInfo dv) => pure dv | _ => throw s!"Missing {n}"
      return (v.all.head!, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey env cv.induct
  | .recInfo rv =>
    let some rep := rv.all.head? | throw s!"Empty rec.all: {nm}"
    canonicalUnitKey env rep
  | .inductInfo iv =>
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := env.find? indNm | throw s!"Missing ind {indNm}"
      let cs ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := env.find? cNm | throw s!"Missing ctor {cNm}"
        pure cv
      pure (iv', cs)
    return (iv.all.headD iv.name, .inductU iv.levelParams iv.numParams iv.isUnsafe ts)
  | other => return (other.name, .axU other.name other.levelParams other.type other.isUnsafe)

private def unitDeps (u : DeclUnit) : Array Name :=
  match u with
  | .axU _ _ ty _ => collectExprsDeps [ty]
  | .defnU v => collectExprsDeps [v.type, v.value]
  | .thmU v => collectExprsDeps [v.type, v.value]
  | .opaqueU v => collectExprsDeps [v.type, v.value]
  | .quotU => #[``Eq]
  | .mutualDefU vs =>
    let selfSet : Std.HashSet Name := vs.foldl (fun s v => s.insert v.name) {}
    let es := vs.foldl (fun a v => v.type :: v.value :: a) []
    (collectExprsDeps es).filter (!selfSet.contains ·)
  | .inductU _ _ _ ts =>
    let selfSet : Std.HashSet Name := ts.foldl (fun s (iv, cs) =>
      cs.foldl (fun s c => s.insert c.name) (s.insert iv.name)) {}
    let es := ts.foldl (fun a (iv, cs) => cs.foldl (fun a c => c.type :: a) (iv.type :: a)) []
    (collectExprsDeps es).filter (!selfSet.contains ·)

private structure ClosureSt where
  color : Std.HashMap Name UInt8 := {}
  order : Array DeclUnit := #[]

private partial def walkClosure (env : Environment) (maxUnits : Nat) (nm : Name) :
    StateT ClosureSt (Except String) Bool := do
  if (← get).order.size >= maxUnits then return false
  let (key, unit) ← liftM (canonicalUnitKey env nm)
  if (← get).color[key]?.getD 0 != 0 then return true
  modify fun st => { st with color := st.color.insert key 1 }
  for dep in unitDeps unit do
    if !(← walkClosure env maxUnits dep) then return false
  if (← get).order.size >= maxUnits then return false
  modify fun st => { st with color := st.color.insert key 2, order := st.order.push unit }
  return true

private def collectClosure (env : Environment) (targets : List Name) (maxUnits : Nat := 1600) :
    Except String (Array DeclUnit × Bool) := do
  let (done, st) ← (do
    let mut ok := true
    for t in targets do
      if ok then ok ← walkClosure env maxUnits t
    return ok).run {}
  return (st.order, !done)

private def encodeCVal (name : Name) (lparams : List Name) (type : Expr) (stripMData : Bool) :
    LksfEncM ByteArray := do
  let ni ← internName name; let lpis ← lparams.mapM internName
  let ti ← internExpr stripMData type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0) | .abbrev => (1, 0) | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0 | .safe => 1 | .partial => 2

private def encodeDeclUnit (v2 : Bool) (stripMData : Bool) (u : DeclUnit) : LksfEncM ByteArray := do
  match u with
  | .axU nm lps ty iu =>
    let cv ← encodeCVal nm lps ty stripMData
    return pushU8 ((pushU8 ByteArray.empty 0) ++ cv) (if iu then 1 else 0)
  | .defnU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    let (hk, hh) := encodeHints v.hints
    let bs := pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi
    return pushU8 (pushU32LE (pushU8 bs hk) hh) (encodeSafety v.safety)
  | .thmU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU32LE ((pushU8 ByteArray.empty 2) ++ cv) vi
  | .opaqueU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU8 (pushU32LE ((pushU8 ByteArray.empty 3) ++ cv) vi) (if v.isUnsafe then 1 else 0)
  | .quotU => return pushU8 ByteArray.empty 4
  | .mutualDefU vs =>
    let mut bs := pushU32LE (pushU8 ByteArray.empty 5) vs.length
    for v in vs do
      let cv ← encodeCVal v.name v.levelParams v.type stripMData
      let vi ← internExpr stripMData v.value
      let (hk, hh) := encodeHints v.hints
      bs := pushU8 (pushU32LE (pushU8 (pushU32LE (bs ++ cv) vi) hk) hh) (encodeSafety v.safety)
    return bs
  | .inductU lparams numParams isUnsafe ts =>
    let lpis ← lparams.mapM internName
    let mut bs := pushU32LE
      (pushU8 (pushU64LE (pushIdxList (pushU8 ByteArray.empty 6) lpis) numParams)
        (if isUnsafe then 1 else 0))
      ts.length
    for (iv, cs) in ts do
      let ni ← internName iv.name; let ti ← internExpr stripMData iv.type
      bs := pushU32LE (pushU32LE bs ni) ti
      if v2 then bs := pushU8 bs (encodeIndFlags iv)
      bs := pushU32LE bs cs.length
      for c in cs do
        let cni ← internName c.name; let cti ← internExpr stripMData c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private def appendBA (dst src : ByteArray) : ByteArray :=
  dst ++ src

private def encodeUnitsToLksf (units : Array DeclUnit) (v2 : Bool := true)
    (stripMData : Bool := true) : Except String (ByteArray × LksfEncSt) := do
  let (declBytes, st) ← (units.mapM (fun u => encodeDeclUnit v2 stripMData u)).run {}
  let mut out := ByteArray.emptyWithCapacity 65536
  out := pushU32LE out (if v2 then lkSfV2Magic else lkSfV1Magic)
  out := pushU32LE out st.names.size
  out := pushU32LE out st.levels.size
  out := pushU32LE out st.exprs.size
  out := pushU32LE out declBytes.size
  for nb in st.names do out := appendBA out nb
  for lb in st.levels do out := appendBA out lb
  for eb in st.exprs do out := appendBA out eb
  for db in declBytes do out := appendBA out db
  return (out, st)

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

/-! ## 3. Universal `nb4`/`nb5` `inKernel` Packed-`Nat` Streams + `max_expr_depth` -/

private def nb4UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "ByteArray", .str 5 "mk", .str 0 "UInt64", .str 7 "ofNat"
  , .str 0 "sizedToBa", .str 0 "zeroBa", .str 0 "Eq", .str 11 "refl"
  , .str 0 "Qbe3WpSing", .str 13 "mk_any", .str 0 "LeanQbe", .str 15 "Native"
  , .str 16 "evalNativeBinRc", .str 17 "bv_solve_bytes_buf", .str 0 "a", .str 0 "b"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α", .str 0 "n"
  ] ++ extraThms.map (.str 0)

private def nb4UnivLevels : List SfLevelEnc := [.zero, .succ 0, .param 25]

private def nb4UnivPreludeExprs : List SfExprEnc :=
  [ .sort 0, .sort 1, .const 2 [], .forallE 19 2 2
  , .const 5 [], .forallE 27 2 4, .const 6 [], .const 7 []
  , .forallE 27 2 7, .const 8 [], .bvar 0, .bvar 1
  , .bvar 2, .bvar 3, .app 6 10, .lam 27 2 14
  , .const 9 [], .const 10 [], .sort 2, .forallE 20 11 0
  , .forallE 19 10 19, .forallE 26 18 20, .const 11 [2]
  , .app 22 11, .app 23 10, .app 24 10, .forallE 19 10 25
  , .forallE 26 18 26, .forallE 23 4 0, .forallE 22 4 28
  , .forallE 21 4 29, .const 13 []
  , .app 31 12, .app 32 11, .app 33 10
  , .forallE 23 4 34, .forallE 22 4 35, .forallE 21 4 36
  , .app 16 12, .app 16 11, .app 17 10
  , .app 31 38, .app 41 39, .app 42 40
  , .forallE 24 43 7, .forallE 23 2 44, .forallE 22 2 45, .forallE 21 2 46
  , .litNat 0, .app 9 48, .lam 24 43 49, .lam 23 2 50
  , .lam 22 2 51, .lam 21 2 52
  , .const 18 [], .const 14 [], .const 11 [1], .const 12 [1] ]

private def nb4UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .inductDecl [] 0 0 [(7, 1, [(8, 8)])]
  , .defnDecl 9 [] 5 15 2 1 1, .defnDecl 10 [] 5 15 2 1 1
  , .inductDecl [25] 2 0 [(11, 21, [(12, 27)])]
  , .inductDecl [] 0 0 [(13, 30, [(14, 37)])]
  , .defnDecl 18 [] 47 53 2 2 1 ]

private def mkNb4UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1, .ctor 3 [] 2 2 0 0 0 0, .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0, .ctor 6 [] 5 5 0 0 1 0
    , .induct 7 [] 1 0 0 [7] [8] 0 0, .ctor 8 [] 8 7 0 0 1 0
    , .defn 9 [] 5 15 2 1 1, .defn 10 [] 5 15 2 1 1
    , .induct 13 [] 30 0 3 [13] [14] 0 0, .defn 18 [] 47 53 2 2 1 ]
  kwEncLkmvBlob (nb4UnivNames []) nb4UnivLevels (nb4UnivPreludeExprs.map KwExprEnc.base)
    { rslWpName := 18, evalWpName := 18, resOkHead := 16, prodMkHead := 17
    , csWithinHead := 9, csHead := 31, pins := pins }

private def kwExprMaxDepth (exprs : List KwExprEnc) : Nat := Id.run do
  let mut depths : Array Nat := Array.emptyWithCapacity exprs.length
  let mut maxD : Nat := 0
  let dOf (ds : Array Nat) (i : Nat) : Nat := ds.getD i 1
  for e in exprs do
    let d := match e with
      | .base (.app f a) => 1 + max (dOf depths f) (dOf depths a)
      | .base (.lam _ t b) | .base (.forallE _ t b) => 1 + max (dOf depths t) (dOf depths b)
      | _ => 1
    depths := depths.push d
    maxD := max maxD d
  return maxD

private def kwEncExprFull : KwExprEnc → List UInt8
  | .base (.litNatBig n) =>
    let ls := natToLimbs64 n; sfPu8 12 ++ sfPu32 ls.length ++ ls.flatMap sfPu64
  | other => kwEncExpr other

private def kwEncLksfStreamFull (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap kwEncExprFull ++ decls.flatMap sfEncDecl

private def mkNb4UnivLksfStream (claims : List (String × List UInt8 × List UInt8 × Nat × Nat)) :
    List UInt8 × Nat × Nat := Id.run do
  let names := nb4UnivNames (claims.map (·.1))
  let mut exprs := nb4UnivPreludeExprs; let mut decls := nb4UnivPreludeDecls
  let mut thmIdx := 28
  for (_, progBs, cfgBs, workCap, claimRet) in claims do
    let base := exprs.length
    exprs := exprs ++
      [ .litNatBig (encodeBytes progBs), .litNatBig (encodeBytes cfgBs), .litNat workCap
      , .app 16 (base + 0), .app 16 (base + 1), .app 17 (base + 2)
      , .app 55 (base + 3), .app (base + 6) (base + 4), .app (base + 7) (base + 5)
      , .app 54 (base + 0), .app (base + 9) (base + 1), .app (base + 10) (base + 2)
      , .app (base + 11) (base + 8), .litNat claimRet, .app 9 (base + 13)
      , .app 56 7, .app (base + 15) (base + 12), .app (base + 16) (base + 14)
      , .app 57 7, .app (base + 18) (base + 14) ]
    decls := decls ++ [.thmDecl thmIdx [] (base + 17) (base + 19)]
    thmIdx := thmIdx + 1
  let kwExprs := exprs.map KwExprEnc.base
  return (kwEncLksfStreamFull names nb4UnivLevels kwExprs decls, decls.length,
    kwExprMaxDepth kwExprs)

private def nb5UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "String", .str 5 "mk", .str 0 "UInt64", .str 0 "ByteArray", .str 8 "mk"
  , .str 0 "Eq", .str 10 "refl", .str 0 "NativeBinWp", .str 12 "mk_any"
  , .str 0 "evalNativeBinRc", .str 0 "a", .str 0 "b", .str 0 "sym"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α"
  ] ++ extraThms.map (.str 0)

private def nb5UnivLevels : List SfLevelEnc := [.zero, .succ 0, .param 22]

private def nb5UnivPreludeExprs : List KwExprEnc :=
  [ .base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 15 2 2)
  , .base (.const 5 []), .base (.forallE 15 2 4), .base (.const 7 []), .base (.const 8 [])
  , .base (.forallE 15 2 7), .base (.const 9 []), .base (.bvar 0), .base (.bvar 1)
  , .base (.bvar 2), .base (.bvar 3), .base (.sort 2), .base (.forallE 16 11 0)
  , .base (.forallE 15 10 15), .base (.forallE 23 14 16), .base (.const 10 [2])
  , .base (.app 18 11), .base (.app 19 10), .base (.app 20 10), .base (.forallE 15 10 21)
  , .base (.forallE 23 14 22), .base (.forallE 20 6 0), .base (.forallE 19 7 24)
  , .base (.forallE 18 7 25), .base (.forallE 17 4 26), .base (.const 12 [])
  , .base (.app 28 13), .base (.app 29 12), .base (.app 30 11), .base (.app 31 10)
  , .base (.forallE 20 6 32), .base (.forallE 19 7 33), .base (.forallE 18 7 34)
  , .base (.forallE 17 4 35), .base (.forallE 21 32 6), .base (.forallE 20 6 37)
  , .base (.forallE 19 7 38), .base (.forallE 18 7 39), .base (.forallE 17 4 40)
  , .base (.litNat 0), .base (.lam 21 32 42), .base (.lam 20 6 43)
  , .base (.lam 19 7 44), .base (.lam 18 7 45), .base (.lam 17 4 46)
  , .base (.const 14 []), .base (.const 13 []), .litStr "bv_solve_bytes_buf"
  , .base (.const 10 [1]), .base (.const 11 [1]) ]

private def nb5UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])], .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])], .inductDecl [22] 2 0 [(10, 17, [(11, 23)])]
  , .inductDecl [] 0 0 [(12, 27, [(13, 36)])], .defnDecl 14 [] 41 47 2 2 1 ]

private def mkNb5UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1, .ctor 3 [] 2 2 0 0 0 0, .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0, .ctor 6 [] 5 5 0 0 1 0, .defn 7 [] 1 2 2 1 1
    , .induct 8 [] 1 0 0 [8] [9] 0 0, .ctor 9 [] 8 8 0 0 1 0
    , .induct 12 [] 27 0 4 [12] [13] 0 0, .ctor 13 [] 36 12 0 0 4 0
    , .defn 14 [] 41 47 2 2 1 ]
  kwEncLkmvBlob (nb5UnivNames []) nb5UnivLevels nb5UnivPreludeExprs
    { evalWpName := 14, csHead := 28, pins := pins }

private def mkNb5UnivLksfStream (thmNm : String) (progBs cfgBs : List UInt8)
    (workCap claimRet : Nat) : List UInt8 × Nat × Nat :=
  let base := nb5UnivPreludeExprs.length
  let extra : List KwExprEnc :=
    [ .base (.litNatBig (encodeBytes progBs)), .base (.litNatBig (encodeBytes cfgBs))
    , .base (.litNat workCap), .base (.app 9 (base + 0)), .base (.app 9 (base + 1))
    , .base (.app 49 50), .base (.app (base + 5) (base + 3))
    , .base (.app (base + 6) (base + 4)), .base (.app (base + 7) (base + 2))
    , .base (.app 48 50), .base (.app (base + 9) (base + 3))
    , .base (.app (base + 10) (base + 4)), .base (.app (base + 11) (base + 2))
    , .base (.app (base + 12) (base + 8)), .base (.litNat claimRet)
    , .base (.app 51 6), .base (.app (base + 15) (base + 13))
    , .base (.app (base + 16) (base + 14)), .base (.app 52 6)
    , .base (.app (base + 18) (base + 14)) ]
  let allExprs := nb5UnivPreludeExprs ++ extra
  let allDecls := nb5UnivPreludeDecls ++ [.thmDecl 24 [] (base + 17) (base + 19)]
  (kwEncLksfStreamFull (nb5UnivNames [thmNm]) nb5UnivLevels allExprs allDecls,
    allDecls.length, kwExprMaxDepth allExprs)

/-! ## 4. Live `FastInterp.RB64` Harness, Exact HWM & Bisect -/

private structure RunV3Result where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private def padMvBytes (bs : List UInt8) (padLen : Nat := 4096) : List UInt8 :=
  if bs.length >= padLen then bs else bs ++ List.replicate (padLen - bs.length) 0

private def v3AuxAddr : Nat := 0x4000
private def v3SlabAddr : Nat := 0x10000
private def v3SmallSlabLen : Nat := 524288
private def v3MedSlabLen : Nat := 1048576
private def v3BigSlabLen : Nat := 3145728
private def v3InAddr : Nat := 0x2000_0000
private def v3RoBaseNat : Nat := 0x1000_0000

private def materializeV3Ro (mod : LeanQbe.T.Module) :
    IO (List UInt8 × List FastInterp.RoEntry) := do
  let (roBA, symMap, _) ← match FastInterp.materializeRodataBytes mod
      (UInt64.ofNat v3RoBaseNat) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes failed: {e}")
  return (roBA.data.toList, symMap)

private def compileV3Prog (mod : LeanQbe.T.Module) :
    IO (FastInterp.Prog × List UInt8 × List FastInterp.RoEntry) := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt mod
      (roBase := UInt64.ofNat v3RoBaseNat) with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed: {repr e}")
  let (roBs, symMap) ← materializeV3Ro mod
  return (prog, roBs, symMap)

private def runSingleFileV3Budget (prog : FastInterp.Prog) (baseMem : Mem 64)
    (slabLen : Nat) (fileBA : ByteArray) (budgetPacked : Nat := 0)
    (stepCap : Nat := 60000000) : IO RunV3Result := do
  let fileBs := fileBA.data.toList
  let m0 := (baseMem.union (fileBs.At (BitVec.ofNat 64 v3InAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 v3AuxAddr))
  let (entry, args) : String × List UInt64 :=
    if budgetPacked == 0 then
      ("lk_sf_v3_check_single_file_std3",
        [ UInt64.ofNat v3SlabAddr, UInt64.ofNat slabLen, UInt64.ofNat v3InAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat v3AuxAddr ])
    else
      ("lk_sf_v3_check_single_file_std3_budget",
        [ UInt64.ofNat v3SlabAddr, UInt64.ofNat slabLen, UInt64.ofNat v3InAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat v3AuxAddr, UInt64.ofNat budgetPacked ])
  let t0 ← IO.monoMsNow
  match FastInterp.AVM.run prog stepCap (FastInterp.AVM.init prog entry args m0) with
  | .done vs mF =>
    let t1 ← IO.monoMsNow
    let [rc] := vs | throw (IO.userError s!"{entry} arity mismatch")
    return { rc := rc.toNat, hits := readU64Mem mF (BitVec.ofNat 64 v3AuxAddr)
           , leaked := readU64Mem mF (BitVec.ofNat 64 (v3SlabAddr + 1576)), elapsedMs := t1 - t0 }
  | .outOfFuel =>
    let t1 ← IO.monoMsNow
    return { rc := 99, hits := 0, leaked := 0, elapsedMs := t1 - t0 }
  | .trap => throw (IO.userError s!"AVM {entry} trapped (len={fileBA.size})")

private def measureBudgetHwm (prog : FastInterp.Prog) (baseMem : Mem 64)
    (slabLen : Nat) (fileBA : ByteArray) (hints : Array (Nat × Nat) := #[])
    (maxFuel : Nat := 256) (stepCap : Nat := 60000000) : IO (Nat × Nat) := do
  for (hFl, hRd) in hints do
    if hRd >= 1 && hRd <= 128 && hFl >= 1 && hFl <= maxFuel then
      let rOk ← runSingleFileV3Budget prog baseMem slabLen fileBA ((hRd <<< 32) ||| hFl) stepCap
      if rOk.rc == 0 then
        let rdTight ←
          if hRd == 1 then pure true
          else do
            let r ← runSingleFileV3Budget prog baseMem slabLen fileBA
              (((hRd - 1) <<< 32) ||| maxFuel) stepCap
            pure (r.rc != 0)
        if rdTight then
          let flTight ←
            if hFl == 1 then pure true
            else do
              let r ← runSingleFileV3Budget prog baseMem slabLen fileBA
                ((128 <<< 32) ||| (hFl - 1)) stepCap
              pure (r.rc != 0)
          if flTight then return (hFl, hRd)
  let mut rdLo : Nat := 1; let mut rdHi : Nat := 128; let mut step : Nat := 1
  while step < 128 do
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((step <<< 32) ||| maxFuel) stepCap
    if r.rc == 0 then rdHi := step; break
    else rdLo := step + 1; step := min 128 (step * 2)
  while rdLo < rdHi do
    let mid := (rdLo + rdHi) / 2
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((mid <<< 32) ||| maxFuel) stepCap
    if r.rc == 0 then rdHi := mid else rdLo := mid + 1
  let mut flLo : Nat := 1; let mut flHi : Nat := maxFuel
  step := 1
  while step < maxFuel do
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((128 <<< 32) ||| step) stepCap
    if r.rc == 0 then flHi := step; break
    else flLo := step + 1; step := min maxFuel (step * 2)
  while flLo < flHi do
    let mid := (flLo + flHi) / 2
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((128 <<< 32) ||| mid) stepCap
    if r.rc == 0 then flHi := mid else flLo := mid + 1
  return (flLo, rdLo)

private def bisectFirstFailureV3 (prog : FastInterp.Prog) (smallMem bigMem : Mem 64)
    (units : Array DeclUnit) (fullRes : RunV3Result)
    (memoRef : IO.Ref (Std.HashMap (Array Name) RunV3Result))
    (blockerHints : Array Name := #[]) (forceBisect : Bool := false) :
    IO (Option (Nat × DeclUnit × RunV3Result)) := do
  if !forceBisect && fullRes.rc == 0 then return none
  let checkK (k : Nat) : IO RunV3Result := do
    let pref := units.extract 0 k
    let key := pref.map (·.repName)
    if let some cached := (← memoRef.get)[key]? then
      return cached
    let (bs, _) ← IO.ofExcept (encodeUnitsToLksf pref true true)
    let r ←
      if bs.size > 40000 then
        runSingleFileV3Budget prog bigMem v3BigSlabLen bs 0 12000000
      else
        runSingleFileV3Budget prog smallMem v3SmallSlabLen bs 0 12000000
    memoRef.modify (·.insert key r)
    return r
  let mut lo : Nat := 1; let mut hi : Nat := units.size
  let mut failRes := fullRes
  -- Fast exact hint: check earliest known blocker declaration in `units` first (<= 2 probes).
  let mut hintIdx? : Option Nat := none
  for i in [:units.size] do
    if let some u := units[i]? then
      if blockerHints.contains u.repName then
        hintIdx? := some i
        break
  if let some j := hintIdx? then
    let rFail ← checkK (j + 1)
    if rFail.rc != 0 then
      hi := j + 1; failRes := rFail
      if j == 0 then
        lo := 1
      else
        let rPrev ← checkK j
        if rPrev.rc == 0 then
          lo := j + 1
        else
          hi := j; failRes := rPrev
    else
      lo := j + 2
  if lo < hi then
    let mut step : Nat := max lo 8
    while step < hi do
      let r ← checkK step
      if r.rc == 0 then lo := step + 1; step := step * 2
      else hi := step; failRes := r; break
  while lo < hi do
    let mid := (lo + hi) / 2
    let r ← checkK mid
    if r.rc == 0 then lo := mid + 1 else hi := mid; failRes := r
  if lo != hi || failRes.rc == 0 then failRes ← checkK lo
  let some u := units[lo - 1]? | return none
  return some (lo - 1, u, failRes)

/-! ## 5. Suite 0 (Repo Kissat Inventory), Suite 1 (Live Circuits) & Suite 2 (Repo Closures) -/

private def hasKissatMarker (src : String) : Bool :=
  (src.splitOn "bv_decide_qbe").length > 1 ||
  (src.splitOn "bvSolveBuf").length > 1 ||
  (src.splitOn "bv_solve_bytes_buf").length > 1 ||
  (src.splitOn "KissatWitness").length > 1 ||
  (src.splitOn "BvSolveInKernelBridge").length > 1 ||
  (src.splitOn "LeanQbe.T.Examples.Kissat").length > 1

private partial def countKissatLeanFilesIn (dir : System.FilePath) (depth : Nat := 4) :
    IO (Nat × Nat) := do
  if !(← dir.pathExists) then return (0, 0)
  let entries ← dir.readDir
  let mut totalLean : Nat := 0
  let mut kissatLean : Nat := 0
  for e in entries do
    let p := e.path
    if (← p.isDir) then
      let fn := e.fileName
      if depth > 0 && fn != ".lake" && fn != ".git" then
        let (t, k) ← countKissatLeanFilesIn p (depth - 1)
        totalLean := totalLean + t; kissatLean := kissatLean + k
    else if e.fileName.endsWith ".lean" then
      totalLean := totalLean + 1
      let txt ← IO.FS.readFile p
      if hasKissatMarker txt then
        kissatLean := kissatLean + 1
  return (totalLean, kissatLean)

private def runSuite0RepoKissatInventory : IO Unit := do
  IO.println "=== SUITE 0: LIVE REPO KISSAT-USING FILE INVENTORY ==="
  let roots : List (String × System.FilePath × Nat) :=
    [ ("bv_decide_qbe/BvDecideQbe", "bv_decide_qbe/BvDecideQbe", 3)
    , ("bv_decide_qbe/BvDecideQbeTest", "bv_decide_qbe/BvDecideQbeTest", 2)
    , ("LeanQbe/Claims", "LeanQbe/Claims", 3)
    , ("LeanQbe/T/Examples/Bitblast", "LeanQbe/T/Examples/Bitblast", 3)
    , ("LeanQbe/T/Examples/Native", "LeanQbe/T/Examples/Native", 2)
    , ("LeanQbe/T/Examples/LeanKernel/SingleFile", "LeanQbe/T/Examples/LeanKernel/SingleFile", 2)
    , ("LeanQbe/T/Examples/Kissat", "LeanQbe/T/Examples/Kissat", 4)
    , ("LeanQbe/T/Examples/Cec", "LeanQbe/T/Examples/Cec", 3)
    , ("LeanQbe/T/Amd64/Examples", "LeanQbe/T/Amd64/Examples", 2)
    , ("LeanQbe/T/Arm64/Examples", "LeanQbe/T/Arm64/Examples", 2)
    , ("LeanQbeTest/T", "LeanQbeTest/T", 2) ]
  let mut sumLean : Nat := 0
  let mut sumKissat : Nat := 0
  for (lbl, dir, d) in roots do
    let (tot, kis) ← countKissatLeanFilesIn dir d
    sumLean := sumLean + tot; sumKissat := sumKissat + kis
    IO.println s!"  [inv] {lbl}: kissat_files={kis}/{tot}"
    if kis == 0 then
      throw (IO.userError s!"Suite 0 inventory: expected >= 1 Kissat-using .lean file in {lbl}")
  IO.println s!"  SUITE 0 SUMMARY: roots={roots.length} kissat_files={sumKissat}/{sumLean}"

private def runSuite1InKernelCircuits (prog : FastInterp.Prog) (memNb4 medNb4 memNb5 : Mem 64) :
    IO Unit := do
  IO.println "=== SUITE 1: LIVE KERNELV3 bv_decide_qbe.inKernel SWEEP (22 CIRCUITS + BUNDLE) ==="
  let cfgBs := kissatFuelBytes
  let mut unsatClaims : List (String × List UInt8 × List UInt8 × Nat × Nat) := []
  let mut passCnt : Nat := 0; let mut satCnt : Nat := 0
  for tc in sweepBvCases do
    let some ws := BVProg.encode tc.expr | throw (IO.userError s!"encode failed: {tc.name}")
    let progBs := BVProg.wordsToBytesLE ws
    let workCap : Nat := if tc.bits >= 64 then 524288 else 262144
    let (useMem, useSlab) :=
      if tc.bits >= 64 then (medNb4, v3MedSlabLen) else (memNb4, v3SmallSlabLen)
    let (lksfNb4, declCnt, maxDepth) :=
      mkNb4UnivLksfStream [(s!"thm_{tc.name}", progBs, cfgBs, workCap, 20)]
    let res ← runSingleFileV3Budget prog useMem useSlab ⟨lksfNb4.toArray⟩ 0 400000000
    IO.println s!"  [nb4 v3] {tc.name} ({tc.bits}b, expectUnsat={tc.expectUnsat}): \
      bvp1={progBs.length}B decls={declCnt} max_depth={maxDepth} work={workCap}B rc={res.rc} \
      hits={res.hits} leaked={res.leaked} {res.elapsedMs}ms"
    if res.leaked != 0 || res.hits != 1 then
      throw (IO.userError s!"{tc.name}: hits={res.hits} leaked={res.leaked}")
    if declCnt != 10 || maxDepth < 4 then
      throw (IO.userError s!"{tc.name}: unexpected decls={declCnt} maxDepth={maxDepth}")
    if tc.expectUnsat then
      if res.rc != 0 then throw (IO.userError s!"{tc.name}: UNSAT expected rc=0, got {res.rc}")
      unsatClaims := unsatClaims ++ [(s!"thm_{tc.name}", progBs, cfgBs, workCap, 20)]
      passCnt := passCnt + 1
    else
      if res.rc != 3 then throw (IO.userError s!"{tc.name}: SAT expected rc=3, got {res.rc}")
      satCnt := satCnt + 1

  -- Single-file 10-theorem diverse bundle (4..64-bit, `hits == 10`, `rc == 0`, `leaked == 0`).
  let bundleSet : List String :=
    [ "thm_rca_eq_add_8", "thm_cla_eq_add_8", "thm_csel_eq_add_8", "thm_cskip_eq_add_8"
    , "thm_brent_kung_eq_add_8", "thm_rca_eq_add_16", "thm_demorgan_32", "thm_shift_mask_32"
    , "thm_demorgan_64", "thm_unit_d6_multi_var_4" ]
  let bundleClaims := unsatClaims.filter fun c => bundleSet.contains c.1
  let (lksfBundle, bundleDecls, bundleDepth) := mkNb4UnivLksfStream bundleClaims
  let bundleBA : ByteArray := ⟨lksfBundle.toArray⟩
  let rB ← runSingleFileV3Budget prog medNb4 v3MedSlabLen bundleBA 0 800000000
  let some rcaCase := sweepBvCases.find? (·.name == "rca_eq_add_8")
    | throw (IO.userError "missing rca_eq_add_8")
  let some rcaWs := BVProg.encode rcaCase.expr | throw (IO.userError "encode rca failed")
  let (rcaLksf, _, _) :=
    mkNb4UnivLksfStream [("thm_rca_hwm", BVProg.wordsToBytesLE rcaWs, cfgBs, 262144, 20)]
  let (bFl, bRd) ← measureBudgetHwm prog memNb4 v3SmallSlabLen ⟨rcaLksf.toArray⟩
    #[(43, 8), (14, 5), (50, 9)] 256 200000000
  IO.println s!"  [nb4 {bundleClaims.length}-thm bundle] bytes={bundleBA.size} decls={bundleDecls} \
    max_depth={bundleDepth} rc={rB.rc} hits={rB.hits} leaked={rB.leaked} \
    single_hwm=(fuel={bFl}, rec_depth={bRd}) {rB.elapsedMs}ms"
  if bundleClaims.length != 10 then
    throw (IO.userError s!"expected 10 bundle claims, got {bundleClaims.length}")
  if rB.rc != 0 || rB.hits != bundleClaims.length || rB.leaked != 0 ||
      bundleDecls != 9 + bundleClaims.length then
    throw (IO.userError
      s!"{bundleClaims.length}-thm bundle failed: rc={rB.rc} hits={rB.hits} leaked={rB.leaked}")

  -- `nb5` (`evalNativeBinRc` symbol-arg form) spot checks across UNSAT + SAT.
  let workCap5 : Nat := 262144
  for targetName in ["rca_eq_add_8", "cla_eq_add_8", "demorgan_32", "sat_cla_bug_8"] do
    let some tc := sweepBvCases.find? (·.name == targetName)
      | throw (IO.userError s!"missing {targetName}")
    let some ws := BVProg.encode tc.expr | throw (IO.userError "encode failed")
    let (lksf5, d5, md5) :=
      mkNb5UnivLksfStream s!"thm5_{tc.name}" (BVProg.wordsToBytesLE ws) cfgBs workCap5 20
    let r5 ← runSingleFileV3Budget prog memNb5 v3SmallSlabLen ⟨lksf5.toArray⟩ 0 400000000
    IO.println s!"  [nb5 v3] {tc.name}: decls={d5} max_depth={md5} rc={r5.rc} \
      hits={r5.hits} leaked={r5.leaked} {r5.elapsedMs}ms"
    if r5.leaked != 0 || r5.hits != 1 || d5 != 9 then
      throw (IO.userError s!"nb5 {tc.name}: decls={d5} hits={r5.hits} leaked={r5.leaked}")
    if tc.expectUnsat && r5.rc != 0 then
      throw (IO.userError s!"nb5 {tc.name}: expected rc=0, got {r5.rc}")
    if !tc.expectUnsat && r5.rc != 3 then
      throw (IO.userError s!"nb5 {tc.name}: expected rc=3, got {r5.rc}")
  IO.println s!"  SUITE 1 SUMMARY: unsat_pass={passCnt} sat_rej={satCnt} bundle_hits={rB.hits}"

private def runSuite2RepoKissatClosures (env privEnv : Environment) (prog : FastInterp.Prog)
    (smallMem bigMem : Mem 64) : IO Unit := do
  IO.println "=== SUITE 2: LIVE KERNELV3 LKSF v2 REPO KISSAT CLOSURE & BLOCKER SWEEP ==="
  let targets : List (String × Environment × List Name × Bool) :=
    [ ("Claims.Core.Bitblast.u32OfBytesLE_def", privEnv,
        [``LeanQbe.Claims.Core.Bitblast.u32OfBytesLE_def], false)
    , ("Claims.Core.Bitblast.wordsToBytesLE_cons_def", privEnv,
        [``LeanQbe.Claims.Core.Bitblast.wordsToBytesLE_cons_def], false)
    , ("Claims.Core.Bitblast.parse_sampleFalse_accept", privEnv,
        [``LeanQbe.Claims.Core.Bitblast.parse_sampleFalse_accept], false)
    , ("Claims.Core.Bitblast.parse_truncated_reject", privEnv,
        [``LeanQbe.Claims.Core.Bitblast.parse_truncated_reject], false)
    , ("Claims.Core.Bitblast.parse_wordsToBytesLE", privEnv,
        [``LeanQbe.Claims.Core.Bitblast.parse_wordsToBytesLE], false)
    , ("Claims.Core.Bitblast.unsat_of_verifyBVExprWith", privEnv,
        [``LeanQbe.Claims.Core.Bitblast.unsat_of_verifyBVExprWith], false)
    , ("KissatWitness.kissatFuelBytes_length", privEnv,
        [``kissatFuelBytes_length], false)
    , ("KissatWitness.kissatFuelBytes_decode", privEnv,
        [``kissatFuelBytes_decode], false)
    , ("KissatWitness.kissatUnsatProgBytes_parse", privEnv,
        [``kissatUnsatProgBytes_parse], false)
    , ("BVProgInitBridge.wordsToBytesLE_eq", privEnv,
        [``LeanQbe.T.Examples.Bitblast.Ref.BVProgInit.wordsToBytesLE_eq], false)
    , ("Kissat.Spec.ArrayFieldTag", privEnv,
        [``LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag], false)
    , ("BvSolveInKernelBridge.unpackWordsLE_packWordsLE", privEnv,
        [``unpackWordsLE_packWordsLE], false)
    , ("BvSolveInKernelBridge.bvSolve_qbe3WpSingleton_of_packed_len", privEnv,
        [``bvSolve_qbe3WpSingleton_of_packed_len], false)
    , ("BvSolveInKernelBridge.bvSolveBufPost_packed_of_evalNativeBinRc_eq_20", privEnv,
        [``bvSolveBufPost_packed_of_evalNativeBinRc_eq_20], false)
    , ("BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed", privEnv,
        [``unsat_of_evalNativeBinRc_eq_20_packed], false)
    , ("NativeBinCb.evalNativeBinRc_eq_fst", privEnv,
        [``evalNativeBinRc_eq_fst], false)
    , ("Bitblast.BVProgInit.bvpMagic", env,
        [``BVProgInit.bvpMagic], true)
    , ("Bitblast.BVProgInit.bvpVersion", env,
        [``BVProgInit.bvpVersion], true) ]
  let mut hwmHints : Array (Nat × Nat) := #[(14, 5), (50, 9), (50, 8)]
  let mut passN : Nat := 0
  let mut blockerCounts : Std.HashMap String Nat := {}
  let mut blockerHints : Array Name := #[]
  let memoRef ← IO.mkRef ({} : Std.HashMap (Array Name) RunV3Result)
  for (label, useEnv, tgs, mustPass) in targets do
    let (units, capped) ← IO.ofExcept (collectClosure useEnv tgs 1600)
    let feat := scanClosureFeatures units
    let oversized : Bool := capped || decide (units.size > 1600)
    let encUnits := if oversized then units.extract 0 256 else units
    let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf encUnits true true)
    let res ←
      if oversized || bs.size > 150000 then
        pure { rc := 15, hits := 0, leaked := 0, elapsedMs := 0 : RunV3Result }
      else
        let (useMem, useSlab, useCap) :=
          if bs.size > 40000 then (bigMem, v3BigSlabLen, 40000000)
          else (smallMem, v3SmallSlabLen, 40000000)
        runSingleFileV3Budget prog useMem useSlab bs 0 useCap
    if res.leaked != 0 then
      throw (IO.userError s!"{label}: memory leak detected ({res.leaked}) rc={res.rc}")
    if res.rc == 0 then
      passN := passN + 1
      let (useMem, useSlab) :=
        if bs.size > 40000 then (bigMem, v3BigSlabLen) else (smallMem, v3SmallSlabLen)
      let (flHwm, rdHwm) ← measureBudgetHwm prog useMem useSlab bs hwmHints
      if !hwmHints.contains (flHwm, rdHwm) then hwmHints := hwmHints.push (flHwm, rdHwm)
      IO.println s!"  PASS {label}: decls={units.size} exprs={encSt.exprs.size} \
        max_depth={encSt.maxExprDepth} bytes={bs.size} rc=0 hits={res.hits} leaked=0 \
        hwm=(fuel={flHwm}, rd={rdHwm}) {res.elapsedMs}ms"
    else
      if mustPass then
        throw (IO.userError
          s!"Expected PASS on {label}, got rc={res.rc} ({decodeKernelErr res.rc})")
      let fb := oversized || bs.size > 150000
      match ← bisectFirstFailureV3 prog smallMem bigMem units res memoRef blockerHints
          (forceBisect := fb) with
      | none => throw (IO.userError s!"Inconsistent bisect on {label}")
      | some (idx, failU, fRes) =>
        if fRes.leaked != 0 then
          throw (IO.userError s!"{label}: bisect leak ({fRes.leaked})")
        if !blockerHints.contains failU.repName then
          blockerHints := blockerHints.push failU.repName
        let bClass := classifyStageBlocker fRes.rc failU
        blockerCounts := blockerCounts.insert bClass (blockerCounts.getD bClass 0 + 1)
        let capTag := if capped then "+" else ""
        IO.println s!"  BLOCKER {label}: decls={units.size}{capTag} exprs={encSt.exprs.size} \
          max_depth={encSt.maxExprDepth} bytes={bs.size} full_rc={res.rc} \
          first_fail=[{idx}/{units.size}{capTag}] decl={failU.repName} ({failU.kindTag}) \
          rc={fRes.rc}({decodeKernelErr fRes.rc}) class={bClass} \
          static=(nested={feat.nNestedInd}, mutInd={feat.nMutualInd}, opq={feat.nOpaques}, \
          quot={feat.nQuots}, nonStd3Ax={feat.nNonStd3Ax}, nb={feat.nEvalNativeBin}) \
          {res.elapsedMs}ms"
  let histStr := String.intercalate ", " <|
    blockerCounts.toList.map fun (k, v) => s!"{k}:{v}"
  IO.println s!"  SUITE 2 SUMMARY: total={targets.length} pass={passN} \
    blocked={targets.length - passN} blockers=[{histStr}]"

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let (prog, memNb4, medNb4, bigNb4, memNb5) ← do
    let allFns := lkSfV3FullMod.fns ++ bvSolveBufUnit.mod.fns
    let roEntry : NativeBinTableEntry :=
      { roNameSym := "lk_sf_v3_sweep_ro_bv_solve"
      , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
      , fnSym := "bv_solve_bytes_buf"
      , maxWorkCap := 1048576
      , outLen := 0 }
    let mkRo (mv : List UInt8) :=
      mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] (padMvBytes mv)
    let modNb4 : LeanQbe.T.Module :=
      { fns := allFns, externs := [], exits := [], rodata := mkRo mkNb4UnivPinsBlob }
    let (prog, roNb4, symsNb4) ← compileV3Prog modNb4
    let (roNb5, symsNb5) ← materializeV3Ro { modNb4 with rodata := mkRo mkNb5UnivPinsBlob }
    if symsNb4 != symsNb5 then
      throwError "rodata symbol layout mismatch across padded builtinMv blobs"
    let smallSlab : Mem 64 :=
      (List.replicate v3SmallSlabLen (0 : UInt8)).At (BitVec.ofNat 64 v3SlabAddr)
    let medSlab : Mem 64 :=
      (List.replicate v3MedSlabLen (0 : UInt8)).At (BitVec.ofNat 64 v3SlabAddr)
    let bigSlab : Mem 64 :=
      (List.replicate v3BigSlabLen (0 : UInt8)).At (BitVec.ofNat 64 v3SlabAddr)
    let roAddr := BitVec.ofNat 64 v3RoBaseNat
    pure (prog, smallSlab.union (roNb4.At roAddr), medSlab.union (roNb4.At roAddr),
      bigSlab.union (roNb4.At roAddr), smallSlab.union (roNb5.At roAddr))
  let privMods : Array Name :=
    #[ `LeanQbe.Claims.Core.Bitblast
     , `LeanQbe.T.Examples.Bitblast.Ref.BVProg
     , `LeanQbe.T.Examples.Bitblast.Ref.Aig
     , `LeanQbe.T.Examples.Bitblast.Ref.Tseitin
     , `LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
     , `LeanQbe.T.Examples.Kissat.Spec.Core
     , `LeanQbe.T.Examples.Native.NativeBvSolveProc
     , `LeanQbe.T.Examples.Native.BvSolveInKernelBridge
     , `LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
     , `LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb ]
  let privEnv ← loadPrivateEnv privMods
  runSuite0RepoKissatInventory
  runSuite1InKernelCircuits prog memNb4 medNb4 memNb5
  runSuite2RepoKissatClosures env privEnv prog memNb4 bigNb4
  IO.println "SF_E6_V3_REPO_KISSAT_SWEEP_ALL_PASSED"

end

end LeanQbeTest.T.Lk4fSfV3RepoKissatSweepTest
