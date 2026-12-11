/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.MemSoaKernel
import LeanQbe.T.FastInterp.MemSoaKernelLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64StdKernel
import LeanQbe.T.FastInterp.Pack64StdKernelLemmas
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.MemSoaKernel
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64StdKernel
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# FastInterp `MemSoaKernel` Unit, Live-Arisca, Parity & Axiom Tests (`FastInterpMemSoaKernelTest`)

M6 private-import leaf test verifying `LeanQbe.T.FastInterp.MemSoaKernel` and
`LeanQbe.T.FastInterp.MemSoaKernelLemmas`:
1. `#assert_std3` & `#guard_msgs in #print axioms` (`<= std3`, `0` sorry, `0` unsafe) across all
   public `MemSoaKernel` and `MemSoaKernelLemmas` definitions and theorems.
2. Live Arisca `fn[24]` (`ar_merge_products`, 4-stream `.w4/.w8/.w8/.w8` dual-index rotated copy
   loop) recognition & `checkMemSoaSideTable` validation across RB64 `compileModuleToVM`, Legacy
   `fiPrepass ariscaFiPlan ariscaFiMod`, and `fiPrepassNoInl ariscaModule`, plus `0` false positives
   on `ar_compact` outer branchy loop and `UnionFind`.
3. Bit-exact differential parity (`AVM.step` == `execMemSoaFrame` == `execMemSoaHi` ==
   `execMemSoaHiCPS`) on live Arisca `fn[24]` and synthetic `2..4`-stream loops (top-tested &
   rotated, grouped & interleaved, pointer / displaced / scaled-indexed), plus non-overlap fallback
   and negative validator checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpMemSoaKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.UnionFind
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Compile-Time Axiom & Purity Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.soaByteLenU64_toNat
#assert_std3 LeanQbe.T.FastInterp.soaRangesDisjointU64_spec
#assert_std3 LeanQbe.T.FastInterp.soaSelfOkU64_spec
#assert_std3 LeanQbe.T.FastInterp.soaPairOkU64_spec
#assert_std3 LeanQbe.T.FastInterp.checkMemSoaAt
#assert_std3 LeanQbe.T.FastInterp.recognizeProgMemSoa
#assert_std3 LeanQbe.T.FastInterp.checkMemSoaSideTable
#assert_std3 LeanQbe.T.FastInterp.soaStreamDesc_eq_of_beq
#assert_std3 LeanQbe.T.FastInterp.memSoaDesc_eq_of_beq
#assert_std3 LeanQbe.T.FastInterp.validateMemSoaState_props
#assert_std3 LeanQbe.T.FastInterp.checkMemSoaSideTable_sound
#assert_std3 LeanQbe.T.FastInterp.soaTargetByte_at_src
#assert_std3 LeanQbe.T.FastInterp.soaTargetByte_zeros
#assert_std3 LeanQbe.T.FastInterp.checkStdKernelWord_memSoa

/-- info:
'LeanQbe.T.FastInterp.runMemCpyU_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runMemCpyU_size

/-- info:
'LeanQbe.T.FastInterp.soaDescSlotsOkU_props' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.soaDescSlotsOkU_props

/-- info:
'LeanQbe.T.FastInterp.execMemSoaHi_fallback_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execMemSoaHi_fallback_eq

/-- info:
'LeanQbe.T.FastInterp.execMemSoaHiCPS_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execMemSoaHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.checkMemSoaAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemSoaAt_sound

/-- info:
'LeanQbe.T.FastInterp.checkMemSoaAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemSoaAt_packedStepRel_sound

/-- info:
'LeanQbe.T.FastInterp.checkMemSoaAt_vmStepSafe_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemSoaAt_vmStepSafe_sound

/-- info:
'LeanQbe.T.FastInterp.checkStdKernelWord_memSoa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkStdKernelWord_memSoa

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbStd_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbStd_sound

/-- info:
'LeanQbe.T.FastInterp.stepPackStdMemSoaK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackStdMemSoaK

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbStdK_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbStdK_spec

/-! ## 2. Compilation & Differential Parity Helpers -/

private def compileLegacyPlan (plan : InlPlan) (M : Module) : Option Prog :=
  match FastInterp.compile (fiPrepass plan M) with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def compileLegacyNoInl (M : Module) : Option Prog :=
  match FastInterp.compile (fiPrepassNoInl M) with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def compileRB64Plan (plan : InlPlan) (M : Module) : Option Prog :=
  match RB64.compileModuleToVM (fiPrepass plan M) with
  | .error _ => none
  | .ok cp => some cp.optLir

private def ufMod : Module := { fns := ufFns, externs := [], exits := [] }

private def mkPatternBA (sz : Nat) (seed : Nat := 41) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity sz
  for i in [:sz] do
    ba := ba.push (UInt8.ofNat ((i * 17 + seed) % 251 + 1))
  return ba

private def stepAVMUntil (P : Prog) (stopPC : Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if s.pc == stopPC then some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntil P stopPC fuel' s'
      | _ => none

private def liveFrameEq (ns : Nat) (exitLive : Array Bool) (fA fB : List UInt64) : Bool :=
  (List.range ns).all fun s =>
    !(exitLive.getD s false) || fA.getD s 0 == fB.getD s 0

private def execSoaHiOpt (d : MemSoaDesc) (hi mem : ByteArray) : Option (ByteArray × ByteArray) :=
  if h : hi.size < USize.size then
    match execMemSoaHi d hi mem h with
    | .ok () hi' mem' => some (hi', mem')
    | .fallback _ _ => none
  else none

private def execSoaCPSOpt (d : MemSoaDesc) (hi mem : ByteArray) : Option (ByteArray × ByteArray) :=
  if h : hi.size < USize.size then
    execMemSoaHiCPS d hi mem h
      (fun hi' mem' _ => some (hi', mem'))
      (fun _ _ _ => none)
  else none

private def checkSoaFallbackClean (d : MemSoaDesc) (initFrame : List UInt64)
    (initMem : ByteArray) : Bool :=
  let hi0 := frameToHi initFrame
  if h : hi0.size < USize.size then
    let ok1 := match execMemSoaHi d hi0 initMem h with
      | .fallback hi' mem' => hi' == hi0 && mem' == initMem
      | .ok () _ _ => false
    let ok2 := execMemSoaHiCPS d hi0 initMem h
      (fun _ _ _ => false)
      (fun hi' mem' _ => hi' == hi0 && mem' == initMem)
    ok1 && ok2 && (execMemSoaFrame d initFrame initMem).isNone
  else false

private def checkSoaDifferential (P : Prog) (fn : FnInfo) (d : MemSoaDesc)
    (initFrame : List UInt64) (initMem : ByteArray) (fuel : Nat := 30000) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let exitLive := liveIn.getD d.exitOff #[]
  let hi0 := frameToHi initFrame
  match execMemSoaFrame d initFrame initMem, execSoaHiOpt d hi0 initMem,
      execSoaCPSOpt d hi0 initMem with
  | some (fK, memK), some (hiK, memHi), some (hiC, memCPS) =>
    let hiFrameK := hiToFrame hiK fn.numSlots.toNat
    let avm0 : AVM.State :=
      { pc := fn.entry.toNat + d.headerOff, frame := initFrame
      , retCount := 0, mem := baToMem64 initMem, stk := [] }
    match stepAVMUntil P (fn.entry.toNat + d.exitOff) fuel avm0 with
    | none => false
    | some avmEnd =>
      memK == memHi &&
      memHi == memCPS &&
      hiK == hiC &&
      hiFrameK == fK &&
      mem64MatchesBA avmEnd.mem memK &&
      liveFrameEq fn.numSlots.toNat exitLive fK avmEnd.frame
  | _, _, _ => false

private def setSlots (ns : Nat) (kvs : List (Slot × UInt64)) : List UInt64 :=
  kvs.foldl (fun f (s, v) => f.set s.toNat v) (List.replicate ns 0)

/-! ## 3. Live Arisca `fn[24]` (`ar_merge_products`) Recognition & Differential Parity -/

private def findMergeProductsSoa (P : Prog) : Option (Nat × FnInfo × MemSoaDesc) :=
  let entries := recognizeProgMemSoa P
  if !checkMemSoaSideTable P entries then none
  else
    entries.findSome? fun (fi, d) =>
      if P.fnNames[fi]? == some "ar_merge_products" then
        P.fns[fi]?.map fun fn => (fi, fn, d)
      else none

private def checkAriscaMergeDescShape (fi : Nat) (d : MemSoaDesc) : Bool :=
  fi == 24 &&
  d.numStreams == 4 &&
  (d.streamsList.map SoaStreamDesc.width) == [.w4, .w8, .w8, .w8] &&
  d.sDstIdx?.isSome &&
  d.idx32 == true &&
  d.isRotated == true &&
  d.inclusive == false

private def buildAriscaMergeFrame (ns : Nat) (d : MemSoaDesc)
    (i0 limVal dstIdx0 : UInt64) (srcBases dstBases : List UInt64) : List UInt64 :=
  let sDst := d.sDstIdx?.getD d.sIdx
  let limPair := match d.lim with | .slot sL => [(sL, limVal)] | .imm _ => []
  let streamPairs := (d.streamsList.zip (srcBases.zip dstBases)).flatMap
    fun (st, (sb, db)) => [(st.src.sBase, sb), (st.dst.sBase, db)]
  setSlots ns ([(d.sIdx, i0), (sDst, dstIdx0)] ++ limPair ++ streamPairs)

-- 3a. RB64 `compileModuleToVM` Arisca recognition (`fn[24]` `ld4x/st4x + 3×ld8x/st8x` loop)
#guard
  match compileRB64Plan ariscaFiPlan ariscaFiMod with
  | none => false
  | some P =>
    let entries := recognizeProgMemSoa P
    let noCompactFalsePos := entries.all fun (fi, _) => P.fnNames[fi]? != some "ar_compact"
    match findMergeProductsSoa P with
    | none => false
    | some (fi, fn, d) =>
      noCompactFalsePos &&
      checkAriscaMergeDescShape fi d &&
      d.headerOff < d.exitOff &&
      (extractSlice P.code fn).size > d.exitOff

/-- info: some (24, 1665, 190, 209, 1855, 1873) -/
#guard_msgs in
#eval match compileRB64Plan ariscaFiPlan ariscaFiMod >>= findMergeProductsSoa with
  | none => none
  | some (fi, fn, d) =>
    some (fi, fn.entry.toNat, d.headerOff, d.exitOff,
      fn.entry.toNat + d.headerOff, fn.entry.toNat + d.exitOff - 1)

-- 3b. Legacy `FastInterp.compile (fiPrepass ariscaFiPlan ariscaFiMod)` Arisca recognition
#guard
  match compileLegacyPlan ariscaFiPlan ariscaFiMod with
  | none => false
  | some P =>
    let entries := recognizeProgMemSoa P
    let noCompactFalsePos := entries.all fun (fi, _) => P.fnNames[fi]? != some "ar_compact"
    match findMergeProductsSoa P with
    | none => false
    | some (fi, _, d) =>
      noCompactFalsePos &&
      checkAriscaMergeDescShape fi d &&
      d.headerOff == 194 && d.exitOff == 213

-- 3c. `fiPrepassNoInl ariscaModule` recognition & `UnionFind` zero-false-positive check
#guard
  match compileLegacyNoInl ariscaModule, compileLegacyNoInl ufMod with
  | some pAr, some pUf =>
    (recognizeProgMemSoa pUf).isEmpty &&
    match findMergeProductsSoa pAr with
    | none => false
    | some (_, _, d) =>
      d.numStreams == 4 &&
      (d.streamsList.map SoaStreamDesc.width) == [.w4, .w8, .w8, .w8]
  | _, _ => false

-- 3d. Differential parity (`AVM.step` == `execMemSoaFrame` == `execMemSoaHi` == `execMemSoaHiCPS`)
-- on live Arisca `fn[24]` (`ar_merge_products`) across RB64 AND Legacy pipelines!
private def testAriscaMergeParity (P : Prog) : Bool :=
  match findMergeProductsSoa P with
  | none => false
  | some (_, fn, d) =>
    let ns := fn.numSlots.toNat
    let mem0 := mkPatternBA 8192 53
    let srcB : List UInt64 := [0x0000, 0x0400, 0x0c00, 0x1400]
    let dstB : List UInt64 := [0x0200, 0x0800, 0x1000, 0x1800]
    -- n = 1 (`i0 = 7, lim = 8, o0 = 2`)
    let f1 := buildAriscaMergeFrame ns d 7 8 2 srcB dstB
    -- n = 17 (`i0 = 3, lim = 20, o0 = 11`)
    let f17 := buildAriscaMergeFrame ns d 3 20 11 srcB dstB
    -- n = 95 (`i0 = 5, lim = 100, o0 = 3`)
    let f95 := buildAriscaMergeFrame ns d 5 100 3 srcB dstB
    -- In-place self-copy (`dst_k == src_k`, `o0 == i0 == 4`, `lim = 25`)
    let fSelf := buildAriscaMergeFrame ns d 4 25 4 srcB srcB
    -- Cross-stream overlap fallback (`dst[0]` aliases `src[1]`)
    let fAlias := buildAriscaMergeFrame ns d 0 16 0 [0x0000, 0x0200, 0x0c00, 0x1400]
      [0x0200, 0x0800, 0x1000, 0x1800]
    checkSoaDifferential P fn d f1 mem0 &&
    checkSoaDifferential P fn d f17 mem0 &&
    checkSoaDifferential P fn d f95 mem0 &&
    checkSoaDifferential P fn d fSelf mem0 &&
    checkSoaFallbackClean d fAlias mem0

#guard
  match compileRB64Plan ariscaFiPlan ariscaFiMod, compileLegacyPlan ariscaFiPlan ariscaFiMod with
  | some pRB, some pLeg => testAriscaMergeParity pRB && testAriscaMergeParity pLeg
  | _, _ => false

/-! ## 4. Synthetic `2..4`-Stream Coverage & Negative Validator Tests -/

private def mkSingleFnProg (numSlots : UInt16) (code : Array Instr) : Prog :=
  let fn : FnInfo :=
    { entry := 0, codeLen := UInt32.ofNat code.size
    , arity := 0, retCount := 0, numSlots := numSlots }
  { code := code, fns := #[fn], fnNames := #["test_fn"] }

-- 4a. Top-tested unrotated 2-stream (`w1` + `w8`, shared 64-bit `sIdx`, `n = 0, 1, 32`)
private def synthUnrot2Prog : Prog :=
  mkSingleFnProg 8 #[
    .juge 0 1 7,                        -- 0: if i >= lim goto 7
    .ld1x 6 2 0 0 0xff,                 -- 1: t6 = src0[i] (u8)
    .st1x 6 3 0 0,                      -- 2: dst0[i] = t6
    .ld8x 7 4 0 16 0xffffffffffffffff,  -- 3: t7 = *(u64*)(src1 + i*8 + 16)
    .st8x 7 5 0 24,                     -- 4: *(u64*)(dst1 + i*8 + 24) = t7
    .addI 0 0 1 0xffffffffffffffff,     -- 5: i = i + 1
    .jmp 0,                             -- 6: goto 0
    .ret 0                              -- 7: return i
  ]

#guard
  let entries := recognizeProgMemSoa synthUnrot2Prog
  checkMemSoaSideTable synthUnrot2Prog entries &&
  entries.size == 1 &&
  let (_, d) := entries[0]!
  let fn := synthUnrot2Prog.fns[0]!
  let mem0 := mkPatternBA 2048 71
  let mkF (i0 lim : UInt64) :=
    setSlots 8 [(0, i0), (1, lim), (2, 0x000), (3, 0x100), (4, 0x200), (5, 0x500)]
  d.numStreams == 2 && !d.isRotated && !d.idx32 && d.sDstIdx?.isNone &&
  checkSoaDifferential synthUnrot2Prog fn d (mkF 10 10) mem0 &&
  checkSoaDifferential synthUnrot2Prog fn d (mkF 10 4) mem0 &&
  checkSoaDifferential synthUnrot2Prog fn d (mkF 0 1) mem0 &&
  checkSoaDifferential synthUnrot2Prog fn d (mkF 2 34) mem0

-- 4b. Grouped-loads 3-stream rotated loop (`ld1x; ld4x; ld8x; st1x; st4x; st8x; addI; jult`)
private def synthGrouped3Prog : Prog :=
  mkSingleFnProg 12 #[
    .ld1x 8 2 0 0 0xff,                 -- 0
    .ld4x 9 4 0 0 0xffffffff,           -- 1
    .ld8x 10 6 0 0 0xffffffffffffffff,  -- 2
    .st1x 8 3 0 0,                      -- 3
    .st4x 9 5 0 0,                      -- 4
    .st8x 10 7 0 0,                     -- 5
    .addI 0 0 1 0xffffffffffffffff,     -- 6
    .jult 0 1 0,                        -- 7
    .ret 0                              -- 8
  ]

#guard
  let entries := recognizeProgMemSoa synthGrouped3Prog
  checkMemSoaSideTable synthGrouped3Prog entries &&
  entries.size == 1 &&
  let (_, d) := entries[0]!
  let fn := synthGrouped3Prog.fns[0]!
  let mem0 := mkPatternBA 2048 97
  let mkF (i0 lim : UInt64) := setSlots 12
    [(0, i0), (1, lim), (2, 0x000), (3, 0x080), (4, 0x100), (5, 0x200), (6, 0x300), (7, 0x500)]
  d.numStreams == 3 && d.isRotated &&
  (d.streamsList.map SoaStreamDesc.width) == [.w1, .w4, .w8] &&
  checkSoaDifferential synthGrouped3Prog fn d (mkF 0 1) mem0 &&
  checkSoaDifferential synthGrouped3Prog fn d (mkF 3 32) mem0

-- 4c. Displaced pointer (`shlI + addM + ld4d/st4d + ld8d/st8d`) 2-stream loop
private def synthDisp2Prog : Prog :=
  mkSingleFnProg 10 #[
    .shlI 6 0 2 0xffffffffffffffff,     -- 0
    .addM 7 2 6 0xffffffffffffffff,     -- 1
    .addM 8 3 6 0xffffffffffffffff,     -- 2
    .ld4d 9 7 8 0xffffffff,             -- 3
    .st4d 9 8 12,                       -- 4
    .shlI 6 0 3 0xffffffffffffffff,     -- 5
    .addM 7 4 6 0xffffffffffffffff,     -- 6
    .addM 8 5 6 0xffffffffffffffff,     -- 7
    .ld8d 9 7 16 0xffffffffffffffff,    -- 8
    .st8d 9 8 24,                       -- 9
    .addI 0 0 1 0xffffffffffffffff,     -- 10
    .jult 0 1 0,                        -- 11
    .ret 0                              -- 12
  ]

#guard
  let entries := recognizeProgMemSoa synthDisp2Prog
  checkMemSoaSideTable synthDisp2Prog entries &&
  entries.size == 1 &&
  let (_, d) := entries[0]!
  let fn := synthDisp2Prog.fns[0]!
  let mem0 := mkPatternBA 2048 113
  let f := setSlots 10 [(0, 1), (1, 20), (2, 0x000), (3, 0x100), (4, 0x200), (5, 0x400)]
  let fOob := setSlots 10 [(0, 0), (1, 400), (2, 0x000), (3, 0x100), (4, 0x200), (5, 0x400)]
  d.numStreams == 2 &&
  checkSoaDifferential synthDisp2Prog fn d f mem0 &&
  checkSoaFallbackClean d fOob mem0

-- 4d. Exact Round-81 4-stream scaled-indexed loop (`ld4x/st4x + 3×ld8x/st8x + 2×addI + jult`
-- at `+198..208`, `PC 1917..1927` when `entry = 1719`, 10 Pack64 words `+198..207`)
private def synthBlueprintAriscaIndexed4Prog : Prog :=
  let pre := Array.replicate 1719 (Instr.ret 0)
  let pad := Array.replicate 198 (Instr.mov 4 4)
  let loop : Array Instr := #[
    .ld4x 4 12 2 0 0xffffffff,          -- +198 (PC 1917)
    .st4x 4 15 0 0,                     -- +199 (PC 1918)
    .ld8x 6 19 2 0 0xffffffffffffffff,  -- +200 (PC 1919)
    .st8x 6 16 0 0,                     -- +201 (PC 1920)
    .ld8x 6 20 2 0 0xffffffffffffffff,  -- +202 (PC 1921)
    .st8x 6 17 0 0,                     -- +203 (PC 1922)
    .ld8x 3 21 2 0 0xffffffffffffffff,  -- +204 (PC 1923)
    .st8x 3 18 0 0,                     -- +205 (PC 1924)
    .addI 0 0 1 0xffffffff,             -- +206 (PC 1925)
    .addI 2 2 1 0xffffffff,             -- +207 (PC 1926, fused w/ jult in Pack64 -> 10 words)
    .jult 2 8 1917,                     -- +208 (PC 1927)
    .ret 0                              -- +209 (PC 1928)
  ]
  let fnBody := pad ++ loop
  let fn24 : FnInfo :=
    { entry := 1719, codeLen := UInt32.ofNat fnBody.size
    , arity := 0, retCount := 0, numSlots := 24 }
  { code := pre ++ fnBody, fns := #[fn24], fnNames := #["ar_merge_products_indexed4"] }

#guard
  let P := synthBlueprintAriscaIndexed4Prog
  let entries := recognizeProgMemSoa P
  checkMemSoaSideTable P entries &&
  entries.size == 1 &&
  let (_, d) := entries[0]!
  let fn := P.fns[0]!
  let mem0 := mkPatternBA 8192 67
  let srcB : List UInt64 := [0x0000, 0x0400, 0x0c00, 0x1400]
  let dstB : List UInt64 := [0x0200, 0x0800, 0x1000, 0x1800]
  let f25 := buildAriscaMergeFrame 24 d 5 30 3 srcB dstB
  d.headerOff == 198 && d.exitOff == 209 &&
  fn.entry.toNat + d.headerOff == 1917 &&
  d.numStreams == 4 && d.idx32 && d.isRotated && d.sDstIdx? == some 0 && d.sIdx == 2 &&
  (d.streamsList.map SoaStreamDesc.width) == [.w4, .w8, .w8, .w8] &&
  checkSoaDifferential P fn d f25 mem0

-- 4e. Negative validator & side-table rejection checks
-- (1) Single-stream loop rejected (`MemKernel` owns 1-stream loops)
private def neg1StreamProg : Prog :=
  mkSingleFnProg 6 #[
    .ld8x 4 2 0 0 0xffffffffffffffff,
    .st8x 4 3 0 0,
    .addI 0 0 1 0xffffffffffffffff,
    .jult 0 1 0,
    .ret 0
  ]

-- (2) 5-stream loop rejected (`2..4` stream cap)
private def neg5StreamProg : Prog :=
  mkSingleFnProg 14 #[
    .ld4x 12 2 0 0 0xffffffff, .st4x 12 3 0 0,
    .ld4x 12 4 0 0 0xffffffff, .st4x 12 5 0 0,
    .ld4x 12 6 0 0 0xffffffff, .st4x 12 7 0 0,
    .ld4x 12 8 0 0 0xffffffff, .st4x 12 9 0 0,
    .ld4x 12 10 0 0 0xffffffff, .st4x 12 11 0 0,
    .addI 0 0 1 0xffffffffffffffff,
    .jult 0 1 0,
    .ret 0
  ]

-- (3) Dead unstored load (`3` loads, `2` stores) rejected (`allLoadsUsed`)
private def negUnstoredLoadProg : Prog :=
  mkSingleFnProg 10 #[
    .ld4x 7 2 0 0 0xffffffff, .st4x 7 3 0 0,
    .ld4x 8 4 0 0 0xffffffff, .st4x 8 5 0 0,
    .ld4x 9 6 0 0 0xffffffff,
    .addI 0 0 1 0xffffffffffffffff,
    .jult 0 1 0,
    .ret 0
  ]

-- (4) Clobbered base pointer inside loop body rejected (`soaStreamInvariant`)
private def negBaseClobberProg : Prog :=
  mkSingleFnProg 8 #[
    .ld4x 6 2 0 0 0xffffffff, .st4x 6 3 0 0,
    .ld4x 7 4 0 0 0xffffffff, .st4x 7 5 0 0,
    .addI 3 3 4 0xffffffffffffffff,
    .addI 0 0 1 0xffffffffffffffff,
    .jult 0 1 0,
    .ret 0
  ]

-- (5) Mismatched destination indices (`dst0[o]` vs `dst1[i]`) rejected
private def negMismatchedDstIdxProg : Prog :=
  mkSingleFnProg 10 #[
    .ld4x 7 2 0 0 0xffffffff, .st4x 7 3 6 0,
    .ld4x 8 4 0 0 0xffffffff, .st4x 8 5 0 0,
    .addI 6 6 1 0xffffffffffffffff,
    .addI 0 0 1 0xffffffffffffffff,
    .jult 0 1 0,
    .ret 0
  ]

#guard
  (recognizeProgMemSoa neg1StreamProg).isEmpty &&
  (recognizeProgMemSoa neg5StreamProg).isEmpty &&
  (recognizeProgMemSoa negUnstoredLoadProg).isEmpty &&
  (recognizeProgMemSoa negBaseClobberProg).isEmpty &&
  (recognizeProgMemSoa negMismatchedDstIdxProg).isEmpty &&
  -- Tampered side-table descriptor rejected by `checkMemSoaSideTable`:
  let validEntries := recognizeProgMemSoa synthUnrot2Prog
  let (fi, d) := validEntries[0]!
  !checkMemSoaSideTable synthUnrot2Prog #[(fi, { d with idx32 := true })] &&
  !checkMemSoaSideTable synthUnrot2Prog #[(fi + 1, d)]

/-! ## 5. `Pack64` Opcode `130` (`subop = 10`) Wiring, `.p64` Codec & `runFastInterpPackedRc` -/

private def sampleSoaStdEntries : Array StdKernelEntry :=
  let sA : SoaStreamDesc :=
    { width := .w1
      src := { sBase := 2, sOff? := none, off32 := false, disp := 0 }
      dst := { sBase := 3, sOff? := some 4, off32 := true, disp := 16 } }
  let sB : SoaStreamDesc :=
    { width := .w4
      src := { sBase := 5, sOff? := some 6, off32 := false, disp := 8 }
      dst := { sBase := 7, sOff? := none, off32 := false, disp := 24 } }
  let sC : SoaStreamDesc :=
    { width := .w8
      src := { sBase := 8, sOff? := none, off32 := false, disp := 0 }
      dst := { sBase := 9, sOff? := none, off32 := false, disp := 64 } }
  let sD : SoaStreamDesc :=
    { width := .w8
      src := { sBase := 10, sOff? := some 11, off32 := true, disp := 128 }
      dst := { sBase := 12, sOff? := none, off32 := false, disp := 0 } }
  #[
    ⟨24, .memSoa {
      s0 := sA, s1 := sB, s2? := none, s3? := none
      sIdx := 0, sDstIdx? := none, lim := .imm 128
      inclusive := true, idx32 := false, isRotated := false
      headerOff := 4, bodyOff := 5, exitOff := 12 }⟩,
    ⟨24, .memSoa {
      s0 := sA, s1 := sB, s2? := some sC, s3? := none
      sIdx := 1, sDstIdx? := some 2, lim := .slot 3
      inclusive := false, idx32 := true, isRotated := true
      headerOff := 10, bodyOff := 10, exitOff := 22 }⟩,
    ⟨24, .memSoa {
      s0 := sB, s1 := sC, s2? := some sC, s3? := some sD
      sIdx := 2, sDstIdx? := some 0, lim := .slot 8
      inclusive := false, idx32 := true, isRotated := true
      headerOff := 194, bodyOff := 194, exitOff := 213 }⟩
  ]

private def codecRoundtripOk (xs : Array StdKernelEntry) : Bool :=
  let singleOk := xs.all fun e =>
    let ba := packStdKernelFlat e
    match decodeStdKernelEntry ba 0 with
    | some (e', oEnd) => e' == e && oEnd == ba.size
    | none => false
  let blob := xs.foldl encodeStdKernelEntry ByteArray.empty
  let batchOk := match decodeStdKernelsLoop blob xs.size 0 0 #[] with
    | some (ys, oEnd) => ys == xs && oEnd == blob.size
    | none => false
  singleOk && batchOk

-- 5a. Flat LE `.p64` codec roundtrip across 2/3/4-stream `MemSoaDesc` variants (`subop = 10`)
#guard codecRoundtripOk sampleSoaStdEntries

-- Negative `.p64` codec check: reject malformed `s2? = none ∧ s3? = some _` flags (`subop = 10`)
#guard
  let badEntry : StdKernelEntry := match sampleSoaStdEntries[2]! with
    | ⟨fnIdx, .memSoa d⟩ => ⟨fnIdx, .memSoa { d with s2? := none }⟩
    | e => e
  let ba4 := packStdKernelFlat sampleSoaStdEntries[2]!
  let badFlByte := ba4.set! 5 (ba4[5]! &&& (0xff ^^^ 32))
  let ba2 := packStdKernelFlat sampleSoaStdEntries[0]!
  let badSet64 := ba2.set! 5 (ba2[5]! ||| 64)
  (decodeStdKernelEntry (packStdKernelFlat badEntry) 0).isNone &&
  (decodeStdKernelEntry badFlByte 0).isNone &&
  (decodeStdKernelEntry badSet64 0).isNone

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

private def mul2AigBA : ByteArray :=
  ByteArray.mk #[
    97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10,
    49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10,
    4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2
  ]

private def mul2ArtBA : ByteArray :=
  ByteArray.mk (([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
    , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
    , 0, 1, 2, 3, 8, 18, 22, 20
    , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
    , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
    , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE).toArray

-- 5b. Live RB64 `packProg` on Arisca `ariscaFiPlan`: `fn[24]` (`ar_merge_products`) emits
-- `op 130` (`subop = 10`) in `pp.stdKernels` & `pp.words`, `.p64` codec roundtrips, and
-- `checkPacked` rejects tampered `.memSoa` descriptors.
#guard
  match compileRB64Plan ariscaFiPlan ariscaFiMod with
  | none => false
  | some P =>
    let pp := packProg P
    checkPacked P pp &&
    codecRoundtripOk pp.stdKernels &&
    match pp.stdKernels.findIdx? (fun e => e.desc.subop == stdSubMemSoa) with
    | none => false
    | some kIdx =>
      if h : kIdx < pp.stdKernels.size then
        let ent := pp.stdKernels[kIdx]
        match ent.desc, P.fns[ent.fnIdx.toNat]? with
        | .memSoa d, some fn =>
          let pc := fn.entry.toNat + d.headerOff
          let wOp := pp.words.get! (pc * 8)
          let wSub := pp.words.get! (pc * 8 + 1)
          let wIdx := (pp.words.get! (pc * 8 + 2)).toNat +
            (pp.words.get! (pc * 8 + 3)).toNat * 256
          let bad := { pp with
            stdKernels := pp.stdKernels.set kIdx ⟨ent.fnIdx, .memSoa { d with idx32 := !d.idx32 }⟩ h
          }
          P.fnNames[ent.fnIdx.toNat]? == some "ar_merge_products" &&
          checkAriscaMergeDescShape ent.fnIdx.toNat d &&
          wOp == stdKernelOpcode && wSub == stdSubMemSoa && wIdx == kIdx &&
          !(checkPacked P bad)
        | _, _ => false
      else false

-- 5c. End-to-end `Verified6` (`ariscaFiPlan` + `V.pack64`) execution & `.p64` roundtrip test:
-- confirms Arisca `fn[24]` (`ar_merge_products`) emits `op 130` (`subop = 10`) in
-- `V.pack64.stdKernels`, `.p64` deserialized `pp2` passes `checkPacked`, and
-- `runFastInterpPackedRc` / `runFastInterpPackedWith` execute bit-identically to
-- `runFastInterpRc` / `runFastInterpWith` (`rc = 20`)!
#guard
  match hc : FastInterp.compilePar (fiPrepassPar ariscaFiPlan ariscaFiMod) with
  | .error _ => false
  | .ok _ =>
    let V0 := Verified6.ofPrepassPar ariscaFiPlan ariscaFiMod_moduleOk ariscaFiMod_externs
      ariscaFiMod_entry_mem ariscaFi_spec6At (hc := hc)
    let V := V0.slotAlloc.fuse
    let pp := V.pack64
    let soaOk := match pp.stdKernels.findIdx? (fun e => e.desc.subop == stdSubMemSoa) with
      | none => false
      | some kIdx =>
        let ent := pp.stdKernels[kIdx]!
        match ent.desc, V.P.fns[ent.fnIdx.toNat]? with
        | .memSoa d, some fn =>
          let pc := fn.entry.toNat + d.headerOff
          V.P.fnNames[ent.fnIdx.toNat]? == some "ar_merge_products" &&
          checkAriscaMergeDescShape ent.fnIdx.toNat d &&
          pp.words.get! (pc * 8) == stdKernelOpcode &&
          pp.words.get! (pc * 8 + 1) == stdSubMemSoa
        | _, _ => false
    let blob := pp.stdKernels.foldl encodeStdKernelEntry ByteArray.empty
    let p64Ok := match decodeStdKernelsLoop blob pp.stdKernels.size 0 0 #[] with
      | some (ks2, oEnd) =>
        oEnd == blob.size && ks2 == pp.stdKernels &&
        checkPacked V.P { pp with stdKernels := ks2 }
      | none => false
    let bs1 := ariscaFiInput1 mul2AigBA
    let bs2 := mul2ArtBA
    if hFit : bs1.size + bs2.size + 16384 < USize.size then
      let rcRef := runFastInterpRc V bs1 bs2 16384 trivial hFit
      let rcPack := runFastInterpPackedRc V pp bs1 bs2 16384 trivial hFit
      let memParity :=
        runFastInterpWith V bs1 bs2 16384 trivial hFit fun rRef memRef =>
          runFastInterpPackedWith V pp bs1 bs2 16384 trivial hFit fun rPk memPk =>
            rPk == rRef && memPk == memRef
      checkPacked V.P pp && soaOk && p64Ok &&
      rcPack == rcRef && rcPack == 20 && memParity
    else false

end LeanQbeTest.T.FastInterpMemSoaKernelTest
