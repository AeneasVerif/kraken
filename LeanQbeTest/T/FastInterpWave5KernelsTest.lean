/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64Dec
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.Pack64StdKernel
import LeanQbe.T.FastInterp.Pack64StdKernelLemmas
import LeanQbe.T.FastInterp.ScanKernelLemmas
import LeanQbe.T.FastInterp.IndirectScanKernel
import LeanQbe.T.FastInterp.IndirectScanKernelLemmas
import LeanQbe.T.FastInterp.SortShiftKernel
import LeanQbe.T.FastInterp.SortShiftKernelLemmas
import LeanQbe.T.FastInterp.Pack64Float64
import LeanQbe.T.FastInterp.Pack64Float64Lemmas
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.Kissat.Src.Float64
import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Src.Limits
import LeanQbe.T.Examples.Kissat.Src.Arena
import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Src.Clause
import LeanQbe.T.Examples.Kissat.Src.Tiers
import LeanQbe.T.Examples.Kissat.Src.Bump
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64StdKernel
meta import LeanQbe.T.FastInterp.Pack64Float64
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.Kissat.Src.Float64
meta import LeanQbe.T.Examples.Kissat.Src.Dimacs
meta import LeanQbe.T.Examples.Kissat.Src.Limits
meta import LeanQbe.T.Examples.Kissat.Src.Arena
meta import LeanQbe.T.Examples.Kissat.Src.Watch
meta import LeanQbe.T.Examples.Kissat.Src.Heap
meta import LeanQbe.T.Examples.Kissat.Src.Backtrack
meta import LeanQbe.T.Examples.Kissat.Src.Clause
meta import LeanQbe.T.Examples.Kissat.Src.Tiers
meta import LeanQbe.T.Examples.Kissat.Src.Bump

/-!
# End-to-End Wave-5 Verified Kernels Test & Axiom Audit (`FastInterpWave5KernelsTest`)

Verifies all Wave-5 pure-Lean opcode-`130` stdlib kernels (`ScanKernel v2` `u8WsRot`/`u32OrEq`/
`u32ShlEq`, `IndirectScanKernel` `subop = 6`, `SortShiftKernel` `subop = 7`, `Pack64Float64`
`subop = 8`):
1. `#assert_std3` / `#guard_msgs in #print axioms` (`<= std3`, `0` sorry, `0` unsafe) on all
   Wave-5 kernel & Pack64 VM theorems.
2. Flat LE binary codec roundtrip (`packStdKernelFlat` / `decodeStdKernelEntry` /
   `encodeStdKernelEntry` / `decodeStdKernelsLoop`) across all new Wave-5 `StdKernelDesc` variants.
3. Live recognition, `checkPacked`, tamper rejection, and bit-exact parity across:
   - Kissat Float64 (`subop = 8`: `f64u_add` & `f64u_mul` parity across IEEE-754 edge cases)
   - Arisca (`ScanKernel v2`: `u32OrEq` + `u32ShlEq` + `arisca_check_fi` `rc = 20`)
   - LRAT (`IndirectScanKernel` `subop = 6`: Modes B1 `i32AbsScan` + B2 `i32AbsClear` +
   UNSAT/reject)
   - Kissat Bump+Float64 (`SortShiftKernel` `subop = 7` + `Pack64Float64` `subop = 8`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpWave5KernelsTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src

/-! ## 1. Compile-Time Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.checkFloat64Canon_avm_exact
#assert_std3 LeanQbe.T.FastInterp.checkScanU64AndNzAt_sound
#assert_std3 LeanQbe.T.FastInterp.checkScanU8WsAt_sound
#assert_std3 LeanQbe.T.FastInterp.checkScanU8DecAt_sound

-- Theorems over `ByteArrayLE.lean` (`@[extern c inline]` LE polyfills):
/-- info:
'LeanQbe.T.FastInterp.checkScanU8WsRotAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU8WsRotAt_sound

/-- info:
'LeanQbe.T.FastInterp.checkScanU32OrEqAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU32OrEqAt_sound

/-- info:
'LeanQbe.T.FastInterp.checkScanU32ShlEqAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU32ShlEqAt_sound

/-- info:
'LeanQbe.T.FastInterp.checkIndirectScanAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkIndirectScanAt_sound

/-- info:
'LeanQbe.T.FastInterp.indirectScan_concrete_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.indirectScan_concrete_equiv

/-- info:
'LeanQbe.T.FastInterp.checkSortShiftAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkSortShiftAt_sound

/-- info:
'LeanQbe.T.FastInterp.sortShift_concrete_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.sortShift_concrete_equiv

/-- info:
'LeanQbe.T.FastInterp.stepPackFloat64_refines'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackFloat64_refines

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbStd_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbStd_sound

/-- info:
'LeanQbe.T.FastInterp.stepPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked_sound

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.execAddMulHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execAddMulHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.execStdKernelHi_addMul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execStdKernelHi_addMul_eq

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbStdK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbStdK_spec

/-! ## 2. Flat LE Codec Roundtrip Across All Wave-5 Kernel Variants -/

private meta def sampleWave5Entries : Array StdKernelEntry :=
  #[
    ⟨1, .scan (.u8WsRot {
      sP := 0, sEnd := 1, sC? := some 2, sP1? := none
      headerOff := 4, eofOff := 12, nonWsOff := 16 })⟩,
    ⟨2, .scan (.u32OrEq {
      sIdx := 0, sLim := 1, sBase := 2, sTarget := 3, sAcc := 4
      idx32 := true, headerOff := 6, exitOff := 12 })⟩,
    ⟨3, .scan (.u32ShlEq {
      sIdx := 0, sLim := 1, sBase := 2, sTarget := 3
      sh := 1, maskSh := 0xffffffff, idx32 := true, isRotated := false
      headerOff := 8, foundOff := 14, exitOff := 18 })⟩,
    ⟨4, .scan (.u32ShlEq {
      sIdx := 0, sLim := 1, sBase := 2, sTarget := 3
      sh := 0, maskSh := 0xffffffff, idx32 := false, isRotated := true
      headerOff := 10, foundOff := 16, exitOff := 22 })⟩,
    ⟨5, .indirectScan (.u32U8 {
      sIdx := 0, sLim := 1, sArr := 2, sTbl := 3, sCand := 4
      sOff? := some 5, sVal? := some 6, cmpKind := 0, imm := 0, idx32 := true
      headerOff := 3, foundOff := 11, exitOff := 15 })⟩,
    ⟨6, .indirectScan (.u32U8 {
      sIdx := 0, sLim := 1, sArr := 2, sTbl := 3, sCand := 4
      sOff? := none, sVal? := none, cmpKind := 2, imm := 1, idx32 := false
      headerOff := 5, foundOff := 13, exitOff := 19 })⟩,
    ⟨7, .indirectScan (.i32AbsScan {
      sP := 0, sVb := 1, sLit32 := 2, sLit := 3, sSign := 4, sIdx := 5
      sVal := 6, sValOut := 7, sUnit? := some 8
      headerOff := 10, nonNegOff := 22, zeroOff := 30, failOff := 34 })⟩,
    ⟨8, .indirectScan (.i32AbsScan {
      sP := 0, sVb := 1, sLit32 := 2, sLit := 3, sSign := 4, sIdx := 5
      sVal := 6, sValOut := 6, sUnit? := none
      headerOff := 10, nonNegOff := 22, zeroOff := 28, failOff := 0 })⟩,
    ⟨9, .indirectScan (.i32AbsClear {
      sP := 0, sEnd := 1, sVb := 2, headerOff := 7, exitOff := 19 })⟩,
    ⟨10, .indirectScan (.u32U32Count {
      sIdx := 0, sLim := 1, sBase1 := 2, sOff1 := 3, sBound := 4
      sBase2 := 5, sOff2 := 6, sAcc := 7, imm := 42, maskAcc := 0xffffffff
      headerOff := 12, exitSkipOff := 16, exitHitOff := 28 })⟩,
    ⟨11, .indirectScan (.link32U8 {
      sW := 0, sPrev := 1, sVis := 2, sLink := 3, sTbl := 4
      sNxt := 5, sWb := 6, sP0 := 7, sP1 := 8
      sBv? := some 9, sPv? := some 10, sBvv? := some 11, sSkip? := none
      mask := 0x7fffffff, imm := 1, sent := 0xffffffff, isTopTested := false
      headerOff := 14, breakOff := 27, endOff := 35 })⟩,
    ⟨12, .indirectScan (.link32U8 {
      sW := 0, sPrev := 1, sVis := 2, sLink := 3, sTbl := 4
      sNxt := 5, sWb := 6, sP0 := 7, sP1 := 8
      sBv? := none, sPv? := none, sBvv? := none, sSkip? := some 9
      mask := 0x7fffffff, imm := 0, sent := 0xffffffff, isTopTested := true
      headerOff := 16, breakOff := 40, endOff := 17 })⟩,
    ⟨13, .sortShift {
      sJ := 0, sBase := 1, sKey := 2, sVal := 3, sh := 32
      headerOff := 9, exitOff := 20 }⟩,
    ⟨14, .float64 .add⟩,
    ⟨15, .float64 .mul⟩,
    ⟨16, .addMul {
      sIdx := 0, sLim := 1, sB := 2, sO := 3, sMul := 4, sCarry := 5, sZero := 6
      isAddMul := false, unroll4 := false, hasZeroInit := false
      headerOff := 8, exitOff := 20 }⟩,
    ⟨17, .addMul {
      sIdx := 1, sLim := 2, sB := 3, sO := 4, sMul := 5, sCarry := 6, sZero := 7
      isAddMul := true, unroll4 := true, hasZeroInit := true
      headerOff := 12, exitOff := 64 }⟩
  ]

#guard
  let xs := sampleWave5Entries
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

/-! ## 3. Live Recognition, `checkPacked`, Tamper Rejection & Differential Parity -/

private meta def countSubop (ks : Array StdKernelEntry) (sub : UInt8) : Nat :=
  ks.foldl (fun acc e => if e.desc.subop == sub then acc + 1 else acc) 0

private meta def countOp130Words (pp : PackedProg) : Nat := Id.run do
  let mut c := 0
  let n := pp.words.size / 8
  for i in [:n] do
    if pp.words.get! (i * 8) == stdKernelOpcode then
      c := c + 1
  return c

private meta def mkMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := Std.ExtHashMap.emptyWithCapacity ba.size
  for i in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 i) (ba.get! i)
  return m

private meta def runAVM (P : Prog) (entrySym : String) (args : List UInt64)
    (mem : ByteArray) : Option (List UInt64 × Mem 64) :=
  match P.findFn entrySym with
  | none => none
  | some idx =>
    match P.fns[idx]? with
    | none => none
    | some fn =>
      let f0 := AVM.initFrame fn.numSlots.toNat args
      match AVM.run P 5000000 ⟨fn.entry.toNat, f0, fn.retCount.toNat, mkMem64 mem, []⟩ with
      | .done rs m' => some (rs, m')
      | _ => none

-- Live Float64 (`subop = 8`): both `f64u_add` and `f64u_mul` recognized & validated by
-- `checkPacked`, tampered `.float64 .add` <-> `.float64 .mul` rejected, and bit-exact parity
-- vs `AVM.run` across zero, subnormal, normal, ties-to-even, and overflow cases.
#guard
  let f64Mod : LeanQbe.T.Module :=
    fiPrepassNoInl { fns := Float64.fns, externs := [], exits := [] }
  match compilePar f64Mod with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nF64 := countSubop pp.stdKernels 8
    let tamperReject :=
      match pp.stdKernels.findIdx? (fun e => e.desc.subop == 8) with
      | none => false
      | some idx =>
        if h : idx < pp.stdKernels.size then
          let ent := pp.stdKernels[idx]
          let flipped : StdKernelDesc := match ent.desc with
            | .float64 .add => .float64 .mul
            | _ => .float64 .add
          let bad := { pp with stdKernels := pp.stdKernels.set idx ⟨ent.fnIdx, flipped⟩ h }
          !(checkPacked P bad)
        else false
    let pairs : List (UInt64 × UInt64) := [
      (0x0000000000000000, 0x0000000000000000),
      (0x0000000000000000, 0x3ff0000000000000),
      (0x3ff0000000000000, 0x3ff0000000000000),
      (0x3ff0000000000000, 0x4000000000000000),
      (0x3ff8000000000000, 0x4004000000000000),
      (0x0000000000000001, 0x0000000000000001),
      (0x000fffffffffffff, 0x0000000000000001),
      (0x3ff0000000000000, 0x3ca0000000000000),
      (0x3ff0000000000001, 0x3ca0000000000000),
      (0x7fefffffffffffff, 0x7fefffffffffffff),
      (0x7fefffffffffffff, 0x4000000000000000),
      (0x4024000000000000, 0x3fb999999999999a)
    ]
    let addOk := pairs.all fun (a, b) =>
      match runAVM P "f64u_add" [a, b] ByteArray.empty with
      | some ([r], _) => r == f64uAdd a b
      | _ => false
    let mulOk := pairs.all fun (a, b) =>
      match runAVM P "f64u_mul" [a, b] ByteArray.empty with
      | some ([r], _) => r == f64uMul a b
      | _ => false
    checkPacked P pp && countOp130Words pp == pp.stdKernels.size &&
      nF64 == 2 && tamperReject && addOk && mulOk

-- Live Arisca: `ScanKernel v2` (`u32OrEq` + `u32ShlEq`) recognized & validated by `checkPacked`,
-- tamper rejected, and `arisca_check_fi` accepts 2x2 multiplier certificate (`rc = 20`).
private meta def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

private meta def mul2AigBA : ByteArray :=
  ByteArray.mk #[
    97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10,
    49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10,
    4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2
  ]

private meta def mul2ArtBA : ByteArray :=
  ByteArray.mk (([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
    , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
    , 0, 1, 2, 3, 8, 18, 22, 20
    , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
    , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
    , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE).toArray

#guard
  match compilePar (fiPrepassNoInl ariscaFiMod) with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nOrEq := pp.stdKernels.foldl (fun a e =>
      match e.desc with | .scan (.u32OrEq _) => a + 1 | _ => a) 0
    let nShlEq := pp.stdKernels.foldl (fun a e =>
      match e.desc with | .scan (.u32ShlEq _) => a + 1 | _ => a) 0
    let tamperReject :=
      if h : 0 < pp.stdKernels.size then
        let bad := { pp with stdKernels := pp.stdKernels.set 0 ⟨99999, .float64 .add⟩ h }
        !(checkPacked P bad)
      else false
    let aig := ariscaFiInput1 mul2AigBA
    let art := mul2ArtBA
    let mem := aig ++ art ++ ByteArray.mk (Array.replicate 16384 0)
    let args : List UInt64 :=
      [0, UInt64.ofNat aig.size, UInt64.ofNat aig.size, UInt64.ofNat art.size,
       UInt64.ofNat (aig.size + art.size), 16384]
    let runOk := match runAVM P "arisca_check_fi" args mem with
      | some ([20], _) => true
      | _ => false
    checkPacked P pp && countOp130Words pp == pp.stdKernels.size &&
      nOrEq >= 2 && nShlEq >= 3 && tamperReject && runOk

-- Live LRAT: `IndirectScanKernel` (`subop = 6`: Modes B1 `i32AbsScan` + B2 `i32AbsClear`)
-- recognized & validated by `checkPacked`, tamper rejected, and `lrat_check_bytes` parity.
#guard
  match compilePar (fiPrepassNoInl lratBytesModule) with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nB1 := pp.stdKernels.foldl (fun a e =>
      match e.desc with | .indirectScan (.i32AbsScan _) => a + 1 | _ => a) 0
    let nB2 := pp.stdKernels.foldl (fun a e =>
      match e.desc with | .indirectScan (.i32AbsClear _) => a + 1 | _ => a) 0
    let tamperReject :=
      if h : 0 < pp.stdKernels.size then
        let bad := { pp with stdKernels := pp.stdKernels.set 0 ⟨99999, .float64 .add⟩ h }
        !(checkPacked P bad)
      else false
    let cnf : List UInt8 := nvDimacsBytes
    let prfOk : List UInt8 := nvLratAcceptBytes
    let prfBad : List UInt8 := nvLratRejectBytes
    let memOk := ByteArray.mk (cnf ++ prfOk ++ List.replicate 512 0).toArray
    let memBad := ByteArray.mk (cnf ++ prfBad ++ List.replicate 512 0).toArray
    let argsOk : List UInt64 :=
      [0, UInt64.ofNat cnf.length, UInt64.ofNat cnf.length, UInt64.ofNat prfOk.length,
       UInt64.ofNat (cnf.length + prfOk.length), 512]
    let argsBad : List UInt64 :=
      [0, UInt64.ofNat cnf.length, UInt64.ofNat cnf.length, UInt64.ofNat prfBad.length,
       UInt64.ofNat (cnf.length + prfBad.length), 512]
    let runOk := match runAVM P "lrat_check_bytes" argsOk memOk,
        runAVM P "lrat_check_bytes" argsBad memBad with
      | some ([1], _), some ([0], _) => true
      | _, _ => false
    checkPacked P pp && countOp130Words pp == pp.stdKernels.size &&
      nB1 >= 3 && nB2 >= 3 && tamperReject && runOk

-- Live Kissat Bump+Float64: `SortShiftKernel` (`subop = 7`) + `Pack64Float64` (`subop = 8`)
-- recognized & validated by `checkPacked`, plus tamper rejection.
#guard
  let kSub : LeanQbe.T.Module := fiPrepassNoInl {
    fns := Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++
           Heap.fns ++ Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns
    externs := [], exits := [] }
  match compilePar kSub with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nSort := countSubop pp.stdKernels 7
    let nF64 := countSubop pp.stdKernels 8
    let tamperReject :=
      if h : 0 < pp.stdKernels.size then
        let bad := { pp with stdKernels := pp.stdKernels.set 0 ⟨99999, .float64 .add⟩ h }
        !(checkPacked P bad)
      else false
    checkPacked P pp && countOp130Words pp == pp.stdKernels.size &&
      nSort >= 1 && nF64 == 2 && tamperReject

-- Live BigNum `bn_mul`: `AddMulKernel` (`subop = 9`, `mul1`/`addmul1` 1x/4x) recognized &
-- validated by `checkPacked`, plus tamper rejection.
#guard
  match compilePar bignumFiOptMod with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nAddMul := countSubop pp.stdKernels 9
    let tamperReject :=
      match pp.stdKernels.findIdx? (fun e => e.desc.subop == 9) with
      | none => false
      | some idx =>
        if h : idx < pp.stdKernels.size then
          let ent := pp.stdKernels[idx]
          let flipped : StdKernelDesc := match ent.desc with
            | .addMul d => .addMul { d with isAddMul := !d.isAddMul }
            | _ => .float64 .add
          let bad := { pp with stdKernels := pp.stdKernels.set idx ⟨ent.fnIdx, flipped⟩ h }
          !(checkPacked P bad)
        else false
    checkPacked P pp && countOp130Words pp == pp.stdKernels.size &&
      nAddMul == 10 && tamperReject

end LeanQbeTest.T.FastInterpWave5KernelsTest
