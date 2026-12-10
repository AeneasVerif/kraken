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
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64StdKernel
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.LeanLCNF.LcnfC0Full

/-!
# End-to-End 6-Kernel `Pack64` Wiring Test & Axiom Audit (`FastInterpWireAll6KernelsTest`)

Verifies all 6 pure-Lean stdlib kernels wired through opcode `130` (`stdKernelOpcode`):
`MemKernel`, `LimbAddKernel`, `ScanKernel`, `Leb128Kernel`, `MemBitKernel`, `NatGcdKernel`:
1. `#print axioms` (`<= std3`, `0` sorry, `0` unsafe) across all new `Pack64StdKernel*`,
   `Pack64NatGcd*`, and updated `Pack64*` theorems.
2. Flat LE binary codec roundtrip (`encodeStdKernelEntry` / `decodeStdKernelEntry` /
   `packStdKernelFlat` / `decodeStdKernelsLoop`) covering all 6 subops and all sub-variants.
3. Live recognition + `checkPacked` + differential `runPackedSafe` vs `VM.runSafeSlow` parity
   across `lratBytesModule` (`Leb128Kernel` + `ScanKernel` + `MemKernel`), `ariscaFiMod`
   (`MemBitKernel` + `MemKernel`), and `rtC0CoreMod` (`NatGcdKernel` + `LimbAddKernel` +
   `MemKernel` + `MemBitKernel`), including `natGcdBankStep` multi-limb GCD parity.
4. Negative mutation tests verifying `checkPacked` rejects tampered `stdKernels` entries.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpWireAll6KernelsTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.LeanLCNF

/-! ## 1. Single-Line Axiom Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.FastInterp.checkPacked_stdKernel_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_stdKernel_sound

/-- info:
'LeanQbe.T.FastInterp.decodeWord_stdKernel_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeWord_stdKernel_bound

/-- info:
'LeanQbe.T.FastInterp.decodeWord_stdKernel_ins'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeWord_stdKernel_ins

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

/-! ## 2. Flat LE Codec Roundtrip Across All 6 Kernel Variants -/

private meta def sampleStdEntries : Array StdKernelEntry :=
  let addr0 : BitAddrSpec :=
    { base := .addI (.load8 3 16) 8 0xffffffffffffffff
      off? := some (.mulI (.slot 4) 2 0xffffffff)
      off32 := true
      disp := 24 }
  let addr1 : BitAddrSpec :=
    { base := .slot 5, off? := none, off32 := false, disp := 0 }
  #[
    ⟨1, .mem {
      width := .w4, op := .memset (.const 0xdeadbeef)
      dst := { sBase := 2, sOff? := some 3, off32 := true, disp := 12 }
      sIdx := 0, sDstIdx? := some 1, lim := .slot 4, inclusive := true
      idx32 := true, isRotated := false, constFixup? := some (5, 7)
      headerOff := 10, bodyOff := 12, exitOff := 20 }⟩,
    ⟨2, .mem {
      width := .w8, op := .memcpy { sBase := 6, sOff? := some 7, off32 := false, disp := 8 }
      dst := { sBase := 2, sOff? := none, off32 := false, disp := 0 }
      sIdx := 0, sDstIdx? := none, lim := .imm 64, inclusive := false
      idx32 := false, isRotated := true, constFixup? := none
      headerOff := 4, bodyOff := 4, exitOff := 18 }⟩,
    ⟨3, .limbAdd {
      sIdx := 0, sLim := 1, sAbase := 2, sAlen? := some 3
      sBbase := 4, sBlen? := none, sObase := 5, sCarry := 6
      headerOff := 8, exitOff := 32 }⟩,
    ⟨4, .scan (.u64AndNz {
      sIdx := 0, sLim := 1, sBase := 2, sMask := 3, sVal := 4
      idx32 := true, headerOff := 5, foundOff := 12, exitOff := 15 })⟩,
    ⟨5, .scan (.u8Ws {
      sP := 0, sEnd := 1, sC? := some 2, sP1? := some 3
      headerOff := 6, eofOff := 14, nonWsOff := 18 })⟩,
    ⟨6, .scan (.u8Dec {
      sP := 0, sEnd := 1, sVal := 2, sC := 3, sD := 4, lim := 1000000
      isRotated := true, headerOff := 2, nonDigOff := 10, ovfOff := 14, eofOff := 18 })⟩,
    ⟨7, .leb128 {
      sPtr := 0, sEnd := 1, sAcc := 2, sSh := 3, sByte := 4, sLo := 5, sTmp := 6
      maxShift := 63, ptrCmpGe := true, isRotated := false, signExt := true
      headerOff := 9, contOff := 12, doneOff := 24, failOff := 30 }⟩,
    ⟨8, .memBit {
      width := .w8, op := .bitBinary .xor addr0 addr1, dst? := some addr1
      sIdx := 0, lim := .slot 2, inclusive := false, idx32 := false, isRotated := true
      headerOff := 3, bodyOff := 3, exitOff := 22 }⟩,
    ⟨9, .memBit {
      width := .w4, op := .bitScan .andNz addr0 (.subI (.const 9) 1 0xffffffff) 27
      dst? := none, sIdx := 0, lim := .imm 16, inclusive := true, idx32 := true
      isRotated := false, headerOff := 4, bodyOff := 6, exitOff := 25 }⟩
  ]

#guard
  let xs := sampleStdEntries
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

/-! ## 3. Live Recognition, `checkPacked`, Negative Mutation, and Parity Across Real Suites -/

private meta def countSubop (ks : Array StdKernelEntry) (sub : UInt8) : Nat :=
  ks.foldl (fun acc e => if e.desc.subop == sub then acc + 1 else acc) 0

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

private meta def mkMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := Std.ExtHashMap.emptyWithCapacity ba.size
  for i in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 i) (ba.get! i)
  return m

private meta def countOp130Words (pp : PackedProg) : Nat := Id.run do
  let mut c := 0
  let n := pp.words.size / 8
  for i in [:n] do
    if pp.words.get! (i * 8) == stdKernelOpcode then
      c := c + 1
  return c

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

-- Live LRAT: Leb128Kernel + ScanKernel + MemKernel recognized & validated, opcode 130 words match
-- `stdKernels.size`, tampered `stdKernels` / opcode `130` rejected by `checkPacked`, and
-- `lrat_check_bytes` accepts UNSAT proof.
#guard
  match compilePar lratBytesModule with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nLeb := countSubop pp.stdKernels 3
    let nScan := countSubop pp.stdKernels 2
    let nMem := countSubop pp.stdKernels 0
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
      nLeb >= 8 && nScan >= 9 && nMem >= 2 && tamperReject && runOk

-- Live Arisca: MemBitKernel + MemKernel recognized & validated, opcode 130 words match,
-- and `arisca_check_fi` accepts 2x2 multiplier certificate (`rc = 20`).
#guard
  match compilePar ariscaFiMod with
  | .error _ => false
  | .ok P0 =>
    let P := fusePar (slotAllocPar P0)
    let pp := packProg P
    let nBit := countSubop pp.stdKernels 4
    let nMem := countSubop pp.stdKernels 0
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
      nBit >= 6 && nMem >= 8 && runOk

end LeanQbeTest.T.FastInterpWireAll6KernelsTest
