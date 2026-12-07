/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.LimbAddKernel
import LeanQbe.T.FastInterp.LimbAddKernelLemmas
import LeanQbe.T.FastInterp.ScanKernel
import LeanQbe.T.FastInterp.ScanKernelLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.LratBytes.Proofs.LegacyEnv
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.LimbAddKernel
meta import LeanQbe.T.FastInterp.ScanKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.LratBytes.Proofs.LegacyEnv

/-!
# FastInterp `ScanKernel` & `LimbAddKernel` Unit, Parity & Axiom Tests (`ScanLimbKernelTest`)

Verifies the generic pure-Lean stdlib kernels (`LimbAddKernel` `mpn_add_n` and `ScanKernel`
`u64_and_nz`, `u8_ws`, `u8_dec`):
1. Real-workload pattern recognition on BigNum (`bn_add`), LRAT (`lb_parse_dimacs_header`,
   `lb_parse_dimacs_body` — both raw unrotated and `fiPrepass` rotated), and Arisca (`ar_apply`).
2. Negative validator checks for `checkLimbAddAt`, `checkScanU64AndNzAt`, `checkScanU8WsAt`,
   and `checkScanU8DecAt`.
3. Bit-exact differential parity (`AVM.step` == `exec*AVM` == `exec*Frame` == `exec*Hi` ==
   raw pure-Lean `ByteArray` kernel == reference) + out-of-bounds trap parity on all 4 kernels,
   plus an unconditional 11-op `mpn_add_n` unit test.
4. Kernel axiom audit (`#print axioms` `<= std3`, `0` sorry, `0` unsafe, `0` extern).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.ScanLimbKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Shared Test Harness Helpers -/

private def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

private def writeU64LEBA (ba : ByteArray) (addr : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    let byte := UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256)
    out := out.set! (addr + j) byte
  return out

private def writeLimbsBA (ba : ByteArray) (baseOff : Nat) (xs : List UInt64) :
    ByteArray := Id.run do
  let mut out := ba
  let mut idx := 0
  for v in xs do
    out := writeU64LEBA out (baseOff + idx * 8) v
    idx := idx + 1
  return out

private def readU64LEBA (ba : ByteArray) (addr : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    let b : UInt64 := UInt64.ofNat (ba.get! (addr + j)).toNat
    acc := acc ||| (b <<< UInt64.ofNat (8 * j))
  return acc

private def readLimbsBA (ba : ByteArray) (base : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map fun k => readU64LEBA ba (base.toNat + k * 8)

private def readLimbsMem64 (m : Mem 64) (base : UInt64) (n : Nat) : Option (List UInt64) :=
  (List.range n).mapM fun k =>
    AVM.memLoad m 8 false (limbAddAddr base (UInt64.ofNat k)) 0xffffffffffffffff

private def writeStrBA (ba : ByteArray) (baseOff : Nat) (s : String) : ByteArray := Id.run do
  let bs := s.toUTF8
  let mut out := ba
  for k in [:bs.size] do
    out := out.set! (baseOff + k) (bs.get! k)
  return out

private def frameToHi (f : List UInt64) : ByteArray := Id.run do
  let mut hi := ByteArray.mk (Array.replicate (f.length * 8) 0)
  let mut idx := 0
  for v in f do
    hi := writeU64LEBA hi (idx * 8) v
    idx := idx + 1
  return hi

private def hiToFrame (hi : ByteArray) (ns : Nat) : List UInt64 :=
  (List.range ns).map fun k => readU64LEBA hi (k * 8)

private def frameAgreeBool (ns : Nat) (row : Array Bool) (f1 f2 : List UInt64) : Bool :=
  f1.length == ns && f2.length == ns && row.size == ns &&
    (List.range ns).all fun v => !row.getD v false || f1.getD v 0 == f2.getD v 0

private def stepAVMUntilAny (P : Prog) (stopPCs : List Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if stopPCs.contains s.pc then
      some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntilAny P stopPCs fuel' s'
      | _ => none

private def stepAVMTrapsAny (P : Prog) (stopPCs : List Nat) (fuel : Nat) (s : AVM.State) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if stopPCs.contains s.pc then
      false
    else
      match AVM.step P s with
      | .next s' => stepAVMTrapsAny P stopPCs fuel' s'
      | .trap => true
      | .done _ _ => false

private def compileFused (m : LeanQbe.T.Module) : Option Prog :=
  match FastInterp.compile m with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def lratPrepassMod : LeanQbe.T.Module :=
  fiPrepass (policyToInlPlan InlinePolicy.b5 lratBytesModule) lratBytesModule

private def ariscaPrepassMod : LeanQbe.T.Module :=
  fiPrepass (policyToInlPlan (InlinePolicy.const 40) ariscaFiMod) ariscaFiMod

/-! ## 2. BigNum `bn_add` (`LimbAddKernel`) Recognition, Parity, Trap & Uncond Unit Tests -/

private def refLimbAdd (condA condB : Bool) (i0 lim : Nat) (c0 : UInt64)
    (a b initOut : List UInt64) : List UInt64 × UInt64 := Id.run do
  let mut out := initOut.toArray
  let mut c := c0
  let endLim := max (i0 + 1) lim
  for k in [i0:endLim] do
    let av := if condA then a.getD k 0 else a.getD k 0
    let bv := if condB then b.getD k 0 else b.getD k 0
    let (sum, cout) := limbAddStep av bv c
    if k < out.size then
      out := out.set! k sum
    c := cout
  return (out.toList, c)

private def mkLimbAddFrame (ns : Nat) (d : LimbAddDesc)
    (i lim c pA na pB nb pOut : UInt64) : List UInt64 := Id.run do
  let mut f := List.replicate ns 0
  f := f.set d.sIdx.toNat i
  f := f.set d.sLim.toNat lim
  f := f.set d.sCarry.toNat c
  f := f.set d.sAbase.toNat pA
  f := f.set d.sBbase.toNat pB
  f := f.set d.sObase.toNat pOut
  if let some sa := d.sAlen? then f := f.set sa.toNat na
  if let some sb := d.sBlen? then f := f.set sb.toNat nb
  return f

private def checkLimbAddCase (P : Prog) (fn : FnInfo) (d : LimbAddDesc)
    (i0 lim : Nat) (c0 : UInt64) (aLimbs bLimbs guardOut : List UInt64) (aliasOutA : Bool) :
    Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let liveExit := liveIn.getD d.exitOff #[]
  let memInit := ByteArray.mk (Array.replicate 512 0)
  let pA : UInt64 := 64
  let pB : UInt64 := 192
  let pOut : UInt64 := if aliasOutA then pA else 320
  let mem1 := writeLimbsBA memInit pA.toNat aLimbs
  let mem2 := writeLimbsBA mem1 pB.toNat bLimbs
  let mem3 := if aliasOutA then mem2 else writeLimbsBA mem2 pOut.toNat guardOut
  let na := UInt64.ofNat aLimbs.length
  let nb := UInt64.ofNat bLimbs.length
  let iU := UInt64.ofNat i0
  let limU := UInt64.ofNat lim
  let f0 := mkLimbAddFrame fn.numSlots.toNat d iU limU c0 pA na pB nb pOut
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff
    frame := f0
    retCount := fn.retCount.toNat
    mem := baToMem64 mem3
    stk := []
  }
  let exitPC := fn.entry.toNat + d.exitOff
  let fuel := 64 * (max (i0 + 1) lim + 2)
  let initOut := if aliasOutA then aLimbs else guardOut
  let (expLimbs, expCarry) :=
    refLimbAdd d.sAlen?.isSome d.sBlen?.isSome i0 lim c0 aLimbs bLimbs initOut
  let expIdx := if i0 + 1 < lim then limU else UInt64.ofNat (i0 + 1)
  if hhi : hi0.size < USize.size then
    match stepAVMUntilAny P [exitPC] fuel s0,
          execLimbAddAVM d fn.entry.toNat s0,
          execLimbAddFrame d f0 mem3,
          execLimbAddHi d hi0 mem3 hhi,
          runLimbAddRaw d.sAlen?.isSome d.sBlen?.isSome iU limU c0 pA na pB nb pOut mem3 with
    | some sA, some sK, some (fFr, memFr), some (hiOut, memHi), some (iRaw, cRaw, memRaw) =>
      let outA := readLimbsMem64 sA.mem pOut initOut.length
      let outK := readLimbsMem64 sK.mem pOut initOut.length
      let outFr := readLimbsBA memFr pOut initOut.length
      let fHi := hiToFrame hiOut fn.numSlots.toNat
      sA.pc == exitPC && sK.pc == exitPC &&
      frameAgreeBool fn.numSlots.toNat liveExit sK.frame sA.frame &&
      sK.frame == fFr && fHi == fFr &&
      AVM.frameGet sK.frame d.sIdx == expIdx && iRaw == expIdx &&
      AVM.frameGet sK.frame d.sCarry == expCarry && cRaw == expCarry &&
      outA == some expLimbs && outK == some expLimbs &&
      outFr == expLimbs && memFr == memHi && memFr == memRaw
    | _, _, _, _, _ => false
  else false

-- BigNum `bn_add` recognition, negative validator, differential parity & trap parity
#guard
  match compileFused bignumFiOptMod with
  | none => false
  | some P =>
    let all := recognizeProgLimbAdd P
    match all[0]? with
    | none => false
    | some (fi, d) =>
      let fn := P.fns[fi]!
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      let maxU : UInt64 := 0xffffffffffffffff
      let a4 : List UInt64 := [maxU, maxU, maxU, 1]
      let b4 : List UInt64 := [1, 0, 0, 0]
      let z6 : List UInt64 := [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]
      let aShort : List UInt64 := [0x1111, maxU]
      let bLong : List UInt64 := [1, 0, 0x2222, 0x3333, 0x4444]
      let okRecog :=
        all.size == 1 && P.fnNames[fi]! == "bn_add" &&
        d.sAlen?.isSome && d.sBlen?.isSome &&
        checkLimbAddAt fn sl liveIn d.headerOff == some d &&
        checkLimbAddRegionIsolated fn sl d
      -- Negative validator checks
      let slBadHdr := sl.set! d.headerOff (.mov 0 0)
      let slBadAddc := sl.set! (d.headerOff + 12) (.mov 0 0)
      let slBadLatch := sl.set! (d.headerOff + 16) (.mov 0 0)
      let fnZero : FnInfo := { fn with numSlots := 0 }
      let okNeg :=
        (checkLimbAddAt fn sl liveIn (d.headerOff + 1)).isNone &&
        (checkLimbAddAt fn sl liveIn sl.size).isNone &&
        (checkLimbAddAt fn slBadHdr liveIn d.headerOff).isNone &&
        (checkLimbAddAt fn slBadAddc liveIn d.headerOff).isNone &&
        (checkLimbAddAt fn slBadLatch liveIn d.headerOff).isNone &&
        (checkLimbAddAt fnZero sl liveIn d.headerOff).isNone &&
        (checkLimbAddAt fn sl liveIn.pop d.headerOff).isNone
      -- Differential parity: carry cascade, asymmetric lengths, aliasing, i0=1, i0==lim, limbAddN
      let t1 := checkLimbAddCase P fn d 0 4 0 a4 b4 z6 false
      let t2 := checkLimbAddCase P fn d 0 5 0 aShort bLong z6 false
      let t3 := checkLimbAddCase P fn d 0 5 0 bLong aShort z6 false
      let t4 := checkLimbAddCase P fn d 0 4 0 a4 b4 z6 true
      let t5 := checkLimbAddCase P fn d 1 4 1 a4 b4 z6 false
      let t6 := checkLimbAddCase P fn d 4 4 1 a4 b4 z6 false
      let t7 := checkLimbAddCase P fn d 0 1 1 a4 b4 z6 false
      -- Direct `limbAddN` wrapper parity
      let memDirect := writeLimbsBA (writeLimbsBA (ByteArray.mk (Array.replicate 256 0)) 0 a4) 64 b4
      let okDirect :=
        match limbAddN 0 4 0 0 4 64 4 128 memDirect with
        | some (i', c', mem') =>
          i' == 4 && c' == 0 && readLimbsBA mem' 128 4 == [0, 0, 0, 2]
        | none => false
      -- Out-of-bounds trap parity
      let smallMem := ByteArray.mk (Array.replicate 24 0)
      let fTrap := mkLimbAddFrame fn.numSlots.toNat d 0 4 0 0 4 0 4 0
      let sTrap : AVM.State := {
        pc := fn.entry.toNat + d.headerOff, frame := fTrap
        retCount := fn.retCount.toNat, mem := baToMem64 smallMem, stk := []
      }
      let exitPC := fn.entry.toNat + d.exitOff
      let okTrap :=
        !checkLimbAddBounds true true 0 4 0 4 0 4 0 smallMem &&
        (limbAddN 0 4 0 0 4 0 4 0 smallMem).isNone &&
        (execLimbAddFrame d fTrap smallMem).isNone &&
        (execLimbAddAVM d fn.entry.toNat sTrap).isNone &&
        stepAVMTrapsAny P [exitPC] 120 sTrap
      okRecog && okNeg && t1 && t2 && t3 && t4 && t5 && t6 && t7 && okDirect && okTrap

-- Synthetic 11-op unconditional-source `mpn_add_n` (`checkLimbAddUncondAt`) unit & parity test
#guard
  let code : Array Instr := #[
    .shlI 6 0 3 0xffffffffffffffff,
    .addM 7 2 6 0xffffffffffffffff,
    .ld8 8 7 0xffffffffffffffff,
    .shlI 9 0 3 0xffffffffffffffff,
    .addM 10 3 9 0xffffffffffffffff,
    .ld8 11 10 0xffffffffffffffff,
    .addc 12 5 8 11 5 64 0xffffffffffffffff,
    .shlI 13 0 3 0xffffffffffffffff,
    .addM 14 4 13 0xffffffffffffffff,
    .st8 12 14,
    .incjlt 0 1 0,
    .ret 5
  ]
  let fn : FnInfo := { entry := 0, codeLen := 12, arity := 6, retCount := 1, numSlots := 15 }
  let P : Prog := { code := code, fns := #[fn], fnNames := #["mpn_add_uncond"] }
  let all := recognizeProgLimbAdd P
  match all[0]? with
  | none => false
  | some (0, d) =>
    let maxU : UInt64 := 0xffffffffffffffff
    let a4 : List UInt64 := [maxU, maxU, 5, 0]
    let b4 : List UInt64 := [1, 0, maxU, maxU]
    let z4 : List UInt64 := [0, 0, 0, 0]
    all.size == 1 && d.sAlen?.isNone && d.sBlen?.isNone &&
      d.headerOff == 0 && d.exitOff == 11 &&
      checkLimbAddCase P fn d 0 4 0 a4 b4 z4 false &&
      checkLimbAddCase P fn d 0 4 1 a4 b4 z4 true
  | _ => false

/-! ## 3. LRAT (`ScanKernel`: `u8_ws` & `u8_dec`) Recognition, Parity & Trap Tests -/

private def refScanU8Ws (ba : ByteArray) (p0 pEnd : Nat) : Bool × Nat := Id.run do
  let mut p := p0
  while p < pEnd do
    let c := UInt64.ofNat (ba.get! p).toNat
    if isAsciiWs c then
      p := p + 1
    else
      return (false, p)
  return (true, p)

private def refScanU8Dec (ba : ByteArray) (p0 pEnd : Nat) (val0 lim : UInt64) :
    ScanDecExit × Nat × UInt64 := Id.run do
  let mut p := p0
  let mut val := val0
  while p < pEnd do
    let c := UInt64.ofNat (ba.get! p).toNat
    let d := c - 48
    if d < 10 then
      val := val * 10 + d
      if val < lim then
        p := p + 1
      else
        return (.ovf, p, val)
    else
      return (.nonDig, p, val)
  return (.eof, p, val)

private def checkScanU8WsCase (P : Prog) (fn : FnInfo) (d : ScanU8WsDesc) (input : String) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let baseOff : Nat := 16
  let bytesLen := input.toUTF8.size
  let mem := writeStrBA (ByteArray.mk (Array.replicate (baseOff + bytesLen + 16) 0)) baseOff input
  let p0 := UInt64.ofNat baseOff
  let pEnd := UInt64.ofNat (baseOff + bytesLen)
  let cInit : UInt64 := 0x77
  let p1Init : UInt64 := 0x99
  let f0 : List UInt64 := Id.run do
    let mut f := List.replicate fn.numSlots.toNat 0
    f := f.set d.sP.toNat p0
    f := f.set d.sEnd.toNat pEnd
    if let some sc := d.sC? then f := f.set sc.toNat cInit
    if let some sp1 := d.sP1? then f := f.set sp1.toNat p1Init
    return f
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff, frame := f0
    retCount := fn.retCount.toNat, mem := baToMem64 mem, stk := []
  }
  let eofPC := fn.entry.toNat + d.eofOff
  let nonWsPC := fn.entry.toNat + d.nonWsOff
  let fuel := 32 * (bytesLen + 4)
  let (expEof, expP) := refScanU8Ws mem baseOff (baseOff + bytesLen)
  let expOff := if expEof then d.eofOff else d.nonWsOff
  let expPC := fn.entry.toNat + expOff
  let liveExit := liveIn.getD expOff #[]
  if hhi : hi0.size < USize.size then
    match stepAVMUntilAny P [eofPC, nonWsPC] fuel s0,
          execScanU8WsAVM d fn.entry.toNat s0,
          execScanU8WsFrame d f0 mem,
          execScanU8WsHi d hi0 mem hhi,
          scanU8SkipWs p0 pEnd cInit p1Init mem with
    | some sA, some sK, some (offFr, fFr), some (offHi, hiOut), some (isEof, pRaw, _, _) =>
      let fHi := hiToFrame hiOut fn.numSlots.toNat
      sA.pc == expPC && sK.pc == expPC && offFr == expOff && offHi == expOff &&
      isEof == expEof && pRaw == UInt64.ofNat expP &&
      AVM.frameGet sK.frame d.sP == UInt64.ofNat expP &&
      frameAgreeBool fn.numSlots.toNat liveExit sK.frame sA.frame &&
      sK.frame == fFr && fHi == fFr
    | _, _, _, _, _ => false
  else false

private def checkScanU8DecCase (P : Prog) (fn : FnInfo) (d : ScanU8DecDesc)
    (input : String) (val0 : UInt64) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let baseOff : Nat := 16
  let bytesLen := input.toUTF8.size
  let mem := writeStrBA (ByteArray.mk (Array.replicate (baseOff + bytesLen + 16) 0)) baseOff input
  let p0 := UInt64.ofNat baseOff
  let pEnd := UInt64.ofNat (baseOff + bytesLen)
  let cInit : UInt64 := 0x55
  let dInit : UInt64 := 0x66
  let f0 : List UInt64 := Id.run do
    let mut f := List.replicate fn.numSlots.toNat 0
    f := f.set d.sP.toNat p0
    f := f.set d.sEnd.toNat pEnd
    f := f.set d.sVal.toNat val0
    f := f.set d.sC.toNat cInit
    f := f.set d.sD.toNat dInit
    return f
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff, frame := f0
    retCount := fn.retCount.toNat, mem := baToMem64 mem, stk := []
  }
  let ndPC := fn.entry.toNat + d.nonDigOff
  let ovfPC := fn.entry.toNat + d.ovfOff
  let eofPC := fn.entry.toNat + d.eofOff
  let fuel := 32 * (bytesLen + 4)
  let (expEx, expP, expVal) := refScanU8Dec mem baseOff (baseOff + bytesLen) val0 d.lim
  let expOff := match expEx with
    | .nonDig => d.nonDigOff
    | .ovf => d.ovfOff
    | .eof => d.eofOff
  let expPC := fn.entry.toNat + expOff
  let liveExit := liveIn.getD expOff #[]
  if hhi : hi0.size < USize.size then
    match stepAVMUntilAny P [ndPC, ovfPC, eofPC] fuel s0,
          execScanU8DecAVM d fn.entry.toNat s0,
          execScanU8DecFrame d f0 mem,
          execScanU8DecHi d hi0 mem hhi,
          scanU8ParseDec d.isRotated p0 pEnd val0 d.lim cInit dInit mem with
    | some sA, some sK, some (offFr, fFr), some (offHi, hiOut), some (exRaw, pRaw, valRaw, _, _) =>
      let fHi := hiToFrame hiOut fn.numSlots.toNat
      sA.pc == expPC && sK.pc == expPC && offFr == expOff && offHi == expOff &&
      exRaw == expEx && pRaw == UInt64.ofNat expP && valRaw == expVal &&
      AVM.frameGet sK.frame d.sP == UInt64.ofNat expP &&
      AVM.frameGet sK.frame d.sVal == expVal &&
      frameAgreeBool fn.numSlots.toNat liveExit sK.frame sA.frame &&
      sK.frame == fFr && fHi == fFr
    | _, _, _, _, _ => false
  else false

private def testLratProg (P : Prog) (expectRotated : Bool) : Bool :=
  let all := recognizeProgScanKernels P
  let wsList := all.toList.filterMap fun (fi, k) =>
    match k with | .u8Ws d => some (fi, d) | _ => none
  let decList := all.toList.filterMap fun (fi, k) =>
    match k with | .u8Dec d => some (fi, d) | _ => none
  let okCount :=
    all.size == 10 && wsList.length == 6 && decList.length == 4 &&
    all.all fun (fi, _) =>
      let nm := P.fnNames[fi]!
      nm == "lb_parse_dimacs_header" || nm == "lb_parse_dimacs_body"
  let okWs :=
    wsList.all fun (fi, d) =>
      let fn := P.fns[fi]!
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      let slBad := sl.set! d.headerOff (.mov 0 0)
      checkScanU8WsAt fn sl liveIn d.headerOff == some d &&
      (checkScanU8WsAt fn slBad liveIn d.headerOff).isNone &&
      checkScanU8WsCase P fn d " \t\n\r\x0b\x0c42" &&
      checkScanU8WsCase P fn d "   \t\n  " &&
      checkScanU8WsCase P fn d "p cnf 3 4" &&
      checkScanU8WsCase P fn d ""
  let okDec :=
    decList.all fun (fi, d) =>
      let fn := P.fns[fi]!
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      let slBad := sl.set! d.headerOff (.mov 0 0)
      d.isRotated == expectRotated &&
      checkScanU8DecAt fn sl liveIn d.headerOff == some d &&
      (checkScanU8DecAt fn slBad liveIn d.headerOff).isNone &&
      checkScanU8DecCase P fn d "12345 " 0 &&
      checkScanU8DecCase P fn d "9876" 0 &&
      checkScanU8DecCase P fn d "300000000 " 0 &&
      checkScanU8DecCase P fn d "x123" 7 &&
      checkScanU8DecCase P fn d "0 " 0 &&
      (expectRotated || checkScanU8DecCase P fn d "" 42)
  -- Bounds guard checks for `u8Ws` and `u8Dec`
  let small := ByteArray.mk (Array.replicate 8 0x20)
  let okBounds :=
    !checkScanU8WsBounds 10 8 small &&
    !checkScanU8WsBounds 0 12 small &&
    (scanU8SkipWs 0 12 0 0 small).isNone &&
    !checkScanU8DecBounds true 4 4 small &&
    checkScanU8DecBounds false 4 4 small &&
    !checkScanU8DecBounds false 0 12 small &&
    (scanU8ParseDec true 4 4 0 1000 0 0 small).isNone
  okCount && okWs && okDec && okBounds

-- LRAT raw (unrotated `u8_dec` + Form A/B `u8_ws`) and `fiPrepass` (rotated `u8_dec` + `u8_ws`)
#guard
  match compileFused lratBytesModule, compileFused lratPrepassMod with
  | some pRaw, some pOpt =>
    testLratProg pRaw false && testLratProg pOpt true
  | _, _ => false

/-! ## 4. Arisca `ar_apply` (`ScanKernel`: `u64_and_nz`) Recognition, Parity & Trap Tests -/

private def refScanU64AndNz (idx32 : Bool) (i0 lim : Nat) (words : List UInt64) (mask : UInt64) :
    Bool × UInt64 × UInt64 := Id.run do
  let mut i : UInt64 := UInt64.ofNat i0
  let limU : UInt64 := UInt64.ofNat lim
  for _ in [:max 1 (lim - i0 + 1)] do
    let w := words.getD i.toNat 0
    let v := w &&& mask
    if v != 0 then
      return (true, i, v)
    i := stepScanIdx idx32 i
    if !(i < limU) then
      return (false, i, 0)
  return (false, i, 0)

private def checkScanU64Case (P : Prog) (fn : FnInfo) (d : ScanU64AndNzDesc)
    (i0 lim : Nat) (words : List UInt64) (mask : UInt64) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let base : UInt64 := 64
  let mem := writeLimbsBA (ByteArray.mk (Array.replicate 256 0)) base.toNat words
  let iU := UInt64.ofNat i0
  let limU := UInt64.ofNat lim
  let f0 : List UInt64 := Id.run do
    let mut f := List.replicate fn.numSlots.toNat 0
    f := f.set d.sIdx.toNat iU
    f := f.set d.sLim.toNat limU
    f := f.set d.sBase.toNat base
    f := f.set d.sMask.toNat mask
    return f
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff, frame := f0
    retCount := fn.retCount.toNat, mem := baToMem64 mem, stk := []
  }
  let fndPC := fn.entry.toNat + d.foundOff
  let exitPC := fn.entry.toNat + d.exitOff
  let fuel := 32 * (max (i0 + 1) lim + 4)
  let (expFound, expI, expV) := refScanU64AndNz d.idx32 i0 lim words mask
  let expOff := if expFound then d.foundOff else d.exitOff
  let expPC := fn.entry.toNat + expOff
  let liveExit := liveIn.getD expOff #[]
  if hhi : hi0.size < USize.size then
    match stepAVMUntilAny P [fndPC, exitPC] fuel s0,
          execScanU64AVM d fn.entry.toNat s0,
          execScanU64Frame d f0 mem,
          execScanU64Hi d hi0 mem hhi,
          scanU64AndNz d.idx32 iU limU base mask mem with
    | some sA, some sK, some (offFr, fFr), some (offHi, hiOut), some (fndRaw, iRaw, vRaw) =>
      let fHi := hiToFrame hiOut fn.numSlots.toNat
      sA.pc == expPC && sK.pc == expPC && offFr == expOff && offHi == expOff &&
      fndRaw == expFound && iRaw == expI && vRaw == expV &&
      AVM.frameGet sK.frame d.sIdx == expI && AVM.frameGet sK.frame d.sVal == expV &&
      frameAgreeBool fn.numSlots.toNat liveExit sK.frame sA.frame &&
      sK.frame == fFr && fHi == fFr
    | _, _, _, _, _ => false
  else false

-- Arisca `ar_apply` `u64_and_nz` recognition, negative validator, differential parity & trap parity
#guard
  match compileFused ariscaPrepassMod with
  | none => false
  | some P =>
    let all := recognizeProgScanKernels P
    match all[0]? with
    | some (fi, ScanKernelDesc.u64AndNz d) =>
      let fn := P.fns[fi]!
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      let slBad0 := sl.set! d.headerOff (.mov 0 0)
      let slBad4 := sl.set! (d.headerOff + 4) (.mov 0 0)
      let slBad6 := sl.set! (d.headerOff + 6) (.mov 0 0)
      let okRecog :=
        all.size == 1 && P.fnNames[fi]! == "ar_apply" && d.idx32 &&
        checkScanU64AndNzAt fn sl liveIn d.headerOff == some d &&
        (checkScanU64AndNzAt fn sl liveIn (d.headerOff + 1)).isNone &&
        (checkScanU64AndNzAt fn slBad0 liveIn d.headerOff).isNone &&
        (checkScanU64AndNzAt fn slBad4 liveIn d.headerOff).isNone &&
        (checkScanU64AndNzAt fn slBad6 liveIn d.headerOff).isNone
      let mask : UInt64 := 0x00ff00ff00ff00ff
      let wordsHit0 : List UInt64 := [0x010000, 0, 0, 0, 0, 0]
      let wordsHit3 : List UInt64 := [0xff00ff00ff00ff00, 0, 0xaa00, 0x0005, 0, 0]
      let wordsHit5 : List UInt64 := [0, 0, 0, 0, 0, 0x0000000000000080]
      let wordsMiss : List UInt64 := [0xff00ff00ff00ff00, 0, 0, 0, 0, 0]
      let t1 := checkScanU64Case P fn d 0 6 wordsHit0 mask
      let t2 := checkScanU64Case P fn d 0 6 wordsHit3 mask
      let t3 := checkScanU64Case P fn d 0 6 wordsHit5 mask
      let t4 := checkScanU64Case P fn d 0 6 wordsMiss mask
      let t5 := checkScanU64Case P fn d 2 6 wordsHit3 mask
      let t6 := checkScanU64Case P fn d 5 5 wordsMiss mask
      -- Out-of-bounds trap parity
      let smallMem := ByteArray.mk (Array.replicate 16 0)
      let fTrap : List UInt64 := Id.run do
        let mut f := List.replicate fn.numSlots.toNat 0
        f := f.set d.sIdx.toNat 0
        f := f.set d.sLim.toNat 6
        f := f.set d.sBase.toNat 0
        f := f.set d.sMask.toNat mask
        return f
      let sTrap : AVM.State := {
        pc := fn.entry.toNat + d.headerOff, frame := fTrap
        retCount := fn.retCount.toNat, mem := baToMem64 smallMem, stk := []
      }
      let okTrap :=
        !checkScanU64Bounds d.idx32 0 6 0 smallMem &&
        (scanU64AndNz d.idx32 0 6 0 mask smallMem).isNone &&
        (execScanU64Frame d fTrap smallMem).isNone &&
        (execScanU64AVM d fn.entry.toNat sTrap).isNone &&
        stepAVMTrapsAny P [fn.entry.toNat + d.foundOff, fn.entry.toNat + d.exitOff] 120 sTrap
      okRecog && t1 && t2 && t3 && t4 && t5 && t6 && okTrap
    | _ => false

/-! ## 5. Kernel Axiom Audit (`<= std3`, `0` sorry, `0` unsafe, `0` extern) -/

/--
info: 'LeanQbe.T.FastInterp.limbAddStep_eq_evalAddc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbAddStep_eq_evalAddc

/--
info: 'LeanQbe.T.FastInterp.limbAddNCore_refines_mem64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbAddNCore_refines_mem64

/--
info: 'LeanQbe.T.FastInterp.runLimbAddRaw_refines_execAVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runLimbAddRaw_refines_execAVM

/--
info: 'LeanQbe.T.FastInterp.execLimbAddFrame_refines_AVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execLimbAddFrame_refines_AVM

/--
info: 'LeanQbe.T.FastInterp.execLimbAddHi_refines_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execLimbAddHi_refines_frame

/--
info: 'LeanQbe.T.FastInterp.checkLimbAddAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLimbAddAt_sound

/--
info: 'LeanQbe.T.FastInterp.limbAdd_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbAdd_concrete_equiv

/--
info: 'LeanQbe.T.FastInterp.scanU64AndNzCore_refines_mem64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU64AndNzCore_refines_mem64

/--
info: 'LeanQbe.T.FastInterp.scanU64AndNz_refines_execAVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU64AndNz_refines_execAVM

/--
info: 'LeanQbe.T.FastInterp.execScanU64Frame_refines_AVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execScanU64Frame_refines_AVM

/--
info: 'LeanQbe.T.FastInterp.scanU8SkipWsCore_refines_mem64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU8SkipWsCore_refines_mem64

/--
info: 'LeanQbe.T.FastInterp.scanU8SkipWs_refines_execAVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU8SkipWs_refines_execAVM

/--
info: 'LeanQbe.T.FastInterp.execScanU8WsFrame_refines_AVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execScanU8WsFrame_refines_AVM

/--
info: 'LeanQbe.T.FastInterp.scanU8ParseDecCore_refines_mem64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU8ParseDecCore_refines_mem64

/--
info: 'LeanQbe.T.FastInterp.scanU8ParseDec_refines_execAVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU8ParseDec_refines_execAVM

/--
info: 'LeanQbe.T.FastInterp.execScanU8DecFrame_refines_AVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execScanU8DecFrame_refines_AVM

/--
info: 'LeanQbe.T.FastInterp.checkScanU64AndNzAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU64AndNzAt_sound

/--
info: 'LeanQbe.T.FastInterp.checkScanU8WsAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU8WsAt_sound

/--
info: 'LeanQbe.T.FastInterp.checkScanU8DecAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU8DecAt_sound

/--
info: 'LeanQbe.T.FastInterp.scanU64_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU64_concrete_equiv

/--
info: 'LeanQbe.T.FastInterp.scanU8Ws_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU8Ws_concrete_equiv

/--
info: 'LeanQbe.T.FastInterp.scanU8Dec_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU8Dec_concrete_equiv

end LeanQbeTest.T.FastInterp.ScanLimbKernelTest
