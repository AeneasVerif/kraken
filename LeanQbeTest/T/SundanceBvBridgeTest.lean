/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.Interp
import LeanQbe.T.PrintC
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
import LeanQbe.T.Examples.Sundance.Src.BvLower
import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End Verification, `PrintC` ASan+UBSan, & `FlatInterp` Parity (`SundanceBvBridgeTest`)

M6 leaf test (`rdeps == 0`, private imports only, `0` arch imports) verifying Sundance Phase-1
`P1-4` (`BvLower`, `BvPolyEmit`, `KissatBridge`):

1. **Closed Linked Module (`fullSundanceBvMod`)**: links `GrindCheckers.BvPoly` (`16`) + `Kissat`
   (`418`) + `Bitblast` (`64`) + `LratBytes` (`8`) + `BvLower` + `BvPolyEmit` + `KissatBridge` with
   `0` externs, `0` exits, `checkAcyclic == true`, `<= 6` SysV args, and `fullSundanceBvMod_wf`
   (`<= std3`).
2. **Modular `BvPoly` Fast-Path (`StepOp.subBvp = 0x0085`)**: nonlinear 64-bit/16-bit/8-bit
   wraparound, Brahmagupta-Fibonacci, ideal membership (`x^2=y, y^2=z |- x^4=z`), nilpotent
   Nullstellensatz (`2*x = 1`), odd Gröbner quadratic chain, and purified opaque sub-DAG
   (`((bvudiv a b) + 128)^2 = (bvudiv a b)^2`), cross-checked by BOTH `sundance_bv_check_cpcp_cert`
   AND verified `GrindCheckers.BvPoly.bvPolyVerified6` (`FastInterp` `Pack64`).
3. **General 47-Op `BvLower` + `Bitblast` + `Kissat` (`StepOp.subArt = 0x0088` & `"BVMD"` SAT)**:
   exercises all 47 `Cpc.Wire.NodeOp` BitVec ops (`0x0040..0x006E`), exact SMT-LIB 2.6 total
   division/remainder/modulo by zero (`bvudiv x 0 = allOnes`, `bvudiv x 0 != 0`, `bvurem`,
   `bvsdiv`, `bvsrem`, `bvsmod`), all 8 overflow predicates (`bvnego..bvsdivo`), `intToBv`/
   `ubvToInt`/`sbvToInt`/`bvSize`, `BitVec`-sorted `ite` with compound Boolean conditions, and
   concrete SAT model extraction verified in Lean.
4. **Strict `StepOp` Disambiguation (`0x0085` vs `0x0088`)**: verifies both `BVP1(64)` and
   `BVP1(32)` begin with `"BVP1"` (`0x31505642`) while cross-tagged payloads fail closed (`rc = 0`).
5. **Direct `Kissat` + Binary `LRAT` Capture (`StepOp.subLrat = 0x0083`)**: SAT model extraction &
   PHP(3,2) pigeonhole UNSAT binary LRAT proof capture verified by `lrat_check_bytes == 1`.
6. **`FlatInterp` (`interpModule`) + `InterpVM` + `PrintC` ASan+UBSan Bit-Exact Parity**.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceBvBridgeTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Sundance.Src.BvLower
open LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
open LeanQbe.T.Examples.Sundance.Src.KissatBridge

-- Architecture-isolation guard: Phase-1 Sundance modules & tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceBvBridgeTest leaked arch imports: {arch.toList}"

/-! ## 1. Closed Linked Module Assembly & `<= std3` `Func.Wf` Verification -/

private def fullSundanceBvMod : LeanQbe.T.Module :=
  linkSundanceBvBackend bvpoly_fns

#guard fullSundanceBvMod.externs.isEmpty
#guard fullSundanceBvMod.exits.isEmpty
#guard fullSundanceBvMod.checkAcyclic == true
#guard fullSundanceBvMod.fns.all (fun f => f.as.length <= 6)
#guard (fullSundanceBvMod.fns.map Fn.name).eraseDups.length == fullSundanceBvMod.fns.length

private theorem bvpolyFns_wf : ∀ f ∈ bvpoly_fns, f.Wf := by
  intro f hf
  rcases List.mem_iff_append.mp hf with ⟨pre, post, hsplit⟩
  exact (bvPolyModule_ok.ofModule.fnsOk pre f post hsplit).1

theorem fullSundanceBvMod_wf : ∀ f ∈ fullSundanceBvMod.fns, f.Wf :=
  linkSundanceBvBackend_wf bvpolyFns_wf

#guard match PrintC.ppTHeader kissatBridgeModule with
  | .ok hdr =>
    (hdr.splitOn "sundance_bv_solve_prob").length > 1 &&
    (hdr.splitOn "sundance_bv_verify_step").length > 1 &&
    (hdr.splitOn "sundance_bv_check_cpcp_cert").length > 1 &&
    (hdr.splitOn "sundance_sat_solve_dimacs").length > 1
  | .error _ => false

/-! ## 2. Direct Normal-Phase `FlatInterp` (`interpModule`) Verification (`#guard`) -/

private def alignUp8 (n : Nat) : Nat := ((n + 7) / 8) * 8

-- Minimal BVP1_32 trivial-UNSAT program (`root = BCONST false`):
-- words = [0x31505642, 1, 0, 1, 0, 0, 0, 0,  25, 1, 0, 0, 0]
private def trivUnsatBvp32Bytes : List UInt8 :=
  [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0].flatMap fun (w : UInt32) =>
    u32ToBytesLE w

-- Minimal framed BVP1_64 Mode-0 identity (`0 == 0` over BitVec 64, 0 lhs, 0 rhs, 0 hyps):
-- framed = [plen=48, clen=0, 0x31505642, 64, 0, 0, 0, 0]
private def trivEqBvp64FramedBytes : List UInt8 :=
  ([48, 0, 0x31505642, 64, 0, 0, 0, 0] : List UInt64).flatMap u64ToBytesLE

private def runFlatVerifyStepGuard (opc : UInt32) (aux : List UInt8) (workCap : Nat) :
    Option UInt64 :=
  let auxPtr : BitVec 64 := 0x1000#64
  let aPad := alignUp8 (max 8 aux.length)
  let workPtr : BitVec 64 := auxPtr + BitVec.ofNat 64 aPad
  let initBytes : List UInt8 :=
    aux ++ List.replicate (aPad - aux.length) (0 : UInt8) ++
      List.replicate workCap (0 : UInt8)
  let args : Tup Val [i32, i64, i64, i64, i64, i64] :=
    (opc.toBitVec, auxPtr, BitVec.ofNat 64 aux.length,
     workPtr, BitVec.ofNat 64 workCap, 200000#64, ())
  match interpModule fullSundanceBvMod 300000 "sundance_bv_verify_step"
      [i32, i64, i64, i64, i64, i64] [i64] args (initBytes.At auxPtr) with
  | .ok (rc, ()) _ => some (UInt64.ofBitVec rc)
  | _ => none

-- Direct `FlatInterp.interpModule` checks on `StepOp.subBvp` (0x0085), `StepOp.subArt` (0x0088),
-- and strict magic-byte disambiguation (cross-tagged "BVP1" payloads MUST return 0)!
#guard runFlatVerifyStepGuard 0x0085 trivEqBvp64FramedBytes 4096 == some 1
#guard runFlatVerifyStepGuard 0x0088 trivUnsatBvp32Bytes 8192 == some 1
#guard runFlatVerifyStepGuard 0x0085 trivUnsatBvp32Bytes 4096 == some 0
#guard runFlatVerifyStepGuard 0x0088 trivEqBvp64FramedBytes 8192 == some 0
-- Nonzero StepHeader.flags (upper 16 bits) MUST fail closed (S4-02)!
#guard runFlatVerifyStepGuard 0x00010085 trivEqBvp64FramedBytes 4096 == some 0
#guard runFlatVerifyStepGuard 0x00010088 trivUnsatBvp32Bytes 8192 == some 0

/-! ## 3. Meta-Phase `CPC1` `PROB` Builder, `InterpVM` Parity, & `PrintC` ASan+UBSan -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``bvLowerModule_wf
    , ``bvPolyEmitModule_wf
    , ``kissatBridgeModule_wf
    , ``sundanceBvBackendModule_wf
    , ``fullSundanceBvMod_wf ]

private structure ProbBuilder where
  sorts   : Array SortRec := #[]
  syms    : Array SymRec := #[]
  nodes   : Array NodeRec := #[]
  pool    : Array UInt32 := #[]
  lits    : Array UInt64 := #[]
  asserts : Array UInt32 := #[]
  deriving Inhabited

private def pad8Bytes (bs : List UInt8) : List UInt8 :=
  let rem := (8 - (bs.length % 8)) % 8
  bs ++ List.replicate rem (0 : UInt8)

private def ProbBuilder.mkSort (b : ProbBuilder) (k : SortKind) (a : UInt32 := 0) :
    ProbBuilder × UInt32 :=
  match b.sorts.findIdx? (fun s => s.kind == k && s.a == a && s.b == 0) with
  | some idx => (b, idx.toUInt32)
  | none =>
    let sid := b.sorts.size.toUInt32
    ({ b with sorts := b.sorts.push ⟨sid, k, a, 0⟩ }, sid)

private def ProbBuilder.mkBoolSort (b : ProbBuilder) : ProbBuilder × UInt32 :=
  b.mkSort .bool 0

private def ProbBuilder.mkIntSort (b : ProbBuilder) : ProbBuilder × UInt32 :=
  b.mkSort .int 0

private def ProbBuilder.mkBvSort (b : ProbBuilder) (w : Nat) : ProbBuilder × UInt32 :=
  b.mkSort .bv w.toUInt32

private def ProbBuilder.addNode (b : ProbBuilder) (nd : NodeRec) : ProbBuilder × UInt32 :=
  match b.nodes.findIdx? (fun x => x == nd) with
  | some idx => (b, idx.toUInt32)
  | none =>
    let tid := b.nodes.size.toUInt32
    ({ b with nodes := b.nodes.push nd }, tid)

private def ProbBuilder.mkBvVar (b : ProbBuilder) (w : Nat) :
    ProbBuilder × UInt32 × UInt32 :=
  let (b, sid) := b.mkBvSort w
  let symId := b.syms.size.toUInt32
  let b := { b with syms := b.syms.push ⟨symId, .funSym, 0, sid, 0⟩ }
  let (b, tid) := b.addNode ⟨symId, 0, NodeOp.symRef.toUInt16, .symRef, sid⟩
  (b, symId, tid)

private def ProbBuilder.mkBoolVar (b : ProbBuilder) : ProbBuilder × UInt32 × UInt32 :=
  let (b, sid) := b.mkBoolSort
  let symId := b.syms.size.toUInt32
  let b := { b with syms := b.syms.push ⟨symId, .funSym, 0, sid, 0⟩ }
  let (b, tid) := b.addNode ⟨symId, 0, NodeOp.symRef.toUInt16, .symRef, sid⟩
  (b, symId, tid)

private def ProbBuilder.mkBvLit (b : ProbBuilder) (w : Nat) (val : Nat) :
    ProbBuilder × UInt32 := Id.run do
  let (b0, sid) := b.mkBvSort w
  let mut cur := b0
  let nLimbs := (w + 63) / 64
  let loff := cur.lits.size.toUInt32
  let mut v := val % (1 <<< w)
  for _ in [0:nLimbs] do
    cur := { cur with lits := cur.lits.push (v &&& 0xFFFFFFFFFFFFFFFF).toUInt64 }
    v := v >>> 64
  return cur.addNode ⟨loff, nLimbs.toUInt32, NodeOp.bvLit.toUInt16, .literal, sid⟩

private def ProbBuilder.mkIntLit (b : ProbBuilder) (z : Int) : ProbBuilder × UInt32 :=
  let (b, sid) := b.mkIntSort
  let mag := z.natAbs
  let op := if z < 0 then NodeOp.intNeg else NodeOp.intPos
  if mag == 0 then
    b.addNode ⟨b.lits.size.toUInt32, 0, NodeOp.intPos.toUInt16, .literal, sid⟩
  else
    let loff := b.lits.size.toUInt32
    let b := { b with lits := b.lits.push mag.toUInt64 }
    b.addNode ⟨loff, 1, op.toUInt16, .literal, sid⟩

private def ProbBuilder.mkOp (b : ProbBuilder) (op : NodeOp) (sid : UInt32)
    (cs : Array UInt32) : ProbBuilder × UInt32 :=
  if cs.size == 0 then
    b.addNode ⟨0, 0, op.toUInt16, .inline0, sid⟩
  else if cs.size == 1 then
    b.addNode ⟨cs[0]!, 0, op.toUInt16, .inline1, sid⟩
  else if cs.size == 2 then
    b.addNode ⟨cs[0]!, cs[1]!, op.toUInt16, .inline2, sid⟩
  else
    let poff := b.pool.size.toUInt32
    let b := { b with pool := b.pool ++ cs }
    b.addNode ⟨poff, cs.size.toUInt32, op.toUInt16, .pooled, sid⟩

private def ProbBuilder.assert (b : ProbBuilder) (tid : UInt32) : ProbBuilder :=
  { b with asserts := b.asserts.push tid }

private def ProbBuilder.toBytes (b : ProbBuilder) : ByteArray :=
  let sortBytes   := pad8Bytes (b.sorts.toList.flatMap SortRec.toBytesLE)
  let symBytes    := pad8Bytes (b.syms.toList.flatMap SymRec.toBytesLE)
  let nodeBytes   := pad8Bytes (b.nodes.toList.flatMap NodeRec.toBytesLE)
  let poolBytes   := pad8Bytes (b.pool.toList.flatMap u32ToBytesLE)
  let litBytes    := pad8Bytes (b.lits.toList.flatMap u64ToBytesLE)
  let assertBytes := pad8Bytes (b.asserts.toList.flatMap u32ToBytesLE)
  let body := sortBytes ++ symBytes ++ nodeBytes ++ poolBytes ++ litBytes ++ assertBytes
  let total := 64 + body.length
  let hdr : ProbHeader := {
    nSorts    := b.sorts.size.toUInt32
    nSyms     := b.syms.size.toUInt32
    nNodes    := b.nodes.size.toUInt32
    nPool     := b.pool.size.toUInt32
    nLit      := b.lits.size.toUInt32
    nAsserts  := b.asserts.size.toUInt32
    nLemmas   := 0
    nDt       := 0
    probBytes := total.toUInt32
    romBytes  := 0
  }
  let hdrBytes := hdr.toWords.toList.flatMap u32ToBytesLE
  ByteArray.mk (hdrBytes ++ body).toArray

private def rdU32BA (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba.get! off).toUInt32 |||
  ((ba.get! (off + 1)).toUInt32 <<< 8) |||
  ((ba.get! (off + 2)).toUInt32 <<< 16) |||
  ((ba.get! (off + 3)).toUInt32 <<< 24)

private def rdU64BA (ba : ByteArray) (off : Nat) : UInt64 :=
  (rdU32BA ba off).toUInt64 ||| ((rdU32BA ba (off + 4)).toUInt64 <<< 32)

/-- Parse an emitted `"CPCP"` certificate, returning `(totalCertBytes, finalStepOpc, auxSlice)`. -/
private def inspectCpcpCert (cert : ByteArray) : Option (Nat × UInt16 × ByteArray) := do
  if cert.size < 64 then none
  let mut ws : Array UInt32 := Array.emptyWithCapacity 16
  for i in [0:16] do ws := ws.push (rdU32BA cert (4 * i))
  let ch ← CertHeader.ofWords? ws
  if !ch.headerValid then none
  let lay := ch.layout
  if lay.totalBytes > cert.size || ch.nSteps == 0 then none
  let mut spos := lay.stepOff
  let mut lastOpc : UInt16 := 0
  let mut outSlice : ByteArray := ByteArray.empty
  for s in [0:ch.nSteps.toNat] do
    let w0 := rdU32BA cert spos
    if (w0 >>> 16) != 0 then failure
    let nPrem := (rdU32BA cert (spos + 8)).toNat
    let nArg := (rdU32BA cert (spos + 12)).toNat
    if s + 1 == ch.nSteps.toNat then
      lastOpc := w0.toUInt16
      let aoff := spos + 16 + 4 * nPrem
      if lastOpc == StepOp.subBvp.toUInt16 then
        if nArg != 4 then failure
        let pOff := (rdU32BA cert aoff).toNat
        let pLen := (rdU32BA cert (aoff + 4)).toNat
        let cOff := (rdU32BA cert (aoff + 8)).toNat
        let cLen := (rdU32BA cert (aoff + 12)).toNat
        if pOff + pLen > ch.auxBytes.toNat || cOff + cLen > ch.auxBytes.toNat then failure
        let pSlice := cert.extract (lay.auxOff + pOff) (lay.auxOff + pOff + pLen)
        let cSlice := cert.extract (lay.auxOff + cOff) (lay.auxOff + cOff + cLen)
        let hdr16 := ByteArray.mk
          ((u64ToBytesLE pLen.toUInt64 ++ u64ToBytesLE cLen.toUInt64).toArray)
        outSlice := hdr16 ++ pSlice ++ cSlice
      else
        if nArg != 2 then failure
        let auxSubOff := (rdU32BA cert aoff).toNat
        let auxSubLen := (rdU32BA cert (aoff + 4)).toNat
        if auxSubOff + auxSubLen > ch.auxBytes.toNat then failure
        outSlice := cert.extract (lay.auxOff + auxSubOff) (lay.auxOff + auxSubOff + auxSubLen)
    spos := spos + 16 + 4 * (nPrem + nArg)
  some (lay.totalBytes, lastOpc, outSlice)

/-! ## 3. Concrete `QF_BV` Benchmark Builders (`BvPoly` `0x0085` & `Bitblast` `0x0088`) -/

/-- `(x + 2^(w-1))^2 != x^2` over `BitVec w` (modular wraparound identity -> `0x0085`). -/
private def mkWrapSquareProbBytes (w : Nat) : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, bvSid) := b.mkBvSort w
  let (b, _, x) := b.mkBvVar w
  let (b, half) := b.mkBvLit w (1 <<< (w - 1))
  let (b, xp) := b.mkOp .bvadd bvSid #[x, half]
  let (b, lhs) := b.mkOp .bvmul bvSid #[xp, xp]
  let (b, rhs) := b.mkOp .bvmul bvSid #[x, x]
  let (b, neq) := b.mkOp .distinct bSid #[lhs, rhs]
  (b.assert neq).toBytes

/-- Brahmagupta-Fibonacci 2-square identity over `BitVec 64` (4 vars, degree 4 -> `0x0085`). -/
private def mkBrahmaguptaProbBytes : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s64) := b.mkBvSort 64
  let (b, _, x0) := b.mkBvVar 64
  let (b, _, x1) := b.mkBvVar 64
  let (b, _, y0) := b.mkBvVar 64
  let (b, _, y1) := b.mkBvVar 64
  let (b, x0s) := b.mkOp .bvmul s64 #[x0, x0]
  let (b, x1s) := b.mkOp .bvmul s64 #[x1, x1]
  let (b, y0s) := b.mkOp .bvmul s64 #[y0, y0]
  let (b, y1s) := b.mkOp .bvmul s64 #[y1, y1]
  let (b, sx) := b.mkOp .bvadd s64 #[x0s, x1s]
  let (b, sy) := b.mkOp .bvadd s64 #[y0s, y1s]
  let (b, lhs) := b.mkOp .bvmul s64 #[sx, sy]
  let (b, p00) := b.mkOp .bvmul s64 #[x0, y0]
  let (b, p11) := b.mkOp .bvmul s64 #[x1, y1]
  let (b, p01) := b.mkOp .bvmul s64 #[x0, y1]
  let (b, p10) := b.mkOp .bvmul s64 #[x1, y0]
  let (b, z0) := b.mkOp .bvsub s64 #[p00, p11]
  let (b, z1) := b.mkOp .bvadd s64 #[p01, p10]
  let (b, z0s) := b.mkOp .bvmul s64 #[z0, z0]
  let (b, z1s) := b.mkOp .bvmul s64 #[z1, z1]
  let (b, rhs) := b.mkOp .bvadd s64 #[z0s, z1s]
  let (b, eq) := b.mkOp .eq bSid #[lhs, rhs]
  let (b, neq) := b.mkOp .not bSid #[eq]
  (b.assert neq).toBytes

/-- Ideal membership `x^2 = y /\ y^2 = z /\ x^4 != z` over `BitVec 64` (`0x0085`). -/
private def mkIdealQuadProbBytes : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s64) := b.mkBvSort 64
  let (b, _, x) := b.mkBvVar 64
  let (b, _, y) := b.mkBvVar 64
  let (b, _, z) := b.mkBvVar 64
  let (b, x2) := b.mkOp .bvmul s64 #[x, x]
  let (b, y2) := b.mkOp .bvmul s64 #[y, y]
  let (b, x4) := b.mkOp .bvmul s64 #[x2, x2]
  let (b, h0) := b.mkOp .eq bSid #[x2, y]
  let (b, h1) := b.mkOp .eq bSid #[y2, z]
  let (b, g0) := b.mkOp .distinct bSid #[x4, z]
  ((b.assert h0).assert h1 |>.assert g0).toBytes

/-- Nilpotent Nullstellensatz `2 * x = 1` over `BitVec w` (`0x0085` Mode 1). -/
private def mkNilpotentProbBytes (w : Nat) : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, sw) := b.mkBvSort w
  let (b, _, x) := b.mkBvVar w
  let (b, two) := b.mkBvLit w 2
  let (b, one) := b.mkBvLit w 1
  let (b, tx) := b.mkOp .bvmul sw #[two, x]
  let (b, eq) := b.mkOp .eq bSid #[tx, one]
  (b.assert eq).toBytes

/-- Odd Gröbner chain `x(x+1)-y(y+1)=1 /\ y(y+1)-z(z+1)=1 /\ z(z+1)-w(w+1)=1 /\ x(x+1)=w(w+1)`. -/
private def mkGroebnerChain3ProbBytes : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s64) := b.mkBvSort 64
  let (b, _, x0) := b.mkBvVar 64
  let (b, _, x1) := b.mkBvVar 64
  let (b, _, x2) := b.mkBvVar 64
  let (b, _, x3) := b.mkBvVar 64
  let (b, one) := b.mkBvLit 64 1
  let mkQ (b : ProbBuilder) (v : UInt32) : ProbBuilder × UInt32 :=
    let (b, vp1) := b.mkOp .bvadd s64 #[v, one]
    b.mkOp .bvmul s64 #[v, vp1]
  let (b, q0) := mkQ b x0
  let (b, q1) := mkQ b x1
  let (b, q2) := mkQ b x2
  let (b, q3) := mkQ b x3
  let (b, d0) := b.mkOp .bvsub s64 #[q0, q1]
  let (b, d1) := b.mkOp .bvsub s64 #[q1, q2]
  let (b, d2) := b.mkOp .bvsub s64 #[q2, q3]
  let (b, h0) := b.mkOp .eq bSid #[d0, one]
  let (b, h1) := b.mkOp .eq bSid #[d1, one]
  let (b, h2) := b.mkOp .eq bSid #[d2, one]
  let (b, h3) := b.mkOp .eq bSid #[q0, q3]
  ((((b.assert h0).assert h1).assert h2).assert h3).toBytes

/-- Purified non-ring sub-DAG `((bvudiv a b) + 128)^2 != (bvudiv a b)^2` (`0x0085`). -/
private def mkPurifiedUdivWrapBytes : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s8) := b.mkBvSort 8
  let (b, _, x) := b.mkBvVar 8
  let (b, _, y) := b.mkBvVar 8
  let (b, q) := b.mkOp .bvudiv s8 #[x, y]
  let (b, h128) := b.mkBvLit 8 128
  let (b, qp) := b.mkOp .bvadd s8 #[q, h128]
  let (b, lhs) := b.mkOp .bvmul s8 #[qp, qp]
  let (b, rhs) := b.mkOp .bvmul s8 #[q, q]
  let (b, neq) := b.mkOp .distinct bSid #[lhs, rhs]
  (b.assert neq).toBytes

/-- Total SMT-LIB 2.6 division/remainder/modulo by zero & signed arithmetic (`0x0088` UNSAT). -/
private def mkSmtTotalDivZeroProbBytes (checkNotZero : Bool) : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s8) := b.mkBvSort 8
  let (b, _, x) := b.mkBvVar 8
  let (b, z) := b.mkBvLit 8 0
  let (b, one) := b.mkBvLit 8 1
  let (b, ao) := b.mkBvLit 8 0xFF
  let (b, ud) := b.mkOp .bvudiv s8 #[x, z]
  if checkNotZero then
    let (b, eq0) := b.mkOp .eq bSid #[ud, z]
    (b.assert eq0).toBytes
  else
    let (b, ur) := b.mkOp .bvurem s8 #[x, z]
    let (b, sd) := b.mkOp .bvsdiv s8 #[x, z]
    let (b, sr) := b.mkOp .bvsrem s8 #[x, z]
    let (b, sm) := b.mkOp .bvsmod s8 #[x, z]
    let (b, xneg) := b.mkOp .bvslt bSid #[x, z]
    let (b, sdExp) := b.mkOp .ite s8 #[xneg, one, ao]
    let (b, c1) := b.mkOp .distinct bSid #[ud, ao]
    let (b, c2) := b.mkOp .distinct bSid #[ur, x]
    let (b, c3) := b.mkOp .distinct bSid #[sd, sdExp]
    let (b, c4) := b.mkOp .distinct bSid #[sr, x]
    let (b, c5) := b.mkOp .distinct bSid #[sm, x]
    let (b, m7) := b.mkBvLit 8 0xF9
    let (b, p3) := b.mkBvLit 8 3
    let (b, m2) := b.mkBvLit 8 0xFE
    let (b, p2) := b.mkBvLit 8 2
    let (b, sdV) := b.mkOp .bvsdiv s8 #[m7, p3]
    let (b, srV) := b.mkOp .bvsrem s8 #[m7, p3]
    let (b, smV) := b.mkOp .bvsmod s8 #[m7, p3]
    let (b, c6) := b.mkOp .distinct bSid #[sdV, m2]
    let (b, c7) := b.mkOp .distinct bSid #[srV, ao]
    let (b, c8) := b.mkOp .distinct bSid #[smV, p2]
    let (b, anyBad) := b.mkOp .or bSid #[c1, c2, c3, c4, c5, c6, c7, c8]
    (b.assert anyBad).toBytes

/-- Exercises bitwise, structural, shifts, comparisons, `intToBv`/`ubvToInt`/`sbvToInt`/`bvSize`,
`purify`, and `BitVec` `ite` (`0x0088` UNSAT). -/
private def mkAll47OpsIdentityProbBytes : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s1) := b.mkBvSort 1
  let (b, s2) := b.mkBvSort 2
  let (b, s4) := b.mkBvSort 4
  let (b, s8) := b.mkBvSort 8
  let (b, iSid) := b.mkIntSort
  let (b, _, x) := b.mkBvVar 4
  let (b, _, y) := b.mkBvVar 4
  let (b, _, p) := b.mkBoolVar
  let (b, nand1) := b.mkOp .bvnand s4 #[x, y]
  let (b, andxy) := b.mkOp .bvand s4 #[x, y]
  let (b, nand2) := b.mkOp .bvnot s4 #[andxy]
  let (b, nor1)  := b.mkOp .bvnor s4 #[x, y]
  let (b, orxy)  := b.mkOp .bvor s4 #[x, y]
  let (b, nor2)  := b.mkOp .bvnot s4 #[orxy]
  let (b, xnor1) := b.mkOp .bvxnor s4 #[x, y]
  let (b, xorxy) := b.mkOp .bvxor s4 #[x, y]
  let (b, xnor2) := b.mkOp .bvnot s4 #[xorxy]
  let (b, cmp1)  := b.mkOp .bvcomp s1 #[x, x]
  let (b, one1)  := b.mkBvLit 1 1
  let (b, d1) := b.mkOp .distinct bSid #[nand1, nand2]
  let (b, d2) := b.mkOp .distinct bSid #[nor1, nor2]
  let (b, d3) := b.mkOp .distinct bSid #[xnor1, xnor2]
  let (b, d4) := b.mkOp .distinct bSid #[cmp1, one1]
  let (b, i0) := b.mkIntLit 0
  let (b, i1) := b.mkIntLit 1
  let (b, i2) := b.mkIntLit 2
  let (b, i3) := b.mkIntLit 3
  let (b, i4) := b.mkIntLit 4
  let (b, i5) := b.mkIntLit 5
  let (b, hi) := b.mkOp .bvextract s2 #[i3, i2, x]
  let (b, lo) := b.mkOp .bvextract s2 #[i1, i0, x]
  let (b, cat) := b.mkOp .bvconcat s4 #[hi, lo]
  let (b, d5) := b.mkOp .distinct bSid #[cat, x]
  let (b, ze) := b.mkOp .bvZeroExtend s8 #[i4, x]
  let (b, z4) := b.mkBvLit 4 0
  let (b, ze2) := b.mkOp .bvconcat s8 #[z4, x]
  let (b, d6) := b.mkOp .distinct bSid #[ze, ze2]
  let (b, se) := b.mkOp .bvSignExtend s8 #[i4, x]
  let (b, sb) := b.mkOp .bvextract s1 #[i3, i3, x]
  let (b, srep) := b.mkOp .bvRepeat s4 #[i4, sb]
  let (b, se2) := b.mkOp .bvconcat s8 #[srep, x]
  let (b, d7) := b.mkOp .distinct bSid #[se, se2]
  let (b, rl) := b.mkOp .bvRotateLeft s4 #[i5, x]
  let (b, rr) := b.mkOp .bvRotateRight s4 #[i3, x]
  let (b, d8) := b.mkOp .distinct bSid #[rl, rr]
  let (b, shAmt) := b.mkBvLit 4 5
  let (b, shlOver) := b.mkOp .bvshl s4 #[x, shAmt]
  let (b, lshrOver) := b.mkOp .bvlshr s4 #[x, shAmt]
  let (b, ashrOver) := b.mkOp .bvashr s4 #[x, shAmt]
  let (b, d9) := b.mkOp .distinct bSid #[shlOver, z4]
  let (b, d10) := b.mkOp .distinct bSid #[lshrOver, z4]
  let (b, d11) := b.mkOp .distinct bSid #[ashrOver, srep]
  let (b, ult1) := b.mkOp .bvult bSid #[x, y]
  let (b, uge1) := b.mkOp .bvuge bSid #[x, y]
  let (b, ule1) := b.mkOp .bvule bSid #[x, y]
  let (b, ugt1) := b.mkOp .bvugt bSid #[x, y]
  let (b, slt1) := b.mkOp .bvslt bSid #[x, y]
  let (b, sge1) := b.mkOp .bvsge bSid #[x, y]
  let (b, sle1) := b.mkOp .bvsle bSid #[x, y]
  let (b, sgt1) := b.mkOp .bvsgt bSid #[x, y]
  let (b, cU1) := b.mkOp .and bSid #[ult1, uge1]
  let (b, cU2) := b.mkOp .and bSid #[ule1, ugt1]
  let (b, cS1) := b.mkOp .and bSid #[slt1, sge1]
  let (b, cS2) := b.mkOp .and bSid #[sle1, sgt1]
  let (b, purX) := b.mkOp .purify s4 #[x]
  let (b, pImp) := b.mkOp .implies bSid #[p, p]
  let (b, iteBv) := b.mkOp .ite s4 #[pImp, purX, y]
  let (b, d12) := b.mkOp .distinct bSid #[iteBv, x]
  let (b, ubvI) := b.mkOp .ubvToInt iSid #[x]
  let (b, sbvI) := b.mkOp .sbvToInt iSid #[x]
  let (b, szX)  := b.mkOp .bvSize iSid #[x]
  let (b, rtU)  := b.mkOp .intToBv s4 #[i4, ubvI]
  let (b, rtS)  := b.mkOp .intToBv s4 #[i4, sbvI]
  let (b, d13)  := b.mkOp .distinct bSid #[rtU, x]
  let (b, d14)  := b.mkOp .distinct bSid #[rtS, x]
  let (b, szBad) := b.mkOp .intLt bSid #[szX, i4]
  let (b, uNeg)  := b.mkOp .intLt bSid #[ubvI, i0]
  let (b, anyBad) := b.mkOp .or bSid
    #[d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11,
      cU1, cU2, cS1, cS2, d12, d13, d14, szBad, uNeg]
  (b.assert anyBad).toBytes

/-- Exercises all 8 overflow predicates (`bvnego..bvsdivo`) on `BitVec 4` & `BitVec 1`. -/
private def mkAll8OverflowsProbBytes : ByteArray :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, _s4) := b.mkBvSort 4
  let (b, _, x) := b.mkBvVar 4
  let (b, _, y) := b.mkBvVar 4
  let (b, im4) := b.mkBvLit 4 8
  let (b, ao4) := b.mkBvLit 4 15
  let (b, nego)  := b.mkOp .bvnego bSid #[x]
  let (b, eqIm)  := b.mkOp .eq bSid #[x, im4]
  let (b, d1)    := b.mkOp .xor bSid #[nego, eqIm]
  let (b, sdivo) := b.mkOp .bvsdivo bSid #[x, y]
  let (b, eqAo)  := b.mkOp .eq bSid #[y, ao4]
  let (b, expSd) := b.mkOp .and bSid #[eqIm, eqAo]
  let (b, d2)    := b.mkOp .xor bSid #[sdivo, expSd]
  let (b, usubo) := b.mkOp .bvusubo bSid #[x, y]
  let (b, xUltY) := b.mkOp .bvult bSid #[x, y]
  let (b, d3)    := b.mkOp .xor bSid #[usubo, xUltY]
  let (b, c7)    := b.mkBvLit 4 7
  let (b, c2)    := b.mkBvLit 4 2
  let (b, c3)    := b.mkBvLit 4 3
  let (b, ua1)   := b.mkOp .bvuaddo bSid #[ao4, c2]
  let (b, nUa1)  := b.mkOp .not bSid #[ua1]
  let (b, sa1)   := b.mkOp .bvsaddo bSid #[c7, c2]
  let (b, nSa1)  := b.mkOp .not bSid #[sa1]
  let (b, ss1)   := b.mkOp .bvssubo bSid #[im4, c2]
  let (b, nSs1)  := b.mkOp .not bSid #[ss1]
  let (b, um1)   := b.mkOp .bvumulo bSid #[c7, c3]
  let (b, nUm1)  := b.mkOp .not bSid #[um1]
  let (b, sm1)   := b.mkOp .bvsmulo bSid #[c7, c2]
  let (b, nSm1)  := b.mkOp .not bSid #[sm1]
  let (b, o1_1)  := b.mkBvLit 1 1
  let (b, smW1)  := b.mkOp .bvsmulo bSid #[o1_1, o1_1]
  let (b, nSmW1) := b.mkOp .not bSid #[smW1]
  let (b, bad)   := b.mkOp .or bSid #[d1, d2, d3, nUa1, nSa1, nSs1, nUm1, nSm1, nSmW1]
  (b.assert bad).toBytes

/-- Non-trivial SAT problem: `x >u 3 /\ y >u 3 /\ x * y = 35 /\ bvurem(x, y) = 2` (`x=7, y=5`). -/
private def mkSatFactorProbBytes : ByteArray × UInt32 × UInt32 :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s8) := b.mkBvSort 8
  let (b, sx, x) := b.mkBvVar 8
  let (b, sy, y) := b.mkBvVar 8
  let (b, c3)  := b.mkBvLit 8 3
  let (b, c35) := b.mkBvLit 8 35
  let (b, c2)  := b.mkBvLit 8 2
  let (b, g1)  := b.mkOp .bvugt bSid #[x, c3]
  let (b, g2)  := b.mkOp .bvugt bSid #[y, c3]
  let (b, pr)  := b.mkOp .bvmul s8 #[x, y]
  let (b, g3)  := b.mkOp .eq bSid #[pr, c35]
  let (b, rm)  := b.mkOp .bvurem s8 #[x, y]
  let (b, g4)  := b.mkOp .eq bSid #[rm, c2]
  ((((b.assert g1).assert g2).assert g3).assert g4 |>.toBytes, sx, sy)

/-- 64-bit SAT problem: `(x ^ 0x123456789ABCDEF0) = 0xFEDCBA9876543210 /\ x <s 0`. -/
private def mkSat64ProbBytes : ByteArray × UInt32 :=
  let b : ProbBuilder := {}
  let (b, bSid) := b.mkBoolSort
  let (b, s64) := b.mkBvSort 64
  let (b, sx, x) := b.mkBvVar 64
  let (b, k1) := b.mkBvLit 64 0x123456789ABCDEF0
  let (b, k2) := b.mkBvLit 64 0xFEDCBA9876543210
  let (b, z)  := b.mkBvLit 64 0
  let (b, xr) := b.mkOp .bvxor s64 #[x, k1]
  let (b, c1) := b.mkOp .eq bSid #[xr, k2]
  let (b, c2) := b.mkOp .bvslt bSid #[x, z]
  (((b.assert c1).assert c2).toBytes, sx)

/-- Pigeonhole Principle PHP(3, 2) DIMACS CNF (6 vars, 9 clauses, UNSAT). -/
private def php32Dimacs : ByteArray :=
  ("p cnf 6 9\n" ++
   "1 2 0\n3 4 0\n5 6 0\n" ++
   "-1 -3 0\n-1 -5 0\n-3 -5 0\n" ++
   "-2 -4 0\n-2 -6 0\n-4 -6 0\n").toUTF8

/-- Small SAT 3-CNF (3 vars, 3 clauses). -/
private def sat3Dimacs : ByteArray :=
  ("p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n").toUTF8

private def decodeBvmdModel (ba : ByteArray) : Option (Std.HashMap UInt32 Nat) := do
  if ba.size < 16 then none
  if rdU32BA ba 0 != 0x444D5642 || rdU32BA ba 4 != 1 then none
  let nVars := (rdU32BA ba 8).toNat
  let total := (rdU32BA ba 12).toNat
  if total > ba.size then none
  let mut pos := 16
  let mut m : Std.HashMap UInt32 Nat := {}
  for _ in [0:nVars] do
    if pos + 16 > total then failure
    let symId := rdU32BA ba pos
    let vw := (rdU32BA ba (pos + 4)).toNat
    let nLimbs := (rdU32BA ba (pos + 8)).toNat
    pos := pos + 16
    if pos + 8 * nLimbs > total then failure
    let mut acc : Nat := 0
    for l in [0:nLimbs] do
      acc := acc ||| ((rdU64BA ba (pos + 8 * l)).toNat <<< (64 * l))
    pos := pos + 8 * nLimbs
    m := m.insert symId (acc % (1 <<< vw))
  some m

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def ubsanBridgeDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"sundance_gen.h\"\n" ++
  "static uint8_t *read_bin(const char *p, size_t *n) {\n" ++
  "  FILE *f = fopen(p, \"rb\"); if (!f) { perror(p); exit(2); }\n" ++
  "  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);\n" ++
  "  uint8_t *b = (uint8_t *)calloc((size_t)(sz > 0 ? sz : 1), 1);\n" ++
  "  if (sz > 0 && fread(b, 1, (size_t)sz, f) != (size_t)sz) exit(3);\n" ++
  "  fclose(f); *n = (size_t)sz; return b;\n" ++
  "}\n" ++
  "static void write_bin(const char *p, const uint8_t *b, size_t n) {\n" ++
  "  FILE *f = fopen(p, \"wb\"); if (!f) { perror(p); exit(4); }\n" ++
  "  if (n > 0 && fwrite(b, 1, n, f) != n) exit(5);\n" ++
  "  fclose(f);\n" ++
  "}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 6) return 1;\n" ++
  "  const char *mode = argv[1];\n" ++
  "  size_t in_len = 0;\n" ++
  "  uint8_t *in_buf = read_bin(argv[2], &in_len);\n" ++
  "  const char *out_path = argv[3];\n" ++
  "  size_t out_cap = (size_t)strtoull(argv[4], NULL, 10);\n" ++
  "  size_t wcap = (size_t)strtoull(argv[5], NULL, 10);\n" ++
  "  uint8_t *out_buf = (uint8_t *)calloc(out_cap > 0 ? out_cap : 1, 1);\n" ++
  "  uint8_t *work = (uint8_t *)calloc(wcap > 0 ? wcap : 1, 1);\n" ++
  "  uint64_t rc = 0, chk = 0;\n" ++
  "  if (strcmp(mode, \"solve_prob\") == 0) {\n" ++
  "    rc = sundance_bv_solve_prob((uint64_t)(uintptr_t)in_buf, (uint64_t)in_len,\n" ++
  "      (uint64_t)(uintptr_t)out_buf, (uint64_t)out_cap,\n" ++
  "      (uint64_t)(uintptr_t)work, (uint64_t)wcap);\n" ++
  "    if (rc == 20ULL) {\n" ++
  "      memset(work, 0, wcap);\n" ++
  "      chk = sundance_bv_check_cpcp_cert((uint64_t)(uintptr_t)in_buf, (uint64_t)in_len,\n" ++
  "        (uint64_t)(uintptr_t)out_buf, (uint64_t)out_cap,\n" ++
  "        (uint64_t)(uintptr_t)work, (uint64_t)wcap);\n" ++
  "    }\n" ++
  "    write_bin(out_path, out_buf, out_cap);\n" ++
  "  } else if (strcmp(mode, \"sat_dimacs\") == 0) {\n" ++
  "    rc = sundance_sat_solve_dimacs((uint64_t)(uintptr_t)in_buf, (uint64_t)in_len,\n" ++
  "      (uint64_t)(uintptr_t)out_buf, (uint64_t)out_cap,\n" ++
  "      (uint64_t)(uintptr_t)work, (uint64_t)wcap);\n" ++
  "    if (rc == 20ULL) {\n" ++
  "      uint64_t dlen = *(uint64_t *)out_buf;\n" ++
  "      uint64_t llen = *(uint64_t *)(out_buf + 8);\n" ++
  "      memset(work, 0, wcap);\n" ++
  "      chk = sundance_bv_verify_step(0x0083u, (uint64_t)(uintptr_t)out_buf,\n" ++
  "        16ULL + dlen + llen, (uint64_t)(uintptr_t)work, (uint64_t)wcap, 0ULL);\n" ++
  "    }\n" ++
  "    write_bin(out_path, out_buf, out_cap);\n" ++
  "  } else if (strcmp(mode, \"verify_step\") == 0) {\n" ++
  "    uint32_t opc = (uint32_t)strtoul(out_path, NULL, 0);\n" ++
  "    rc = sundance_bv_verify_step(opc, (uint64_t)(uintptr_t)in_buf, (uint64_t)in_len,\n" ++
  "      (uint64_t)(uintptr_t)work, (uint64_t)wcap, 0ULL);\n" ++
  "  } else if (strcmp(mode, \"check_cert\") == 0) {\n" ++
  "    size_t clen = 0;\n" ++
  "    uint8_t *cbuf = read_bin(out_path, &clen);\n" ++
  "    chk = sundance_bv_check_cpcp_cert((uint64_t)(uintptr_t)in_buf, (uint64_t)in_len,\n" ++
  "      (uint64_t)(uintptr_t)cbuf, (uint64_t)clen,\n" ++
  "      (uint64_t)(uintptr_t)work, (uint64_t)wcap);\n" ++
  "    free(cbuf);\n" ++
  "  }\n" ++
  "  printf(\"RC=%llu CHK=%llu\\n\", (unsigned long long)rc, (unsigned long long)chk);\n" ++
  "  free(in_buf); free(out_buf); free(work);\n" ++
  "  return 0;\n" ++
  "}\n"

/-- Verify an extracted `BVP1_64` `(plen, clen, prob64, cert64)` slice directly via the verified
`GrindCheckers.BvPoly.bvPolyVerified6` (`FastInterp` `Pack64`) bundle! -/
private def verifyAuxWithBvPolyPack64 (aux : ByteArray) : Lean.MetaM Unit := do
  unless aux.size >= 16 do throwError "BvPoly AUX too short: {aux.size}"
  let plen := (rdU64BA aux 0).toNat
  let clen := (rdU64BA aux 8).toNat
  unless 16 + plen + clen == aux.size do
    throwError "BvPoly AUX framing mismatch: plen={plen}, clen={clen}, size={aux.size}"
  let probBA := aux.extract 16 (16 + plen)
  let certBA := aux.extract (16 + plen) (16 + plen + clen)
  let workLen := 65536
  match hC : FastInterp.compile bvpoly_module with
  | .error e => throwError "FastInterp.compile bvpoly_module failed: {repr e}"
  | .ok _ =>
    let V := bvPolyVerified6 hC
    let pp := V.pack64
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
        workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        let rc := runFastInterpPackedRc V pp probBA certBA workLen hPre hFit
        unless rc == 1 do
          throwError "bvPolyVerified6 Pack64 rejected emitted BVP1_64 cert (rc={rc})!"
      else throwError "BvPoly Pack64 USize overflow"
    else throwError "BvPolyFiPre failed"

run_meta do
  let fullModMeta : LeanQbe.T.Module := linkSundanceBvBackend bvpoly_fns
  let flatMod := FlatModule.ofModule fullModMeta
  let solveAbi (outCap workCap : Nat) : NativeAbi :=
    NativeAbi.ofArgs
      #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
      #[outCap, workCap]

  -- 1. Generate C99 + header via `PrintC` for the full linked module & compile ASan+UBSan
  let cSrc ← match PrintC.ppTModule fullModMeta with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTModule failed: {e}"
  let hSrc ← match PrintC.ppTHeader fullModMeta with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTHeader failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_p1_4_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "sundance_gen.c"
    let hFile := dir / "sundance_gen.h"
    let dFile := dir / "driver.c"
    let bin   := dir / "sundance_ubsan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile dFile ubsanBridgeDriverC
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", "LeanQbe/T/Runtime", "-I", dir.toString
       , cFile.toString, dFile.toString, "-lm", "-o", bin.toString ]

    let runSolveUbsan (label : String) (prob : ByteArray)
        (wantRc : UInt64) (wantOpc? : Option UInt16 := none)
        (workCap : Nat := 1048576) : Lean.MetaM ByteArray := do
      let inF  := dir / s!"{label}_in.bin"
      let outF := dir / s!"{label}_out.bin"
      IO.FS.writeBinFile inF prob
      let stdout ← runCmdChecked bin.toString
        #["solve_prob", inF.toString, outF.toString, "65536", toString workCap]
      let wantLine := if wantRc == 20 then "RC=20 CHK=1" else s!"RC={wantRc} CHK=0"
      unless stdout.trimAscii.toString == wantLine do
        throwError "UBSan '{label}': got '{stdout.trimAscii}', expected '{wantLine}'"
      let outBA ← IO.FS.readBinFile outF
      if let some wantOpc := wantOpc? then
        match inspectCpcpCert outBA with
        | none => throwError "UBSan '{label}': emitted CPCP certificate failed structural parse"
        | some (_, gotOpc, auxSlice) =>
          unless gotOpc == wantOpc do
            throwError "UBSan '{label}': expected StepOp {wantOpc}, got {gotOpc}"
          if wantOpc == StepOp.subBvp.toUInt16 then
            verifyAuxWithBvPolyPack64 auxSlice
          return auxSlice
      return outBA

    -- 2. Suite A: Modular BvPoly Fast-Path (StepOp.subBvp = 0x0085) + Pack64 cross-check!
    let auxBvp64 ← runSolveUbsan "bvp_wrap64" (mkWrapSquareProbBytes 64) 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_wrap8" (mkWrapSquareProbBytes 8) 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_brahmagupta64" mkBrahmaguptaProbBytes 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_ideal_quad64" mkIdealQuadProbBytes 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_nilpotent16" (mkNilpotentProbBytes 16) 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_nilpotent64" (mkNilpotentProbBytes 64) 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_groebner3" mkGroebnerChain3ProbBytes 20
      (some StepOp.subBvp.toUInt16)
    let _ ← runSolveUbsan "bvp_purified_udiv8" mkPurifiedUdivWrapBytes 20
      (some StepOp.subBvp.toUInt16)

    -- 3. Suite B: General 47-Op BvLower + Bitblast + Kissat (StepOp.subArt = 0x0088 & SAT models!)
    let auxBvp32 ← runSolveUbsan "art_div0_not_zero" (mkSmtTotalDivZeroProbBytes true) 20
      (some StepOp.subArt.toUInt16)
    let _ ← runSolveUbsan "art_div0_all_smt" (mkSmtTotalDivZeroProbBytes false) 20
      (some StepOp.subArt.toUInt16)
    let _ ← runSolveUbsan "art_all47_ops" mkAll47OpsIdentityProbBytes 20
      (some StepOp.subArt.toUInt16)
    let _ ← runSolveUbsan "art_all8_overflows" mkAll8OverflowsProbBytes 20
      (some StepOp.subArt.toUInt16)

    -- Concrete SAT model extraction & exact BitVec satisfaction checks
    let (satFacProb, sxId, syId) := mkSatFactorProbBytes
    let satFacOut ← runSolveUbsan "sat_factor8" satFacProb 10 none
    match decodeBvmdModel satFacOut with
    | none => throwError "sat_factor8: failed to decode BVMD model"
    | some mdl =>
      let vx := mdl.getD sxId 0
      let vy := mdl.getD syId 0
      unless vx > 3 && vy > 3 && ((vx * vy) % 256) == 35 && (vx % vy) == 2 do
        throwError "sat_factor8: invalid model x={vx}, y={vy}"

    let (sat64Prob, sx64Id) := mkSat64ProbBytes
    let sat64Out ← runSolveUbsan "sat_mixed64" sat64Prob 10 none
    match decodeBvmdModel sat64Out with
    | none => throwError "sat_mixed64: failed to decode BVMD model"
    | some mdl =>
      let vx := BitVec.ofNat 64 (mdl.getD sx64Id 0)
      let want : BitVec 64 := 0x123456789ABCDEF0#64 ^^^ 0xFEDCBA9876543210#64
      unless vx == want && vx.slt 0#64 do
        throwError "sat_mixed64: invalid 64-bit model x={vx}"

    -- 4. Suite C: Critical "BVP1" (0x31505642) Magic-Byte Disambiguation Negative Tests!
    unless rdU32BA auxBvp64 16 == 0x31505642 && rdU32BA auxBvp32 0 == 0x31505642 do
      throwError "expected both BVP1_64 and BVP1_32 payloads to carry BVP1 magic 0x31505642"
    let f64 := dir / "aux_bvp64.bin"
    let f32 := dir / "aux_bvp32.bin"
    IO.FS.writeBinFile f64 auxBvp64
    IO.FS.writeBinFile f32 auxBvp32
    let ok64 ← runCmdChecked bin.toString #["verify_step", f64.toString, "0x0085", "0", "131072"]
    let ok32 ← runCmdChecked bin.toString #["verify_step", f32.toString, "0x0088", "0", "524288"]
    let badCross1 ← runCmdChecked bin.toString
      #["verify_step", f32.toString, "0x0085", "0", "131072"]
    let badCross2 ← runCmdChecked bin.toString
      #["verify_step", f64.toString, "0x0088", "0", "524288"]
    unless ok64.trimAscii.toString == "RC=1 CHK=0" &&
           ok32.trimAscii.toString == "RC=1 CHK=0" &&
           badCross1.trimAscii.toString == "RC=0 CHK=0" &&
           badCross2.trimAscii.toString == "RC=0 CHK=0" do
      throwError
        s!"StepOp disambiguation check failed: {ok64} / {ok32} / {badCross1} / {badCross2}"

    -- 5. Suite D: Kissat + Binary LRAT Proof Capture (StepOp.subLrat = 0x0083)
    let phpIn := dir / "php32.cnf"
    let phpOut := dir / "php32_lrat.bin"
    IO.FS.writeBinFile phpIn php32Dimacs
    let phpRes ← runCmdChecked bin.toString
      #["sat_dimacs", phpIn.toString, phpOut.toString, "16384", "524288"]
    unless phpRes.trimAscii.toString == "RC=20 CHK=1" do
      throwError "PHP(3,2) Kissat + LRAT capture failed: {phpRes}"

    let satIn := dir / "sat3.cnf"
    let satOut := dir / "sat3_mdl.bin"
    IO.FS.writeBinFile satIn sat3Dimacs
    let satRes ← runCmdChecked bin.toString
      #["sat_dimacs", satIn.toString, satOut.toString, "1024", "262144"]
    unless satRes.trimAscii.toString == "RC=10 CHK=0" do
      throwError "sat3 Kissat model check failed: {satRes}"
    let satMdl ← IO.FS.readBinFile satOut
    unless rdU32BA satMdl 0 == 0x4D544153 && rdU32BA satMdl 4 == 3 do
      throwError "sat3 SATM header mismatch"
    let v1 := satMdl.get! 8 == 1
    let v2 := satMdl.get! 9 == 1
    let v3 := satMdl.get! 10 == 1
    unless (v1 || v2) && (!v1 || v3) && (!v2 || !v3) do
      throwError "sat3 extracted Kissat model falsifies clause!"

    -- 6. Suite E: S4-02 Forged-Certificate & Flag-Spoofing Soundness Negative Tests!
    -- Build satisfiable PROB `(assert (= x x))` over BitVec 8 (`node 0 = x, node 1 = (x = x)`).
    let satEqProb : ByteArray :=
      let b : ProbBuilder := {}
      let (b, bSid) := b.mkBoolSort
      let (b, _, x) := b.mkBvVar 8
      let (b, eqXX) := b.mkOp .eq bSid #[x, x]
      (b.assert eqXX).toBytes
    let satEqF := dir / "sat_eq_xx.prob"
    IO.FS.writeBinFile satEqF satEqProb
    -- Valid UNSAT certs stolen from bvp_wrap8 (0x0085) and art_div0_not_zero (0x0088) MUST be
    -- REJECTED (`CHK=0`) when presented against satisfiable `satEqProb`!
    let forgedBvpChk ← runCmdChecked bin.toString
      #["check_cert", satEqF.toString, (dir / "bvp_wrap8_out.bin").toString, "0", "524288"]
    let forgedArtChk ← runCmdChecked bin.toString
      #["check_cert", satEqF.toString, (dir / "art_div0_not_zero_out.bin").toString, "0", "524288"]
    unless forgedBvpChk.trimAscii.toString == "RC=0 CHK=0" &&
           forgedArtChk.trimAscii.toString == "RC=0 CHK=0" do
      throwError s!"S4-02 forged cert accepted on SAT prob! {forgedBvpChk} / {forgedArtChk}"
    -- Nonzero StepHeader.flags on an otherwise valid UNSAT cert MUST fail closed (`CHK=0`)!
    let validWrap64Cert ← IO.FS.readBinFile (dir / "bvp_wrap64_out.bin")
    -- Corrupt final step flags (set bit 0 of flags at upper 16 bits of step header word 0):
    -- n_sorts_x=0, n_nodes_x=1 => stepOff = 64 + 16 = 80; 1 ASSUME step (20 B) => final step at 100
    let badFlagsCert := validWrap64Cert.set! 102 1
    let badFlagsF := dir / "bad_flags.cert"
    IO.FS.writeBinFile badFlagsF badFlagsCert
    let badFlagsChk ← runCmdChecked bin.toString
      #["check_cert", (dir / "bvp_wrap64_in.bin").toString, badFlagsF.toString, "0", "524288"]
    unless badFlagsChk.trimAscii.toString == "RC=0 CHK=0" do
      throwError s!"S4-02 nonzero StepHeader.flags accepted! {badFlagsChk}"

    -- 7. Suite F: Byte-Exact `InterpVM` (`FlatModule` VM) vs `PrintC` ASan+UBSan Parity!
    -- E1. BvPoly 0x0085 certificate byte-for-byte parity
    let wrap64Prob := mkWrapSquareProbBytes 64
    let wrap64UbsanOut ← IO.FS.readBinFile (dir / "bvp_wrap64_out.bin")
    match interpFlatProbeBA flatMod "sundance_bv_solve_prob" (solveAbi 65536 262144)
        #[wrap64Prob] #[(0, 0, 512)] 10000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == wrap64UbsanOut.extract 0 512 do
        throwError "InterpVM vs PrintC byte parity mismatch on bvp_wrap64!"
    | _ => throwError "InterpVM failed on bvp_wrap64"

    -- E1b. Bitblast + Kissat 0x0088 UNSAT CPCP certificate byte-for-byte parity
    let div0Prob := mkSmtTotalDivZeroProbBytes true
    let div0UbsanOut ← IO.FS.readBinFile (dir / "art_div0_not_zero_out.bin")
    match interpFlatProbeBA flatMod "sundance_bv_solve_prob" (solveAbi 65536 1048576)
        #[div0Prob] #[(0, 0, 512)] 20000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == div0UbsanOut.extract 0 512 do
        throwError "InterpVM vs PrintC byte parity mismatch on art_div0_not_zero!"
    | _ => throwError "InterpVM failed on art_div0_not_zero"

    -- E2. Bitblast + Kissat SAT model byte-for-byte parity
    match interpFlatProbeBA flatMod "sundance_bv_solve_prob" (solveAbi 1024 524288)
        #[satFacProb] #[(0, 0, 64)] 20000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 10 && vmOut == satFacOut.extract 0 64 do
        throwError "InterpVM vs PrintC byte parity mismatch on sat_factor8!"
    | _ => throwError "InterpVM failed on sat_factor8"

    -- E3. Kissat + Binary LRAT proof capture byte-for-byte parity
    let phpUbsanOut ← IO.FS.readBinFile phpOut
    match interpFlatProbeBA flatMod "sundance_sat_solve_dimacs" (solveAbi 16384 524288)
        #[php32Dimacs] #[(0, 0, 512)] 30000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == phpUbsanOut.extract 0 512 do
        throwError "InterpVM vs PrintC byte parity mismatch on PHP(3,2) LRAT!"
    | _ => throwError "InterpVM failed on PHP(3,2) LRAT"

    IO.println
      (s!"[ok] SundanceBvBridgeTest ({fullModMeta.fns.length} linked fns): PrintC ASan+UBSan, " ++
       "BvPoly(0x0085) Pack64, Bitblast+Kissat(0x0088) 47-op + SAT models, " ++
       "LRAT(0x0083), StepOp disambiguation, & FlatInterp/InterpVM byte parity ALL PASSED!")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceBvBridgeTest
