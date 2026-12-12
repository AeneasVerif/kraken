/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.Pack64StdKernel

/-!
# Macro-Kernel Region Protection Masks (`LeanQbe.T.FastInterp.Pack64KernelProt`)

M1-clean (0 proof imports) untrusted heuristic computing per-function instruction protection masks
for already-recognized `Pack64StdKernel`, `MemBitKernel`, and `ScanKernel` loops so `RB64.optProg`
avoids perturbing recognized C-speed macro-kernel bodies.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-- Mark `[lo, hi]` inclusive in `arr` (clamped to `arr.size`). -/
def markRange (arr : Array Bool) (lo hi : Nat) : Array Bool := Id.run do
  let mut a := arr
  let hi' := min hi (a.size - 1)
  if a.size == 0 || lo > hi' then return a
  for k in [lo : hi' + 1] do
    a := a.setIfInBounds k true
  return a

/-- Find the maximum offset in `slice` whose jump target lands on `entry + hdr` or `entry + lo`,
ensuring loop bodies whose `exitOff < headerOff` are protected through their back-edge latch. -/
def findBackEdgeHi (entry : Nat) (slice : Array Instr) (hdr lo hi : Nat) : Nat :=
  Id.run do
    let mut best := hi
    for k in [:slice.size] do
      match instrTgt? (slice.getD k .trap) with
      | some tgt =>
        let t := tgt.toNat
        if t == entry + hdr || t == entry + lo then
          if k > best then best := k
      | none => pure ()
    return best

/-- Extract `(headerOff, lo, hi)` for a recognized `StdKernelDesc`. -/
def stdKernelSpan : StdKernelDesc → Option (Nat × Nat × Nat)
  | .mem d =>
    let lo := min d.headerOff d.bodyOff
    let hi := max (max d.headerOff d.bodyOff) d.exitOff
    some (d.headerOff, lo, hi)
  | .limbAdd d => some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .addMul d => some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .scan (.u64AndNz d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .scan (.u8Ws d) =>
    some (d.headerOff, min d.headerOff (min d.eofOff d.nonWsOff),
      max (max d.headerOff d.eofOff) d.nonWsOff)
  | .scan (.u8WsRot d) =>
    some (d.headerOff, min d.headerOff (min d.eofOff d.nonWsOff),
      max (max d.headerOff d.eofOff) d.nonWsOff)
  | .scan (.u8Dec d) =>
    some (d.headerOff, min d.headerOff (min d.nonDigOff (min d.ovfOff d.eofOff)),
      max (max d.headerOff d.nonDigOff) (max d.ovfOff d.eofOff))
  | .scan (.u32OrEq d) =>
    some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .scan (.u32ShlEq d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .leb128 d =>
    let lo := min (min d.headerOff d.contOff) (min d.doneOff d.failOff)
    let hi := max (max d.headerOff d.contOff) (max d.doneOff d.failOff)
    some (d.headerOff, lo, hi)
  | .memBit d =>
    let lo := min (min d.headerOff d.bodyOff) d.exitOff
    let hi := max (max d.headerOff d.bodyOff) d.exitOff
    some (d.headerOff, lo, hi)
  | .indirectScan (.u32U8 d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .indirectScan (.i32AbsScan d) =>
    some (d.headerOff, min d.headerOff (min d.nonNegOff (min d.zeroOff d.failOff)),
      max (max d.headerOff d.nonNegOff) (max d.zeroOff d.failOff))
  | .indirectScan (.i32AbsClear d) =>
    some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .indirectScan (.u32U32Count d) =>
    some (d.headerOff, min d.headerOff (min d.exitSkipOff d.exitHitOff),
      max (max d.headerOff d.exitSkipOff) d.exitHitOff)
  | .indirectScan (.link32U8 d) =>
    some (d.headerOff, min d.headerOff (min d.breakOff d.endOff),
      max (max d.headerOff d.breakOff) d.endOff)
  | .sortShift d =>
    some (d.headerOff, min d.headerOff d.exitOff, max (d.headerOff + 11) d.exitOff)
  | .memSoa _ => none
  | .float64 _ => none

/-- Compute per-function protection masks for all already-recognized macro-kernels in `P`,
plus a boolean array marking functions that contain whole-function or loop kernels. -/
def computeKernelProt (P : Prog) : Array (Array Bool) × Array Bool := Id.run do
  let mut prot : Array (Array Bool) :=
    P.fns.map fun fn => Array.replicate fn.codeLen.toNat false
  let mut wholeFn : Array Bool := Array.replicate P.fns.size false
  let wfClosed := P.wf && progClosed P
  if !wfClosed then return (prot, wholeFn)
  let skipPcs := Array.replicate P.code.size false
  -- 1. Unified `StdKernel` (`stdKernelOpcode`) functions & loop ranges
  for (_, ent) in recognizeProgStdKernels P skipPcs do
    let fnIdx := ent.fnIdx.toNat
    if fnIdx < P.fns.size then
      match ent.desc with
      | .float64 _ =>
        wholeFn := wholeFn.setIfInBounds fnIdx true
        prot := prot.setIfInBounds fnIdx (Array.replicate P.fns[fnIdx]!.codeLen.toNat true)
      | .indirectScan (.i32AbsScan d) =>
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        match d.watchSkip? with
        | some ws =>
          let kl := ws.headerOff
          let st := ws.largeUnsatOff - 5
          let bin := ws.binUnsatOff - 7
          prot := prot.modify fnIdx fun a =>
            let a1 := markRange a (st - 1) (st + 5)
            let a2 := markRange a1 (kl - 1) (kl + 5)
            let a3 := markRange a2 (bin - 1) (bin + 7)
            match sl[bin + 6]? with
            | some (.jsgt8 _ blPc) =>
              if fn.entry.toNat ≤ blPc.toNat then
                let bl := blPc.toNat - fn.entry.toNat
                markRange a3 (bl - 1) (bl + 2)
              else a3
            | _ => a3
        | none =>
          match stdKernelSpan ent.desc with
          | some (hdr, lo, hi) =>
            let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
            prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
          | none => pure ()
      | other =>
        match stdKernelSpan other with
        | some (hdr, lo, hi) =>
          let fn := P.fns[fnIdx]!
          let sl := extractSlice P.code fn
          let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
          prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
        | none => pure ()
  -- 2. Protect standalone `MemBitKernel` and `ScanKernel` loops.
  for (fnIdx, d) in recognizeProgMemBitKernels P do
    if fnIdx < P.fns.size then
      if let some (hdr, lo, hi) := stdKernelSpan (.memBit d) then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
  for (fnIdx, d) in recognizeProgScanKernels P do
    if fnIdx < P.fns.size then
      if let some (hdr, lo, hi) := stdKernelSpan (.scan d) then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
  return (prot, wholeFn)

end LeanQbe.T.FastInterp
