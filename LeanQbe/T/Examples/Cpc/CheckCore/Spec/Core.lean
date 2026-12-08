/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header

/-!
# Shared CPC/Sundance Workspace `StateLens` & Raw Record Views (`Cpc.CheckCore.Spec.Core`)

100% theorem-free `[P-Spec]`-pure workspace schema (`CpcWorkTag`, `CpcWork`, `cpcWorkSchema`,
`CpcWorkReady`) and raw record views (`probHdrAt`, `certHdrAt`, `sortRecAt`, `symRecAt`,
`nodeRecAt`, `stepHdrAt`, `clearFactsRange`, `zeroU32Prefix`). All theorems live in
`Cpc.CheckCore.Proofs.SpecMeta`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src

public section

/-! ## 1. Workspace `StateLens` (`CpcWork`) & `CpcWorkReady` -/

/-- `u32` capacity of the 8-byte-aligned `work.fact` slice (`[128 ..< wl.scopeOff)`). -/
@[expose] def cpcFactCap (wl : WorkLayout) : Nat :=
  (wl.scopeOff - wl.factOff) / 4

/-- `u32` capacity of the 8-byte-aligned `work.mark` slice (`[wl.markOff ..< wl.scratchOff)`). -/
@[expose] def cpcMarkCap (wl : WorkLayout) : Nat :=
  (wl.scratchOff - wl.markOff) / 4

/-- Disjoint workspace slice tags for `work` (`StateLens` / `Ws.Schema`). -/
inductive CpcWorkTag where
  | state
  | fact
  | scope
  | mark
  | scratch
  deriving DecidableEq, Repr

/-- Typed values stored in each `CpcWorkTag` slice. -/
@[expose, reducible] def CpcWorkVal : CpcWorkTag → Type
  | .state   => CpcState
  | .fact    => List (BitVec 32)
  | .scope   => List (BitVec 32)
  | .mark    => List (BitVec 32)
  | .scratch => Unit

/-- Typed workspace store mapping each `CpcWorkTag` to its slice value. -/
@[expose, reducible] def CpcWork : Type :=
  (t : CpcWorkTag) → CpcWorkVal t

@[expose, reducible] def CpcWork.state (ws : CpcWork) : CpcState := ws .state
@[expose, reducible] def CpcWork.fact (ws : CpcWork) : List (BitVec 32) := ws .fact
@[expose, reducible] def CpcWork.scope (ws : CpcWork) : List (BitVec 32) := ws .scope
@[expose, reducible] def CpcWork.mark (ws : CpcWork) : List (BitVec 32) := ws .mark
@[expose, reducible] def CpcWork.scratch (ws : CpcWork) : Unit := ws .scratch

/-- Construct a `CpcWork` store from explicit slice values. -/
@[expose] def CpcWork.mkOf (st : CpcState)
    (fact scope mark : List (BitVec 32)) : CpcWork
  | .state   => st
  | .fact    => fact
  | .scope   => scope
  | .mark    => mark
  | .scratch => ()

/-- `Ws.Schema` over the 5 contiguous carved slices of `work`. -/
@[expose] def cpcWorkSchema (workPtr : BitVec 64) (wl : WorkLayout)
    (remScratch : Nat) : Ws.Schema CpcWorkTag where
  tags := [.state, .fact, .scope, .mark, .scratch]
  nodup := by decide
  Val := CpcWorkVal
  atom
    | .state,   st => bytes workPtr st.toBytes
    | .fact,    xs => array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) xs
    | .scope,   xs => array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) xs
    | .mark,    xs => array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) xs
    | .scratch, _  => region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScratch

/-- Spatial predicate `Ws.At` for `CpcWork` (`focus_slice` / `unfocus_slice` compatible). -/
@[expose, reducible] def CpcWork.At (workPtr : BitVec 64) (wl : WorkLayout)
    (remScratch : Nat) (ws : CpcWork) : Mem 64 → Prop :=
  (cpcWorkSchema workPtr wl remScratch).At ws

/-- Expected `CpcState` fields stored at `work[0..128)` for a validated `(p, c)` pair. -/
@[expose] def mkExpectedCpcState (in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64)
    (p : Prob) (c : Cert) (curDepth : BitVec 32 := 0#32) : CpcState :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let totSorts := p.header.nSorts.toNat + c.header.nSortsX.toNat
  let totSyms  := p.header.nSyms.toNat + c.header.nSymsX.toNat
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  { in0_ptr     := in0Ptr
    in0_len     := in0Len
    cert_ptr    := certPtr
    cert_len    := certLen
    work_ptr    := workPtr
    work_len    := workLen
    fact_off    := BitVec.ofNat 64 wl.factOff
    scope_off   := BitVec.ofNat 64 wl.scopeOff
    mark_off    := BitVec.ofNat 64 wl.markOff
    scratch_off := BitVec.ofNat 64 wl.scratchOff
    scratch_top := BitVec.ofNat 64 wl.scratchOff
    n_sorts     := p.header.nSorts.toBitVec
    n_syms      := p.header.nSyms.toBitVec
    n_nodes     := p.header.nNodes.toBitVec
    total_sorts := BitVec.ofNat 32 totSorts
    total_syms  := BitVec.ofNat 32 totSyms
    total_nodes := BitVec.ofNat 32 totNodes
    n_steps     := c.header.nSteps.toBitVec
    max_depth   := c.header.maxDepth.toBitVec
    cur_depth   := curDepth
    mark_epoch  := 0#32 }

/-- Post-validation carved `work` arena ready for Pass-2 `cpc_replay`:
`CpcState` initialized (`cur_depth = 0`, `mark_epoch = 0`), `fact[0..<n_steps] = NONE`,
`scope` allocated (`2 * max_depth` `u32` words), `mark[0..<total_nodes] = 0`, and `scratch`
region of `workLen - wl.scratchOff ≥ c.header.scratchBytes` bytes. -/
@[expose] def CpcWorkReady (in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64)
    (p : Prob) (c : Cert) : Mem 64 → Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let nSteps := c.header.nSteps.toNat
  let maxDepth := c.header.maxDepth.toNat
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  fun m =>
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
    wl.totalBytes ≤ workLen.toNat ∧
    ∃ ws : CpcWork,
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32 ∧
      ws.fact.length = cpcFactCap wl ∧
      ws.fact.take nSteps = List.replicate nSteps 0xFFFFFFFF#32 ∧
      ws.scope.length = 2 * maxDepth ∧
      ws.mark.length = cpcMarkCap wl ∧
      ws.mark.take totNodes = List.replicate totNodes 0#32 ∧
      CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws m

/-! ## 2. Pure Byte-Level Views & Validation Invariants -/

/-- Conditional 1-buffer (`PROB`) vs 2-buffer (`PROB ‖ CERT`) spatial memory predicate. -/
@[expose] def cpcBufs (isCert : Bool) (in0Ptr : BitVec 64) (in0 : List UInt8)
    (certPtr : BitVec 64) (cert : List UInt8) : Mem 64 → Prop :=
  if isCert then
    bytes in0Ptr in0 ⋆ bytes certPtr cert
  else
    bytes in0Ptr in0

/-- Little-endian `u64` word at 8-byte offset `byteOff + 8 * qIdx` in `bs`. -/
@[expose] def u64AtByteOff (bs : List UInt8) (byteOff qIdx : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((bs.drop (byteOff + 8 * qIdx)).take 8))

/-- `CpcProbHdr` view of the first 64 bytes of `in0` (marked `irreducible` so `whnf` / `fsteps`
never unfold the 16-field `CpcProbHdr.fromBytes` tree; relate to bytes via `probHdrAt_toBytes`). -/
@[expose, irreducible] noncomputable def probHdrAt (in0 : List UInt8) : CpcProbHdr :=
  CpcProbHdr.fromBytes (in0.take 64)

/-- `CpcCertHdr` view of the first 64 bytes of `cert`. -/
@[expose, irreducible] noncomputable def certHdrAt (cert : List UInt8) : CpcCertHdr :=
  CpcCertHdr.fromBytes (cert.take 64)

/-- `CpcSortRec` view of 16 bytes at `byteOff` in `bs`. -/
@[expose, irreducible] noncomputable def sortRecAt (bs : List UInt8) (byteOff : Nat) : CpcSortRec :=
  CpcSortRec.fromBytes ((bs.drop byteOff).take 16)

/-- `CpcSymRec` view of 16 bytes at `byteOff` in `bs`. -/
@[expose, irreducible] noncomputable def symRecAt (bs : List UInt8) (byteOff : Nat) : CpcSymRec :=
  CpcSymRec.fromBytes ((bs.drop byteOff).take 16)

/-- `CpcNodeRec` view of 16 bytes at `byteOff` in `bs`. -/
@[expose, irreducible] noncomputable def nodeRecAt (bs : List UInt8) (byteOff : Nat) : CpcNodeRec :=
  CpcNodeRec.fromBytes ((bs.drop byteOff).take 16)

/-- `CpcStepHdr` view of 16 bytes at `byteOff` in `bs`. -/
@[expose, irreducible] noncomputable def stepHdrAt (bs : List UInt8) (byteOff : Nat) : CpcStepHdr :=
  CpcStepHdr.fromBytes ((bs.drop byteOff).take 16)


/-- Overwrite indices `[lo ..< hi)` of `xs` with `0xFFFFFFFF#32`. -/
@[expose] def clearFactsRange (xs : List (BitVec 32)) (lo hi : Nat) : List (BitVec 32) :=
  List.ofFn (n := xs.length) fun i =>
    if lo ≤ i.val ∧ i.val < hi then 0xFFFFFFFF#32 else xs[i.val]'i.isLt

/-- Overwrite indices `[0 ..< count)` of `xs` with `0#32`. -/
@[expose] def zeroU32Prefix (xs : List (BitVec 32)) (count : Nat) : List (BitVec 32) :=
  List.ofFn (n := xs.length) fun i =>
    if i.val < count then 0#32 else xs[i.val]'i.isLt


end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec
