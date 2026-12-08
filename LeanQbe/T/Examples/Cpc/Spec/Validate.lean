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
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Src.Header
public import LeanQbe.T.Examples.Cpc.Src.Validate

/-!
# CPC C0 Pass-1 Validator & Arena Carve-Up Specifications (`Cpc.Spec.Validate`)

Exit-insensitive (`Spec.XFree`) FrameCalc contracts for all 42 functions of `Cpc.Src.Validate`
(`cpcValidateMod`), connecting `cpc_validate_prob`, `cpc_validate_cert`, and `cpc_validate_dag`
directly to `Wire.splitIn0`, `Wire.decodeCert`, `Wire.Prob.Wf`, `Dag.DagView`, and
`Dag.Typing.DagView.Wf`:

1. `CpcWork` 5-slice workspace `c0_state_lens!` (`state`, `fact`, `scope`, `mark`, `scratch`) and
   `CpcWorkReady` post-carve invariant matching `Wire.computeWorkLayout`.
2. Pure byte-level invariants for `PROB` / `CERT` framing, sort/symbol/node tables, and step
   control/scope validation.
3. Canonical 42-row `specs : List SpecEntry` aligned 1-to-1 with `cpcValidateMod.fns`, with
   `specs_sigs`, `specs_nodup`, `specs_xfree`, and `has_*` lookup lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Src
open LeanQbe.T.Examples.Cpc.Src.Validate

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

/-- `CpcProbHdr` view of the first 64 bytes of `in0` (kept non-`@[expose]` so `whnf` / `fsteps`
never unfold the 16-field `CpcProbHdr.fromBytes` tree; relate to bytes via `probHdrAt_toBytes`). -/
noncomputable def probHdrAt (in0 : List UInt8) : CpcProbHdr :=
  CpcProbHdr.fromBytes (in0.take 64)

/-- `CpcCertHdr` view of the first 64 bytes of `cert`. -/
noncomputable def certHdrAt (cert : List UInt8) : CpcCertHdr :=
  CpcCertHdr.fromBytes (cert.take 64)

/-- `CpcSortRec` view of 16 bytes at `byteOff` in `bs`. -/
noncomputable def sortRecAt (bs : List UInt8) (byteOff : Nat) : CpcSortRec :=
  CpcSortRec.fromBytes ((bs.drop byteOff).take 16)

/-- `CpcSymRec` view of 16 bytes at `byteOff` in `bs`. -/
noncomputable def symRecAt (bs : List UInt8) (byteOff : Nat) : CpcSymRec :=
  CpcSymRec.fromBytes ((bs.drop byteOff).take 16)

/-- `CpcNodeRec` view of 16 bytes at `byteOff` in `bs`. -/
noncomputable def nodeRecAt (bs : List UInt8) (byteOff : Nat) : CpcNodeRec :=
  CpcNodeRec.fromBytes ((bs.drop byteOff).take 16)

/-- `CpcStepHdr` view of 16 bytes at `byteOff` in `bs`. -/
noncomputable def stepHdrAt (bs : List UInt8) (byteOff : Nat) : CpcStepHdr :=
  CpcStepHdr.fromBytes ((bs.drop byteOff).take 16)

theorem probHdrAt_toBytes {in0 : List UInt8} (h : 64 ≤ in0.length) :
    (probHdrAt in0).toBytes = in0.take 64 :=
  CpcProbHdr.toBytes_fromBytes (in0.take 64) (List.length_take_of_le h)

theorem certHdrAt_toBytes {cert : List UInt8} (h : 64 ≤ cert.length) :
    (certHdrAt cert).toBytes = cert.take 64 :=
  CpcCertHdr.toBytes_fromBytes (cert.take 64) (List.length_take_of_le h)

theorem sortRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (sortRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 :=
  CpcSortRec.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem symRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (symRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 :=
  CpcSymRec.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem nodeRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (nodeRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 :=
  CpcNodeRec.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem stepHdrAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (stepHdrAt bs byteOff).toBytes = (bs.drop byteOff).take 16 :=
  CpcStepHdr.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem sortRecAt_drop {bs : List UInt8} (a b : Nat) :
    sortRecAt (bs.drop a) b = sortRecAt bs (a + b) := by
  unfold sortRecAt
  rw [List.drop_drop, Nat.add_comm a b]

theorem symRecAt_drop {bs : List UInt8} (a b : Nat) :
    symRecAt (bs.drop a) b = symRecAt bs (a + b) := by
  unfold symRecAt
  rw [List.drop_drop, Nat.add_comm a b]

theorem nodeRecAt_drop {bs : List UInt8} (a b : Nat) :
    nodeRecAt (bs.drop a) b = nodeRecAt bs (a + b) := by
  unfold nodeRecAt
  rw [List.drop_drop, Nat.add_comm a b]

theorem stepHdrAt_drop {bs : List UInt8} (a b : Nat) :
    stepHdrAt (bs.drop a) b = stepHdrAt bs (a + b) := by
  unfold stepHdrAt
  rw [List.drop_drop, Nat.add_comm a b]

/-- Overwrite indices `[lo ..< hi)` of `xs` with `0xFFFFFFFF#32`. -/
@[expose] def clearFactsRange (xs : List (BitVec 32)) (lo hi : Nat) : List (BitVec 32) :=
  List.ofFn (n := xs.length) fun i =>
    if lo ≤ i.val ∧ i.val < hi then 0xFFFFFFFF#32 else xs[i.val]'i.isLt

/-- Overwrite indices `[0 ..< count)` of `xs` with `0#32`. -/
@[expose] def zeroU32Prefix (xs : List (BitVec 32)) (count : Nat) : List (BitVec 32) :=
  List.ofFn (n := xs.length) fun i =>
    if i.val < count then 0#32 else xs[i.val]'i.isLt

/-- Binary framing invariant established by `cpc_prob_hdr_ok(in0_ptr, in0_len) == 1`. -/
@[expose] def RawProbFramed (in0 : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  let lay := ph.layout
  64 ≤ in0.length ∧
  ph.headerValid = true ∧
  ph.nDt = 0 ∧
  ph.nSorts.toNat < noneId.toNat ∧
  ph.nSyms.toNat < noneId.toNat ∧
  ph.nNodes.toNat < noneId.toNat ∧
  ph.probBytes.toNat = lay.totalBytes ∧
  lay.totalBytes + ph.romBytes.toNat = in0.length ∧
  (ph.nPool.toNat % 2 = 1 → u32AtBytes in0 (lay.poolOff / 4 + ph.nPool.toNat) = 0) ∧
  (ph.nAsserts.toNat % 2 = 1 → u32AtBytes in0 (lay.assertOff / 4 + ph.nAsserts.toNat) = 0) ∧
  (ph.nLemmas.toNat % 2 = 1 → u32AtBytes in0 (lay.lemmaOff / 4 + ph.nLemmas.toNat) = 0)

/-- Recursive `CERT.STEP` word-stream framing walk matching `cpc_check_step_framing` and
`Wire.decodeSteps`. -/
@[expose] def RawStepsWalk (bs : List UInt8) (stepOff pos : Nat) : Nat → Nat → Prop
  | 0, stepWords => pos = stepWords
  | rem + 1, stepWords =>
    pos + 4 ≤ stepWords ∧
    let sh := (stepHdrAt bs (stepOff + 4 * pos)).toWire
    sh.opc ≠ 0 ∧
    pos + 4 + sh.nPrem.toNat + sh.nArg.toNat ≤ stepWords ∧
    RawStepsWalk bs stepOff (pos + 4 + sh.nPrem.toNat + sh.nArg.toNat) rem stepWords

/-- Binary framing invariant established by `cpc_cert_hdr_ok(cert_ptr, cert_len) == 1`. -/
@[expose] def RawCertFramed (cert : List UInt8) : Prop :=
  let ch := (certHdrAt cert).toWire
  let lay := ch.layout
  64 ≤ cert.length ∧
  ch.headerValid = true ∧
  ch.scratchBytes.toNat % 8 = 0 ∧
  ch.nSteps.toNat < noneId.toNat ∧
  lay.totalBytes = cert.length ∧
  (ch.nPoolX.toNat % 2 = 1 → u32AtBytes cert (lay.poolXOff / 4 + ch.nPoolX.toNat) = 0) ∧
  (ch.stepWords.toNat % 2 = 1 → u32AtBytes cert (lay.stepOff / 4 + ch.stepWords.toNat) = 0) ∧
  (∀ k, lay.auxOff + ch.auxBytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0) ∧
  RawStepsWalk cert lay.stepOff 0 ch.nSteps.toNat ch.stepWords.toNat

/-- Phase-1 `CpcSortRec` validity at global sort index `globalId` (`BOOL`, `INT`, `BV`, `USORT`). -/
@[expose] def RawOneSortOk (sr : CpcSortRec) (globalId : Nat) : Prop :=
  sr.self_id.toNat = globalId ∧
  sr.b = 0#32 ∧
  ((sr.kind = 0#32 ∧ sr.a = 0#32) ∨
   (sr.kind = 1#32 ∧ sr.a = 0#32) ∨
   (sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth) ∨
   sr.kind = 5#32)

/-- Table-wide sort validity across `count` records starting at `sortOff` (`baseId ..`). -/
@[expose] def RawSortTableOk (bs : List UInt8) (sortOff count baseId : Nat) : Prop :=
  ∀ i < count, RawOneSortOk (sortRecAt bs (sortOff + 16 * i)) (baseId + i)

/-- Combined `PROB ‖ CERT` `CpcSortRec` lookup at global `SortId` `sid`. -/
@[expose] noncomputable def rawSortRec (in0 cert : List UInt8) (nSorts sid : Nat) : CpcSortRec :=
  if sid < nSorts then
    sortRecAt in0 (64 + 16 * sid)
  else
    sortRecAt cert (64 + 16 * (sid - nSorts))

/-- 64-bit `(kind << 32) | a` packed sort code returned by `cpc_sort_pack`. -/
@[expose] noncomputable def rawSortPack (in0 cert : List UInt8) (nSorts sid : Nat) : BitVec 64 :=
  let sr := rawSortRec in0 cert nSorts sid
  (BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a

/-- All `count` `u32` words in `bs` starting at word index `wordOff` are `< bound`. -/
@[expose] def RawPoolLt (bs : List UInt8) (wordOff count bound : Nat) : Prop :=
  ∀ j < count, u32AtBytes bs (wordOff + j) < bound

/-- Phase-1 `CpcSymRec` validity at global symbol index `globalId` (`.funSym` only). -/
@[expose] def RawOneSymOk (bs : List UInt8) (poolWordOff nPool sortBound globalId : Nat)
    (yr : CpcSymRec) : Prop :=
  let kind := yr.kind_arity &&& 0xFF#32
  let arity := (yr.kind_arity >>> 8).toNat
  yr.self_id.toNat = globalId ∧
  kind = 0#32 ∧
  yr.ret_sort.toNat < sortBound ∧
  yr.arg_pool_off.toNat + arity ≤ nPool ∧
  RawPoolLt bs (poolWordOff + yr.arg_pool_off.toNat) arity sortBound

/-- Table-wide symbol validity across `count` records starting at `symOff`. -/
@[expose] def RawSymTableOk (bs : List UInt8)
    (symOff count baseId sortBound poolWordOff nPool : Nat) : Prop :=
  ∀ i < count,
    RawOneSymOk bs poolWordOff nPool sortBound (baseId + i) (symRecAt bs (symOff + 16 * i))

/-- Common framed buffer context for combined `PROB ‖ CERT` (`isCert = true`) or standalone
`PROB` (`isCert = false`, `certPtr = in0Ptr`, `cert = []`) DAG queries. -/
@[expose] def RawDagFramed (isCert : Bool) (in0Ptr : BitVec 64) (in0 : List UInt8)
    (certPtr : BitVec 64) (cert : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  let ch := (certHdrAt cert).toWire
  RawProbFramed in0 ∧
  in0Ptr.toNat + in0.length < 2 ^ 64 ∧
  if isCert then
    RawCertFramed cert ∧
    certPtr.toNat + cert.length < 2 ^ 64 ∧
    ph.nSorts.toNat + ch.nSortsX.toNat < noneId.toNat ∧
    ph.nSyms.toNat + ch.nSymsX.toNat < noneId.toNat ∧
    ph.nNodes.toNat + ch.nNodesX.toNat < noneId.toNat
  else
    certPtr = in0Ptr ∧ cert = []

/-- Total valid sorts bound under `isCert` (`n_sorts` vs `n_sorts + n_sorts_x`). -/
@[expose] noncomputable def rawSortBound (isCert : Bool) (in0 cert : List UInt8) : Nat :=
  let ph := (probHdrAt in0).toWire
  if isCert then ph.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat else ph.nSorts.toNat

/-- Total valid symbols bound under `isCert` (`n_syms` vs `n_syms + n_syms_x`). -/
@[expose] noncomputable def rawSymBound (isCert : Bool) (in0 cert : List UInt8) : Nat :=
  let ph := (probHdrAt in0).toWire
  if isCert then ph.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat else ph.nSyms.toNat

/-- Total valid nodes bound under `isCert` (`n_nodes` vs `n_nodes + n_nodes_x`). -/
@[expose] noncomputable def rawNodeBound (isCert : Bool) (in0 cert : List UInt8) : Nat :=
  let ph := (probHdrAt in0).toWire
  if isCert then ph.nNodes.toNat + (certHdrAt cert).toWire.nNodesX.toNat else ph.nNodes.toNat

/-- Virtual address of global node `nid` returned by `cpc_node_addr`. -/
@[expose] noncomputable def rawNodeAddr (in0Ptr certPtr : BitVec 64) (in0 cert : List UInt8)
    (nid : Nat) : BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  if nid < ph.nNodes.toNat then
    in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + nid))
  else
    let ch := (certHdrAt cert).toWire
    certPtr + BitVec.ofNat 64
      (64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + (nid - ph.nNodes.toNat)))

/-- Combined `PROB ‖ CERT` `CpcNodeRec` lookup at global `TermId` `nid`. -/
@[expose] noncomputable def rawNodeRec (in0 cert : List UInt8) (nid : Nat) : CpcNodeRec :=
  let ph := (probHdrAt in0).toWire
  if nid < ph.nNodes.toNat then
    nodeRecAt in0 (64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + nid))
  else
    let ch := (certHdrAt cert).toWire
    nodeRecAt cert (64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + (nid - ph.nNodes.toNat)))

/-- Packed sort code `rawSortPack` of global node `nid`, returned by `cpc_node_spack`. -/
@[expose] noncomputable def rawNodeSpack (in0 cert : List UInt8) (nid : Nat) : BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  let nr := rawNodeRec in0 cert nid
  rawSortPack in0 cert ph.nSorts.toNat nr.sort_id.toNat

/-- Combined `PROB ‖ CERT` `CpcSymRec` lookup at global `SymId` `symId`. -/
@[expose] noncomputable def rawSymRec (in0 cert : List UInt8) (symId : Nat) : CpcSymRec :=
  let ph := (probHdrAt in0).toWire
  if symId < ph.nSyms.toNat then
    symRecAt in0 (64 + 16 * (ph.nSorts.toNat + symId))
  else
    let ch := (certHdrAt cert).toWire
    symRecAt cert (64 + 16 * (ch.nSortsX.toNat + (symId - ph.nSyms.toNat)))

/-- Owning buffer (`in0` vs `cert`) and pool byte offset for symbol `symId`. -/
@[expose] noncomputable def rawSymPoolSlice (in0 cert : List UInt8) (symId : Nat) :
    List UInt8 × Nat :=
  let ph := (probHdrAt in0).toWire
  if symId < ph.nSyms.toNat then
    (in0, ph.layout.poolOff)
  else
    (cert, (certHdrAt cert).toWire.layout.poolXOff)

/-- Exact `u64` numeral code returned by `cpc_node_nat_lit(in0_ptr, cert_ptr, nid)`:
`0xFFFFFFFFFFFFFFFF` (`CPC_BAD_NAT`) if not an `intPos` literal, `0xFFFFFFFFFFFFFFFE`
(`CPC_BIG_NAT`) if `≥ 0xFFFFFFFFFFFFFFFE`, else the exact `u64` literal value. -/
@[expose] noncomputable def rawNodeNatLitCode (in0 cert : List UInt8) (nid : Nat) : BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  let nr := rawNodeRec in0 cert nid
  let op := nr.op_ar &&& 0xFFFF#32
  let ar := nr.op_ar >>> 16
  if ar != 4#32 || op != 0x0004#32 then
    0xFFFFFFFFFFFFFFFF#64
  else if nr.a1 = 0#32 then
    0#64
  else if 1 < nr.a1.toNat then
    0xFFFFFFFFFFFFFFFE#64
  else
    let v :=
      if nid < ph.nNodes.toNat then
        u64AtByteOff in0 ph.layout.litOff nr.a0.toNat
      else
        u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat
    if 0xFFFFFFFFFFFFFFFE ≤ v.toNat then 0xFFFFFFFFFFFFFFFE#64 else v

/-- Virtual address of the local `u32` pool returned by `cpc_local_pool_base`. -/
@[expose] noncomputable def rawLocalPoolBase (isCert : Bool) (in0Ptr certPtr : BitVec 64)
    (in0 cert : List UInt8) : BitVec 64 :=
  if isCert then
    certPtr + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff
  else
    in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff

/-- Buffer, pool byte offset, pool word count, lit byte offset, and lit limb count for `isCert`. -/
@[expose] noncomputable def rawLocalPoolLit (isCert : Bool) (in0 cert : List UInt8) :
    List UInt8 × Nat × Nat × Nat × Nat :=
  if isCert then
    let ch := (certHdrAt cert).toWire
    (cert, ch.layout.poolXOff, ch.nPoolX.toNat, ch.layout.litXOff, ch.nLitX.toNat)
  else
    let ph := (probHdrAt in0).toWire
    (in0, ph.layout.poolOff, ph.nPool.toNat, ph.layout.litOff, ph.nLit.toNat)

/-- `j`-th child `TermId` (`BitVec 32`) of an operator node (`ar ≤ 3`) returned by
`cpc_op_child_at`. -/
@[expose] def rawOpChildAt (poolBs : List UInt8) (poolWordOff : Nat)
    (ar a0 a1 : BitVec 32) (j : Nat) : BitVec 32 :=
  if ar = 1#32 then
    a0
  else if ar = 2#32 then
    if j = 0 then a0 else a1
  else
    BitVec.ofNat 32 (u32AtBytes poolBs (poolWordOff + a0.toNat + j))

/-- Ordered list of child node indices of operator node `nr` (`ar ≤ 3`). -/
@[expose] def rawOpChildren (poolBs : List UInt8) (poolWordOff : Nat)
    (nr : CpcNodeRec) : List Nat :=
  let ar := nr.op_ar >>> 16
  let cnt := if ar = 3#32 then nr.a1.toNat else ar.toNat
  (List.range cnt).map fun j => (rawOpChildAt poolBs poolWordOff ar nr.a0 nr.a1 j).toNat

/-- Literal payload validity established by `cpc_check_node_lit(...) == 1`. -/
@[expose] def RawNodeLitOk (litBs : List UInt8) (litOff nLit : Nat)
    (op : BitVec 32) (declSp : BitVec 64) (a0 a1 : BitVec 32) : Prop :=
  a0.toNat + a1.toNat ≤ nLit ∧
  ((op = 0x0004#32 ∧ declSp = 0x0000000100000000#64 ∧
      (a1.toNat = 0 ∨ u64AtByteOff litBs litOff (a0.toNat + a1.toNat - 1) ≠ 0#64)) ∨
   (op = 0x0005#32 ∧ declSp = 0x0000000100000000#64 ∧ 1 ≤ a1.toNat ∧
      u64AtByteOff litBs litOff (a0.toNat + a1.toNat - 1) ≠ 0#64) ∨
   (op = 0x0006#32 ∧ (declSp >>> 32) = 3#64 ∧
      let w := (BitVec.setWidth 32 declSp).toNat
      a1.toNat = (w + 63) / 64 ∧
      (w % 64 = 0 ∨
        (u64AtByteOff litBs litOff (a0.toNat + a1.toNat - 1)) >>> (w % 64) = 0#64)))

/-- Symbol node (`ar ∈ {5, 6}`) validity established by `cpc_check_node_sym(...) == 1`. -/
@[expose] def RawNodeSymOk (isCert : Bool) (in0 cert : List UInt8) (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let nr := rawNodeRec in0 cert selfId
  let op := nr.op_ar &&& 0xFFFF#32
  let ar := nr.op_ar >>> 16
  let declSp := rawSortPack in0 cert ph.nSorts.toNat nr.sort_id.toNat
  let symBound := rawSymBound isCert in0 cert
  let (poolBs, poolOff, nPool, _, _) := rawLocalPoolLit isCert in0 cert
  (ar = 5#32 ∧ op = 0x0000#32 ∧ nr.a1 = 0#32 ∧ nr.a0.toNat < symBound ∧
    let yr := rawSymRec in0 cert nr.a0.toNat
    (yr.kind_arity >>> 8) = 0#32 ∧
    rawSortPack in0 cert ph.nSorts.toNat yr.ret_sort.toNat = declSp) ∨
  (ar ≠ 5#32 ∧ op = 0x0001#32 ∧ 2 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
    let symId := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat)
    symId < symBound ∧
    let yr := rawSymRec in0 cert symId
    let (symPoolBs, symPoolOff) := rawSymPoolSlice in0 cert symId
    let argCnt := nr.a1.toNat - 1
    (yr.kind_arity >>> 8).toNat = argCnt ∧
    rawSortPack in0 cert ph.nSorts.toNat yr.ret_sort.toNat = declSp ∧
    RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat + 1) argCnt selfId ∧
    (∀ j < argCnt,
      let cid := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j)
      let domSid := u32AtBytes symPoolBs (symPoolOff / 4 + yr.arg_pool_off.toNat + j)
      rawNodeSpack in0 cert cid = rawSortPack in0 cert ph.nSorts.toNat domSid))

/-- Core operator (`0x0002..0x000F`, `0x0090`) typing established by `cpc_check_op_core == 1`. -/
@[expose] def RawOpCoreOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (declSp : BitVec 64) : Prop :=
  let sp (c : Nat) := rawNodeSpack in0 cert c
  let bSp := 0#64
  ((op = 0x0002#32 ∨ op = 0x0003#32) ∧ children = [] ∧ declSp = bSp) ∨
  (op = 0x0008#32 ∧ ∃ c0, children = [c0] ∧ declSp = bSp ∧ sp c0 = bSp) ∨
  ((op = 0x0009#32 ∨ op = 0x000A#32 ∨ op = 0x000B#32) ∧
    2 ≤ children.length ∧ declSp = bSp ∧ ∀ c ∈ children, sp c = bSp) ∨
  (op = 0x000C#32 ∧ ∃ c0 c1, children = [c0, c1] ∧ declSp = bSp ∧ sp c0 = bSp ∧ sp c1 = bSp) ∨
  ((op = 0x000D#32 ∨ op = 0x000E#32) ∧
    2 ≤ children.length ∧ declSp = bSp ∧
    ∃ c0 rest, children = c0 :: rest ∧ ∀ c ∈ children, sp c = sp c0) ∨
  (op = 0x000F#32 ∧ ∃ c0 c1 c2, children = [c0, c1, c2] ∧
    sp c0 = bSp ∧ sp c2 = sp c1 ∧ declSp = sp c1) ∨
  (op = 0x0090#32 ∧ ∃ c0, children = [c0] ∧ sp c0 = declSp)

/-- Int operator (`0x0020..0x002F`, `0x0091..0x0092`) typing established by
`cpc_check_op_int == 1`. -/
@[expose] def RawOpIntOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (declSp : BitVec 64) : Prop :=
  let sp (c : Nat) := rawNodeSpack in0 cert c
  let iSp := 0x0000000100000000#64
  let bSp := 0#64
  ((op = 0x0020#32 ∨ op = 0x0021#32 ∨ op = 0x002D#32 ∨ op = 0x002E#32 ∨
    op = 0x0091#32 ∨ op = 0x0092#32) ∧
    ∃ c0, children = [c0] ∧ declSp = iSp ∧ sp c0 = iSp) ∨
  (op = 0x002F#32 ∧ ∃ c0, children = [c0] ∧ declSp = bSp ∧ sp c0 = iSp) ∨
  ((op = 0x0022#32 ∨ op = 0x0024#32) ∧
    2 ≤ children.length ∧ declSp = iSp ∧ ∀ c ∈ children, sp c = iSp) ∨
  (0x0023 ≤ op.toNat ∧ op.toNat ≤ 0x0028 ∧
    ∃ c0 c1, children = [c0, c1] ∧ declSp = iSp ∧ sp c0 = iSp ∧ sp c1 = iSp) ∨
  (0x0029 ≤ op.toNat ∧ op.toNat ≤ 0x002C ∧
    ∃ c0 c1, children = [c0, c1] ∧ declSp = bSp ∧ sp c0 = iSp ∧ sp c1 = iSp)

/-- Non-indexed BitVec operator typing established by `cpc_check_op_bv_simple == 1`. -/
@[expose] def RawOpBvSimpleOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (declSp : BitVec 64) : Prop :=
  let sp (c : Nat) := rawNodeSpack in0 cert c
  let mkBv (w : Nat) : BitVec 64 := (3#64 <<< 32) ||| BitVec.ofNat 64 w
  ∃ c0 rest, children = c0 :: rest ∧ (sp c0 >>> 32) = 3#64 ∧
    (((op = 0x0040#32 ∨ op = 0x0041#32) ∧ rest = [] ∧ declSp = sp c0) ∨
     (op = 0x0042#32 ∧ rest = [] ∧ declSp = 0#64) ∨
     ((op = 0x006C#32 ∨ op = 0x006D#32 ∨ op = 0x006E#32) ∧
       rest = [] ∧ declSp = 0x0000000100000000#64) ∨
     ((op = 0x0043#32 ∨ op = 0x0044#32 ∨ op = 0x0045#32 ∨ op = 0x0049#32 ∨ op = 0x004B#32) ∧
       rest ≠ [] ∧ declSp = sp c0 ∧ ∀ c ∈ children, sp c = sp c0) ∨
     (((0x0046 ≤ op.toNat ∧ op.toNat ≤ 0x0048) ∨ op = 0x004A#32 ∨
       (0x004C ≤ op.toNat ∧ op.toNat ≤ 0x0053)) ∧
       ∃ c1, rest = [c1] ∧ declSp = sp c0 ∧ sp c1 = sp c0) ∨
     (op = 0x0054#32 ∧ ∃ c1, rest = [c1] ∧ declSp = mkBv 1 ∧ sp c1 = sp c0) ∨
     (op = 0x0055#32 ∧ rest ≠ [] ∧
       (∀ c ∈ children, (sp c >>> 32) = 3#64) ∧
       let tw := (children.map fun c => (BitVec.setWidth 32 (sp c)).toNat).sum
       1 ≤ tw ∧ tw < maxBvWidth ∧ declSp = mkBv tw) ∨
     (0x005C ≤ op.toNat ∧ op.toNat ≤ 0x006A ∧
       ∃ c1, rest = [c1] ∧ declSp = 0#64 ∧ sp c1 = sp c0))

/-- Indexed BitVec operator typing established by `cpc_check_op_bv_idx == 1`. -/
@[expose] def RawOpBvIdxOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (declSp : BitVec 64) : Prop :=
  let sp (c : Nat) := rawNodeSpack in0 cert c
  let natCode (c : Nat) := rawNodeNatLitCode in0 cert c
  let iSp := 0x0000000100000000#64
  let mkBv (w : Nat) : BitVec 64 := (3#64 <<< 32) ||| BitVec.ofNat 64 w
  (op = 0x0056#32 ∧ ∃ cHi cLo cBv, children = [cHi, cLo, cBv] ∧
    sp cHi = iSp ∧ sp cLo = iSp ∧ (sp cBv >>> 32) = 3#64 ∧
    let hi := (natCode cHi).toNat
    let lo := (natCode cLo).toNat
    let w  := (BitVec.setWidth 32 (sp cBv)).toNat
    lo ≤ hi ∧ hi < w ∧ declSp = mkBv (hi - lo + 1)) ∨
  (op = 0x006B#32 ∧ ∃ cW cInt, children = [cW, cInt] ∧
    sp cW = iSp ∧ sp cInt = iSp ∧
    let w := (natCode cW).toNat
    1 ≤ w ∧ w < maxBvWidth ∧ declSp = mkBv w) ∨
  ((op = 0x0057#32 ∨ op = 0x0058#32) ∧ ∃ cK cBv, children = [cK, cBv] ∧
    sp cK = iSp ∧ (sp cBv >>> 32) = 3#64 ∧
    let k := (natCode cK).toNat
    let w := (BitVec.setWidth 32 (sp cBv)).toNat
    k < maxBvWidth ∧ w + k < maxBvWidth ∧ declSp = mkBv (w + k)) ∨
  (op = 0x0059#32 ∧ ∃ cK cBv, children = [cK, cBv] ∧
    sp cK = iSp ∧ (sp cBv >>> 32) = 3#64 ∧
    let k := (natCode cK).toNat
    let w := (BitVec.setWidth 32 (sp cBv)).toNat
    1 ≤ k ∧ k < maxBvWidth ∧ w * k < maxBvWidth ∧ declSp = mkBv (w * k)) ∨
  ((op = 0x005A#32 ∨ op = 0x005B#32) ∧ ∃ cK cBv, children = [cK, cBv] ∧
    sp cK = iSp ∧ (sp cBv >>> 32) = 3#64 ∧
    natCode cK ≠ 0xFFFFFFFFFFFFFFFF#64 ∧ declSp = sp cBv)

/-- Single-node validity at global `selfId` established by `cpc_check_one_node == 1`. -/
@[expose] def RawOneNodeOk (isCert : Bool) (in0 cert : List UInt8) (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let nr := rawNodeRec in0 cert selfId
  let sortBound := rawSortBound isCert in0 cert
  let (poolBs, poolOff, nPool, litOff, nLit) := rawLocalPoolLit isCert in0 cert
  let op := nr.op_ar &&& 0xFFFF#32
  let ar := nr.op_ar >>> 16
  let declSp := rawSortPack in0 cert ph.nSorts.toNat nr.sort_id.toNat
  nr.sort_id.toNat < sortBound ∧
  ar.toNat ≤ 6 ∧
  (((ar = 5#32 ∨ ar = 6#32) ∧ RawNodeSymOk isCert in0 cert selfId) ∨
   (ar = 4#32 ∧ RawNodeLitOk poolBs litOff nLit op declSp nr.a0 nr.a1) ∨
   (ar.toNat ≤ 3 ∧
    ((ar = 0#32 ∧ nr.a0 = 0#32 ∧ nr.a1 = 0#32) ∨
     (ar = 1#32 ∧ nr.a0.toNat < selfId ∧ nr.a1 = 0#32) ∨
     (ar = 2#32 ∧ nr.a0.toNat < selfId ∧ nr.a1.toNat < selfId) ∨
     (ar = 3#32 ∧ 3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
       RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat) nr.a1.toNat selfId)) ∧
    let children := rawOpChildren poolBs (poolOff / 4) nr
    ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧ RawOpCoreOk in0 cert children op declSp ∨
     ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
       RawOpIntOk in0 cert children op declSp ∨
     ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
       RawOpBvIdxOk in0 cert children op declSp ∨
     (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
       ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
       RawOpBvSimpleOk in0 cert children op declSp)))

/-- Table-wide node validity across `k` nodes (`0 ..< k` or `n_nodes ..< n_nodes + k`). -/
@[expose] def RawNodePrefixOk (isCert : Bool) (in0 cert : List UInt8) (k : Nat) : Prop :=
  let baseId := if isCert then (probHdrAt in0).toWire.nNodes.toNat else 0
  ∀ i < k, RawOneNodeOk isCert in0 cert (baseId + i)

/-- Every `u32` `TermId` in `in0` at word offset `idsWordOff ..< idsWordOff + count` is `< nNodes`
and has `Bool` sort (`0#64`). -/
@[expose] def RawBoolIdsOk (in0 : List UInt8) (idsWordOff count nNodes : Nat) : Prop :=
  ∀ k < count,
    let tid := u32AtBytes in0 (idsWordOff + k)
    tid < nNodes ∧ rawNodeSpack in0 [] tid = 0#64

/-- Full `PROB` byte-level invariant established by `cpc_validate_prob == 1`. -/
@[expose] def RawProbValid (in0 : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  let lay := ph.layout
  RawProbFramed in0 ∧
  RawSortTableOk in0 lay.sortOff ph.nSorts.toNat 0 ∧
  RawSymTableOk in0 lay.symOff ph.nSyms.toNat 0 ph.nSorts.toNat (lay.poolOff / 4) ph.nPool.toNat ∧
  RawNodePrefixOk false in0 [] ph.nNodes.toNat ∧
  RawBoolIdsOk in0 (lay.assertOff / 4) ph.nAsserts.toNat ph.nNodes.toNat ∧
  RawBoolIdsOk in0 (lay.lemmaOff / 4) ph.nLemmas.toNat ph.nNodes.toNat

/-- Full `PROB + CERT` table-level byte invariant established by `cpc_validate_cert_core == 1`. -/
@[expose] def RawCertTablesValid (in0 cert : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  let ch := (certHdrAt cert).toWire
  let clay := ch.layout
  let totSorts := ph.nSorts.toNat + ch.nSortsX.toNat
  RawProbValid in0 ∧
  RawCertFramed cert ∧
  totSorts < noneId.toNat ∧
  ph.nSyms.toNat + ch.nSymsX.toNat < noneId.toNat ∧
  ph.nNodes.toNat + ch.nNodesX.toNat < noneId.toNat ∧
  RawSortTableOk cert clay.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
  RawSymTableOk cert clay.symXOff ch.nSymsX.toNat ph.nSyms.toNat totSorts
    (clay.poolXOff / 4) ch.nPoolX.toNat ∧
  RawNodePrefixOk true in0 cert ch.nNodesX.toNat

/-- Valid `StepOp` wire code predicate matching `cpc_valid_step_opc`. -/
@[expose] def rawValidStepOpc (opc : Nat) : Bool :=
  (0x0001 ≤ opc && opc ≤ 0x0004) ||
  (0x0010 ≤ opc && opc ≤ 0x001A) ||
  (0x0020 ≤ opc && opc ≤ 0x003C) ||
  (0x0040 ≤ opc && opc ≤ 0x0054) ||
  (0x0060 ≤ opc && opc ≤ 0x0064) ||
  (0x0070 ≤ opc && opc ≤ 0x0073) ||
  (0x0080 ≤ opc && opc ≤ 0x0088) ||
  (0x0090 ≤ opc && opc ≤ 0x0099) ||
  (0x00A0 ≤ opc && opc ≤ 0x00AC) ||
  (0x00B0 ≤ opc && opc ≤ 0x00B3) ||
  (0x00C0 ≤ opc && opc ≤ 0x00CE) ||
  (0x00D0 ≤ opc && opc ≤ 0x00D9) ||
  (0x00E0 ≤ opc && opc ≤ 0x00E9)

/-- Extract the abstract `facts : Array (Option TermId)` prefix (`0 ..< stepIdx`) from `ws.fact`. -/
@[expose] def decodeRawFacts (factWords : List (BitVec 32)) (stepIdx : Nat) :
    Array (Option TermId) :=
  Array.ofFn (n := stepIdx) fun i =>
    let w := factWords.getD i.val 0xFFFFFFFF#32
    if w = 0xFFFFFFFF#32 then none else some (UInt32.ofBitVec w)

/-- Extract the abstract `scopes : List (Nat × TermId)` stack (top-first!) of depth `curDepth`
from `ws.scope` (`scope_arr[2*d] = hypTid`, `scope_arr[2*d + 1] = startStep`). -/
@[expose] def decodeRawScopes (scopeWords : List (BitVec 32)) : Nat → List (Nat × TermId)
  | 0 => []
  | d + 1 =>
    let hyp := UInt32.ofBitVec (scopeWords.getD (2 * d) 0#32)
    let start := (scopeWords.getD (2 * d + 1) 0#32).toNat
    (start, hyp) :: decodeRawScopes scopeWords d

/-! ## 3. Per-Function FrameCalc Specifications (42 Functions in `cpcValidateMod.fns`) -/

@[expose] def cpcRdU8Spec : Spec [i64, i64] [i32] :=
  fun (subBase, byteOff, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseByte : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 baseByte ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseByte + byteOff.toNat < bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (bs.getD (baseByte + byteOff.toNat) 0).toNat, ()) m

@[expose] def cpcRdU32Spec : Spec [i64, i64] [i32] :=
  fun (subBase, wordIdx, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseWord : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 (4 * baseWord) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      4 * (baseWord + wordIdx.toNat) + 4 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (u32AtBytes bs (baseWord + wordIdx.toNat)), ()) m

@[expose] def cpcRdU64Spec : Spec [i64, i64] [i64] :=
  fun (subBase, qwordIdx, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (byteOff : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 byteOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      byteOff + 8 * qwordIdx.toNat + 8 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (u64AtByteOff bs byteOff qwordIdx.toNat, ()) m

@[expose] def cpcClearFactsSpec : Spec [i64, i32, i32] [] :=
  fun (factBase, lo, hi, ()) m Q _ =>
    ∃ (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      factBase.toNat + 4 * xs.length < 2 ^ 64 ∧
      lo.toNat ≤ hi.toNat ∧
      hi.toNat ≤ xs.length ∧
      hi.toNat < noneId.toNat ∧
      (array (t := i32) factBase xs ⋆ R) m ∧
      ∀ m', (array (t := i32) factBase (clearFactsRange xs lo.toNat hi.toNat) ⋆ R) m' →
        Q () m'

@[expose] def cpcZeroU32Spec : Spec [i64, i32] [] :=
  fun (arrBase, count, ()) m Q _ =>
    ∃ (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      arrBase.toNat + 4 * xs.length < 2 ^ 64 ∧
      count.toNat ≤ xs.length ∧
      count.toNat < noneId.toNat ∧
      (array (t := i32) arrBase xs ⋆ R) m ∧
      ∀ m', (array (t := i32) arrBase (zeroU32Prefix xs count.toNat) ⋆ R) m' →
        Q () m'

@[expose] def cpcCheckZeroBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (base, lo, hi, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      base.toNat + bs.length < 2 ^ 64 ∧
      lo.toNat ≤ hi.toNat ∧
      hi.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ k, lo.toNat ≤ k → k < hi.toNat → bs.getD k 0 = 0) →
        Q (r, ()) m

@[expose] def cpcProbHdrOkSpec : Spec [i64, i64] [i64] :=
  fun (in0Ptr, in0Len, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramed in0) →
        Q (r, ()) m

@[expose] def cpcCheckStepFramingSpec : Spec [i64, i32, i32] [i64] :=
  fun (stepBase, nSteps, stepWords, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (stepOff : Nat) (R : Mem 64 → Prop),
      stepBase = base + BitVec.ofNat 64 stepOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      nSteps.toNat < noneId.toNat ∧
      stepOff + 4 * stepWords.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat) →
        Q (r, ()) m

@[expose] def cpcCertHdrOkSpec : Spec [i64, i64] [i64] :=
  fun (certPtr, certLen, ()) m Q _ =>
    ∃ (cert : List UInt8) (R : Mem 64 → Prop),
      certLen.toNat = cert.length ∧
      (bytes certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → certPtr.toNat + cert.length < 2 ^ 64 ∧ RawCertFramed cert) →
        Q (r, ()) m

@[expose] def cpcCheckOneSortSpec : Spec [i64, i32, i32] [i64] :=
  fun (sortBase, idx, baseId, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (sortOff : Nat) (R : Mem 64 → Prop),
      sortBase = base + BitVec.ofNat 64 sortOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + idx.toNat < noneId.toNat ∧
      sortOff + 16 * (idx.toNat + 1) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneSortOk (sortRecAt bs (sortOff + 16 * idx.toNat))
          (baseId.toNat + idx.toNat)) →
        Q (r, ()) m

@[expose] def cpcCheckSortTableSpec : Spec [i64, i32, i32] [i64] :=
  fun (sortBase, count, baseId, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (sortOff : Nat) (R : Mem 64 → Prop),
      sortBase = base + BitVec.ofNat 64 sortOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + count.toNat < noneId.toNat ∧
      sortOff + 16 * count.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawSortTableOk bs sortOff count.toNat baseId.toNat) →
        Q (r, ()) m

@[expose] def cpcSortPackSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, nSorts, sid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nSorts.toNat = (probHdrAt in0).toWire.nSorts.toNat ∧
      sid.toNat < rawSortBound isCert in0 cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawSortPack in0 cert nSorts.toNat sid.toNat, ()) m

@[expose] def cpcCheckPoolLtSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (poolBase, off, count, bound, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (poolWordOff : Nat) (R : Mem 64 → Prop),
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      count.toNat ≤ noneId.toNat ∧
      4 * (poolWordOff + off.toNat + count.toNat) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawPoolLt bs (poolWordOff + off.toNat) count.toNat bound.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckOneSymSpec : Spec [i64, i32, i32, i32, i64, i32] [i64] :=
  fun (symBase, idx, baseId, sortBound, poolBase, nPool, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (symOff poolWordOff : Nat) (R : Mem 64 → Prop),
      symBase = base + BitVec.ofNat 64 symOff ∧
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + idx.toNat < noneId.toNat ∧
      symOff + 16 * (idx.toNat + 1) ≤ bs.length ∧
      4 * (poolWordOff + nPool.toNat) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneSymOk bs poolWordOff nPool.toNat sortBound.toNat
          (baseId.toNat + idx.toNat) (symRecAt bs (symOff + 16 * idx.toNat))) →
        Q (r, ()) m

@[expose] def cpcCheckSymTableSpec : Spec [i64, i32, i32, i32, i64, i32] [i64] :=
  fun (symBase, count, baseId, sortBound, poolBase, nPool, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (symOff poolWordOff : Nat) (R : Mem 64 → Prop),
      symBase = base + BitVec.ofNat 64 symOff ∧
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + count.toNat < noneId.toNat ∧
      symOff + 16 * count.toNat ≤ bs.length ∧
      4 * (poolWordOff + nPool.toNat) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawSymTableOk bs symOff count.toNat baseId.toNat
          sortBound.toNat poolWordOff nPool.toNat) →
        Q (r, ()) m

@[expose] def cpcNodeAddrSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat, ()) m

@[expose] def cpcNodeSpackSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      (rawNodeRec in0 cert nid.toNat).sort_id.toNat < rawSortBound isCert in0 cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawNodeSpack in0 cert nid.toNat, ()) m

@[expose] def cpcNodeNatLitSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      RawOneNodeOk (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat)) in0 cert nid.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawNodeNatLitCode in0 cert nid.toNat, ()) m

@[expose] def cpcLocalPoolBaseSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      (isCertW ≠ 0#32 → isCert = true) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert, ()) m

@[expose] def cpcOpChildAtSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (poolBase, ar, a0, a1, j, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (poolWordOff : Nat) (R : Mem 64 → Prop),
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      1 ≤ ar.toNat ∧ ar.toNat ≤ 3 ∧
      (ar = 3#32 → j.toNat < a1.toNat ∧ 4 * (poolWordOff + a0.toNat + a1.toNat) ≤ bs.length) ∧
      (bytes base bs ⋆ R) m ∧
      Q (rawOpChildAt bs poolWordOff ar a0 a1 j.toNat, ()) m

@[expose] def cpcCheckNodeLitSpec : Spec [i64, i32, i32, i64, i32, i32] [i64] :=
  fun (litBase, nLit, op, declSp, a0, a1, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (litOff : Nat) (R : Mem 64 → Prop),
      litBase = base + BitVec.ofNat 64 litOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      litOff + 8 * nLit.toNat ≤ bs.length ∧
      ((declSp >>> 32) = 3#64 → 1 ≤ (BitVec.setWidth 32 declSp).toNat) ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodeLitOk bs litOff nLit.toNat op declSp a0 a1) →
        Q (r, ()) m

@[expose] def cpcCheckSymAppArgsSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nodeArgsAddr, symArgsAddr, argCnt, ()) m Q _ =>
    ∃ (isCert symIsCert : Bool) (in0 cert : List UInt8)
      (nodeWordOff symWordOff : Nat) (R : Mem 64 → Prop),
      let nBs := if isCert then cert else in0
      let nPtr := if isCert then certPtr else in0Ptr
      let sBs := if symIsCert then cert else in0
      let sPtr := if symIsCert then certPtr else in0Ptr
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      (symIsCert = true → isCert = true) ∧
      nodeArgsAddr = nPtr + BitVec.ofNat 64 (4 * nodeWordOff) ∧
      symArgsAddr = sPtr + BitVec.ofNat 64 (4 * symWordOff) ∧
      argCnt.toNat < noneId.toNat ∧
      4 * (nodeWordOff + argCnt.toNat) ≤ nBs.length ∧
      4 * (symWordOff + argCnt.toNat) ≤ sBs.length ∧
      (∀ j < argCnt.toNat,
        let cid := u32AtBytes nBs (nodeWordOff + j)
        let domSid := u32AtBytes sBs (symWordOff + j)
        cid < rawNodeBound isCert in0 cert ∧
        (rawNodeRec in0 cert cid).sort_id.toNat < rawSortBound isCert in0 cert ∧
        domSid < rawSortBound isCert in0 cert) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ j < argCnt.toNat,
          let cid := u32AtBytes nBs (nodeWordOff + j)
          let domSid := u32AtBytes sBs (symWordOff + j)
          rawNodeSpack in0 cert cid =
            rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat domSid) →
        Q (r, ()) m

/-- Shared precondition for validated prefixes of the combined DAG up to `selfId`. -/
@[expose] def RawNodeCtxUpTo (isCert : Bool) (in0Ptr : BitVec 64) (in0 : List UInt8)
    (certPtr : BitVec 64) (cert : List UInt8) (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let ch := (certHdrAt cert).toWire
  RawDagFramed isCert in0Ptr in0 certPtr cert ∧
  RawSortTableOk in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
  RawSymTableOk in0 ph.layout.symOff ph.nSyms.toNat 0 ph.nSorts.toNat
    (ph.layout.poolOff / 4) ph.nPool.toNat ∧
  (if isCert then
    ph.nNodes.toNat ≤ selfId ∧
    selfId < ph.nNodes.toNat + ch.nNodesX.toNat ∧
    RawNodePrefixOk false in0 [] ph.nNodes.toNat ∧
    RawSortTableOk cert ch.layout.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
    RawSymTableOk cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
      (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat ∧
    RawNodePrefixOk true in0 cert (selfId - ph.nNodes.toNat)
  else
    selfId < ph.nNodes.toNat ∧
    RawNodePrefixOk false in0 [] selfId)

/-- Operator node (`ar ≤ 3`) framing + `child < selfId` precondition before op-typing dispatch. -/
@[expose] def RawOpFramedAt (isCert : Bool) (in0 cert : List UInt8) (selfId : Nat) : Prop :=
  let nr := rawNodeRec in0 cert selfId
  let ar := nr.op_ar >>> 16
  let (poolBs, poolOff, nPool, _, _) := rawLocalPoolLit isCert in0 cert
  nr.sort_id.toNat < rawSortBound isCert in0 cert ∧
  ar.toNat ≤ 3 ∧
  ((ar = 0#32 ∧ nr.a0 = 0#32 ∧ nr.a1 = 0#32) ∨
   (ar = 1#32 ∧ nr.a0.toNat < selfId ∧ nr.a1 = 0#32) ∨
   (ar = 2#32 ∧ nr.a0.toNat < selfId ∧ nr.a1.toNat < selfId) ∨
   (ar = 3#32 ∧ 3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
     RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat) nr.a1.toNat selfId))

@[expose] def cpcCheckNodeSymSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      nr.sort_id.toNat < rawSortBound isCert in0 cert ∧
      (nr.op_ar >>> 16 = 5#32 ∨ nr.op_ar >>> 16 = 6#32) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodeSymOk isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcAllChildrenSpackSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, wantSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ c ∈ rawOpChildren poolBs (poolOff / 4) nr,
          rawNodeSpack in0 cert c = wantSp) →
        Q (r, ()) m

@[expose] def cpcSumBvChildrenSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      let children := rawOpChildren poolBs (poolOff / 4) nr
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ tw,
        (tw ≠ 0#64 →
          2 ≤ children.length ∧
          (∀ c ∈ children, (rawNodeSpack in0 cert c >>> 32) = 3#64) ∧
          tw.toNat = (children.map fun c =>
            (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat).sum ∧
          1 ≤ tw.toNat ∧
          tw.toNat < maxBvWidth) →
        Q (tw, ()) m

@[expose] def cpcCheckOpCoreSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpCoreOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOpIntSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpIntOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOpBvSimpleSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpBvSimpleOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOpBvIdxSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpBvIdxOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOneNodeSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneNodeOk isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckNodeTableSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, count, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      RawSortTableOk in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
      RawSymTableOk in0 ph.layout.symOff ph.nSyms.toNat 0 ph.nSorts.toNat
        (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      (if isCert then
        count.toNat = ch.nNodesX.toNat ∧
        RawNodePrefixOk false in0 [] ph.nNodes.toNat ∧
        RawSortTableOk cert ch.layout.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
        RawSymTableOk cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
          (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat
      else
        count.toNat = ph.nNodes.toNat) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodePrefixOk isCert in0 cert count.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckBoolIdsSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, idsBase, count, nNodes, ()) m Q _ =>
    ∃ (in0 : List UInt8) (idsWordOff : Nat) (R : Mem 64 → Prop),
      let ph := (probHdrAt in0).toWire
      RawDagFramed false in0Ptr in0 in0Ptr [] ∧
      RawSortTableOk in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
      RawNodePrefixOk false in0 [] ph.nNodes.toNat ∧
      nNodes.toNat = ph.nNodes.toNat ∧
      idsBase = in0Ptr + BitVec.ofNat 64 (4 * idsWordOff) ∧
      count.toNat < noneId.toNat ∧
      4 * (idsWordOff + count.toNat) ≤ in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawBoolIdsOk in0 idsWordOff count.toNat nNodes.toNat) →
        Q (r, ()) m

/-- Public Pass-1 `PROB` validator contract connecting `cpc_validate_prob` directly to
`Wire.splitIn0`, `Wire.Prob.Wf`, and `Dag.Typing.DagView.Wf` (`DagView.ofProb`). -/
@[expose] def cpcValidateProbSpec : Spec [i64, i64] [i64] :=
  fun (in0Ptr, in0Len, ()) m Q _ =>
    ∃ (in0Bytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      (bytes in0Ptr in0Bytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0Bytes ⋆ R) m' →
        (r = 1#64 →
          in0Ptr.toNat + in0Bytes.length < 2 ^ 64 ∧
          RawProbValid in0Bytes ∧
          ∃ (p : Prob) (rom : List UInt8),
            splitIn0 in0Bytes = some (p, rom) ∧
            p.Wf ∧
            (DagView.ofProb p).Wf ∧
            (DagView.ofProb p).FullWf ∧
            (DagView.ofProb p).QuantifierFree) →
        Q (r, ()) m'

@[expose] def cpcValidateCertCoreSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, ()) m Q _ =>
    ∃ (in0Bytes certBytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      certLen.toNat = certBytes.length ∧
      in0Ptr.toNat + in0Bytes.length < 2 ^ 64 ∧
      RawProbValid in0Bytes ∧
      (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m' →
        (r = 1#64 →
          certPtr.toNat + certBytes.length < 2 ^ 64 ∧
          RawCertTablesValid in0Bytes certBytes ∧
          ∃ (p : Prob) (rom : List UInt8) (c : Cert)
            (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
            (allNodes : Array ValidNodeInfo),
            splitIn0 in0Bytes = some (p, rom) ∧
            decodeCert certBytes = some c ∧
            p.Wf ∧
            ({ prob := p, cert := c } : DagView).validateTables? =
              some (allSorts, allSyms, allNodes) ∧
            ({ prob := p, cert := c } : DagView).StrictBinders ∧
            ({ prob := p, cert := c } : DagView).QuantifierFree) →
        Q (r, ()) m'

/-- Public Pass-1 `PROB ‖ CERT` table validator contract (`0` writes, no `work` needed). -/
@[expose] def cpcValidateCertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, ()) m Q _ =>
    ∃ (in0Bytes certBytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      certLen.toNat = certBytes.length ∧
      (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0Bytes = some (p, rom) ∧
            decodeCert certBytes = some c ∧
            p.Wf ∧
            ({ prob := p, cert := c } : DagView).validateTables?.isSome = true ∧
            ({ prob := p, cert := c } : DagView).StrictBinders ∧
            ({ prob := p, cert := c } : DagView).QuantifierFree) →
        Q (r, ()) m'

@[expose] def cpcValidStepOpcSpec : Spec [i32] [i64] :=
  fun (opc, ()) m Q _ =>
    Q (if rawValidStepOpc opc.toNat then 1#64 else 0#64, ()) m

@[expose] def cpcIsImpliesNodeSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, lhs, rhs, ()) m Q _ =>
    ∃ (p : Prob) (c : Cert) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (∃ rom, splitIn0 in0 = some (p, rom)) ∧
      decodeCert cert = some c ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if isImpliesNodeB p c (UInt32.ofBitVec tid)
           (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) then 1#64 else 0#64, ()) m

@[expose] def cpcCheckStepPremsSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (stepBase, pos, nPrem, stepIdx, factBase, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (stepWordOff : Nat)
      (factWords : List (BitVec 32)) (R : Mem 64 → Prop),
      stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) ∧
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      factBase.toNat + 4 * factWords.length < 2 ^ 64 ∧
      nPrem.toNat < noneId.toNat ∧
      stepIdx.toNat ≤ factWords.length ∧
      4 * (stepWordOff + pos.toNat + 4 + nPrem.toNat) ≤ cert.length ∧
      (bytes certPtr cert ⋆ array (t := i32) factBase factWords ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ j < nPrem.toNat,
          let pf := u32AtBytes cert (stepWordOff + pos.toNat + 4 + j)
          pf < stepIdx.toNat ∧ factWords.getD pf 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) →
        Q (r, ()) m

/-- Active mid-loop state invariant during `cpc_validate_steps` at step index `stepIdx`. -/
@[expose] def RawStepLoopInv (in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64)
    (cert : List UInt8) (p : Prob) (c : Cert) (allNodes : Array ValidNodeInfo)
    (stepIdx pos : Nat) (ws : CpcWork) : Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let nSteps := c.header.nSteps.toNat
  let maxDepth := c.header.maxDepth.toNat
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  let curDepth := ws.state.cur_depth.toNat
  stepIdx ≤ nSteps ∧
  curDepth ≤ maxDepth ∧
  ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
    p c ws.state.cur_depth ∧
  ws.fact.length = cpcFactCap wl ∧
  ws.scope.length = 2 * maxDepth ∧
  ws.mark.length = cpcMarkCap wl ∧
  ws.mark.take totNodes = List.replicate totNodes 0#32 ∧
  (∀ j < stepIdx, ws.fact.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (ws.fact.getD j 0xFFFFFFFF#32).toNat < totNodes) ∧
  (∀ sc ∈ decodeRawScopes ws.scope curDepth, sc.1 < stepIdx) ∧
  pos + (encodeSteps (c.steps.toList.drop stepIdx)).length = c.header.stepWords.toNat ∧
  RawStepsWalk cert c.header.layout.stepOff pos (nSteps - stepIdx) c.header.stepWords.toNat ∧
  (validateCertStepsLoop p c allNodes stepIdx
      (decodeRawFacts ws.fact stepIdx)
      (decodeRawScopes ws.scope curDepth)
      (c.steps.toList.drop stepIdx) = true →
    validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true)

@[expose] def cpcValidateOneStepSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (R : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c allNodes stepIdx.toNat pos.toNat ws ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R) m ∧
      ∀ (nextPos : BitVec 64) (m' : Mem 64),
        (nextPos = 0#64 → m' = m) →
        (nextPos ≠ 0#64 →
          ∃ ws' : CpcWork,
            RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
              p c allNodes (stepIdx.toNat + 1) nextPos.toNat ws' ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ R) m') →
        Q (nextPos, ()) m'

@[expose] def cpcCarveWorkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 → m' = m) →
        (r = 1#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

@[expose] def cpcValidateStepsSpec : Spec [i64] [i64] :=
  fun (workPtr, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            region workPtr workLen.toNat ⋆ R) m') →
        (r = 1#64 →
          validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true ∧
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

/-- Public Pass-1 `PROB ‖ CERT` + Arena Carve-Up validator contract connecting `cpc_validate_dag`
directly to `Wire.splitIn0`, `Wire.decodeCert`, `Wire.Prob.Wf`, `Dag.Typing.DagView.Wf`,
`Dag.Typing.DagView.FullWf`, `Dag.Typing.DagView.QuantifierFree`, and `CpcWorkReady`. -/
@[expose] def cpcValidateDagSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0Bytes certBytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      certLen.toNat = certBytes.length ∧
      (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆
            region workPtr workLen.toNat ⋆ R) m') →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0Bytes = some (p, rom) ∧
            decodeCert certBytes = some c ∧
            p.Wf ∧
            ({ prob := p, cert := c } : DagView).Wf ∧
            ({ prob := p, cert := c } : DagView).FullWf ∧
            ({ prob := p, cert := c } : DagView).QuantifierFree ∧
            (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆
              CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

/-! ## 4. Exit-Insensitivity (`XFree`) & Canonical 42-Row `SpecEntry` Table -/

theorem cpcRdU8Spec_xfree : cpcRdU8Spec.XFree := by xfree
theorem cpcRdU32Spec_xfree : cpcRdU32Spec.XFree := by xfree
theorem cpcRdU64Spec_xfree : cpcRdU64Spec.XFree := by xfree
theorem cpcClearFactsSpec_xfree : cpcClearFactsSpec.XFree := by xfree
theorem cpcZeroU32Spec_xfree : cpcZeroU32Spec.XFree := by xfree
theorem cpcCheckZeroBytesSpec_xfree : cpcCheckZeroBytesSpec.XFree := by xfree
theorem cpcProbHdrOkSpec_xfree : cpcProbHdrOkSpec.XFree := by xfree
theorem cpcCheckStepFramingSpec_xfree : cpcCheckStepFramingSpec.XFree := by xfree
theorem cpcCertHdrOkSpec_xfree : cpcCertHdrOkSpec.XFree := by xfree
theorem cpcCheckOneSortSpec_xfree : cpcCheckOneSortSpec.XFree := by xfree
theorem cpcCheckSortTableSpec_xfree : cpcCheckSortTableSpec.XFree := by xfree
theorem cpcSortPackSpec_xfree : cpcSortPackSpec.XFree := by xfree
theorem cpcCheckPoolLtSpec_xfree : cpcCheckPoolLtSpec.XFree := by xfree
theorem cpcCheckOneSymSpec_xfree : cpcCheckOneSymSpec.XFree := by xfree
theorem cpcCheckSymTableSpec_xfree : cpcCheckSymTableSpec.XFree := by xfree
theorem cpcNodeAddrSpec_xfree : cpcNodeAddrSpec.XFree := by xfree
theorem cpcNodeSpackSpec_xfree : cpcNodeSpackSpec.XFree := by xfree
theorem cpcNodeNatLitSpec_xfree : cpcNodeNatLitSpec.XFree := by xfree
theorem cpcLocalPoolBaseSpec_xfree : cpcLocalPoolBaseSpec.XFree := by xfree
theorem cpcOpChildAtSpec_xfree : cpcOpChildAtSpec.XFree := by xfree
theorem cpcCheckNodeLitSpec_xfree : cpcCheckNodeLitSpec.XFree := by xfree
theorem cpcCheckSymAppArgsSpec_xfree : cpcCheckSymAppArgsSpec.XFree := by xfree
theorem cpcCheckNodeSymSpec_xfree : cpcCheckNodeSymSpec.XFree := by xfree
theorem cpcAllChildrenSpackSpec_xfree : cpcAllChildrenSpackSpec.XFree := by xfree
theorem cpcSumBvChildrenSpec_xfree : cpcSumBvChildrenSpec.XFree := by xfree
theorem cpcCheckOpCoreSpec_xfree : cpcCheckOpCoreSpec.XFree := by xfree
theorem cpcCheckOpIntSpec_xfree : cpcCheckOpIntSpec.XFree := by xfree
theorem cpcCheckOpBvSimpleSpec_xfree : cpcCheckOpBvSimpleSpec.XFree := by xfree
theorem cpcCheckOpBvIdxSpec_xfree : cpcCheckOpBvIdxSpec.XFree := by xfree
theorem cpcCheckOneNodeSpec_xfree : cpcCheckOneNodeSpec.XFree := by xfree
theorem cpcCheckNodeTableSpec_xfree : cpcCheckNodeTableSpec.XFree := by xfree
theorem cpcCheckBoolIdsSpec_xfree : cpcCheckBoolIdsSpec.XFree := by xfree
theorem cpcValidateProbSpec_xfree : cpcValidateProbSpec.XFree := by xfree
theorem cpcValidateCertCoreSpec_xfree : cpcValidateCertCoreSpec.XFree := by xfree
theorem cpcValidateCertSpec_xfree : cpcValidateCertSpec.XFree := by xfree
theorem cpcValidStepOpcSpec_xfree : cpcValidStepOpcSpec.XFree := by xfree
theorem cpcIsImpliesNodeSpec_xfree : cpcIsImpliesNodeSpec.XFree := by xfree
theorem cpcCheckStepPremsSpec_xfree : cpcCheckStepPremsSpec.XFree := by xfree
theorem cpcValidateOneStepSpec_xfree : cpcValidateOneStepSpec.XFree := by xfree
theorem cpcCarveWorkSpec_xfree : cpcCarveWorkSpec.XFree := by xfree
theorem cpcValidateStepsSpec_xfree : cpcValidateStepsSpec.XFree := by xfree
theorem cpcValidateDagSpec_xfree : cpcValidateDagSpec.XFree := by xfree

/-- Canonical 42-row specification table aligned 1-to-1 with `cpcValidateMod.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"cpc_rd_u8", [i64, i64], [i32], cpcRdU8Spec, true⟩
  , ⟨"cpc_rd_u32", [i64, i64], [i32], cpcRdU32Spec, true⟩
  , ⟨"cpc_rd_u64", [i64, i64], [i64], cpcRdU64Spec, true⟩
  , ⟨"cpc_clear_facts", [i64, i32, i32], [], cpcClearFactsSpec, true⟩
  , ⟨"cpc_zero_u32", [i64, i32], [], cpcZeroU32Spec, true⟩
  , ⟨"cpc_check_zero_bytes", [i64, i64, i64], [i64], cpcCheckZeroBytesSpec, true⟩
  , ⟨"cpc_prob_hdr_ok", [i64, i64], [i64], cpcProbHdrOkSpec, true⟩
  , ⟨"cpc_check_step_framing", [i64, i32, i32], [i64], cpcCheckStepFramingSpec, true⟩
  , ⟨"cpc_cert_hdr_ok", [i64, i64], [i64], cpcCertHdrOkSpec, true⟩
  , ⟨"cpc_check_one_sort", [i64, i32, i32], [i64], cpcCheckOneSortSpec, true⟩
  , ⟨"cpc_check_sort_table", [i64, i32, i32], [i64], cpcCheckSortTableSpec, true⟩
  , ⟨"cpc_sort_pack", [i64, i64, i32, i32], [i64], cpcSortPackSpec, true⟩
  , ⟨"cpc_check_pool_lt", [i64, i32, i32, i32], [i64], cpcCheckPoolLtSpec, true⟩
  , ⟨"cpc_check_one_sym", [i64, i32, i32, i32, i64, i32], [i64], cpcCheckOneSymSpec, true⟩
  , ⟨"cpc_check_sym_table", [i64, i32, i32, i32, i64, i32], [i64], cpcCheckSymTableSpec, true⟩
  , ⟨"cpc_node_addr", [i64, i64, i32], [i64], cpcNodeAddrSpec, true⟩
  , ⟨"cpc_node_spack", [i64, i64, i32], [i64], cpcNodeSpackSpec, true⟩
  , ⟨"cpc_node_nat_lit", [i64, i64, i32], [i64], cpcNodeNatLitSpec, true⟩
  , ⟨"cpc_local_pool_base", [i64, i64, i32], [i64], cpcLocalPoolBaseSpec, true⟩
  , ⟨"cpc_op_child_at", [i64, i32, i32, i32, i32], [i32], cpcOpChildAtSpec, true⟩
  , ⟨"cpc_check_node_lit", [i64, i32, i32, i64, i32, i32], [i64], cpcCheckNodeLitSpec, true⟩
  , ⟨"cpc_check_sym_app_args", [i64, i64, i64, i64, i32], [i64], cpcCheckSymAppArgsSpec, true⟩
  , ⟨"cpc_check_node_sym", [i64, i64, i32, i32], [i64], cpcCheckNodeSymSpec, true⟩
  , ⟨"cpc_all_children_spack", [i64, i64, i32, i32, i64], [i64], cpcAllChildrenSpackSpec, true⟩
  , ⟨"cpc_sum_bv_children", [i64, i64, i32, i32], [i64], cpcSumBvChildrenSpec, true⟩
  , ⟨"cpc_check_op_core", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpCoreSpec, true⟩
  , ⟨"cpc_check_op_int", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpIntSpec, true⟩
  , ⟨"cpc_check_op_bv_simple", [i64, i64, i32, i32, i32, i64], [i64],
      cpcCheckOpBvSimpleSpec, true⟩
  , ⟨"cpc_check_op_bv_idx", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpBvIdxSpec, true⟩
  , ⟨"cpc_check_one_node", [i64, i64, i32, i32], [i64], cpcCheckOneNodeSpec, true⟩
  , ⟨"cpc_check_node_table", [i64, i64, i32, i32], [i64], cpcCheckNodeTableSpec, true⟩
  , ⟨"cpc_check_bool_ids", [i64, i64, i32, i32], [i64], cpcCheckBoolIdsSpec, true⟩
  , ⟨"cpc_validate_prob", [i64, i64], [i64], cpcValidateProbSpec, true⟩
  , ⟨"cpc_validate_cert_core", [i64, i64, i64, i64], [i64], cpcValidateCertCoreSpec, true⟩
  , ⟨"cpc_validate_cert", [i64, i64, i64, i64], [i64], cpcValidateCertSpec, true⟩
  , ⟨"cpc_valid_step_opc", [i32], [i64], cpcValidStepOpcSpec, true⟩
  , ⟨"cpc_is_implies_node", [i64, i64, i32, i32, i32], [i64], cpcIsImpliesNodeSpec, true⟩
  , ⟨"cpc_check_step_prems", [i64, i64, i32, i32, i64], [i64], cpcCheckStepPremsSpec, true⟩
  , ⟨"cpc_validate_one_step", [i64, i64, i64, i32], [i64], cpcValidateOneStepSpec, true⟩
  , ⟨"cpc_carve_work", [i64, i64, i64, i64, i64, i64], [i64], cpcCarveWorkSpec, true⟩
  , ⟨"cpc_validate_steps", [i64], [i64], cpcValidateStepsSpec, true⟩
  , ⟨"cpc_validate_dag", [i64, i64, i64, i64, i64, i64], [i64], cpcValidateDagSpec, true⟩
  ]

theorem specs_sigs : specs.map SpecEntry.sig = cpcValidateMod.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem has_cpc_rd_u8 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u8" cpcRdU8Spec :=
  h.has (e := ⟨"cpc_rd_u8", [i64, i64], [i32], cpcRdU8Spec, true⟩)
    (by simp [specs]) cpcRdU8Spec_xfree

theorem has_cpc_rd_u32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u32" cpcRdU32Spec :=
  h.has (e := ⟨"cpc_rd_u32", [i64, i64], [i32], cpcRdU32Spec, true⟩)
    (by simp [specs]) cpcRdU32Spec_xfree

theorem has_cpc_rd_u64 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u64" cpcRdU64Spec :=
  h.has (e := ⟨"cpc_rd_u64", [i64, i64], [i64], cpcRdU64Spec, true⟩)
    (by simp [specs]) cpcRdU64Spec_xfree

theorem has_cpc_clear_facts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_clear_facts" cpcClearFactsSpec :=
  h.has (e := ⟨"cpc_clear_facts", [i64, i32, i32], [], cpcClearFactsSpec, true⟩)
    (by simp [specs]) cpcClearFactsSpec_xfree

theorem has_cpc_zero_u32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_zero_u32" cpcZeroU32Spec :=
  h.has (e := ⟨"cpc_zero_u32", [i64, i32], [], cpcZeroU32Spec, true⟩)
    (by simp [specs]) cpcZeroU32Spec_xfree

theorem has_cpc_check_zero_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_zero_bytes" cpcCheckZeroBytesSpec :=
  h.has (e := ⟨"cpc_check_zero_bytes", [i64, i64, i64], [i64], cpcCheckZeroBytesSpec, true⟩)
    (by simp [specs]) cpcCheckZeroBytesSpec_xfree

theorem has_cpc_prob_hdr_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_prob_hdr_ok" cpcProbHdrOkSpec :=
  h.has (e := ⟨"cpc_prob_hdr_ok", [i64, i64], [i64], cpcProbHdrOkSpec, true⟩)
    (by simp [specs]) cpcProbHdrOkSpec_xfree

theorem has_cpc_check_step_framing {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_step_framing" cpcCheckStepFramingSpec :=
  h.has (e := ⟨"cpc_check_step_framing", [i64, i32, i32], [i64], cpcCheckStepFramingSpec, true⟩)
    (by simp [specs]) cpcCheckStepFramingSpec_xfree

theorem has_cpc_cert_hdr_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec :=
  h.has (e := ⟨"cpc_cert_hdr_ok", [i64, i64], [i64], cpcCertHdrOkSpec, true⟩)
    (by simp [specs]) cpcCertHdrOkSpec_xfree

theorem has_cpc_check_one_sort {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_sort" cpcCheckOneSortSpec :=
  h.has (e := ⟨"cpc_check_one_sort", [i64, i32, i32], [i64], cpcCheckOneSortSpec, true⟩)
    (by simp [specs]) cpcCheckOneSortSpec_xfree

theorem has_cpc_check_sort_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec :=
  h.has (e := ⟨"cpc_check_sort_table", [i64, i32, i32], [i64], cpcCheckSortTableSpec, true⟩)
    (by simp [specs]) cpcCheckSortTableSpec_xfree

theorem has_cpc_sort_pack {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_sort_pack" cpcSortPackSpec :=
  h.has (e := ⟨"cpc_sort_pack", [i64, i64, i32, i32], [i64], cpcSortPackSpec, true⟩)
    (by simp [specs]) cpcSortPackSpec_xfree

theorem has_cpc_check_pool_lt {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec :=
  h.has (e := ⟨"cpc_check_pool_lt", [i64, i32, i32, i32], [i64], cpcCheckPoolLtSpec, true⟩)
    (by simp [specs]) cpcCheckPoolLtSpec_xfree

theorem has_cpc_check_one_sym {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_sym" cpcCheckOneSymSpec :=
  h.has (e := ⟨"cpc_check_one_sym", [i64, i32, i32, i32, i64, i32], [i64],
    cpcCheckOneSymSpec, true⟩) (by simp [specs]) cpcCheckOneSymSpec_xfree

theorem has_cpc_check_sym_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec :=
  h.has (e := ⟨"cpc_check_sym_table", [i64, i32, i32, i32, i64, i32], [i64],
    cpcCheckSymTableSpec, true⟩) (by simp [specs]) cpcCheckSymTableSpec_xfree

theorem has_cpc_node_addr {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_node_addr" cpcNodeAddrSpec :=
  h.has (e := ⟨"cpc_node_addr", [i64, i64, i32], [i64], cpcNodeAddrSpec, true⟩)
    (by simp [specs]) cpcNodeAddrSpec_xfree

theorem has_cpc_node_spack {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_node_spack" cpcNodeSpackSpec :=
  h.has (e := ⟨"cpc_node_spack", [i64, i64, i32], [i64], cpcNodeSpackSpec, true⟩)
    (by simp [specs]) cpcNodeSpackSpec_xfree

theorem has_cpc_node_nat_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec :=
  h.has (e := ⟨"cpc_node_nat_lit", [i64, i64, i32], [i64], cpcNodeNatLitSpec, true⟩)
    (by simp [specs]) cpcNodeNatLitSpec_xfree

theorem has_cpc_local_pool_base {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec :=
  h.has (e := ⟨"cpc_local_pool_base", [i64, i64, i32], [i64], cpcLocalPoolBaseSpec, true⟩)
    (by simp [specs]) cpcLocalPoolBaseSpec_xfree

theorem has_cpc_op_child_at {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_op_child_at" cpcOpChildAtSpec :=
  h.has (e := ⟨"cpc_op_child_at", [i64, i32, i32, i32, i32], [i32], cpcOpChildAtSpec, true⟩)
    (by simp [specs]) cpcOpChildAtSpec_xfree

theorem has_cpc_check_node_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_lit" cpcCheckNodeLitSpec :=
  h.has (e := ⟨"cpc_check_node_lit", [i64, i32, i32, i64, i32, i32], [i64],
    cpcCheckNodeLitSpec, true⟩) (by simp [specs]) cpcCheckNodeLitSpec_xfree

theorem has_cpc_check_sym_app_args {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec :=
  h.has (e := ⟨"cpc_check_sym_app_args", [i64, i64, i64, i64, i32], [i64],
    cpcCheckSymAppArgsSpec, true⟩) (by simp [specs]) cpcCheckSymAppArgsSpec_xfree

theorem has_cpc_check_node_sym {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_sym" cpcCheckNodeSymSpec :=
  h.has (e := ⟨"cpc_check_node_sym", [i64, i64, i32, i32], [i64], cpcCheckNodeSymSpec, true⟩)
    (by simp [specs]) cpcCheckNodeSymSpec_xfree

theorem has_cpc_all_children_spack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec :=
  h.has (e := ⟨"cpc_all_children_spack", [i64, i64, i32, i32, i64], [i64],
    cpcAllChildrenSpackSpec, true⟩) (by simp [specs]) cpcAllChildrenSpackSpec_xfree

theorem has_cpc_sum_bv_children {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_sum_bv_children" cpcSumBvChildrenSpec :=
  h.has (e := ⟨"cpc_sum_bv_children", [i64, i64, i32, i32], [i64], cpcSumBvChildrenSpec, true⟩)
    (by simp [specs]) cpcSumBvChildrenSpec_xfree

theorem has_cpc_check_op_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec :=
  h.has (e := ⟨"cpc_check_op_core", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpCoreSpec, true⟩) (by simp [specs]) cpcCheckOpCoreSpec_xfree

theorem has_cpc_check_op_int {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec :=
  h.has (e := ⟨"cpc_check_op_int", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpIntSpec, true⟩) (by simp [specs]) cpcCheckOpIntSpec_xfree

theorem has_cpc_check_op_bv_simple {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec :=
  h.has (e := ⟨"cpc_check_op_bv_simple", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpBvSimpleSpec, true⟩) (by simp [specs]) cpcCheckOpBvSimpleSpec_xfree

theorem has_cpc_check_op_bv_idx {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec :=
  h.has (e := ⟨"cpc_check_op_bv_idx", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpBvIdxSpec, true⟩) (by simp [specs]) cpcCheckOpBvIdxSpec_xfree

theorem has_cpc_check_one_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_node" cpcCheckOneNodeSpec :=
  h.has (e := ⟨"cpc_check_one_node", [i64, i64, i32, i32], [i64], cpcCheckOneNodeSpec, true⟩)
    (by simp [specs]) cpcCheckOneNodeSpec_xfree

theorem has_cpc_check_node_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec :=
  h.has (e := ⟨"cpc_check_node_table", [i64, i64, i32, i32], [i64], cpcCheckNodeTableSpec, true⟩)
    (by simp [specs]) cpcCheckNodeTableSpec_xfree

theorem has_cpc_check_bool_ids {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec :=
  h.has (e := ⟨"cpc_check_bool_ids", [i64, i64, i32, i32], [i64], cpcCheckBoolIdsSpec, true⟩)
    (by simp [specs]) cpcCheckBoolIdsSpec_xfree

theorem has_cpc_validate_prob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_prob" cpcValidateProbSpec :=
  h.has (e := ⟨"cpc_validate_prob", [i64, i64], [i64], cpcValidateProbSpec, true⟩)
    (by simp [specs]) cpcValidateProbSpec_xfree

theorem has_cpc_validate_cert_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec :=
  h.has (e := ⟨"cpc_validate_cert_core", [i64, i64, i64, i64], [i64],
    cpcValidateCertCoreSpec, true⟩) (by simp [specs]) cpcValidateCertCoreSpec_xfree

theorem has_cpc_validate_cert {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_cert" cpcValidateCertSpec :=
  h.has (e := ⟨"cpc_validate_cert", [i64, i64, i64, i64], [i64], cpcValidateCertSpec, true⟩)
    (by simp [specs]) cpcValidateCertSpec_xfree

theorem has_cpc_valid_step_opc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_valid_step_opc" cpcValidStepOpcSpec :=
  h.has (e := ⟨"cpc_valid_step_opc", [i32], [i64], cpcValidStepOpcSpec, true⟩)
    (by simp [specs]) cpcValidStepOpcSpec_xfree

theorem has_cpc_is_implies_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec :=
  h.has (e := ⟨"cpc_is_implies_node", [i64, i64, i32, i32, i32], [i64],
    cpcIsImpliesNodeSpec, true⟩) (by simp [specs]) cpcIsImpliesNodeSpec_xfree

theorem has_cpc_check_step_prems {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec :=
  h.has (e := ⟨"cpc_check_step_prems", [i64, i64, i32, i32, i64], [i64],
    cpcCheckStepPremsSpec, true⟩) (by simp [specs]) cpcCheckStepPremsSpec_xfree

theorem has_cpc_validate_one_step {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec :=
  h.has (e := ⟨"cpc_validate_one_step", [i64, i64, i64, i32], [i64],
    cpcValidateOneStepSpec, true⟩) (by simp [specs]) cpcValidateOneStepSpec_xfree

theorem has_cpc_carve_work {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_carve_work" cpcCarveWorkSpec :=
  h.has (e := ⟨"cpc_carve_work", [i64, i64, i64, i64, i64, i64], [i64],
    cpcCarveWorkSpec, true⟩) (by simp [specs]) cpcCarveWorkSpec_xfree

theorem has_cpc_validate_steps {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_steps" cpcValidateStepsSpec :=
  h.has (e := ⟨"cpc_validate_steps", [i64], [i64], cpcValidateStepsSpec, true⟩)
    (by simp [specs]) cpcValidateStepsSpec_xfree

theorem has_cpc_validate_dag {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_dag" cpcValidateDagSpec :=
  h.has (e := ⟨"cpc_validate_dag", [i64, i64, i64, i64, i64, i64], [i64],
    cpcValidateDagSpec, true⟩) (by simp [specs]) cpcValidateDagSpec_xfree

end

end LeanQbe.T.Examples.Cpc.Spec.Validate
