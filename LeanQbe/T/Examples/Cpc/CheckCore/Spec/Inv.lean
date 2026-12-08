/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.Wire.WfCore
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing

/-!
# Shared CPC/Sundance Pass-1 & Pass-2 Invariants (`Cpc.CheckCore.Spec.Inv`)

100% theorem-free `[P-Spec]`-pure byte-level framing, typing, mode-flag, and replay invariants
shared across `CheckCore.Spec.{Validate,ValidateExt,Replay}` and `Sundance.Spec.Core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src

public section

/-- Binary framing invariant established by `cpc_prob_hdr_ok` / `cpc_prob_hdr_ok_mode == 1`,
supporting both `nDt = 0` (`CPC_MODE_PHASE1`) and `nDt > 0` (`CPC_MODE_ALLOW_DT_QUANT`). -/
@[expose] def RawProbFramed (in0 : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  let lay := ph.layout
  64 ≤ in0.length ∧
  ph.headerValid = true ∧
  (ph.nDt.toNat % 2 = 1 → u32AtBytes in0 (lay.dtOff / 4 + ph.nDt.toNat) = 0) ∧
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

/-- Minimal mode-agnostic operator context shared by Phase-1 and extended validators. -/
@[expose] def RawOpNodeCtx (isCert : Bool) (in0Ptr : BitVec 64) (in0 : List UInt8)
    (certPtr : BitVec 64) (cert : List UInt8) (selfId : Nat) : Prop :=
  RawDagFramed isCert in0Ptr in0 certPtr cert ∧
  selfId < rawNodeBound isCert in0 cert ∧
  (∀ s < rawSortBound isCert in0 cert,
    let sp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s
    (sp >>> 32) = 3#64 → 1 ≤ (BitVec.setWidth 32 sp).toNat) ∧
  (∀ k < selfId,
    let nr := rawNodeRec in0 cert k
    let kCert := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ k)
    let (_, _, _, _, nLit) := rawLocalPoolLit kCert in0 cert
    nr.sort_id.toNat < rawSortBound isCert in0 cert ∧
    ((nr.op_ar >>> 16) = 4#32 → (nr.op_ar &&& 0xFFFF#32) = 0x0004#32 →
      nr.a1 = 1#32 → nr.a0.toNat + 1 ≤ nLit))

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
  RawBoolIdsOk in0 (lay.lemmaOff / 4) ph.nLemmas.toNat ph.nNodes.toNat ∧
  ph.nDt = 0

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

/-! ## 2. Unified `mode_flags` Projections (`CPC_MODE_*`) -/

/-- Map `u64 mode_flags` to `Wire.WfMode` (`.fullDtQuant` iff bit 1 `ALLOW_DT_QUANT` is set). -/
@[expose] def ModeWf (mode : BitVec 64) : WfMode :=
  if (mode &&& 2#64) != 0#64 then .fullDtQuant else .qfBasic

/-- True iff `CPC_MODE_ALLOW_REAL` (bit 0) is enabled. -/
@[expose] def modeAllowReal (mode : BitVec 64) : Bool :=
  (mode &&& 1#64) != 0#64

/-- True iff `CPC_MODE_ALLOW_DT_QUANT` (bit 1) is enabled. -/
@[expose] def modeAllowDtQuant (mode : BitVec 64) : Bool :=
  (mode &&& 2#64) != 0#64

/-- True iff `CPC_MODE_ALLOW_SUB_EXT` (bit 2) is enabled. -/
@[expose] def modeAllowSubExt (mode : BitVec 64) : Bool :=
  (mode &&& 4#64) != 0#64

/-- True iff `CPC_MODE_REQUIRE_NO_ROM` (bit 3) is enabled. -/
@[expose] def modeRequireNoRom (mode : BitVec 64) : Bool :=
  (mode &&& 8#64) != 0#64

/-! ## 3. `[P-Spec]`-Pure Pass-2 Replay Invariants & Step Transitions -/

/-- Rule-justification predicate parameterized over `(p, c, step, premTerms)` (definitionally
identical to `Cpc.Rules.StepRulePred`, kept free of `.Proof` imports per `[P-Spec]`). -/
abbrev RawStepRulePred :=
  (p : Prob) → (c : Cert) → (step : StepRec) → (premTerms : List TermId) → Prop

/-- Resolve premise `FactId`s against `facts` at `stepIdx`, enforcing `pf < stepIdx` and
liveness (`facts[pf]? = some (some tid)`). -/
@[expose] def rawResolvePrems? (stepIdx : Nat) (facts : Array (Option TermId)) :
    List FactId → Option (List TermId)
  | [] => some []
  | pf :: rest =>
    if pf.toNat < stepIdx then
      match facts[pf.toNat]? with
      | some (some tid) =>
        match rawResolvePrems? stepIdx facts rest with
        | some tids => some (tid :: tids)
        | none => none
      | _ => none
    else none

/-- `POP` fact-table update condition matching `Cpc.Rules.PopFactsUpdated` identically. -/
@[expose] def RawPopFactsUpdated (oldFacts newFacts : Array (Option TermId))
    (pushIdx stepIdx : Nat) (concl : TermId) : Prop :=
  newFacts.size = stepIdx + 1 ∧
  newFacts[stepIdx]? = some (some concl) ∧
  (∀ j, j < pushIdx → newFacts[j]? = oldFacts[j]?) ∧
  (∀ j, pushIdx ≤ j → j < stepIdx → newFacts[j]? = some none)

/-- Single-step replay transition relation matching `Cpc.Rules.StepOk` identically. -/
@[expose] def RawStepOk (R : RawStepRulePred) (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
    (facts : Array (Option TermId)) (scopes : List (Nat × TermId))
    (step : StepRec) (facts' : Array (Option TermId))
    (scopes' : List (Nat × TermId)) : Prop :=
  step.header.flags = stepFlagNone ∧
  step.frameValidB = true ∧
  (∃ hConcl : step.header.concl.toNat < allNodes.size,
    allNodes[step.header.concl.toNat].sort = .bool) ∧
  ∃ opc premTerms,
    StepOp.ofUInt16? step.header.opc = some opc ∧
    rawResolvePrems? stepIdx facts step.prems.toList = some premTerms ∧
    match opc with
    | .assume =>
      scopes = [] ∧ step.prems.size = 0 ∧
      (∃ slot : UInt32, step.args.toList = [slot] ∧
        ∃ hSlot : slot.toNat < p.asserts.size, p.asserts[slot.toNat] = step.header.concl) ∧
      facts' = facts.push (some step.header.concl) ∧ scopes' = scopes
    | .lemma =>
      step.prems.size = 0 ∧
      (∃ slot : UInt32, step.args.toList = [slot] ∧
        ∃ hSlot : slot.toNat < p.lemmas.size, p.lemmas[slot.toNat] = step.header.concl) ∧
      facts' = facts.push (some step.header.concl) ∧ scopes' = scopes
    | .push =>
      step.prems.size = 0 ∧ step.args.size = 0 ∧
      scopes.length + 1 ≤ c.header.maxDepth.toNat ∧
      facts' = facts.push (some step.header.concl) ∧
      scopes' = (stepIdx, step.header.concl) :: scopes
    | .pop =>
      ∃ pushIdx hypTid rest bodyTid,
        scopes = (pushIdx, hypTid) :: rest ∧
        step.prems.size = 1 ∧ step.args.size = 0 ∧
        premTerms = [bodyTid] ∧
        isImpliesNodeB p c step.header.concl hypTid bodyTid = true ∧
        scopes' = rest ∧
        RawPopFactsUpdated facts facts' pushIdx stepIdx step.header.concl
    | _ =>
      R p c step premTerms ∧
      facts' = facts.push (some step.header.concl) ∧ scopes' = scopes

/-- Multi-step replay derivation across a list of `StepRec`s (equivalent to `Cpc.Rules.StepsOk`). -/
@[expose] def RawStepsOk (R : RawStepRulePred) (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) :
    Nat → Array (Option TermId) → List (Nat × TermId) → List StepRec →
    Nat → Array (Option TermId) → List (Nat × TermId) → Prop
  | idx, fs, scs, [], idxF, fsF, scsF =>
    idx = idxF ∧ fs = fsF ∧ scs = scsF
  | idx, fs, scs, s :: rest, idxF, fsF, scsF =>
    ∃ fs1 scs1,
      RawStepOk R p c allNodes idx fs scs s fs1 scs1 ∧
      RawStepsOk R p c allNodes (idx + 1) fs1 scs1 rest idxF fsF scsF

/-- Active mid-loop state invariant during `cpc_validate_steps` / `cpc_replay_loop` at `stepIdx`. -/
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

/-- Exact step-transition postcondition established by `cpc_validate_one_step` on `nextPos ≠ 0`. -/
@[expose] def RawOneStepTransition (p : Prob) (c : Cert) (allNodes : Array ValidNodeInfo)
    (stepIdx : Nat) (ws ws' : CpcWork) : Prop :=
  ∃ s : StepRec,
    c.steps[stepIdx]? = some s ∧
    ∀ (R : RawStepRulePred),
      (∀ opc premTerms,
        StepOp.ofUInt16? s.header.opc = some opc →
        opc ≠ .assume → opc ≠ .lemma → opc ≠ .push → opc ≠ .pop →
        rawResolvePrems? stepIdx (decodeRawFacts ws.fact stepIdx) s.prems.toList = some premTerms →
        R p c s premTerms) →
      RawStepOk R p c allNodes stepIdx
        (decodeRawFacts ws.fact stepIdx)
        (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
        s
        (decodeRawFacts ws'.fact (stepIdx + 1))
        (decodeRawScopes ws'.scope ws'.state.cur_depth.toNat)

/-- `[P-Spec]`-pure replay certificate validity (bridged to `Cpc.Rules.ProofOk` in `Proofs`). -/
@[expose] def RawProofOk (R : RawStepRulePred) (p : Prob) (c : Cert) : Prop :=
  ∃ allSorts allSyms allNodes idxFin factsFin lastTid,
    p.WellFramed ∧ c.WellFramed ∧
    (∃ pSorts pSyms pNodes,
      validateProbTables? p = some (pSorts, pSyms, pNodes) ∧
      resolveSortTable? c.sortsX.toList pSorts = some allSorts ∧
      resolveSymTable? c.poolX allSorts c.symsX.toList pSyms = some allSyms ∧
      validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes = some allNodes) ∧
    RawStepsOk R p c allNodes 0 #[] [] c.steps.toList idxFin factsFin [] ∧
    0 < idxFin ∧
    factsFin[idxFin - 1]? = some (some lastTid) ∧
    (DagView.mk p c).isFalseNodeB lastTid = true

/-- Replay loop invariant relating concrete `CpcWork` to `RawStepsOk` across `steps.take stepIdx`.
-/
@[expose] def ReplayWorkInv (R : RawStepRulePred) (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) (ws : CpcWork) (stepIdx : Nat) : Prop :=
  RawStepsOk R p c allNodes 0 #[] [] (c.steps.toList.take stepIdx)
    stepIdx (decodeRawFacts ws.fact stepIdx) (decodeRawScopes ws.scope ws.state.cur_depth.toNat)

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec
