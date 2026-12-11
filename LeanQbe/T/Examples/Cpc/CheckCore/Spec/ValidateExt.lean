/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Wire.DtWire
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt

/-!
# Shared Mode-Parameterized Pass-1 Validator Specifications (`Cpc.CheckCore.Spec.ValidateExt`)

100% theorem-free `[P-Spec]`-pure FrameCalc `Spec` contracts (`≤ 12` conjuncts per `pre`/`post`)
for all 24 mode-parameterized Pass-1 validation functions in `Cpc.CheckCore.Src.ValidateExt`
(`CPC_MODE_PHASE1`, `CPC_MODE_ALLOW_REAL`, `CPC_MODE_ALLOW_DT_QUANT` + SMT-LIB 2.6 §4.2.3
`DtDeclsWf`, `CPC_MODE_REQUIRE_NO_ROM`, `CPC_MODE_SUNDANCE`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-! ## 1. Mode-Parameterized Byte-Level Invariants (`Real`, `DT`, `Quant`) -/

/-- Binary framing invariant established by `cpc_prob_hdr_ok_mode == 1`, extending `RawProbFramed`
with `CPC_MODE_REQUIRE_NO_ROM` and `CPC_MODE_ALLOW_DT_QUANT` guards. -/
@[expose] def RawProbFramedMode (mode : BitVec 64) (in0 : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  RawProbFramed in0 ∧
  (modeRequireNoRom mode = true → ph.romBytes = 0) ∧
  (modeAllowDtQuant mode = false → ph.nDt = 0)

/-- Common framed buffer context for mode-parameterized `PROB` / `PROB ‖ CERT` queries,
refining `RawDagFramed` directly via `.1`. -/
@[expose] def RawDagFramedMode (mode : BitVec 64) (isCert : Bool)
    (in0Ptr : BitVec 64) (in0 : List UInt8) (certPtr : BitVec 64) (cert : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  RawDagFramed isCert in0Ptr in0 certPtr cert ∧
  (modeRequireNoRom mode = true → ph.romBytes = 0) ∧
  (modeAllowDtQuant mode = false → ph.nDt = 0)

/-- Exact sort match across `cpc_sort_pack`, enforcing `sid1 = sid2` on `CPC_SORT_ARRAY`
(`(sp >>> 32) = 4#64`) where `cpc_sort_pack` drops `sr.b` (`elem_sid`). -/
@[expose] noncomputable def RawSortMatchExact (in0 cert : List UInt8)
    (nSorts sid1 sid2 : Nat) : Prop :=
  rawSortPack in0 cert nSorts sid1 = rawSortPack in0 cert nSorts sid2 ∧
  ((rawSortPack in0 cert nSorts sid1 >>> 32) = 4#64 → sid1 = sid2)

/-- Mode-aware sort match: `RawSortMatchExact` when `ALLOW_SUB_EXT` is enabled, and
`rawSortPack` equality otherwise (definitionally preserving Phase-1 `mode = 2#64` bridges). -/
@[expose] noncomputable def RawSortMatchMode (mode : BitVec 64) (in0 cert : List UInt8)
    (nSorts sid1 sid2 : Nat) : Prop :=
  if modeAllowSubExt mode then
    RawSortMatchExact in0 cert nSorts sid1 sid2
  else
    rawSortPack in0 cert nSorts sid1 = rawSortPack in0 cert nSorts sid2

/-- Mode-parameterized `CpcSortRec` validity (`BOOL`, `INT`, `BV`, `USORT`, plus `REAL` under
`ALLOW_REAL`, `DT` under `ALLOW_DT_QUANT`, and `ARRAY` under `ALLOW_SUB_EXT`). -/
@[expose] def RawOneSortOkMode (mode : BitVec 64) (sr : CpcSortRec) (globalId : Nat) : Prop :=
  if modeAllowSubExt mode then
    sr.self_id.toNat = globalId ∧
    ((sr.b = 0#32 ∧
      ((sr.kind = 0#32 ∧ sr.a = 0#32) ∨
       (sr.kind = 1#32 ∧ sr.a = 0#32) ∨
       (sr.kind = 2#32 ∧ modeAllowReal mode = true ∧ sr.a = 0#32) ∨
       (sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth) ∨
       sr.kind = 5#32 ∨
       (sr.kind = 9#32 ∧ modeAllowDtQuant mode = true))) ∨
     (sr.kind = 4#32 ∧ sr.a.toNat < globalId ∧ sr.b.toNat < globalId))
  else
    sr.self_id.toNat = globalId ∧
    sr.b = 0#32 ∧
    ((sr.kind = 0#32 ∧ sr.a = 0#32) ∨
     (sr.kind = 1#32 ∧ sr.a = 0#32) ∨
     (sr.kind = 2#32 ∧ modeAllowReal mode = true ∧ sr.a = 0#32) ∨
     (sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth) ∨
     sr.kind = 5#32 ∨
     (sr.kind = 9#32 ∧ modeAllowDtQuant mode = true))

/-- Table-wide mode-parameterized sort validity. -/
@[expose] def RawSortTableOkMode (mode : BitVec 64) (bs : List UInt8)
    (sortOff count baseId : Nat) : Prop :=
  ∀ i < count, RawOneSortOkMode mode (sortRecAt bs (sortOff + 16 * i)) (baseId + i)

/-- Mode-parameterized `SymRec` kind/arity validity (`FUN`, 0-ary `VAR`, plus `CTOR`/`SEL` under
`ALLOW_DT_QUANT`). -/
@[expose] def RawSymKindOkMode (mode : BitVec 64) (kindArity : BitVec 32) : Prop :=
  let kind := kindArity &&& 0xFF#32
  let arity := kindArity >>> 8
  kind = 0#32 ∨
  (kind = 1#32 ∧ arity = 0#32) ∨
  ((kind = 2#32 ∨ kind = 3#32) ∧ modeAllowDtQuant mode = true)

/-- Mode-parameterized single-symbol validity. -/
@[expose] def RawOneSymOkMode (mode : BitVec 64) (bs : List UInt8)
    (poolWordOff nPool sortBound globalId : Nat) (yr : CpcSymRec) : Prop :=
  let arity := (yr.kind_arity >>> 8).toNat
  yr.self_id.toNat = globalId ∧
  RawSymKindOkMode mode yr.kind_arity ∧
  yr.ret_sort.toNat < sortBound ∧
  yr.arg_pool_off.toNat + arity ≤ nPool ∧
  RawPoolLt bs (poolWordOff + yr.arg_pool_off.toNat) arity sortBound

/-- Mode-parameterized symbol table validity. -/
@[expose] def RawSymTableOkMode (mode : BitVec 64) (bs : List UInt8)
    (symOff count baseId sortBound poolWordOff nPool : Nat) : Prop :=
  ∀ i < count,
    RawOneSymOkMode mode bs poolWordOff nPool sortBound (baseId + i)
      (symRecAt bs (symOff + 16 * i))

/-- Extract the flat `PROB.DT` `Array UInt32` directly from `in0` bytes. -/
@[expose] def rawDtWords (in0 : List UInt8) (dtWordOff nDt : Nat) : Array UInt32 :=
  Array.ofFn (n := nDt) fun i => UInt32.ofNat (u32AtBytes in0 (dtWordOff + i.val))

/-- Structural framing of `PROB.DT` established by `cpc_dt_decl_count`: `decodeDtTable?` succeeds
with `nDecls ≤ 64` declarations, each having `≥ 1` constructor. -/
@[expose] def RawDtFramed (in0 : List UInt8) (dtWordOff nDt nDecls : Nat) : Prop :=
  ∃ dts : Array DtDeclWire,
    decodeDtTable? (rawDtWords in0 dtWordOff nDt) = some dts ∧
    dts.size = nDecls ∧
    nDecls ≤ 64 ∧
    ∀ dw ∈ dts.toList, 0 < dw.ctors.size

/-- Index of the first `PROB.DT` declaration whose sort is `.dt wantDtId` (or `CPC_BAD_NAT`). -/
@[expose] noncomputable def rawDtFindDeclIdx (in0 : List UInt8) (dtWordOff nDt wantDtId : Nat) :
    BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  match decodeDtTable? (rawDtWords in0 dtWordOff nDt) with
  | none => 0xFFFFFFFFFFFFFFFF#64
  | some dts =>
    let rec go (i : Nat) : List DtDeclWire → BitVec 64
      | [] => 0xFFFFFFFFFFFFFFFF#64
      | dw :: rest =>
        if dw.sortId.toNat < ph.nSorts.toNat then
          let sp := rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat
          if (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = wantDtId then
            BitVec.ofNat 64 i
          else
            go (i + 1) rest
        else
          go (i + 1) rest
    go 0 dts.toList

/-- Total occurrences of `wantSym` across all `ctorSym` and `selSym` entries in `PROB.DT`. -/
@[expose] def rawDtSymUses (in0 : List UInt8) (dtWordOff nDt wantSym : Nat) : Nat :=
  match decodeDtTable? (rawDtWords in0 dtWordOff nDt) with
  | none => 0
  | some dts =>
    (dts.toList.flatMap fun dw =>
      dw.ctors.toList.flatMap fun cw =>
        cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count wantSym

/-- One constructor's symbol/selector typing & uniqueness check (`cpc_dt_check_ctor == 1`). -/
@[expose] noncomputable def RawDtCtorOk (in0 : List UInt8) (dtWordOff nDt dtId : Nat)
    (cw : DtCtorWire) : Prop :=
  let ph := (probHdrAt in0).toWire
  let dtSp : BitVec 64 := (9#64 <<< 32) ||| BitVec.ofNat 64 dtId
  cw.ctorSym.toNat < ph.nSyms.toNat ∧
  rawDtSymUses in0 dtWordOff nDt cw.ctorSym.toNat = 1 ∧
  let cyr := symRecAt in0 (64 + 16 * (ph.nSorts.toNat + cw.ctorSym.toNat))
  (cyr.kind_arity &&& 0xFF#32) = 2#32 ∧
  (cyr.kind_arity >>> 8).toNat = cw.selSyms.size ∧
  rawSortPack in0 in0 ph.nSorts.toNat cyr.ret_sort.toNat = dtSp ∧
  ∀ j (hj : j < cw.selSyms.size),
    let selSym := (cw.selSyms[j]'hj).toNat
    selSym < ph.nSyms.toNat ∧
    rawDtSymUses in0 dtWordOff nDt selSym = 1 ∧
    let syr := symRecAt in0 (64 + 16 * (ph.nSorts.toNat + selSym))
    (syr.kind_arity &&& 0xFF#32) = 3#32 ∧
    (syr.kind_arity >>> 8).toNat = 1 ∧
    rawSortPack in0 in0 ph.nSorts.toNat
      (u32AtBytes in0 (ph.layout.poolOff / 4 + syr.arg_pool_off.toNat)) = dtSp ∧
    RawSortMatchExact in0 in0 ph.nSorts.toNat syr.ret_sort.toNat
      (u32AtBytes in0 (ph.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j))

/-- Unwrap `CPC_SORT_ARRAY` (`(sp >>> 32) = 4#64`) element sort chain (`sr.b < sid`) in
`PROB.SORT`, failing closed (`none`) if `sr.b ≥ sid`. -/
@[expose] noncomputable def rawUnwrapArraySort (in0 : List UInt8) (nSorts sid : Nat) :
    Option Nat :=
  if (rawSortPack in0 in0 nSorts sid >>> 32) = 4#64 then
    let b := (sortRecAt in0 (64 + 16 * sid)).b.toNat
    if _hb : b < sid then
      rawUnwrapArraySort in0 nSorts b
    else
      none
  else
    some sid
termination_by sid

/-- Constructor inhabitation under bitmask `inhabMask` (`cpc_dt_ctor_inhab == 1`). -/
@[expose] noncomputable def RawDtCtorInhab (in0 : List UInt8) (dtWordOff nDt ctorSym : Nat)
    (inhabMask : BitVec 64) : Prop :=
  let ph := (probHdrAt in0).toWire
  let cyr := symRecAt in0 (64 + 16 * (ph.nSorts.toNat + ctorSym))
  let arity := (cyr.kind_arity >>> 8).toNat
  ∀ j < arity,
    let argSid := u32AtBytes in0 (ph.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j)
    ∃ leafSid : Nat,
      rawUnwrapArraySort in0 ph.nSorts.toNat argSid = some leafSid ∧
      let sp := rawSortPack in0 in0 ph.nSorts.toNat leafSid
      ((sp >>> 32) = 9#64 →
        let idx := rawDtFindDeclIdx in0 dtWordOff nDt (BitVec.setWidth 32 sp).toNat
        idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64)

/-- Full SMT-LIB 2.6 §4.2.3 `PROB.DT` well-foundedness invariant established by
`cpc_validate_dt == 1`. -/
@[expose] noncomputable def RawDtTableOk (in0 : List UInt8) : Prop :=
  let ph := (probHdrAt in0).toWire
  let dtWordOff := ph.layout.dtOff / 4
  let nDt := ph.nDt.toNat
  ∃ dts : Array DtDeclWire,
    decodeDtTable? (rawDtWords in0 dtWordOff nDt) = some dts ∧
    dts.size ≤ 64 ∧
    (∀ s < ph.nSorts.toNat,
      let sp := rawSortPack in0 in0 ph.nSorts.toNat s
      (sp >>> 32) = 9#64 →
        rawDtFindDeclIdx in0 dtWordOff nDt (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64) ∧
    (∀ i (hi : i < dts.size),
      let dw := dts[i]'hi
      0 < dw.ctors.size ∧
      dw.sortId.toNat < ph.nSorts.toNat ∧
      let sp := rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat
      (sp >>> 32) = 9#64 ∧
      let dtId := (BitVec.setWidth 32 sp).toNat
      rawDtFindDeclIdx in0 dtWordOff nDt dtId = BitVec.ofNat 64 i ∧
      ∀ cw ∈ dw.ctors.toList, RawDtCtorOk in0 dtWordOff nDt dtId cw) ∧
    (∃ masks : Nat → BitVec 64,
      masks 0 = 0#64 ∧
      (∀ r < dts.size, ∀ i (hi : i < dts.size),
        ((masks (r + 1) >>> i) &&& 1#64) = 1#64 →
          ((masks r >>> i) &&& 1#64) = 1#64 ∨
          ∃ cw ∈ (dts[i]'hi).ctors.toList,
            RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r)) ∧
      (∀ i < dts.size, ((masks dts.size >>> i) &&& 1#64) = 1#64))

/-- Canonical `realLit` payload validity established by `cpc_check_real_lit == 1`. -/
@[expose] def RawRealLitOk (litBs : List UInt8) (litOff nLit : Nat)
    (a0 a1 : BitVec 32) : Prop :=
  a0.toNat + a1.toNat ≤ nLit ∧
  (a1 = 0#32 ∨
    (3 ≤ a1.toNat ∧
      let hdr := u64AtByteOff litBs litOff a0.toNat
      let np := (hdr >>> 1).toNat
      let nq := a1.toNat - 1 - np
      1 ≤ np ∧ np < a1.toNat - 1 ∧
      u64AtByteOff litBs litOff (a0.toNat + np) ≠ 0#64 ∧
      u64AtByteOff litBs litOff (a0.toNat + a1.toNat - 1) ≠ 0#64 ∧
      let pLimbs := (List.range np).map fun k =>
        UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + 1 + k))
      let qLimbs := (List.range nq).map fun k =>
        UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + 1 + np + k))
      Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1))

/-- `Real` operator typing established by `cpc_check_op_real == 1`. -/
@[expose] def RawOpRealOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (declSp : BitVec 64) : Prop :=
  let sp (c : Nat) := rawNodeSpack in0 cert c
  let rSp : BitVec 64 := 0x0000000200000000#64
  let iSp : BitVec 64 := 0x0000000100000000#64
  let bSp : BitVec 64 := 0#64
  (op = 0x0030#32 ∧ ∃ c0, children = [c0] ∧ declSp = rSp ∧ sp c0 = iSp) ∨
  (op = 0x0031#32 ∧ ∃ c0, children = [c0] ∧ declSp = iSp ∧ sp c0 = rSp) ∨
  (op = 0x0032#32 ∧ ∃ c0, children = [c0] ∧ declSp = bSp ∧ sp c0 = rSp) ∨
  ((op = 0x0033#32 ∨ op = 0x0034#32 ∨ op = 0x0093#32) ∧
    ∃ c0, children = [c0] ∧ declSp = rSp ∧ sp c0 = rSp) ∨
  ((op = 0x0035#32 ∨ op = 0x0037#32) ∧
    2 ≤ children.length ∧ declSp = rSp ∧ ∀ c ∈ children, sp c = rSp) ∨
  ((op = 0x0036#32 ∨ op = 0x0038#32 ∨ op = 0x0039#32) ∧
    ∃ c0 c1, children = [c0, c1] ∧ declSp = rSp ∧ sp c0 = rSp ∧ sp c1 = rSp) ∨
  (0x003A ≤ op.toNat ∧ op.toNat ≤ 0x003D ∧
    ∃ c0 c1, children = [c0, c1] ∧ declSp = bSp ∧ sp c0 = rSp ∧ sp c1 = rSp)

/-- Predicate established by `cpc_is_var_sym_node == 1`. -/
@[expose] def RawIsVarSymNode (in0 cert : List UInt8) (nid : Nat) : Prop :=
  let nr := rawNodeRec in0 cert nid
  nr.op_ar = 0x00050000#32 ∧ nr.a1 = 0#32 ∧
  ((rawSymRec in0 cert nr.a0.toNat).kind_arity &&& 0xFF#32) = 1#32

/-- Datatype tester/updater and quantifier binder typing established by
`cpc_check_node_dt_quant == 1`. -/
@[expose] def RawNodeDtQuantOk (isCert : Bool) (in0 cert : List UInt8) (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let nr := rawNodeRec in0 cert selfId
  let op := nr.op_ar &&& 0xFFFF#32
  let ar := nr.op_ar >>> 16
  let declSp := rawSortPack in0 cert ph.nSorts.toNat nr.sort_id.toNat
  let symBound := rawSymBound isCert in0 cert
  let (poolBs, poolOff, nPool, _, _) := rawLocalPoolLit isCert in0 cert
  (op = 0x00A3#32 ∧ ar = 2#32 ∧ declSp = 0#64 ∧ nr.a0.toNat < symBound ∧ nr.a1.toNat < selfId ∧
    let yr := rawSymRec in0 cert nr.a0.toNat
    (yr.kind_arity &&& 0xFF#32) = 2#32 ∧
    let retSp := rawSortPack in0 cert ph.nSorts.toNat yr.ret_sort.toNat
    (retSp >>> 32) = 9#64 ∧ rawNodeSpack in0 cert nr.a1.toNat = retSp) ∨
  (op = 0x00A4#32 ∧ ar = 3#32 ∧ nr.a1 = 3#32 ∧ nr.a0.toNat + 3 ≤ nPool ∧
    let selSym := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat)
    let scrut := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1)
    let newVal := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 2)
    selSym < symBound ∧ scrut < selfId ∧ newVal < selfId ∧
    let yr := rawSymRec in0 cert selSym
    let (symPoolBs, symPoolOff) := rawSymPoolSlice in0 cert selSym
    (yr.kind_arity &&& 0xFF#32) = 3#32 ∧ (yr.kind_arity >>> 8) = 1#32 ∧
    let scrutSp := rawNodeSpack in0 cert scrut
    (scrutSp >>> 32) = 9#64 ∧ declSp = scrutSp ∧
    rawSortPack in0 cert ph.nSorts.toNat
      (u32AtBytes symPoolBs (symPoolOff / 4 + yr.arg_pool_off.toNat)) = scrutSp ∧
    RawSortMatchExact in0 cert ph.nSorts.toNat yr.ret_sort.toNat
      (rawNodeRec in0 cert newVal).sort_id.toNat) ∨
  ((op = 0x00A0#32 ∨ op = 0x00A1#32) ∧ ar = 3#32 ∧ 2 ≤ nr.a1.toNat ∧
    nr.a0.toNat + nr.a1.toNat ≤ nPool ∧ declSp = 0#64 ∧
    RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat) nr.a1.toNat selfId ∧
    (∀ j < nr.a1.toNat - 1,
      RawIsVarSymNode in0 cert (u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + j))) ∧
    rawNodeSpack in0 cert
      (u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + (nr.a1.toNat - 1))) = 0#64)

/-- Mode-parameterized symbol node validity (`S4-20` `yr.ret_sort = nr.sort_id` on `.varSym`,
plus `.ctorSym`/`.selSym` in `symApp` under `ALLOW_DT_QUANT`). -/
@[expose] def RawNodeSymOkMode (mode : BitVec 64) (isCert : Bool) (in0 cert : List UInt8)
    (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let nr := rawNodeRec in0 cert selfId
  let op := nr.op_ar &&& 0xFFFF#32
  let ar := nr.op_ar >>> 16
  let symBound := rawSymBound isCert in0 cert
  let (poolBs, poolOff, nPool, _, _) := rawLocalPoolLit isCert in0 cert
  (ar = 5#32 ∧ op = 0x0000#32 ∧ nr.a1 = 0#32 ∧ nr.a0.toNat < symBound ∧
    let yr := rawSymRec in0 cert nr.a0.toNat
    (yr.kind_arity >>> 8) = 0#32 ∧
    ((yr.kind_arity &&& 0xFF#32) = 1#32 → yr.ret_sort = nr.sort_id) ∧
    RawSortMatchMode mode in0 cert ph.nSorts.toNat yr.ret_sort.toNat nr.sort_id.toNat) ∨
  (ar ≠ 5#32 ∧ op = 0x0001#32 ∧ 2 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
    let symId := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat)
    symId < symBound ∧
    let yr := rawSymRec in0 cert symId
    let (symPoolBs, symPoolOff) := rawSymPoolSlice in0 cert symId
    let argCnt := nr.a1.toNat - 1
    let sk := yr.kind_arity &&& 0xFF#32
    (sk = 0#32 ∨ (modeAllowDtQuant mode = true ∧ (sk = 2#32 ∨ sk = 3#32))) ∧
    (yr.kind_arity >>> 8).toNat = argCnt ∧
    RawSortMatchMode mode in0 cert ph.nSorts.toNat yr.ret_sort.toNat nr.sort_id.toNat ∧
    RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat + 1) argCnt selfId ∧
    (∀ j < argCnt,
      let cid := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j)
      let domSid := u32AtBytes symPoolBs (symPoolOff / 4 + yr.arg_pool_off.toNat + j)
      RawSortMatchMode mode in0 cert ph.nSorts.toNat (rawNodeRec in0 cert cid).sort_id.toNat
        domSid))

/-- Exact-`sort_id` array collision guard on polymorphic core operators (`EQ` `0x000D`,
`DISTINCT` `0x000E`, `ITE` `0x000F`, `PURIFY` `0x0090`). -/
@[expose] noncomputable def RawOpCoreArrGuardOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (declSp : BitVec 64) (selfSid : Nat) : Prop :=
  let sid (c : Nat) := (rawNodeRec in0 cert c).sort_id.toNat
  (op = 0x0090#32 → (declSp >>> 32) = 4#64 → ∀ c ∈ children, sid c = selfSid) ∧
  (op = 0x000F#32 → (declSp >>> 32) = 4#64 →
    ∀ c0 c1 c2, children = [c0, c1, c2] → sid c1 = selfSid ∧ sid c2 = selfSid) ∧
  ((op = 0x000D#32 ∨ op = 0x000E#32) →
    ∀ c0 rest, children = c0 :: rest →
      (rawNodeSpack in0 cert c0 >>> 32) = 4#64 → ∀ c ∈ rest, sid c = sid c0)

/-- Theory of Arrays operator typing (`ARRAY_SELECT` `0x0080`, `ARRAY_STORE` `0x0081`,
`ARRAY_CONST` `0x0082`, `ARRAY_DEQ_DIFF` `0x0094`). -/
@[expose] noncomputable def RawOpArrayOk (in0 cert : List UInt8) (children : List Nat)
    (op : BitVec 32) (selfSid : Nat) : Prop :=
  let nSorts := (probHdrAt in0).toWire.nSorts.toNat
  let sid (c : Nat) := (rawNodeRec in0 cert c).sort_id.toNat
  (op = 0x0080#32 ∧ ∃ arr idx, children = [arr, idx] ∧
    let asr := rawSortRec in0 cert nSorts (sid arr)
    asr.kind = 4#32 ∧
    RawSortMatchExact in0 cert nSorts (sid idx) asr.a.toNat ∧
    RawSortMatchExact in0 cert nSorts selfSid asr.b.toNat) ∨
  (op = 0x0081#32 ∧ ∃ arr idx val, children = [arr, idx, val] ∧
    let asr := rawSortRec in0 cert nSorts (sid arr)
    selfSid = sid arr ∧
    asr.kind = 4#32 ∧
    RawSortMatchExact in0 cert nSorts (sid idx) asr.a.toNat ∧
    RawSortMatchExact in0 cert nSorts (sid val) asr.b.toNat) ∨
  (op = 0x0082#32 ∧ ∃ val, children = [val] ∧
    let ssr := rawSortRec in0 cert nSorts selfSid
    ssr.kind = 4#32 ∧
    RawSortMatchExact in0 cert nSorts (sid val) ssr.b.toNat) ∨
  (op = 0x0094#32 ∧ ∃ a b, children = [a, b] ∧
    let asr := rawSortRec in0 cert nSorts (sid a)
    sid a = sid b ∧
    asr.kind = 4#32 ∧
    RawSortMatchExact in0 cert nSorts selfSid asr.a.toNat)

/-- Mode-parameterized single-node validity established by `cpc_check_one_node_mode == 1`. -/
@[expose] def RawOneNodeOkMode (mode : BitVec 64) (isCert : Bool) (in0 cert : List UInt8)
    (selfId : Nat) : Prop :=
  if mode = 0#64 then
    RawOneNodeOk isCert in0 cert selfId
  else
    let ph := (probHdrAt in0).toWire
    let nr := rawNodeRec in0 cert selfId
    let sortBound := rawSortBound isCert in0 cert
    let (poolBs, poolOff, nPool, litOff, nLit) := rawLocalPoolLit isCert in0 cert
    let op := nr.op_ar &&& 0xFFFF#32
    let ar := nr.op_ar >>> 16
    let declSp := rawSortPack in0 cert ph.nSorts.toNat nr.sort_id.toNat
    nr.sort_id.toNat < sortBound ∧
    ar.toNat ≤ 6 ∧
    (((ar = 5#32 ∨ ar = 6#32) ∧ RawNodeSymOkMode mode isCert in0 cert selfId) ∨
     (ar = 4#32 ∧
       ((op = 0x003E#32 ∧ modeAllowReal mode = true ∧ declSp = 0x0000000200000000#64 ∧
          RawRealLitOk poolBs litOff nLit nr.a0 nr.a1) ∨
        (op ≠ 0x003E#32 ∧ RawNodeLitOk poolBs litOff nLit op declSp nr.a0 nr.a1))) ∨
     (ar.toNat ≤ 3 ∧
      ((modeAllowDtQuant mode = true ∧
        (op = 0x00A3#32 ∨ op = 0x00A4#32 ∨ op = 0x00A0#32 ∨ op = 0x00A1#32) ∧
        RawNodeDtQuantOk isCert in0 cert selfId) ∨
       (¬ (op = 0x00A3#32 ∨ op = 0x00A4#32 ∨ op = 0x00A0#32 ∨ op = 0x00A1#32) ∧
        ((ar = 0#32 ∧ nr.a0 = 0#32 ∧ nr.a1 = 0#32) ∨
         (ar = 1#32 ∧ nr.a0.toNat < selfId ∧ nr.a1 = 0#32) ∨
         (ar = 2#32 ∧ nr.a0.toNat < selfId ∧ nr.a1.toNat < selfId) ∨
         (ar = 3#32 ∧ 3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
           RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat) nr.a1.toNat selfId)) ∧
        let children := rawOpChildren poolBs (poolOff / 4) nr
        if modeAllowSubExt mode then
          ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧
             RawOpCoreOk in0 cert children op declSp ∧
             RawOpCoreArrGuardOk in0 cert children op declSp nr.sort_id.toNat ∨
           ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
             RawOpIntOk in0 cert children op declSp ∨
           (((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
             modeAllowReal mode = true ∧ RawOpRealOk in0 cert children op declSp) ∨
           ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
             RawOpBvIdxOk in0 cert children op declSp ∨
           (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
             ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
             RawOpBvSimpleOk in0 cert children op declSp ∨
           ((0x0080 ≤ op.toNat ∧ op.toNat ≤ 0x0082) ∨ op = 0x0094#32) ∧
             RawOpArrayOk in0 cert children op nr.sort_id.toNat)
        else
          ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧ RawOpCoreOk in0 cert children op declSp ∨
           ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
             RawOpIntOk in0 cert children op declSp ∨
           (((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
             modeAllowReal mode = true ∧ RawOpRealOk in0 cert children op declSp) ∨
           ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
             RawOpBvIdxOk in0 cert children op declSp ∨
           (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
             ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
             RawOpBvSimpleOk in0 cert children op declSp)))))

/-- Table-wide mode-parameterized node validity. -/
@[expose] def RawNodePrefixOkMode (mode : BitVec 64) (isCert : Bool)
    (in0 cert : List UInt8) (k : Nat) : Prop :=
  let baseId := if isCert then (probHdrAt in0).toWire.nNodes.toNat else 0
  ∀ i < k, RawOneNodeOkMode mode isCert in0 cert (baseId + i)

/-- Full mode-parameterized `PROB` byte-level invariant established by
`cpc_validate_prob_mode == 1`. -/
@[expose] noncomputable def RawProbValidMode (mode : BitVec 64) (in0 : List UInt8) : Prop :=
  if mode = 0#64 then
    RawProbValid in0
  else
    let ph := (probHdrAt in0).toWire
    let lay := ph.layout
    RawProbFramedMode mode in0 ∧
    RawSortTableOkMode mode in0 lay.sortOff ph.nSorts.toNat 0 ∧
    RawSymTableOkMode mode in0 lay.symOff ph.nSyms.toNat 0 ph.nSorts.toNat
      (lay.poolOff / 4) ph.nPool.toNat ∧
    (modeAllowDtQuant mode = true → RawDtTableOk in0) ∧
    RawNodePrefixOkMode mode false in0 [] ph.nNodes.toNat ∧
    RawBoolIdsOk in0 (lay.assertOff / 4) ph.nAsserts.toNat ph.nNodes.toNat ∧
    RawBoolIdsOk in0 (lay.lemmaOff / 4) ph.nLemmas.toNat ph.nNodes.toNat

/-- Full mode-parameterized `PROB + CERT` table-level invariant established by
`cpc_validate_cert_mode == 1`. -/
@[expose] noncomputable def RawCertTablesValidMode (mode : BitVec 64)
    (in0 cert : List UInt8) : Prop :=
  if mode = 0#64 then
    RawCertTablesValid in0 cert
  else
    let ph := (probHdrAt in0).toWire
    let ch := (certHdrAt cert).toWire
    let clay := ch.layout
    let totSorts := ph.nSorts.toNat + ch.nSortsX.toNat
    RawProbValidMode mode in0 ∧
    RawCertFramed cert ∧
    totSorts < noneId.toNat ∧
    ph.nSyms.toNat + ch.nSymsX.toNat < noneId.toNat ∧
    ph.nNodes.toNat + ch.nNodesX.toNat < noneId.toNat ∧
    RawSortTableOkMode mode cert clay.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
    RawSymTableOkMode mode cert clay.symXOff ch.nSymsX.toNat ph.nSyms.toNat totSorts
      (clay.poolXOff / 4) ch.nPoolX.toNat ∧
    RawNodePrefixOkMode mode true in0 cert ch.nNodesX.toNat

/-! ## 2. Per-Function FrameCalc Specifications (24 Functions in `cpc_validate_ext_fns`) -/

@[expose] def cpcGcd64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m

@[expose] def cpcProbDtOffSpec : Spec [i64] [i64] :=
  fun (in0Ptr, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in0 : List UInt8) (R : Mem 64 → Prop),
      RawProbFramedMode mode in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      Q (BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff, ()) m

@[expose] def cpcProbHdrOkModeSpec : Spec [i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, mode, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramedMode mode in0) →
        Q (r, ()) m

@[expose] def cpcCheckOneSortModeSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (sortBase, idx, baseId, mode, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (sortOff : Nat) (R : Mem 64 → Prop),
      sortBase = base + BitVec.ofNat 64 sortOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      sortOff + 16 * idx.toNat + 16 ≤ bs.length ∧
      baseId.toNat + idx.toNat < 2 ^ 32 ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneSortOkMode mode (sortRecAt bs (sortOff + 16 * idx.toNat))
          (baseId.toNat + idx.toNat)) →
        Q (r, ()) m

@[expose] def cpcCheckSortTableModeSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (sortBase, count, baseId, mode, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (sortOff : Nat) (R : Mem 64 → Prop),
      sortBase = base + BitVec.ofNat 64 sortOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      sortOff + 16 * count.toNat ≤ bs.length ∧
      baseId.toNat + count.toNat < noneId.toNat ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawSortTableOkMode mode bs sortOff count.toNat baseId.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckSymKindModeSpec : Spec [i32, i64] [i64] :=
  fun (kindArity, mode, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawSymKindOkMode mode kindArity) →
      Q (r, ()) m

@[expose] def cpcCheckSymTableModeSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, mode, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW ≠ 0#32
      RawDagFramedMode mode isCert in0Ptr in0 certPtr cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          let ph := (probHdrAt in0).toWire
          if isCert then
            let ch := (certHdrAt cert).toWire
            RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
              (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat
          else
            RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
              ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat) →
        Q (r, ()) m

@[expose] def cpcDtDeclCountSpec : Spec [i64, i32] [i64] :=
  fun (dtBase, nDt, ()) m Q _ =>
    ∃ (in0Ptr : BitVec 64) (in0 : List UInt8) (dtWordOff : Nat) (R : Mem 64 → Prop),
      dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      4 * (dtWordOff + nDt.toNat) ≤ in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 → RawDtFramed in0 dtWordOff nDt.toNat r.toNat) →
        Q (r, ()) m

@[expose] def cpcDtFindDeclIdxSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, dtBase, nDt, wantDtId, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in0 : List UInt8) (nDecls : Nat) (R : Mem 64 → Prop),
      let ph := (probHdrAt in0).toWire
      RawProbFramedMode mode in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      dtBase = in0Ptr + BitVec.ofNat 64 ph.layout.dtOff ∧
      nDt.toNat = ph.nDt.toNat ∧
      RawDtFramed in0 (ph.layout.dtOff / 4) nDt.toNat nDecls ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      Q (rawDtFindDeclIdx in0 (ph.layout.dtOff / 4) nDt.toNat wantDtId.toNat, ()) m

@[expose] def cpcDtSymUsesSpec : Spec [i64, i32, i32] [i64] :=
  fun (dtBase, nDt, wantSym, ()) m Q _ =>
    ∃ (in0Ptr : BitVec 64) (in0 : List UInt8) (dtWordOff nDecls : Nat) (R : Mem 64 → Prop),
      dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      4 * (dtWordOff + nDt.toNat) ≤ in0.length ∧
      RawDtFramed in0 dtWordOff nDt.toNat nDecls ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      Q (BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat), ()) m

@[expose] def cpcDtCheckCtorSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, dtBase, nDt, dtId, cpos, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in0 : List UInt8) (nDecls : Nat) (cw : DtCtorWire) (R : Mem 64 → Prop),
      let ph := (probHdrAt in0).toWire
      let dtWordOff := ph.layout.dtOff / 4
      RawProbFramedMode mode in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
        ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      dtBase = in0Ptr + BitVec.ofNat 64 ph.layout.dtOff ∧
      nDt.toNat = ph.nDt.toNat ∧
      RawDtFramed in0 dtWordOff nDt.toNat nDecls ∧
      cpos.toNat + 2 + cw.selSyms.size ≤ nDt.toNat ∧
      u32AtBytes in0 (dtWordOff + cpos.toNat) = cw.ctorSym.toNat ∧
      u32AtBytes in0 (dtWordOff + cpos.toNat + 1) = cw.selSyms.size ∧
      (∀ j (hj : j < cw.selSyms.size),
        u32AtBytes in0 (dtWordOff + cpos.toNat + 2 + j) = (cw.selSyms[j]'hj).toNat) ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawDtCtorOk in0 dtWordOff nDt.toNat dtId.toNat cw) →
        Q (r, ()) m

@[expose] def cpcDtCtorInhabSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, dtBase, nDt, ctorSym, inhabMask, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in0 : List UInt8) (nDecls : Nat) (R : Mem 64 → Prop),
      let ph := (probHdrAt in0).toWire
      let dtWordOff := ph.layout.dtOff / 4
      RawProbFramedMode mode in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
        ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      dtBase = in0Ptr + BitVec.ofNat 64 ph.layout.dtOff ∧
      nDt.toNat = ph.nDt.toNat ∧
      RawDtFramed in0 dtWordOff nDt.toNat nDecls ∧
      ctorSym.toNat < ph.nSyms.toNat ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawDtCtorInhab in0 dtWordOff nDt.toNat ctorSym.toNat inhabMask) →
        Q (r, ()) m

@[expose] def cpcValidateDtSpec : Spec [i64] [i64] :=
  fun (in0Ptr, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in0 : List UInt8) (R : Mem 64 → Prop),
      let ph := (probHdrAt in0).toWire
      RawProbFramedMode mode in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      RawSortTableOkMode mode in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
      RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
        ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawDtTableOk in0) →
        Q (r, ()) m

@[expose] def cpcCheckRealLitSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (litBase, nLit, a0, a1, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (litOff : Nat) (R : Mem 64 → Prop),
      litBase = base + BitVec.ofNat 64 litOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      litOff + 8 * nLit.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawRealLitOk bs litOff nLit.toNat a0 a1) →
        Q (r, ()) m

/-- Mode-parameterized node validation context mirroring `RawNodeCtxUpTo`. -/
@[expose] def RawNodeCtxUpToMode (mode : BitVec 64) (isCert : Bool) (in0Ptr : BitVec 64)
    (in0 : List UInt8) (certPtr : BitVec 64) (cert : List UInt8) (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let ch := (certHdrAt cert).toWire
  if mode = 0#64 then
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
  else
    RawDagFramedMode mode isCert in0Ptr in0 certPtr cert ∧
    RawSortTableOkMode mode in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
    RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0 ph.nSorts.toNat
      (ph.layout.poolOff / 4) ph.nPool.toNat ∧
    (if isCert then
      ph.nNodes.toNat ≤ selfId ∧
      selfId < ph.nNodes.toNat + ch.nNodesX.toNat ∧
      RawNodePrefixOkMode mode false in0 [] ph.nNodes.toNat ∧
      RawSortTableOkMode mode cert ch.layout.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
      RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
        (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat ∧
      RawNodePrefixOkMode mode true in0 cert (selfId - ph.nNodes.toNat)
    else
      selfId < ph.nNodes.toNat ∧
      RawNodePrefixOkMode mode false in0 [] selfId)

@[expose] def cpcCheckOpRealSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpRealOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcIsVarSymNodeSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (mode : BitVec 64) (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramedMode mode isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      ((rawNodeRec in0 cert nid.toNat).op_ar = 0x00050000#32 →
        (rawNodeRec in0 cert nid.toNat).a0.toNat < rawSymBound isCert in0 cert) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawIsVarSymNode in0 cert nid.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckNodeDtQuantSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let ph := (probHdrAt in0).toWire
      RawDagFramedMode mode isCert in0Ptr in0 certPtr cert ∧
      RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
        ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      (isCert = true →
        let ch := (certHdrAt cert).toWire
        RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
          (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat) ∧
      selfId.toNat < rawNodeBound isCert in0 cert ∧
      (rawNodeRec in0 cert selfId.toNat).sort_id.toNat < rawSortBound isCert in0 cert ∧
      (∀ k < selfId.toNat,
        (rawNodeRec in0 cert k).sort_id.toNat < rawSortBound isCert in0 cert ∧
        ((rawNodeRec in0 cert k).op_ar = 0x00050000#32 →
          (rawNodeRec in0 cert k).a0.toNat < rawSymBound isCert in0 cert)) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodeDtQuantOk isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckNodeSymModeSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, mode, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let ph := (probHdrAt in0).toWire
      RawDagFramedMode mode isCert in0Ptr in0 certPtr cert ∧
      RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
        ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      (isCert = true →
        let ch := (certHdrAt cert).toWire
        RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
          (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat) ∧
      selfId.toNat < rawNodeBound isCert in0 cert ∧
      (rawNodeRec in0 cert selfId.toNat).sort_id.toNat < rawSortBound isCert in0 cert ∧
      (∀ k < selfId.toNat, (rawNodeRec in0 cert k).sort_id.toNat < rawSortBound isCert in0 cert) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodeSymOkMode mode isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckOneNodeModeSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, mode, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneNodeOkMode mode isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckNodeTableModeSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, count, mode, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      mode ≠ 0#64 ∧
      RawDagFramedMode mode isCert in0Ptr in0 certPtr cert ∧
      RawSortTableOkMode mode in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
      RawSymTableOkMode mode in0 ph.layout.symOff ph.nSyms.toNat 0
        ph.nSorts.toNat (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      (if isCert then
        count.toNat = ch.nNodesX.toNat ∧
        RawNodePrefixOkMode mode false in0 [] ph.nNodes.toNat ∧
        RawSortTableOkMode mode cert ch.layout.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
        RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
          (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat
      else
        count.toNat = ph.nNodes.toNat) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodePrefixOkMode mode isCert in0 cert count.toNat) →
        Q (r, ()) m

/-- Shared mode-parameterized `PROB` validator contract (`cpc_validate_prob_mode`):
connects `r = 1#64` to `Wire.splitIn0`, `validateProbTablesMode? (ModeWf mode)`, and
`Wire.DtDeclsWf p` (when `ALLOW_DT_QUANT` is enabled). -/
@[expose] def cpcValidateProbModeSpec : Spec [i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, mode, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ R) m' →
        (r = 1#64 →
          in0Ptr.toNat + in0.length < 2 ^ 64 ∧
          RawProbValidMode mode in0 ∧
          ∃ (p : Prob) (rom : List UInt8),
            splitIn0 in0 = some (p, rom) ∧
            (modeRequireNoRom mode = true → rom = []) ∧
            (modeAllowDtQuant mode = true → Wire.DtDeclsWf p) ∧
            (validateProbTablesMode? (ModeWf mode) p).isSome = true) →
        Q (r, ()) m'

@[expose] def cpcValidateCertCoreModeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, mode, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      RawProbValidMode mode in0 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m' →
        (r = 1#64 →
          certPtr.toNat + cert.length < 2 ^ 64 ∧
          RawCertTablesValidMode mode in0 cert) →
        Q (r, ()) m'

/-- Shared mode-parameterized `PROB ‖ CERT` validator contract (`cpc_validate_cert_mode`). -/
@[expose] def cpcValidateCertModeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, mode, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m' →
        (r = 1#64 →
          in0Ptr.toNat + in0.length < 2 ^ 64 ∧
          certPtr.toNat + cert.length < 2 ^ 64 ∧
          RawCertTablesValidMode mode in0 cert ∧
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            (modeRequireNoRom mode = true → rom = []) ∧
            (modeAllowDtQuant mode = true → Wire.DtDeclsWf p) ∧
            (validateProbTablesMode? (ModeWf mode) p).isSome = true) →
        Q (r, ()) m'

/-- Unified 6-argument `buf2Work` Pass-1 validator for Sundance (`CPC_MODE_SUNDANCE = 7#64`):
validates `PROB` (with `Real`, `PROB.DT` `DtDeclsWf`, `Quant`) + `CERT` tables, carves `CpcWork`,
and validates `CERT.STEP` control/scope discipline. -/
@[expose] def cpcValidateDagSundanceSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m') →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            Wire.DtDeclsWf p ∧
            (validateProbTablesMode? .fullDtQuant p).isSome = true ∧
            RawCertTablesValidMode 7#64 in0 cert ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

/-- 24-row specification suffix aligned 1-to-1 with `cpc_validate_ext_fns`. -/
@[expose] def extSuffixSpecs : List SpecEntry :=
  [ ⟨"cpc_gcd64", [i64, i64], [i64], cpcGcd64Spec, true⟩
  , ⟨"cpc_prob_dt_off", [i64], [i64], cpcProbDtOffSpec, true⟩
  , ⟨"cpc_prob_hdr_ok_mode", [i64, i64, i64], [i64], cpcProbHdrOkModeSpec, true⟩
  , ⟨"cpc_check_one_sort_mode", [i64, i32, i32, i64], [i64], cpcCheckOneSortModeSpec, true⟩
  , ⟨"cpc_check_sort_table_mode", [i64, i32, i32, i64], [i64], cpcCheckSortTableModeSpec, true⟩
  , ⟨"cpc_check_sym_kind_mode", [i32, i64], [i64], cpcCheckSymKindModeSpec, true⟩
  , ⟨"cpc_check_sym_table_mode", [i64, i64, i32, i64], [i64], cpcCheckSymTableModeSpec, true⟩
  , ⟨"cpc_dt_decl_count", [i64, i32], [i64], cpcDtDeclCountSpec, true⟩
  , ⟨"cpc_dt_find_decl_idx", [i64, i64, i32, i32], [i64], cpcDtFindDeclIdxSpec, true⟩
  , ⟨"cpc_dt_sym_uses", [i64, i32, i32], [i64], cpcDtSymUsesSpec, true⟩
  , ⟨"cpc_dt_check_ctor", [i64, i64, i32, i32, i64], [i64], cpcDtCheckCtorSpec, true⟩
  , ⟨"cpc_dt_ctor_inhab", [i64, i64, i32, i32, i64], [i64], cpcDtCtorInhabSpec, true⟩
  , ⟨"cpc_validate_dt", [i64], [i64], cpcValidateDtSpec, true⟩
  , ⟨"cpc_check_real_lit", [i64, i32, i32, i32], [i64], cpcCheckRealLitSpec, true⟩
  , ⟨"cpc_check_op_real", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpRealSpec, true⟩
  , ⟨"cpc_is_var_sym_node", [i64, i64, i32], [i64], cpcIsVarSymNodeSpec, true⟩
  , ⟨"cpc_check_node_dt_quant", [i64, i64, i32, i32], [i64], cpcCheckNodeDtQuantSpec, true⟩
  , ⟨"cpc_check_node_sym_mode", [i64, i64, i32, i32, i64], [i64], cpcCheckNodeSymModeSpec, true⟩
  , ⟨"cpc_check_one_node_mode", [i64, i64, i32, i32, i64], [i64], cpcCheckOneNodeModeSpec, true⟩
  , ⟨"cpc_check_node_table_mode", [i64, i64, i32, i32, i64], [i64], cpcCheckNodeTableModeSpec, true⟩
  , ⟨"cpc_validate_prob_mode", [i64, i64, i64], [i64], cpcValidateProbModeSpec, true⟩
  , ⟨"cpc_validate_cert_core_mode", [i64, i64, i64, i64, i64], [i64],
      cpcValidateCertCoreModeSpec, true⟩
  , ⟨"cpc_validate_cert_mode", [i64, i64, i64, i64, i64], [i64], cpcValidateCertModeSpec, true⟩
  , ⟨"cpc_validate_dag_sundance", [i64, i64, i64, i64, i64, i64], [i64],
      cpcValidateDagSundanceSpec, true⟩
  ]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
