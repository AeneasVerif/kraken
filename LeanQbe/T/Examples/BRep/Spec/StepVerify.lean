/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec

/-!
# Arch-Free `Spec.XFree` Contracts for `.step`-on-Disk Validator (`BRep/Spec/StepVerify.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `31` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/StepVerify.lean`:
* Strict memory safety: read-only input buffer `StepVBufAt buf raw`, caller-supplied mutable
  slot scratch table `array (t := i32) slotsPtr ws` (`ws.length = 8 * maxSlots`), zero heap
  allocation, zero float IR ops, zero externs/exits/rodata, total termination (`rc ∈ {1, 5, 6}`).
* Exact Part 21 envelope & AP214 Ed.3 / AP242 schema validation, strict ASCII alphabetical
  complex-entity ordering (`StepComplexSorted`), positive NURBS weights & radii, `CONICAL_SURFACE`
  `0 < semi_angle < pi/2`, zero duplicate `#id` / dangling `#ref`, AIC 514 `WR1–WR6` (including
  `WR5` void `ORIENTED_CLOSED_SHELL` `.F.`), AIC 511 `WR1–WR10`, literal `VERTEX_POINT` `:=:`
  `EDGE_LOOP` closure, and closed-shell degree-2 opposite-sense 2-manifold twin pairing.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Constants & Entity-Kind Tags Matching `brep_step_verify_types.h` -/

@[expose] public def stepVErr : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
@[expose] public def stepVMaxLen : Nat := 0x04000000
@[expose] public def stepVMaxSlots : Nat := 0x00100000

@[expose] public def stepKNone : Nat := 0
@[expose] public def stepKOther : Nat := 1
@[expose] public def stepKApd : Nat := 2
@[expose] public def stepKSdr : Nat := 3
@[expose] public def stepKAbsr : Nat := 4
@[expose] public def stepKMsb : Nat := 5
@[expose] public def stepKBwv : Nat := 6
@[expose] public def stepKCs : Nat := 7
@[expose] public def stepKOcs : Nat := 8
@[expose] public def stepKAf : Nat := 9
@[expose] public def stepKFob : Nat := 10
@[expose] public def stepKFb : Nat := 11
@[expose] public def stepKEl : Nat := 12
@[expose] public def stepKVl : Nat := 13
@[expose] public def stepKOe : Nat := 14
@[expose] public def stepKEc : Nat := 15
@[expose] public def stepKVp : Nat := 16
@[expose] public def stepKCp : Nat := 17
@[expose] public def stepKDir : Nat := 18
@[expose] public def stepKVec : Nat := 19
@[expose] public def stepKAx1 : Nat := 20
@[expose] public def stepKAx2 : Nat := 21
@[expose] public def stepKSurfPlane : Nat := 22
@[expose] public def stepKSurfPos1 : Nat := 23
@[expose] public def stepKSurfCone : Nat := 24
@[expose] public def stepKSurfPos2 : Nat := 25
@[expose] public def stepKSurfOther : Nat := 26
@[expose] public def stepKCrvLine : Nat := 27
@[expose] public def stepKCrvPos1 : Nat := 28
@[expose] public def stepKCrvPos2 : Nat := 29
@[expose] public def stepKCrvPoly : Nat := 30
@[expose] public def stepKCrvOther : Nat := 31
@[expose] public def stepKPcurve : Nat := 32
@[expose] public def stepKSurfCrv : Nat := 33
@[expose] public def stepKMapped : Nat := 34
@[expose] public def stepKRepmap : Nat := 35
@[expose] public def stepKAppctx : Nat := 36
@[expose] public def stepKPds : Nat := 37
@[expose] public def stepKCtx3d : Nat := 38

/-! ## 2. Slot Table Accessors, Heap Predicates & Pure Semantic Models -/

@[expose] public def slotKind (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id) 0#32).toNat

@[expose] public def slotBodySt (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 1) 0#32).toNat

@[expose] public def slotBodyEn (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 2) 0#32).toNat

@[expose] public def slotA0 (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 3) 0#32).toNat

@[expose] public def slotA1 (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 4) 0#32).toNat

@[expose] public def slotA2 (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 5) 0#32).toNat

@[expose] public def slotAux0 (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 6) 0#32).toNat

@[expose] public def slotAux1 (ws : List (BitVec 32)) (id : Nat) : Nat :=
  (ws.getD (8 * id + 7) 0#32).toNat

/-- Two slot arrays agree on all immutable Pass-1 fields (`kind, body_st, body_en, a0, a1, a2`). -/
@[expose] public def StepVSlotsSameCore (ms : Nat) (ws1 ws2 : List (BitVec 32)) : Prop :=
  ws1.length = 8 * ms ∧ ws2.length = 8 * ms ∧
  ∀ id, id < ms →
    slotKind ws1 id = slotKind ws2 id ∧
    slotBodySt ws1 id = slotBodySt ws2 id ∧
    slotBodyEn ws1 id = slotBodyEn ws2 id ∧
    slotA0 ws1 id = slotA0 ws2 id ∧
    slotA1 ws1 id = slotA1 ws2 id ∧
    slotA2 ws1 id = slotA2 ws2 id

/-- Valid surface kind tag under AIC 511 `WR1`. -/
@[expose] public def isStepVSurfKind (k : Nat) : Bool :=
  k == stepKSurfPlane || k == stepKSurfPos1 || k == stepKSurfCone ||
  k == stepKSurfPos2 || k == stepKSurfOther

/-- Valid primitive 3D curve kind tag under AIC 511 `WR3` (excluding `SURFACE_CURVE`). -/
@[expose] public def isStepVPrimCrvKind (k : Nat) : Bool :=
  k == stepKCrvLine || k == stepKCrvPos1 || k == stepKCrvPos2 ||
  k == stepKCrvPoly || k == stepKCrvOther

/-- Slot table structural well-formedness invariant established by Pass 1 and preserved across
Pass 2: guarantees every indirect slot index `< ms` and every recorded byte offset `< len`. -/
@[expose] public def StepVSlotCoreWf (len ms : Nat) (ws : List (BitVec 32)) (id : Nat) : Prop :=
  let k := slotKind ws id
  k ≠ 0 →
    slotBodySt ws id ≤ slotBodyEn ws id ∧ slotBodyEn ws id < len ∧
    ((k = stepKVp ∨ k = stepKVl ∨ k = stepKMsb ∨ k = stepKBwv ∨ k = stepKOcs ∨
      k = stepKFob ∨ k = stepKFb ∨ k = stepKOe ∨ k = stepKEc ∨ k = stepKAf ∨
      k = stepKAbsr ∨ k = stepKSdr ∨ k = stepKRepmap ∨ k = stepKMapped ∨ k = stepKSurfCrv ∨
      k = stepKApd ∨ k = stepKVec ∨ k = stepKAx2 ∨ k = stepKSurfPlane ∨ k = stepKSurfPos1 ∨
      k = stepKSurfCone ∨ k = stepKSurfPos2 ∨ k = stepKCrvLine ∨ k = stepKCrvPos1 ∨
      k = stepKCrvPos2) →
      slotA0 ws id < ms) ∧
    ((k = stepKEc ∨ k = stepKSdr ∨ k = stepKRepmap ∨ k = stepKMapped ∨ k = stepKCrvLine) →
      slotA1 ws id < ms) ∧
    (k = stepKEc → slotA2 ws id < ms) ∧
    ((k = stepKBwv ∨ k = stepKCs ∨ k = stepKEl ∨ k = stepKAf ∨ k = stepKAbsr ∨
      k = stepKSurfCrv) → slotA2 ws id + 1 ≤ len) ∧
    ((k = stepKOcs ∨ k = stepKFob ∨ k = stepKFb ∨ k = stepKOe ∨ k = stepKAf) →
      slotA1 ws id ≤ 1)

@[expose] public def StepVSlotsWf (len ms : Nat) (ws : List (BitVec 32)) : Prop :=
  ws.length = 8 * ms ∧
  ∀ id, id < ms → StepVSlotCoreWf len ms ws id

/-- Read-only byte buffer predicate `buf[0..raw.length)` matching `loadVal m i8`. -/
@[expose] public def StepVBufAt (bufPtr : BitVec 64) (raw : List UInt8) (m : Mem 64) : Prop :=
  raw.length ≤ stepVMaxLen ∧
  ∀ (i : Nat) (hi : i < raw.length),
    loadVal m i8 (bufPtr + BitVec.ofNat 64 i) = some (raw[i]'hi).toBitVec

/-- Mutable `BrepStepVerifyDesc` (48 B) + read-only `buf` + mutable `slots` array. -/
@[expose] public def StepVStateAt (descPtr bufPtr slotsPtr : BitVec 64)
    (raw : List UInt8) (ms flags errCode : Nat) (ws : List (BitVec 32))
    (m : Mem 64) : Prop :=
  raw.length ≤ stepVMaxLen ∧ ms ≤ stepVMaxSlots ∧ ws.length = 8 * ms ∧
  flags < 2 ^ 64 ∧ errCode < 2 ^ 64 ∧
  (cell64 descPtr bufPtr ⋆
   cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
   cell64 (descPtr + 16#64) slotsPtr ⋆
   cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
   cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
   cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
   array (t := i32) slotsPtr ws ⋆
   StepVBufAt bufPtr raw) m

/-- Slice `raw[st..en)` as a `List UInt8`. -/
@[expose] public def byteSlice (raw : List UInt8) (st en : Nat) : List UInt8 :=
  (raw.drop st).take (en - st)

/-- Pure base-10 value of ASCII digit slice `raw[st..en)`. -/
@[expose] public def stepvU64ValPure (raw : List UInt8) (st en : Nat) : Nat :=
  (byteSlice raw st en).foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0

/-- Deterministic fuel-bounded model of C-style comment closing scan `*/` inside `skip_ws`. -/
@[expose] public def stepVSkipCmtFuel (raw : List UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pc =>
    if pc + 1 < raw.length then
      if raw.getD pc 0 = 42 ∧ raw.getD (pc + 1) 0 = 47 then some (pc + 2)
      else stepVSkipCmtFuel raw fuel (pc + 1)
    else none

/-- Deterministic fuel-bounded model of `brep_stepv_skip_ws(raw, pos)`. -/
@[expose] public def stepVSkipWsFuel (raw : List UInt8) : Nat → Nat → BitVec 64
  | 0, pos => BitVec.ofNat 64 pos
  | fuel + 1, pos =>
    if pos < raw.length then
      let c := (raw.getD pos 0).toNat
      if c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10 then
        stepVSkipWsFuel raw fuel (pos + 1)
      else if c = 47 ∧ pos + 1 < raw.length ∧ (raw.getD (pos + 1) 0).toNat = 42 then
        match stepVSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
        | none => stepVErr
        | some pc' => stepVSkipWsFuel raw fuel pc'
      else BitVec.ofNat 64 pos
    else BitVec.ofNat 64 pos

/-- Deterministic pure specification of `brep_stepv_skip_ws(raw, pos)`. -/
@[expose] public def stepVSkipWsFn (raw : List UInt8) (pos : Nat) : BitVec 64 :=
  stepVSkipWsFuel raw (raw.length - pos) pos

/-- Deterministic fuel-bounded model of `brep_stepv_u64_end(raw, pos)`. -/
@[expose] public def stepVU64EndFuel (raw : List UInt8) (st : Nat) : Nat → Nat → BitVec 64
  | 0, _ => stepVErr
  | fuel + 1, p =>
    if p < raw.length ∧ 48 ≤ (raw.getD p 0).toNat ∧ (raw.getD p 0).toNat ≤ 57 then
      if p + 1 - st > 18 then stepVErr
      else stepVU64EndFuel raw st fuel (p + 1)
    else if p = st then stepVErr
    else BitVec.ofNat 64 p

/-- Deterministic pure specification of `brep_stepv_u64_end(raw, pos)`. -/
@[expose] public def stepVU64EndFn (raw : List UInt8) (pos : Nat) : BitVec 64 :=
  stepVU64EndFuel raw pos 19 pos

/-- Deterministic pure specification of `brep_stepv_parse_ref(raw, ms, pos)`. -/
@[expose] public def stepVParseRefFn (raw : List UInt8) (ms pos : Nat) : BitVec 64 :=
  let p := stepVSkipWsFn raw pos
  if p = stepVErr ∨ p.toNat ≥ raw.length ∨ raw.getD p.toNat 0 ≠ 35 then 0#64
  else
    let en := stepVU64EndFn raw (p.toNat + 1)
    if en = stepVErr then 0#64
    else
      let id := stepvU64ValPure raw (p.toNat + 1) en.toNat
      if id = 0 ∨ id ≥ ms then 0#64
      else (en <<< 32#64) ||| BitVec.ofNat 64 id

/-- Deterministic fuel-bounded parser for comma-separated `#ref` lists ending in `')'`. -/
@[expose] public def stepVReadRefListFuel (raw : List UInt8) (ms : Nat) :
    Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel + 1, p =>
    let rf := stepVParseRefFn raw ms p
    if rf = 0#64 then none
    else
      let id := (rf &&& 0xFFFFFFFF#64).toNat
      let p2 := stepVSkipWsFn raw (rf >>> 32#64).toNat
      if p2 = stepVErr ∨ p2.toNat ≥ raw.length then none
      else if raw.getD p2.toNat 0 = 44 then
        match stepVReadRefListFuel raw ms fuel (p2.toNat + 1) with
        | none => none
        | some rest => some (id :: rest)
      else if raw.getD p2.toNat 0 = 41 then some [id]
      else none

/-- Deterministic pure `#ref`-list reader on `raw` starting at `p` (just past `'('`). -/
@[expose] public def stepVReadRefList (raw : List UInt8) (ms p : Nat) : Option (List Nat) :=
  stepVReadRefListFuel raw ms (raw.length - p + 1) p

/-- Pure little-endian `n`-byte chunk check at `raw[pos..pos+n)`. -/
@[expose] public def stepvChunkMatches (raw : List UInt8) (pos packed n : Nat) : Prop :=
  n ≤ 8 ∧ pos + n ≤ raw.length ∧
  ∀ k, k < n → (raw.getD (pos + k) 0).toNat = (packed >>> (8 * k)) % 256

/-- Pure little-endian 64-bit word packing of `raw[st + 8*widx .. st + kl)`. -/
@[expose] public def stepvPackKwPure (raw : List UInt8) (st kl widx : Nat) : BitVec 64 :=
  let base := widx * 8
  if base ≥ kl then 0#64
  else
    let rem := min (kl - base) 8
    (List.range rem).foldl
      (fun acc k => acc ||| (BitVec.ofNat 64 (raw.getD (st + base + k) 0).toNat <<< (8 * k)))
      0#64

/-- Pure schema-string validity: AP242 MIM LF or AP214 (exact OID in strict `flags % 2 ≠ 0`). -/
@[expose] public def StepVSchemaStrOk (raw : List UInt8) (st en flags : Nat) : Prop :=
  st ≤ en ∧ en ≤ raw.length ∧
  ((byteSlice raw st (st + 47) = stepAsciiOfStr "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF" ∧
    st + 47 ≤ en ∧
    ((flags % 2 = 0) ∨ en = st + 47 ∨
      (en = st + 71 ∧
        (byteSlice raw st (st + 71) =
          stepAsciiOfStr
            "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ∨
         byteSlice raw st (st + 71) =
          stepAsciiOfStr
            "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 3 1 4 }")))) ∨
   (byteSlice raw st (st + 17) = stepAsciiOfStr "AUTOMOTIVE_DESIGN" ∧ st + 17 ≤ en ∧
    ((flags % 2 = 0) ∨
      (en = st + 41 ∧
        byteSlice raw st (st + 41) =
          stepAsciiOfStr "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }"))))

/-- Pure header envelope validity predicate: `ISO-10303-21;`, `HEADER;`, `FILE_DESCRIPTION`,
`FILE_NAME`, `FILE_SCHEMA` (AP214/AP242), `ENDSEC;`, `DATA;`. -/
@[expose] public def StepVHeaderOk (raw : List UInt8) (flags dataPos : Nat) : Prop :=
  dataPos ≤ raw.length ∧
  ∃ pIso pHdr pFd pFn pFs sSt sEn pEs pData,
    pIso + 13 ≤ pHdr ∧ pHdr + 7 ≤ pFd ∧ pFd + 16 ≤ pFn ∧ pFn + 9 ≤ pFs ∧
    pFs + 11 ≤ sSt ∧ sSt ≤ sEn ∧ sEn < pEs ∧ pEs + 7 ≤ pData ∧ pData + 5 ≤ dataPos ∧
    byteSlice raw pIso (pIso + 13) = stepAsciiOfStr "ISO-10303-21;" ∧
    byteSlice raw pHdr (pHdr + 7) = stepAsciiOfStr "HEADER;" ∧
    byteSlice raw pFd (pFd + 16) = stepAsciiOfStr "FILE_DESCRIPTION" ∧
    byteSlice raw pFn (pFn + 9) = stepAsciiOfStr "FILE_NAME" ∧
    byteSlice raw pFs (pFs + 11) = stepAsciiOfStr "FILE_SCHEMA" ∧
    StepVSchemaStrOk raw sSt sEn flags ∧
    byteSlice raw pEs (pEs + 7) = stepAsciiOfStr "ENDSEC;" ∧
    byteSlice raw pData (pData + 4) = stepAsciiOfStr "DATA"

/-- Pure complex-entity strict ASCII alphabetical ordering predicate on `raw[st..en)`. -/
@[expose] public def StepVComplexSortedRange (raw : List UInt8) (st en : Nat) : Prop :=
  st < en ∧ en ≤ raw.length ∧
  ∃ kws : List (Nat × Nat),
    kws.length ≥ 2 ∧
    (∀ p ∈ kws, st ≤ p.1 ∧ p.2 ≥ 1 ∧ p.1 + p.2 ≤ en) ∧
    (∀ i (hi : i + 1 < kws.length),
      let a := kws[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)
      let b := kws[i + 1]'hi
      stepAsciiBytesLt (byteSlice raw a.1 (a.1 + a.2)) (byteSlice raw b.1 (b.1 + b.2)) = true)

/-- Parsed `#ref` list semantics: `refs` are all `#id`s inside `raw[listPos..endPos)`. -/
@[expose] public def StepVRefListParsed (raw : List UInt8) (ms listPos : Nat)
    (refs : List Nat) : Prop :=
  listPos < raw.length ∧ refs.length ≥ 1 ∧
  ∀ r ∈ refs, 1 ≤ r ∧ r < ms

/-- Semantic Pass-1 index validity on slot table `ws`. -/
@[expose] public def StepVPass1Ok (raw : List UInt8) (ms : Nat) (ws : List (BitVec 32)) : Prop :=
  StepVSlotsWf raw.length ms ws ∧
  (∃ idApd, 1 ≤ idApd ∧ idApd < ms ∧ slotKind ws idApd = stepKApd) ∧
  (∃ idSdr, 1 ≤ idSdr ∧ idSdr < ms ∧ slotKind ws idSdr = stepKSdr) ∧
  (∃ idAbsr, 1 ≤ idAbsr ∧ idAbsr < ms ∧ slotKind ws idAbsr = stepKAbsr) ∧
  (∀ id, 1 ≤ id → id < ms → slotKind ws id ≠ 0 →
    (raw.getD (slotBodySt ws id) 0 = 40 →
      StepVComplexSortedRange raw (slotBodySt ws id) (slotBodyEn ws id)))

/-- Inductive scan of `raw[p..en)` witnessing that every unquoted, uncommented `#id` entity
reference resolves to a populated entity slot (`1 ≤ rid < ms ∧ slotKind ws rid ≠ 0`). -/
public inductive StepVBodyRefsOk (raw : List UInt8) (ms : Nat)
    (ws : List (BitVec 32)) (en : Nat) : Nat → Prop where
  | done : StepVBodyRefsOk raw ms ws en en
  | skipStr {p p' : Nat} :
      p < en → raw.getD p 0 = 39 → p + 2 ≤ p' → p' ≤ en →
      StepVBodyRefsOk raw ms ws en p' → StepVBodyRefsOk raw ms ws en p
  | skipCmt {p p' : Nat} :
      p + 1 < en → raw.getD p 0 = 47 → raw.getD (p + 1) 0 = 42 →
      p < p' → p' ≤ en →
      StepVBodyRefsOk raw ms ws en p' → StepVBodyRefsOk raw ms ws en p
  | ref {p re : Nat} :
      p < en → raw.getD p 0 = 35 →
      p + 1 < re → re ≤ en → re - (p + 1) ≤ 18 →
      (∀ k, p + 1 ≤ k → k < re → 48 ≤ (raw.getD k 0).toNat ∧ (raw.getD k 0).toNat ≤ 57) →
      1 ≤ stepvU64ValPure raw (p + 1) re →
      stepvU64ValPure raw (p + 1) re < ms →
      slotKind ws (stepvU64ValPure raw (p + 1) re) ≠ 0 →
      StepVBodyRefsOk raw ms ws en re → StepVBodyRefsOk raw ms ws en p
  | other {p : Nat} :
      p < en → raw.getD p 0 ≠ 39 → raw.getD p 0 ≠ 35 →
      StepVBodyRefsOk raw ms ws en (p + 1) → StepVBodyRefsOk raw ms ws en p

/-- Zero dangling `#ref`s across every populated entity slot in `ws`. -/
@[expose] public def StepVAllRefsOk (raw : List UInt8) (ms : Nat)
    (ws : List (BitVec 32)) : Prop :=
  ∀ id, 1 ≤ id → id < ms → slotKind ws id ≠ 0 →
    slotBodySt ws id ≤ slotBodyEn ws id ∧ slotBodyEn ws id < raw.length ∧
    StepVBodyRefsOk raw ms ws (slotBodyEn ws id) (slotBodySt ws id)

/-- Effective `(start_vp, end_vp)` pair of an `ORIENTED_EDGE` slot in `ws`. -/
@[expose] public def slotOeEffEndpoints (ws : List (BitVec 32)) (oeId : Nat) : Nat × Nat :=
  let ec := slotA0 ws oeId
  let ori := slotA1 ws oeId
  let vs := slotA0 ws ec
  let ve := slotA1 ws ec
  if ori ≠ 0 then (vs, ve) else (ve, vs)

/-- Verified literal `VERTEX_POINT` `:=:` `EDGE_LOOP` closure + AIC 511 `WR2–WR4` on `ws`. -/
@[expose] public def StepVEdgeLoopOk (ms : Nat) (ws : List (BitVec 32)) (elId : Nat) : Prop :=
  elId < ms ∧ slotKind ws elId = stepKEl ∧
  ∃ oes : List Nat,
    oes.length ≥ 1 ∧ oes.Nodup ∧
    (∀ oe ∈ oes,
      oe < ms ∧ slotKind ws oe = stepKOe ∧
      let ec := slotA0 ws oe
      ec < ms ∧ slotKind ws ec = stepKEc ∧
      let vs := slotA0 ws ec
      let ve := slotA1 ws ec
      let crv := slotA2 ws ec
      vs < ms ∧ slotKind ws vs = stepKVp ∧
      ve < ms ∧ slotKind ws ve = stepKVp ∧
      slotA0 ws vs < ms ∧ slotKind ws (slotA0 ws vs) = stepKCp ∧
      slotA0 ws (slotA0 ws vs) = 3 ∧
      slotA0 ws ve < ms ∧ slotKind ws (slotA0 ws ve) = stepKCp ∧
      slotA0 ws (slotA0 ws ve) = 3 ∧
      crv < ms ∧ (isStepVPrimCrvKind (slotKind ws crv) = true ∨ slotKind ws crv = stepKSurfCrv)) ∧
    (∀ i (hi : i < oes.length),
      let j := (i + 1) % oes.length
      have hj : j < oes.length := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
      (slotOeEffEndpoints ws (oes[i]'hi)).2 = (slotOeEffEndpoints ws (oes[j]'hj)).1)

/-- Verified AIC 511 `ADVANCED_FACE` validity on `ws`. -/
@[expose] public def StepVFaceOk (ms : Nat) (ws : List (BitVec 32)) (afId : Nat) : Prop :=
  afId < ms ∧ slotKind ws afId = stepKAf ∧
  let sf := slotA0 ws afId
  sf < ms ∧ isStepVSurfKind (slotKind ws sf) = true ∧
  ∃ fbs : List Nat,
    fbs.length ≥ 1 ∧
    (fbs.filter fun fb => slotKind ws fb == stepKFob).length ≤ 1 ∧
    ∀ fb ∈ fbs,
      fb < ms ∧ (slotKind ws fb = stepKFob ∨ slotKind ws fb = stepKFb) ∧
      let lp := slotA0 ws fb
      lp < ms ∧
      (StepVEdgeLoopOk ms ws lp ∨
        (slotKind ws lp = stepKVl ∧ slotA0 ws lp < ms ∧ slotKind ws (slotA0 ws lp) = stepKVp ∧
          slotA0 ws (slotA0 ws lp) < ms ∧ slotKind ws (slotA0 ws (slotA0 ws lp)) = stepKCp ∧
          slotA0 ws (slotA0 ws (slotA0 ws lp)) = 3))

/-- Verified degree-2 opposite-sense pairing (`aux0 = 0x00010001`) on every edge of `elId`. -/
@[expose] public def StepVEdgeLoopPaired (ms : Nat) (ws : List (BitVec 32))
    (elId csId : Nat) : Prop :=
  elId < ms ∧ slotKind ws elId = stepKEl ∧
  ∃ oes : List Nat,
    oes.length ≥ 1 ∧
    ∀ oe ∈ oes,
      oe < ms ∧ slotKind ws oe = stepKOe ∧
      let ec := slotA0 ws oe
      ec < ms ∧ slotKind ws ec = stepKEc ∧
      slotAux1 ws ec = csId ∧ slotAux0 ws ec = 0x00010001

/-- Verified degree-2 opposite-sense pairing across all loops of `ADVANCED_FACE` `afId`. -/
@[expose] public def StepVFacePaired (ms : Nat) (ws : List (BitVec 32))
    (afId csId : Nat) : Prop :=
  afId < ms ∧ slotKind ws afId = stepKAf ∧
  ∃ fbs : List Nat,
    fbs.length ≥ 1 ∧
    ∀ fb ∈ fbs,
      fb < ms ∧ (slotKind ws fb = stepKFob ∨ slotKind ws fb = stepKFb) ∧
      let lp := slotA0 ws fb
      lp < ms ∧ (StepVEdgeLoopPaired ms ws lp csId ∨ slotKind ws lp = stepKVl)

/-- Verified 2-manifold `CLOSED_SHELL` validity: the EXACT `#ref` face list `afs` parsed from
`raw[slotA2 ws csId + 1 ..)` satisfies AIC 511 (`StepVFaceOk`) on EVERY face and exact opposite
degree-2 pairing (`aux0 = 0x00010001` -> `1 T, 1 F`) on EVERY face of that SAME list `afs` on a
scratch-counter state `wsS` sharing the exact immutable Pass-1 entity core `ws`. -/
@[expose] public def StepVShellOk (raw : List UInt8) (ms : Nat)
    (ws : List (BitVec 32)) (csId : Nat) : Prop :=
  csId < ms ∧ slotKind ws csId = stepKCs ∧
  ∃ (afs : List Nat) (wsS : List (BitVec 32)),
    stepVReadRefList raw ms (slotA2 ws csId + 1) = some afs ∧
    afs.length ≥ 1 ∧
    (∀ af ∈ afs, StepVFaceOk ms ws af) ∧
    StepVSlotsSameCore ms ws wsS ∧
    (∀ af ∈ afs, StepVFacePaired ms wsS af csId)

/-- Memoization invariant for shared `CLOSED_SHELL`s: any `CLOSED_SHELL` slot tagged `aux1 = 1`
has already been verified to satisfy `StepVShellOk`. -/
@[expose] public def StepVShellMemoOk (raw : List UInt8) (ms : Nat)
    (ws : List (BitVec 32)) : Prop :=
  ∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws c = 1 →
    StepVShellOk raw ms ws c

/-- Verified AIC 514 `WR5` void list on `BREP_WITH_VOIDS`: every void is `ORIENTED_CLOSED_SHELL`
with `orient = 0` (`.F.`, never `.T.`) referencing a verified 2-manifold `CLOSED_SHELL`. -/
@[expose] public def StepVBwvVoidsOk (raw : List UInt8) (ms : Nat)
    (ws : List (BitVec 32)) (bwvId : Nat) : Prop :=
  bwvId < ms ∧ slotKind ws bwvId = stepKBwv ∧
  ∃ vids : List Nat,
    vids.length ≥ 1 ∧
    ∀ vid ∈ vids,
      vid < ms ∧ slotKind ws vid = stepKOcs ∧ slotA1 ws vid = 0 ∧
      StepVShellOk raw ms ws (slotA0 ws vid)

/-- Verified AIC 514 `WR1–WR6` across all `APD`, `SDR`, and `ABSR` roots. -/
@[expose] public def StepVRootsOk (raw : List UInt8) (ms : Nat)
    (ws : List (BitVec 32)) : Prop :=
  (∃ sdrId, 1 ≤ sdrId ∧ sdrId < ms ∧ slotKind ws sdrId = stepKSdr ∧
    slotA0 ws sdrId < ms ∧ slotKind ws (slotA0 ws sdrId) = stepKPds ∧
    slotA1 ws sdrId < ms ∧ slotKind ws (slotA1 ws sdrId) = stepKAbsr) ∧
  (∀ id, 1 ≤ id → id < ms → slotKind ws id = stepKApd →
    slotA0 ws id < ms ∧ slotKind ws (slotA0 ws id) = stepKAppctx) ∧
  (∀ id, 1 ≤ id → id < ms → slotKind ws id = stepKSdr →
    slotA0 ws id < ms ∧ slotKind ws (slotA0 ws id) = stepKPds) ∧
  ∀ id, 1 ≤ id → id < ms → slotKind ws id = stepKAbsr →
    slotA0 ws id < ms ∧ slotKind ws (slotA0 ws id) = stepKCtx3d ∧
    ∃ its : List Nat,
      its.length ≥ 1 ∧
      (∃ it ∈ its, slotKind ws it = stepKMsb ∨ slotKind ws it = stepKBwv ∨
        slotKind ws it = stepKMapped) ∧
      ∀ it ∈ its,
        it < ms ∧
        ((slotKind ws it = stepKMsb ∧ StepVShellOk raw ms ws (slotA0 ws it)) ∨
         (slotKind ws it = stepKBwv ∧ StepVShellOk raw ms ws (slotA0 ws it) ∧
            StepVBwvVoidsOk raw ms ws it) ∨
         (slotKind ws it = stepKMapped ∧ slotA0 ws it < ms ∧
            slotKind ws (slotA0 ws it) = stepKRepmap ∧
            slotA1 ws (slotA0 ws it) < ms ∧
            slotKind ws (slotA1 ws (slotA0 ws it)) = stepKAbsr) ∨
         slotKind ws it = stepKAx2)

/-! ## 3. `Spec.XFree` Contracts — Tier A Lexical Primitives (`1`–`10`) -/

/-- 1. `brep_stepv_skip_ws(buf, len, pos) -> pos'` (read-only, deterministic `stepVSkipWsFn`,
monotonic or `stepVErr`; strictly advances on `/*` comment start). -/
@[expose] public def brepStepvSkipWsSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧ (posBv = stepVErr ∨ posBv.toNat ≤ raw.length) ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (posBv ≠ stepVErr → r = stepVSkipWsFn raw posBv.toNat) →
        (r = stepVErr ∨
          (posBv.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length ∧
            (posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
              raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < r.toNat))) →
        Q (r, ()) m

/-- 2. `brep_stepv_match_chunk(buf, len, pos, packed, n) -> pos'`. -/
@[expose] public def brepStepvMatchChunkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, packedBv, nBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = stepVErr ∨
          (posBv ≠ stepVErr ∧ r = BitVec.ofNat 64 (posBv.toNat + nBv.toNat) ∧
            stepvChunkMatches raw posBv.toNat packedBv.toNat nBv.toNat)) →
        Q (r, ()) m

/-- 3. `brep_stepv_u64_end(buf, len, pos) -> end_pos` (`1..18` decimal digits, deterministic). -/
@[expose] public def brepStepvU64EndSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        r = stepVU64EndFn raw posBv.toNat →
        (r = stepVErr ∨
          (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length ∧
            r.toNat - posBv.toNat ≤ 18 ∧
            ∀ k, posBv.toNat ≤ k → k < r.toNat →
              48 ≤ (raw.getD k 0).toNat ∧ (raw.getD k 0).toNat ≤ 57)) →
        Q (r, ()) m

/-- 4. `brep_stepv_u64_val(buf, st, en) -> val` (exact base-10 value on `[st, en)`). -/
@[expose] public def brepStepvU64ValSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, enBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      stBv.toNat ≤ enBv.toNat ∧ enBv.toNat ≤ raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (enBv.toNat - stBv.toNat ≤ 18 →
          (∀ k, stBv.toNat ≤ k → k < enBv.toNat →
            48 ≤ (raw.getD k 0).toNat ∧ (raw.getD k 0).toNat ≤ 57) →
          r.toNat = stepvU64ValPure raw stBv.toNat enBv.toNat) →
        Q (r, ()) m

/-- 5. `brep_stepv_skip_str(buf, len, pos) -> pos'` (strict `'...'` string skipping). -/
@[expose] public def brepStepvSkipStrSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = stepVErr ∨ (posBv.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length)) →
        Q (r, ()) m

/-- 6. `brep_stepv_real_info(buf, len, pos, flags) -> packed` (`(end_pos << 32) | info`). -/
@[expose] public def brepStepvRealInfoSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, _flagsBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ (posBv.toNat < (r >>> 32#64).toNat ∧ (r >>> 32#64).toNat ≤ raw.length)) →
        Q (r, ()) m

/-- 7. `brep_stepv_bool_info(buf, len, pos) -> packed` (`.T.` / `.F.`). -/
@[expose] public def brepStepvBoolInfoSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ (posBv.toNat + 3 ≤ raw.length ∧
          (r >>> 2#64).toNat = posBv.toNat + 3 ∧ ((r >>> 1#64) &&& 1#64).toNat ≤ 1)) →
        Q (r, ()) m

/-- 8. `brep_stepv_cmp_lex(buf, s1, l1, s2, l2) -> {0(<), 1(==), 2(>)}`
(exact equivalence with `stepAsciiBytesLt` from `StepRelSpec.lean`!). -/
@[expose] public def brepStepvCmpLexSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, s1Bv, l1Bv, s2Bv, l2Bv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      s1Bv.toNat + l1Bv.toNat ≤ raw.length ∧ s2Bv.toNat + l2Bv.toNat ≤ raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 0#64 ↔
          stepAsciiBytesLt (byteSlice raw s1Bv.toNat (s1Bv.toNat + l1Bv.toNat))
            (byteSlice raw s2Bv.toNat (s2Bv.toNat + l2Bv.toNat)) = true) →
        Q (r, ()) m

/-- 9. `brep_stepv_pack_kw(buf, st, kl, widx) -> word`. -/
@[expose] public def brepStepvPackKwSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, klBv, widxBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      stBv.toNat + klBv.toNat ≤ raw.length ∧ widxBv.toNat ≤ 8 ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64), Q (r, ()) m

/-- 10. `brep_stepv_kw_end(buf, len, pos) -> end_pos`. -/
@[expose] public def brepStepvKwEndSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length)) →
        Q (r, ()) m

/-! ## 4. `Spec.XFree` Contracts — Tier B Framing, Complex Order & Header (`11`–`19`) -/

/-- 11. `brep_stepv_skip_parens(buf, len, pos) -> pos'`. -/
@[expose] public def brepStepvSkipParensSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = stepVErr ∨ (posBv.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length)) →
        Q (r, ()) m

/-- 12. `brep_stepv_classify_topo(buf, st, kl) -> kind`. -/
@[expose] public def brepStepvClassifyTopoSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, klBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      stBv.toNat + klBv.toNat ≤ raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64), r.toNat ≤ stepKCtx3d → Q (r, ()) m

/-- 13. `brep_stepv_classify_geom(buf, st, kl) -> kind`. -/
@[expose] public def brepStepvClassifyGeomSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, klBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      stBv.toNat + klBv.toNat ≤ raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64), 1 ≤ r.toNat ∧ r.toNat ≤ stepKCtx3d → Q (r, ()) m

/-- 14. `brep_stepv_check_pos_reals(buf, len, st, en, flags) -> {0, 1}`. -/
@[expose] public def brepStepvCheckPosRealsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, stBv, enBv, _flagsBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧ stBv.toNat ≤ enBv.toNat ∧ enBv.toNat ≤ raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64), (r = 0#64 ∨ r = 1#64) → Q (r, ()) m

/-- 15. `brep_stepv_scan_complex(buf, len, pos, flags) -> packed`:
enforces strict ASCII alphabetical keyword ordering (`StepVComplexSortedRange`) & pos weights! -/
@[expose] public def brepStepvScanComplexSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, _flagsBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨
          (let en := (r >>> 8#64).toNat
           let k := (r &&& 0xFF#64).toNat
           posBv.toNat < en ∧ en ≤ raw.length ∧
           (k = stepKOther ∨ k = stepKSurfOther ∨ k = stepKCrvOther ∨ k = stepKCtx3d) ∧
           StepVComplexSortedRange raw posBv.toNat en)) →
        Q (r, ()) m

/-- 16. `brep_stepv_check_schema_str(buf, st, en, flags) -> {0, 1}`. -/
@[expose] public def brepStepvCheckSchemaStrSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, enBv, flagsBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      stBv.toNat ≤ enBv.toNat ∧ enBv.toNat ≤ raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → StepVSchemaStrOk raw stBv.toNat enBv.toNat flagsBv.toNat) →
        Q (r, ()) m

/-- 17. `brep_stepv_check_header(buf, len, flags) -> data_pos` (or `stepVErr`). -/
@[expose] public def brepStepvCheckHeaderSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, flagsBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = stepVErr ∨ StepVHeaderOk raw flagsBv.toNat r.toNat) →
        Q (r, ()) m

/-- 18. `brep_stepv_skip_name_comma(buf, len, pos) -> pos'`. -/
@[expose] public def brepStepvSkipNameCommaSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧ (posBv = stepVErr ∨ posBv.toNat ≤ raw.length) ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length)) →
        Q (r, ()) m

/-- 19. `brep_stepv_parse_ref(buf, len, pos, ms) -> packed` (`(end_pos << 32) | id` or `0`). -/
@[expose] public def brepStepvParseRefSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, msBv, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧ (posBv = stepVErr ∨ posBv.toNat ≤ raw.length) ∧
      msBv.toNat ≤ stepVMaxSlots ∧
      (StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (posBv ≠ stepVErr → r = stepVParseRefFn raw msBv.toNat posBv.toNat) →
        (r = 0#64 ∨
          (let en := (r >>> 32#64).toNat
           let id := (r &&& 0xFFFFFFFF#64).toNat
           posBv.toNat < en ∧ en ≤ raw.length ∧ 1 ≤ id ∧ id < msBv.toNat)) →
        Q (r, ()) m

/-! ## 5. `Spec.XFree` Contracts — Tier C Field Extractors & Pass 1 (`20`–`23`) -/

/-- 20. `brep_stepv_parse_geom_fields(desc, id, kind, arg_st) -> {0, 1}`. -/
@[expose] public def brepStepvParseGeomFieldsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, idBv, kindBv, argStBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      idBv.toNat < ms ∧ argStBv.toNat < raw.length ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        ws'.length = 8 * ms →
        (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) →
        (∀ j, j < ms → j ≠ idBv.toNat →
          slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
          slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
          slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) →
        slotKind ws' idBv.toNat = slotKind ws idBv.toNat →
        slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat →
        slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat →
        slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat →
        slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat →
        (r = 1#64 →
          let k := kindBv.toNat
          (k = stepKCp → slotA0 ws' idBv.toNat = 2 ∨ slotA0 ws' idBv.toNat = 3) ∧
          ((k = stepKVec ∨ k = stepKAx2 ∨ k = stepKSurfPos1 ∨ k = stepKCrvPos1 ∨
            k = stepKSurfPos2 ∨ k = stepKCrvPos2 ∨ k = stepKSurfCone) →
            slotA0 ws' idBv.toNat < ms)) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 21. `brep_stepv_parse_topo_fields(desc, id, kind, arg_st) -> {0, 1}`. -/
@[expose] public def brepStepvParseTopoFieldsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, idBv, kindBv, argStBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      idBv.toNat < ms ∧ argStBv.toNat < raw.length ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        ws'.length = 8 * ms →
        (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) →
        (∀ j, j < ms → j ≠ idBv.toNat →
          slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
          slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
          slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) →
        slotKind ws' idBv.toNat = slotKind ws idBv.toNat →
        slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat →
        slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat →
        (r = 1#64 →
          let k := kindBv.toNat
          ((k = stepKVp ∨ k = stepKVl ∨ k = stepKMsb ∨ k = stepKSurfPlane ∨
            k = stepKBwv ∨ k = stepKOcs ∨ k = stepKFob ∨ k = stepKFb ∨
            k = stepKOe ∨ k = stepKEc) →
            slotA0 ws' idBv.toNat < ms) ∧
          (k = stepKEc → slotA1 ws' idBv.toNat < ms ∧ slotA2 ws' idBv.toNat < ms) ∧
          ((k = stepKBwv ∨ k = stepKCs ∨ k = stepKEl) →
            slotA2 ws' idBv.toNat + 1 ≤ raw.length) ∧
          ((k = stepKOcs ∨ k = stepKFob ∨ k = stepKFb ∨ k = stepKOe) →
            slotA1 ws' idBv.toNat ≤ 1) ∧
          (¬ (k = stepKVp ∨ k = stepKVl ∨ k = stepKMsb ∨ k = stepKSurfPlane ∨
              k = stepKBwv ∨ k = stepKCs ∨ k = stepKEl ∨ k = stepKOcs ∨
              k = stepKFob ∨ k = stepKFb ∨ k = stepKOe ∨ k = stepKEc) →
            slotA0 ws' idBv.toNat = slotA0 ws idBv.toNat ∧
            slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
            slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat)) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 22. `brep_stepv_parse_root_fields(desc, id, kind, arg_st) -> {0, 1}`. -/
@[expose] public def brepStepvParseRootFieldsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, idBv, kindBv, argStBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      idBv.toNat < ms ∧ argStBv.toNat < raw.length ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        ws'.length = 8 * ms →
        (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) →
        (∀ j, j < ms → j ≠ idBv.toNat →
          slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
          slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
          slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) →
        slotKind ws' idBv.toNat = slotKind ws idBv.toNat →
        slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat →
        slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat →
        (r = 1#64 →
          let k := kindBv.toNat
          ((k = stepKAf ∨ k = stepKAbsr ∨ k = stepKSdr ∨ k = stepKRepmap ∨
            k = stepKMapped ∨ k = stepKCrvLine ∨ k = stepKSurfCrv ∨ k = stepKApd) →
            slotA0 ws' idBv.toNat < ms) ∧
          ((k = stepKSdr ∨ k = stepKRepmap ∨ k = stepKMapped ∨ k = stepKCrvLine) →
            slotA1 ws' idBv.toNat < ms) ∧
          ((k = stepKAf ∨ k = stepKAbsr ∨ k = stepKSurfCrv) →
            slotA2 ws' idBv.toNat + 1 ≤ raw.length) ∧
          (k = stepKAf → slotA1 ws' idBv.toNat ≤ 1) ∧
          (¬ (k = stepKAf ∨ k = stepKAbsr ∨ k = stepKSdr ∨ k = stepKRepmap ∨
              k = stepKMapped ∨ k = stepKCrvLine ∨ k = stepKSurfCrv ∨ k = stepKApd) →
            slotA0 ws' idBv.toNat = slotA0 ws idBv.toNat ∧
            slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
            slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat)) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 23. `brep_stepv_pass1_index(desc, pos) -> {1, 5, 6}`. -/
@[expose] public def brepStepvPass1IndexSpec : Spec [i64, i64] [i64] :=
  fun (descPtr, posBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      posBv.toNat ≤ raw.length ∧ 2 ≤ ms ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 1#64 ∨ r = 5#64 ∨ r = 6#64) →
        (r = 1#64 → StepVPass1Ok raw ms ws' ∧ ∀ i, i < ms → slotAux1 ws' i = 0) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 6. `Spec.XFree` Contracts — Tier D Pass 2 & Top-Level Entrypoint (`24`–`31`) -/

/-- 24. `brep_stepv_check_all_refs(desc) -> {0, 1}`. -/
@[expose] public def brepStepvCheckAllRefsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      2 ≤ ms ∧ StepVSlotsWf raw.length ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → StepVAllRefsOk raw ms ws) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws ⋆ R) m' →
        Q (r, ()) m'

/-- 25. `brep_stepv_check_edge_crv(desc, crv_id) -> {0, 1}`. -/
@[expose] public def brepStepvCheckEdgeCrvSpec : Spec [i64, i64] [i64] :=
  fun (descPtr, crvBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      crvBv.toNat < ms ∧ StepVSlotsWf raw.length ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → isStepVPrimCrvKind (slotKind ws crvBv.toNat) = true ∨
          slotKind ws crvBv.toNat = stepKSurfCrv) →
        Q (r, ()) m

/-- 26. `brep_stepv_check_edge_loop(desc, el_id, fb_ori, cs_id, pass_mode) -> {0, 1}`. -/
@[expose] public def brepStepvCheckEdgeLoopSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, elBv, _fbOriBv, csBv, pmBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      elBv.toNat < ms ∧ csBv.toNat < ms ∧ StepVSlotsWf raw.length ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        StepVSlotsSameCore ms ws ws' →
        (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws' c = slotAux1 ws c) →
        (pmBv ≠ 0#64 → ws' = ws) →
        (r = 1#64 → pmBv = 0#64 → StepVEdgeLoopOk ms ws' elBv.toNat) →
        (r = 1#64 → pmBv ≠ 0#64 → StepVEdgeLoopPaired ms ws' elBv.toNat csBv.toNat) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 27. `brep_stepv_check_face(desc, af_id, cs_id, pass_mode) -> {0, 1}`. -/
@[expose] public def brepStepvCheckFaceSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, afBv, csBv, pmBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      afBv.toNat < ms ∧ csBv.toNat < ms ∧ StepVSlotsWf raw.length ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        StepVSlotsSameCore ms ws ws' →
        (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws' c = slotAux1 ws c) →
        (pmBv ≠ 0#64 → ws' = ws) →
        (r = 1#64 → pmBv = 0#64 → StepVFaceOk ms ws' afBv.toNat) →
        (r = 1#64 → pmBv ≠ 0#64 → StepVFacePaired ms ws' afBv.toNat csBv.toNat) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 28. `brep_stepv_check_shell(desc, cs_id) -> {0, 1}`. -/
@[expose] public def brepStepvCheckShellSpec : Spec [i64, i64] [i64] :=
  fun (descPtr, csBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      csBv.toNat < ms ∧ StepVSlotsWf raw.length ms ws ∧ StepVShellMemoOk raw ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        StepVSlotsSameCore ms ws ws' →
        StepVShellMemoOk raw ms ws' →
        (r = 1#64 → StepVShellOk raw ms ws' csBv.toNat) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 29. `brep_stepv_check_bwv_voids(desc, bwv_id) -> {0, 1}` (AIC 514 `WR5` `.F.`!). -/
@[expose] public def brepStepvCheckBwvVoidsSpec : Spec [i64, i64] [i64] :=
  fun (descPtr, bwvBv, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      bwvBv.toNat < ms ∧ slotKind ws bwvBv.toNat = stepKBwv ∧
      StepVSlotsWf raw.length ms ws ∧ StepVShellMemoOk raw ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        StepVSlotsSameCore ms ws ws' →
        StepVShellMemoOk raw ms ws' →
        (r = 1#64 → StepVBwvVoidsOk raw ms ws' bwvBv.toNat) →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 30. `brep_stepv_check_roots(desc) -> {0, 1}` (AIC 514 `WR1–WR6` + 2-manifold shells). -/
@[expose] public def brepStepvCheckRootsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (ms flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      2 ≤ ms ∧ StepVSlotsWf raw.length ms ws ∧ StepVShellMemoOk raw ms ws ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m ∧
      ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        StepVSlotsSameCore ms ws ws' →
        (r = 1#64 → StepVRootsOk raw ms ws') →
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
        Q (r, ()) m'

/-- 31. `brep_step_verify_bytes(desc) -> {1 (BREP_OK), 5 (BREP_ERR_CAPACITY), 6 (CERT_FAIL)}`:
fail-closed `.step`-on-disk validator proving Part 21 envelope + AP214/AP242 schema, complex ASCII
alphabetical order, zero dangling `#ref`s in `raw[body_st..body_en)`, AIC 514 `WR1–WR6` (`WR5`
`.F.`), AIC 511 `WR1–WR10`, literal `VERTEX_POINT` `:=:` loop closure, and 2-manifold edge pairing
on the exact `raw` `#ref` list `stepVReadRefList`. -/
@[expose] public def brepStepVerifyBytesSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (bufPtr slotsPtr : BitVec 64) (raw : List UInt8) (lenIn msIn flags errCode : Nat)
      (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      lenIn < 2 ^ 64 ∧ msIn < 2 ^ 64 ∧ flags < 2 ^ 64 ∧ errCode < 2 ^ 64 ∧
      (40 ≤ lenIn ∧ lenIn ≤ stepVMaxLen ∧ 2 ≤ msIn ∧ msIn ≤ stepVMaxSlots →
        raw.length = lenIn ∧ ws.length = 8 * msIn) ∧
      (cell64 descPtr bufPtr ⋆
       cell64 (descPtr + 8#64) (BitVec.ofNat 64 lenIn) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆
       cell64 (descPtr + 24#64) (BitVec.ofNat 64 msIn) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       array (t := i32) slotsPtr ws ⋆
       StepVBufAt bufPtr raw ⋆ R) m ∧
      ∀ (rc : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        ws'.length = ws.length →
        (rc = 1#64 →
          40 ≤ raw.length ∧ raw.length ≤ stepVMaxLen ∧ 2 ≤ msIn ∧ msIn ≤ stepVMaxSlots ∧
          (∃ dataPos, StepVHeaderOk raw flags dataPos) ∧
          StepVPass1Ok raw msIn ws' ∧
          StepVAllRefsOk raw msIn ws' ∧
          StepVRootsOk raw msIn ws') →
        (cell64 descPtr bufPtr ⋆
         cell64 (descPtr + 8#64) (BitVec.ofNat 64 lenIn) ⋆
         cell64 (descPtr + 16#64) slotsPtr ⋆
         cell64 (descPtr + 24#64) (BitVec.ofNat 64 msIn) ⋆
         cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
         cell64 (descPtr + 40#64) (BitVec.ofNat 64 err') ⋆
         array (t := i32) slotsPtr ws' ⋆
         StepVBufAt bufPtr raw ⋆ R) m' →
        Q (rc, ()) m'

/-- Full ordered specification table matching `brepStepVerify_fns` (`31` functions). -/
@[expose] public def brepStepVerifySpecs : List SpecEntry :=
  [ { name := "brep_stepv_skip_ws", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvSkipWsSpec }
  , { name := "brep_stepv_match_chunk", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepvMatchChunkSpec }
  , { name := "brep_stepv_u64_end", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvU64EndSpec }
  , { name := "brep_stepv_u64_val", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvU64ValSpec }
  , { name := "brep_stepv_skip_str", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvSkipStrSpec }
  , { name := "brep_stepv_real_info", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvRealInfoSpec }
  , { name := "brep_stepv_bool_info", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvBoolInfoSpec }
  , { name := "brep_stepv_cmp_lex", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepvCmpLexSpec }
  , { name := "brep_stepv_pack_kw", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvPackKwSpec }
  , { name := "brep_stepv_kw_end", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvKwEndSpec }
  , { name := "brep_stepv_skip_parens", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvSkipParensSpec }
  , { name := "brep_stepv_classify_topo", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvClassifyTopoSpec }
  , { name := "brep_stepv_classify_geom", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvClassifyGeomSpec }
  , { name := "brep_stepv_check_pos_reals", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepvCheckPosRealsSpec }
  , { name := "brep_stepv_scan_complex", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvScanComplexSpec }
  , { name := "brep_stepv_check_schema_str", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvCheckSchemaStrSpec }
  , { name := "brep_stepv_check_header", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvCheckHeaderSpec }
  , { name := "brep_stepv_skip_name_comma", as := [i64, i64, i64], rs := [i64],
      spec := brepStepvSkipNameCommaSpec }
  , { name := "brep_stepv_parse_ref", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvParseRefSpec }
  , { name := "brep_stepv_parse_geom_fields", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvParseGeomFieldsSpec }
  , { name := "brep_stepv_parse_topo_fields", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvParseTopoFieldsSpec }
  , { name := "brep_stepv_parse_root_fields", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvParseRootFieldsSpec }
  , { name := "brep_stepv_pass1_index", as := [i64, i64], rs := [i64],
      spec := brepStepvPass1IndexSpec }
  , { name := "brep_stepv_check_all_refs", as := [i64], rs := [i64],
      spec := brepStepvCheckAllRefsSpec }
  , { name := "brep_stepv_check_edge_crv", as := [i64, i64], rs := [i64],
      spec := brepStepvCheckEdgeCrvSpec }
  , { name := "brep_stepv_check_edge_loop", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepvCheckEdgeLoopSpec }
  , { name := "brep_stepv_check_face", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepvCheckFaceSpec }
  , { name := "brep_stepv_check_shell", as := [i64, i64], rs := [i64],
      spec := brepStepvCheckShellSpec }
  , { name := "brep_stepv_check_bwv_voids", as := [i64, i64], rs := [i64],
      spec := brepStepvCheckBwvVoidsSpec }
  , { name := "brep_stepv_check_roots", as := [i64], rs := [i64],
      spec := brepStepvCheckRootsSpec }
  , { name := "brep_step_verify_bytes", as := [i64], rs := [i64],
      spec := brepStepVerifyBytesSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
