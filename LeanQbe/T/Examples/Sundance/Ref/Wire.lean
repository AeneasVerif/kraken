/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.Wire.DtWire
public import LeanQbe.T.Examples.Cpc.Wire.AuxWire

/-!
# Sundance `eLRAT+` / `CPC1` Pure Wire Formats & Decoders (`Sundance.Ref.Wire`)

Layer-A `[P-Ref]` pure wire specification (`0` theorems, `0` `meta import`, `0` C0/Logic/Proof
imports). Re-exports canonical shared `PROB.DT` (`Cpc.Wire.DtWire`), auxiliary sub-checker
routing/payloads (`Cpc.Wire.AuxWire`), and `CPC1` codecs (`Cpc.Wire.Codec`), retaining the
Phase-1 `SundanceProb`/`SundanceCert`/`DecodedStep` containers and `SundanceWorkLayout` used by
`Sundance/Proofs/*` until `CS-CONSOL-2` retires the legacy Pass-1 C0 validator.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Sundance.Ref

open LeanQbe.T.Examples.Cpc.Wire

export LeanQbe.T.Examples.Cpc.Wire (
  cc01Magic lfk1Magic ord1Magic bvp1Magic ac01Magic crp1Magic
  litMapEntryBytes bbNodeWords bbNodeBytes subFlagDefault subFlagAlt
  AuxSubKind routeAuxSubKind
  isTseitinStepOp isDtStepOp isQuantStepOp isIntTightStepOp
  LitMapEntry BbNodeTag BbTreeNode
  DtCtorWire DtDeclWire
  encodeDtCtorWords encodeDtDeclWords encodeDtTable
  decodeSymSlice? decodeDtCtorsAux decodeDtTableAux decodeDtTable?
  sliceBytes pad8 encodeU32List encodeU64List
  decodeLitMapAux decodeLitMap? encodeLitMap
  decodeBbTreeAux decodeBbTree? encodeBbTree
  SubCcArgs SubLfkArgs SubBvpArgs SubLiaBbArgs SubArtArgs SubLratArgs
)

/-- Byte size of `SundanceCheckState` header at the start of `work` (`16 × u64 = 128` B). -/
def sundanceStateHeaderBytes : Nat := cpcStateHeaderBytes

/-! ## 1. Structured `SundanceProb` and `SundanceCert` Containers -/

/-- Decoded proof step: 16B `StepHeader`, `nPrem` premise `FactId`s, and `nArg` `u32` args. -/
structure DecodedStep where
  hdr   : StepHeader
  prems : Array FactId
  args  : Array UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Convert a `DecodedStep` to a canonical `Cpc.Wire.StepRec`. -/
def DecodedStep.toStepRec (s : DecodedStep) : StepRec :=
  { header := s.hdr, prems := s.prems, args := s.args }

/-- Convert a canonical `Cpc.Wire.StepRec` to a `DecodedStep`. -/
def DecodedStep.ofStepRec (s : StepRec) : DecodedStep :=
  { hdr := s.header, prems := s.prems, args := s.args }

/-- Decoded `CPC1` problem buffer (`PROB`, magic `"CPC1"`). -/
structure SundanceProb where
  hdr     : ProbHeader
  sorts   : Array SortRec
  syms    : Array SymRec
  nodes   : Array NodeRec
  pool    : Array UInt32
  lits    : Array UInt64
  asserts : Array TermId
  lemmas  : Array TermId
  dtRaw   : Array UInt32
  dts     : Array DtDeclWire
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Convert a `SundanceProb` to a canonical `Cpc.Wire.Prob`. -/
def SundanceProb.toProb (p : SundanceProb) : Prob :=
  { header := p.hdr, sorts := p.sorts, syms := p.syms, nodes := p.nodes,
    pool := p.pool, lits := p.lits, asserts := p.asserts, lemmas := p.lemmas, dt := p.dtRaw }

/-- Convert a canonical `Cpc.Wire.Prob` to a `SundanceProb` (validating `PROB.DT`). -/
def SundanceProb.ofProb? (p : Prob) : Option SundanceProb := do
  let dts ← decodeDtTable? p.dt
  some { hdr := p.header, sorts := p.sorts, syms := p.syms, nodes := p.nodes,
         pool := p.pool, lits := p.lits, asserts := p.asserts, lemmas := p.lemmas,
         dtRaw := p.dt, dts }

/-- Decoded `eLRAT+` / `CPC1` certificate buffer (`CERT`, magic `"CPCP"`). -/
structure SundanceCert where
  hdr    : CertHeader
  sortsX : Array SortRec
  symsX  : Array SymRec
  nodesX : Array NodeRec
  poolX  : Array UInt32
  litX   : Array UInt64
  steps  : Array DecodedStep
  aux    : List UInt8
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Convert a `SundanceCert` to a canonical `Cpc.Wire.Cert`. -/
def SundanceCert.toCert (c : SundanceCert) : Cert :=
  { header := c.hdr, sortsX := c.sortsX, symsX := c.symsX, nodesX := c.nodesX,
    poolX := c.poolX, litsX := c.litX, steps := c.steps.map DecodedStep.toStepRec, aux := c.aux }

/-- Convert a canonical `Cpc.Wire.Cert` to a `SundanceCert`. -/
def SundanceCert.ofCert (c : Cert) : SundanceCert :=
  { hdr := c.header, sortsX := c.sortsX, symsX := c.symsX, nodesX := c.nodesX,
    poolX := c.poolX, litX := c.litsX, steps := c.steps.map DecodedStep.ofStepRec, aux := c.aux }

/-! ## 2. Little-Endian Section Decoders & Encoders -/

/-- Decode `count` consecutive little-endian `UInt32` values from `bs` (exact `4 * count` B). -/
def decodeU32ListAux : Nat → List UInt8 → List UInt32 → Option (List UInt32)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
    match u32OfBytesLE? [b0, b1, b2, b3] with
    | some w => decodeU32ListAux k rest (w :: acc)
    | none => none
  | _ + 1, _, _ => none

/-- Decode `count` little-endian `UInt32` words starting at byte offset `off`. -/
def decodeU32Array? (bs : List UInt8) (off count : Nat) : Option (Array UInt32) :=
  if off + 4 * count ≤ bs.length then
    (decodeU32ListAux count (sliceBytes bs off (4 * count)) []).map List.toArray
  else
    none

/-- Decode `count` consecutive little-endian `UInt64` values from `bs` (exact `8 * count` B). -/
def decodeU64ListAux : Nat → List UInt8 → List UInt64 → Option (List UInt64)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, acc =>
    match u64OfBytesLE? [b0, b1, b2, b3, b4, b5, b6, b7] with
    | some w => decodeU64ListAux k rest (w :: acc)
    | none => none
  | _ + 1, _, _ => none

/-- Decode `count` little-endian `UInt64` limbs starting at byte offset `off`. -/
def decodeU64Array? (bs : List UInt8) (off count : Nat) : Option (Array UInt64) :=
  if off + 8 * count ≤ bs.length then
    (decodeU64ListAux count (sliceBytes bs off (8 * count)) []).map List.toArray
  else
    none

/-- Decode `count` fixed-width 16-byte records using element decoder `f`. -/
def decodeRec16ListAux {α : Type} (f : List UInt8 → Option α) :
    Nat → List UInt8 → List α → Option (List α)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, bs, acc =>
    if bs.length < 16 then
      none
    else
      match f (bs.take 16) with
      | some r => decodeRec16ListAux f k (bs.drop 16) (r :: acc)
      | none => none

/-- Decode `count` `SortRec` records starting at byte offset `off`. -/
def decodeSortRecs? (bs : List UInt8) (off count : Nat) : Option (Array SortRec) :=
  if off + recordBytes * count ≤ bs.length then
    (decodeRec16ListAux SortRec.ofBytesLE? count
      (sliceBytes bs off (recordBytes * count)) []).map List.toArray
  else
    none

/-- Decode `count` `SymRec` records starting at byte offset `off`. -/
def decodeSymRecs? (bs : List UInt8) (off count : Nat) : Option (Array SymRec) :=
  if off + recordBytes * count ≤ bs.length then
    (decodeRec16ListAux SymRec.ofBytesLE? count
      (sliceBytes bs off (recordBytes * count)) []).map List.toArray
  else
    none

/-- Decode `count` `NodeRec` records starting at byte offset `off`. -/
def decodeNodeRecs? (bs : List UInt8) (off count : Nat) : Option (Array NodeRec) :=
  if off + recordBytes * count ≤ bs.length then
    (decodeRec16ListAux NodeRec.ofBytesLE? count
      (sliceBytes bs off (recordBytes * count)) []).map List.toArray
  else
    none

/-! ## 3. Step Stream, `PROB`, and `CERT` Decoders & Encoders -/

/-- Decode `rem` proof steps sequentially from `stepWs` starting at word index `pos`. -/
def decodeStepsAux (stepWs : Array UInt32) :
    Nat → Nat → List DecodedStep → Option (Array DecodedStep)
  | 0, pos, acc =>
    if pos == stepWs.size then some acc.reverse.toArray else none
  | k + 1, pos, acc =>
    if h3 : pos + 3 < stepWs.size then
      let raw : RawRecord :=
        ⟨stepWs[pos], stepWs[pos + 1], stepWs[pos + 2], stepWs[pos + 3]⟩
      let hdr := StepHeader.ofRaw raw
      let np := hdr.nPrem.toNat
      let na := hdr.nArg.toNat
      let premStart := pos + 4
      let argStart := premStart + np
      let nextPos := argStart + na
      if nextPos ≤ stepWs.size then
        let prems := stepWs.extract premStart argStart
        let args := stepWs.extract argStart nextPos
        decodeStepsAux stepWs k nextPos (⟨hdr, prems, args⟩ :: acc)
      else
        none
    else
      none

/-- Decode `nSteps` proof steps consuming the exact `stepWs` array. -/
def decodeSteps? (stepWs : Array UInt32) (nSteps : Nat) : Option (Array DecodedStep) :=
  decodeStepsAux stepWs nSteps 0 []

/-- Encode one `DecodedStep` into its `4 + nPrem + nArg` `u32` words. -/
def encodeStepWords (s : DecodedStep) : List UInt32 :=
  s.toStepRec.toWords

/-- Encode an array of `DecodedStep`s into the flat `CERT.STEP` `u32` word array. -/
def encodeStepsWords (steps : Array DecodedStep) : Array UInt32 :=
  (steps.toList.flatMap encodeStepWords).toArray

/-- Decode a complete `CPC1` `PROB` byte stream into `SundanceProb`. -/
def decodeProbBytes? (bs : List UInt8) : Option SundanceProb := do
  let hdrWs ← decodeU32Array? bs 0 probHeaderWords
  let hdr ← ProbHeader.ofWords? hdrWs
  if !hdr.headerValid then none
  let lay := hdr.layout
  if hdr.probBytes.toNat != lay.totalBytes then none
  if bs.length != lay.totalBytes then none
  let sorts   ← decodeSortRecs? bs lay.sortOff hdr.nSorts.toNat
  let syms    ← decodeSymRecs? bs lay.symOff hdr.nSyms.toNat
  let nodes   ← decodeNodeRecs? bs lay.nodeOff hdr.nNodes.toNat
  let pool    ← decodeU32Array? bs lay.poolOff hdr.nPool.toNat
  let lits    ← decodeU64Array? bs lay.litOff hdr.nLit.toNat
  let asserts ← decodeU32Array? bs lay.assertOff hdr.nAsserts.toNat
  let lemmas  ← decodeU32Array? bs lay.lemmaOff hdr.nLemmas.toNat
  let dtRaw   ← decodeU32Array? bs lay.dtOff hdr.nDt.toNat
  let dts     ← decodeDtTable? dtRaw
  some { hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dtRaw, dts }

/-- Strict canonical `CPC1` `PROB` byte decoder (enforcing zero-padding & `SymRec.arityValid`
via `Cpc.Wire.decodeProb`, closing `S4-22`). -/
def decodeProbBytesStrict? (bs : List UInt8) : Option SundanceProb :=
  decodeProb bs >>= SundanceProb.ofProb?

/-- Encode a `SundanceProb` into canonical 8B-aligned `CPC1` `PROB` bytes. -/
def encodeProbBytes (p : SundanceProb) : List UInt8 :=
  p.toProb.toBytes

/-- Construct a well-sized `SundanceProb` from component arrays, computing `ProbHeader` sizes. -/
def mkSundanceProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32) (lits : Array UInt64) (asserts lemmas : Array TermId)
    (dts : Array DtDeclWire := #[]) : SundanceProb :=
  let dtRaw := encodeDtTable dts
  let hdr0 : ProbHeader :=
    { nSorts    := UInt32.ofNat sorts.size
      nSyms     := UInt32.ofNat syms.size
      nNodes    := UInt32.ofNat nodes.size
      nPool     := UInt32.ofNat pool.size
      nLit      := UInt32.ofNat lits.size
      nAsserts  := UInt32.ofNat asserts.size
      nLemmas   := UInt32.ofNat lemmas.size
      nDt       := UInt32.ofNat dtRaw.size
      probBytes := 0
      romBytes  := 0 }
  let hdr := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes }
  { hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dtRaw, dts }

/-- Decode a complete `eLRAT+` / `CPC1` `CERT` byte stream into `SundanceCert`. -/
def decodeCertBytes? (bs : List UInt8) : Option SundanceCert := do
  let hdrWs ← decodeU32Array? bs 0 certHeaderWords
  let hdr ← CertHeader.ofWords? hdrWs
  if !hdr.headerValid then none
  let lay := hdr.layout
  if bs.length != lay.totalBytes then none
  let sortsX ← decodeSortRecs? bs lay.sortXOff hdr.nSortsX.toNat
  let symsX  ← decodeSymRecs? bs lay.symXOff hdr.nSymsX.toNat
  let nodesX ← decodeNodeRecs? bs lay.nodeXOff hdr.nNodesX.toNat
  let poolX  ← decodeU32Array? bs lay.poolXOff hdr.nPoolX.toNat
  let litX   ← decodeU64Array? bs lay.litXOff hdr.nLitX.toNat
  let stepWs ← decodeU32Array? bs lay.stepOff hdr.stepWords.toNat
  let steps  ← decodeSteps? stepWs hdr.nSteps.toNat
  let aux := sliceBytes bs lay.auxOff hdr.auxBytes.toNat
  some { hdr, sortsX, symsX, nodesX, poolX, litX, steps, aux }

/-- Strict canonical `CPCP` `CERT` byte decoder (enforcing zero-padding, `scratchBytes % 8 == 0`,
`opc != 0`, and `SymRec.arityValid` via `Cpc.Wire.decodeCert`, closing `S4-22`). -/
def decodeCertBytesStrict? (bs : List UInt8) : Option SundanceCert :=
  (decodeCert bs).map SundanceCert.ofCert

/-- Encode a `SundanceCert` into canonical 8B-aligned `CPCP` `CERT` bytes. -/
def encodeCertBytes (c : SundanceCert) : List UInt8 :=
  c.toCert.toBytes

/-- Construct a well-sized `SundanceCert` from component arrays, computing `CertHeader` sizes. -/
def mkSundanceCert (sortsX : Array SortRec) (symsX : Array SymRec) (nodesX : Array NodeRec)
    (poolX : Array UInt32) (litX : Array UInt64) (steps : Array DecodedStep)
    (aux : List UInt8) (maxDepth scratchBytes : UInt32 := 0) : SundanceCert :=
  let stepWs := encodeStepsWords steps
  let hdr : CertHeader :=
    { nSortsX      := UInt32.ofNat sortsX.size
      nSymsX       := UInt32.ofNat symsX.size
      nNodesX      := UInt32.ofNat nodesX.size
      nPoolX       := UInt32.ofNat poolX.size
      nLitX        := UInt32.ofNat litX.size
      nSteps       := UInt32.ofNat steps.size
      stepWords    := UInt32.ofNat stepWs.size
      maxDepth     := maxDepth
      scratchBytes := scratchBytes
      auxBytes     := UInt32.ofNat aux.length }
  { hdr, sortsX, symsX, nodesX, poolX, litX, steps, aux }

/-! ## 4. Sub-Checker Argument Extractors & `work` Buffer Layout -/

/-- Extract `SubCcArgs` from a `StepOp.subCc` step's `args` array. -/
def DecodedStep.subCcArgs? (s : DecodedStep) : Option SubCcArgs :=
  if h : s.args.size = 4 then
    some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, s.args[3].toNat⟩
  else none

/-- Extract `SubLfkArgs` from a `StepOp.subLfk` step's `args` array (`flags ∈ {0, 1}`). -/
def DecodedStep.subLfkArgs? (s : DecodedStep) : Option SubLfkArgs :=
  if h : s.args.size = 4 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, s.args[3].toNat, false⟩
    else if s.hdr.flags == 1 && s.args[3] == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, 0, true⟩
    else none
  else none

/-- Extract `SubBvpArgs` from a `StepOp.subBvp` step (`flags == 0`). -/
def DecodedStep.subBvpArgs? (s : DecodedStep) : Option SubBvpArgs :=
  if h : s.args.size = 4 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, s.args[3].toNat⟩
    else none
  else none

/-- Extract `SubLiaBbArgs` from a `StepOp.subLia` step (`flags == 0` active; `flags == 1`
reserved for `GrindCheckers.Cutsat`). -/
def DecodedStep.subLiaBbArgs? (s : DecodedStep) : Option SubLiaBbArgs :=
  if h : s.args.size = 3 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat⟩
    else none
  else none

/-- Extract `SubArtArgs` from a `StepOp.subArt` step (`flags == 0`). -/
def DecodedStep.subArtArgs? (s : DecodedStep) : Option SubArtArgs :=
  if h : s.args.size = 2 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat⟩
    else none
  else none

/-- Extract `SubLratArgs` from a `StepOp.subLrat` step (`flags == 0`). -/
def DecodedStep.subLratArgs? (s : DecodedStep) : Option SubLratArgs :=
  if h : s.args.size = 6 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat,
            s.args[3].toNat, s.args[4].toNat, s.args[5].toNat⟩
    else none
  else none

/-- Deterministic zero-allocation `work` buffer carve-up for `sundance_check_bytes`:
`[SundanceCheckState (128B) | fact_term | scope | lit_map | sub_work]`. -/
structure SundanceWorkLayout where
  factOff    : Nat
  scopeOff   : Nat
  litMapOff  : Nat
  subWorkOff : Nat
  totalBytes : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Compute the 8B-aligned `work` layout for `sundance_check_bytes`. -/
def computeSundanceWorkLayout (nSteps maxDepth maxLits subWorkBytes : Nat) :
    SundanceWorkLayout :=
  let factOff    := sundanceStateHeaderBytes
  let scopeOff   := align8 (factOff + nSteps * 4)
  let litMapOff  := align8 (scopeOff + maxDepth * scopeEntryBytes)
  let subWorkOff := align8 (litMapOff + maxLits * litMapEntryBytes)
  let totalBytes := align8 (subWorkOff + subWorkBytes)
  { factOff, scopeOff, litMapOff, subWorkOff, totalBytes }

end LeanQbe.T.Examples.Sundance.Ref

end
