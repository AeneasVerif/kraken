/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# `CPC1` Binary Wire Decoders, Serializers, and Exact Round-Trip (`Cpc.Wire.Decode`)

Total, linear-time (`O(|bytes|)`), `O(1)`-stack binary decoders and canonical serializers for
`CPC1` (`PROB`, `in0 = PROB ‖ ROM`, and `CERT`) buffers per Ruling 2 of
`final_cpc_phased_plan_fable.md`:
1. `Prob`, `StepRec`, and `Cert` decoded record representations + `WellFramed` invariants.
2. `Prob.toBytes` / `Cert.toBytes` canonical serializers and fail-closed decoders
   `decodeProb`, `splitIn0`, and `decodeCert` (enforcing magic/version/reserved headers,
   8-byte section alignment with zero-byte padding, valid record tags, and exact byte/word bounds).
3. Complete two-way `<= std3` round-trip theorems (`decodeProb_toBytes`, `toBytes_of_decodeProb`,
   `decodeProb_eq_some_iff`, `splitIn0_append`, `eq_append_of_splitIn0`, `decodeCert_toBytes`,
   `toBytes_of_decodeCert`, `decodeCert_eq_some_iff`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Linear-Time, `O(1)`-Stack List & Byte-Chunk Combinators -/

/-- Number of zero-padding bytes (`0..7`) needed to round `byteLen` up to `align8 byteLen`. -/
def pad8Count (byteLen : Nat) : Nat :=
  align8 byteLen - byteLen

/-- Canonical `0x00` padding byte list rounding `byteLen` up to an 8-byte boundary. -/
def zeroPadBytes (byteLen : Nat) : List UInt8 :=
  List.replicate (pad8Count byteLen) 0

/-- Tail-recursively consume `pad` bytes from `bs`, failing closed if fewer bytes remain or any
consumed padding byte is non-zero. -/
def consumeZeroBytes : Nat → List UInt8 → Option (List UInt8)
  | 0, bs => some bs
  | _ + 1, [] => none
  | p + 1, b :: bs =>
    if b == 0 then consumeZeroBytes p bs else none

/-- Tail-recursive worker for `splitAtExact`. -/
def splitAtExactLoop {α : Type} : Nat → List α → List α → Option (List α × List α)
  | 0, bs, acc => some (acc.reverse, bs)
  | _ + 1, [], _ => none
  | k + 1, b :: bs, acc => splitAtExactLoop k bs (b :: acc)

/-- Split `bs` into `(prefix, suffix)` where `prefix.length = k` in `O(k)` time and `O(1)` stack,
returning `none` if `bs.length < k`. -/
def splitAtExact {α : Type} (k : Nat) (bs : List α) : Option (List α × List α) :=
  splitAtExactLoop k bs []

/-- Specification form of fixed-chunk list concatenation. -/
def encodeChunksSpec {α : Type} (enc : α → List UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => enc x ++ encodeChunksSpec enc xs

/-- Tail-recursive `O(N)`-time, `O(1)`-stack worker for `encodeChunks`. -/
def encodeChunksLoop {α : Type} (enc : α → List UInt8) : List α → List UInt8 → List UInt8
  | [], acc => acc.reverse
  | x :: xs, acc => encodeChunksLoop enc xs ((enc x).reverseAux acc)

/-- Encode `xs` by concatenating `enc x` for each element in `O(N)` time and `O(1)` stack. -/
def encodeChunks {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeChunksLoop enc xs []

/-- Tail-recursive `O(N)`-time, `O(1)`-stack worker for `decodeChunks`. -/
def decodeChunksLoop {α : Type} (k : Nat) (dec : List UInt8 → Option α) :
    Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match splitAtExact k bs with
    | none => none
    | some (chunk, rest) =>
      match dec chunk with
      | none => none
      | some x => decodeChunksLoop k dec n rest (x :: acc)

/-- Decode `n` consecutive `k`-byte chunks from `bs` in `O(n * k)` time and `O(1)` stack. -/
def decodeChunks {α : Type} (k : Nat) (dec : List UInt8 → Option α)
    (n : Nat) (bs : List UInt8) : Option (List α × List UInt8) :=
  decodeChunksLoop k dec n bs []

/-- Encode a `List α` of `k`-byte items followed by 8-byte alignment zero-padding. -/
def encodeAlignedChunks {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeChunks enc xs ++ zeroPadBytes (xs.length * k)

/-- Decode `n` `k`-byte items followed by `pad8Count (n * k)` zero-padding bytes. -/
def decodeAlignedChunks {α : Type} (k : Nat) (dec : List UInt8 → Option α)
    (n : Nat) (bs : List UInt8) : Option (List α × List UInt8) :=
  match decodeChunks k dec n bs with
  | none => none
  | some (xs, rest1) =>
    match consumeZeroBytes (pad8Count (n * k)) rest1 with
    | none => none
    | some rest2 => some (xs, rest2)

/-! ## 2. Decoded `Prob`, `StepRec`, and `Cert` Structures -/

/-- Decoded `CPC1` problem (`PROB`) sections (Ruling 2). -/
structure Prob where
  header  : ProbHeader
  sorts   : Array SortRec
  syms    : Array SymRec
  nodes   : Array NodeRec
  pool    : Array UInt32
  lits    : Array UInt64
  asserts : Array TermId
  lemmas  : Array TermId
  dt      : Array UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Decoded variable-length `CERT.STEP` record: 16-byte `StepHeader` + `prems` + `args`. -/
structure StepRec where
  header : StepHeader
  prems  : Array FactId
  args   : Array UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Decoded `CPCP` certificate (`CERT`) sections (Ruling 2). -/
structure Cert where
  header : CertHeader
  sortsX : Array SortRec
  symsX  : Array SymRec
  nodesX : Array NodeRec
  poolX  : Array UInt32
  litsX  : Array UInt64
  steps  : Array StepRec
  aux    : List UInt8
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Serialize a `StepHeader` to its 4 `UInt32` words. -/
def StepHeader.toWordsList (h : StepHeader) : List UInt32 :=
  let raw := h.toRaw
  [raw.w0, raw.w1, raw.w2, raw.w3]

/-- Serialize a `StepRec` to its flat `u32` stream representation (`4 + nPrem + nArg` words). -/
def StepRec.toWords (s : StepRec) : List UInt32 :=
  s.header.toWordsList ++ s.prems.toList ++ s.args.toList

/-- Framing check on a `StepRec`: nonzero opcode (`0x0000` is invalid per Ruling 2) and
header counts matching the payload array sizes. -/
def StepRec.frameValidB (s : StepRec) : Bool :=
  s.header.opc != 0 &&
  s.prems.size == s.header.nPrem.toNat &&
  s.args.size == s.header.nArg.toNat

/-- Specification form of `CERT.STEP` word-stream serialization. -/
def encodeStepsSpec : List StepRec → List UInt32
  | [] => []
  | s :: ss => s.toWords ++ encodeStepsSpec ss

/-- Tail-recursive `O(N)`-time, `O(1)`-stack worker for `encodeSteps`. -/
def encodeStepsLoop : List StepRec → List UInt32 → List UInt32
  | [], acc => acc.reverse
  | s :: ss, acc => encodeStepsLoop ss (s.toWords.reverseAux acc)

/-- Serialize a list of `StepRec`s to the flat `CERT.STEP` `u32` word stream. -/
def encodeSteps (ss : List StepRec) : List UInt32 :=
  encodeStepsLoop ss []

/-- Tail-recursive `O(N)`-time, `O(1)`-stack decoder for `n` steps from a `CERT.STEP` word stream,
requiring exact consumption of all `ws` words. -/
def decodeStepsLoop : Nat → List UInt32 → List StepRec → Option (List StepRec)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, [_], _ => none
  | _ + 1, [_, _], _ => none
  | _ + 1, [_, _, _], _ => none
  | n + 1, w0 :: w1 :: w2 :: w3 :: rest, acc =>
    let hdr := StepHeader.ofRaw ⟨w0, w1, w2, w3⟩
    if hdr.opc == 0 then
      none
    else
      match splitAtExact hdr.nPrem.toNat rest with
      | none => none
      | some (premList, rest1) =>
        match splitAtExact hdr.nArg.toNat rest1 with
        | none => none
        | some (argList, rest2) =>
          let step : StepRec :=
            { header := hdr, prems := premList.toArray, args := argList.toArray }
          decodeStepsLoop n rest2 (step :: acc)

/-- Decode exactly `n` variable-length `StepRec`s from `ws`, rejecting trailing leftover words. -/
def decodeSteps (n : Nat) (ws : List UInt32) : Option (List StepRec) :=
  decodeStepsLoop n ws []

/-! ## 3. Framing Invariants, Serializers, and Fail-Closed Decoders -/

/-- Computable binary-framing invariant on `Prob` (header validity, section counts, `probBytes`,
and 24-bit symbol arity bounds). -/
def Prob.wellFramedB (p : Prob) : Bool :=
  p.header.headerValid &&
  p.sorts.size == p.header.nSorts.toNat &&
  p.syms.size == p.header.nSyms.toNat &&
  p.nodes.size == p.header.nNodes.toNat &&
  p.pool.size == p.header.nPool.toNat &&
  p.lits.size == p.header.nLit.toNat &&
  p.asserts.size == p.header.nAsserts.toNat &&
  p.lemmas.size == p.header.nLemmas.toNat &&
  p.dt.size == p.header.nDt.toNat &&
  p.header.probBytes.toNat == p.header.layout.totalBytes &&
  p.syms.toList.all (fun r => SymRec.arityValid r.arity)

/-- Binary-framing proposition on `Prob`. -/
def Prob.WellFramed (p : Prob) : Prop :=
  p.wellFramedB = true

/-- Computable binary-framing invariant on `Cert` (header validity, 8-byte-aligned `scratchBytes`,
section counts, `stepWords`, `auxBytes`, 24-bit symbol arities, and per-step framing). -/
def Cert.wellFramedB (c : Cert) : Bool :=
  c.header.headerValid &&
  c.header.scratchBytes.toNat % 8 == 0 &&
  c.sortsX.size == c.header.nSortsX.toNat &&
  c.symsX.size == c.header.nSymsX.toNat &&
  c.nodesX.size == c.header.nNodesX.toNat &&
  c.poolX.size == c.header.nPoolX.toNat &&
  c.litsX.size == c.header.nLitX.toNat &&
  c.steps.size == c.header.nSteps.toNat &&
  (encodeSteps c.steps.toList).length == c.header.stepWords.toNat &&
  c.aux.length == c.header.auxBytes.toNat &&
  c.symsX.toList.all (fun r => SymRec.arityValid r.arity) &&
  c.steps.toList.all StepRec.frameValidB

/-- Binary-framing proposition on `Cert`. -/
def Cert.WellFramed (c : Cert) : Prop :=
  c.wellFramedB = true

/-- Canonical `CPC1` serializer for `Prob` (`List UInt8`). -/
def Prob.toBytes (p : Prob) : List UInt8 :=
  encodeChunks u32ToBytesLE p.header.toWords.toList ++
  encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList ++
  encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
  encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
  encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
  encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
  encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
  encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
  encodeAlignedChunks 4 u32ToBytesLE p.dt.toList

/-- Canonical `CPC1` serializer for `Prob` (`ByteArray`). -/
def Prob.toByteArray (p : Prob) : ByteArray :=
  ByteArray.mk p.toBytes.toArray

/-- Canonical `CPCP` serializer for `Cert` (`List UInt8`). -/
def Cert.toBytes (c : Cert) : List UInt8 :=
  let stepWords := encodeSteps c.steps.toList
  encodeChunks u32ToBytesLE c.header.toWords.toList ++
  encodeAlignedChunks recordBytes SortRec.toBytesLE c.sortsX.toList ++
  encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList ++
  encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList ++
  encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
  encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
  encodeAlignedChunks 4 u32ToBytesLE stepWords ++
  (c.aux ++ zeroPadBytes c.aux.length)

/-- Canonical `CPCP` serializer for `Cert` (`ByteArray`). -/
def Cert.toByteArray (c : Cert) : ByteArray :=
  ByteArray.mk c.toBytes.toArray

/-- Decode a `Prob` prefix from `bs`, returning `(prob, remainingTailBytes)` and failing closed
on malformed headers, invalid record tags, truncated sections, or non-zero padding bytes. -/
def decodeProbPrefix (bs : List UInt8) : Option (Prob × List UInt8) := do
  let (hdrWords, bs1) ← decodeChunks 4 u32OfBytesLE? probHeaderWords bs
  let hdr ← ProbHeader.ofWords? hdrWords.toArray
  if !hdr.headerValid || hdr.probBytes.toNat != hdr.layout.totalBytes then
    none
  else do
    let (sortsL, bs2)   ← decodeAlignedChunks recordBytes SortRec.ofBytesLE? hdr.nSorts.toNat bs1
    let (symsL, bs3)    ← decodeAlignedChunks recordBytes SymRec.ofBytesLE? hdr.nSyms.toNat bs2
    let (nodesL, bs4)   ← decodeAlignedChunks recordBytes NodeRec.ofBytesLE? hdr.nNodes.toNat bs3
    let (poolL, bs5)    ← decodeAlignedChunks 4 u32OfBytesLE? hdr.nPool.toNat bs4
    let (litsL, bs6)    ← decodeAlignedChunks 8 u64OfBytesLE? hdr.nLit.toNat bs5
    let (assertsL, bs7) ← decodeAlignedChunks 4 u32OfBytesLE? hdr.nAsserts.toNat bs6
    let (lemmasL, bs8)  ← decodeAlignedChunks 4 u32OfBytesLE? hdr.nLemmas.toNat bs7
    let (dtL, bs9)      ← decodeAlignedChunks 4 u32OfBytesLE? hdr.nDt.toNat bs8
    let p : Prob := {
      header  := hdr
      sorts   := sortsL.toArray
      syms    := symsL.toArray
      nodes   := nodesL.toArray
      pool    := poolL.toArray
      lits    := litsL.toArray
      asserts := assertsL.toArray
      lemmas  := lemmasL.toArray
      dt      := dtL.toArray
    }
    some (p, bs9)

/-- Fail-closed `CPC1` `PROB` decoder requiring exact buffer consumption (zero trailing bytes). -/
def decodeProb (bs : List UInt8) : Option Prob :=
  match decodeProbPrefix bs with
  | some (p, []) => some p
  | _ => none

/-- `ByteArray` wrapper for `decodeProb`. -/
def decodeProbBytes (bs : ByteArray) : Option Prob :=
  decodeProb bs.toList

/-- Ruling 2 `in0 = PROB ‖ ROM` splitter & `PROB` decoder (`rom.length == hdr.romBytes`). -/
def splitIn0 (in0 : List UInt8) : Option (Prob × List UInt8) := do
  let (p, rom) ← decodeProbPrefix in0
  if rom.length == p.header.romBytes.toNat then
    some (p, rom)
  else
    none

/-- `ByteArray` wrapper for `splitIn0`. -/
def splitIn0Bytes (in0 : ByteArray) : Option (Prob × ByteArray) :=
  match splitIn0 in0.toList with
  | some (p, rom) => some (p, ByteArray.mk rom.toArray)
  | none => none

/-- Fail-closed `CPCP` `CERT` decoder requiring exact buffer and step-stream consumption. -/
def decodeCert (bs : List UInt8) : Option Cert := do
  let (hdrWords, bs1) ← decodeChunks 4 u32OfBytesLE? certHeaderWords bs
  let hdr ← CertHeader.ofWords? hdrWords.toArray
  if !hdr.headerValid || hdr.scratchBytes.toNat % 8 != 0 then
    none
  else do
    let (sortsXL, bs2) ← decodeAlignedChunks recordBytes SortRec.ofBytesLE? hdr.nSortsX.toNat bs1
    let (symsXL, bs3)  ← decodeAlignedChunks recordBytes SymRec.ofBytesLE? hdr.nSymsX.toNat bs2
    let (nodesXL, bs4) ← decodeAlignedChunks recordBytes NodeRec.ofBytesLE? hdr.nNodesX.toNat bs3
    let (poolXL, bs5)  ← decodeAlignedChunks 4 u32OfBytesLE? hdr.nPoolX.toNat bs4
    let (litsXL, bs6)  ← decodeAlignedChunks 8 u64OfBytesLE? hdr.nLitX.toNat bs5
    let (stepWs, bs7)  ← decodeAlignedChunks 4 u32OfBytesLE? hdr.stepWords.toNat bs6
    let stepsL         ← decodeSteps hdr.nSteps.toNat stepWs
    let (auxBytes, bs8) ← splitAtExact hdr.auxBytes.toNat bs7
    let bs9            ← consumeZeroBytes (pad8Count hdr.auxBytes.toNat) bs8
    match bs9 with
    | [] =>
      some {
        header := hdr
        sortsX := sortsXL.toArray
        symsX  := symsXL.toArray
        nodesX := nodesXL.toArray
        poolX  := poolXL.toArray
        litsX  := litsXL.toArray
        steps  := stepsL.toArray
        aux    := auxBytes
      }
    | _ :: _ => none

/-- `ByteArray` wrapper for `decodeCert`. -/
def decodeCertBytes (bs : ByteArray) : Option Cert :=
  decodeCert bs.toList

end

/-! ## 4. Record-Level & Chunk-Level Round-Trip Lemmas (`<= std3`) -/

public section

private theorem u32_byte0 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toUInt8 = b0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem u32_byte1 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem u32_byte2 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 16).toUInt8 = b2 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem u32_byte3 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 24).toUInt8 = b3 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

theorem toBytesLE_of_u32OfBytesLE? {bs : List UInt8} {x : UInt32}
    (h : u32OfBytesLE? bs = some x) : u32ToBytesLE x = bs := by
  match bs with
  | [b0, b1, b2, b3] =>
    simp only [u32OfBytesLE?, Option.some.injEq] at h
    subst h
    dsimp only [u32ToBytesLE]
    rw [u32_byte0, u32_byte1, u32_byte2, u32_byte3]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [u32OfBytesLE?] at h

private theorem u64_lo_u32 (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem u64_hi_u32 (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

theorem toBytesLE_of_u64OfBytesLE? {bs : List UInt8} {x : UInt64}
    (h : u64OfBytesLE? bs = some x) : u64ToBytesLE x = bs := by
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    simp only [u64OfBytesLE?, bind, Option.bind] at h
    cases hlo : u32OfBytesLE? [b0, b1, b2, b3] with
    | none => simp [hlo] at h
    | some lo =>
      cases hhi : u32OfBytesLE? [b4, b5, b6, b7] with
      | none => simp [hlo, hhi] at h
      | some hi =>
        simp only [hlo, hhi, Option.some.injEq] at h
        subst h
        dsimp only [u64ToBytesLE]
        rw [u64_lo_u32, u64_hi_u32,
          toBytesLE_of_u32OfBytesLE? hlo, toBytesLE_of_u32OfBytesLE? hhi]
        rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [u64OfBytesLE?] at h

theorem toBytesLE_of_rawRecordOfBytesLE? {bs : List UInt8} {r : RawRecord}
    (h : RawRecord.ofBytesLE? bs = some r) : r.toBytesLE = bs := by
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    simp only [RawRecord.ofBytesLE?, bind, Option.bind] at h
    cases hw0 : u32OfBytesLE? [b0, b1, b2, b3] with
    | none => simp [hw0] at h
    | some w0 =>
      cases hw1 : u32OfBytesLE? [b4, b5, b6, b7] with
      | none => simp [hw0, hw1] at h
      | some w1 =>
        cases hw2 : u32OfBytesLE? [b8, b9, b10, b11] with
        | none => simp [hw0, hw1, hw2] at h
        | some w2 =>
          cases hw3 : u32OfBytesLE? [b12, b13, b14, b15] with
          | none => simp [hw0, hw1, hw2, hw3] at h
          | some w3 =>
            simp only [hw0, hw1, hw2, hw3, Option.some.injEq] at h
            subst h
            simp [RawRecord.toBytesLE,
              toBytesLE_of_u32OfBytesLE? hw0, toBytesLE_of_u32OfBytesLE? hw1,
              toBytesLE_of_u32OfBytesLE? hw2, toBytesLE_of_u32OfBytesLE? hw3]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [RawRecord.ofBytesLE?] at h

theorem toUInt32_of_sortKindOfUInt32? {w : UInt32} {k : SortKind}
    (h : SortKind.ofUInt32? w = some k) : k.toUInt32 = w := by
  unfold SortKind.ofUInt32? at h
  split at h <;> cases h <;> rfl

theorem toUInt8_of_symKindOfUInt8? {w : UInt8} {k : SymKind}
    (h : SymKind.ofUInt8? w = some k) : k.toUInt8 = w := by
  unfold SymKind.ofUInt8? at h
  split at h <;> cases h <;> rfl

theorem toUInt16_of_arityCodeOfUInt16? {w : UInt16} {a : ArityCode}
    (h : ArityCode.ofUInt16? w = some a) : a.toUInt16 = w := by
  unfold ArityCode.ofUInt16? at h
  split at h <;> cases h <;> rfl

private theorem recombine_u8_u24 (w : UInt32) :
    w.toUInt8.toUInt32 ||| ((w >>> 8) <<< 8) = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  dsimp
  grind

private theorem recombine_u16_u16 (w : UInt32) :
    w.toUInt16.toUInt32 ||| ((w >>> 16).toUInt16.toUInt32 <<< 16) = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt16.toBitVec_toUInt32, UInt32.toBitVec_toUInt16, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  dsimp
  grind

private theorem shr8_arityValid (w : UInt32) : SymRec.arityValid (w >>> 8) = true := by
  simp only [SymRec.arityValid, decide_eq_true_eq]
  have hlt : w.toNat < 4294967296 := w.toBitVec.isLt
  have hdiv : (w >>> 8).toNat = w.toNat / 256 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change (w >>> 8).toNat < 16777216
  omega

theorem toBytesLE_of_sortRecOfBytesLE? {bs : List UInt8} {r : SortRec}
    (h : SortRec.ofBytesLE? bs = some r) : r.toBytesLE = bs := by
  simp only [SortRec.ofBytesLE?, bind, Option.bind] at h
  cases hraw : RawRecord.ofBytesLE? bs with
  | none => simp [hraw] at h
  | some raw =>
    simp only [hraw, SortRec.ofRaw?, bind, Option.bind] at h
    cases hk : SortKind.ofUInt32? raw.w1 with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Option.some.injEq] at h
      subst h
      have hk' := toUInt32_of_sortKindOfUInt32? hk
      have htoraw : (SortRec.mk raw.w0 k raw.w2 raw.w3).toRaw = raw := by
        cases raw; simp [SortRec.toRaw, hk']
      simp [SortRec.toBytesLE, htoraw, toBytesLE_of_rawRecordOfBytesLE? hraw]

theorem toBytesLE_of_symRecOfBytesLE? {bs : List UInt8} {r : SymRec}
    (h : SymRec.ofBytesLE? bs = some r) :
    r.toBytesLE = bs ∧ SymRec.arityValid r.arity = true := by
  simp only [SymRec.ofBytesLE?, bind, Option.bind] at h
  cases hraw : RawRecord.ofBytesLE? bs with
  | none => simp [hraw] at h
  | some raw =>
    simp only [hraw, SymRec.ofRaw?, bind, Option.bind] at h
    cases hk : SymKind.ofUInt8? raw.w1.toUInt8 with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Option.some.injEq] at h
      subst h
      have hk' := toUInt8_of_symKindOfUInt8? hk
      have htoraw : (SymRec.mk raw.w0 k (raw.w1 >>> 8) raw.w2 raw.w3).toRaw = raw := by
        cases raw
        dsimp only [SymRec.toRaw]
        rw [hk', recombine_u8_u24]
      exact ⟨by simp [SymRec.toBytesLE, htoraw, toBytesLE_of_rawRecordOfBytesLE? hraw],
             shr8_arityValid raw.w1⟩

theorem toBytesLE_of_nodeRecOfBytesLE? {bs : List UInt8} {r : NodeRec}
    (h : NodeRec.ofBytesLE? bs = some r) : r.toBytesLE = bs := by
  simp only [NodeRec.ofBytesLE?, bind, Option.bind] at h
  cases hraw : RawRecord.ofBytesLE? bs with
  | none => simp [hraw] at h
  | some raw =>
    simp only [hraw, NodeRec.ofRaw?, bind, Option.bind] at h
    cases har : ArityCode.ofUInt16? (raw.w2 >>> 16).toUInt16 with
    | none => simp [har] at h
    | some ar =>
      simp only [har, Option.some.injEq] at h
      subst h
      have har' := toUInt16_of_arityCodeOfUInt16? har
      have htoraw : (NodeRec.mk raw.w0 raw.w1 raw.w2.toUInt16 ar raw.w3).toRaw = raw := by
        cases raw
        dsimp only [NodeRec.toRaw]
        rw [har', recombine_u16_u16]
      simp [NodeRec.toBytesLE, htoraw, toBytesLE_of_rawRecordOfBytesLE? hraw]

theorem stepHeader_toRaw_ofRaw (raw : RawRecord) : (StepHeader.ofRaw raw).toRaw = raw := by
  cases raw
  dsimp only [StepHeader.ofRaw, StepHeader.toRaw]
  rw [recombine_u16_u16]

theorem toWords_of_probHeaderOfWords? {ws : Array UInt32} {h : ProbHeader}
    (hd : ProbHeader.ofWords? ws = some h) : h.toWords = ws := by
  unfold ProbHeader.ofWords? at hd
  split at hd
  · rename_i hsz
    simp only [Option.some.injEq] at hd
    subst hd
    rcases ws with ⟨l⟩
    simp only [List.size_toArray] at hsz
    match l with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =>
      rfl
  · simp at hd

theorem toWords_of_certHeaderOfWords? {ws : Array UInt32} {h : CertHeader}
    (hd : CertHeader.ofWords? ws = some h) : h.toWords = ws := by
  unfold CertHeader.ofWords? at hd
  split at hd
  · rename_i hsz
    simp only [Option.some.injEq] at hd
    subst hd
    rcases ws with ⟨l⟩
    simp only [List.size_toArray] at hsz
    match l with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =>
      rfl
  · simp at hd

/-! ### Combinator Round-Trip Lemmas -/

theorem consumeZeroBytes_replicate (p : Nat) (rest : List UInt8) :
    consumeZeroBytes p (List.replicate p 0 ++ rest) = some rest := by
  induction p with
  | zero => rfl
  | succ p ih => simpa [List.replicate_succ, consumeZeroBytes] using ih

theorem eq_replicate_of_consumeZeroBytes {p : Nat} {bs rest : List UInt8}
    (h : consumeZeroBytes p bs = some rest) :
    List.replicate p 0 ++ rest = bs := by
  induction p generalizing bs with
  | zero =>
    simp only [consumeZeroBytes, Option.some.injEq] at h
    subst h
    rfl
  | succ p ih =>
    cases bs with
    | nil => simp [consumeZeroBytes] at h
    | cons b bs' =>
      simp only [consumeZeroBytes] at h
      by_cases hb : b == 0
      · simp only [hb, ↓reduceIte] at h
        have hb0 : b = 0 := eq_of_beq hb
        subst hb0
        simp [List.replicate_succ, ih h]
      · simp [hb] at h

private theorem splitAtExactLoop_append {α : Type} (pre suf acc : List α) :
    splitAtExactLoop pre.length (pre ++ suf) acc = some (acc.reverse ++ pre, suf) := by
  induction pre generalizing acc with
  | nil => simp [splitAtExactLoop]
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, splitAtExactLoop]
    rw [ih (x :: acc)]
    simp [List.reverse_cons, List.append_assoc]

theorem splitAtExact_append {α : Type} {k : Nat} {pre suf : List α} (hlen : pre.length = k) :
    splitAtExact k (pre ++ suf) = some (pre, suf) := by
  subst hlen
  simpa [splitAtExact] using splitAtExactLoop_append pre suf []

private theorem of_splitAtExactLoop {α : Type} {k : Nat} {bs acc out suf : List α}
    (h : splitAtExactLoop k bs acc = some (out, suf)) :
    out.length = acc.length + k ∧ out ++ suf = acc.reverse ++ bs := by
  induction k generalizing bs acc with
  | zero =>
    simp only [splitAtExactLoop, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ k ih =>
    cases bs with
    | nil => simp [splitAtExactLoop] at h
    | cons b bs' =>
      simp only [splitAtExactLoop] at h
      rcases ih h with ⟨hlen, heq⟩
      refine ⟨by simpa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hlen, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using heq

theorem of_splitAtExact {α : Type} {k : Nat} {bs pre suf : List α}
    (h : splitAtExact k bs = some (pre, suf)) :
    pre.length = k ∧ pre ++ suf = bs := by
  rcases of_splitAtExactLoop h with ⟨hlen, heq⟩
  exact ⟨by simpa using hlen, by simpa using heq⟩

private theorem reverse_reverseAux {α : Type} (xs acc : List α) :
    (xs.reverseAux acc).reverse = acc.reverse ++ xs := by
  rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse]

private theorem encodeChunksLoop_eq {α : Type} (enc : α → List UInt8)
    (xs : List α) (acc : List UInt8) :
    encodeChunksLoop enc xs acc = acc.reverse ++ encodeChunksSpec enc xs := by
  induction xs generalizing acc with
  | nil => simp [encodeChunksLoop, encodeChunksSpec]
  | cons x xs ih =>
    simp only [encodeChunksLoop, encodeChunksSpec]
    rw [ih, reverse_reverseAux, List.append_assoc]

theorem encodeChunks_eq_spec {α : Type} (enc : α → List UInt8) (xs : List α) :
    encodeChunks enc xs = encodeChunksSpec enc xs := by
  simpa [encodeChunks] using encodeChunksLoop_eq enc xs []

private theorem decodeChunksLoop_encodeChunksSpec {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (xs : List α) (rest : List UInt8) (acc : List α)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    decodeChunksLoop k dec xs.length (encodeChunksSpec enc xs ++ rest) acc =
      some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => simp [encodeChunksSpec, decodeChunksLoop]
  | cons x xs ih =>
    rcases hchunk x (List.mem_cons_self ..) with ⟨hlen, hdec⟩
    have hrest : ∀ y ∈ xs, (enc y).length = k ∧ dec (enc y) = some y :=
      fun y hy => hchunk y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, encodeChunksSpec, List.append_assoc, decodeChunksLoop]
    rw [splitAtExact_append hlen]
    dsimp only
    rw [hdec]
    dsimp only
    rw [ih (x :: acc) hrest]
    simp [List.reverse_cons, List.append_assoc]

theorem decodeChunks_encodeChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (xs : List α) (rest : List UInt8)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    decodeChunks k dec xs.length (encodeChunks enc xs ++ rest) = some (xs, rest) := by
  rw [encodeChunks_eq_spec]
  simpa [decodeChunks] using decodeChunksLoop_encodeChunksSpec k enc dec xs rest [] hchunk

private theorem of_decodeChunksLoop {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs rest : List UInt8} {acc xs : List α}
    (hallAcc : ∀ x ∈ acc, P x)
    (hd : decodeChunksLoop k dec n bs acc = some (xs, rest)) :
    xs.length = acc.length + n ∧
    (∀ x ∈ xs, P x) ∧
    encodeChunksSpec enc acc.reverse ++ bs = encodeChunksSpec enc xs ++ rest := by
  have encodeSpec_append : ∀ a b : List α,
      encodeChunksSpec enc (a ++ b) = encodeChunksSpec enc a ++ encodeChunksSpec enc b := by
    intro a b
    induction a with
    | nil => simp [encodeChunksSpec]
    | cons x a ih => simp [encodeChunksSpec, ih, List.append_assoc]
  induction n generalizing bs acc with
  | zero =>
    simp only [decodeChunksLoop, Prod.mk.injEq, Option.some.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩
    refine ⟨by simp, ?_, rfl⟩
    intro x hx
    exact hallAcc x (List.mem_reverse.mp hx)
  | succ n ih =>
    simp only [decodeChunksLoop] at hd
    cases hsp : splitAtExact k bs with
    | none => simp [hsp] at hd
    | some pair =>
      rcases pair with ⟨chunk, bs'⟩
      simp only [hsp] at hd
      cases hdec : dec chunk with
      | none => simp [hdec] at hd
      | some x =>
        simp only [hdec] at hd
        rcases of_splitAtExact hsp with ⟨_, hcat⟩
        rcases hinv chunk x hdec with ⟨henc, hpx⟩
        have hallAcc' : ∀ y ∈ x :: acc, P y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hpx
          · exact hallAcc y hy
        rcases ih hallAcc' hd with ⟨hlen, hallXs, hbytes⟩
        refine ⟨by simpa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hlen,
                hallXs, ?_⟩
        rw [← hcat, ← henc]
        have hrev : encodeChunksSpec enc (x :: acc).reverse =
            encodeChunksSpec enc acc.reverse ++ enc x := by
          rw [List.reverse_cons, encodeSpec_append]
          simp [encodeChunksSpec]
        rw [← List.append_assoc, ← hrev, hbytes]

theorem of_decodeChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs rest : List UInt8} {xs : List α}
    (hd : decodeChunks k dec n bs = some (xs, rest)) :
    xs.length = n ∧ (∀ x ∈ xs, P x) ∧ encodeChunks enc xs ++ rest = bs := by
  rcases of_decodeChunksLoop k enc dec P hinv (acc := []) (by simp) hd with ⟨hlen, hall, hbytes⟩
  rw [encodeChunks_eq_spec]
  exact ⟨by simpa using hlen, hall, by simpa [encodeChunksSpec] using hbytes.symm⟩

theorem decodeAlignedChunks_encodeAlignedChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (xs : List α) (rest : List UInt8)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    decodeAlignedChunks k dec xs.length (encodeAlignedChunks k enc xs ++ rest) =
      some (xs, rest) := by
  unfold decodeAlignedChunks encodeAlignedChunks zeroPadBytes
  rw [List.append_assoc, decodeChunks_encodeChunks k enc dec xs _ hchunk]
  simp [consumeZeroBytes_replicate]

theorem of_decodeAlignedChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs rest : List UInt8} {xs : List α}
    (hd : decodeAlignedChunks k dec n bs = some (xs, rest)) :
    xs.length = n ∧ (∀ x ∈ xs, P x) ∧ encodeAlignedChunks k enc xs ++ rest = bs := by
  unfold decodeAlignedChunks at hd
  cases hdec : decodeChunks k dec n bs with
  | none => simp [hdec] at hd
  | some pair =>
    rcases pair with ⟨ys, rest1⟩
    simp only [hdec] at hd
    cases hpad : consumeZeroBytes (pad8Count (n * k)) rest1 with
    | none => simp [hpad] at hd
    | some rest2 =>
      simp only [hpad, Prod.mk.injEq, Option.some.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      rcases of_decodeChunks k enc dec P hinv hdec with ⟨hlen, hall, hbytes⟩
      have hpadEq := eq_replicate_of_consumeZeroBytes hpad
      refine ⟨hlen, hall, ?_⟩
      unfold encodeAlignedChunks zeroPadBytes
      rw [hlen, List.append_assoc, hpadEq, hbytes]

/-! ### Step-Stream Round-Trip Lemmas -/

private theorem encodeStepsLoop_eq (ss : List StepRec) (acc : List UInt32) :
    encodeStepsLoop ss acc = acc.reverse ++ encodeStepsSpec ss := by
  induction ss generalizing acc with
  | nil => simp [encodeStepsLoop, encodeStepsSpec]
  | cons s ss ih =>
    simp only [encodeStepsLoop, encodeStepsSpec]
    rw [ih, reverse_reverseAux, List.append_assoc]

theorem encodeSteps_eq_spec (ss : List StepRec) :
    encodeSteps ss = encodeStepsSpec ss := by
  simpa [encodeSteps] using encodeStepsLoop_eq ss []

private theorem decodeStepsLoop_encodeStepsSpec (ss : List StepRec) (acc : List StepRec)
    (hvalid : ∀ s ∈ ss, s.frameValidB = true) :
    decodeStepsLoop ss.length (encodeStepsSpec ss) acc = some (acc.reverse ++ ss) := by
  induction ss generalizing acc with
  | nil => simp [encodeStepsSpec, decodeStepsLoop]
  | cons s ss ih =>
    have hs : s.frameValidB = true := hvalid s (List.mem_cons_self ..)
    have hrest : ∀ t ∈ ss, t.frameValidB = true :=
      fun t ht => hvalid t (List.mem_cons_of_mem _ ht)
    simp only [StepRec.frameValidB, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
    rcases hs with ⟨⟨hopc, hprem⟩, harg⟩
    rcases s with ⟨hdr, prems, args⟩
    simp only [List.length_cons, encodeStepsSpec, StepRec.toWords, StepHeader.toWordsList,
      List.cons_append, List.nil_append, List.append_assoc, decodeStepsLoop]
    rw [StepHeader.ofRaw_toRaw]
    have hopcFalse : (hdr.opc == 0) = false := beq_eq_false_iff_ne.mpr hopc
    rw [hopcFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpremLen : prems.toList.length = hdr.nPrem.toNat := by simpa using hprem
    have hargLen : args.toList.length = hdr.nArg.toNat := by simpa using harg
    rw [splitAtExact_append hpremLen]
    dsimp only
    rw [splitAtExact_append hargLen]
    dsimp only
    rw [Array.toArray_toList, Array.toArray_toList, ih (⟨hdr, prems, args⟩ :: acc) hrest]
    simp [List.reverse_cons, List.append_assoc]

theorem decodeSteps_encodeSteps (ss : List StepRec)
    (hvalid : ∀ s ∈ ss, s.frameValidB = true) :
    decodeSteps ss.length (encodeSteps ss) = some ss := by
  rw [encodeSteps_eq_spec]
  simpa [decodeSteps] using decodeStepsLoop_encodeStepsSpec ss [] hvalid

private theorem of_decodeStepsLoop {n : Nat} {ws : List UInt32} {acc ss : List StepRec}
    (hallAcc : ∀ s ∈ acc, s.frameValidB = true)
    (hd : decodeStepsLoop n ws acc = some ss) :
    ss.length = acc.length + n ∧
    (∀ s ∈ ss, s.frameValidB = true) ∧
    encodeStepsSpec acc.reverse ++ ws = encodeStepsSpec ss := by
  have encodeStepsSpec_append : ∀ a b : List StepRec,
      encodeStepsSpec (a ++ b) = encodeStepsSpec a ++ encodeStepsSpec b := by
    intro a b
    induction a with
    | nil => simp [encodeStepsSpec]
    | cons s a ih => simp [encodeStepsSpec, ih, List.append_assoc]
  induction n generalizing ws acc with
  | zero =>
    cases ws with
    | nil =>
      simp only [decodeStepsLoop, Option.some.injEq] at hd
      subst hd
      refine ⟨by simp, ?_, List.append_nil _⟩
      intro s hs
      exact hallAcc s (List.mem_reverse.mp hs)
    | cons _ _ => simp [decodeStepsLoop] at hd
  | succ n ih =>
    match ws with
    | [] | [_] | [_, _] | [_, _, _] => simp [decodeStepsLoop] at hd
    | w0 :: w1 :: w2 :: w3 :: rest =>
      simp only [decodeStepsLoop] at hd
      let hdr := StepHeader.ofRaw ⟨w0, w1, w2, w3⟩
      by_cases hopc : hdr.opc == 0
      · simp [hdr, hopc] at hd
      · simp only [hdr, hopc, Bool.false_eq_true, ↓reduceIte] at hd
        cases hsp1 : splitAtExact (StepHeader.ofRaw ⟨w0, w1, w2, w3⟩).nPrem.toNat rest with
        | none => simp [hsp1] at hd
        | some p1 =>
          rcases p1 with ⟨premList, rest1⟩
          simp only [hsp1] at hd
          cases hsp2 : splitAtExact (StepHeader.ofRaw ⟨w0, w1, w2, w3⟩).nArg.toNat rest1 with
          | none => simp [hsp2] at hd
          | some p2 =>
            rcases p2 with ⟨argList, rest2⟩
            simp only [hsp2] at hd
            rcases of_splitAtExact hsp1 with ⟨hplen, hpcat⟩
            rcases of_splitAtExact hsp2 with ⟨halen, hacat⟩
            let step : StepRec :=
              { header := hdr, prems := premList.toArray, args := argList.toArray }
            have hstepValid : step.frameValidB = true := by
              have hopcNe : hdr.opc ≠ 0 := fun h0 => hopc (beq_iff_eq.mpr h0)
              simp [step, hdr, StepRec.frameValidB, hopcNe, hplen, halen]
            have hallAcc' : ∀ t ∈ step :: acc, t.frameValidB = true := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hstepValid
              · exact hallAcc t ht
            rcases ih hallAcc' hd with ⟨hlen, hallSs, hwords⟩
            refine ⟨by simpa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hlen,
                    hallSs, ?_⟩
            have htoWords : step.toWords = [w0, w1, w2, w3] ++ premList ++ argList := by
              have hraw := stepHeader_toRaw_ofRaw ⟨w0, w1, w2, w3⟩
              simp [step, hdr, StepRec.toWords, StepHeader.toWordsList, hraw]
            have hwsEq : w0 :: w1 :: w2 :: w3 :: rest = step.toWords ++ rest2 := by
              rw [htoWords, ← hpcat, ← hacat]
              simp [List.append_assoc]
            rw [hwsEq]
            have hrev : encodeStepsSpec (step :: acc).reverse =
                encodeStepsSpec acc.reverse ++ step.toWords := by
              rw [List.reverse_cons, encodeStepsSpec_append]
              simp [encodeStepsSpec]
            rw [← List.append_assoc, ← hrev, hwords]

theorem of_decodeSteps {n : Nat} {ws : List UInt32} {ss : List StepRec}
    (hd : decodeSteps n ws = some ss) :
    ss.length = n ∧ (∀ s ∈ ss, s.frameValidB = true) ∧ encodeSteps ss = ws := by
  rcases of_decodeStepsLoop (acc := []) (by simp) hd with ⟨hlen, hall, hwords⟩
  rw [encodeSteps_eq_spec]
  exact ⟨by simpa using hlen, hall, by simpa [encodeStepsSpec] using hwords.symm⟩

/-! ## 5. Main `Prob`, `in0`, and `Cert` Two-Way Round-Trip Theorems (`<= std3`) -/

theorem decodeProbPrefix_toBytes {p : Prob} (hwf : p.WellFramed) (rest : List UInt8) :
    decodeProbPrefix (p.toBytes ++ rest) = some (p, rest) := by
  unfold Prob.WellFramed Prob.wellFramedB at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhdr, hsorts⟩, hsyms⟩, hnodes⟩, hpool⟩, hlits⟩,
    hasserts⟩, hlemmas⟩, hdt⟩, hbytes⟩, hsymAr⟩
  unfold decodeProbPrefix Prob.toBytes
  simp only [List.append_assoc]
  have hhdrChunk : ∀ x ∈ p.header.toWords.toList,
      (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
    fun x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
  have hhdrLen : p.header.toWords.toList.length = probHeaderWords := by
    simpa using ProbHeader.toWords_size p.header
  rw [← hhdrLen, decodeChunks_encodeChunks 4 u32ToBytesLE u32OfBytesLE? _ _ hhdrChunk]
  simp only [bind, Option.bind, Array.toArray_toList, ProbHeader.ofWords?_toWords]
  have hcond : (!p.header.headerValid ||
      p.header.probBytes.toNat != p.header.layout.totalBytes) = false := by
    simp [hhdr, hbytes]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hSortC : ∀ r ∈ p.sorts.toList,
      r.toBytesLE.length = recordBytes ∧ SortRec.ofBytesLE? r.toBytesLE = some r :=
    fun r _ => ⟨rfl, SortRec.ofBytesLE?_toBytesLE r⟩
  have hSymC : ∀ r ∈ p.syms.toList,
      r.toBytesLE.length = recordBytes ∧ SymRec.ofBytesLE? r.toBytesLE = some r :=
    fun r hr => ⟨rfl, SymRec.ofBytesLE?_toBytesLE r (hsymAr r hr)⟩
  have hNodeC : ∀ r ∈ p.nodes.toList,
      r.toBytesLE.length = recordBytes ∧ NodeRec.ofBytesLE? r.toBytesLE = some r :=
    fun r _ => ⟨rfl, NodeRec.ofBytesLE?_toBytesLE r⟩
  have hU32C : ∀ (xs : List UInt32), ∀ x ∈ xs,
      (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
    fun _ x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
  have hU64C : ∀ x ∈ p.lits.toList,
      (u64ToBytesLE x).length = 8 ∧ u64OfBytesLE? (u64ToBytesLE x) = some x :=
    fun x _ => ⟨rfl, u64OfBytesLE?_toBytesLE x⟩
  have hsortsL : p.sorts.toList.length = p.header.nSorts.toNat := by simpa using hsorts
  have hsymsL : p.syms.toList.length = p.header.nSyms.toNat := by simpa using hsyms
  have hnodesL : p.nodes.toList.length = p.header.nNodes.toNat := by simpa using hnodes
  have hpoolL : p.pool.toList.length = p.header.nPool.toNat := by simpa using hpool
  have hlitsL : p.lits.toList.length = p.header.nLit.toNat := by simpa using hlits
  have hassertsL : p.asserts.toList.length = p.header.nAsserts.toNat := by simpa using hasserts
  have hlemmasL : p.lemmas.toList.length = p.header.nLemmas.toNat := by simpa using hlemmas
  have hdtL : p.dt.toList.length = p.header.nDt.toNat := by simpa using hdt
  rw [← hsortsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hSortC]
  dsimp only
  rw [← hsymsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hSymC]
  dsimp only
  rw [← hnodesL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hNodeC]
  dsimp only
  rw [← hpoolL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ (hU32C _)]
  dsimp only
  rw [← hlitsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hU64C]
  dsimp only
  rw [← hassertsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ (hU32C _)]
  dsimp only
  rw [← hlemmasL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ (hU32C _)]
  dsimp only
  rw [← hdtL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ (hU32C _)]

theorem of_decodeProbPrefix {bs rest : List UInt8} {p : Prob}
    (hd : decodeProbPrefix bs = some (p, rest)) :
    p.WellFramed ∧ p.toBytes ++ rest = bs := by
  unfold decodeProbPrefix at hd
  simp only [bind, Option.bind] at hd
  cases hc0 : decodeChunks 4 u32OfBytesLE? probHeaderWords bs with
  | none => simp [hc0] at hd
  | some p0 =>
    rcases p0 with ⟨hdrWords, bs1⟩
    simp only [hc0] at hd
    cases hhdrOpt : ProbHeader.ofWords? hdrWords.toArray with
    | none => simp [hhdrOpt] at hd
    | some hdr =>
      simp only [hhdrOpt] at hd
      by_cases hbad : !hdr.headerValid || hdr.probBytes.toNat != hdr.layout.totalBytes
      · simp [hbad] at hd
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hd
        cases hc1 : decodeAlignedChunks recordBytes SortRec.ofBytesLE? hdr.nSorts.toNat bs1 with
        | none => simp [hc1] at hd
        | some p1 =>
          rcases p1 with ⟨sortsL, bs2⟩
          simp only [hc1] at hd
          cases hc2 : decodeAlignedChunks recordBytes SymRec.ofBytesLE? hdr.nSyms.toNat bs2 with
          | none => simp [hc2] at hd
          | some p2 =>
            rcases p2 with ⟨symsL, bs3⟩
            simp only [hc2] at hd
            cases hc3 : decodeAlignedChunks recordBytes NodeRec.ofBytesLE? hdr.nNodes.toNat bs3 with
            | none => simp [hc3] at hd
            | some p3 =>
              rcases p3 with ⟨nodesL, bs4⟩
              simp only [hc3] at hd
              cases hc4 : decodeAlignedChunks 4 u32OfBytesLE? hdr.nPool.toNat bs4 with
              | none => simp [hc4] at hd
              | some p4 =>
                rcases p4 with ⟨poolL, bs5⟩
                simp only [hc4] at hd
                cases hc5 : decodeAlignedChunks 8 u64OfBytesLE? hdr.nLit.toNat bs5 with
                | none => simp [hc5] at hd
                | some p5 =>
                  rcases p5 with ⟨litsL, bs6⟩
                  simp only [hc5] at hd
                  cases hc6 : decodeAlignedChunks 4 u32OfBytesLE? hdr.nAsserts.toNat bs6 with
                  | none => simp [hc6] at hd
                  | some p6 =>
                    rcases p6 with ⟨assertsL, bs7⟩
                    simp only [hc6] at hd
                    cases hc7 : decodeAlignedChunks 4 u32OfBytesLE? hdr.nLemmas.toNat bs7 with
                    | none => simp [hc7] at hd
                    | some p7 =>
                      rcases p7 with ⟨lemmasL, bs8⟩
                      simp only [hc7] at hd
                      cases hc8 : decodeAlignedChunks 4 u32OfBytesLE? hdr.nDt.toNat bs8 with
                      | none => simp [hc8] at hd
                      | some p8 =>
                        rcases p8 with ⟨dtL, bs9⟩
                        simp only [hc8, Prod.mk.injEq, Option.some.injEq] at hd
                        rcases hd with ⟨rfl, rfl⟩
                        have u32Inv : ∀ chunk x, u32OfBytesLE? chunk = some x →
                            u32ToBytesLE x = chunk ∧ True :=
                          fun _ _ h => ⟨toBytesLE_of_u32OfBytesLE? h, trivial⟩
                        have u64Inv : ∀ chunk x, u64OfBytesLE? chunk = some x →
                            u64ToBytesLE x = chunk ∧ True :=
                          fun _ _ h => ⟨toBytesLE_of_u64OfBytesLE? h, trivial⟩
                        have sortInv : ∀ chunk r, SortRec.ofBytesLE? chunk = some r →
                            r.toBytesLE = chunk ∧ True :=
                          fun _ _ h => ⟨toBytesLE_of_sortRecOfBytesLE? h, trivial⟩
                        have symInv : ∀ chunk r, SymRec.ofBytesLE? chunk = some r →
                            r.toBytesLE = chunk ∧ SymRec.arityValid r.arity = true :=
                          fun _ _ h => toBytesLE_of_symRecOfBytesLE? h
                        have nodeInv : ∀ chunk r, NodeRec.ofBytesLE? chunk = some r →
                            r.toBytesLE = chunk ∧ True :=
                          fun _ _ h => ⟨toBytesLE_of_nodeRecOfBytesLE? h, trivial⟩
                        rcases of_decodeChunks 4 u32ToBytesLE u32OfBytesLE? (fun _ => True)
                          u32Inv hc0 with ⟨_, _, hb0⟩
                        rcases of_decodeAlignedChunks recordBytes SortRec.toBytesLE
                          SortRec.ofBytesLE? (fun _ => True) sortInv hc1 with ⟨hl1, _, hb1⟩
                        rcases of_decodeAlignedChunks recordBytes SymRec.toBytesLE
                          SymRec.ofBytesLE? (fun r => SymRec.arityValid r.arity = true)
                          symInv hc2 with ⟨hl2, hsymAr, hb2⟩
                        rcases of_decodeAlignedChunks recordBytes NodeRec.toBytesLE
                          NodeRec.ofBytesLE? (fun _ => True) nodeInv hc3 with ⟨hl3, _, hb3⟩
                        rcases of_decodeAlignedChunks 4 u32ToBytesLE u32OfBytesLE?
                          (fun _ => True) u32Inv hc4 with ⟨hl4, _, hb4⟩
                        rcases of_decodeAlignedChunks 8 u64ToBytesLE u64OfBytesLE?
                          (fun _ => True) u64Inv hc5 with ⟨hl5, _, hb5⟩
                        rcases of_decodeAlignedChunks 4 u32ToBytesLE u32OfBytesLE?
                          (fun _ => True) u32Inv hc6 with ⟨hl6, _, hb6⟩
                        rcases of_decodeAlignedChunks 4 u32ToBytesLE u32OfBytesLE?
                          (fun _ => True) u32Inv hc7 with ⟨hl7, _, hb7⟩
                        rcases of_decodeAlignedChunks 4 u32ToBytesLE u32OfBytesLE?
                          (fun _ => True) u32Inv hc8 with ⟨hl8, _, hb8⟩
                        have hhdrToWords : hdr.toWords.toList = hdrWords := by
                          have hw := congrArg Array.toList (toWords_of_probHeaderOfWords? hhdrOpt)
                          simpa using hw
                        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq,
                          not_or, Bool.not_eq_true', Bool.not_eq_false, Classical.not_not] at hbad
                        refine ⟨?_, ?_⟩
                        · unfold Prob.WellFramed Prob.wellFramedB
                          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                            List.size_toArray]
                          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbad.1, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hl5⟩, hl6⟩, hl7⟩,
                            hl8⟩, hbad.2⟩, hsymAr⟩
                        · unfold Prob.toBytes
                          simp only [hhdrToWords, List.append_assoc]
                          rw [hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1, hb0]

/-- Round-trip theorem (`Prob → bytes → Prob`): every well-framed `Prob` decodes to itself. -/
theorem decodeProb_toBytes {p : Prob} (hwf : p.WellFramed) :
    decodeProb p.toBytes = some p := by
  have h := decodeProbPrefix_toBytes hwf []
  rw [List.append_nil] at h
  simp [decodeProb, h]

/-- Canonical injectivity (`bytes → Prob → bytes`): any accepted `PROB` bytes re-encode
byte-for-byte identically and produce a well-framed `Prob`. -/
theorem toBytes_of_decodeProb {bs : List UInt8} {p : Prob}
    (hd : decodeProb bs = some p) : p.toBytes = bs ∧ p.WellFramed := by
  unfold decodeProb at hd
  cases hpfx : decodeProbPrefix bs with
  | none => simp [hpfx] at hd
  | some pair =>
    rcases pair with ⟨p', rem⟩
    cases rem with
    | nil =>
      simp only [hpfx, Option.some.injEq] at hd
      subst hd
      rcases of_decodeProbPrefix hpfx with ⟨hwf, hbytes⟩
      rw [List.append_nil] at hbytes
      exact ⟨hbytes, hwf⟩
    | cons _ _ => simp [hpfx] at hd

/-- Complete characterization of `decodeProb`. -/
theorem decodeProb_eq_some_iff {bs : List UInt8} {p : Prob} :
    decodeProb bs = some p ↔ p.WellFramed ∧ p.toBytes = bs := by
  constructor
  · intro hd
    rcases toBytes_of_decodeProb hd with ⟨hb, hwf⟩
    exact ⟨hwf, hb⟩
  · rintro ⟨hwf, rfl⟩
    exact decodeProb_toBytes hwf

/-- Round-trip theorem for Ruling 2 `in0 = PROB ‖ ROM` splitting. -/
theorem splitIn0_append {p : Prob} {rom : List UInt8}
    (hwf : p.WellFramed) (hrom : rom.length = p.header.romBytes.toNat) :
    splitIn0 (p.toBytes ++ rom) = some (p, rom) := by
  unfold splitIn0
  rw [decodeProbPrefix_toBytes hwf rom]
  simp [hrom]

/-- Canonical inverse for `splitIn0`: `in0` decomposes uniquely into `p.toBytes ++ rom`. -/
theorem eq_append_of_splitIn0 {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) :
    p.WellFramed ∧ rom.length = p.header.romBytes.toNat ∧ p.toBytes ++ rom = in0 := by
  unfold splitIn0 at hd
  simp only [bind, Option.bind] at hd
  cases hpfx : decodeProbPrefix in0 with
  | none => simp [hpfx] at hd
  | some pair =>
    rcases pair with ⟨p', rom'⟩
    simp only [hpfx] at hd
    by_cases hlen : rom'.length == p'.header.romBytes.toNat
    · simp only [hlen, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      rcases of_decodeProbPrefix hpfx with ⟨hwf, hbytes⟩
      exact ⟨hwf, beq_iff_eq.mp hlen, hbytes⟩
    · simp [hlen] at hd

/-- Round-trip theorem (`Cert → bytes → Cert`): every well-framed `Cert` decodes to itself. -/
theorem decodeCert_toBytes {c : Cert} (hwf : c.WellFramed) :
    decodeCert c.toBytes = some c := by
  unfold Cert.WellFramed Cert.wellFramedB at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhdr, hscr⟩, hsorts⟩, hsyms⟩, hnodes⟩, hpool⟩,
    hlits⟩, hstepsN⟩, hstepWs⟩, haux⟩, hsymAr⟩, hstepsV⟩
  unfold decodeCert Cert.toBytes
  simp only [List.append_assoc]
  have hhdrChunk : ∀ x ∈ c.header.toWords.toList,
      (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
    fun x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
  have hhdrLen : c.header.toWords.toList.length = certHeaderWords := by
    simpa using CertHeader.toWords_size c.header
  rw [← hhdrLen, decodeChunks_encodeChunks 4 u32ToBytesLE u32OfBytesLE? _ _ hhdrChunk]
  simp only [bind, Option.bind, Array.toArray_toList, CertHeader.ofWords?_toWords]
  have hcond : (!c.header.headerValid || c.header.scratchBytes.toNat % 8 != 0) = false := by
    simp [hhdr, hscr]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hSortC : ∀ r ∈ c.sortsX.toList,
      r.toBytesLE.length = recordBytes ∧ SortRec.ofBytesLE? r.toBytesLE = some r :=
    fun r _ => ⟨rfl, SortRec.ofBytesLE?_toBytesLE r⟩
  have hSymC : ∀ r ∈ c.symsX.toList,
      r.toBytesLE.length = recordBytes ∧ SymRec.ofBytesLE? r.toBytesLE = some r :=
    fun r hr => ⟨rfl, SymRec.ofBytesLE?_toBytesLE r (hsymAr r hr)⟩
  have hNodeC : ∀ r ∈ c.nodesX.toList,
      r.toBytesLE.length = recordBytes ∧ NodeRec.ofBytesLE? r.toBytesLE = some r :=
    fun r _ => ⟨rfl, NodeRec.ofBytesLE?_toBytesLE r⟩
  have hU32C : ∀ (xs : List UInt32), ∀ x ∈ xs,
      (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
    fun _ x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
  have hU64C : ∀ x ∈ c.litsX.toList,
      (u64ToBytesLE x).length = 8 ∧ u64OfBytesLE? (u64ToBytesLE x) = some x :=
    fun x _ => ⟨rfl, u64OfBytesLE?_toBytesLE x⟩
  have hsortsL : c.sortsX.toList.length = c.header.nSortsX.toNat := by simpa using hsorts
  have hsymsL : c.symsX.toList.length = c.header.nSymsX.toNat := by simpa using hsyms
  have hnodesL : c.nodesX.toList.length = c.header.nNodesX.toNat := by simpa using hnodes
  have hpoolL : c.poolX.toList.length = c.header.nPoolX.toNat := by simpa using hpool
  have hlitsL : c.litsX.toList.length = c.header.nLitX.toNat := by simpa using hlits
  have hstepsNL : c.steps.toList.length = c.header.nSteps.toNat := by simpa using hstepsN
  rw [← hsortsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hSortC]
  dsimp only
  rw [← hsymsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hSymC]
  dsimp only
  rw [← hnodesL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hNodeC]
  dsimp only
  rw [← hpoolL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ (hU32C _)]
  dsimp only
  rw [← hlitsL, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ hU64C]
  dsimp only
  rw [← hstepWs, decodeAlignedChunks_encodeAlignedChunks _ _ _ _ _ (hU32C _)]
  dsimp only
  rw [← hstepsNL, decodeSteps_encodeSteps c.steps.toList hstepsV]
  dsimp only
  rw [splitAtExact_append haux]
  dsimp only
  unfold zeroPadBytes
  rw [← haux]
  have hpad : consumeZeroBytes (pad8Count c.aux.length)
      (List.replicate (pad8Count c.aux.length) 0) = some [] := by
    simpa using consumeZeroBytes_replicate (pad8Count c.aux.length) []
  rw [hpad]

/-- Canonical injectivity (`bytes → Cert → bytes`): any accepted `CERT` bytes re-encode
byte-for-byte identically and produce a well-framed `Cert`. -/
theorem toBytes_of_decodeCert {bs : List UInt8} {c : Cert}
    (hd : decodeCert bs = some c) : c.toBytes = bs ∧ c.WellFramed := by
  unfold decodeCert at hd
  simp only [bind, Option.bind] at hd
  cases hc0 : decodeChunks 4 u32OfBytesLE? certHeaderWords bs with
  | none => simp [hc0] at hd
  | some p0 =>
    rcases p0 with ⟨hdrWords, bs1⟩
    simp only [hc0] at hd
    cases hhdrOpt : CertHeader.ofWords? hdrWords.toArray with
    | none => simp [hhdrOpt] at hd
    | some hdr =>
      simp only [hhdrOpt] at hd
      by_cases hbad : !hdr.headerValid || hdr.scratchBytes.toNat % 8 != 0
      · simp [hbad] at hd
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hd
        cases hc1 : decodeAlignedChunks recordBytes SortRec.ofBytesLE? hdr.nSortsX.toNat bs1 with
        | none => simp [hc1] at hd
        | some p1 =>
          rcases p1 with ⟨sortsXL, bs2⟩
          simp only [hc1] at hd
          cases hc2 : decodeAlignedChunks recordBytes SymRec.ofBytesLE? hdr.nSymsX.toNat bs2 with
          | none => simp [hc2] at hd
          | some p2 =>
            rcases p2 with ⟨symsXL, bs3⟩
            simp only [hc2] at hd
            cases hc3 :
                decodeAlignedChunks recordBytes NodeRec.ofBytesLE? hdr.nNodesX.toNat bs3 with
            | none => simp [hc3] at hd
            | some p3 =>
              rcases p3 with ⟨nodesXL, bs4⟩
              simp only [hc3] at hd
              cases hc4 : decodeAlignedChunks 4 u32OfBytesLE? hdr.nPoolX.toNat bs4 with
              | none => simp [hc4] at hd
              | some p4 =>
                rcases p4 with ⟨poolXL, bs5⟩
                simp only [hc4] at hd
                cases hc5 : decodeAlignedChunks 8 u64OfBytesLE? hdr.nLitX.toNat bs5 with
                | none => simp [hc5] at hd
                | some p5 =>
                  rcases p5 with ⟨litsXL, bs6⟩
                  simp only [hc5] at hd
                  cases hc6 : decodeAlignedChunks 4 u32OfBytesLE? hdr.stepWords.toNat bs6 with
                  | none => simp [hc6] at hd
                  | some p6 =>
                    rcases p6 with ⟨stepWs, bs7⟩
                    simp only [hc6] at hd
                    cases hst : decodeSteps hdr.nSteps.toNat stepWs with
                    | none => simp [hst] at hd
                    | some stepsL =>
                      simp only [hst] at hd
                      cases hauxSp : splitAtExact hdr.auxBytes.toNat bs7 with
                      | none => simp [hauxSp] at hd
                      | some pAux =>
                        rcases pAux with ⟨auxBytes, bs8⟩
                        simp only [hauxSp] at hd
                        cases hpad : consumeZeroBytes (pad8Count hdr.auxBytes.toNat) bs8 with
                        | none => simp [hpad] at hd
                        | some bs9 =>
                          cases bs9 with
                          | cons _ _ => simp [hpad] at hd
                          | nil =>
                            simp only [hpad, Option.some.injEq] at hd
                            subst hd
                            have u32Inv : ∀ chunk x, u32OfBytesLE? chunk = some x →
                                u32ToBytesLE x = chunk ∧ True :=
                              fun _ _ h => ⟨toBytesLE_of_u32OfBytesLE? h, trivial⟩
                            have u64Inv : ∀ chunk x, u64OfBytesLE? chunk = some x →
                                u64ToBytesLE x = chunk ∧ True :=
                              fun _ _ h => ⟨toBytesLE_of_u64OfBytesLE? h, trivial⟩
                            have sortInv : ∀ chunk r, SortRec.ofBytesLE? chunk = some r →
                                r.toBytesLE = chunk ∧ True :=
                              fun _ _ h => ⟨toBytesLE_of_sortRecOfBytesLE? h, trivial⟩
                            have symInv : ∀ chunk r, SymRec.ofBytesLE? chunk = some r →
                                r.toBytesLE = chunk ∧ SymRec.arityValid r.arity = true :=
                              fun _ _ h => toBytesLE_of_symRecOfBytesLE? h
                            have nodeInv : ∀ chunk r, NodeRec.ofBytesLE? chunk = some r →
                                r.toBytesLE = chunk ∧ True :=
                              fun _ _ h => ⟨toBytesLE_of_nodeRecOfBytesLE? h, trivial⟩
                            rcases of_decodeChunks 4 u32ToBytesLE u32OfBytesLE?
                              (fun _ => True) u32Inv hc0 with ⟨_, _, hb0⟩
                            rcases of_decodeAlignedChunks recordBytes SortRec.toBytesLE
                              SortRec.ofBytesLE? (fun _ => True) sortInv hc1 with ⟨hl1, _, hb1⟩
                            rcases of_decodeAlignedChunks recordBytes SymRec.toBytesLE
                              SymRec.ofBytesLE? (fun r => SymRec.arityValid r.arity = true)
                              symInv hc2 with ⟨hl2, hsymAr, hb2⟩
                            rcases of_decodeAlignedChunks recordBytes NodeRec.toBytesLE
                              NodeRec.ofBytesLE? (fun _ => True) nodeInv hc3 with ⟨hl3, _, hb3⟩
                            rcases of_decodeAlignedChunks 4 u32ToBytesLE u32OfBytesLE?
                              (fun _ => True) u32Inv hc4 with ⟨hl4, _, hb4⟩
                            rcases of_decodeAlignedChunks 8 u64ToBytesLE u64OfBytesLE?
                              (fun _ => True) u64Inv hc5 with ⟨hl5, _, hb5⟩
                            rcases of_decodeAlignedChunks 4 u32ToBytesLE u32OfBytesLE?
                              (fun _ => True) u32Inv hc6 with ⟨hl6, _, hb6⟩
                            rcases of_decodeSteps hst with ⟨hstepsLen, hstepsV, hstepsEq⟩
                            rcases of_splitAtExact hauxSp with ⟨hauxLen, hauxCat⟩
                            have hpadEq := eq_replicate_of_consumeZeroBytes hpad
                            rw [List.append_nil] at hpadEq
                            have hhdrToWords : hdr.toWords.toList = hdrWords := by
                              have hw :=
                                congrArg Array.toList (toWords_of_certHeaderOfWords? hhdrOpt)
                              simpa using hw
                            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq,
                              not_or, Bool.not_eq_true', Bool.not_eq_false,
                              Classical.not_not] at hbad
                            refine ⟨?_, ?_⟩
                            · unfold Cert.toBytes zeroPadBytes
                              simp only [hhdrToWords, hstepsEq, hauxLen,
                                List.append_assoc]
                              rw [hpadEq, hauxCat, hb6, hb5, hb4, hb3, hb2, hb1, hb0]
                            · unfold Cert.WellFramed Cert.wellFramedB
                              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                                List.size_toArray, hstepsEq]
                              exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbad.1, hbad.2⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩,
                                hl5⟩, hstepsLen⟩, hl6⟩, hauxLen⟩, hsymAr⟩, hstepsV⟩

/-- Complete characterization of `decodeCert`. -/
theorem decodeCert_eq_some_iff {bs : List UInt8} {c : Cert} :
    decodeCert bs = some c ↔ c.WellFramed ∧ c.toBytes = bs := by
  constructor
  · intro hd
    rcases toBytes_of_decodeCert hd with ⟨hb, hwf⟩
    exact ⟨hwf, hb⟩
  · rintro ⟨hwf, rfl⟩
    exact decodeCert_toBytes hwf

end

/-! ## 6. Monotonic Array Prefix & Slice Helpers for `CPC1` Arena Builders -/

@[expose] public section

/-- `a` is an array prefix of `b`. -/
def ArrayPrefix {α : Type} (a b : Array α) : Prop :=
  a.size ≤ b.size ∧ ∀ i (h : i < a.size), b[i]? = some a[i]

/-- Check whether `pool[off ..< off + want.length]` equals `want` (`O(|want|)`). -/
def poolSliceEqB (pool : Array UInt32) (off : Nat) : List UInt32 → Bool
  | [] => true
  | w :: ws =>
    if h : off < pool.size then
      pool[off] == w && poolSliceEqB pool (off + 1) ws
    else
      false

/-- Check whether `lits[off ..< off + want.length]` equals `want` (`O(|want|)`). -/
def litSliceEqB (lits : Array UInt64) (off : Nat) : List UInt64 → Bool
  | [] => true
  | l :: ls =>
    if h : off < lits.size then
      lits[off] == l && litSliceEqB lits (off + 1) ls
    else
      false

end

public section

theorem arrayPrefix_refl {α : Type} (a : Array α) : ArrayPrefix a a :=
  ⟨Nat.le_refl _, fun _ h => Array.getElem?_eq_getElem h⟩

theorem arrayPrefix_trans {α : Type} {a b c : Array α}
    (hab : ArrayPrefix a b) (hbc : ArrayPrefix b c) : ArrayPrefix a c := by
  refine ⟨Nat.le_trans hab.1 hbc.1, fun i hi => ?_⟩
  have hbi : i < b.size := Nat.lt_of_lt_of_le hi hab.1
  have h1 := hab.2 i hi
  have h2 := hbc.2 i hbi
  have hba : b[i] = a[i] := Option.some.inj ((Array.getElem?_eq_getElem hbi).symm.trans h1)
  rw [h2, hba]

theorem arrayPrefix_push {α : Type} (a : Array α) (x : α) :
    ArrayPrefix a (a.push x) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hi' : i < (a.push x).size := by simp; omega
  rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]

theorem arrayPrefix_foldl_push {α : Type} (a : Array α) (xs : List α) :
    ArrayPrefix a (xs.foldl Array.push a) ∧
    (xs.foldl Array.push a).size = a.size + xs.length ∧
    ∀ j < xs.length, (xs.foldl Array.push a)[a.size + j]? = xs[j]? := by
  induction xs generalizing a with
  | nil =>
    exact ⟨arrayPrefix_refl a, by simp, fun _ hj => by simp at hj⟩
  | cons x xs ih =>
    rcases ih (a.push x) with ⟨hpfx, hsz, hget⟩
    simp only [List.foldl_cons]
    refine ⟨arrayPrefix_trans (arrayPrefix_push a x) hpfx, by simp, ?_⟩
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero, List.getElem?_cons_zero]
      have hlt : a.size < (a.push x).size := by simp
      have h0 := hpfx.2 a.size hlt
      rw [h0]
      simp
    | succ j' =>
      have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
      have h1 := hget j' hj'
      have hidx : (a.push x).size + j' = a.size + (j' + 1) := by simp [Array.size_push]; omega
      rw [← hidx, h1, List.getElem?_cons_succ]

theorem arrayPrefix_toList_append {α : Type} {a b : Array α} (hp : ArrayPrefix a b) :
    ∃ tail : List α, b.toList = a.toList ++ tail := by
  refine ⟨b.toList.drop a.size, ?_⟩
  have htake : b.toList.take a.size = a.toList := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hp.1]
    · intro i _ h2
      rw [List.getElem_take, Array.getElem_toList, Array.getElem_toList]
      have hia : i < a.size := by simpa using h2
      have hib : i < b.size := Nat.lt_of_lt_of_le hia hp.1
      have hopt := hp.2 i hia
      exact Option.some.inj ((Array.getElem?_eq_getElem hib).symm.trans hopt)
  conv => lhs; rw [← List.take_append_drop a.size b.toList, htake]

theorem litSliceEqB_getElem {lits : Array UInt64} {off : Nat} {ls : List UInt64}
    (h : litSliceEqB lits off ls = true) :
    ∀ j < ls.length, lits[off + j]? = ls[j]? := by
  induction ls generalizing off with
  | nil => intro _ hj; simp at hj
  | cons l ls ih =>
    unfold litSliceEqB at h
    split at h
    · rename_i hoff
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, List.getElem?_cons_zero, Array.getElem?_eq_getElem hoff, h.1]
      | succ j' =>
        have hidx : off + (j' + 1) = (off + 1) + j' := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact ih h.2 j' (Nat.lt_of_succ_lt_succ hj)
    · simp at h

theorem poolSliceEqB_getElem {pool : Array UInt32} {off : Nat} {ws : List UInt32}
    (h : poolSliceEqB pool off ws = true) :
    ∀ j < ws.length, pool[off + j]? = ws[j]? := by
  induction ws generalizing off with
  | nil => intro _ hj; simp at hj
  | cons w ws ih =>
    unfold poolSliceEqB at h
    split at h
    · rename_i hoff
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, List.getElem?_cons_zero, Array.getElem?_eq_getElem hoff, h.1]
      | succ j' =>
        have hidx : off + (j' + 1) = (off + 1) + j' := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact ih h.2 j' (Nat.lt_of_succ_lt_succ hj)
    · simp at h

end

/-! ## 7. Canonical `u64` Literal Limbs & Pool/Literal Slice Extractors -/

@[expose] public section

/-- Reconstruct a `Nat` from little-endian 64-bit limbs. -/
def limbsToNat : List UInt64 → Nat
  | [] => 0
  | l :: ls => l.toNat + limbsToNat ls * (2 ^ 64)

/-- Encode a `Nat` magnitude into canonical little-endian `u64` limbs (`0 ↦ []`, nonzero top limb
otherwise). -/
def natToLimbsLE (n : Nat) : List UInt64 :=
  if h : n = 0 then
    []
  else
    have _ : n / (2 ^ 64) < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    UInt64.ofNat (n % (2 ^ 64)) :: natToLimbsLE (n / (2 ^ 64))
termination_by n

/-- True iff `limbs` is empty or its highest-order limb is non-zero (`INT_POS` canonicality). -/
def nonZeroTopLimbB : List UInt64 → Bool
  | [] => true
  | [x] => x != 0
  | _ :: rest => nonZeroTopLimbB rest

/-- Extract exactly `k` little-endian `u64` limbs from `cur`. -/
def fixedLimbsLE : Nat → Nat → List UInt64
  | 0, _ => []
  | k + 1, cur => UInt64.ofNat (cur % (2 ^ 64)) :: fixedLimbsLE k (cur / (2 ^ 64))

/-- Encode a `BitVec` value `val < 2^width` into `ceil(width / 64)` little-endian `u64` limbs. -/
def bvNatToLimbsLE (width val : Nat) : List UInt64 :=
  fixedLimbsLE ((width + 63) / 64) val

/-- Ruling 2 `BV_LIT` canonicality: `ceil(width / 64)` limbs and zero padding bits above `width`. -/
def bvLitCanonicalB (width : Nat) (limbs : List UInt64) : Bool :=
  let want := (width + 63) / 64
  let rem := width % 64
  limbs.length == want &&
  (rem == 0 ||
    match limbs.getLast? with
    | some top => (top >>> rem.toUInt64) == 0
    | none => false)

/-- Encode a reduced `Rat` into canonical `realLit` `u64` limbs (`0 ↦ []`, else
`[sign | (pLen << 1)] ++ pLimbs ++ qLimbs` with `gcd(|p|, q) = 1`). -/
def ratToLimbsLE? (q : Rat) : Option (List UInt64) :=
  if q.num == 0 then
    some []
  else
    let sign : UInt64 := if q.num < 0 then 1 else 0
    let pLimbs := natToLimbsLE q.num.natAbs
    let qLimbs := natToLimbsLE q.den
    if pLimbs.length < (1 <<< 62) then
      let hdr : UInt64 := sign ||| (UInt64.ofNat pLimbs.length <<< 1)
      some (hdr :: (pLimbs ++ qLimbs))
    else
      none

/-- Decode canonical `realLit` `u64` limbs into a reduced `Rat`, failing closed on non-canonical
signs, zero limbs, zero numerators/denominators, or unreduced fractions. -/
def limbsToRat? : List UInt64 → Option Rat
  | [] => some 0
  | hdr :: rest =>
    let sign := hdr &&& 1
    let pLen := (hdr >>> 1).toNat
    if pLen == 0 || pLen ≥ (1 <<< 62) || (sign ||| (UInt64.ofNat pLen <<< 1)) != hdr then
      none
    else
      match splitAtExact pLen rest with
      | none => none
      | some (pLimbs, qLimbs) =>
        if qLimbs.isEmpty || !nonZeroTopLimbB pLimbs || !nonZeroTopLimbB qLimbs then
          none
        else
          let p := limbsToNat pLimbs
          let d := limbsToNat qLimbs
          if p == 0 || d == 0 || Nat.gcd p d != 1 then
            none
          else
            let num : Int := if sign == 1 then -(Int.ofNat p) else Int.ofNat p
            some (mkRat num d)

/-- Split `[x_0, ..., x_{m-1}, last]` (`m ≥ 1`) into `([x_0..x_{m-1}], last)`. -/
def splitInitLast? {α : Type} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: zs =>
    match splitInitLast? (y :: zs) with
    | some (init, last) => some (x :: init, last)
    | none => none

/-- Extract `count` child `TermId`s from `localPool[off ..< off + count]` (`child < bound`). -/
def extractPoolChildren? (localPool : Array UInt32) (bound off : Nat) :
    Nat → Option (List Nat)
  | 0 => some []
  | k + 1 =>
    if h : off < localPool.size then
      let c := localPool[off].toNat
      if c < bound then
        match extractPoolChildren? localPool bound (off + 1) k with
        | some rest => some (c :: rest)
        | none => none
      else none
    else none

/-- Extract `count` `u64` limbs from `localLits[off ..< off + count]`. -/
def extractLitLimbs? (localLits : Array UInt64) (off : Nat) : Nat → Option (List UInt64)
  | 0 => some []
  | k + 1 =>
    if h : off < localLits.size then
      match extractLitLimbs? localLits (off + 1) k with
      | some rest => some (localLits[off] :: rest)
      | none => none
    else none

/-- Extract `count` bounded child indices `{c : Nat // c < bound}` from `pool` at `off`. -/
def extractBoundedPoolChildren? (pool : Array UInt32) (bound off : Nat) :
    Nat → Option (List { c : Nat // c < bound })
  | 0 => some []
  | k + 1 =>
    if hOff : off < pool.size then
      let c := pool[off].toNat
      if hc : c < bound then
        match extractBoundedPoolChildren? pool bound (off + 1) k with
        | some rest => some (⟨c, hc⟩ :: rest)
        | none => none
      else none
    else none

/-- Split a non-empty bounded child list `[v_0, ..., v_{m-1}, body]` into `(vars, body)`. -/
def splitBoundedInitLast? {bound : Nat} :
    List { c : Nat // c < bound } →
    Option (List { c : Nat // c < bound } × { c : Nat // c < bound })
  | [] => none
  | [x] => some ([], x)
  | x :: y :: zs =>
    match splitBoundedInitLast? (y :: zs) with
    | some (init, last) => some (x :: init, last)
    | none => none

end

public section

theorem symKind_beq_eq_true {a b : SymKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem nodeOp_beq_refl (op : NodeOp) : (op == op) = true := by
  cases op <;> rfl

private theorem byteArray_toList_loop (arr : Array UInt8) :
    ∀ (rem i : Nat) (acc : List UInt8),
      rem = arr.size - i → i ≤ arr.size →
      ByteArray.toList.loop (ByteArray.mk arr) i acc =
        acc.reverse ++ (arr.toList.drop i)
  | 0, i, acc, hrem, hi => by
    have heq : i = arr.size := by omega
    subst heq
    rw [ByteArray.toList.loop]
    have hnlt : ¬ (arr.size < (ByteArray.mk arr).size) := Nat.lt_irrefl _
    simp [hnlt]
  | rem + 1, i, acc, hrem, _ => by
    have hltA : i < arr.size := by omega
    have hlt : i < (ByteArray.mk arr).size := hltA
    rw [ByteArray.toList.loop]
    simp only [hlt, ↓reduceIte]
    rw [byteArray_toList_loop arr rem (i + 1) ((ByteArray.mk arr).get! i :: acc)
          (by omega) (by omega)]
    have hbyte : (ByteArray.mk arr).get! i = arr.toList[i]'(by simpa using hltA) := by
      simp [ByteArray.get!, getElem!_pos (c := arr) (i := i) hltA]
    have hdrop : arr.toList.drop i =
        (arr.toList[i]'(by simpa using hltA)) :: arr.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by simpa using hltA)
    rw [hbyte, hdrop, List.reverse_cons, List.append_assoc]
    rfl

theorem prob_toByteArray_toList (p : Prob) : p.toByteArray.toList = p.toBytes := by
  unfold Prob.toByteArray ByteArray.toList
  rw [byteArray_toList_loop p.toBytes.toArray p.toBytes.toArray.size 0 [] (by simp)
        (Nat.zero_le _)]
  simp

theorem splitBoundedInitLast?_snoc {bound : Nat}
    (xs : List { c : Nat // c < bound }) (last : { c : Nat // c < bound }) :
    splitBoundedInitLast? (xs ++ [last]) = some (xs, last) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (match splitBoundedInitLast? ((y :: ys) ++ [last]) with
        | some (init, l) => some (x :: init, l)
        | none => none) = some (x :: y :: ys, last)
      rw [ih]

theorem limbsToNat_natToLimbsLE (n : Nat) : limbsToNat (natToLimbsLE n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToLimbsLE]
    split
    · rename_i h0; subst h0; rfl
    · rename_i h0
      have hlt : n / (2 ^ 64) < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      simp only [limbsToNat, ih (n / (2 ^ 64)) hlt]
      have htoNat : (UInt64.ofNat (n % (2 ^ 64))).toNat = n % (2 ^ 64) :=
        Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
      rw [htoNat, Nat.mul_comm]
      exact Nat.mod_add_div n (2 ^ 64)

theorem natToLimbsLE_eq_nil_iff (n : Nat) : natToLimbsLE n = [] ↔ n = 0 := by
  rw [natToLimbsLE]; split <;> simp_all

theorem nonZeroTopLimbB_natToLimbsLE (n : Nat) :
    nonZeroTopLimbB (natToLimbsLE n) = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToLimbsLE]
    split
    · rfl
    · rename_i h0
      by_cases hq : n / (2 ^ 64) = 0
      · rw [(natToLimbsLE_eq_nil_iff _).mpr hq]
        simp only [nonZeroTopLimbB, bne_iff_ne, ne_eq]
        have hlt : n < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        intro heq
        have htn := congrArg UInt64.toNat heq
        simp [Nat.mod_eq_of_lt hlt] at htn
        exact h0 htn
      · have hlt : n / (2 ^ 64) < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hneNil : natToLimbsLE (n / (2 ^ 64)) ≠ [] :=
          fun h => hq ((natToLimbsLE_eq_nil_iff _).mp h)
        cases htail : natToLimbsLE (n / (2 ^ 64)) with
        | nil => exact (hneNil htail).elim
        | cons _ _ =>
          have hih := ih (n / (2 ^ 64)) hlt
          rwa [htail] at hih

theorem fixedLimbsLE_length (k cur : Nat) : (fixedLimbsLE k cur).length = k := by
  induction k generalizing cur with
  | zero => rfl
  | succ _ ih => simp [fixedLimbsLE, ih]

theorem limbsToNat_fixedLimbsLE (k cur : Nat) :
    limbsToNat (fixedLimbsLE k cur) = cur % (2 ^ (64 * k)) := by
  induction k generalizing cur with
  | zero => simp [fixedLimbsLE, limbsToNat, Nat.mod_one]
  | succ k ih =>
    simp only [fixedLimbsLE, limbsToNat, ih]
    let b := 2 ^ 64
    let m := 2 ^ (64 * k)
    have hbPos : 0 < b := by dsimp [b]; decide
    have hmPos : 0 < m := Nat.two_pow_pos _
    have hmodLt : cur % b < b := Nat.mod_lt cur hbPos
    have htoNat : (UInt64.ofNat (cur % (2 ^ 64))).toNat = cur % b :=
      Nat.mod_eq_of_lt hmodLt
    rw [htoNat]
    have hpow : 2 ^ (64 * (k + 1)) = b * m := by
      dsimp [b, m]; rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    change cur % b + (cur / b % m) * b = cur % (b * m)
    have hremLt : cur % b + (cur / b % m) * b < b * m := by
      have h1 : (cur / b % m + 1) * b ≤ m * b :=
        Nat.mul_le_mul_right b (Nat.succ_le_of_lt (Nat.mod_lt _ hmPos))
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m b] at h1; omega
    have hdecomp : cur = (b * m) * (cur / b / m) + (cur % b + (cur / b % m) * b) := by
      have h1 : cur = b * (cur / b) + cur % b := (Nat.div_add_mod cur b).symm
      have h2 : cur / b = m * (cur / b / m) + cur / b % m := (Nat.div_add_mod (cur / b) m).symm
      calc
        cur = b * (m * (cur / b / m) + cur / b % m) + cur % b := by rw [← h2]; exact h1
        _   = (b * m) * (cur / b / m) + (cur % b + (cur / b % m) * b) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b (cur / b % m)]; omega
    conv => rhs; rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]

theorem limbsToNat_bvNatToLimbsLE {width val : Nat} (hv : val < 2 ^ width) :
    limbsToNat (bvNatToLimbsLE width val) = val := by
  unfold bvNatToLimbsLE
  rw [limbsToNat_fixedLimbsLE]
  have hwle : width ≤ 64 * ((width + 63) / 64) := by omega
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwle))

private theorem fixedLimbsLE_getLast? (q cur : Nat) :
    (fixedLimbsLE (q + 1) cur).getLast? =
      some (UInt64.ofNat ((cur / (2 ^ (64 * q))) % (2 ^ 64))) := by
  induction q generalizing cur with
  | zero => simp [fixedLimbsLE]
  | succ q ih =>
    have hne : fixedLimbsLE (q + 1) (cur / (2 ^ 64)) ≠ [] := by
      intro h; have hlen := congrArg List.length h
      rw [fixedLimbsLE_length] at hlen; simp at hlen
    calc
      (fixedLimbsLE (q + 1 + 1) cur).getLast?
          = (fixedLimbsLE (q + 1) (cur / (2 ^ 64))).getLast? := by
            dsimp only [fixedLimbsLE]
            cases htl : fixedLimbsLE (q + 1) (cur / (2 ^ 64)) with
            | nil => exact (hne htl).elim
            | cons _ _ => rfl
      _ = some (UInt64.ofNat (((cur / (2 ^ 64)) / (2 ^ (64 * q))) % (2 ^ 64))) :=
            ih (cur / (2 ^ 64))
      _ = some (UInt64.ofNat ((cur / (2 ^ (64 * (q + 1)))) % (2 ^ 64))) := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
            have hexp : 64 + 64 * q = 64 * (q + 1) := by omega
            rw [hexp]

theorem bvLitCanonicalB_bvNatToLimbsLE {width val : Nat}
    (_hw : 1 ≤ width) (hv : val < 2 ^ width) :
    bvLitCanonicalB width (bvNatToLimbsLE width val) = true := by
  unfold bvLitCanonicalB bvNatToLimbsLE
  simp only [fixedLimbsLE_length, beq_self_eq_true, Bool.true_and]
  by_cases hrem0 : width % 64 == 0
  · simp [hrem0]
  · simp only [hrem0, Bool.false_or]
    have hremNe : width % 64 ≠ 0 := fun h => hrem0 (beq_iff_eq.mpr h)
    let q := width / 64
    let r := width % 64
    have hrRange : 1 ≤ r ∧ r < 64 := by dsimp [r]; omega
    have hwant : (width + 63) / 64 = q + 1 := by dsimp [q]; omega
    have hwSplit : width = 64 * q + r := by dsimp [q, r]; omega
    rw [hwant, fixedLimbsLE_getLast? q val]
    dsimp only; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
    have hvalBound : val < (2 ^ (64 * q)) * (2 ^ r) := by
      rw [← Nat.pow_add, ← hwSplit]; exact hv
    have htopLt : val / (2 ^ (64 * q)) < 2 ^ r := Nat.div_lt_of_lt_mul hvalBound
    have htop64 : val / (2 ^ (64 * q)) < 2 ^ 64 :=
      Nat.lt_trans htopLt (Nat.pow_lt_pow_right (by decide) hrRange.2)
    have hmod : (val / (2 ^ (64 * q))) % (2 ^ 64) = val / (2 ^ (64 * q)) :=
      Nat.mod_eq_of_lt htop64
    have hrU64 : r.toUInt64.toNat % 64 = r := by
      have hrlt : r < 2 ^ 64 := Nat.lt_trans hrRange.2 (by decide)
      change (r % (2 ^ 64)) % 64 = r
      rw [Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt hrRange.2]
    rw [UInt64.toNat_shiftRight, hrU64, Nat.shiftRight_eq_div_pow]
    have hofNat : (UInt64.ofNat ((val / (2 ^ (64 * q))) % (2 ^ 64))).toNat =
        val / (2 ^ (64 * q)) := by
      change ((val / (2 ^ (64 * q))) % (2 ^ 64)) % (2 ^ 64) = val / (2 ^ (64 * q))
      rw [hmod, hmod]
    rw [hofNat]; exact Nat.div_eq_of_lt htopLt

private theorem rat_hdr_pack_lo (sign : UInt64) (pLen : Nat)
    (hsign : sign = 0 ∨ sign = 1) :
    (sign ||| (UInt64.ofNat pLen <<< 1)) &&& 1 = sign := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases hsign with rfl | rfl <;> {
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      BitVec.shiftLeft_eq', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    dsimp; grind
  }

private theorem rat_hdr_pack_hi (sign : UInt64) (pLen : Nat)
    (hsign : sign = 0 ∨ sign = 1) (hlen : pLen < 1 <<< 62) :
    ((sign ||| (UInt64.ofNat pLen <<< 1)) >>> 1).toNat = pLen := by
  have hlen2 : 2 * pLen < 2 ^ 64 := by change pLen < 2 ^ 62 at hlen; omega
  have hp64 : pLen < 2 ^ 64 := by omega
  have hshl : (UInt64.ofNat pLen <<< 1).toNat = 2 * pLen := by
    rw [UInt64.toNat_shiftLeft]
    have htn : (UInt64.ofNat pLen).toNat = pLen := Nat.mod_eq_of_lt hp64
    rw [htn]
    change (pLen <<< 1) % (2 ^ 64) = 2 * pLen
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt hlen2]
  rcases hsign with rfl | rfl
  · have hor : ((0 : UInt64) ||| (UInt64.ofNat pLen <<< 1)) = (UInt64.ofNat pLen <<< 1) := by
      apply UInt64.toBitVec_inj.mp; simp
    rw [hor, UInt64.toNat_shiftRight, hshl]
    change (2 * pLen) >>> 1 = pLen
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  · have hor : ((1 : UInt64) ||| (UInt64.ofNat pLen <<< 1)).toNat = 2 * pLen + 1 := by
      have hbit : ((1 : UInt64) &&& (UInt64.ofNat pLen <<< 1)) = 0 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
          BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
        dsimp; grind
      have hadd : (1 : UInt64) ||| (UInt64.ofNat pLen <<< 1) =
          (1 : UInt64) + (UInt64.ofNat pLen <<< 1) := by
        apply UInt64.toBitVec_inj.mp
        have hbv : (1#64 &&& ((UInt64.ofNat pLen).toBitVec <<< 1)) = 0#64 := by
          simpa [BitVec.shiftLeft_eq'] using congrArg UInt64.toBitVec hbit
        exact (BitVec.add_eq_or_of_and_eq_zero _ _ hbv).symm
      rw [hadd, UInt64.toNat_add, hshl]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1]; omega
    rw [UInt64.toNat_shiftRight, hor]
    change (2 * pLen + 1) >>> 1 = pLen
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

theorem limbsToRat?_ratToLimbsLE? {q : Rat} {limbs : List UInt64}
    (henc : ratToLimbsLE? q = some limbs) :
    limbsToRat? limbs = some q := by
  unfold ratToLimbsLE? at henc
  by_cases hnum0 : q.num == 0
  · simp only [hnum0, ↓reduceIte, Option.some.injEq] at henc
    subst henc
    have hq0 : q = 0 := (Rat.num_eq_zero).mp (beq_iff_eq.mp hnum0)
    subst hq0; rfl
  · have hnum0F : (q.num == 0) = false := Bool.eq_false_iff.mpr hnum0
    rw [hnum0F] at henc; dsimp only [Bool.false_eq_true, ↓reduceIte] at henc
    have hnumNe : q.num ≠ 0 := fun h => hnum0 (beq_iff_eq.mpr h)
    let sign : UInt64 := if q.num < 0 then 1 else 0
    let pLimbs := natToLimbsLE q.num.natAbs
    let qLimbs := natToLimbsLE q.den
    change (if pLimbs.length < (1 <<< 62) then
        some ((sign ||| (UInt64.ofNat pLimbs.length <<< 1)) :: (pLimbs ++ qLimbs))
      else none) = some limbs at henc
    by_cases hlen : pLimbs.length < (1 <<< 62)
    · simp only [hlen, ↓reduceIte, Option.some.injEq] at henc; subst henc
      have hsignCases : sign = 0 ∨ sign = 1 := by
        dsimp [sign]; by_cases hlt : q.num < 0 <;> simp [hlt]
      have hpNe : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnumNe
      have hqNe : q.den ≠ 0 := q.den_nz
      have hpLimbsNe : pLimbs ≠ [] := fun h => hpNe ((natToLimbsLE_eq_nil_iff _).mp h)
      have hqLimbsNe : qLimbs ≠ [] := fun h => hqNe ((natToLimbsLE_eq_nil_iff _).mp h)
      have hpLenPos : 0 < pLimbs.length := List.length_pos_iff.mpr hpLimbsNe
      dsimp only [limbsToRat?]
      rw [rat_hdr_pack_lo sign pLimbs.length hsignCases,
          rat_hdr_pack_hi sign pLimbs.length hsignCases hlen]
      have hhdrBad : (pLimbs.length == 0 || decide (pLimbs.length ≥ 1 <<< 62) ||
          (sign ||| (UInt64.ofNat pLimbs.length <<< 1)) !=
            (sign ||| (UInt64.ofNat pLimbs.length <<< 1))) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not,
          bne_self_eq_false]
        exact ⟨⟨Nat.ne_of_gt hpLenPos, Nat.not_le.mpr hlen⟩, trivial⟩
      rw [hhdrBad]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [splitAtExact_append rfl]; dsimp only
      rw [List.isEmpty_eq_false_iff.mpr hqLimbsNe,
          nonZeroTopLimbB_natToLimbsLE q.num.natAbs, nonZeroTopLimbB_natToLimbsLE q.den]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [limbsToNat_natToLimbsLE, limbsToNat_natToLimbsLE]
      have hgcd : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have hpdBad : (q.num.natAbs == 0 || q.den == 0 ||
          Nat.gcd q.num.natAbs q.den != 1) = false := by simp [hpNe, hqNe, hgcd]
      rw [hpdBad]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hnumRebuild : (if sign == 1 then -(Int.ofNat q.num.natAbs)
          else Int.ofNat q.num.natAbs) = q.num := by
        dsimp [sign]
        by_cases hneg : q.num < 0
        · simp only [hneg, ↓reduceIte, beq_self_eq_true]; omega
        · simp only [hneg, ↓reduceIte]
          have h10 : ((0 : UInt64) == 1) = false := rfl
          rw [h10]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      rw [hnumRebuild]; exact congrArg some (Rat.mkRat_self q)
    · simp only [hlen, ↓reduceIte, reduceCtorEq] at henc

theorem extractLitLimbs?_of_getElem {lits : Array UInt64} {off : Nat} {ls : List UInt64}
    (hmatch : ∀ j < ls.length, lits[off + j]? = ls[j]?) :
    extractLitLimbs? lits off ls.length = some ls := by
  induction ls generalizing off with
  | nil => rfl
  | cons l ls ih =>
    have h0 := hmatch 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h0
    simp only [List.getElem?_cons_zero] at h0
    have hoffLt : off < lits.size := by
      cases hlt : decide (off < lits.size) with
      | true => exact of_decide_eq_true hlt
      | false =>
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at h0
        cases h0
    have hlEq : lits[off] = l := Option.some.inj ((Array.getElem?_eq_getElem hoffLt).symm.trans h0)
    have htail : ∀ j < ls.length, lits[(off + 1) + j]? = ls[j]? := by
      intro j hj
      have h1 := hmatch (j + 1) (Nat.succ_lt_succ hj)
      have hidx : off + (j + 1) = (off + 1) + j := by omega
      rw [← hidx]; simpa using h1
    simp [extractLitLimbs?, hoffLt, hlEq, ih htail]

theorem extractBoundedPoolChildren?_of_getElem {pool : Array UInt32} {bound off : Nat}
    {cs : List TermId}
    (hmatch : ∀ j < cs.length, pool[off + j]? = cs[j]?)
    (hbound : ∀ c ∈ cs, c.toNat < bound) :
    ∃ bcs : List { c : Nat // c < bound },
      extractBoundedPoolChildren? pool bound off cs.length = some bcs ∧
      bcs.map Subtype.val = cs.map UInt32.toNat := by
  induction cs generalizing off with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    have h0 := hmatch 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h0
    simp only [List.getElem?_cons_zero] at h0
    have hoffLt : off < pool.size := by
      cases hlt : decide (off < pool.size) with
      | true => exact of_decide_eq_true hlt
      | false =>
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at h0
        cases h0
    have hcEq : pool[off] = c := Option.some.inj ((Array.getElem?_eq_getElem hoffLt).symm.trans h0)
    have hcLt : c.toNat < bound := hbound c (List.mem_cons_self ..)
    have htailMatch : ∀ j < cs.length, pool[(off + 1) + j]? = cs[j]? := by
      intro j hj
      have h1 := hmatch (j + 1) (Nat.succ_lt_succ hj)
      have hidx : off + (j + 1) = (off + 1) + j := by omega
      rw [← hidx]; simpa using h1
    have htailBound : ∀ d ∈ cs, d.toNat < bound :=
      fun d hd => hbound d (List.mem_cons_of_mem _ hd)
    rcases ih htailMatch htailBound with ⟨bRest, hbRest, hmapRest⟩
    refine ⟨⟨c.toNat, hcLt⟩ :: bRest, ?_, by simp [hmapRest]⟩
    simp [extractBoundedPoolChildren?, hoffLt, hcEq, hcLt, hbRest]

end

end LeanQbe.T.Examples.Cpc.Wire
