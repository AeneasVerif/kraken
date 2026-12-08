/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import Init.Data.Rat.Basic

/-!
# Pure `[P-Ref]` `CPC1` Binary Wire Codecs (`Cpc.Wire.Codec`)

100% pure computable (`0` theorems, `0` `meta import`, `0` C0/Kraken/Spec/Proof imports) binary
codecs, record containers (`Prob`, `StepRec`, `Cert`), canonical serializers, fail-closed decoders
(`decodeProb`, `splitIn0`, `decodeCert`), and literal/pool slice extractors.

All round-trip and soundness proofs live in `Cpc.Wire.Decode`.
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

/-! ## 4. Canonical `u64` Literal Limbs & Pool/Literal Slice Extractors -/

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

end LeanQbe.T.Examples.Cpc.Wire
