/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Extends
public import LeanQbe.T.Examples.Sundance.Ref.Wire
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Cpc.Wire.KModelCore
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Examples.Cpc.Wire.KModel

/-!
# Kernel-fast `PROB` decoding from a byte literal (`Sundance/Tactic/ExtendsDecode.lean`)

The final check of `by sundance` decodes the `PROB` returned by the solver inside the kernel. The
bytes arrive as a `SizedBytes` literal `⟨len, n⟩` (`n` = little-endian bytes plus a sentinel bit).
`decodeProbBytes? (SizedBytes.toList ⟨len, n⟩)` first materializes the byte list (one `n / 256`
per byte) and then assembles every word from four `UInt8`s with `UInt32` bit operations; both are
slow in the kernel (≈ 28 s for 72 KB).

`decodeProbNat? len n` decodes the same sections directly from `n` with native-kernel `Nat`
shifts and remainders (one `>>>`/`%` per word or 16-byte record), never building the byte list,
and reuses the wire decoders of `Ref/Wire.lean` for everything else (header, record fields,
datatype table).

* `decodeProbNat?_eq`: `decodeProbNat? len n = decodeProbBytes? (SizedBytes.toList ⟨len, n⟩)`.
* `checkProbPrefixNat`: `O(|p| log |p|)` prefix-only check of `(len, n)` against `p`, avoiding
  decoding solver-appended extensions in `q` (`checkProbPrefixNat_of_decodeProbBytes?`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref

/-- `cnt` little-endian `u32` words of `m` (low word first), prepended reversed to `acc`. -/
@[expose] public def natU32s : Nat → Nat → List UInt32 → List UInt32
  | _, 0, acc => acc.reverse
  | m, k + 1, acc => natU32s (m >>> 32) k (UInt32.ofNat (m % 2 ^ 32) :: acc)

/-- `cnt` little-endian `u64` limbs of `m`, prepended reversed to `acc`. -/
@[expose] public def natU64s : Nat → Nat → List UInt64 → List UInt64
  | _, 0, acc => acc.reverse
  | m, k + 1, acc => natU64s (m >>> 64) k (UInt64.ofNat (m % 2 ^ 64) :: acc)

/-- The 16-byte record whose little-endian encoding is `r` (`r < 2 ^ 128`). -/
@[expose] public def rawOfNat (r : Nat) : RawRecord :=
  ⟨UInt32.ofNat (r % 2 ^ 32), UInt32.ofNat ((r >>> 32) % 2 ^ 32),
    UInt32.ofNat ((r >>> 64) % 2 ^ 32), UInt32.ofNat ((r >>> 96) % 2 ^ 32)⟩

/-- `cnt` 16-byte records of `m`, each decoded by `g`, prepended reversed to `acc`. -/
@[expose] public def natRecs {α : Type} (g : RawRecord → Option α) :
    Nat → Nat → List α → Option (List α)
  | _, 0, acc => some acc.reverse
  | m, k + 1, acc =>
    match g (rawOfNat (m % 2 ^ 128)) with
    | some r => natRecs g (m >>> 128) k (r :: acc)
    | none => none

/-- `decodeU32Array?` on the low `len` bytes of `n`. -/
@[expose] public def natU32Array? (len n off cnt : Nat) : Option (Array UInt32) :=
  if off + 4 * cnt ≤ len then some (natU32s (n >>> (8 * off)) cnt []).toArray else none

/-- `decodeU64Array?` on the low `len` bytes of `n`. -/
@[expose] public def natU64Array? (len n off cnt : Nat) : Option (Array UInt64) :=
  if off + 8 * cnt ≤ len then some (natU64s (n >>> (8 * off)) cnt []).toArray else none

/-- Record-section decoder on the low `len` bytes of `n`. -/
@[expose] public def natRecArray? {α : Type} (g : RawRecord → Option α) (len n off cnt : Nat) :
    Option (Array α) :=
  if off + recordBytes * cnt ≤ len then (natRecs g (n >>> (8 * off)) cnt []).map List.toArray
  else none

/-- `decodeProbBytes?` on the low `len` bytes of `n`, section by section from `n`. -/
@[expose] public def decodeProbNat? (len n : Nat) : Option SundanceProb := do
  let hdrWs ← natU32Array? len n 0 probHeaderWords
  let hdr ← ProbHeader.ofWords? hdrWs
  if !hdr.headerValid then none
  let lay := hdr.layout
  if hdr.probBytes.toNat != lay.totalBytes then none
  if len != lay.totalBytes then none
  let sorts   ← natRecArray? SortRec.ofRaw? len n lay.sortOff hdr.nSorts.toNat
  let syms    ← natRecArray? SymRec.ofRaw? len n lay.symOff hdr.nSyms.toNat
  let nodes   ← natRecArray? NodeRec.ofRaw? len n lay.nodeOff hdr.nNodes.toNat
  let pool    ← natU32Array? len n lay.poolOff hdr.nPool.toNat
  let lits    ← natU64Array? len n lay.litOff hdr.nLit.toNat
  let asserts ← natU32Array? len n lay.assertOff hdr.nAsserts.toNat
  let lemmas  ← natU32Array? len n lay.lemmaOff hdr.nLemmas.toNat
  let dtRaw   ← natU32Array? len n lay.dtOff hdr.nDt.toNat
  let dts     ← decodeDtTable? dtRaw
  some { hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dtRaw, dts }

/-- 128-bit little-endian `Nat` value of a 16-byte `RawRecord`. -/
@[expose] public def rawRecToNat (r : RawRecord) : Nat :=
  r.w0.toNat + 4294967296 * (r.w1.toNat + 4294967296 * (r.w2.toNat + 4294967296 * r.w3.toNat))

/-- `dacFoldK` step matching each extracted `elemBits`-bit chunk left-to-right against `xs`. -/
@[expose] public def matchChunkNat {α : Type} (toNat : α → Nat) (_idx w : Nat) :
    Option (List α) → Option (List α)
  | some (x :: xs) => if Nat.beq w (toNat x) then some xs else none
  | _ => none

/-- Check in `O(|xs| log |xs|)` GMP limb work that the `xs.length` consecutive `elemBits`-bit
items at byte offset `off` in `(len, n)` match `xs` via `toNat`. -/
@[expose] public def matchNatPrefixK {α : Type} (toNat : α → Nat)
    (elemBytes elemBits baseMask len n off : Nat) (xs : List α) : Bool :=
  if off + elemBytes * xs.length ≤ len then
    (dacFoldK (matchChunkNat toNat) elemBits baseMask xs.length (Nat.shiftRight n (8 * off))
      (some xs)).isSome
  else
    false

/-- `O(|p| log |p|)` prefix-only kernel check for `SundanceProb`: validates the `PROB` header of
`(len, n)` (`len == lay.totalBytes`, `nLemmas == 0`, `nDt == p.dtRaw.size`, exact
`sorts`/`syms`/`asserts` counts, `≥` counts for `nodes`/`pool`/`lits`), matches `sorts`, `syms`,
`asserts`, and `p`'s prefixes of `nodes`, `pool`, `lits` without decoding solver-appended
extensions, and checks `p`'s internal symbol/assertion/node bounds (`nodesOkB`). -/
@[expose] public def checkProbPrefixNat (p : SundanceProb) (len n : Nat) : Bool :=
  match natU32Array? len (probHdrBitsK n) 0 probHeaderWords with
  | none => false
  | some hdrWs =>
    match ProbHeader.ofWords? hdrWs with
    | none => false
    | some hdr =>
      let lay := hdr.layout
      let pSorts := p.sorts.toList
      let pSyms := p.syms.toList
      let pNodes := p.nodes.toList
      let pPool := p.pool.toList
      let pLits := p.lits.toList
      let pAsserts := p.asserts.toList
      let nNodesP := pNodes.length
      let nPoolP := pPool.length
      let nLitsP := pLits.length
      hdr.headerValid &&
      (hdr.probBytes.toNat == lay.totalBytes) &&
      (len == lay.totalBytes) &&
      (hdr.nLemmas == 0) &&
      (hdr.nDt.toNat == p.dtRaw.size) &&
      decide (decodeDtTable? p.dtRaw = some p.dts) &&
      (hdr.nSorts.toNat == pSorts.length) &&
      (hdr.nSyms.toNat == pSyms.length) &&
      (hdr.nAsserts.toNat == pAsserts.length) &&
      decide (nNodesP ≤ hdr.nNodes.toNat) &&
      decide (nPoolP ≤ hdr.nPool.toNat) &&
      decide (nLitsP ≤ hdr.nLit.toNat) &&
      pSyms.all (fun sr =>
        SymRec.arityValid sr.arity && decide (sr.argPoolOff.toNat + sr.arity.toNat ≤ nPoolP)) &&
      pAsserts.all (fun t => decide (t.toNat < nNodesP)) &&
      nodesOkB p.pool nLitsP nNodesP pNodes &&
      matchNatPrefixK (fun r : SortRec => rawRecToNat r.toRaw) 16 128 mask128K len n lay.sortOff
        pSorts &&
      matchNatPrefixK (fun r : SymRec => rawRecToNat r.toRaw) 16 128 mask128K len n lay.symOff
        pSyms &&
      matchNatPrefixK (fun r : NodeRec => rawRecToNat r.toRaw) 16 128 mask128K len n lay.nodeOff
        pNodes &&
      matchNatPrefixK UInt32.toNat 4 32 4294967295 len n lay.poolOff pPool &&
      matchNatPrefixK UInt64.toNat 8 64 18446744073709551615 len n lay.litOff pLits &&
      matchNatPrefixK UInt32.toNat 4 32 4294967295 len n lay.assertOff pAsserts &&
      matchNatPrefixK UInt32.toNat 4 32 4294967295 len n lay.dtOff p.dtRaw.toList

/-! ## Correctness -/

private theorem decodeBytesAux_add (m a b : Nat) :
    decodeBytesAux m (a + b) = decodeBytesAux m a ++ decodeBytesAux (m >>> (8 * a)) b := by
  rw [← List.take_append_drop a (decodeBytesAux m (a + b)),
    take_decodeBytesAux _ (Nat.le_add_right a b), drop_decodeBytesAux, Nat.add_sub_cancel_left]

private theorem decodeBytesAux_four (m : Nat) :
    decodeBytesAux m 4 = u32ToBytesLE (UInt32.ofNat (m % 2 ^ 32)) := by
  refine (decodeBytesAux_eq_iff m (u32ToBytesLE (UInt32.ofNat (m % 2 ^ 32)))).mpr ?_
  rw [u32ToBytesLE_length, littleEndian_u32ToBytesLE, UInt32.toNat_ofNat', Nat.mod_mod]

private theorem decodeBytesAux_eight (m : Nat) :
    decodeBytesAux m 8 = u64ToBytesLE (UInt64.ofNat (m % 2 ^ 64)) := by
  refine (decodeBytesAux_eq_iff m (u64ToBytesLE (UInt64.ofNat (m % 2 ^ 64)))).mpr ?_
  rw [u64ToBytesLE_length, littleEndian_u64ToBytesLE, UInt64.toNat_ofNat', Nat.mod_mod]

private theorem decodeBytesAux_sixteen (m : Nat) :
    decodeBytesAux m 16 = (rawOfNat (m % 2 ^ 128)).toBytesLE := by
  rw [← decodeBytesAux_mod m 16]
  change decodeBytesAux (m % 2 ^ 128) (4 + (4 + (4 + 4))) = _
  generalize m % 2 ^ 128 = r
  rw [decodeBytesAux_add, decodeBytesAux_add, decodeBytesAux_add,
    decodeBytesAux_four, decodeBytesAux_four, decodeBytesAux_four, decodeBytesAux_four,
    ← Nat.shiftRight_add, ← Nat.shiftRight_add, ← List.append_assoc, ← List.append_assoc]
  rfl

private theorem decodeU32ListAux_cons4 {k : Nat} {acc : List UInt32} {rest : List UInt8} :
    ∀ {bs : List UInt8}, bs.length = 4 → decodeU32ListAux (k + 1) (bs ++ rest) acc =
      match u32OfBytesLE? bs with
      | some w => decodeU32ListAux k rest (w :: acc)
      | none => none
  | [_, _, _, _], _ => rfl

private theorem decodeU32ListAux_bytes :
    ∀ (m cnt : Nat) (acc : List UInt32),
      decodeU32ListAux cnt (decodeBytesAux m (4 * cnt)) acc = some (natU32s m cnt acc)
  | _, 0, _ => rfl
  | m, k + 1, acc => by
    rw [Nat.mul_succ, Nat.add_comm _ 4, decodeBytesAux_add, decodeBytesAux_four,
      decodeU32ListAux_cons4 (u32ToBytesLE_length _), u32OfBytesLE?_toBytesLE]
    exact decodeU32ListAux_bytes (m >>> 32) k _

private theorem decodeU64ListAux_cons8 {k : Nat} {acc : List UInt64} {rest : List UInt8} :
    ∀ {bs : List UInt8}, bs.length = 8 → decodeU64ListAux (k + 1) (bs ++ rest) acc =
      match u64OfBytesLE? bs with
      | some w => decodeU64ListAux k rest (w :: acc)
      | none => none
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem decodeU64ListAux_bytes :
    ∀ (m cnt : Nat) (acc : List UInt64),
      decodeU64ListAux cnt (decodeBytesAux m (8 * cnt)) acc = some (natU64s m cnt acc)
  | _, 0, _ => rfl
  | m, k + 1, acc => by
    rw [Nat.mul_succ, Nat.add_comm _ 8, decodeBytesAux_add, decodeBytesAux_eight,
      decodeU64ListAux_cons8 (u64ToBytesLE_length _), u64OfBytesLE?_toBytesLE]
    exact decodeU64ListAux_bytes (m >>> 64) k _

private theorem decodeRec16ListAux_bytes {α : Type} (g : RawRecord → Option α) :
    ∀ (m cnt : Nat) (acc : List α),
      decodeRec16ListAux (fun bs => RawRecord.ofBytesLE? bs >>= g) cnt
        (decodeBytesAux m (16 * cnt)) acc = natRecs g m cnt acc
  | _, 0, _ => rfl
  | m, k + 1, acc => by
    have h16 : 16 ≤ 16 * (k + 1) := Nat.le_mul_of_pos_right 16 (Nat.succ_pos k)
    have hlen : ¬ (decodeBytesAux m (16 * (k + 1))).length < 16 := by
      rw [decodeBytesAux_length]; exact Nat.not_lt.mpr h16
    dsimp only [decodeRec16ListAux, natRecs]
    rw [ite_eq_right hlen, take_decodeBytesAux _ h16, drop_decodeBytesAux, decodeBytesAux_sixteen,
      RawRecord.ofBytesLE?_toBytesLE, Option.bind_eq_bind, Option.bind_some,
      show 16 * (k + 1) - 16 = 16 * k by rw [Nat.mul_succ, Nat.add_sub_cancel],
      show 8 * 16 = 128 from rfl]
    cases g (rawOfNat (m % 2 ^ 128)) with
    | none => rfl
    | some r => exact decodeRec16ListAux_bytes g (m >>> 128) k (r :: acc)

public theorem decodeU32Array?_bytes (len n off cnt : Nat) :
    decodeU32Array? (decodeBytesAux n len) off cnt = natU32Array? len n off cnt := by
  unfold decodeU32Array? natU32Array?
  rw [decodeBytesAux_length]
  by_cases h : off + 4 * cnt ≤ len
  · rw [ite_eq_left h, ite_eq_left h, sliceBytes, slice_decodeBytesAux n h,
      decodeU32ListAux_bytes]; rfl
  · rw [ite_eq_right h, ite_eq_right h]

private theorem decodeU64Array?_bytes (len n off cnt : Nat) :
    decodeU64Array? (decodeBytesAux n len) off cnt = natU64Array? len n off cnt := by
  unfold decodeU64Array? natU64Array?
  rw [decodeBytesAux_length]
  by_cases h : off + 8 * cnt ≤ len
  · rw [ite_eq_left h, ite_eq_left h, sliceBytes, slice_decodeBytesAux n h,
      decodeU64ListAux_bytes]; rfl
  · rw [ite_eq_right h, ite_eq_right h]

private theorem decodeRecs_bytes {α : Type} (g : RawRecord → Option α) (len n off cnt : Nat) :
    (if off + recordBytes * cnt ≤ len then
      (decodeRec16ListAux (fun bs => RawRecord.ofBytesLE? bs >>= g) cnt
        (sliceBytes (decodeBytesAux n len) off (recordBytes * cnt)) []).map List.toArray
    else none) = natRecArray? g len n off cnt := by
  unfold natRecArray?
  by_cases h : off + recordBytes * cnt ≤ len
  · rw [ite_eq_left h, ite_eq_left h, sliceBytes, slice_decodeBytesAux n h,
      recordBytes, decodeRec16ListAux_bytes]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem decodeSortRecs?_bytes (len n off cnt : Nat) :
    decodeSortRecs? (decodeBytesAux n len) off cnt = natRecArray? SortRec.ofRaw? len n off cnt := by
  unfold decodeSortRecs?; rw [decodeBytesAux_length]; exact decodeRecs_bytes _ len n off cnt

private theorem decodeSymRecs?_bytes (len n off cnt : Nat) :
    decodeSymRecs? (decodeBytesAux n len) off cnt = natRecArray? SymRec.ofRaw? len n off cnt := by
  unfold decodeSymRecs?; rw [decodeBytesAux_length]; exact decodeRecs_bytes _ len n off cnt

private theorem decodeNodeRecs?_bytes (len n off cnt : Nat) :
    decodeNodeRecs? (decodeBytesAux n len) off cnt = natRecArray? NodeRec.ofRaw? len n off cnt := by
  unfold decodeNodeRecs?; rw [decodeBytesAux_length]; exact decodeRecs_bytes _ len n off cnt

/-- **The fast decoder agrees with `decodeProbBytes?` on the bytes of `⟨len, n⟩`.** -/
public theorem decodeProbNat?_eq (len n : Nat) :
    decodeProbNat? len n = decodeProbBytes? (SizedBytes.toList ⟨len, n⟩) := by
  simp only [SizedBytes.toList, decodeProbBytes?, decodeProbNat?, decodeU32Array?_bytes,
    decodeU64Array?_bytes, decodeSortRecs?_bytes, decodeSymRecs?_bytes, decodeNodeRecs?_bytes,
    decodeBytesAux_length]

/-! ## Prefix-only verification correctness -/

private theorem mul_mask_add2 (B : Nat) :
    (2 ^ B - 1) * ((2 ^ B - 1) + 2) = 2 ^ (B + B) - 1 := by
  have hx : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  rw [Nat.pow_add]
  generalize 2 ^ B = x at hx ⊢
  have h1 : x - 1 + 2 = x + 1 := by omega
  have hsq : x ≤ x * x := Nat.le_mul_of_pos_right x hx
  rw [h1, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
  omega

private theorem mask512K_eq_pow {m : Nat} (hm : m = 256 + 256) : mask512K = 2 ^ m - 1 := by
  unfold mask512K; dsimp only
  have hm128 : mask128K = 2 ^ 128 - 1 := rfl
  change ((mask128K * (mask128K + 2)) * ((mask128K * (mask128K + 2)) + 2)) = 2 ^ m - 1
  rw [hm128, mul_mask_add2 128, mul_mask_add2 256, ← hm]

public theorem natU32Array?_probHdrBitsK (len n : Nat) :
    natU32Array? len (probHdrBitsK n) 0 probHeaderWords =
      natU32Array? len n 0 probHeaderWords := by
  rw [← decodeU32Array?_bytes, ← decodeU32Array?_bytes]
  unfold decodeU32Array?
  rw [decodeBytesAux_length, decodeBytesAux_length]
  by_cases h : 0 + 4 * probHeaderWords ≤ len
  · rw [ite_eq_left h, ite_eq_left h, sliceBytes, sliceBytes,
      slice_decodeBytesAux _ h, slice_decodeBytesAux _ h]
    dsimp only [Nat.mul_zero, Nat.shiftRight_zero]
    have hmod : probHdrBitsK n = n % 2 ^ (8 * (4 * probHeaderWords)) := by
      unfold probHdrBitsK
      rw [mask512K_eq_pow (m := 8 * (4 * probHeaderWords)) rfl, land_pow_sub_one]
    rw [hmod, decodeBytesAux_mod]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem littleEndian_rawRecord_toBytesLE (r : RawRecord) :
    littleEndian r.toBytesLE = rawRecToNat r := by
  unfold RawRecord.toBytesLE rawRecToNat
  simp only [List.append_assoc, littleEndian_append, u32ToBytesLE_length,
    littleEndian_u32ToBytesLE]

private theorem seqFoldK_matchChunkNat_none {α : Type} (toNat : α → Nat) (eb bm : Nat) :
    ∀ (k idx s : Nat), seqFoldK (matchChunkNat toNat) eb bm k idx s none = none
  | 0, _, _ => rfl
  | k + 1, idx, s => seqFoldK_matchChunkNat_none toNat eb bm k (idx + 1) (Nat.shiftRight s eb)

private theorem seqFoldK_matchChunkNat_isSome {α : Type} (elemBytes : Nat)
    (enc : α → List UInt8) (toNat : α → Nat)
    (hlen : ∀ x, (enc x).length = elemBytes)
    (hle : ∀ x, littleEndian (enc x) = toNat x) :
    ∀ (xs : List α) (idx s : Nat),
      (seqFoldK (matchChunkNat toNat) (8 * elemBytes) (2 ^ (8 * elemBytes) - 1)
        xs.length idx s (some xs)).isSome = true →
      decodeBytesAux s (elemBytes * xs.length) = encodeChunksSpec enc xs
  | [], _, _, _ => rfl
  | x :: xs, idx, s, h => by
    rw [List.length_cons, seqFoldK_succ] at h
    dsimp only [matchChunkNat] at h
    cases heq : Nat.beq (Nat.land s (2 ^ (8 * elemBytes) - 1)) (toNat x) with
    | false =>
      rw [heq, ite_eq_right Bool.false_ne_true, seqFoldK_matchChunkNat_none] at h
      cases h
    | true =>
      rw [heq, ite_eq_left rfl] at h
      have hhead : decodeBytesAux s elemBytes = enc x := by
        rw [← hlen x, decodeBytesAux_eq_iff, hlen x, ← land_pow_sub_one, hle x]
        exact Nat.eq_of_beq_eq_true heq
      have htail : decodeBytesAux (s >>> (8 * elemBytes)) (elemBytes * xs.length) =
          encodeChunksSpec enc xs :=
        seqFoldK_matchChunkNat_isSome elemBytes enc toNat hlen hle xs (idx + 1) _ h
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ elemBytes,
        decodeBytesAux_add, hhead, htail]
      rfl

private theorem matchNatPrefixK_spec {α : Type} (elemBytes : Nat) (enc : α → List UInt8)
    (toNat : α → Nat) (baseMask : Nat)
    (hlen : ∀ x, (enc x).length = elemBytes)
    (hle : ∀ x, littleEndian (enc x) = toNat x)
    (hEven : (8 * elemBytes) % 2 = 0) (hPos : 1 ≤ 8 * elemBytes)
    (hMask : baseMask = 2 ^ (8 * elemBytes) - 1)
    {len n off : Nat} {xs : List α} (hsz : xs.length ≤ 2 ^ 33)
    (hm : matchNatPrefixK toNat elemBytes (8 * elemBytes) baseMask len n off xs = true) :
    off + elemBytes * xs.length ≤ len ∧
      sliceBytes (SizedBytes.toList ⟨len, n⟩) off (elemBytes * xs.length) =
        encodeChunksSpec enc xs := by
  unfold matchNatPrefixK at hm
  by_cases hleLen : off + elemBytes * xs.length ≤ len
  · rw [ite_eq_left hleLen] at hm
    subst hMask
    rw [dacFoldK_eq_seqFoldK _ (8 * elemBytes) (2 ^ (8 * elemBytes) - 1)
      hEven hPos rfl hsz] at hm
    refine ⟨hleLen, ?_⟩
    rw [SizedBytes.toList, sliceBytes, slice_decodeBytesAux n hleLen]
    exact seqFoldK_matchChunkNat_isSome elemBytes enc toNat hlen hle xs 0 _ hm
  · rw [ite_eq_right hleLen] at hm; cases hm

private theorem decodeU32ListAux_acc :
    ∀ (k : Nat) (bs : List UInt8) (acc : List UInt32),
      decodeU32ListAux k bs acc = (decodeU32ListAux k bs []).map (acc.reverse ++ ·)
  | 0, [], acc => congrArg some (List.append_nil acc.reverse).symm
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ | _ + 1, [_], _ | _ + 1, [_, _], _ | _ + 1, [_, _, _], _ => rfl
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc => by
    dsimp only [decodeU32ListAux]
    cases u32OfBytesLE? [b0, b1, b2, b3] with
    | none => rfl
    | some w =>
      dsimp only
      rw [decodeU32ListAux_acc k rest (w :: acc), decodeU32ListAux_acc k rest [w]]
      cases decodeU32ListAux k rest [] with
      | none => rfl
      | some l =>
        dsimp only [Option.map]
        rw [List.reverse_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc]

private theorem decodeU32ListAux_prefix :
    ∀ (xs : List UInt32) (rem : Nat) (tail : List UInt8) (out : List UInt32),
      decodeU32ListAux (xs.length + rem) (encodeChunksSpec u32ToBytesLE xs ++ tail) [] =
        some out →
      ∃ suf, out = xs ++ suf
  | [], _, _, out, _ => ⟨out, rfl⟩
  | x :: xs, rem, tail, out, h => by
    dsimp only [List.length_cons, encodeChunksSpec] at h
    rw [Nat.succ_add, List.append_assoc,
      decodeU32ListAux_cons4 (u32ToBytesLE_length x), u32OfBytesLE?_toBytesLE x] at h
    dsimp only at h
    rw [decodeU32ListAux_acc] at h
    cases hd : decodeU32ListAux (xs.length + rem) (encodeChunksSpec u32ToBytesLE xs ++ tail) [] with
    | none => rw [hd] at h; cases h
    | some out' =>
      rw [hd] at h
      injection h with h
      obtain ⟨suf, rfl⟩ := decodeU32ListAux_prefix xs rem tail out' hd
      exact ⟨suf, h.symm⟩

private theorem decodeU64ListAux_acc :
    ∀ (k : Nat) (bs : List UInt8) (acc : List UInt64),
      decodeU64ListAux k bs acc = (decodeU64ListAux k bs []).map (acc.reverse ++ ·)
  | 0, [], acc => congrArg some (List.append_nil acc.reverse).symm
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ | _ + 1, [_], _ | _ + 1, [_, _], _ | _ + 1, [_, _, _], _
  | _ + 1, [_, _, _, _], _ | _ + 1, [_, _, _, _, _], _ | _ + 1, [_, _, _, _, _, _], _
  | _ + 1, [_, _, _, _, _, _, _], _ => rfl
  | k + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, acc => by
    dsimp only [decodeU64ListAux]
    cases u64OfBytesLE? [b0, b1, b2, b3, b4, b5, b6, b7] with
    | none => rfl
    | some w =>
      dsimp only
      rw [decodeU64ListAux_acc k rest (w :: acc), decodeU64ListAux_acc k rest [w]]
      cases decodeU64ListAux k rest [] with
      | none => rfl
      | some l =>
        dsimp only [Option.map]
        rw [List.reverse_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc]

private theorem decodeU64ListAux_prefix :
    ∀ (xs : List UInt64) (rem : Nat) (tail : List UInt8) (out : List UInt64),
      decodeU64ListAux (xs.length + rem) (encodeChunksSpec u64ToBytesLE xs ++ tail) [] =
        some out →
      ∃ suf, out = xs ++ suf
  | [], _, _, out, _ => ⟨out, rfl⟩
  | x :: xs, rem, tail, out, h => by
    dsimp only [List.length_cons, encodeChunksSpec] at h
    rw [Nat.succ_add, List.append_assoc,
      decodeU64ListAux_cons8 (u64ToBytesLE_length x), u64OfBytesLE?_toBytesLE x] at h
    dsimp only at h
    rw [decodeU64ListAux_acc] at h
    cases hd : decodeU64ListAux (xs.length + rem) (encodeChunksSpec u64ToBytesLE xs ++ tail) [] with
    | none => rw [hd] at h; cases h
    | some out' =>
      rw [hd] at h
      injection h with h
      obtain ⟨suf, rfl⟩ := decodeU64ListAux_prefix xs rem tail out' hd
      exact ⟨suf, h.symm⟩

private theorem decodeRec16ListAux_acc {α : Type} (dec : List UInt8 → Option α) :
    ∀ (k : Nat) (bs : List UInt8) (acc : List α),
      decodeRec16ListAux dec k bs acc = (decodeRec16ListAux dec k bs []).map (acc.reverse ++ ·)
  | 0, [], acc => congrArg some (List.append_nil acc.reverse).symm
  | 0, _ :: _, _ => rfl
  | k + 1, bs, acc => by
    dsimp only [decodeRec16ListAux]
    by_cases hlt : bs.length < 16
    · rw [ite_eq_left hlt, ite_eq_left hlt]; rfl
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      cases dec (bs.take 16) with
      | none => rfl
      | some r =>
        dsimp only
        rw [decodeRec16ListAux_acc dec k (bs.drop 16) (r :: acc),
          decodeRec16ListAux_acc dec k (bs.drop 16) [r]]
        cases decodeRec16ListAux dec k (bs.drop 16) [] with
        | none => rfl
        | some l =>
          dsimp only [Option.map]
          rw [List.reverse_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc]

private theorem decodeRec16ListAux_prefix {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (hlen : ∀ x, (enc x).length = 16) :
    ∀ (xs : List α) (rem : Nat) (tail : List UInt8) (out : List α),
      (∀ x ∈ xs, dec (enc x) = some x) →
      decodeRec16ListAux dec (xs.length + rem) (encodeChunksSpec enc xs ++ tail) [] = some out →
      ∃ suf, out = xs ++ suf
  | [], _, _, out, _, _ => ⟨out, rfl⟩
  | x :: xs, rem, tail, out, hinv, h => by
    have h16 := hlen x
    have hge : ¬ (enc x ++ (encodeChunksSpec enc xs ++ tail)).length < 16 := by
      rw [List.length_append, h16]; exact Nat.not_lt.mpr (Nat.le_add_right 16 _)
    dsimp only [List.length_cons, encodeChunksSpec] at h
    rw [Nat.succ_add, List.append_assoc] at h
    dsimp only [decodeRec16ListAux] at h
    rw [ite_eq_right hge, ← h16, List.take_left, List.drop_left, hinv x List.mem_cons_self] at h
    dsimp only at h
    rw [decodeRec16ListAux_acc] at h
    cases hd : decodeRec16ListAux dec (xs.length + rem) (encodeChunksSpec enc xs ++ tail) [] with
    | none => rw [hd] at h; cases h
    | some out' =>
      rw [hd] at h
      injection h with h
      obtain ⟨suf, rfl⟩ := decodeRec16ListAux_prefix enc dec hlen xs rem tail out'
        (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) hd
      exact ⟨suf, h.symm⟩

private theorem bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α}
    (h : (if c then none else x) = some y) : ¬ c ∧ x = some y := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- Unpack every header check and section decode from `decodeProbBytes? bs = some q`. -/
public theorem decodeProbBytes?_split {bs : List UInt8} {q : SundanceProb}
    (hdec : decodeProbBytes? bs = some q) :
    q.hdr.headerValid = true ∧ q.hdr.probBytes.toNat = q.hdr.layout.totalBytes ∧
    bs.length = q.hdr.layout.totalBytes ∧
    decodeU32Array? bs 0 probHeaderWords = some q.hdr.toWords ∧
    decodeSortRecs? bs q.hdr.layout.sortOff q.hdr.nSorts.toNat = some q.sorts ∧
    decodeSymRecs? bs q.hdr.layout.symOff q.hdr.nSyms.toNat = some q.syms ∧
    decodeNodeRecs? bs q.hdr.layout.nodeOff q.hdr.nNodes.toNat = some q.nodes ∧
    decodeU32Array? bs q.hdr.layout.poolOff q.hdr.nPool.toNat = some q.pool ∧
    decodeU64Array? bs q.hdr.layout.litOff q.hdr.nLit.toNat = some q.lits ∧
    decodeU32Array? bs q.hdr.layout.assertOff q.hdr.nAsserts.toNat = some q.asserts ∧
    decodeU32Array? bs q.hdr.layout.lemmaOff q.hdr.nLemmas.toNat = some q.lemmas ∧
    decodeU32Array? bs q.hdr.layout.dtOff q.hdr.nDt.toNat = some q.dtRaw ∧
    decodeDtTable? q.dtRaw = some q.dts := by
  unfold decodeProbBytes? at hdec
  obtain ⟨hdrWs, h0, hdec⟩ := bind_eq_some hdec
  obtain ⟨hdr, h1, hdec⟩ := bind_eq_some hdec
  obtain ⟨hv, hdec⟩ := ite_none_some hdec
  obtain ⟨hb, hdec⟩ := ite_none_some hdec
  obtain ⟨hl, hdec⟩ := ite_none_some hdec
  obtain ⟨sorts, h2, hdec⟩ := bind_eq_some hdec
  obtain ⟨syms, h3, hdec⟩ := bind_eq_some hdec
  obtain ⟨nodes, h4, hdec⟩ := bind_eq_some hdec
  obtain ⟨pool, h5, hdec⟩ := bind_eq_some hdec
  obtain ⟨lits, h6, hdec⟩ := bind_eq_some hdec
  obtain ⟨asserts, h7, hdec⟩ := bind_eq_some hdec
  obtain ⟨lemmas, h8, hdec⟩ := bind_eq_some hdec
  obtain ⟨dtRaw, h9, hdec⟩ := bind_eq_some hdec
  obtain ⟨dts, h10, hdec⟩ := bind_eq_some hdec
  injection hdec with hdec; subst hdec
  rw [← toWords_of_probHeaderOfWords? h1] at h0
  have hv' : hdr.headerValid = true := by
    cases hhv : hdr.headerValid
    · exact absurd (by rw [hhv]; rfl) hv
    · rfl
  exact ⟨hv', bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hb),
    bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hl),
    h0, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true a b |>.mp h

private structure PrefixNatFacts (p : SundanceProb) (len n : Nat) (hdr : ProbHeader) : Prop where
  hdrWords : natU32Array? len (probHdrBitsK n) 0 probHeaderWords = some hdr.toWords
  valid : hdr.headerValid = true
  probBytes : hdr.probBytes.toNat = hdr.layout.totalBytes
  lenEq : len = hdr.layout.totalBytes
  nLemmas : hdr.nLemmas = 0
  nDt : hdr.nDt.toNat = p.dtRaw.size
  dtTab : decodeDtTable? p.dtRaw = some p.dts
  nSorts : hdr.nSorts.toNat = p.sorts.toList.length
  nSyms : hdr.nSyms.toNat = p.syms.toList.length
  nAsserts : hdr.nAsserts.toNat = p.asserts.toList.length
  nNodes : p.nodes.toList.length ≤ hdr.nNodes.toNat
  nPool : p.pool.toList.length ≤ hdr.nPool.toNat
  nLits : p.lits.toList.length ≤ hdr.nLit.toNat
  symsOk : ∀ sr ∈ p.syms.toList,
    SymRec.arityValid sr.arity = true ∧ sr.argPoolOff.toNat + sr.arity.toNat ≤ p.pool.toList.length
  assertsOk : ∀ t ∈ p.asserts.toList, t.toNat < p.nodes.toList.length
  nodesOk : nodesOkB p.pool p.lits.toList.length p.nodes.toList.length p.nodes.toList = true
  mSorts : matchNatPrefixK (fun r : SortRec => rawRecToNat r.toRaw) 16 128 mask128K len n
    hdr.layout.sortOff p.sorts.toList = true
  mSyms : matchNatPrefixK (fun r : SymRec => rawRecToNat r.toRaw) 16 128 mask128K len n
    hdr.layout.symOff p.syms.toList = true
  mNodes : matchNatPrefixK (fun r : NodeRec => rawRecToNat r.toRaw) 16 128 mask128K len n
    hdr.layout.nodeOff p.nodes.toList = true
  mPool : matchNatPrefixK UInt32.toNat 4 32 4294967295 len n hdr.layout.poolOff
    p.pool.toList = true
  mLits : matchNatPrefixK UInt64.toNat 8 64 18446744073709551615 len n hdr.layout.litOff
    p.lits.toList = true
  mAsserts : matchNatPrefixK UInt32.toNat 4 32 4294967295 len n hdr.layout.assertOff
    p.asserts.toList = true
  mDt : matchNatPrefixK UInt32.toNat 4 32 4294967295 len n hdr.layout.dtOff
    p.dtRaw.toList = true

private theorem checkProbPrefixNat_facts {p : SundanceProb} {len n : Nat}
    (hchk : checkProbPrefixNat p len n = true) :
    ∃ hdr : ProbHeader, PrefixNatFacts p len n hdr := by
  unfold checkProbPrefixNat at hchk
  cases h0 : natU32Array? len (probHdrBitsK n) 0 probHeaderWords with
  | none => rw [h0] at hchk; cases hchk
  | some hdrWs =>
    rw [h0] at hchk; dsimp only at hchk
    cases h1 : ProbHeader.ofWords? hdrWs with
    | none => rw [h1] at hchk; cases hchk
    | some hdr =>
      rw [h1] at hchk; dsimp only at hchk
      rw [← toWords_of_probHeaderOfWords? h1] at h0
      obtain ⟨hchk, mDt⟩ := and_true hchk
      obtain ⟨hchk, mAsserts⟩ := and_true hchk
      obtain ⟨hchk, mLits⟩ := and_true hchk
      obtain ⟨hchk, mPool⟩ := and_true hchk
      obtain ⟨hchk, mNodes⟩ := and_true hchk
      obtain ⟨hchk, mSyms⟩ := and_true hchk
      obtain ⟨hchk, mSorts⟩ := and_true hchk
      obtain ⟨hchk, nodesOk⟩ := and_true hchk
      obtain ⟨hchk, assertsOk⟩ := and_true hchk
      obtain ⟨hchk, symsOk⟩ := and_true hchk
      obtain ⟨hchk, nLits⟩ := and_true hchk
      obtain ⟨hchk, nPool⟩ := and_true hchk
      obtain ⟨hchk, nNodes⟩ := and_true hchk
      obtain ⟨hchk, nAsserts⟩ := and_true hchk
      obtain ⟨hchk, nSyms⟩ := and_true hchk
      obtain ⟨hchk, nSorts⟩ := and_true hchk
      obtain ⟨hchk, dtTab⟩ := and_true hchk
      obtain ⟨hchk, nDt⟩ := and_true hchk
      obtain ⟨hchk, nLemmas⟩ := and_true hchk
      obtain ⟨hchk, lenEq⟩ := and_true hchk
      obtain ⟨valid, probBytes⟩ := and_true hchk
      exact ⟨hdr, h0, valid, beq_iff_eq.mp probBytes, beq_iff_eq.mp lenEq, beq_iff_eq.mp nLemmas,
        beq_iff_eq.mp nDt, of_decide_eq_true dtTab, beq_iff_eq.mp nSorts, beq_iff_eq.mp nSyms,
        beq_iff_eq.mp nAsserts, of_decide_eq_true nNodes, of_decide_eq_true nPool,
        of_decide_eq_true nLits,
        fun sr hsr => let ⟨a, b⟩ := and_true (List.all_eq_true.mp symsOk sr hsr)
          ⟨a, of_decide_eq_true b⟩,
        fun t ht => of_decide_eq_true (List.all_eq_true.mp assertsOk t ht),
        nodesOk, mSorts, mSyms, mNodes, mPool, mLits, mAsserts, mDt⟩

/-- Header facts extracted from `checkProbPrefixNat p len n = true`. -/
public theorem checkProbPrefixNat_hdr {p : SundanceProb} {len n : Nat}
    (hchk : checkProbPrefixNat p len n = true) :
    ∃ hdr : ProbHeader,
      natU32Array? len (probHdrBitsK n) 0 probHeaderWords = some hdr.toWords ∧
      hdr.headerValid = true ∧ hdr.probBytes.toNat = hdr.layout.totalBytes ∧
      len = hdr.layout.totalBytes ∧ hdr.nLemmas = 0 ∧ hdr.nDt.toNat = p.dtRaw.size := by
  obtain ⟨hdr, hf⟩ := checkProbPrefixNat_facts hchk
  exact ⟨hdr, hf.hdrWords, hf.valid, hf.probBytes, hf.lenEq, hf.nLemmas, hf.nDt⟩

private theorem section_slice_split {α : Type} (elemBytes : Nat) (enc : α → List UInt8)
    (toNat : α → Nat) (baseMask : Nat) (hlen : ∀ x, (enc x).length = elemBytes)
    (hleNat : ∀ x, littleEndian (enc x) = toNat x)
    (hEven : (8 * elemBytes) % 2 = 0) (hPos : 1 ≤ 8 * elemBytes)
    (hMask : baseMask = 2 ^ (8 * elemBytes) - 1)
    {len n off totalCnt : Nat} {xs : List α}
    (hBound : off + elemBytes * totalCnt ≤ len)
    (hle : xs.length ≤ totalCnt) (hsz : xs.length ≤ 2 ^ 33)
    (hm : matchNatPrefixK toNat elemBytes (8 * elemBytes) baseMask len n off xs = true) :
    sliceBytes (SizedBytes.toList ⟨len, n⟩) off (elemBytes * totalCnt) =
      encodeChunksSpec enc xs ++
        decodeBytesAux ((n >>> (8 * off)) >>> (8 * (elemBytes * xs.length)))
          (elemBytes * (totalCnt - xs.length)) := by
  obtain ⟨hleX, hslice⟩ :=
    matchNatPrefixK_spec elemBytes enc toNat baseMask hlen hleNat hEven hPos hMask hsz hm
  rw [← hslice, SizedBytes.toList, sliceBytes, sliceBytes,
    slice_decodeBytesAux n hBound, slice_decodeBytesAux n hleX,
    show elemBytes * totalCnt = elemBytes * xs.length + elemBytes * (totalCnt - xs.length) by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle],
    decodeBytesAux_add]

private theorem section_decode_elim {β : Type} {c : Prop} [Decidable c]
    {opt : Option (List β)} {out : Array β}
    (h : (if c then opt.map List.toArray else none) = some out) :
    c ∧ ∃ outL, opt = some outL ∧ out = outL.toArray := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    cases ho : opt with
    | none => rw [ho] at h; cases h
    | some outL => rw [ho] at h; injection h with h; exact ⟨hc, outL, rfl, h.symm⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem u32Section_prefix {len n off totalCnt : Nat} {xs : List UInt32} {out : Array UInt32}
    (hdec : decodeU32Array? (SizedBytes.toList ⟨len, n⟩) off totalCnt = some out)
    (hle : xs.length ≤ totalCnt) (hsz : xs.length ≤ 2 ^ 33)
    (hm : matchNatPrefixK UInt32.toNat 4 32 4294967295 len n off xs = true) :
    ∃ suf, out.toList = xs ++ suf := by
  unfold decodeU32Array? at hdec; rw [SizedBytes.toList_length] at hdec
  obtain ⟨hBound, outL, hd, rfl⟩ := section_decode_elim hdec
  rw [section_slice_split 4 u32ToBytesLE UInt32.toNat 4294967295 (fun _ => rfl)
      littleEndian_u32ToBytesLE (by decide) (by decide) rfl hBound hle hsz hm,
    ← Nat.add_sub_of_le hle] at hd
  exact decodeU32ListAux_prefix xs (totalCnt - xs.length) _ outL hd

private theorem u64Section_prefix {len n off totalCnt : Nat} {xs : List UInt64} {out : Array UInt64}
    (hdec : decodeU64Array? (SizedBytes.toList ⟨len, n⟩) off totalCnt = some out)
    (hle : xs.length ≤ totalCnt) (hsz : xs.length ≤ 2 ^ 33)
    (hm : matchNatPrefixK UInt64.toNat 8 64 18446744073709551615 len n off xs = true) :
    ∃ suf, out.toList = xs ++ suf := by
  unfold decodeU64Array? at hdec; rw [SizedBytes.toList_length] at hdec
  obtain ⟨hBound, outL, hd, rfl⟩ := section_decode_elim hdec
  rw [section_slice_split 8 u64ToBytesLE UInt64.toNat 18446744073709551615 (fun _ => rfl)
      littleEndian_u64ToBytesLE (by decide) (by decide) rfl hBound hle hsz hm,
    ← Nat.add_sub_of_le hle] at hd
  exact decodeU64ListAux_prefix xs (totalCnt - xs.length) _ outL hd

private theorem rec16Section_prefix {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option α) (toRaw : α → RawRecord)
    (P : α → Prop) (hEnc : ∀ x, enc x = (toRaw x).toBytesLE)
    (hinv : ∀ x, P x → dec (enc x) = some x)
    {len n off totalCnt : Nat} {xs : List α} {out : Array α}
    (hdec : (if off + recordBytes * totalCnt ≤ (SizedBytes.toList ⟨len, n⟩).length then
        (decodeRec16ListAux dec totalCnt
          (sliceBytes (SizedBytes.toList ⟨len, n⟩) off (recordBytes * totalCnt)) []).map
          List.toArray
      else none) = some out)
    (hle : xs.length ≤ totalCnt) (hsz : xs.length ≤ 2 ^ 33) (hP : ∀ x ∈ xs, P x)
    (hm : matchNatPrefixK (fun x => rawRecToNat (toRaw x)) 16 128 mask128K len n off xs = true) :
    ∃ suf, out.toList = xs ++ suf := by
  have hlen16 : ∀ x, (enc x).length = 16 := fun x => by rw [hEnc x, RawRecord.toBytesLE_length]; rfl
  have hleNat : ∀ x, littleEndian (enc x) = rawRecToNat (toRaw x) := fun x => by
    rw [hEnc x, littleEndian_rawRecord_toBytesLE]
  rw [SizedBytes.toList_length] at hdec
  obtain ⟨hBound, outL, hd, rfl⟩ := section_decode_elim hdec
  change off + 16 * totalCnt ≤ len at hBound
  change decodeRec16ListAux dec totalCnt
    (sliceBytes (SizedBytes.toList ⟨len, n⟩) off (16 * totalCnt)) [] = some outL at hd
  rw [section_slice_split 16 enc (fun x => rawRecToNat (toRaw x)) mask128K hlen16 hleNat
      (by decide) (by decide) rfl hBound hle hsz hm,
    ← Nat.add_sub_of_le hle] at hd
  exact decodeRec16ListAux_prefix enc dec hlen16 xs (totalCnt - xs.length) _ outL
    (fun x hx => hinv x (hP x hx)) hd

private theorem list_eq_of_prefix_len {α : Type} {xs ys : List α}
    (hp : ∃ suf, ys = xs ++ suf) (hl : xs.length = ys.length) : xs = ys := by
  obtain ⟨suf, rfl⟩ := hp
  have : suf.length = 0 := by rw [List.length_append] at hl; omega
  rw [List.eq_nil_of_length_eq_zero this, List.append_nil]

private theorem u32List_len_eq :
    ∀ k xs acc out, decodeU32ListAux k xs acc = some out → out.length = acc.length + k
  | 0, [], acc, out, hd => by injection hd with hd; rw [← hd, List.length_reverse, Nat.add_zero]
  | 0, _ :: _, _, _, hd => nomatch hd
  | _ + 1, [], _, _, hd | _ + 1, [_], _, _, hd
  | _ + 1, [_, _], _, _, hd | _ + 1, [_, _, _], _, _, hd => nomatch hd
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc, out, hd => by
    dsimp only [decodeU32ListAux] at hd
    cases hu : u32OfBytesLE? [b0, b1, b2, b3] with
    | none => rw [hu] at hd; cases hd
    | some w =>
      rw [hu] at hd
      have := u32List_len_eq k rest (w :: acc) out hd
      rw [List.length_cons] at this; omega

private theorem u32Array_size_eq_of_decode {bs : List UInt8} {off cnt : Nat} {arr : Array UInt32}
    (h : decodeU32Array? bs off cnt = some arr) : arr.size = cnt := by
  unfold decodeU32Array? at h
  obtain ⟨_, l, hl, rfl⟩ := section_decode_elim h
  rw [List.size_toArray]; exact (u32List_len_eq cnt _ [] l hl).trans (Nat.zero_add cnt)

private theorem rec16_size_eq {α : Type} {dec : List UInt8 → Option α} :
    ∀ k xs acc out, decodeRec16ListAux dec k xs acc = some out → out.length = acc.length + k
  | 0, [], acc, out, hd => by injection hd with hd; rw [← hd, List.length_reverse, Nat.add_zero]
  | 0, _ :: _, _, _, hd => nomatch hd
  | k + 1, bs, acc, out, hd => by
    dsimp only [decodeRec16ListAux] at hd
    by_cases hlt : bs.length < 16
    · rw [ite_eq_left hlt] at hd; cases hd
    · rw [ite_eq_right hlt] at hd
      cases hdec : dec (bs.take 16) with
      | none => rw [hdec] at hd; cases hd
      | some r =>
        rw [hdec] at hd
        have := rec16_size_eq k (bs.drop 16) (r :: acc) out hd
        rw [List.length_cons] at this; omega

private theorem rec16Array_size_eq {α : Type} {dec : List UInt8 → Option α}
    {bs : List UInt8} {off cnt : Nat} {arr : Array α}
    (h : (if off + recordBytes * cnt ≤ bs.length then
        (decodeRec16ListAux dec cnt (sliceBytes bs off (recordBytes * cnt)) []).map List.toArray
      else none) = some arr) : arr.toList.length = cnt := by
  obtain ⟨_, l, hl, rfl⟩ := section_decode_elim h
  rw [List.toList_toArray]; exact (rec16_size_eq cnt _ [] l hl).trans (Nat.zero_add cnt)

private theorem u32_lt_2pow33 (w : UInt32) : w.toNat < 2 ^ 33 :=
  Nat.lt_trans w.toBitVec.isLt (by decide)

/-- The `PROB.DT` words decoded from `(len, n)` under `checkProbPrefixNat p len n` are
`p.dtRaw`, which decodes to `p.dts`. -/
public theorem checkProbPrefixNat_dtWords {p : SundanceProb} {len n : Nat} {hdr : ProbHeader}
    {out : Array UInt32} (hchk : checkProbPrefixNat p len n = true)
    (h0 : natU32Array? len (probHdrBitsK n) 0 probHeaderWords = some hdr.toWords)
    (hdec : decodeU32Array? (SizedBytes.toList ⟨len, n⟩) hdr.layout.dtOff hdr.nDt.toNat =
      some out) :
    out = p.dtRaw ∧ decodeDtTable? p.dtRaw = some p.dts := by
  obtain ⟨hdr', hf⟩ := checkProbPrefixNat_facts hchk
  have hEq : hdr' = hdr := by
    have := congrArg ProbHeader.ofWords? (Option.some.inj (hf.hdrWords.symm.trans h0))
    rwa [ProbHeader.ofWords?_toWords, ProbHeader.ofWords?_toWords, Option.some.injEq] at this
  subst hEq
  have hlt := u32_lt_2pow33 hdr'.nDt
  have hsz := u32Array_size_eq_of_decode hdec
  have hp := u32Section_prefix hdec (by rw [Array.length_toList, ← hf.nDt]; exact Nat.le_refl _)
    (by rw [Array.length_toList, ← hf.nDt]; exact Nat.le_of_lt hlt) hf.mDt
  exact ⟨(Array.toList_inj.mp (list_eq_of_prefix_len hp
    (by rw [Array.length_toList, Array.length_toList, hsz, hf.nDt]))).symm, hf.dtTab⟩

/-- **Prefix-only soundness bridge (`O(|p|)`)**: if `decodeProbBytes?` succeeds on
`SizedBytes.toList ⟨len, n⟩` yielding `q` and `checkProbPrefixNat p len n = true`, then
`probExtends p q = true` and `q.lemmas = #[]`, without kernel-decoding `q`'s extensions. -/
public theorem checkProbPrefixNat_of_decodeProbBytes? {p q : SundanceProb} {len n : Nat}
    (hdec : decodeProbBytes? (SizedBytes.toList ⟨len, n⟩) = some q)
    (hchk : checkProbPrefixNat p len n = true) :
    probExtends p q = true ∧ q.lemmas = #[] := by
  obtain ⟨_, _, _, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec, hDtsDec⟩ := decodeProbBytes?_split hdec
  obtain ⟨hdr, hf⟩ := checkProbPrefixNat_facts hchk
  have hHdr0 : natU32Array? len (probHdrBitsK n) 0 probHeaderWords = some q.hdr.toWords := by
    rw [natU32Array?_probHdrBitsK, ← decodeU32Array?_bytes]; exact hHdrDec
  have hHdrEq : q.hdr = hdr := by
    have := congrArg ProbHeader.ofWords? (Option.some.inj (hHdr0.symm.trans hf.hdrWords))
    rwa [ProbHeader.ofWords?_toWords, ProbHeader.ofWords?_toWords, Option.some.injEq] at this
  rw [hHdrEq] at hSortsDec hSymsDec hNodesDec hPoolDec hLitsDec hAssertsDec hLemmasDec hDtDec
  have hSortsLen : q.sorts.toList.length = hdr.nSorts.toNat := rec16Array_size_eq hSortsDec
  have hSymsLen : q.syms.toList.length = hdr.nSyms.toNat := rec16Array_size_eq hSymsDec
  have hAssertsLen : q.asserts.toList.length = hdr.nAsserts.toNat := by
    rw [Array.length_toList]; exact u32Array_size_eq_of_decode hAssertsDec
  have hLemmasEmpty : q.lemmas = #[] := by
    apply Array.ext'; apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList, u32Array_size_eq_of_decode hLemmasDec, hf.nLemmas]; rfl
  have hSortsEq : p.sorts.toList = q.sorts.toList :=
    list_eq_of_prefix_len
      (rec16Section_prefix SortRec.toBytesLE SortRec.ofBytesLE? SortRec.toRaw (fun _ => True)
        (fun _ => rfl) (fun r _ => SortRec.ofBytesLE?_toBytesLE r) hSortsDec
        (Nat.le_of_eq hf.nSorts.symm)
        (Nat.le_of_lt (hf.nSorts ▸ u32_lt_2pow33 hdr.nSorts)) (fun _ _ => trivial) hf.mSorts)
      (hf.nSorts.symm.trans hSortsLen.symm)
  have hSymsEq : p.syms.toList = q.syms.toList :=
    list_eq_of_prefix_len
      (rec16Section_prefix SymRec.toBytesLE SymRec.ofBytesLE? SymRec.toRaw
        (fun sr => SymRec.arityValid sr.arity = true) (fun _ => rfl) SymRec.ofBytesLE?_toBytesLE
        hSymsDec (Nat.le_of_eq hf.nSyms.symm)
        (Nat.le_of_lt (hf.nSyms ▸ u32_lt_2pow33 hdr.nSyms))
        (fun sr hmem => (hf.symsOk sr hmem).1) hf.mSyms)
      (hf.nSyms.symm.trans hSymsLen.symm)
  have hAssertsEq : p.asserts.toList = q.asserts.toList :=
    list_eq_of_prefix_len
      (u32Section_prefix hAssertsDec (Nat.le_of_eq hf.nAsserts.symm)
        (Nat.le_of_lt (hf.nAsserts ▸ u32_lt_2pow33 hdr.nAsserts)) hf.mAsserts)
      (hf.nAsserts.symm.trans hAssertsLen.symm)
  have hNodesPfx : listPrefixB p.nodes.toList q.nodes.toList = true := by
    obtain ⟨suf, hsuf⟩ := rec16Section_prefix NodeRec.toBytesLE NodeRec.ofBytesLE? NodeRec.toRaw
      (fun _ => True) (fun _ => rfl) (fun r _ => NodeRec.ofBytesLE?_toBytesLE r) hNodesDec
      hf.nNodes (Nat.le_trans hf.nNodes (Nat.le_of_lt (u32_lt_2pow33 hdr.nNodes)))
      (fun _ _ => trivial) hf.mNodes
    rw [hsuf]; exact listPrefixB_append _ _
  have hPoolPfx : listPrefixB p.pool.toList q.pool.toList = true := by
    obtain ⟨suf, hsuf⟩ := u32Section_prefix hPoolDec hf.nPool
      (Nat.le_trans hf.nPool (Nat.le_of_lt (u32_lt_2pow33 hdr.nPool))) hf.mPool
    rw [hsuf]; exact listPrefixB_append _ _
  have hLitsPfx : listPrefixB p.lits.toList q.lits.toList = true := by
    obtain ⟨suf, hsuf⟩ := u64Section_prefix hLitsDec hf.nLits
      (Nat.le_trans hf.nLits (Nat.le_of_lt (u32_lt_2pow33 hdr.nLit))) hf.mLits
    rw [hsuf]; exact listPrefixB_append _ _
  obtain ⟨hDtRaw, _⟩ := checkProbPrefixNat_dtWords hchk hf.hdrWords hDtDec
  have hDtsEq : p.dts.toList = q.dts.toList := by
    rw [hDtRaw, hf.dtTab] at hDtsDec; rw [Option.some.inj hDtsDec]
  refine ⟨?_, hLemmasEmpty⟩
  unfold probExtends
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Array.length_toList] at *
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSortsEq, hSymsEq⟩, hAssertsEq⟩, hDtsEq⟩, congrArg Array.toList hDtRaw.symm⟩,
    hNodesPfx⟩, hPoolPfx⟩, hLitsPfx⟩, fun sr hsr => (hf.symsOk sr hsr).2⟩,
    hf.assertsOk⟩, hf.nodesOk⟩

end LeanQbe.T.Examples.Sundance.Tactic
