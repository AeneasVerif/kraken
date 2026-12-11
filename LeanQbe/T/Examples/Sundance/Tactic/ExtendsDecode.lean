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

@[expose] public section

/-- `cnt` little-endian `u32` words of `m` (low word first), prepended reversed to `acc`. -/
def natU32s : Nat → Nat → List UInt32 → List UInt32
  | _, 0, acc => acc.reverse
  | m, k + 1, acc => natU32s (m >>> 32) k (UInt32.ofNat (m % 2 ^ 32) :: acc)

/-- `cnt` little-endian `u64` limbs of `m`, prepended reversed to `acc`. -/
def natU64s : Nat → Nat → List UInt64 → List UInt64
  | _, 0, acc => acc.reverse
  | m, k + 1, acc => natU64s (m >>> 64) k (UInt64.ofNat (m % 2 ^ 64) :: acc)

/-- The 16-byte record whose little-endian encoding is `r` (`r < 2 ^ 128`). -/
def rawOfNat (r : Nat) : RawRecord :=
  ⟨UInt32.ofNat (r % 2 ^ 32), UInt32.ofNat ((r >>> 32) % 2 ^ 32),
    UInt32.ofNat ((r >>> 64) % 2 ^ 32), UInt32.ofNat ((r >>> 96) % 2 ^ 32)⟩

/-- `cnt` 16-byte records of `m`, each decoded by `g`, prepended reversed to `acc`. -/
def natRecs {α : Type} (g : RawRecord → Option α) : Nat → Nat → List α → Option (List α)
  | _, 0, acc => some acc.reverse
  | m, k + 1, acc =>
    match g (rawOfNat (m % 2 ^ 128)) with
    | some r => natRecs g (m >>> 128) k (r :: acc)
    | none => none

/-- `decodeU32Array?` on the low `len` bytes of `n`. -/
def natU32Array? (len n off cnt : Nat) : Option (Array UInt32) :=
  if off + 4 * cnt ≤ len then some (natU32s (n >>> (8 * off)) cnt []).toArray else none

/-- `decodeU64Array?` on the low `len` bytes of `n`. -/
def natU64Array? (len n off cnt : Nat) : Option (Array UInt64) :=
  if off + 8 * cnt ≤ len then some (natU64s (n >>> (8 * off)) cnt []).toArray else none

/-- Record-section decoder on the low `len` bytes of `n`. -/
def natRecArray? {α : Type} (g : RawRecord → Option α) (len n off cnt : Nat) :
    Option (Array α) :=
  if off + recordBytes * cnt ≤ len then (natRecs g (n >>> (8 * off)) cnt []).map List.toArray
  else none

/-- `decodeProbBytes?` on the low `len` bytes of `n`, section by section from `n`. -/
def decodeProbNat? (len n : Nat) : Option SundanceProb := do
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
def rawRecToNat (r : RawRecord) : Nat :=
  r.w0.toNat + 4294967296 * (r.w1.toNat + 4294967296 * (r.w2.toNat + 4294967296 * r.w3.toNat))

/-- `dacFoldK` step matching each extracted `elemBits`-bit chunk left-to-right against `xs`. -/
def matchChunkNat {α : Type} (toNat : α → Nat) (_idx w : Nat) :
    Option (List α) → Option (List α)
  | some (x :: xs) => if Nat.beq w (toNat x) then some xs else none
  | _ => none

/-- Check in `O(|xs| log |xs|)` GMP limb work that the `xs.length` consecutive `elemBits`-bit
items at byte offset `off` in `(len, n)` match `xs` via `toNat`. -/
def matchNatPrefixK {α : Type} (toNat : α → Nat) (elemBytes elemBits baseMask : Nat)
    (len n off : Nat) (xs : List α) : Bool :=
  if off + elemBytes * xs.length ≤ len then
    (dacFoldK (matchChunkNat toNat) elemBits baseMask xs.length (Nat.shiftRight n (8 * off))
      (some xs)).isSome
  else
    false

/-- `O(|p| log |p|)` prefix-only kernel check for `SundanceProb`: validates the `PROB` header of
`(len, n)` (`len == lay.totalBytes`, `nLemmas == 0`, `nDt == 0`, exact `sorts`/`syms`/`asserts`
counts, `≥` counts for `nodes`/`pool`/`lits`), matches `sorts`, `syms`, `asserts`, and `p`'s
prefixes of `nodes`, `pool`, `lits` without decoding solver-appended extensions, and checks `p`'s
internal symbol/assertion/node bounds (`nodesOkB`). -/
def checkProbPrefixNat (p : SundanceProb) (len n : Nat) : Bool :=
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

end -- @[expose] public section

/-! ## Correctness -/

public section

theorem decodeBytesAux_add (m a b : Nat) :
    decodeBytesAux m (a + b) = decodeBytesAux m a ++ decodeBytesAux (m >>> (8 * a)) b := by
  rw [← List.take_append_drop a (decodeBytesAux m (a + b)), take_decodeBytesAux _ (by omega),
    drop_decodeBytesAux, Nat.add_sub_cancel_left]

theorem decodeBytesAux_four (m : Nat) :
    decodeBytesAux m 4 = u32ToBytesLE (UInt32.ofNat (m % 2 ^ 32)) := by
  have h := (decodeBytesAux_eq_iff m (u32ToBytesLE (UInt32.ofNat (m % 2 ^ 32)))).mpr
  simp only [u32ToBytesLE_length] at h
  apply h
  rw [littleEndian_u32ToBytesLE, UInt32.toNat_ofNat', Nat.mod_mod]

theorem decodeBytesAux_eight (m : Nat) :
    decodeBytesAux m 8 = u64ToBytesLE (UInt64.ofNat (m % 2 ^ 64)) := by
  have h := (decodeBytesAux_eq_iff m (u64ToBytesLE (UInt64.ofNat (m % 2 ^ 64)))).mpr
  simp only [u64ToBytesLE_length] at h
  apply h
  rw [littleEndian_u64ToBytesLE, UInt64.toNat_ofNat', Nat.mod_mod]

theorem decodeBytesAux_sixteen (m : Nat) :
    decodeBytesAux m 16 = (rawOfNat (m % 2 ^ 128)).toBytesLE := by
  have h := (decodeBytesAux_eq_iff m (rawOfNat (m % 2 ^ 128)).toBytesLE).mpr
  simp only [RawRecord.toBytesLE_length, recordBytes] at h
  apply h
  simp only [RawRecord.toBytesLE, rawOfNat, List.append_assoc, littleEndian_append,
    u32ToBytesLE_length, littleEndian_u32ToBytesLE, UInt32.toNat_ofNat', Nat.mod_mod,
    Nat.shiftRight_eq_div_pow]
  omega

theorem decodeU32ListAux_bytes :
    ∀ (m cnt : Nat) (acc : List UInt32),
      decodeU32ListAux cnt (decodeBytesAux m (4 * cnt)) acc = some (natU32s m cnt acc)
  | _, 0, _ => by simp [decodeBytesAux, decodeU32ListAux, natU32s]
  | m, k + 1, acc => by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, decodeBytesAux_add, decodeBytesAux_four]
    simp only [u32ToBytesLE, List.cons_append, List.nil_append, decodeU32ListAux]
    rw [← u32ToBytesLE.eq_def, u32OfBytesLE?_toBytesLE]
    simp only [natU32s, show 8 * 4 = 32 by rfl]
    exact decodeU32ListAux_bytes _ k _

theorem decodeU64ListAux_cons8 {k : Nat} {acc : List UInt64} {rest : List UInt8} :
    ∀ {bs : List UInt8}, bs.length = 8 → decodeU64ListAux (k + 1) (bs ++ rest) acc =
      match u64OfBytesLE? bs with
      | some w => decodeU64ListAux k rest (w :: acc)
      | none => none
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem decodeU64ListAux_bytes :
    ∀ (m cnt : Nat) (acc : List UInt64),
      decodeU64ListAux cnt (decodeBytesAux m (8 * cnt)) acc = some (natU64s m cnt acc)
  | _, 0, _ => by simp [decodeBytesAux, decodeU64ListAux, natU64s]
  | m, k + 1, acc => by
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, decodeBytesAux_add, decodeBytesAux_eight,
      decodeU64ListAux_cons8 (u64ToBytesLE_length _), u64OfBytesLE?_toBytesLE]
    simp only [natU64s, show 8 * 8 = 64 by rfl]
    exact decodeU64ListAux_bytes _ k _

theorem decodeRec16ListAux_bytes {α : Type} (g : RawRecord → Option α) :
    ∀ (m cnt : Nat) (acc : List α),
      decodeRec16ListAux (fun bs => RawRecord.ofBytesLE? bs >>= g) cnt
        (decodeBytesAux m (16 * cnt)) acc = natRecs g m cnt acc
  | _, 0, _ => by simp [decodeBytesAux, decodeRec16ListAux, natRecs]
  | m, k + 1, acc => by
    have hlen : ¬ (decodeBytesAux m (16 * (k + 1))).length < 16 := by
      rw [decodeBytesAux_length]; omega
    rw [decodeRec16ListAux, ite_eq_right hlen, take_decodeBytesAux _ (by omega),
      drop_decodeBytesAux,
      decodeBytesAux_sixteen, RawRecord.ofBytesLE?_toBytesLE, Option.bind_eq_bind,
      Option.bind_some, natRecs, show 16 * (k + 1) - 16 = 16 * k by omega,
      show 8 * 16 = 128 by rfl]
    cases g (rawOfNat (m % 2 ^ 128)) with
    | none => rfl
    | some r => exact decodeRec16ListAux_bytes g _ k _

theorem decodeU32Array?_bytes (len n off cnt : Nat) :
    decodeU32Array? (decodeBytesAux n len) off cnt = natU32Array? len n off cnt := by
  unfold decodeU32Array? natU32Array?
  rw [decodeBytesAux_length]
  split
  · next h => rw [sliceBytes, slice_decodeBytesAux n h, decodeU32ListAux_bytes]; rfl
  · rfl

theorem decodeU64Array?_bytes (len n off cnt : Nat) :
    decodeU64Array? (decodeBytesAux n len) off cnt = natU64Array? len n off cnt := by
  unfold decodeU64Array? natU64Array?
  rw [decodeBytesAux_length]
  split
  · next h => rw [sliceBytes, slice_decodeBytesAux n h, decodeU64ListAux_bytes]; rfl
  · rfl

theorem decodeRecs_bytes {α : Type} (g : RawRecord → Option α) (len n off cnt : Nat) :
    (if off + recordBytes * cnt ≤ len then
      (decodeRec16ListAux (fun bs => RawRecord.ofBytesLE? bs >>= g) cnt
        (sliceBytes (decodeBytesAux n len) off (recordBytes * cnt)) []).map List.toArray
    else none) = natRecArray? g len n off cnt := by
  unfold natRecArray?
  split
  · next h => rw [sliceBytes, slice_decodeBytesAux n h, recordBytes, decodeRec16ListAux_bytes]
  · rfl

theorem decodeSortRecs?_bytes (len n off cnt : Nat) :
    decodeSortRecs? (decodeBytesAux n len) off cnt = natRecArray? SortRec.ofRaw? len n off cnt := by
  unfold decodeSortRecs?; rw [decodeBytesAux_length]; exact decodeRecs_bytes _ len n off cnt

theorem decodeSymRecs?_bytes (len n off cnt : Nat) :
    decodeSymRecs? (decodeBytesAux n len) off cnt = natRecArray? SymRec.ofRaw? len n off cnt := by
  unfold decodeSymRecs?; rw [decodeBytesAux_length]; exact decodeRecs_bytes _ len n off cnt

theorem decodeNodeRecs?_bytes (len n off cnt : Nat) :
    decodeNodeRecs? (decodeBytesAux n len) off cnt = natRecArray? NodeRec.ofRaw? len n off cnt := by
  unfold decodeNodeRecs?; rw [decodeBytesAux_length]; exact decodeRecs_bytes _ len n off cnt

/-- **The fast decoder agrees with `decodeProbBytes?` on the bytes of `⟨len, n⟩`.** -/
theorem decodeProbNat?_eq (len n : Nat) :
    decodeProbNat? len n = decodeProbBytes? (SizedBytes.toList ⟨len, n⟩) := by
  simp only [SizedBytes.toList, decodeProbBytes?, decodeProbNat?, decodeU32Array?_bytes,
    decodeU64Array?_bytes, decodeSortRecs?_bytes, decodeSymRecs?_bytes, decodeNodeRecs?_bytes,
    decodeBytesAux_length]

/-! ## Prefix-only verification correctness -/

private theorem mul_mask_add2 (B : Nat) :
    (2 ^ B - 1) * ((2 ^ B - 1) + 2) = 2 ^ (B + B) - 1 := by
  have h1 : (2 ^ B - 1) + 2 = 2 ^ B + 1 := by have : 1 ≤ 2 ^ B := Nat.one_le_two_pow; omega
  rw [Nat.pow_add, h1, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
  have hsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos B); omega

private theorem mask512K_eq_pow {m : Nat} (hm : m = 256 + 256) : mask512K = 2 ^ m - 1 := by
  unfold mask512K; dsimp only
  have hm128 : mask128K = 2 ^ 128 - 1 := rfl
  change Nat.mul (Nat.mul mask128K (Nat.add mask128K 2))
    (Nat.add (Nat.mul mask128K (Nat.add mask128K 2)) 2) = 2 ^ m - 1
  rw [hm128]
  change ((2 ^ 128 - 1) * ((2 ^ 128 - 1) + 2)) *
      (((2 ^ 128 - 1) * ((2 ^ 128 - 1) + 2)) + 2) = 2 ^ m - 1
  rw [mul_mask_add2 128, mul_mask_add2 256, ← hm]

theorem natU32Array?_probHdrBitsK (len n : Nat) :
    natU32Array? len (probHdrBitsK n) 0 probHeaderWords =
      natU32Array? len n 0 probHeaderWords := by
  rw [← decodeU32Array?_bytes, ← decodeU32Array?_bytes]
  unfold decodeU32Array?
  rw [decodeBytesAux_length, decodeBytesAux_length]
  split
  · next h =>
    rw [sliceBytes, sliceBytes, slice_decodeBytesAux _ h, slice_decodeBytesAux _ h]
    simp only [Nat.mul_zero, Nat.shiftRight_zero, show 4 * probHeaderWords = 64 by rfl]
    let zs : List UInt8 := List.replicate 64 0
    have hzl : zs.length = 64 := List.length_replicate
    have hmod : probHdrBitsK n = n % 2 ^ (8 * zs.length) := by
      unfold probHdrBitsK
      rw [mask512K_eq_pow (m := 8 * zs.length) (by rw [hzl]), land_pow_sub_one]
    rw [← hzl, hmod, decodeBytesAux_mod]
  · rfl

theorem littleEndian_rawRecord_toBytesLE (r : RawRecord) :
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
  | [], _, _, _ => by simp [decodeBytesAux, encodeChunksSpec]
  | x :: xs, idx, s, h => by
    rw [List.length_cons, seqFoldK_succ] at h
    dsimp only [matchChunkNat] at h
    by_cases heq : Nat.beq (Nat.land s (2 ^ (8 * elemBytes) - 1)) (toNat x) = true
    · simp only [heq, ↓reduceIte] at h
      have hland : s % 2 ^ (8 * elemBytes) = littleEndian (enc x) := by
        rw [← land_pow_sub_one, hle x]
        exact Nat.eq_of_beq_eq_true heq
      have hhead : decodeBytesAux s elemBytes = enc x := by
        rw [← hlen x, decodeBytesAux_eq_iff, hlen x]
        exact hland
      have htail := seqFoldK_matchChunkNat_isSome elemBytes enc toNat hlen hle xs (idx + 1)
        (Nat.shiftRight s (8 * elemBytes)) h
      change decodeBytesAux (s >>> (8 * elemBytes)) (elemBytes * xs.length) =
        encodeChunksSpec enc xs at htail
      rw [List.length_cons,
        show elemBytes * (xs.length + 1) = elemBytes + elemBytes * xs.length by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
        decodeBytesAux_add, hhead, htail]
      rfl
    · have hne : Nat.beq (Nat.land s (2 ^ (8 * elemBytes) - 1)) (toNat x) = false :=
        Bool.eq_false_iff.mpr heq
      rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte, seqFoldK_matchChunkNat_none] at h
      cases h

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
  split at hm
  · next hleLen =>
    subst hMask
    rw [dacFoldK_eq_seqFoldK _ (8 * elemBytes) (2 ^ (8 * elemBytes) - 1)
      hEven hPos rfl hsz] at hm
    have hdec := seqFoldK_matchChunkNat_isSome elemBytes enc toNat hlen hle xs 0
      (Nat.shiftRight n (8 * off)) hm
    refine ⟨hleLen, ?_⟩
    rw [SizedBytes.toList, sliceBytes, slice_decodeBytesAux n hleLen]
    exact hdec
  · cases hm

private theorem decodeU32ListAux_acc :
    ∀ (k : Nat) (bs : List UInt8) (acc : List UInt32),
      decodeU32ListAux k bs acc = (decodeU32ListAux k bs []).map (acc.reverse ++ ·)
  | 0, [], _ => by simp [decodeU32ListAux]
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, [_], _ => rfl
  | _ + 1, [_, _], _ => rfl
  | _ + 1, [_, _, _], _ => rfl
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc => by
    dsimp only [decodeU32ListAux]
    cases u32OfBytesLE? [b0, b1, b2, b3] with
    | none => rfl
    | some w =>
      dsimp only
      rw [decodeU32ListAux_acc k rest (w :: acc), decodeU32ListAux_acc k rest [w]]
      cases decodeU32ListAux k rest [] <;> simp [List.append_assoc]

private theorem decodeU32ListAux_cons4 {k : Nat} {acc : List UInt32} {rest : List UInt8} :
    ∀ {bs : List UInt8}, bs.length = 4 → decodeU32ListAux (k + 1) (bs ++ rest) acc =
      match u32OfBytesLE? bs with
      | some w => decodeU32ListAux k rest (w :: acc)
      | none => none
  | [_, _, _, _], _ => rfl

private theorem decodeU32ListAux_prefix :
    ∀ (xs : List UInt32) (rem : Nat) (tail : List UInt8) (out : List UInt32),
      decodeU32ListAux (xs.length + rem) (encodeChunksSpec u32ToBytesLE xs ++ tail) [] =
        some out →
      ∃ suf, out = xs ++ suf
  | [], _, _, out, _ => ⟨out, rfl⟩
  | x :: xs, rem, tail, out, h => by
    rw [List.length_cons, Nat.succ_add, encodeChunksSpec, List.append_assoc,
      decodeU32ListAux_cons4 (u32ToBytesLE_length x), u32OfBytesLE?_toBytesLE x] at h
    dsimp only at h
    rw [decodeU32ListAux_acc] at h
    cases hd : decodeU32ListAux (xs.length + rem) (encodeChunksSpec u32ToBytesLE xs ++ tail) [] with
    | none => rw [hd] at h; cases h
    | some out' =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append] at h
      obtain ⟨suf, rfl⟩ := decodeU32ListAux_prefix xs rem tail out' hd
      exact ⟨suf, by simp [← h]⟩

private theorem decodeU64ListAux_acc :
    ∀ (k : Nat) (bs : List UInt8) (acc : List UInt64),
      decodeU64ListAux k bs acc = (decodeU64ListAux k bs []).map (acc.reverse ++ ·)
  | 0, [], _ => by simp [decodeU64ListAux]
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, [_], _ => rfl
  | _ + 1, [_, _], _ => rfl
  | _ + 1, [_, _, _], _ => rfl
  | _ + 1, [_, _, _, _], _ => rfl
  | _ + 1, [_, _, _, _, _], _ => rfl
  | _ + 1, [_, _, _, _, _, _], _ => rfl
  | _ + 1, [_, _, _, _, _, _, _], _ => rfl
  | k + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, acc => by
    dsimp only [decodeU64ListAux]
    cases u64OfBytesLE? [b0, b1, b2, b3, b4, b5, b6, b7] with
    | none => rfl
    | some w =>
      dsimp only
      rw [decodeU64ListAux_acc k rest (w :: acc), decodeU64ListAux_acc k rest [w]]
      cases decodeU64ListAux k rest [] <;> simp [List.append_assoc]

private theorem decodeU64ListAux_prefix :
    ∀ (xs : List UInt64) (rem : Nat) (tail : List UInt8) (out : List UInt64),
      decodeU64ListAux (xs.length + rem) (encodeChunksSpec u64ToBytesLE xs ++ tail) [] =
        some out →
      ∃ suf, out = xs ++ suf
  | [], _, _, out, _ => ⟨out, rfl⟩
  | x :: xs, rem, tail, out, h => by
    rw [List.length_cons, Nat.succ_add, encodeChunksSpec, List.append_assoc,
      decodeU64ListAux_cons8 (u64ToBytesLE_length x), u64OfBytesLE?_toBytesLE x] at h
    dsimp only at h
    rw [decodeU64ListAux_acc] at h
    cases hd : decodeU64ListAux (xs.length + rem) (encodeChunksSpec u64ToBytesLE xs ++ tail) [] with
    | none => rw [hd] at h; cases h
    | some out' =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append] at h
      obtain ⟨suf, rfl⟩ := decodeU64ListAux_prefix xs rem tail out' hd
      exact ⟨suf, by simp [← h]⟩

private theorem decodeRec16ListAux_acc {α : Type} (dec : List UInt8 → Option α) :
    ∀ (k : Nat) (bs : List UInt8) (acc : List α),
      decodeRec16ListAux dec k bs acc = (decodeRec16ListAux dec k bs []).map (acc.reverse ++ ·)
  | 0, [], _ => by simp [decodeRec16ListAux]
  | 0, _ :: _, _ => rfl
  | k + 1, bs, acc => by
    dsimp only [decodeRec16ListAux]
    split
    · rfl
    · cases dec (bs.take 16) with
      | none => rfl
      | some r =>
        dsimp only
        rw [decodeRec16ListAux_acc dec k (bs.drop 16) (r :: acc),
          decodeRec16ListAux_acc dec k (bs.drop 16) [r]]
        cases decodeRec16ListAux dec k (bs.drop 16) [] <;> simp [List.append_assoc]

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
      rw [List.length_append, h16]; omega
    have htake : (enc x ++ (encodeChunksSpec enc xs ++ tail)).take 16 = enc x := by
      rw [← h16, List.take_left]
    have hdrop : (enc x ++ (encodeChunksSpec enc xs ++ tail)).drop 16 =
        encodeChunksSpec enc xs ++ tail := by
      rw [← h16, List.drop_left]
    rw [List.length_cons, Nat.succ_add, encodeChunksSpec, List.append_assoc] at h
    dsimp only [decodeRec16ListAux] at h
    rw [ite_eq_right hge, htake, hdrop, hinv x List.mem_cons_self] at h
    dsimp only at h
    rw [decodeRec16ListAux_acc] at h
    cases hd : decodeRec16ListAux dec (xs.length + rem) (encodeChunksSpec enc xs ++ tail) [] with
    | none => rw [hd] at h; cases h
    | some out' =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append] at h
      obtain ⟨suf, rfl⟩ := decodeRec16ListAux_prefix enc dec hlen xs rem tail out'
        (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) hd
      exact ⟨suf, by simp [← h]⟩

private theorem listPrefixB_append {α : Type} [DecidableEq α] :
    ∀ (a b : List α), listPrefixB a (a ++ b) = true
  | [], _ => rfl
  | x :: xs, b => by simp [listPrefixB, listPrefixB_append xs b]

private theorem decodeProbBytes?_split {bs : List UInt8} {q : SundanceProb}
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
  simp only [bind, Option.bind] at hdec
  cases h0 : decodeU32Array? bs 0 probHeaderWords with
  | none => simp [h0] at hdec
  | some hdrWs =>
    simp only [h0] at hdec
    cases h1 : ProbHeader.ofWords? hdrWs with
    | none => simp [h1] at hdec
    | some hdr =>
      simp only [h1] at hdec
      split at hdec; · cases hdec
      split at hdec; · cases hdec
      split at hdec; · cases hdec
      next hv hb hl =>
      cases h2 : decodeSortRecs? bs hdr.layout.sortOff hdr.nSorts.toNat with
      | none => simp [h2] at hdec
      | some sorts =>
        simp only [h2] at hdec
        cases h3 : decodeSymRecs? bs hdr.layout.symOff hdr.nSyms.toNat with
        | none => simp [h3] at hdec
        | some syms =>
          simp only [h3] at hdec
          cases h4 : decodeNodeRecs? bs hdr.layout.nodeOff hdr.nNodes.toNat with
          | none => simp [h4] at hdec
          | some nodes =>
            simp only [h4] at hdec
            cases h5 : decodeU32Array? bs hdr.layout.poolOff hdr.nPool.toNat with
            | none => simp [h5] at hdec
            | some pool =>
              simp only [h5] at hdec
              cases h6 : decodeU64Array? bs hdr.layout.litOff hdr.nLit.toNat with
              | none => simp [h6] at hdec
              | some lits =>
                simp only [h6] at hdec
                cases h7 : decodeU32Array? bs hdr.layout.assertOff hdr.nAsserts.toNat with
                | none => simp [h7] at hdec
                | some asserts =>
                  simp only [h7] at hdec
                  cases h8 : decodeU32Array? bs hdr.layout.lemmaOff hdr.nLemmas.toNat with
                  | none => simp [h8] at hdec
                  | some lemmas =>
                    simp only [h8] at hdec
                    cases h9 : decodeU32Array? bs hdr.layout.dtOff hdr.nDt.toNat with
                    | none => simp [h9] at hdec
                    | some dtRaw =>
                      simp only [h9] at hdec
                      cases h10 : decodeDtTable? dtRaw with
                      | none => simp [h10] at hdec
                      | some dts =>
                        simp only [h10, Option.some.injEq] at hdec
                        subst hdec
                        have hws : hdrWs = hdr.toWords :=
                          (toWords_of_probHeaderOfWords? h1).symm
                        subst hws
                        have hv' : hdr.headerValid = true := by
                          cases hhv : hdr.headerValid <;> simp [hhv] at hv; rfl
                        simp only [bne_iff_ne, ne_eq, Classical.not_not] at hb hl
                        exact ⟨hv', hb, hl, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Header facts extracted from `checkProbPrefixNat p len n = true`. -/
theorem checkProbPrefixNat_hdr {p : SundanceProb} {len n : Nat}
    (hchk : checkProbPrefixNat p len n = true) :
    ∃ hdr : ProbHeader,
      natU32Array? len (probHdrBitsK n) 0 probHeaderWords = some hdr.toWords ∧
      hdr.headerValid = true ∧ hdr.probBytes.toNat = hdr.layout.totalBytes ∧
      len = hdr.layout.totalBytes ∧ hdr.nLemmas = 0 ∧ hdr.nDt.toNat = p.dtRaw.size := by
  unfold checkProbPrefixNat at hchk
  split at hchk
  · cases hchk
  · next hdrWs h0 =>
    split at hchk
    · cases hchk
    · next hdr h1 =>
      dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hb⟩, hl⟩, hlem⟩, hdt⟩, _⟩, _⟩, _⟩, _⟩,
        _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have hws : hdrWs = hdr.toWords := (toWords_of_probHeaderOfWords? h1).symm
      subst hws
      exact ⟨hdr, h0, hv, hb, hl, hlem, hdt⟩

private theorem u32Section_prefix {len n off totalCnt : Nat} {xs : List UInt32} {out : Array UInt32}
    (hdec : decodeU32Array? (SizedBytes.toList ⟨len, n⟩) off totalCnt = some out)
    (hle : xs.length ≤ totalCnt) (hsz : xs.length ≤ 2 ^ 33)
    (hm : matchNatPrefixK UInt32.toNat 4 32 4294967295 len n off xs = true) :
    ∃ suf, out.toList = xs ++ suf := by
  obtain ⟨_, hslice⟩ := matchNatPrefixK_spec 4 u32ToBytesLE UInt32.toNat 4294967295
    (fun _ => rfl) littleEndian_u32ToBytesLE (by decide) (by decide) (by decide) hsz hm
  unfold decodeU32Array? at hdec
  rw [SizedBytes.toList_length] at hdec
  split at hdec
  · next hlen =>
    simp only [Option.map_eq_some_iff] at hdec
    obtain ⟨outL, hd, rfl⟩ := hdec
    have hsplit : sliceBytes (SizedBytes.toList ⟨len, n⟩) off (4 * totalCnt) =
        encodeChunksSpec u32ToBytesLE xs ++
          decodeBytesAux ((n >>> (8 * off)) >>> (8 * (4 * xs.length)))
            (4 * (totalCnt - xs.length)) := by
      rw [← hslice, SizedBytes.toList, sliceBytes, sliceBytes,
        slice_decodeBytesAux n hlen, slice_decodeBytesAux n (by omega),
        show 4 * totalCnt = 4 * xs.length + 4 * (totalCnt - xs.length) by omega,
        decodeBytesAux_add]
    rw [hsplit, show totalCnt = xs.length + (totalCnt - xs.length) by omega] at hd
    simpa using decodeU32ListAux_prefix xs (totalCnt - xs.length) _ outL hd
  · cases hdec

private theorem u64Section_prefix {len n off totalCnt : Nat} {xs : List UInt64} {out : Array UInt64}
    (hdec : decodeU64Array? (SizedBytes.toList ⟨len, n⟩) off totalCnt = some out)
    (hle : xs.length ≤ totalCnt) (hsz : xs.length ≤ 2 ^ 33)
    (hm : matchNatPrefixK UInt64.toNat 8 64 18446744073709551615 len n off xs = true) :
    ∃ suf, out.toList = xs ++ suf := by
  obtain ⟨_, hslice⟩ := matchNatPrefixK_spec 8 u64ToBytesLE UInt64.toNat 18446744073709551615
    (fun _ => rfl) littleEndian_u64ToBytesLE (by decide) (by decide) (by decide) hsz hm
  unfold decodeU64Array? at hdec
  rw [SizedBytes.toList_length] at hdec
  split at hdec
  · next hlen =>
    simp only [Option.map_eq_some_iff] at hdec
    obtain ⟨outL, hd, rfl⟩ := hdec
    have hsplit : sliceBytes (SizedBytes.toList ⟨len, n⟩) off (8 * totalCnt) =
        encodeChunksSpec u64ToBytesLE xs ++
          decodeBytesAux ((n >>> (8 * off)) >>> (8 * (8 * xs.length)))
            (8 * (totalCnt - xs.length)) := by
      rw [← hslice, SizedBytes.toList, sliceBytes, sliceBytes,
        slice_decodeBytesAux n hlen, slice_decodeBytesAux n (by omega),
        show 8 * totalCnt = 8 * xs.length + 8 * (totalCnt - xs.length) by omega,
        decodeBytesAux_add]
    rw [hsplit, show totalCnt = xs.length + (totalCnt - xs.length) by omega] at hd
    simpa using decodeU64ListAux_prefix xs (totalCnt - xs.length) _ outL hd
  · cases hdec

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
  have hlen16 : ∀ x, (enc x).length = 16 := fun x => by
    rw [hEnc x, RawRecord.toBytesLE_length]; rfl
  have hleNat : ∀ x, littleEndian (enc x) = rawRecToNat (toRaw x) := fun x => by
    rw [hEnc x, littleEndian_rawRecord_toBytesLE]
  obtain ⟨_, hslice⟩ := matchNatPrefixK_spec 16 enc (fun x => rawRecToNat (toRaw x)) mask128K
    hlen16 hleNat (by decide) (by decide) (by rfl) hsz hm
  rw [SizedBytes.toList_length] at hdec
  split at hdec
  · next hlen =>
    simp only [Option.map_eq_some_iff] at hdec
    obtain ⟨outL, hd, rfl⟩ := hdec
    have hrec16 : recordBytes = 16 := rfl
    rw [hrec16] at hlen
    have hsplit : sliceBytes (SizedBytes.toList ⟨len, n⟩) off (recordBytes * totalCnt) =
        encodeChunksSpec enc xs ++
          decodeBytesAux ((n >>> (8 * off)) >>> (8 * (16 * xs.length)))
            (16 * (totalCnt - xs.length)) := by
      rw [← hslice, SizedBytes.toList, sliceBytes, sliceBytes, hrec16,
        slice_decodeBytesAux n hlen, slice_decodeBytesAux n (by omega),
        show 16 * totalCnt = 16 * xs.length + 16 * (totalCnt - xs.length) by omega,
        decodeBytesAux_add]
    rw [hsplit, show totalCnt = xs.length + (totalCnt - xs.length) by omega] at hd
    simpa using decodeRec16ListAux_prefix enc dec hlen16 xs (totalCnt - xs.length) _ outL
      (fun x hx => hinv x (hP x hx)) hd
  · cases hdec

private theorem list_eq_of_prefix_len {α : Type} {xs ys : List α}
    (hp : ∃ suf, ys = xs ++ suf) (hl : xs.length = ys.length) : xs = ys := by
  obtain ⟨suf, rfl⟩ := hp
  have : suf.length = 0 := by simp only [List.length_append] at hl; omega
  rw [List.eq_nil_of_length_eq_zero this, List.append_nil]

private theorem u32Array_size_eq_of_decode {bs : List UInt8} {off cnt : Nat} {arr : Array UInt32}
    (h : decodeU32Array? bs off cnt = some arr) : arr.size = cnt := by
  unfold decodeU32Array? at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    have hlen : ∀ k xs acc out, decodeU32ListAux k xs acc = some out →
        out.length = acc.length + k := by
      intro k
      induction k with
      | zero =>
        intro xs acc out hd
        cases xs with
        | nil => simp [decodeU32ListAux] at hd; subst hd; simp
        | cons _ _ => simp [decodeU32ListAux] at hd
      | succ k ih =>
        intro xs acc out hd
        rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
        all_goals try (simp [decodeU32ListAux] at hd; done)
        dsimp only [decodeU32ListAux] at hd
        cases hu : u32OfBytesLE? [b0, b1, b2, b3] with
        | none => simp [hu] at hd
        | some w =>
          simp only [hu] at hd
          have := ih rest (w :: acc) out hd
          simp only [List.length_cons] at this
          omega
    simpa using hlen cnt (sliceBytes bs off (4 * cnt)) [] l hl
  · cases h

private theorem rec16_size_eq {α : Type} {dec : List UInt8 → Option α} :
    ∀ k xs acc out, decodeRec16ListAux dec k xs acc = some out → out.length = acc.length + k
  | 0, [], acc, out, hd => by simp [decodeRec16ListAux] at hd; subst hd; simp
  | 0, _ :: _, _, _, hd => by simp [decodeRec16ListAux] at hd
  | k + 1, bs, acc, out, hd => by
    dsimp only [decodeRec16ListAux] at hd
    split at hd
    · cases hd
    · cases hdec : dec (bs.take 16) with
      | none => simp [hdec] at hd
      | some r =>
        simp only [hdec] at hd
        have := rec16_size_eq k (bs.drop 16) (r :: acc) out hd
        simp only [List.length_cons] at this
        omega

/-- The `PROB.DT` words decoded from `(len, n)` under `checkProbPrefixNat p len n` are
`p.dtRaw`, which decodes to `p.dts`. -/
theorem checkProbPrefixNat_dtWords {p : SundanceProb} {len n : Nat} {hdr : ProbHeader}
    {out : Array UInt32} (hchk : checkProbPrefixNat p len n = true)
    (h0 : natU32Array? len (probHdrBitsK n) 0 probHeaderWords = some hdr.toWords)
    (hdec : decodeU32Array? (SizedBytes.toList ⟨len, n⟩) hdr.layout.dtOff hdr.nDt.toNat =
      some out) :
    out = p.dtRaw ∧ decodeDtTable? p.dtRaw = some p.dts := by
  unfold checkProbPrefixNat at hchk
  rw [h0] at hchk
  dsimp only at hchk
  rw [ProbHeader.ofWords?_toWords] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hDt0⟩, hPdts⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hMDt⟩
  have hlt : hdr.nDt.toNat < 2 ^ 33 := Nat.lt_trans hdr.nDt.toBitVec.isLt (by decide)
  have hsz := u32Array_size_eq_of_decode hdec
  have hp := u32Section_prefix hdec (by simp; omega) (by simp; omega) hMDt
  exact ⟨(Array.toList_inj.mp (list_eq_of_prefix_len hp (by simp; omega))).symm, hPdts⟩

/-- **Prefix-only soundness bridge (`O(|p|)`)**: if `decodeProbBytes?` succeeds on
`SizedBytes.toList ⟨len, n⟩` yielding `q` and `checkProbPrefixNat p len n = true`, then
`probExtends p q = true` and `q.lemmas = #[]`, without kernel-decoding `q`'s extensions. -/
theorem checkProbPrefixNat_of_decodeProbBytes? {p q : SundanceProb} {len n : Nat}
    (hdec : decodeProbBytes? (SizedBytes.toList ⟨len, n⟩) = some q)
    (hchk : checkProbPrefixNat p len n = true) :
    probExtends p q = true ∧ q.lemmas = #[] := by
  obtain ⟨hv, hb, hl, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec, hDtsDec⟩ := decodeProbBytes?_split hdec
  unfold checkProbPrefixNat at hchk
  rw [natU32Array?_probHdrBitsK, ← decodeU32Array?_bytes] at hchk
  unfold SizedBytes.toList at hHdrDec
  dsimp only at hchk
  rw [hHdrDec] at hchk
  dsimp only at hchk
  rw [ProbHeader.ofWords?_toWords] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hLem0⟩, hDt0⟩, hPdts⟩, hNSorts⟩, hNSyms⟩,
    hNAsserts⟩, hNNodes⟩, hNPool⟩, hNLits⟩, hSymsOk⟩, hAssertsOk⟩, hNodesOk⟩,
    hMSorts⟩, hMSyms⟩, hMNodes⟩, hMPool⟩, hMLits⟩, hMAsserts⟩, hMDt⟩
  have hSortsLen : q.sorts.toList.length = q.hdr.nSorts.toNat := by
    unfold decodeSortRecs? at hSortsDec
    split at hSortsDec
    · simp only [Option.map_eq_some_iff] at hSortsDec
      obtain ⟨l, h1, hArr⟩ := hSortsDec
      have hsz := rec16_size_eq q.hdr.nSorts.toNat _ [] l h1
      rw [← hArr]
      simpa using hsz
    · cases hSortsDec
  have hSymsLen : q.syms.toList.length = q.hdr.nSyms.toNat := by
    unfold decodeSymRecs? at hSymsDec
    split at hSymsDec
    · simp only [Option.map_eq_some_iff] at hSymsDec
      obtain ⟨l, h1, hArr⟩ := hSymsDec
      have hsz := rec16_size_eq q.hdr.nSyms.toNat _ [] l h1
      rw [← hArr]
      simpa using hsz
    · cases hSymsDec
  have hAssertsLen : q.asserts.toList.length = q.hdr.nAsserts.toNat := by
    simpa using u32Array_size_eq_of_decode hAssertsDec
  have hLemmasLen : q.lemmas.size = q.hdr.nLemmas.toNat :=
    u32Array_size_eq_of_decode hLemmasDec
  have hLemmasEmpty : q.lemmas = #[] := by
    apply Array.ext'
    apply List.eq_nil_of_length_eq_zero
    have : q.hdr.nLemmas.toNat = 0 := by simp [hLem0]
    simpa [this] using hLemmasLen
  have hSortsEq : p.sorts.toList = q.sorts.toList := by
    have hlt : q.hdr.nSorts.toNat < 2 ^ 33 := Nat.lt_trans q.hdr.nSorts.toBitVec.isLt (by decide)
    have hp := rec16Section_prefix SortRec.toBytesLE SortRec.ofBytesLE? SortRec.toRaw
      (fun _ => True) (fun _ => rfl) (fun r _ => SortRec.ofBytesLE?_toBytesLE r) hSortsDec
      (by omega) (by omega) (fun _ _ => trivial) hMSorts
    exact list_eq_of_prefix_len hp (by omega)
  have hSymsEq : p.syms.toList = q.syms.toList := by
    have hlt : q.hdr.nSyms.toNat < 2 ^ 33 := Nat.lt_trans q.hdr.nSyms.toBitVec.isLt (by decide)
    have har : ∀ sr ∈ p.syms.toList, SymRec.arityValid sr.arity = true :=
      fun sr hmem => (hSymsOk sr hmem).1
    have hp := rec16Section_prefix SymRec.toBytesLE SymRec.ofBytesLE? SymRec.toRaw
      (fun sr => SymRec.arityValid sr.arity = true) (fun _ => rfl) SymRec.ofBytesLE?_toBytesLE
      hSymsDec (by omega) (by omega) har hMSyms
    exact list_eq_of_prefix_len hp (by omega)
  have hAssertsEq : p.asserts.toList = q.asserts.toList := by
    have hlt : q.hdr.nAsserts.toNat < 2 ^ 33 :=
      Nat.lt_trans q.hdr.nAsserts.toBitVec.isLt (by decide)
    have hp := u32Section_prefix hAssertsDec (by omega) (by omega) hMAsserts
    exact list_eq_of_prefix_len hp (by omega)
  have hNodesPfx : listPrefixB p.nodes.toList q.nodes.toList = true := by
    have hlt : q.hdr.nNodes.toNat < 2 ^ 33 := Nat.lt_trans q.hdr.nNodes.toBitVec.isLt (by decide)
    obtain ⟨suf, hsuf⟩ := rec16Section_prefix NodeRec.toBytesLE NodeRec.ofBytesLE? NodeRec.toRaw
      (fun _ => True) (fun _ => rfl) (fun r _ => NodeRec.ofBytesLE?_toBytesLE r) hNodesDec
      hNNodes (by omega) (fun _ _ => trivial) hMNodes
    rw [hsuf]; exact listPrefixB_append _ _
  have hPoolPfx : listPrefixB p.pool.toList q.pool.toList = true := by
    have hlt : q.hdr.nPool.toNat < 2 ^ 33 := Nat.lt_trans q.hdr.nPool.toBitVec.isLt (by decide)
    obtain ⟨suf, hsuf⟩ := u32Section_prefix hPoolDec hNPool (by omega) hMPool
    rw [hsuf]; exact listPrefixB_append _ _
  have hLitsPfx : listPrefixB p.lits.toList q.lits.toList = true := by
    have hlt : q.hdr.nLit.toNat < 2 ^ 33 := Nat.lt_trans q.hdr.nLit.toBitVec.isLt (by decide)
    obtain ⟨suf, hsuf⟩ := u64Section_prefix hLitsDec hNLits (by omega) hMLits
    rw [hsuf]; exact listPrefixB_append _ _
  have hDtRawEq : p.dtRaw.toList = q.dtRaw.toList := by
    have hlt : q.hdr.nDt.toNat < 2 ^ 33 := Nat.lt_trans q.hdr.nDt.toBitVec.isLt (by decide)
    have hqsz := u32Array_size_eq_of_decode hDtDec
    have hp := u32Section_prefix hDtDec (by simp; omega) (by simp; omega) hMDt
    exact list_eq_of_prefix_len hp (by simp; omega)
  have hDtsEq : p.dts.toList = q.dts.toList := by
    rw [show q.dtRaw = p.dtRaw from (Array.toList_inj.mp hDtRawEq).symm, hPdts] at hDtsDec
    rw [Option.some.inj hDtsDec]
  refine ⟨?_, hLemmasEmpty⟩
  unfold probExtends
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSortsEq, hSymsEq⟩, hAssertsEq⟩, hDtsEq⟩, hDtRawEq⟩, hNodesPfx⟩,
    hPoolPfx⟩, hLitsPfx⟩, fun sr hsr => (hSymsOk sr hsr).2⟩, hAssertsOk⟩, hNodesOk⟩

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
