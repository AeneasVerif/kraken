/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Ref.Wire
public import LeanQbe.T.Native.NatBytes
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

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
