module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.VerifiedImage

/-!
# `Nat`-Literal Code Images (`LeanQbe.T.Native.Image`)

Arch-free, pure Lean (`0` ISA imports, `0` `@[extern]`, `0` custom axioms, `<= std3`) bridge from
a length-sentineled `Nat` literal to the `CodeImage` that the loader maps:

- `CodeImage.ofNat arch n entries`: the image whose text is the bytes encoded by `n`
  (`NatBytes.decodeByteArray`). In the kernel `n` is one `Expr.lit (.natVal n)` node.
- Slice lemmas relating `n` to `img.text` without ever decoding it: size (`ofNat_text_size`),
  single bytes (`ofNat_text_getElem`), and byte ranges (`ofNat_text_slice`,
  `ofNat_text_slice_eq_iff`: a range of the text equals `bs` iff one native shift + modulus of
  `n` equals `littleEndian bs`). These are what a per-arch image validator compares encodings
  against.
- `CodeImage.checkValidNat n len entries reqEntries`: the one structural rule set, evaluated on
  `Nat`s only (sentinel + length by one shift, `0 < len < 2^40` as required by the loader,
  non-empty unique in-bounds entry table, coverage of `reqEntries`), proved to imply the
  existing `CodeImage.checkValid` on the decoded image (`checkValidNat_spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-- Largest code image the loader maps (`LeanQbe.Native.Code.load` rejects `size ≥ 2^40`). -/
@[expose] public def maxCodeImageBytes : Nat := 2 ^ 40

/-- The code image whose text is the byte string encoded by the length-sentineled literal `n`. -/
@[expose] public def CodeImage.ofNat (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) : CodeImage :=
  { arch, text := decodeByteArray n, entries }

/-! ## 1. Slice Lemmas: `n` versus `img.text` -/

public theorem CodeImage.ofNat_arch (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) : (CodeImage.ofNat arch n entries).arch = arch := rfl

public theorem CodeImage.ofNat_entries (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) : (CodeImage.ofNat arch n entries).entries = entries := rfl

public theorem CodeImage.ofNat_entry? (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) (name : String) :
    (CodeImage.ofNat arch n entries).entry? name =
      (entries.find? (·.1 == name)).map (·.2) := rfl

public theorem CodeImage.ofNat_text_toList (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) :
    (CodeImage.ofNat arch n entries).text.data.toList = decodeBytes n :=
  decodeByteArray_data_toList n

public theorem CodeImage.ofNat_text_size (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) :
    (CodeImage.ofNat arch n entries).text.size = byteLen n :=
  decodeByteArray_size n

/-- Kernel-fast size: one native shift certifies the text has exactly `len` bytes. -/
public theorem CodeImage.ofNat_text_size_of_shiftRight {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} (h : n >>> (8 * len) = 1) :
    (CodeImage.ofNat arch n entries).text.size = len := by
  rw [CodeImage.ofNat_text_size, byteLen_of_shiftRight_eq_one h]

/-- Every image is `ofNat` of the encoding of its own text. -/
public theorem CodeImage.ofNat_encodeByteArray (img : CodeImage) :
    CodeImage.ofNat img.arch (encodeByteArray img.text) img.entries = img := by
  cases img
  simp [CodeImage.ofNat, decodeByteArray_encodeByteArray]

/-- `SizedBytes` view: the text of `ofNat` on a valid literal is its runtime byte array. -/
public theorem CodeImage.ofNat_text_eq_toByteArray (arch : NativeArch) {b : SizedBytes}
    (h : b.Valid) (entries : List (String × Nat)) :
    (CodeImage.ofNat arch b.n entries).text = b.toByteArray :=
  (SizedBytes.toByteArray_eq_decodeByteArray h).symm

/-- Byte `i` of the text is `(n >>> (8 * i)) % 256`. -/
public theorem CodeImage.ofNat_text_getElem (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) (i : Nat) (hi : i < byteLen n) :
    (CodeImage.ofNat arch n entries).text.data.toList[i]'(by
      rw [CodeImage.ofNat_text_toList, decodeBytes_length]; exact hi) = getByteRaw n i := by
  simp only [CodeImage.ofNat_text_toList]
  rw [getByte_decodeBytes n i hi, getByte_eq_getByteRaw hi]

/-- Bytes `[off, off + len)` of the text are the low `len` bytes of `n >>> (8 * off)`. -/
public theorem CodeImage.ofNat_text_slice (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) {off len : Nat} (h : off + len ≤ byteLen n) :
    ((CodeImage.ofNat arch n entries).text.data.toList.drop off).take len =
      decodeBytesAux (n >>> (8 * off)) len := by
  rw [CodeImage.ofNat_text_toList, decodeBytes, slice_decodeBytesAux n h]

/-- **Kernel-fast slice comparison**: bytes `[off, off + bs.length)` of the text equal `bs` iff
`natSlice n off bs.length = littleEndian bs` (one native shift and one modulus on `n`). -/
public theorem CodeImage.ofNat_text_slice_eq_iff (arch : NativeArch) (n : Nat)
    (entries : List (String × Nat)) {off : Nat} (bs : List UInt8)
    (h : off + bs.length ≤ byteLen n) :
    ((CodeImage.ofNat arch n entries).text.data.toList.drop off).take bs.length = bs ↔
      natSlice n off bs.length = littleEndian bs := by
  rw [CodeImage.ofNat_text_toList, decodeBytes, slice_decodeBytesAux_eq_iff n bs h]

/-! ## 2. Structural Validation on `Nat`s (`checkValidNat`) -/

/-- Structural validator for `CodeImage.ofNat _ n entries`, evaluated on `Nat`s only (the text is
never decoded): `n` encodes exactly `len` bytes, `0 < len < 2^40`, the entry table is non-empty
with non-empty unique names and in-bounds offsets, and every name in `reqEntries` is exported. -/
@[expose] public def CodeImage.checkValidNat (n len : Nat) (entries : List (String × Nat))
    (reqEntries : List String := []) : Bool :=
  decide (n >>> (8 * len) = 1) && decide (0 < len) && decide (len < maxCodeImageBytes) &&
    !entries.isEmpty &&
    entries.all (fun e => !e.1.isEmpty && decide (e.2 < len)) &&
    entryNamesNodup entries &&
    reqEntries.all (fun g => entries.any (·.1 == g))

/-- Soundness of `checkValidNat`: the decoded image has exactly `len` bytes within the loader's
size bounds and passes the existing structural validator `CodeImage.checkValid`. -/
public theorem CodeImage.checkValidNat_spec {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} {reqEntries : List String}
    (h : CodeImage.checkValidNat n len entries reqEntries = true) :
    (CodeImage.ofNat arch n entries).text.size = len ∧ 0 < len ∧ len < maxCodeImageBytes ∧
      (CodeImage.ofNat arch n entries).checkValid reqEntries =
        .ok (CodeImage.ofNat arch n entries) := by
  simp only [CodeImage.checkValidNat, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hsh, hpos⟩, hmax⟩, hne⟩, hall⟩, hnd⟩, hcov⟩ := h
  have hsz : (CodeImage.ofNat arch n entries).text.size = len :=
    CodeImage.ofNat_text_size_of_shiftRight hsh
  refine ⟨hsz, hpos, hmax, ?_⟩
  have hempty : (CodeImage.ofNat arch n entries).text.isEmpty = false := by
    simp only [ByteArray.isEmpty, hsz, beq_eq_false_iff_ne]
    omega
  have hne' : entries.isEmpty = false := by simpa using hne
  simp only [CodeImage.checkValid, hempty, hne', hsz, CodeImage.ofNat_entries, hall, hnd, hcov,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Every required entry of a `checkValidNat`-validated image resolves to an in-bounds offset. -/
public theorem CodeImage.checkValidNat_entry {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} {reqEntries : List String}
    (h : CodeImage.checkValidNat n len entries reqEntries = true)
    {g : String} (hg : g ∈ reqEntries) :
    ∃ off, (CodeImage.ofNat arch n entries).entry? g = some off ∧ off < len := by
  obtain ⟨hsz, _, _, hok⟩ := CodeImage.checkValidNat_spec (arch := arch) h
  obtain ⟨off, hoff, hlt⟩ := (CodeImage.checkValid_spec _ _ _ hok).2.2.2.2.2 g hg
  exact ⟨off, hoff, hsz ▸ hlt⟩

/-- A `checkValidNat`-validated image has a valid entry (`CodeImage.hasValidEntry`) for every
required name. -/
public theorem CodeImage.checkValidNat_hasValidEntry {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} {reqEntries : List String}
    (h : CodeImage.checkValidNat n len entries reqEntries = true)
    {g : String} (hg : g ∈ reqEntries) :
    (CodeImage.ofNat arch n entries).hasValidEntry g = true := by
  obtain ⟨off, hoff, hlt⟩ := CodeImage.checkValidNat_entry (arch := arch) h hg
  rw [CodeImage.hasValidEntry_iff]
  exact ⟨off, hoff, (CodeImage.checkValidNat_spec (arch := arch) h).1 ▸ hlt⟩

end LeanQbe.T.Native
