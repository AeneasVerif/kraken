module

public import LeanQbe.T.Native.Spec

/-!
# Compact Hex Byte-Literal Codec & `CodeImage` Validation (`LeanQbe.T.Native.VerifiedImage`)

Arch-free, OS-neutral, pure Lean (`<= std3`, `0` `@[extern]`, `0` `unsafe`, `0` custom axioms,
`0` `Lean` meta imports) layer for compact hexadecimal representation and validation of
`CodeImage` constants without ELF parsing:

1. **Hex Codec & Roundtrip Proofs:** `hexEncode`, `hexDecode`, `hexDecode?`, with constructive
   proofs `hexDecode_hexEncode`, `hexDecode?_hexEncode`, `hexDecode_of_hexDecode?_eq_some`,
   `hexEncode_toList_length`, and `hexDecode_size`.
2. **`CodeImage` Compact Literals & Validation:** `CodeImage.ofHex`, `CodeImage.toHex`,
   `CodeImage.ofHex_toHex`, `entryNamesNodup`, and `CodeImage.checkValid` / `checkValid_spec`.

The companion `verified_image` command elaborator lives in `LeanQbe.T.Native.VerifiedImageElab`
so this core module stays completely free of `Lean` metaprogramming imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-! ## 1. Hex Byte-Literal Encoder / Decoder & Roundtrip Proofs (`<= std3`) -/

/-- Lowercase ASCII hex character for nibble `n < 16`. -/
@[expose] public def hexNibble (n : Nat) : Char :=
  match n with
  | 0 => '0'  | 1 => '1'  | 2 => '2'  | 3 => '3'
  | 4 => '4'  | 5 => '5'  | 6 => '6'  | 7 => '7'
  | 8 => '8'  | 9 => '9'  | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | 15 => 'f'
  | _ => '0'

/-- Decode an ASCII hex digit (`0-9`, `a-f`, `A-F`) to its nibble value in `0..15`. -/
@[expose] public def hexDigitVal? (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48)
  else if 97 ≤ v && v ≤ 102 then some (v - 87)
  else if 65 ≤ v && v ≤ 70 then some (v - 55)
  else none

/-- Total nibble value of an ASCII hex character (defaults to `0` on non-hex input). -/
@[expose] public def hexDigitVal (c : Char) : Nat :=
  (hexDigitVal? c).getD 0

/-- Encode a list of bytes as a list of lowercase hex characters (two chars per byte). -/
@[expose] public def hexEncodeList : List UInt8 → List Char
  | [] => []
  | b :: rest =>
    hexNibble (b.toNat / 16) :: hexNibble (b.toNat % 16) :: hexEncodeList rest

/-- Checked hex decoding of a character list (rejects odd lengths and non-hex characters). -/
@[expose] public def hexDecodeList? : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest =>
    match hexDigitVal? hi, hexDigitVal? lo, hexDecodeList? rest with
    | some h, some l, some tl => some (UInt8.ofNat (h * 16 + l) :: tl)
    | _, _, _ => none
  | [_] => none

/-- Total hex decoding of a character list (pairs of hex nibbles -> bytes; trailing odd char
dropped). -/
@[expose] public def hexDecodeList : List Char → List UInt8
  | [] => []
  | hi :: lo :: rest =>
    UInt8.ofNat (hexDigitVal hi * 16 + hexDigitVal lo) :: hexDecodeList rest
  | [_] => []

/-- Encode raw bytes as a compact lowercase hexadecimal `String`. -/
@[expose] public def hexEncode (bs : ByteArray) : String :=
  String.ofList (hexEncodeList bs.data.toList)

/-- Checked hexadecimal decoder from `String` to `Option ByteArray`. -/
@[expose] public def hexDecode? (s : String) : Option ByteArray :=
  (hexDecodeList? s.toList).map fun xs => ByteArray.mk xs.toArray

/-- Total hexadecimal decoder from `String` to `ByteArray`. -/
@[expose] public def hexDecode (s : String) : ByteArray :=
  ByteArray.mk (hexDecodeList s.toList).toArray

public theorem hexDigitVal?_hexNibble : ∀ {n : Nat}, n < 16 →
    hexDigitVal? (hexNibble n) = some n
  | 0, _  | 1, _  | 2, _  | 3, _
  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h => absurd h (by omega)

public theorem hexDigitVal_hexNibble {n : Nat} (hn : n < 16) :
    hexDigitVal (hexNibble n) = n := by
  simp [hexDigitVal, hexDigitVal?_hexNibble hn]

private theorem u8_ofNat_div_mod_16 (b : UInt8) :
    UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
  have h : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  rw [h, UInt8.ofNat_toNat]

public theorem hexDecodeList?_hexEncodeList : ∀ (xs : List UInt8),
    hexDecodeList? (hexEncodeList xs) = some xs
  | [] => rfl
  | b :: rest => by
    have hhi : b.toNat / 16 < 16 := by
      have hb : b.toNat < 256 := b.toBitVec.isLt
      omega
    have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [hexEncodeList, hexDecodeList?, hexDigitVal?_hexNibble hhi,
      hexDigitVal?_hexNibble hlo, hexDecodeList?_hexEncodeList rest, u8_ofNat_div_mod_16]

public theorem hexDecodeList_hexEncodeList : ∀ (xs : List UInt8),
    hexDecodeList (hexEncodeList xs) = xs
  | [] => rfl
  | b :: rest => by
    have hhi : b.toNat / 16 < 16 := by
      have hb : b.toNat < 256 := b.toBitVec.isLt
      omega
    have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [hexEncodeList, hexDecodeList, hexDigitVal_hexNibble hhi,
      hexDigitVal_hexNibble hlo, hexDecodeList_hexEncodeList rest, u8_ofNat_div_mod_16]

public theorem hexDecodeList_of_hexDecodeList?_eq_some : ∀ {cs : List Char} {xs : List UInt8},
    hexDecodeList? cs = some xs → hexDecodeList cs = xs
  | [], xs, h => by
    simp only [hexDecodeList?, Option.some.injEq] at h
    exact h
  | [_], _, h => by simp [hexDecodeList?] at h
  | hi :: lo :: rest, xs, h => by
    unfold hexDecodeList? at h
    cases h1 : hexDigitVal? hi with
    | none => rw [h1] at h; cases h
    | some hv =>
      cases h2 : hexDigitVal? lo with
      | none => rw [h1, h2] at h; cases h
      | some lv =>
        cases h3 : hexDecodeList? rest with
        | none => rw [h1, h2, h3] at h; cases h
        | some tl =>
          rw [h1, h2, h3] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [hexDecodeList, hexDigitVal, h1, h2, Option.getD_some,
            hexDecodeList_of_hexDecodeList?_eq_some h3]

public theorem hexEncodeList_length : ∀ (xs : List UInt8),
    (hexEncodeList xs).length = 2 * xs.length
  | [] => rfl
  | _ :: rest => by
    simp only [hexEncodeList, List.length_cons, hexEncodeList_length rest]
    omega

public theorem hexDecodeList_length : ∀ (cs : List Char),
    (hexDecodeList cs).length = cs.length / 2
  | [] => rfl
  | [_] => by simp [hexDecodeList]
  | _ :: _ :: rest => by
    simp only [hexDecodeList, List.length_cons, hexDecodeList_length rest]
    omega

/-- Exact roundtrip theorem for `hexDecode? ∘ hexEncode`. -/
public theorem hexDecode?_hexEncode (bs : ByteArray) :
    hexDecode? (hexEncode bs) = some bs := by
  cases bs with
  | mk data =>
    unfold hexDecode? hexEncode
    rw [String.toList_ofList, hexDecodeList?_hexEncodeList]
    simp

/-- Exact roundtrip theorem for `hexDecode ∘ hexEncode`. -/
public theorem hexDecode_hexEncode (bs : ByteArray) :
    hexDecode (hexEncode bs) = bs := by
  cases bs with
  | mk data =>
    unfold hexDecode hexEncode
    rw [String.toList_ofList, hexDecodeList_hexEncodeList]

/-- Agreement between checked `hexDecode?` and total `hexDecode`. -/
public theorem hexDecode_of_hexDecode?_eq_some {s : String} {bs : ByteArray}
    (h : hexDecode? s = some bs) : hexDecode s = bs := by
  unfold hexDecode? at h
  cases hd : hexDecodeList? s.toList with
  | none => rw [hd] at h; cases h
  | some xs =>
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold hexDecode
    rw [hexDecodeList_of_hexDecodeList?_eq_some hd]

public theorem hexDecode_size (s : String) :
    (hexDecode s).size = s.toList.length / 2 := by
  unfold hexDecode
  change (hexDecodeList s.toList).toArray.size = s.toList.length / 2
  rw [List.size_toArray, hexDecodeList_length]

public theorem hexEncode_toList_length (bs : ByteArray) :
    (hexEncode bs).toList.length = 2 * bs.size := by
  unfold hexEncode
  rw [String.toList_ofList, hexEncodeList_length]
  rfl

/-! ## 2. Compact `CodeImage.ofHex` Constructor & Structural Validation -/

/-- Construct a `CodeImage` from a compact hexadecimal string literal without ELF parsing. -/
@[expose] public def CodeImage.ofHex (arch : NativeArch) (hex : String)
    (entries : List (String × Nat)) : CodeImage :=
  { arch, text := hexDecode hex, entries }

/-- Encode a `CodeImage`'s machine-code bytes as a lowercase hexadecimal string. -/
@[expose] public def CodeImage.toHex (img : CodeImage) : String :=
  hexEncode img.text

public theorem CodeImage.ofHex_toHex (img : CodeImage) :
    CodeImage.ofHex img.arch img.toHex img.entries = img := by
  cases img
  simp [CodeImage.ofHex, CodeImage.toHex, hexDecode_hexEncode]

public theorem CodeImage.ofHex_arch (arch : NativeArch) (hex : String)
    (entries : List (String × Nat)) :
    (CodeImage.ofHex arch hex entries).arch = arch := rfl

public theorem CodeImage.ofHex_entries (arch : NativeArch) (hex : String)
    (entries : List (String × Nat)) :
    (CodeImage.ofHex arch hex entries).entries = entries := rfl

public theorem CodeImage.ofHex_entry? (arch : NativeArch) (hex : String)
    (entries : List (String × Nat)) (name : String) :
    (CodeImage.ofHex arch hex entries).entry? name =
      (entries.find? (·.1 == name)).map (·.2) := rfl

/-- Decidable check that all exported entry symbol names in `entries` are pairwise distinct. -/
@[expose] public def entryNamesNodup : List (String × Nat) → Bool
  | [] => true
  | e :: rest => !rest.any (·.1 == e.1) && entryNamesNodup rest

public theorem entryNamesNodup_find?_eq_some :
    ∀ (es : List (String × Nat)), entryNamesNodup es = true →
      ∀ e ∈ es, es.find? (·.1 == e.1) = some e
  | [], _, _, hm => nomatch hm
  | x :: rest, hnd, e, hm => by
    simp only [entryNamesNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rcases List.mem_cons.mp hm with rfl | hmem
    · simp [List.find?]
    · have hne : (x.1 == e.1) = false := by
        by_cases heq : x.1 = e.1
        · have hany : rest.any (·.1 == x.1) = true :=
            List.any_eq_true.mpr ⟨e, hmem, beq_iff_eq.mpr heq.symm⟩
          rw [hany] at hnd
          cases hnd.1
        · exact beq_false_of_ne heq
      simp only [List.find?, hne]
      exact entryNamesNodup_find?_eq_some rest hnd.2 e hmem

/-- Pure structural validator for a `CodeImage`: non-empty code bytes, non-empty unique in-bounds
exported entries (`off < img.text.size`), and coverage of all `reqEntries`. -/
@[expose] public def CodeImage.checkValid (img : CodeImage)
    (reqEntries : List String := []) : Except String CodeImage :=
  if img.text.isEmpty then
    .error "CodeImage.checkValid: empty code text"
  else if img.entries.isEmpty then
    .error "CodeImage.checkValid: empty entry table"
  else if !img.entries.all (fun e => !e.1.isEmpty && decide (e.2 < img.text.size)) then
    .error "CodeImage.checkValid: invalid entry name or out-of-bounds offset"
  else if !entryNamesNodup img.entries then
    .error "CodeImage.checkValid: duplicate entry symbol name"
  else if !reqEntries.all (fun g => img.entries.any (·.1 == g)) then
    .error "CodeImage.checkValid: missing required entry symbol"
  else
    .ok img

public theorem CodeImage.checkValid_spec (img out : CodeImage) (reqEntries : List String)
    (h : img.checkValid reqEntries = .ok out) :
    out = img ∧
    0 < img.text.size ∧
    img.entries ≠ [] ∧
    entryNamesNodup img.entries = true ∧
    (∀ e ∈ img.entries, !e.1.isEmpty = true ∧ e.2 < img.text.size ∧
      img.entry? e.1 = some e.2) ∧
    (∀ g ∈ reqEntries, ∃ off, img.entry? g = some off ∧ off < img.text.size) := by
  unfold CodeImage.checkValid at h
  split at h; · cases h
  next hneText =>
    split at h; · cases h
    next hneEnt =>
      split at h; · cases h
      next hall =>
        split at h; · cases h
        next hnd =>
          split at h; · cases h
          next hcov =>
            simp only [Except.ok.injEq] at h
            have hsz : 0 < img.text.size := by
              have hne : img.text.size ≠ 0 := by
                simpa [ByteArray.isEmpty, beq_iff_eq] using hneText
              omega
            have hentNe : img.entries ≠ [] := fun h0 => by simp [h0] at hneEnt
            have hnd' : entryNamesNodup img.entries = true := by
              cases h0 : entryNamesNodup img.entries with
              | true => rfl
              | false => simp [h0] at hnd
            have hall' : img.entries.all
                (fun e => !e.1.isEmpty && decide (e.2 < img.text.size)) = true := by
              cases h0 : img.entries.all
                  (fun e => !e.1.isEmpty && decide (e.2 < img.text.size)) with
              | true => rfl
              | false => simp [h0] at hall
            have hcov' : reqEntries.all (fun g => img.entries.any (·.1 == g)) = true := by
              cases h0 : reqEntries.all (fun g => img.entries.any (·.1 == g)) with
              | true => rfl
              | false => simp [h0] at hcov
            refine ⟨h.symm, hsz, hentNe, hnd', ?_, ?_⟩
            · intro e hem
              have hp := List.all_eq_true.mp hall' e hem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
              have hfind := entryNamesNodup_find?_eq_some img.entries hnd' e hem
              exact ⟨hp.1, hp.2, by unfold CodeImage.entry?; rw [hfind]; rfl⟩
            · intro g hg
              have hp := List.all_eq_true.mp hcov' g hg
              rcases List.any_eq_true.mp hp with ⟨e, hem, heq⟩
              have hpe := List.all_eq_true.mp hall' e hem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
              have hfind := entryNamesNodup_find?_eq_some img.entries hnd' e hem
              have hnm : e.1 = g := beq_iff_eq.mp heq
              refine ⟨e.2, ?_, hpe.2⟩
              unfold CodeImage.entry?
              rw [← hnm, hfind]
              rfl

end LeanQbe.T.Native
