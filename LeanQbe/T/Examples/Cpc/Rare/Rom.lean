/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.BytecodeLemmas
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas

/-!
# `Cpc.Rare.Rom`: Pinned `"CPCR"` Multi-Rule ROM Container, `RomSound` & `decodeRomRule_encodeRom`

Implements Ruling 4's `"CPCR"` multi-rule binary ROM container on top of `Cpc.Wire.Format`
(`Wire.romMagic`, `Wire.formatVersion`, `Wire.RomHeader`, `Wire.RomIndexEntry`) and
`Cpc.Rare.BytecodeLemmas` (`<= std3`, `0` sorry, `0` warnings):

* **Header & Index Reuse**: `encodeRom` and `romLookupWords` directly pack/unpack
  `Wire.RomHeader` (16-byte header) and `Wire.RomIndexEntry` (8-byte `{off, len, nPrem, nList}`).
* **ROM Entry Lookup & Decoding**: `romLookupEntry`, `decodeRomRule`, and `RomSound`.
* **Verified Round-Trip**: `decodeRomRule_encodeRom`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 1. `"CPCR"` Multi-Rule ROM Header, Index & Lookup Definitions -/

/-- Decoded 8-byte `"CPCR"` ROM index entry `{off:u32, len:u16, n_prem:u8, n_list:u8}`. -/
structure RomEntryMeta where
  off : Nat
  len : Nat
  nPrem : Nat
  nList : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Convert a `Wire.RomIndexEntry` into `RomEntryMeta`. -/
def RomEntryMeta.ofWire (e : Wire.RomIndexEntry) : RomEntryMeta :=
  { off := e.off.toNat, len := e.len.toNat, nPrem := e.nPrem.toNat, nList := e.nList.toNat }

/-- Pack the second `UInt32` word `{len:u16, nPrem:u8, nList:u8}` of a `Wire.RomIndexEntry`. -/
def romIndexEntryWord1 (e : Wire.RomIndexEntry) : UInt32 :=
  e.len.toUInt32 ||| (e.nPrem.toUInt32 <<< 16) ||| (e.nList.toUInt32 <<< 24)

/-- Serialize a `Wire.RomIndexEntry` to 2 little-endian `UInt32` words. -/
def romIndexEntryToWords (e : Wire.RomIndexEntry) : List UInt32 :=
  [e.off, romIndexEntryWord1 e]

/-- Decode 2 `UInt32` words into a `Wire.RomIndexEntry` via `Wire.RomIndexEntry.ofBytesLE?`. -/
def romIndexEntryOfWords? (w0 w1 : UInt32) : Option Wire.RomIndexEntry :=
  Wire.RomIndexEntry.ofBytesLE? (Wire.u32ToBytesLE w0 ++ Wire.u32ToBytesLE w1)

/-- Build index entries and concatenated `u32` code words for a list of rules. -/
def buildRomSections : Nat → List Rule → Option (List UInt32 × List UInt32)
  | _, [] => some ([], [])
  | curOff, r :: rs =>
    let rw := encodeInstrsWords (compileRuleInstrs r)
    let len := rw.length
    let np := r.nPrem
    let nl := r.nList
    if curOff < 4294967296 && len < 65536 && np < 256 && nl < 256 then
      match buildRomSections (curOff + len) rs with
      | some (idxTail, codeTail) =>
        let entry : Wire.RomIndexEntry :=
          { off := UInt32.ofNat curOff
            len := UInt16.ofNat len
            nPrem := UInt8.ofNat np
            nList := UInt8.ofNat nl }
        some (romIndexEntryToWords entry ++ idxTail, rw ++ codeTail)
      | none => none
    else none

/-- Encode a list of `Rule`s into the pinned `"CPCR"` binary ROM format. -/
def encodeRom (rules : List Rule) : Option ByteArray :=
  if rules.length < 4294967296 then
    match buildRomSections 0 rules with
    | some (idxWords, codeWords) =>
      if codeWords.length < 4294967296 then
        let hdr : Wire.RomHeader :=
          { magic := Wire.romMagic
            version := Wire.formatVersion
            nRules := UInt32.ofNat rules.length
            codeWords := UInt32.ofNat codeWords.length }
        some (wordsToBytesLE (hdr.toWords.toList ++ idxWords ++ codeWords))
      else none
    | none => none
  else none

/-- Validate `"CPCR"` ROM header and extract `(rmeta, ruleWords)` for `ruleId`. -/
def romLookupWords (romWords : List UInt32) (ruleId : Nat) :
    Option (RomEntryMeta × List UInt32) :=
  match romWords with
  | w0 :: w1 :: w2 :: w3 :: body =>
    match Wire.RomHeader.ofWords? #[w0, w1, w2, w3] with
    | none => none
    | some hdr =>
      let nRules := hdr.nRules.toNat
      let codeLen := hdr.codeWords.toNat
      if hdr.magic == Wire.romMagic && hdr.version == Wire.formatVersion &&
          body.length == 2 * nRules + codeLen && ruleId < nRules then
        let idxSlice := (body.drop (2 * ruleId)).take 2
        match idxSlice with
        | [iw0, iw1] =>
          match romIndexEntryOfWords? iw0 iw1 with
          | none => none
          | some entry =>
            let rmeta := RomEntryMeta.ofWire entry
            let codeSec := body.drop (2 * nRules)
            if rmeta.off + rmeta.len ≤ codeLen then
              let ruleWords := (codeSec.drop rmeta.off).take rmeta.len
              some (rmeta, ruleWords)
            else none
        | _ => none
      else none
  | _ => none

/-- Look up `(rmeta, ruleWords)` for `ruleId` from a `"CPCR"` `ByteArray`. -/
def romLookupEntry (rom : ByteArray) (ruleId : Nat) : Option (RomEntryMeta × List UInt32) :=
  match bytesToWordsLE rom with
  | some ws => romLookupWords ws ruleId
  | none => none

/-- Decode rule `ruleId` from a `"CPCR"` ROM `ByteArray`. -/
def decodeRomRule (rom : ByteArray) (ruleId : Nat) : Option Rule :=
  match romLookupEntry rom ruleId with
  | some (rmeta, ruleWords) =>
    match decodeInstrsWords ruleWords with
    | some inss =>
      match decompileRuleInstrs inss with
      | some r =>
        if r.nPrem == rmeta.nPrem && r.nList == rmeta.nList then some r else none
      | none => none
    | none => none
  | none => none

/-- Semantic soundness predicate for an entire `"CPCR"` ROM byte array (Ruling 4 `RomSound`). -/
def RomSound {V : Type} (alg : Algebra V) (Holds : V → Prop) (rom : ByteArray) : Prop :=
  ∀ (ruleId : Nat) (rmeta : RomEntryMeta) (ruleWords : List UInt32),
    romLookupEntry rom ruleId = some (rmeta, ruleWords) →
    ∃ r : Rule,
      decodeRomRule rom ruleId = some r ∧ RuleSound alg Holds r

end LeanQbe.T.Examples.Cpc.Rare

end

public section

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 2. `"CPCR"` Multi-Rule ROM Lookup & Round-Trip Theorem (`<= std3`) -/

private theorem u8_toNat_ofNat {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  have hm : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat'
  omega

private theorem u16_toNat_ofNat {n : Nat} (h : n < 65536) :
    (UInt16.ofNat n).toNat = n := by
  have hm : (UInt16.ofNat n).toNat = n % 65536 := UInt16.toNat_ofNat'
  omega

private theorem romIndexEntryOfWords?_toWords (e : Wire.RomIndexEntry) :
    romIndexEntryOfWords? e.off (romIndexEntryWord1 e) = some e := by
  exact Wire.RomIndexEntry.ofBytesLE?_toBytesLE e

private theorem buildRomSections_props :
    ∀ (rules : List Rule) (curOff : Nat) (idxWords codeWords : List UInt32),
      buildRomSections curOff rules = some (idxWords, codeWords) →
      idxWords.length = 2 * rules.length ∧
      ∀ (k : Nat) (hk : k < rules.length),
        let r := rules[k]
        let rw := encodeInstrsWords (compileRuleInstrs r)
        ∃ (relOff : Nat),
          curOff + relOff < 4294967296 ∧
          rw.length < 65536 ∧
          r.nPrem < 256 ∧
          r.nList < 256 ∧
          relOff + rw.length ≤ codeWords.length ∧
          (idxWords.drop (2 * k)).take 2 =
            romIndexEntryToWords
              { off := UInt32.ofNat (curOff + relOff)
                len := UInt16.ofNat rw.length
                nPrem := UInt8.ofNat r.nPrem
                nList := UInt8.ofNat r.nList } ∧
          (codeWords.drop relOff).take rw.length = rw
  | [], _, idxWords, codeWords, h => by
    simp only [buildRomSections, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    intro k hk
    simp at hk
  | r :: rs, curOff, idxWords, codeWords, h => by
    unfold buildRomSections at h
    let rw := encodeInstrsWords (compileRuleInstrs r)
    by_cases hbounds :
        (decide (curOff < 4294967296) && decide (rw.length < 65536) &&
          decide (r.nPrem < 256) && decide (r.nList < 256)) = true
    · let entry : Wire.RomIndexEntry :=
        { off := UInt32.ofNat curOff
          len := UInt16.ofNat rw.length
          nPrem := UInt8.ofNat r.nPrem
          nList := UInt8.ofNat r.nList }
      change (if (decide (curOff < 4294967296) && decide (rw.length < 65536) &&
            decide (r.nPrem < 256) && decide (r.nList < 256)) = true then
          match buildRomSections (curOff + rw.length) rs with
          | some (idxTail, codeTail) =>
            some (romIndexEntryToWords entry ++ idxTail, rw ++ codeTail)
          | none => none
        else none) = some (idxWords, codeWords) at h
      simp only [hbounds, ↓reduceIte] at h
      cases htail : buildRomSections (curOff + rw.length) rs with
      | none => rw [htail] at h; simp at h
      | some pr =>
        rw [htail] at h
        rcases pr with ⟨idxTail, codeTail⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        rcases hbounds with ⟨⟨⟨hoff, hlen⟩, hnp⟩, hnl⟩
        obtain ⟨hidxLen, hlookup⟩ :=
          buildRomSections_props rs (curOff + rw.length) idxTail codeTail htail
        refine ⟨by simp [romIndexEntryToWords, hidxLen]; omega, ?_⟩
        intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨0, by omega, hlen, hnp, hnl, ?_, rfl, ?_⟩
          · change 0 + rw.length ≤ (rw ++ codeTail).length
            simp only [List.length_append]
            omega
          · change ((rw ++ codeTail).drop 0).take rw.length = rw
            simp [List.take_append_of_le_length (Nat.le_refl _)]
        | succ k' =>
          simp only [List.length_cons] at hk
          simp only [List.getElem_cons_succ]
          have hk' : k' < rs.length := by omega
          obtain ⟨relOff', hoff', hlen', hnp', hnl', hle', hidx', hcode'⟩ := hlookup k' hk'
          refine ⟨rw.length + relOff', by omega, hlen', hnp', hnl', ?_, ?_, ?_⟩
          · simp only [List.length_append]
            omega
          · have hdrop :
                (romIndexEntryToWords entry ++ idxTail).drop (2 * (k' + 1)) =
                  idxTail.drop (2 * k') := by
              have hmul : 2 * (k' + 1) = 2 * k' + 2 := by omega
              rw [hmul]
              rfl
            have haddOff : curOff + (rw.length + relOff') = curOff + rw.length + relOff' := by
              omega
            rw [hdrop, haddOff]
            exact hidx'
          · rw [← List.drop_drop, List.drop_append_of_le_length (Nat.le_refl _)]
            simpa using hcode'
    · change (if (decide (curOff < 4294967296) && decide (rw.length < 65536) &&
            decide (r.nPrem < 256) && decide (r.nList < 256)) = true then _
        else none) = some (idxWords, codeWords) at h
      simp [hbounds] at h

/-- Multi-rule `"CPCR"` ROM round-trip theorem (`<= std3`): if `encodeRom rules = some rom` and
`rules[k]` is well-formed, `decodeRomRule rom k = some rules[k]`. -/
theorem decodeRomRule_encodeRom {rules : List Rule} {rom : ByteArray}
    (henc : encodeRom rules = some rom) (k : Nat) (hk : k < rules.length)
    (hwf : (rules[k]).wf = true) :
    decodeRomRule rom k = some rules[k] := by
  unfold encodeRom at henc
  by_cases hrlen : rules.length < 4294967296
  · simp only [hrlen, ↓reduceIte] at henc
    cases hsec : buildRomSections 0 rules with
    | none => rw [hsec] at henc; simp at henc
    | some pr =>
      rw [hsec] at henc
      rcases pr with ⟨idxWords, codeWords⟩
      dsimp only at henc
      by_cases hclen : codeWords.length < 4294967296
      · simp only [hclen, ↓reduceIte, Option.some.injEq] at henc
        subst henc
        obtain ⟨hidxLen, hlookup⟩ := buildRomSections_props rules 0 idxWords codeWords hsec
        obtain ⟨relOff, hoff, hlen, hnp, hnl, hle, hidx, hcode⟩ := hlookup k hk
        let hdr : Wire.RomHeader :=
          { magic := Wire.romMagic
            version := Wire.formatVersion
            nRules := UInt32.ofNat rules.length
            codeWords := UInt32.ofNat codeWords.length }
        let entry : Wire.RomIndexEntry :=
          { off := UInt32.ofNat relOff
            len := UInt16.ofNat (encodeInstrsWords (compileRuleInstrs rules[k])).length
            nPrem := UInt8.ofNat (rules[k]).nPrem
            nList := UInt8.ofNat (rules[k]).nList }
        have hhdrList :
            hdr.toWords.toList =
              [Wire.romMagic, Wire.formatVersion, UInt32.ofNat rules.length,
                UInt32.ofNat codeWords.length] := rfl
        have hhdr :
            Wire.RomHeader.ofWords?
              #[Wire.romMagic, Wire.formatVersion, UInt32.ofNat rules.length,
                UInt32.ofNat codeWords.length] = some hdr :=
          Wire.RomHeader.ofWords?_toWords hdr
        have hmagic : hdr.magic = Wire.romMagic := rfl
        have hver : hdr.version = Wire.formatVersion := rfl
        have hnr : hdr.nRules.toNat = rules.length := u32_toNat_ofNat hrlen
        have hcw : hdr.codeWords.toNat = codeWords.length := u32_toNat_ofNat hclen
        have hbodyLen : (idxWords ++ codeWords).length = 2 * rules.length + codeWords.length := by
          simp [hidxLen]
        have hidxTake : ((idxWords ++ codeWords).drop (2 * k)).take 2 =
            (idxWords.drop (2 * k)).take 2 := by
          have h2 : 2 ≤ (idxWords.drop (2 * k)).length := by
            simp [List.length_drop, hidxLen]
            omega
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length h2]
        have hdropCode : (idxWords ++ codeWords).drop (2 * rules.length) = codeWords := by
          rw [← hidxLen]
          exact List.drop_left
        have hidxWords :
            (idxWords.drop (2 * k)).take 2 = [entry.off, romIndexEntryWord1 entry] := by
          simpa [entry, romIndexEntryToWords] using hidx
        have hentry : romIndexEntryOfWords? entry.off (romIndexEntryWord1 entry) = some entry :=
          romIndexEntryOfWords?_toWords entry
        have hoffNat : entry.off.toNat = relOff := u32_toNat_ofNat (by omega)
        have hlenNat : entry.len.toNat =
            (encodeInstrsWords (compileRuleInstrs rules[k])).length := u16_toNat_ofNat hlen
        have hnpNat : entry.nPrem.toNat = (rules[k]).nPrem := u8_toNat_ofNat hnp
        have hnlNat : entry.nList.toNat = (rules[k]).nList := u8_toNat_ofNat hnl
        unfold decodeRomRule romLookupEntry
        rw [bytesToWordsLE_wordsToBytesLE]
        change
          (match romLookupWords
              (hdr.toWords.toList ++ idxWords ++ codeWords) k with
          | some (rmeta, ruleWords) =>
            match decodeInstrsWords ruleWords with
            | some inss =>
              match decompileRuleInstrs inss with
              | some r =>
                if (r.nPrem == rmeta.nPrem && r.nList == rmeta.nList) = true then some r
                else none
              | none => none
            | none => none
          | none => none) = some rules[k]
        rw [hhdrList]
        simp only [List.cons_append, List.nil_append, romLookupWords]
        rw [hhdr]
        simp only [hmagic, hver, hnr, hcw, hbodyLen, hk, beq_self_eq_true, decide_true,
          Bool.and_self, ↓reduceIte, hidxTake, hidxWords]
        rw [hentry]
        simp only [RomEntryMeta.ofWire, hoffNat, hlenNat, hnpNat, hnlNat, hle, ↓reduceIte,
          hdropCode, hcode,
          decodeInstrsWords_encodeInstrsWords _ (compileRuleInstrs_wordWf hwf),
          decompileRuleInstrs_compileRuleInstrs _ hwf, beq_self_eq_true, Bool.and_self]
      · simp [hclen] at henc
  · simp [hrlen] at henc

end LeanQbe.T.Examples.Cpc.Rare

end
