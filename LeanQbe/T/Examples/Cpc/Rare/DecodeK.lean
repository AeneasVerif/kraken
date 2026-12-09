/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Cpc.Wire.KModel
public import LeanQbe.T.Examples.Cpc.Wire.AssertsK
public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics
meta import Lean.Elab.Command
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Examples.Cpc.Rare.Pat
meta import LeanQbe.T.Examples.Cpc.Rare.Rom
meta import LeanQbe.T.Examples.Cpc.Rare.Dsl
import Init.Omega

/-!
# Kernel-Fast `"CPCR"` ROM Decoding, `rare_rom!`, & `RomSound` (`Cpc.Rare.DecodeK`)

Implements CPC Phase 2 PR 2.2 (Ruling 4 `encode`, `decode`, `decodeRuleK`, `rare_rom!`,
`RomSound <= std3`) with zero edits to existing `Cpc/*` modules (`0` `unsafe`, `0` `public meta`):

1. **Byte-List Single-Rule Codec & ROM Slices**:
   - `Rare.encode : Rule → List UInt8` and `Rare.decode : List UInt8 → Option Rule`, proved
     round-trip (`decode_of_encode : r.wf = true → decode (encode r) = some r`) and bridged to
     `encodeRule` / `decodeRule`.
   - `Rare.romLookupList`, `Rare.romEntry`, `Rare.romCodeEntry`, and `Rare.RomBytesSound`
     (`DecodeK.RomSound : List UInt8 → Prop`), aligning Ruling 4's byte-list `RomSound` with
     `SemRomSound` and Ruling 2's `cpcPost` / `cpc_refute`.
2. **Kernel-Fast `Nat`-Literal Decoder (`decodeRuleK`)**:
   - `romHeaderInfoK`, `romHeaderNRulesK`, `romLookupK`, `decodeRuleK`, and `decodeSizedRuleK`
     operating directly on `SizedBytes.n` via `Nat.land`, `Nat.shiftRight`, `Nat.beq`, `Bool.rec`,
     and `Wire.dacFoldRightK` (`O(1)` GMP shifts of the ROM per rule, `by rfl` in the kernel).
   - Exact equivalence theorems `romLookupK_encodeBytes`, `decodeRuleK_encodeBytes`, and
     `decodeRuleK_eq_decodeRomRule`.
3. **Deterministic Compile-Time ROM Emitter (`rare_rom!`)**:
   - Emits `<rom> : SizedBytes` (`Nat` literal), `<rom>_valid`, `<rom>_nRules`, per-rule
     `<rom>_rule_k : decodeRuleK <rom>.n k = some <rule_k> := rfl`, `<rom>_sound :
     RomBytesSound <rom>.toList`, and `<rom>_semSound : SemRomSound <rom>.toByteArray` (`<= std3`).
   - Instantiates the canonical starter `Rare.rom` and `Cpc.cpc_refute_rareRom`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Byte-List Codec (`encode`, `decode`), ROM Slices, & `decodeRuleK` -/

/-- Encode a single RARE `Rule` into its canonical little-endian `List UInt8` bytecode. -/
@[expose] public def encode (r : Rule) : List UInt8 :=
  wordsToByteListLE (encodeInstrsWords (compileRuleInstrs r))

/-- Decode a single RARE `Rule` from a little-endian `List UInt8` bytecode slice. -/
@[expose] public def decode (code : List UInt8) : Option Rule :=
  match byteListToWordsLE code with
  | some ws =>
    match decodeInstrsWords ws with
    | some inss => decompileRuleInstrs inss
    | none => none
  | none => none

/-- Linear word-level little-endian `Nat` value of `List UInt32` (base case of
`wordsLittleEndianDac`). -/
@[expose] public def wordsLittleEndianSeq : List UInt32 → Nat
  | [] => 0
  | w :: ws => Nat.add w.toNat (Nat.shiftLeft (wordsLittleEndianSeq ws) 32)

/-- `O(log N)`-depth divide-and-conquer little-endian `Nat` encoder over `List UInt32`
(keeps elaborator/kernel recursion depth `≤ 16` up to `65,536` words = `256 KiB` ROMs). -/
@[expose] public def wordsLittleEndianDac : Nat → List UInt32 → Nat
  | 0, ws => wordsLittleEndianSeq ws
  | d + 1, ws =>
    match ws with
    | [] => 0
    | [w] => w.toNat
    | _ =>
      let mid := Nat.shiftRight ws.length 1
      let lo := wordsLittleEndianDac d (ws.take mid)
      let hi := wordsLittleEndianDac d (ws.drop mid)
      Nat.add lo (Nat.shiftLeft hi (Nat.mul 32 mid))

/-- Encode `List UInt32` directly into a length-sentineled `SizedBytes` in `O(log N)` depth. -/
@[expose] public def encodeWordsSizedFast (ws : List UInt32) : SizedBytes :=
  ⟨Nat.mul 4 ws.length,
   Nat.add (wordsLittleEndianDac 16 ws) (Nat.shiftLeft 1 (Nat.mul 32 ws.length))⟩

/-- Encode a single RARE `Rule` directly into a length-sentineled `SizedBytes` literal. -/
@[expose] public def encodeSized (r : Rule) : SizedBytes :=
  encodeWordsSizedFast (encodeInstrsWords (compileRuleInstrs r))

/-- Canonical 4-word empty `"CPCR"` ROM word list (`0` rules, `0` code words). -/
@[expose] public def emptyRomWords : List UInt32 :=
  [Wire.romMagic, Wire.formatVersion, 0, 0]

/-- Canonical 16-byte empty `"CPCR"` ROM (`0` rules, `0` code words). -/
@[expose] public def emptyRomBytes : List UInt8 :=
  wordsToByteListLE emptyRomWords

/-- Pure `List UInt32` `"CPCR"` ROM word encoder. -/
@[expose] public def encodeRomWords (rules : List Rule) : List UInt32 :=
  if rules.length < 4294967296 then
    match buildRomSections 0 rules with
    | some (idxWords, codeWords) =>
      if codeWords.length < 4294967296 then
        Wire.romMagic :: Wire.formatVersion :: UInt32.ofNat rules.length ::
          UInt32.ofNat codeWords.length :: (idxWords ++ codeWords)
      else emptyRomWords
    | none => emptyRomWords
  else emptyRomWords

/-- Pure `List UInt8` `"CPCR"` ROM encoder (`wordsToByteListLE ∘ encodeRomWords`). -/
@[expose] public def encodeRomBytes (rules : List Rule) : List UInt8 :=
  wordsToByteListLE (encodeRomWords rules)

/-- `List.attachWith`-free theory-operator well-formedness check on `Pat` (uses explicit `where`
structural helper instead of higher-order `List.all` so `#assert_std3` sees zero
`@[implemented_by]` overrides, while remaining extensionally equal to `Pat.theoryWf`). -/
@[expose] public def patTheoryWfPure : Pat → Bool
  | .var _ | .wild _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ | .list _ => true
  | .withGuard _ body => patTheoryWfPure body
  | .const c =>
    match NodeOp.ofUInt16? c with
    | some sop => isRareConstOp sop
    | none => false
  | .app op args =>
    (match NodeOp.ofUInt16? op with
     | some sop => isRarePureOp sop
     | none => false) && listTheoryWfPure args
  | .appv op _ items =>
    (match NodeOp.ofUInt16? op with
     | some sop => isVariadicOp sop
     | none => false) && listTheoryWfPure items
where
  /-- Conjunction of `patTheoryWfPure` across a pattern list without `List.attachWith`. -/
  listTheoryWfPure : List Pat → Bool
    | [] => true
    | p :: ps => patTheoryWfPure p && listTheoryWfPure ps

/-- `List.attachWith`-free theory well-formedness check on `Rule`. -/
@[expose] public def ruleTheoryWfPure (r : Rule) : Bool :=
  patTheoryWfPure r.concl && patTheoryWfPure.listTheoryWfPure r.prems

/-- `List.attachWith`-free theory well-formedness check on `RewriteRule`. -/
@[expose] public def rewriteTheoryWfPure (rw : RewriteRule) : Bool :=
  patTheoryWfPure rw.lhs && patTheoryWfPure rw.rhs && patTheoryWfPure.listTheoryWfPure rw.prems

/-- `#assert_std3`-clean verified RARE rule bundle (`0` `List.attachWith` in closure). -/
public structure CertifiedRule : Type where
  rule : Rule
  wf : rule.wf = true
  theoryWf : ruleTheoryWfPure rule = true
  sound : rule.Sound

/-- `#assert_std3`-clean verified equational RARE rewrite rule bundle. -/
public structure CertifiedRewriteRule : Type where
  rw : RewriteRule
  wf : rw.wf NodeOp.eq.toUInt16 = true
  theoryWf : rewriteTheoryWfPure rw = true
  sound : rw.Sound

/-- Package a `Rule` into a `#assert_std3`-clean `CertifiedRule`. -/
@[expose] public def certifyRule (r : Rule) (hwf : r.wf = true)
    (htwf : ruleTheoryWfPure r = true) (hsound : r.Sound) : CertifiedRule :=
  { rule := r, wf := hwf, theoryWf := htwf, sound := hsound }

/-- Package a `RewriteRule` into a `#assert_std3`-clean `CertifiedRewriteRule`. -/
@[expose] public def certifyRewriteRule (rw : RewriteRule) (hwf : rw.wf NodeOp.eq.toUInt16 = true)
    (htwf : rewriteTheoryWfPure rw = true) (hsound : rw.Sound) : CertifiedRewriteRule :=
  { rw := rw, wf := hwf, theoryWf := htwf, sound := hsound }

/-- Lower a `CertifiedRewriteRule` to a `CertifiedRule`. -/
@[expose] public def toCertifiedRule (crw : CertifiedRewriteRule) : CertifiedRule :=
  { rule := crw.rw.toRule NodeOp.eq.toUInt16
    wf := crw.wf
    theoryWf := by
      have ht := crw.theoryWf
      simp only [rewriteTheoryWfPure, Bool.and_eq_true] at ht
      dsimp only [RewriteRule.toRule, ruleTheoryWfPure, patTheoryWfPure,
        patTheoryWfPure.listTheoryWfPure]
      rw [NodeOp.ofUInt16?_toUInt16]
      dsimp only [isRarePureOp]
      simp only [Bool.and_true, ht.1.1, ht.1.2, ht.2]
    sound := RewriteRule.sound_toRule crw.sound }

/-- Typeclass allowing `rare_rom!` to accept `CertifiedRule`, `CertifiedRewriteRule`, or
`VerifiedRule` entries seamlessly. -/
public class RareRomEntry (α : Type) where
  toCertified : α → CertifiedRule

public instance : RareRomEntry CertifiedRule := ⟨id⟩
public instance : RareRomEntry CertifiedRewriteRule := ⟨toCertifiedRule⟩

/-- Pure `SizedBytes` `"CPCR"` ROM encoder over any `[RareRomEntry α]` list (`O(log N)` depth). -/
@[expose] public def encodeCertifiedRomSized {α : Type} [RareRomEntry α] (xs : List α) :
    SizedBytes :=
  encodeWordsSizedFast (encodeRomWords (xs.map fun x => (RareRomEntry.toCertified x).rule))

/-- Pure `SizedBytes` `"CPCR"` ROM encoder over `List VerifiedRule` (`O(log N)` kernel depth). -/
@[expose] public def encodeVerifiedRomSized (vrs : List VerifiedRule) : SizedBytes :=
  encodeWordsSizedFast (encodeRomWords (vrs.map VerifiedRule.rule))

/-- Pure `Nat.rec` structural well-formedness check for `Pat` (avoids nested-inductive `sizeOf`
`WellFounded.fix` unfolding in the Lean kernel; agrees with `Pat.wfIn` for `fuel ≥ depth`). -/
@[expose] public def patWfInK : Nat → Bool → Pat → Bool
  | 0, _, _ => false
  | _ + 1, _, .var r => r < maxTermRegs
  | _ + 1, _, .wild w => w < maxWildSlots
  | fuel + 1, _, .app _ args => args.length < 256 && args.all (patWfInK fuel false)
  | fuel + 1, _, .appv _ _ items => items.length < 128 && items.all (patWfInK fuel true)
  | _ + 1, inAppv, .list l => inAppv && l < maxListRegs
  | _ + 1, _, .const _ => true
  | _ + 1, _, .num r => r < maxTermRegs
  | _ + 1, _, .numx e => exprWf e
  | _ + 1, _, .bvlit rv rw => rv < maxTermRegs && rw < maxNumRegs
  | _ + 1, _, .bvx _ e1 e2 => exprWf e1 && exprWf e2
  | fuel + 1, _, .withGuard g body => g.wf && patWfInK fuel false body

/-- Pure `Nat.rec` structural `maxListIdx` for `Pat` (zero `WellFounded` kernel overhead). -/
@[expose] public def patMaxListIdxK : Nat → Pat → Nat
  | 0, _ => 0
  | _ + 1, .list l => l + 1
  | fuel + 1, .app _ args => args.foldr (fun p acc => Nat.max (patMaxListIdxK fuel p) acc) 0
  | fuel + 1, .appv _ _ items => items.foldr (fun p acc => Nat.max (patMaxListIdxK fuel p) acc) 0
  | fuel + 1, .withGuard _ body => patMaxListIdxK fuel body
  | _ + 1, .var _ | _ + 1, .wild _ | _ + 1, .const _
  | _ + 1, .num _ | _ + 1, .numx _ | _ + 1, .bvlit _ _ | _ + 1, .bvx _ _ _ => 0

/-- Pure `Nat.rec` structural wildcard collector for `Pat` (zero `WellFounded` kernel overhead). -/
@[expose] public def patCollectWildsK : Nat → Pat → List Nat
  | 0, _ => []
  | _ + 1, .wild w => [w]
  | fuel + 1, .app _ args => args.foldr (fun p acc => patCollectWildsK fuel p ++ acc) []
  | fuel + 1, .appv _ _ items => items.foldr (fun p acc => patCollectWildsK fuel p ++ acc) []
  | fuel + 1, .withGuard _ body => patCollectWildsK fuel body
  | _ + 1, .var _ | _ + 1, .list _ | _ + 1, .const _
  | _ + 1, .num _ | _ + 1, .numx _ | _ + 1, .bvlit _ _ | _ + 1, .bvx _ _ _ => []

/-- Kernel-fast `Rule.nList` with fuel `fuel`. -/
@[expose] public def ruleNListK (fuel : Nat) (r : Rule) : Nat :=
  r.prems.foldl (fun acc p => Nat.max acc (patMaxListIdxK fuel p)) (patMaxListIdxK fuel r.concl)

/-- Kernel-fast `Rule.wf` with fuel `fuel`. -/
@[expose] public def ruleWfK (fuel : Nat) (r : Rule) : Bool :=
  patWfInK fuel false r.concl &&
    r.prems.length < 256 &&
    r.prems.all (patWfInK fuel false) &&
    r.guards.length < 256 &&
    r.guards.all Guard.wf &&
    ruleNListK fuel r ≤ maxListRegs &&
    noDupNat (patCollectWildsK fuel r.concl ++ (r.prems.map (patCollectWildsK fuel)).flatten)

/-- Kernel-fast `decompileRuleInstrs` replacing `WellFounded` `r.wf` with `ruleWfK`. -/
@[expose] public def decompileRuleInstrsK (code : List Instr) : Option Rule :=
  match code with
  | .concl :: rest =>
    let fuel := code.length + 1
    match decompilePatGo fuel false rest with
    | some (concl, rest1) =>
      match decompilePremsGo fuel 0 rest1 with
      | some (prems, rest2) =>
        match decompileGuardsEnd rest2 with
        | some guards =>
          let r : Rule := { concl := concl, prems := prems, guards := guards }
          if ruleWfK fuel r then some r else none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- Decode a `"CPCR"` rule entry `(rmeta, ruleWords)` and verify `(nPrem, nList)` metadata
using kernel-fast `decompileRuleInstrsK` and `ruleNListK`. -/
@[expose] public def decodeRuleFromEntry (rmeta : RomEntryMeta) (ruleWords : List UInt32) :
    Option Rule :=
  match decodeInstrsWords ruleWords with
  | some inss =>
    match decompileRuleInstrsK inss with
    | some r =>
      let fuel := inss.length + 1
      if r.nPrem == rmeta.nPrem && ruleNListK fuel r == rmeta.nList then some r else none
    | none => none
  | none => none

/-- Look up `(rmeta, ruleWords)` for `ruleId` from a `"CPCR"` ROM byte list. -/
@[expose] public def romLookupList (rom : List UInt8) (ruleId : Nat) :
    Option (RomEntryMeta × List UInt32) :=
  match byteListToWordsLE rom with
  | some ws => romLookupWords ws ruleId
  | none => none

/-- Extract `(rmeta, codeBytes)` for `ruleId` from a `"CPCR"` ROM byte list (Ruling 4). -/
@[expose] public def romEntry (rom : List UInt8) (ruleId : Nat) :
    Option (RomEntryMeta × List UInt8) :=
  match romLookupList rom ruleId with
  | some (rmeta, ruleWords) => some (rmeta, wordsToByteListLE ruleWords)
  | none => none

/-- Extract the raw rule bytecode slice `List UInt8` for `ruleId` from a `"CPCR"` ROM byte list. -/
@[expose] public def romCodeEntry (rom : List UInt8) (ruleId : Nat) : Option (List UInt8) :=
  (romEntry rom ruleId).map Prod.snd

/-- Ruling 2 / Ruling 4 `#assert_std3`-clean `List UInt8 → Prop` ROM soundness predicate matching
`cpcPost` and `cpc_refute` (`0` `List.attachWith`, equivalent to `SemRomSound`). -/
@[expose] public def RomBytesSound (rom : List UInt8) : Prop :=
  ∀ (ruleId : Nat) (rmeta : RomEntryMeta) (ruleWords : List UInt32),
    romLookupList rom ruleId = some (rmeta, ruleWords) →
    ∃ r : Rule,
      decodeRomRule (ByteArray.mk rom.toArray) ruleId = some r ∧
      r.wf = true ∧
      ruleTheoryWfPure r = true ∧
      r.Sound

namespace DecodeK
/-- Scoped alias `Rare.DecodeK.RomSound : List UInt8 → Prop` (since `Rare.RomSound` in `Rom.lean`
is the parametric `Algebra V` predicate over `ByteArray`). -/
public abbrev RomSound (rom : List UInt8) : Prop := RomBytesSound rom
end DecodeK

/-- Unpack `cnt` little-endian `UInt32` words from `Nat` bit-stream `s` in `O(cnt log cnt)` kernel
limb work via `Wire.dacFoldRightK` (truncating trailing ROM bits on the first mask). -/
@[expose] public def unpackWordsK (cnt : Nat) (s : Nat) : List UInt32 :=
  Wire.dacFoldRightK (fun _idx word acc => UInt32.ofNat word :: acc) 32 4294967295 cnt s []

/-- Kernel-fast `"CPCR"` header + exact length-sentinel validator on `romN : Nat`:
checks `magic == "CPCR"` (`0x52435043`), `version == 1`, and
`romN >>> (32 * (4 + 2 * nRules + codeLen)) == 1`, returning `some (nRules, codeLen)`. -/
@[expose] public def romHeaderInfoK (romN : Nat) : Option (Nat × Nat) :=
  let hdr128 := Nat.land romN Wire.mask128K
  let w0 := Wire.w32 hdr128
  let w1 := Wire.w32 (Nat.shiftRight hdr128 32)
  let nRules := Wire.w32 (Nat.shiftRight hdr128 64)
  let codeLen := Wire.w32 (Nat.shiftRight hdr128 96)
  let totalWords := Nat.add 4 (Nat.add (Nat.mul 2 nRules) codeLen)
  let hdrOk :=
    Wire.andK (Nat.beq w0 0x52435043)
      (Wire.andK (Nat.beq w1 1)
        (Nat.beq (Nat.shiftRight romN (Nat.mul 32 totalWords)) 1))
  Wire.condK hdrOk (some (nRules, codeLen)) none

/-- Kernel-fast `"CPCR"` rule-count reader (`some nRules` when `romN` is a well-framed ROM). -/
@[expose] public def romHeaderNRulesK (romN : Nat) : Option Nat :=
  match romHeaderInfoK romN with
  | none => none
  | some info => some info.1

/-- Kernel-fast `"CPCR"` entry lookup on `romN : Nat` (`O(1)` shifts of `romN` per rule). -/
@[expose] public def romLookupK (romN : Nat) (ruleId : Nat) : Option (RomEntryMeta × List UInt32) :=
  match romHeaderInfoK romN with
  | none => none
  | some info =>
    let nRules := info.1
    let codeLen := info.2
    Wire.condK (Wire.natLtK ruleId nRules)
      (let idxStream := Nat.shiftRight romN (Nat.mul 32 (Nat.add 4 (Nat.mul 2 ruleId)))
       let iw0 := Wire.w32 idxStream
       let iw1 := Wire.w32 (Nat.shiftRight idxStream 32)
       let off := iw0
       let len := Wire.w16 iw1
       let nPrem := Wire.w8 (Nat.shiftRight iw1 16)
       let nList := Wire.w8 (Nat.shiftRight iw1 24)
       Wire.condK (Wire.natLeK (Nat.add off len) codeLen)
         (let codeWordOff := Nat.add (Nat.add 4 (Nat.mul 2 nRules)) off
          let codeStream := Nat.shiftRight romN (Nat.mul 32 codeWordOff)
          let rmeta : RomEntryMeta :=
            { off := off, len := len, nPrem := nPrem, nList := nList }
          some (rmeta, unpackWordsK len codeStream))
         none)
      none

/-- Ruling 4 `decodeRuleK`: kernel-fast decoder extracting & verifying rule `ruleId` directly
from a `"CPCR"` ROM `Nat` literal `romN` (`decodeRuleK rom.n k = some rule_k := rfl`). -/
@[expose] public def decodeRuleK (romN : Nat) (ruleId : Nat) : Option Rule :=
  match romLookupK romN ruleId with
  | none => none
  | some entry => decodeRuleFromEntry entry.1 entry.2

/-- Kernel-fast single-rule decoder from a `SizedBytes` rule blob (`encodeSized r`). -/
@[expose] public def decodeSizedRuleK (sb : SizedBytes) : Option Rule :=
  let alignOk := Nat.beq (Nat.land sb.len 3) 0
  let sentOk := Nat.beq (Nat.shiftRight sb.n (Nat.mul 8 sb.len)) 1
  let nWords := Nat.shiftRight sb.len 2
  let boundOk := Wire.natLeK nWords 4294967295
  Wire.condK (Wire.andK alignOk (Wire.andK sentOk boundOk))
    (match decodeInstrsWords (unpackWordsK nWords sb.n) with
     | some inss => decompileRuleInstrsK inss
     | none => none)
    none

/-- Conjunction of per-rule `decodeRuleK` equations emitted by `rare_rom!`, enabling `O(|rules|)`
kernel assembly of `RomBytesSound` (`#assert_std3`-clean, zero `List.attachWith`). -/
@[expose] public def AllCertifiedRulesMatchK {α : Type} [RareRomEntry α] (romN : Nat) :
    Nat → List α → Prop
  | _, [] => True
  | k, x :: rest =>
    decodeRuleK romN k = some (RareRomEntry.toCertified x).rule ∧
      AllCertifiedRulesMatchK romN (k + 1) rest

/-- Conjunction of per-rule `decodeRuleK` equations over `List VerifiedRule`. -/
@[expose] public def AllVerifiedRulesMatchK (romN : Nat) : Nat → List VerifiedRule → Prop
  | _, [] => True
  | k, vr :: rest =>
    decodeRuleK romN k = some vr.rule ∧ AllVerifiedRulesMatchK romN (k + 1) rest

/-! ## 2. Codec Round-Trip, `decodeRuleK` Equivalence, & `RomSound` Proofs (`<= std3`) -/

public theorem encode_eq_encodeRule_toList (r : Rule) :
    encode r = (encodeRule r).data.toList := by
  simp [encode, encodeRule, wordsToBytesLE]

public theorem decodeRule_eq_decode (bs : ByteArray) :
    decodeRule bs = decode bs.data.toList := rfl

public theorem decode_eq_decodeRule (code : List UInt8) :
    decode code = decodeRule (ByteArray.mk code.toArray) := by
  simp [decodeRule_eq_decode]

/-- Byte-list single-rule round-trip (`<= std3`): `decode (encode r) = some r` when `r.wf`. -/
public theorem decode_of_encode (r : Rule) (hwf : r.wf = true) :
    decode (encode r) = some r := by
  rw [decode_eq_decodeRule, encode_eq_encodeRule_toList]
  have hba : ByteArray.mk (encodeRule r).data.toList.toArray = encodeRule r := by
    cases encodeRule r; simp
  rw [hba]
  exact decode_encode r hwf

/-- Any `Rule` accepted by `decode` is syntactically well-formed (`r.wf = true`). -/
public theorem wf_of_decode {code : List UInt8} {r : Rule} (h : decode code = some r) :
    r.wf = true := by
  unfold decode at h
  cases h1 : byteListToWordsLE code with
  | none => simp [h1] at h
  | some ws =>
    rw [h1] at h; dsimp only at h
    cases h2 : decodeInstrsWords ws with
    | none => simp [h2] at h
    | some inss =>
      rw [h2] at h; dsimp only at h
      exact (compileRuleInstrs_of_decompileRuleInstrs h).2

private theorem wordsToByteListLE_append (xs ys : List UInt32) :
    wordsToByteListLE (xs ++ ys) = wordsToByteListLE xs ++ wordsToByteListLE ys := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp [wordsToByteListLE, ih, List.append_assoc]

private theorem wordsToByteListLE_length (ws : List UInt32) :
    (wordsToByteListLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToByteListLE, List.length_append, Wire.u32ToBytesLE_length, List.length_cons,
      ih]
    omega

private theorem pack4_bytes_roundtrip (b0 b1 b2 b3 : UInt8) :
    Wire.u32ToBytesLE
        (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) =
      [b0, b1, b2, b3] := by
  unfold Wire.u32ToBytesLE
  have h0 :
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)).toUInt8 = b0 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    dsimp; grind
  have h1 :
      (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)) >>> 8)).toUInt8 = b1 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    dsimp; grind
  have h2 :
      (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)) >>> 16)).toUInt8 = b2 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    dsimp; grind
  have h3 :
      (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)) >>> 24)).toUInt8 = b3 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    dsimp; grind
  rw [h0, h1, h2, h3]

private theorem wordsToByteListLE_of_byteListToWordsLE :
    ∀ {bs : List UInt8} {ws : List UInt32},
      byteListToWordsLE bs = some ws → wordsToByteListLE ws = bs
  | [], ws, h => by
    dsimp only [byteListToWordsLE] at h
    rcases Option.some.inj h with rfl; rfl
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by
    cases h
  | b0 :: b1 :: b2 :: b3 :: rest, ws, h => by
    dsimp only [byteListToWordsLE, Wire.u32OfBytesLE?, Bind.bind, Option.bind] at h
    cases hrest : byteListToWordsLE rest with
    | none => rw [hrest] at h; simp at h
    | some wsTail =>
      rw [hrest] at h
      rcases Option.some.inj h with rfl
      dsimp only [wordsToByteListLE]
      rw [pack4_bytes_roundtrip, wordsToByteListLE_of_byteListToWordsLE hrest]
      rfl

private theorem byteListToWordsLE_of_len_mul4 :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = 4 * m →
      ∃ ws : List UInt32,
        byteListToWordsLE bs = some ws ∧ ws.length = m ∧ wordsToByteListLE ws = bs
  | 0, [], _ => ⟨[], rfl, rfl, rfl⟩
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | _ + 1, [_], hlen | _ + 1, [_, _], hlen | _ + 1, [_, _, _], hlen => by
    simp at hlen; omega
  | m + 1, b0 :: b1 :: b2 :: b3 :: rest, hlen => by
    have hrestLen : rest.length = 4 * m := by simp at hlen; omega
    rcases byteListToWordsLE_of_len_mul4 m rest hrestLen with ⟨wsTail, hdec, htailLen, hbytes⟩
    let w : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    refine ⟨w :: wsTail, ?_, by simp [htailLen], ?_⟩
    · dsimp only [byteListToWordsLE, Wire.u32OfBytesLE?, Bind.bind, Option.bind]
      rw [hdec]
    · dsimp only [wordsToByteListLE]
      rw [pack4_bytes_roundtrip, hbytes]; rfl

private theorem shiftRight_words_drop (ws : List UInt32) (tail : List UInt8)
    {k : Nat} (hk : k ≤ ws.length) :
    Nat.shiftRight (encodeBytes (wordsToByteListLE ws ++ tail)) (Nat.mul 32 k) =
      encodeBytes (wordsToByteListLE (ws.drop k) ++ tail) := by
  have hsplit : ws = ws.take k ++ ws.drop k := (List.take_append_drop k ws).symm
  conv => lhs; rw [hsplit]
  rw [wordsToByteListLE_append, List.append_assoc]
  have hbits : Nat.mul 32 k = 8 * (wordsToByteListLE (ws.take k)).length := by
    rw [wordsToByteListLE_length, List.length_take_of_le hk]
    change 32 * k = 8 * (4 * k)
    omega
  rw [hbits, Wire.shiftRight_encodeBytes_append]

private theorem w32_words_cons (w : UInt32) (ws : List UInt32) (tail : List UInt8) :
    Wire.w32 (encodeBytes (wordsToByteListLE (w :: ws) ++ tail)) = w.toNat := by
  simp only [wordsToByteListLE, List.append_assoc]
  simpa [Wire.u32ToBytesLE_length, Wire.littleEndian_u32ToBytesLE] using
    Wire.land_encodeBytes_append (Wire.u32ToBytesLE w) (wordsToByteListLE ws ++ tail)

private theorem seqFoldRight_unpack_take :
    ∀ (cnt : Nat) (ws : List UInt32) (tail : List UInt8) (idx : Nat),
      cnt ≤ ws.length →
      Wire.seqFoldRightK (fun _idx word acc => UInt32.ofNat word :: acc) 32 4294967295
        cnt idx (encodeBytes (wordsToByteListLE ws ++ tail)) [] = ws.take cnt
  | 0, _, _, _, _ => by simp [Wire.seqFoldRightK_zero]
  | cnt + 1, [], _, _, hle => by simp at hle
  | cnt + 1, w :: ws, tail, idx, hle => by
    rw [Wire.seqFoldRightK_succ]
    have hlo : Nat.land (encodeBytes (wordsToByteListLE (w :: ws) ++ tail)) 4294967295 = w.toNat :=
      w32_words_cons w ws tail
    have hsh : Nat.shiftRight (encodeBytes (wordsToByteListLE (w :: ws) ++ tail)) 32 =
        encodeBytes (wordsToByteListLE ws ++ tail) := by
      simpa using shiftRight_words_drop (w :: ws) tail (k := 1) (by simp)
    rw [hlo, UInt32.ofNat_toNat, hsh,
      seqFoldRight_unpack_take cnt ws tail (idx + 1) (by simp at hle; omega)]
    rfl

private theorem unpackWordsK_take (ws : List UInt32) (tail : List UInt8)
    {cnt : Nat} (hcnt : cnt ≤ ws.length) (hbound : cnt ≤ 2 ^ 33) :
    unpackWordsK cnt (encodeBytes (wordsToByteListLE ws ++ tail)) = ws.take cnt := by
  unfold unpackWordsK
  rw [Wire.dacFoldRightK_eq_seqFoldRightK _ 32 4294967295 rfl (by decide) rfl hbound]
  exact seqFoldRight_unpack_take cnt ws tail 0 hcnt

private theorem romIndexEntryOfWords?_eq (iw0 iw1 : UInt32) :
    romIndexEntryOfWords? iw0 iw1 =
      some
        { off := iw0
          len := iw1.toUInt16
          nPrem := (iw1 >>> 16).toUInt8
          nList := (iw1 >>> 24).toUInt8 } ∧
    RomEntryMeta.ofWire
        { off := iw0
          len := iw1.toUInt16
          nPrem := (iw1 >>> 16).toUInt8
          nList := (iw1 >>> 24).toUInt8 } =
      { off := iw0.toNat
        len := Wire.w16 iw1.toNat
        nPrem := Wire.w8 (Nat.shiftRight iw1.toNat 16)
        nList := Wire.w8 (Nat.shiftRight iw1.toNat 24) } := by
  have h0 := Wire.u32OfBytesLE?_toBytesLE iw0
  have h1 := Wire.u32OfBytesLE?_toBytesLE iw1
  refine ⟨?_, ?_⟩
  · unfold romIndexEntryOfWords? Wire.RomIndexEntry.ofBytesLE?
    dsimp only [Wire.u32ToBytesLE, List.cons_append, List.nil_append] at h0 h1 ⊢
    rw [h0, h1]; rfl
  · unfold RomEntryMeta.ofWire
    have hlen : iw1.toUInt16.toNat = Wire.w16 iw1.toNat := by
      change iw1.toNat % 65536 = iw1.toNat &&& (2 ^ 16 - 1)
      exact (Nat.and_two_pow_sub_one_eq_mod _ 16).symm
    have hnp : (iw1 >>> 16).toUInt8.toNat = Wire.w8 (Nat.shiftRight iw1.toNat 16) := by
      change (iw1 >>> 16).toNat % 256 = (iw1.toNat >>> 16) &&& (2 ^ 8 - 1)
      rw [UInt32.toNat_shiftRight]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm
    have hnl : (iw1 >>> 24).toUInt8.toNat = Wire.w8 (Nat.shiftRight iw1.toNat 24) := by
      change (iw1 >>> 24).toNat % 256 = (iw1.toNat >>> 24) &&& (2 ^ 8 - 1)
      rw [UInt32.toNat_shiftRight]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm
    rw [hlen, hnp, hnl]

private theorem hdr128_fields_of_words4 (w0 w1 w2 w3 : UInt32) (body : List UInt32) :
    let hdr128 := Nat.land (encodeBytes (wordsToByteListLE (w0 :: w1 :: w2 :: w3 :: body)))
      Wire.mask128K
    Wire.w32 hdr128 = w0.toNat ∧
    Wire.w32 (Nat.shiftRight hdr128 32) = w1.toNat ∧
    Wire.w32 (Nat.shiftRight hdr128 64) = w2.toNat ∧
    Wire.w32 (Nat.shiftRight hdr128 96) = w3.toNat := by
  let raw : Wire.RawRecord := ⟨w0, w1, w2, w3⟩
  have hbytes : wordsToByteListLE (w0 :: w1 :: w2 :: w3 :: body) =
      raw.toBytesLE ++ wordsToByteListLE body := by
    simp [raw, Wire.RawRecord.toBytesLE, wordsToByteListLE, List.append_assoc]
  have hland :
      Nat.land (encodeBytes (raw.toBytesLE ++ wordsToByteListLE body)) Wire.mask128K =
        littleEndian raw.toBytesLE := by
    have hlen128 : 8 * raw.toBytesLE.length = 128 := rfl
    have hm : Wire.mask128K = 2 ^ 128 - 1 := by decide
    rw [hm, ← hlen128, Wire.land_encodeBytes_append]
  dsimp only
  rw [hbytes, hland]
  exact Wire.rawRecord_fields_of_littleEndian raw

/-- **Exact equivalence between `romLookupK` and `romLookupEntry`** (`<= std3`):
on any length-sentineled `encodeBytes romBytes`, `romLookupK` produces the exact same result as
`romLookupEntry` over `ByteArray.mk romBytes.toArray`. -/
public theorem romLookupK_encodeBytes (romBytes : List UInt8) (ruleId : Nat) :
    romLookupK (encodeBytes romBytes) ruleId =
      romLookupEntry (ByteArray.mk romBytes.toArray) ruleId := by
  have hromEntryEq :
      romLookupEntry (ByteArray.mk romBytes.toArray) ruleId = romLookupList romBytes ruleId := rfl
  rw [hromEntryEq]
  unfold romLookupK romHeaderInfoK
  let hdr128 := Nat.land (encodeBytes romBytes) Wire.mask128K
  let w0K := Wire.w32 hdr128
  let w1K := Wire.w32 (Nat.shiftRight hdr128 32)
  let nRulesK := Wire.w32 (Nat.shiftRight hdr128 64)
  let codeLenK := Wire.w32 (Nat.shiftRight hdr128 96)
  let totalWordsK := Nat.add 4 (Nat.add (Nat.mul 2 nRulesK) codeLenK)
  let hdrOk :=
    Wire.andK (Nat.beq w0K 0x52435043)
      (Wire.andK (Nat.beq w1K 1)
        (Nat.beq (Nat.shiftRight (encodeBytes romBytes) (Nat.mul 32 totalWordsK)) 1))
  change (match Wire.condK hdrOk (some (nRulesK, codeLenK)) none with
    | none => none
    | some info => _) = romLookupList romBytes ruleId
  cases hhdrOk : hdrOk with
  | true =>
    rw [Wire.condK_true]; dsimp only
    have hconj : w0K = 0x52435043 ∧ w1K = 1 ∧
        (encodeBytes romBytes) >>> (8 * (4 * totalWordsK)) = 1 := by
      have h0 : hdrOk = true := hhdrOk
      dsimp only [hdrOk] at h0
      rw [Wire.andK_eq_and, Wire.andK_eq_and] at h0
      simp only [Bool.and_eq_true, Wire.nat_beq_true_iff] at h0
      refine ⟨h0.1, h0.2.1, ?_⟩
      have h2 := h0.2.2
      change (encodeBytes romBytes) >>> (32 * totalWordsK) = 1 at h2
      have hmul : 32 * totalWordsK = 8 * (4 * totalWordsK) := by omega
      rwa [hmul] at h2
    have hbyteLen : romBytes.length = 4 * totalWordsK := by
      have h1 := byteLen_of_shiftRight_eq_one hconj.2.2
      rwa [byteLen_encodeBytes] at h1
    rcases byteListToWordsLE_of_len_mul4 totalWordsK romBytes hbyteLen with
      ⟨romWords, hdecW, hwLen, hwBytes⟩
    rcases romWords with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, body⟩⟩⟩⟩ <;>
      try (change _ = 4 + (2 * nRulesK + codeLenK) at hwLen; simp at hwLen; omega)
    have hf := hdr128_fields_of_words4 w0 w1 w2 w3 body
    rw [hwBytes] at hf
    rcases hf with ⟨hw0Eq, hw1Eq, hw2Eq, hw3Eq⟩
    have hw0Val : w0 = Wire.romMagic :=
      UInt32.toNat_inj.mp (hw0Eq.symm.trans hconj.1)
    have hw1Val : w1 = Wire.formatVersion :=
      UInt32.toNat_inj.mp (hw1Eq.symm.trans hconj.2.1)
    have hnrEq : w2.toNat = nRulesK := hw2Eq.symm
    have hclEq : w3.toNat = codeLenK := hw3Eq.symm
    have hbodyLen : body.length = 2 * nRulesK + codeLenK := by
      change (w0 :: w1 :: w2 :: w3 :: body).length = 4 + (2 * nRulesK + codeLenK) at hwLen
      simp at hwLen; omega
    unfold romLookupList
    rw [hdecW]; dsimp only [romLookupWords]
    have hofW : Wire.RomHeader.ofWords? #[w0, w1, w2, w3] =
        some { magic := w0, version := w1, nRules := w2, codeWords := w3 } := rfl
    rw [hofW]; dsimp only
    by_cases hlt : ruleId < nRulesK
    · rw [(Wire.natLtK_eq_true_iff _ _).mpr hlt, Wire.condK_true]
      have hcondAll :
          (w0 == Wire.romMagic && w1 == Wire.formatVersion &&
            body.length == 2 * w2.toNat + w3.toNat && decide (ruleId < w2.toNat)) = true := by
        simp [hw0Val, hw1Val, hnrEq, hclEq, hbodyLen, hlt]
      rw [hcondAll]; simp only [↓reduceIte]
      have hdrop2 : 2 ≤ (body.drop (2 * ruleId)).length := by
        rw [List.length_drop, hbodyLen]; omega
      rcases hbodyDrop : body.drop (2 * ruleId) with _ | ⟨iw0, _ | ⟨iw1, idxRest⟩⟩
      · rw [hbodyDrop] at hdrop2; simp at hdrop2
      · rw [hbodyDrop] at hdrop2; simp at hdrop2
      · simp only [List.take]
        have hidxShift :
            Nat.shiftRight (encodeBytes romBytes) (Nat.mul 32 (Nat.add 4 (Nat.mul 2 ruleId))) =
              encodeBytes (wordsToByteListLE (iw0 :: iw1 :: idxRest)) := by
          rw [← hwBytes]
          have hleIdx : 4 + 2 * ruleId ≤ (w0 :: w1 :: w2 :: w3 :: body).length := by
            simp [hbodyLen]; omega
          have hsh := shiftRight_words_drop (w0 :: w1 :: w2 :: w3 :: body) [] hleIdx
          have hdrop4 : (w0 :: w1 :: w2 :: w3 :: body).drop (4 + 2 * ruleId) =
              body.drop (2 * ruleId) := by
            rw [← List.drop_drop]; rfl
          simpa [List.append_nil, hdrop4, hbodyDrop] using hsh
        rw [hidxShift]
        have hiw0 : Wire.w32 (encodeBytes (wordsToByteListLE (iw0 :: iw1 :: idxRest))) =
            iw0.toNat := by
          simpa using w32_words_cons iw0 (iw1 :: idxRest) []
        have hiw1Shift :
            Nat.shiftRight (encodeBytes (wordsToByteListLE (iw0 :: iw1 :: idxRest))) 32 =
              encodeBytes (wordsToByteListLE (iw1 :: idxRest)) := by
          simpa using shiftRight_words_drop (iw0 :: iw1 :: idxRest) [] (k := 1) (by simp)
        have hiw1 : Wire.w32 (encodeBytes (wordsToByteListLE (iw1 :: idxRest))) = iw1.toNat := by
          simpa using w32_words_cons iw1 idxRest []
        rw [hiw0, hiw1Shift, hiw1]
        rcases romIndexEntryOfWords?_eq iw0 iw1 with ⟨hidxDec, hmetaEq⟩
        rw [hidxDec]; dsimp only
        rw [hmetaEq]; dsimp only
        by_cases hcodeBound : iw0.toNat + Wire.w16 iw1.toNat ≤ w3.toNat
        · have hcbK : iw0.toNat + Wire.w16 iw1.toNat ≤ codeLenK := by rwa [← hclEq]
          have hleK : Wire.natLeK (Nat.add iw0.toNat (Wire.w16 iw1.toNat)) codeLenK = true :=
            (Wire.natLeK_eq_true_iff _ _).mpr hcbK
          rw [hleK, Wire.condK_true]
          simp only [hcodeBound, ↓reduceIte, hnrEq]
          have hcodeShift :
              Nat.shiftRight (encodeBytes romBytes)
                  (Nat.mul 32 (Nat.add (Nat.add 4 (Nat.mul 2 nRulesK)) iw0.toNat)) =
                encodeBytes (wordsToByteListLE ((body.drop (2 * nRulesK)).drop iw0.toNat)) := by
            rw [← hwBytes]
            have hbwL : body.length = 2 * w2.toNat + w3.toNat := by
              rw [hnrEq, hclEq]; exact hbodyLen
            have h16 : Wire.w16 iw1.toNat < 65536 := by
              change iw1.toNat &&& (2 ^ 16 - 1) < 65536
              rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
            have hleC : 4 + 2 * nRulesK + iw0.toNat ≤ (w0 :: w1 :: w2 :: w3 :: body).length := by
              rw [← hnrEq]; simp only [List.length_cons, hbwL]; omega
            have hsh := shiftRight_words_drop (w0 :: w1 :: w2 :: w3 :: body) [] hleC
            have hdC : (w0 :: w1 :: w2 :: w3 :: body).drop (4 + 2 * nRulesK + iw0.toNat) =
                (body.drop (2 * nRulesK)).drop iw0.toNat := by
              rw [← List.drop_drop, ← List.drop_drop]; rfl
            simpa [List.append_nil, hdC] using hsh
          rw [hcodeShift]
          have hbwL : body.length = 2 * nRulesK + w3.toNat := by
            rw [hclEq]; exact hbodyLen
          have hremLen :
              Wire.w16 iw1.toNat ≤ ((body.drop (2 * nRulesK)).drop iw0.toNat).length := by
            rw [List.length_drop, List.length_drop, hbwL]; omega
          have hlen33 : Wire.w16 iw1.toNat ≤ 2 ^ 33 := by
            have h16 : Wire.w16 iw1.toNat < 65536 := by
              change iw1.toNat &&& (2 ^ 16 - 1) < 65536
              rw [Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_lt _ (by decide)
            omega
          have hunp := unpackWordsK_take ((body.drop (2 * nRulesK)).drop iw0.toNat) []
            hremLen hlen33
          simp only [List.append_nil] at hunp
          rw [hunp]
        · have hgt : codeLenK < Nat.add iw0.toNat (Wire.w16 iw1.toNat) := by
            rw [← hclEq]
            change w3.toNat < iw0.toNat + Wire.w16 iw1.toNat; omega
          rw [(Wire.natLeK_eq_false_iff _ _).mpr hgt, Wire.condK_false]
          simp only [hcodeBound, ↓reduceIte]
    · have hnotLt : Wire.natLtK ruleId nRulesK = false := by
        cases hb : Wire.natLtK ruleId nRulesK with
        | false => rfl
        | true => exact absurd ((Wire.natLtK_eq_true_iff _ _).mp hb) hlt
      rw [hnotLt, Wire.condK_false]
      have hcondFalse :
          (w0 == Wire.romMagic && w1 == Wire.formatVersion &&
            body.length == 2 * w2.toNat + w3.toNat && decide (ruleId < w2.toNat)) = false := by
        simp [hnrEq, hlt]
      rw [hcondFalse]; rfl
  | false =>
    rw [Wire.condK_false]; dsimp only
    cases hlu : romLookupList romBytes ruleId with
    | none => rfl
    | some pr =>
      exfalso
      unfold romLookupList at hlu
      cases hbw : byteListToWordsLE romBytes with
      | none => rw [hbw] at hlu; simp at hlu
      | some ws =>
        rw [hbw] at hlu
        rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, body⟩⟩⟩⟩ <;>
          try (dsimp only [romLookupWords] at hlu; cases hlu; done)
        dsimp only [romLookupWords] at hlu
        have hofW : Wire.RomHeader.ofWords? #[w0, w1, w2, w3] =
            some { magic := w0, version := w1, nRules := w2, codeWords := w3 } := rfl
        rw [hofW] at hlu; dsimp only at hlu
        by_cases hcond : (w0 == Wire.romMagic && w1 == Wire.formatVersion &&
            body.length == 2 * w2.toNat + w3.toNat && decide (ruleId < w2.toNat)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨hw0M, hw1V⟩, hbodyL⟩, _⟩
          have hwBytes := wordsToByteListLE_of_byteListToWordsLE hbw
          have hf := hdr128_fields_of_words4 w0 w1 w2 w3 body
          rw [hwBytes] at hf
          rcases hf with ⟨f0, f1, f2, f3⟩
          have h0True : Nat.beq w0K 0x52435043 = true :=
            (Wire.nat_beq_true_iff _ _).mpr (by rw [show w0K = _ from f0, hw0M]; rfl)
          have h1True : Nat.beq w1K 1 = true :=
            (Wire.nat_beq_true_iff _ _).mpr (by rw [show w1K = _ from f1, hw1V]; rfl)
          have htotLen : romBytes.length = 4 * totalWordsK := by
            rw [← hwBytes, wordsToByteListLE_length]
            change 4 * (w0 :: w1 :: w2 :: w3 :: body).length = 4 * (4 + (2 * nRulesK + codeLenK))
            have h2 : nRulesK = w2.toNat := f2
            have h3 : codeLenK = w3.toNat := f3
            simp [h2, h3, hbodyL]; omega
          have hsent1 :
              Nat.shiftRight (encodeBytes romBytes) (Nat.mul 32 totalWordsK) = 1 := by
            change (encodeBytes romBytes) >>> (32 * totalWordsK) = 1
            have hmul : 32 * totalWordsK = 8 * (4 * totalWordsK) := by omega
            rw [hmul]
            exact isEncodedBytes_and_byteLen_iff_shiftRight.mp
              ⟨isEncodedBytes_encodeBytes romBytes, (byteLen_encodeBytes romBytes).trans htotLen⟩
          have h2True :
              Nat.beq (Nat.shiftRight (encodeBytes romBytes) (Nat.mul 32 totalWordsK)) 1 = true :=
            (Wire.nat_beq_true_iff _ _).mpr hsent1
          have hAll : hdrOk = true := by
            change Wire.andK (Nat.beq w0K 0x52435043)
              (Wire.andK (Nat.beq w1K 1)
                (Nat.beq (Nat.shiftRight (encodeBytes romBytes) (Nat.mul 32 totalWordsK)) 1)) =
              true
            rw [h0True, h1True, h2True]; rfl
          rw [hAll] at hhdrOk; cases hhdrOk
        · simp [hcond] at hlu

/-- Exact equivalence between `romLookupK` on a valid `SizedBytes` ROM and `romLookupEntry`. -/
public theorem romLookupK_eq_romLookupEntry (rom : SizedBytes) (hval : rom.Valid) (ruleId : Nat) :
    romLookupK rom.n ruleId = romLookupEntry rom.toByteArray ruleId := by
  have hn : rom.n = encodeBytes rom.toList := by
    simpa [SizedBytes.ofList] using (congrArg SizedBytes.n (SizedBytes.ofList_toList hval)).symm
  have hba : ByteArray.mk rom.toList.toArray = rom.toByteArray := by
    rw [← SizedBytes.toByteArray_data_toList rom]
  rw [hn, romLookupK_encodeBytes, hba]

private theorem parseMany_mem_of_some {α σ : Type} (step : σ → Option (α × σ)) :
    ∀ (cnt : Nat) (s s' : σ) (xs : List α),
      parseMany step cnt s = some (xs, s') →
      ∀ x ∈ xs, ∃ s1 s2, step s1 = some (x, s2)
  | 0, _, _, xs, h => by
    dsimp only [parseMany] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro _ hx; cases hx
  | cnt + 1, s, s', xs, h => by
    unfold parseMany at h
    cases hs : step s with
    | none => rw [hs] at h; simp at h
    | some pr1 =>
      rw [hs] at h; rcases pr1 with ⟨y, s1⟩; dsimp only at h
      cases hm : parseMany step cnt s1 with
      | none => rw [hm] at h; simp at h
      | some pr2 =>
        rw [hm] at h; rcases pr2 with ⟨ys, s2⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨s, s1, hs⟩
        · exact parseMany_mem_of_some step cnt s1 s2 ys hm x hmem

private theorem list_all_eq_argsInWf (flag : Bool) (f : Pat → Bool) :
    ∀ (ps : List Pat),
      (∀ p ∈ ps, f p = p.wfIn flag) →
      ps.all f = Pat.wfIn.argsInWf flag ps
  | [], _ => rfl
  | p :: ps, hall => by
    simp only [List.all_cons, Pat.wfIn.argsInWf, hall p (List.mem_cons_self ..),
      list_all_eq_argsInWf flag f ps (fun q hq => hall q (List.mem_cons_of_mem _ hq))]

private theorem list_foldr_eq_maxInList (f : Pat → Nat) :
    ∀ (ps : List Pat),
      (∀ p ∈ ps, f p = p.maxListIdx) →
      ps.foldr (fun p acc => Nat.max (f p) acc) 0 = Pat.maxListIdx.maxInList ps
  | [], _ => rfl
  | p :: ps, hall => by
    simp only [List.foldr_cons, Pat.maxListIdx.maxInList, hall p (List.mem_cons_self ..),
      list_foldr_eq_maxInList f ps (fun q hq => hall q (List.mem_cons_of_mem _ hq))]

private theorem list_foldr_eq_collectList (f : Pat → List Nat) :
    ∀ (ps : List Pat),
      (∀ p ∈ ps, f p = p.collectWilds) →
      ps.foldr (fun p acc => f p ++ acc) [] = Pat.collectWilds.collectList ps
  | [], _ => rfl
  | p :: ps, hall => by
    simp only [List.foldr_cons, Pat.collectWilds.collectList, hall p (List.mem_cons_self ..),
      list_foldr_eq_collectList f ps (fun q hq => hall q (List.mem_cons_of_mem _ hq))]

private theorem patK_eq_of_decompilePatGo :
    ∀ (fuel1 : Nat) (inAppv : Bool) (code rest : List Instr) (p : Pat),
      decompilePatGo fuel1 inAppv code = some (p, rest) →
      ∀ (fuel2 : Nat), fuel1 ≤ fuel2 →
        patWfInK fuel2 inAppv p = p.wfIn inAppv ∧
        patMaxListIdxK fuel2 p = p.maxListIdx ∧
        patCollectWildsK fuel2 p = p.collectWilds
  | 0, _, _, _, _, h => by cases h
  | _ + 1, _, [], _, _, h => by cases h
  | fuel + 1, inAppv, ins :: tail, rest, p, h => by
    intro fuel2 hle
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      have hfLe : fuel ≤ f2 := by omega
      have hguardBranch (hdec : (match decompileGuard ins with
          | some g =>
            match decompilePatGo fuel false tail with
            | some (body, rest') => some (Pat.withGuard g body, rest')
            | none => none
          | none => none) = some (p, rest)) :
          patWfInK (f2 + 1) inAppv p = p.wfIn inAppv ∧
          patMaxListIdxK (f2 + 1) p = p.maxListIdx ∧
          patCollectWildsK (f2 + 1) p = p.collectWilds := by
        cases hg : decompileGuard ins with
        | none => rw [hg] at hdec; simp at hdec
        | some g =>
          rw [hg] at hdec; dsimp only at hdec
          cases hb : decompilePatGo fuel false tail with
          | none => rw [hb] at hdec; simp at hdec
          | some pr =>
            rw [hb] at hdec; rcases pr with ⟨body, rest'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl⟩
            rcases patK_eq_of_decompilePatGo fuel false tail rest' body hb f2 hfLe with
              ⟨hwf, hmax, hwild⟩
            exact ⟨by dsimp only [patWfInK, Pat.wfIn]; rw [hwf],
              by dsimp only [patMaxListIdxK, Pat.maxListIdx]; rw [hmax],
              by dsimp only [patCollectWildsK, Pat.collectWilds]; rw [hwild]⟩
      cases ins with
      | end_ | concl | prem _ => cases h
      | var slot =>
        dsimp only [decompilePatGo] at h
        by_cases h1 : slot < maxTermRegs
        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : (wildSlotBias ≤ slot && slot < wildSlotBias + maxWildSlots) = true
          · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
          · simp [h2] at h
      | app op n =>
        dsimp only [decompilePatGo] at h
        by_cases hn : n < 256
        · simp only [hn, ↓reduceIte] at h
          cases hm : parseMany (decompilePatGo fuel false) n tail with
          | none => rw [hm] at h; simp at h
          | some pr =>
            rw [hm] at h; rcases pr with ⟨args, rest'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hmem := parseMany_mem_of_some (decompilePatGo fuel false) n tail rest' args hm
            have hallWf : ∀ q ∈ args, patWfInK f2 false q = q.wfIn false := fun q hq => by
              rcases hmem q hq with ⟨s1, s2, hs⟩
              exact (patK_eq_of_decompilePatGo fuel false s1 s2 q hs f2 hfLe).1
            have hallMax : ∀ q ∈ args, patMaxListIdxK f2 q = q.maxListIdx := fun q hq => by
              rcases hmem q hq with ⟨s1, s2, hs⟩
              exact (patK_eq_of_decompilePatGo fuel false s1 s2 q hs f2 hfLe).2.1
            have hallWild : ∀ q ∈ args, patCollectWildsK f2 q = q.collectWilds := fun q hq => by
              rcases hmem q hq with ⟨s1, s2, hs⟩
              exact (patK_eq_of_decompilePatGo fuel false s1 s2 q hs f2 hfLe).2.2
            exact ⟨by
                dsimp only [patWfInK, Pat.wfIn]
                rw [list_all_eq_argsInWf false _ args hallWf],
              by dsimp only [patMaxListIdxK, Pat.maxListIdx]
                 rw [list_foldr_eq_maxInList _ args hallMax],
              by dsimp only [patCollectWildsK, Pat.collectWilds]
                 rw [list_foldr_eq_collectList _ args hallWild]⟩
        · simp [hn] at h
      | appv op m se =>
        dsimp only [decompilePatGo] at h
        by_cases hmB : m < 128
        · simp only [hmB, ↓reduceIte] at h
          cases hm : parseMany (decompilePatGo fuel true) m tail with
          | none => rw [hm] at h; simp at h
          | some pr =>
            rw [hm] at h; rcases pr with ⟨items, rest'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hmem := parseMany_mem_of_some (decompilePatGo fuel true) m tail rest' items hm
            have hallWf : ∀ q ∈ items, patWfInK f2 true q = q.wfIn true := fun q hq => by
              rcases hmem q hq with ⟨s1, s2, hs⟩
              exact (patK_eq_of_decompilePatGo fuel true s1 s2 q hs f2 hfLe).1
            have hallMax : ∀ q ∈ items, patMaxListIdxK f2 q = q.maxListIdx := fun q hq => by
              rcases hmem q hq with ⟨s1, s2, hs⟩
              exact (patK_eq_of_decompilePatGo fuel true s1 s2 q hs f2 hfLe).2.1
            have hallWild : ∀ q ∈ items, patCollectWildsK f2 q = q.collectWilds := fun q hq => by
              rcases hmem q hq with ⟨s1, s2, hs⟩
              exact (patK_eq_of_decompilePatGo fuel true s1 s2 q hs f2 hfLe).2.2
            exact ⟨by
                dsimp only [patWfInK, Pat.wfIn]
                rw [list_all_eq_argsInWf true _ items hallWf],
              by dsimp only [patMaxListIdxK, Pat.maxListIdx]
                 rw [list_foldr_eq_maxInList _ items hallMax],
              by dsimp only [patCollectWildsK, Pat.collectWilds]
                 rw [list_foldr_eq_collectList _ items hallWild]⟩
        · simp [hmB] at h
      | list l =>
        dsimp only [decompilePatGo] at h
        by_cases hl : (inAppv && decide (l < maxListRegs)) = true
        · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
        · simp [hl] at h
      | const _ =>
        dsimp only [decompilePatGo] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
      | num r =>
        dsimp only [decompilePatGo] at h
        by_cases hr : r < maxTermRegs
        · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
        · simp [hr] at h
      | numx e =>
        dsimp only [decompilePatGo] at h
        by_cases he : exprWf e = true
        · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
        · simp [he] at h
      | bvlit rv rw =>
        dsimp only [decompilePatGo] at h
        by_cases hb : (decide (rv < maxTermRegs) && decide (rw < maxNumRegs)) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
        · simp [hb] at h
      | bvx _ e1 e2 =>
        dsimp only [decompilePatGo] at h
        by_cases hb : (exprWf e1 && exprWf e2) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
        · simp [hb] at h
      | sort _ _ => exact hguardBranch h
      | numv _ _ => exact hguardBranch h
      | width _ _ => exact hguardBranch h
      | gnum _ _ _ => exact hguardBranch h
      | glit _ _ _ => exact hguardBranch h

private theorem patK_eq_of_decompilePremsGo :
    ∀ (fuel1 idx : Nat) (code rest : List Instr) (ps : List Pat),
      decompilePremsGo fuel1 idx code = some (ps, rest) →
      ∀ (fuel2 : Nat), fuel1 ≤ fuel2 →
        ∀ p ∈ ps,
          patWfInK fuel2 false p = p.wfIn false ∧
          patMaxListIdxK fuel2 p = p.maxListIdx ∧
          patCollectWildsK fuel2 p = p.collectWilds
  | 0, _, _, _, _, h => by cases h
  | _ + 1, _, [], _, ps, h => by
    dsimp only [decompilePremsGo] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro _ _ _ hp; cases hp
  | fuel + 1, idx, ins :: tail, rest, ps, h => by
    intro fuel2 hle p hp
    cases ins with
    | prem k =>
      dsimp only [decompilePremsGo] at h
      by_cases hk : (k == idx) = true
      · simp only [hk, ↓reduceIte] at h
        cases hp1 : decompilePatGo fuel false tail with
        | none => rw [hp1] at h; simp at h
        | some pr1 =>
          rw [hp1] at h; rcases pr1 with ⟨pFirst, rest1⟩; dsimp only at h
          cases hp2 : decompilePremsGo fuel (idx + 1) rest1 with
          | none => rw [hp2] at h; simp at h
          | some pr2 =>
            rw [hp2] at h; rcases pr2 with ⟨psTail, rest2⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hfLe : fuel ≤ fuel2 := by omega
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact patK_eq_of_decompilePatGo fuel false tail rest1 p hp1 fuel2 hfLe
            · exact patK_eq_of_decompilePremsGo fuel (idx + 1) rest1 rest2 psTail hp2
                fuel2 hfLe p hmem
      · simp [hk] at h
    | _ =>
      dsimp only [decompilePremsGo] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      cases hp

private theorem decompileRuleInstrsK_eq_and_nList (code : List Instr) :
    decompileRuleInstrsK code = decompileRuleInstrs code ∧
    ∀ r, decompileRuleInstrs code = some r →
      ruleNListK (code.length + 1) r = r.nList := by
  cases code with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons first rest =>
    cases first <;> try (exact ⟨rfl, fun _ h => by cases h⟩)
    let fuel := (Instr.concl :: rest).length + 1
    unfold decompileRuleInstrsK decompileRuleInstrs
    dsimp only
    cases hc : decompilePatGo fuel false rest with
    | none => exact ⟨rfl, fun _ h => by simp at h⟩
    | some pr1 =>
      rcases pr1 with ⟨concl, rest1⟩; dsimp only
      cases hp : decompilePremsGo fuel 0 rest1 with
      | none => exact ⟨rfl, fun _ h => by simp at h⟩
      | some pr2 =>
        rcases pr2 with ⟨prems, rest2⟩; dsimp only
        cases hg : decompileGuardsEnd rest2 with
        | none => exact ⟨rfl, fun _ h => by simp at h⟩
        | some guards =>
          dsimp only
          let r0 : Rule := { concl := concl, prems := prems, guards := guards }
          rcases patK_eq_of_decompilePatGo fuel false rest rest1 concl hc fuel (Nat.le_refl _)
            with ⟨hcWf, hcMax, hcWild⟩
          have hpAll := patK_eq_of_decompilePremsGo fuel 0 rest1 rest2 prems hp fuel (Nat.le_refl _)
          have hpremsWf : prems.all (patWfInK fuel false) = prems.all Pat.wf := by
            rw [List.all_eq, List.all_eq]
            apply decide_eq_decide.mpr
            constructor <;> intro hall q hq <;>
              simpa [Pat.wf, (hpAll q hq).1] using hall q hq
          have hnListEq : ruleNListK fuel r0 = r0.nList := by
            unfold ruleNListK Rule.nList
            dsimp only [r0]
            rw [hcMax]
            have hfold : ∀ (ps : List Pat) (acc : Nat),
                (∀ q ∈ ps, patMaxListIdxK fuel q = q.maxListIdx) →
                ps.foldl (fun a q => Nat.max a (patMaxListIdxK fuel q)) acc =
                  ps.foldl (fun a q => Nat.max a q.maxListIdx) acc := by
              intro ps
              induction ps with
              | nil => intros; rfl
              | cons q qs ih =>
                intro acc hqAll
                simp only [List.foldl_cons, hqAll q (List.mem_cons_self ..)]
                exact ih _ (fun x hx => hqAll x (List.mem_cons_of_mem _ hx))
            exact hfold prems concl.maxListIdx (fun q hq => (hpAll q hq).2.1)
          have hwildMap :
              prems.map (patCollectWildsK fuel) = prems.map Pat.collectWilds :=
            List.map_congr_left (fun q hq => (hpAll q hq).2.2)
          have hwfEq : ruleWfK fuel r0 = r0.wf := by
            unfold ruleWfK Rule.wf Rule.allWilds
            have hcWf' : patWfInK fuel false concl = concl.wf := hcWf
            dsimp only [r0] at hnListEq ⊢
            rw [hcWf', hpremsWf, hnListEq, hcWild, hwildMap]
          change (if ruleWfK fuel r0 = true then some r0 else none) =
              (if r0.wf = true then some r0 else none) ∧
            ∀ r, (if r0.wf = true then some r0 else none) = some r →
              ruleNListK fuel r = r.nList
          rw [hwfEq]
          refine ⟨rfl, fun r hr => ?_⟩
          by_cases hw : r0.wf = true
          · simp only [hw, ↓reduceIte, Option.some.injEq] at hr
            subst hr
            exact hnListEq
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hr
            cases hr

/-- Exact equivalence between `decodeRuleK (encodeBytes romBytes)` and `decodeRomRule`
(`<= std3`). -/
public theorem decodeRuleK_encodeBytes (romBytes : List UInt8) (ruleId : Nat) :
    decodeRuleK (encodeBytes romBytes) ruleId =
      decodeRomRule (ByteArray.mk romBytes.toArray) ruleId := by
  unfold decodeRuleK decodeRomRule decodeRuleFromEntry
  rw [romLookupK_encodeBytes]
  cases romLookupEntry (ByteArray.mk romBytes.toArray) ruleId with
  | none => rfl
  | some pr =>
    rcases pr with ⟨rmeta, ruleWords⟩; dsimp only
    cases decodeInstrsWords ruleWords with
    | none => rfl
    | some inss =>
      dsimp only
      rcases decompileRuleInstrsK_eq_and_nList inss with ⟨hdecEq, hnlEq⟩
      rw [hdecEq]
      cases h : decompileRuleInstrs inss with
      | none => rfl
      | some r =>
        dsimp only
        rw [hnlEq r h]

/-- **Main `decodeRuleK` soundness & completeness theorem** (`<= std3`):
for any valid `rom : SizedBytes` and rule index `ruleId`, `decodeRuleK rom.n ruleId` equals
`decodeRomRule rom.toByteArray ruleId`. -/
public theorem decodeRuleK_eq_decodeRomRule (rom : SizedBytes) (hval : rom.Valid) (ruleId : Nat) :
    decodeRuleK rom.n ruleId = decodeRomRule rom.toByteArray ruleId := by
  unfold decodeRuleK decodeRomRule decodeRuleFromEntry
  rw [romLookupK_eq_romLookupEntry rom hval ruleId]
  cases romLookupEntry rom.toByteArray ruleId with
  | none => rfl
  | some pr =>
    rcases pr with ⟨rmeta, ruleWords⟩; dsimp only
    cases decodeInstrsWords ruleWords with
    | none => rfl
    | some inss =>
      dsimp only
      rcases decompileRuleInstrsK_eq_and_nList inss with ⟨hdecEq, hnlEq⟩
      rw [hdecEq]
      cases h : decompileRuleInstrs inss with
      | none => rfl
      | some r =>
        dsimp only
        rw [hnlEq r h]

private theorem wordsLittleEndianSeq_eq :
    ∀ (ws : List UInt32), wordsLittleEndianSeq ws = littleEndian (wordsToByteListLE ws)
  | [] => rfl
  | w :: ws => by
    unfold wordsLittleEndianSeq wordsToByteListLE
    rw [littleEndian_append, Wire.u32ToBytesLE_length, Wire.littleEndian_u32ToBytesLE,
      wordsLittleEndianSeq_eq ws]
    change w.toNat + (littleEndian (wordsToByteListLE ws) <<< 32) =
      w.toNat + 2 ^ 32 * littleEndian (wordsToByteListLE ws)
    rw [Nat.shiftLeft_eq, Nat.mul_comm]

private theorem wordsLittleEndianDac_eq :
    ∀ (d : Nat) (ws : List UInt32),
      wordsLittleEndianDac d ws = littleEndian (wordsToByteListLE ws)
  | 0, ws => wordsLittleEndianSeq_eq ws
  | _ + 1, [] => rfl
  | _ + 1, [w] => by
    dsimp only [wordsLittleEndianDac, wordsToByteListLE]
    change w.toNat = littleEndian (Wire.u32ToBytesLE w ++ [])
    rw [List.append_nil, Wire.littleEndian_u32ToBytesLE]
  | d + 1, w0 :: w1 :: rest => by
    let ws := w0 :: w1 :: rest
    let mid := Nat.shiftRight ws.length 1
    change Nat.add (wordsLittleEndianDac d (ws.take mid))
      (Nat.shiftLeft (wordsLittleEndianDac d (ws.drop mid)) (Nat.mul 32 mid)) =
      littleEndian (wordsToByteListLE ws)
    rw [wordsLittleEndianDac_eq d (ws.take mid), wordsLittleEndianDac_eq d (ws.drop mid)]
    have hsplit : ws = ws.take mid ++ ws.drop mid := (List.take_append_drop mid ws).symm
    conv => rhs; rw [hsplit, wordsToByteListLE_append, littleEndian_append]
    have hmidLe : mid ≤ ws.length := by
      change ws.length >>> 1 ≤ ws.length
      rw [Nat.shiftRight_eq_div_pow]; omega
    have htkLen : 8 * (wordsToByteListLE (ws.take mid)).length = 32 * mid := by
      rw [wordsToByteListLE_length, List.length_take_of_le hmidLe]; omega
    rw [htkLen]
    change _ + (_ <<< (32 * mid)) = _ + 2 ^ (32 * mid) * _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]

public theorem encodeWordsSizedFast_eq_ofList (ws : List UInt32) :
    encodeWordsSizedFast ws = SizedBytes.ofList (wordsToByteListLE ws) := by
  unfold encodeWordsSizedFast SizedBytes.ofList encodeBytes
  rw [wordsLittleEndianDac_eq 16 ws, wordsToByteListLE_length]
  change (⟨4 * ws.length,
      littleEndian (wordsToByteListLE ws) + (1 <<< (32 * ws.length))⟩ : SizedBytes) =
    ⟨4 * ws.length, littleEndian (wordsToByteListLE ws) + 2 ^ (8 * (4 * ws.length))⟩
  have hmul : 8 * (4 * ws.length) = 32 * ws.length := by omega
  rw [hmul, Nat.shiftLeft_eq, Nat.one_mul]

/-- Single-rule `SizedBytes` kernel decoder round-trip (`<= std3`). -/
public theorem decodeSizedRuleK_encodeSized (r : Rule) (hwf : r.wf = true)
    (hbound : (encodeInstrsWords (compileRuleInstrs r)).length ≤ 4294967295) :
    decodeSizedRuleK (encodeSized r) = some r := by
  unfold encodeSized
  rw [encodeWordsSizedFast_eq_ofList]
  change decodeSizedRuleK (SizedBytes.ofList (encode r)) = some r
  unfold decodeSizedRuleK SizedBytes.ofList
  dsimp only
  let ws := encodeInstrsWords (compileRuleInstrs r)
  have hlen4 : (encode r).length = 4 * ws.length := wordsToByteListLE_length ws
  have halign : Nat.beq (Nat.land (encode r).length 3) 0 = true := by
    rw [hlen4]
    apply (Wire.nat_beq_true_iff _ _).mpr
    change (4 * ws.length) &&& (2 ^ 2 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hsent :
      Nat.beq (Nat.shiftRight (encodeBytes (encode r)) (Nat.mul 8 (encode r).length)) 1 = true :=
    (Wire.nat_beq_true_iff _ _).mpr (SizedBytes.ofList_valid (encode r))
  have hnw : Nat.shiftRight (encode r).length 2 = ws.length := by
    change (encode r).length >>> 2 = ws.length
    rw [Nat.shiftRight_eq_div_pow, hlen4]; omega
  have hbnd : Wire.natLeK ws.length 4294967295 = true :=
    (Wire.natLeK_eq_true_iff _ _).mpr hbound
  have hcond :
      Wire.andK (Nat.beq (Nat.land (encode r).length 3) 0)
        (Wire.andK
          (Nat.beq (Nat.shiftRight (encodeBytes (encode r)) (Nat.mul 8 (encode r).length)) 1)
          (Wire.natLeK (Nat.shiftRight (encode r).length 2) 4294967295)) = true := by
    rw [halign, hsent, hnw, hbnd]; rfl
  rw [hcond, Wire.condK_true, hnw]
  have hws33 : ws.length ≤ 2 ^ 33 := Nat.le_trans hbound (by decide)
  have hunp : unpackWordsK ws.length (encodeBytes (encode r)) = ws := by
    simpa [encode, ws, List.take_length] using
      unpackWordsK_take ws [] (Nat.le_refl ws.length) hws33
  rw [hunp]
  have hdecW : decodeInstrsWords ws = some (compileRuleInstrs r) :=
    decodeInstrsWords_encodeInstrsWords (compileRuleInstrs r) (compileRuleInstrs_wordWf hwf)
  rw [hdecW]; dsimp only
  rw [(decompileRuleInstrsK_eq_and_nList (compileRuleInstrs r)).1]
  exact decompileRuleInstrs_compileRuleInstrs r hwf

public theorem patTheoryWfPure_eq :
    ∀ (p : Pat), patTheoryWfPure p = p.theoryWf
  | .var _ | .wild _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ | .list _ => by
    dsimp only [patTheoryWfPure]; unfold Pat.theoryWf; rfl
  | .withGuard _ body => by
    dsimp only [patTheoryWfPure]; unfold Pat.theoryWf
    exact patTheoryWfPure_eq body
  | .const c => by
    dsimp only [patTheoryWfPure]; unfold Pat.theoryWf
    cases NodeOp.ofUInt16? c <;> rfl
  | .app op args => by
    dsimp only [patTheoryWfPure]; unfold Pat.theoryWf
    rw [listTheoryWfPure_eq args]
    cases NodeOp.ofUInt16? op <;> rfl
  | .appv op se items => by
    dsimp only [patTheoryWfPure]; unfold Pat.theoryWf
    rw [listTheoryWfPure_eq items]
    cases NodeOp.ofUInt16? op <;> rfl
where
  listTheoryWfPure_eq : ∀ (ps : List Pat),
      patTheoryWfPure.listTheoryWfPure ps = ps.all Pat.theoryWf
    | [] => rfl
    | p :: ps => by
      dsimp only [patTheoryWfPure.listTheoryWfPure]
      rw [List.all_cons, patTheoryWfPure_eq p, listTheoryWfPure_eq ps]

public theorem ruleTheoryWfPure_eq (r : Rule) : ruleTheoryWfPure r = r.theoryWf := by
  simp only [ruleTheoryWfPure, Rule.theoryWf, patTheoryWfPure_eq,
    patTheoryWfPure_eq.listTheoryWfPure_eq]

/-- Convert a `Sem.VerifiedRule` into a `CertifiedRule`. -/
@[expose] public def CertifiedRule.ofVerified (vr : VerifiedRule) : CertifiedRule :=
  { rule := vr.rule
    wf := vr.wf
    theoryWf := (ruleTheoryWfPure_eq vr.rule).trans vr.theoryWf
    sound := vr.sound }

public instance : RareRomEntry VerifiedRule := ⟨CertifiedRule.ofVerified⟩

/-- For any `rom : SizedBytes`, `RomBytesSound rom.toList` coincides with
`SemRomSound rom.toByteArray`. -/
public theorem romBytesSound_toList_iff (rom : SizedBytes) :
    RomBytesSound rom.toList ↔ SemRomSound rom.toByteArray := by
  unfold RomBytesSound SemRomSound
  have hba : ByteArray.mk rom.toList.toArray = rom.toByteArray := by
    rw [← SizedBytes.toByteArray_data_toList rom]
  have hlu (k : Nat) : romLookupList rom.toList k = romLookupEntry rom.toByteArray k := by
    rw [← hba]; rfl
  simp only [hba, hlu, ruleTheoryWfPure_eq]

/-- **Ruling 4 `RomBytesSound` characterization** (`<= std3`, `#assert_std3`-clean):
`RomBytesSound rom` holds iff every entry `(rmeta, code)` returned by `romEntry rom k` decodes
via `Rare.decode code = some r` to a well-formed, metadata-consistent, theory-sound `Rule`. -/
public theorem romBytesSound_iff (rom : List UInt8) :
    RomBytesSound rom ↔
      ∀ (k : Nat) (rmeta : RomEntryMeta) (code : List UInt8),
        romEntry rom k = some (rmeta, code) →
        ∃ r : Rule,
          decode code = some r ∧
          r.nPrem = rmeta.nPrem ∧
          r.nList = rmeta.nList ∧
          r.wf = true ∧
          ruleTheoryWfPure r = true ∧
          r.Sound := by
  unfold RomBytesSound
  constructor
  · intro h k rmeta code hentry
    unfold romEntry at hentry
    cases hlu : romLookupList rom k with
    | none => rw [hlu] at hentry; simp at hentry
    | some pr =>
      rw [hlu] at hentry
      rcases pr with ⟨rmeta', ruleWords⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hentry
      obtain ⟨rfl, rfl⟩ := hentry
      rcases h k rmeta' ruleWords hlu with ⟨r, hdecRom, hwf, htwf, hsnd⟩
      unfold decodeRomRule romLookupEntry bytesToWordsLE at hdecRom
      change (match (match byteListToWordsLE rom with
          | some ws => romLookupWords ws k | none => none) with
        | some (rmeta, ruleWords) => _ | none => none) = some r at hdecRom
      rw [show (match byteListToWordsLE rom with | some ws => romLookupWords ws k | none => none) =
        romLookupList rom k from rfl, hlu] at hdecRom
      dsimp only at hdecRom
      unfold decode
      rw [byteListToWordsLE_wordsToByteListLE]; dsimp only
      cases h1 : decodeInstrsWords ruleWords with
      | none => rw [h1] at hdecRom; simp at hdecRom
      | some inss =>
        rw [h1] at hdecRom; dsimp only at hdecRom
        cases h2 : decompileRuleInstrs inss with
        | none => rw [h2] at hdecRom; simp at hdecRom
        | some r' =>
          rw [h2] at hdecRom; dsimp only at hdecRom
          by_cases hmeta : (r'.nPrem == rmeta'.nPrem && r'.nList == rmeta'.nList) = true
          · rw [hmeta] at hdecRom
            simp only [↓reduceIte, Option.some.injEq] at hdecRom
            subst hdecRom
            simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
            exact ⟨r', h2, hmeta.1, hmeta.2, hwf, htwf, hsnd⟩
          · simp [hmeta] at hdecRom
  · intro h k rmeta ruleWords hlu
    have hentry : romEntry rom k = some (rmeta, wordsToByteListLE ruleWords) := by
      dsimp only [romEntry]; rw [hlu]
    rcases h k rmeta (wordsToByteListLE ruleWords) hentry with
      ⟨r, hdec, hnp, hnl, hwf, htwf, hsnd⟩
    refine ⟨r, ?_, hwf, htwf, hsnd⟩
    unfold decodeRomRule
    have hluEq : romLookupEntry (ByteArray.mk rom.toArray) k = romLookupList rom k := rfl
    rw [hluEq, hlu]; dsimp only
    unfold decode at hdec
    rw [byteListToWordsLE_wordsToByteListLE] at hdec; dsimp only at hdec
    cases h1 : decodeInstrsWords ruleWords with
    | none => rw [h1] at hdec; simp at hdec
    | some inss =>
      rw [h1] at hdec; dsimp only at hdec ⊢
      rw [hdec]; dsimp only
      simp [hnp, hnl]

private theorem ruleId_lt_of_romLookupK {romN ruleId nRules : Nat}
    {rmeta : RomEntryMeta} {ruleWords : List UInt32}
    (hhdr : romHeaderNRulesK romN = some nRules)
    (hlu : romLookupK romN ruleId = some (rmeta, ruleWords)) :
    ruleId < nRules := by
  unfold romHeaderNRulesK at hhdr
  unfold romLookupK at hlu
  cases hinfo : romHeaderInfoK romN with
  | none => rw [hinfo] at hhdr; cases hhdr
  | some info =>
    rw [hinfo] at hhdr hlu
    dsimp only at hhdr hlu
    injection hhdr with hnEq
    subst hnEq
    by_cases hlt : ruleId < info.1
    · exact hlt
    · have hfalse : Wire.natLtK ruleId info.1 = false := by
        cases hb : Wire.natLtK ruleId info.1 with
        | false => rfl
        | true => exact absurd ((Wire.natLtK_eq_true_iff _ _).mp hb) hlt
      rw [hfalse, Wire.condK_false] at hlu
      cases hlu

/-- Algebraic `Rom.RomSound` transfer theorem (`<= std3`) for `encodeRom`. -/
public theorem encodeRom_romSound {V : Type} (alg : Algebra V) (Holds : V → Prop)
    {rules : List Rule} {rom : ByteArray}
    (henc : encodeRom rules = some rom)
    (hrules : ∀ r ∈ rules, r.wf = true ∧ RuleSound alg Holds r) :
    RomSound alg Holds rom := by
  intro ruleId rmeta ruleWords hlu
  have hk : ruleId < rules.length := by
    unfold encodeRom at henc
    by_cases hrlen : rules.length < 4294967296
    · simp only [hrlen, ↓reduceIte] at henc
      cases hsec : buildRomSections 0 rules with
      | none => rw [hsec] at henc; cases henc
      | some pr =>
        rw [hsec] at henc; rcases pr with ⟨idxWords, codeWords⟩; dsimp only at henc
        by_cases hclen : codeWords.length < 4294967296
        · simp only [hclen, ↓reduceIte, Option.some.injEq] at henc; subst henc
          let hdr : Wire.RomHeader :=
            { magic := Wire.romMagic, version := Wire.formatVersion,
              nRules := UInt32.ofNat rules.length, codeWords := UInt32.ofNat codeWords.length }
          unfold romLookupEntry at hlu
          rw [bytesToWordsLE_wordsToBytesLE] at hlu
          change romLookupWords
            (Wire.romMagic :: Wire.formatVersion :: UInt32.ofNat rules.length ::
              UInt32.ofNat codeWords.length :: (idxWords ++ codeWords)) ruleId = _ at hlu
          dsimp only [romLookupWords] at hlu
          have hofW : Wire.RomHeader.ofWords?
              #[Wire.romMagic, Wire.formatVersion, UInt32.ofNat rules.length,
                UInt32.ofNat codeWords.length] = some hdr := rfl
          rw [hofW] at hlu; dsimp only at hlu
          have hnr : hdr.nRules.toNat = rules.length := u32_toNat_ofNat hrlen
          by_cases hlt : ruleId < rules.length
          · exact hlt
          · have hnot : decide (ruleId < hdr.nRules.toNat) = false := by
              rw [hnr]; exact decide_eq_false hlt
            simp [hnot] at hlu
        · simp [hclen] at henc
    · simp [hrlen] at henc
  rcases hrules rules[ruleId] (List.getElem_mem hk) with ⟨hwf, hsnd⟩
  exact ⟨rules[ruleId], decodeRomRule_encodeRom henc ruleId hk hwf, hsnd⟩

/-- Algebraic `Rom.RomSound` assembly directly from kernel-fast `decodeRuleK` (`<= std3`). -/
public theorem romSound_of_decodeRuleK {V : Type} (alg : Algebra V) (Holds : V → Prop)
    (rom : SizedBytes) (nRules : Nat)
    (hval : rom.Valid)
    (hhdr : romHeaderNRulesK rom.n = some nRules)
    (hrules : ∀ k < nRules, ∃ r, decodeRuleK rom.n k = some r ∧ RuleSound alg Holds r) :
    RomSound alg Holds rom.toByteArray := by
  intro ruleId rmeta ruleWords hlu
  rw [← romLookupK_eq_romLookupEntry rom hval ruleId] at hlu
  have hk : ruleId < nRules := ruleId_lt_of_romLookupK hhdr hlu
  rcases hrules ruleId hk with ⟨r, hdecK, hsnd⟩
  rw [decodeRuleK_eq_decodeRomRule rom hval ruleId] at hdecK
  exact ⟨r, hdecK, hsnd⟩

private theorem allCertifiedRulesMatchK_get {α : Type} [RareRomEntry α] {romN : Nat} :
    ∀ (xs : List α) (base idx : Nat) (hidx : idx < xs.length),
      AllCertifiedRulesMatchK romN base xs →
      decodeRuleK romN (base + idx) = some (RareRomEntry.toCertified (xs[idx]'hidx)).rule
  | [], _, _, hidx, _ => by simp at hidx
  | _ :: _, base, 0, _, hall => by
    rw [Nat.add_zero]
    exact hall.1
  | _ :: rest, base, idx + 1, hidx, hall => by
    have hidx' : idx < rest.length := Nat.lt_of_succ_lt_succ hidx
    have h1 := allCertifiedRulesMatchK_get rest (base + 1) idx hidx' hall.2
    rwa [show base + 1 + idx = base + (idx + 1) by omega] at h1

/-- Assemble `RomBytesSound rom.toList` in `O(|xs|)` kernel steps via `decodeRuleK`
(`<= std3`, `#assert_std3`-clean). -/
public theorem romBytesSound_of_allCertifiedRulesMatchK {α : Type} [RareRomEntry α]
    (rom : SizedBytes) (xs : List α) (nRules : Nat)
    (hval : rom.Valid)
    (hhdr : romHeaderNRulesK rom.n = some nRules)
    (hlen : xs.length = nRules)
    (hall : AllCertifiedRulesMatchK rom.n 0 xs) :
    RomBytesSound rom.toList := by
  intro ruleId rmeta ruleWords hlu
  have hba : ByteArray.mk rom.toList.toArray = rom.toByteArray := by
    rw [← SizedBytes.toByteArray_data_toList rom]
  have hluBa : romLookupEntry rom.toByteArray ruleId = some (rmeta, ruleWords) := by
    rw [← hba]; exact hlu
  rw [← romLookupK_eq_romLookupEntry rom hval ruleId] at hluBa
  have hk : ruleId < xs.length := by
    rw [hlen]; exact ruleId_lt_of_romLookupK hhdr hluBa
  let cr := RareRomEntry.toCertified (xs[ruleId]'hk)
  have hdecK : decodeRuleK rom.n ruleId = some cr.rule := by
    simpa [cr] using allCertifiedRulesMatchK_get xs 0 ruleId hk hall
  rw [decodeRuleK_eq_decodeRomRule rom hval ruleId, ← hba] at hdecK
  exact ⟨cr.rule, hdecK, cr.wf, cr.theoryWf, cr.sound⟩

/-- Assemble `SemRomSound rom.toByteArray` from `AllCertifiedRulesMatchK` (`<= std3`). -/
public theorem semRomSound_of_allCertifiedRulesMatchK {α : Type} [RareRomEntry α]
    (rom : SizedBytes) (xs : List α) (nRules : Nat)
    (hval : rom.Valid)
    (hhdr : romHeaderNRulesK rom.n = some nRules)
    (hlen : xs.length = nRules)
    (hall : AllCertifiedRulesMatchK rom.n 0 xs) :
    SemRomSound rom.toByteArray :=
  (romBytesSound_toList_iff rom).mp
    (romBytesSound_of_allCertifiedRulesMatchK rom xs nRules hval hhdr hlen hall)

private theorem emptyRomBytes_sound : RomBytesSound emptyRomBytes := by
  intro ruleId rmeta ruleWords hlu
  unfold romLookupList emptyRomBytes emptyRomWords at hlu
  rw [byteListToWordsLE_wordsToByteListLE] at hlu
  dsimp only [romLookupWords, Wire.RomHeader.ofWords?] at hlu
  cases hlu

/-- Validity of `encodeCertifiedRomSized xs` (`<= std3`, `#assert_std3`-clean). -/
public theorem encodeCertifiedRomSized_valid {α : Type} [RareRomEntry α] (xs : List α) :
    (encodeCertifiedRomSized xs).Valid := by
  unfold encodeCertifiedRomSized
  rw [encodeWordsSizedFast_eq_ofList]
  exact SizedBytes.ofList_valid _

private theorem ruleId_lt_of_encodeRom_words {rules : List Rule} {rom : ByteArray}
    {ruleId : Nat} {rmeta : RomEntryMeta} {ruleWords : List UInt32}
    (henc : encodeRom rules = some rom)
    (hlu : romLookupEntry rom ruleId = some (rmeta, ruleWords)) :
    ruleId < rules.length := by
  unfold encodeRom at henc
  by_cases hrlen : rules.length < 4294967296
  · simp only [hrlen, ↓reduceIte] at henc
    cases hsec : buildRomSections 0 rules with
    | none => rw [hsec] at henc; cases henc
    | some pr =>
      rw [hsec] at henc; rcases pr with ⟨idxWords, codeWords⟩; dsimp only at henc
      by_cases hclen : codeWords.length < 4294967296
      · simp only [hclen, ↓reduceIte, Option.some.injEq] at henc; subst henc
        let hdr : Wire.RomHeader :=
          { magic := Wire.romMagic, version := Wire.formatVersion,
            nRules := UInt32.ofNat rules.length, codeWords := UInt32.ofNat codeWords.length }
        unfold romLookupEntry at hlu
        rw [bytesToWordsLE_wordsToBytesLE] at hlu
        change romLookupWords
          (Wire.romMagic :: Wire.formatVersion :: UInt32.ofNat rules.length ::
            UInt32.ofNat codeWords.length :: (idxWords ++ codeWords)) ruleId = _ at hlu
        dsimp only [romLookupWords] at hlu
        have hofW : Wire.RomHeader.ofWords?
            #[Wire.romMagic, Wire.formatVersion, UInt32.ofNat rules.length,
              UInt32.ofNat codeWords.length] = some hdr := rfl
        rw [hofW] at hlu; dsimp only at hlu
        have hnr : hdr.nRules.toNat = rules.length := u32_toNat_ofNat hrlen
        by_cases hlt : ruleId < rules.length
        · exact hlt
        · have hnot : decide (ruleId < hdr.nRules.toNat) = false := by
            rw [hnr]; exact decide_eq_false hlt
          simp [hnot] at hlu
      · simp [hclen] at henc
  · simp [hrlen] at henc

/-- `RomBytesSound` of `(encodeCertifiedRomSized xs).toList` (`<= std3`, `#assert_std3`-clean). -/
public theorem encodeCertifiedRomSized_sound {α : Type} [RareRomEntry α] (xs : List α) :
    RomBytesSound (encodeCertifiedRomSized xs).toList := by
  have htl : (encodeCertifiedRomSized xs).toList =
      encodeRomBytes (xs.map fun x => (RareRomEntry.toCertified x).rule) := by
    unfold encodeCertifiedRomSized
    rw [encodeWordsSizedFast_eq_ofList, SizedBytes.toList_ofList]; rfl
  rw [htl]
  let rules := xs.map fun x => (RareRomEntry.toCertified x).rule
  change RomBytesSound (encodeRomBytes rules)
  unfold encodeRomBytes encodeRomWords
  by_cases hrlen : rules.length < 4294967296
  · simp only [hrlen, ↓reduceIte]
    cases hsec : buildRomSections 0 rules with
    | none => exact emptyRomBytes_sound
    | some pr =>
      rcases pr with ⟨idxWords, codeWords⟩; dsimp only
      by_cases hclen : codeWords.length < 4294967296
      · simp only [hclen, ↓reduceIte]
        intro ruleId rmeta ruleWords hlu
        let romBa := ByteArray.mk
          (wordsToByteListLE
            (Wire.romMagic :: Wire.formatVersion :: UInt32.ofNat rules.length ::
              UInt32.ofNat codeWords.length :: (idxWords ++ codeWords))).toArray
        have henc : encodeRom rules = some romBa := by
          unfold encodeRom
          simp only [hrlen, ↓reduceIte, hsec, hclen, wordsToBytesLE]; rfl
        have hluBa : romLookupEntry romBa ruleId = some (rmeta, ruleWords) := hlu
        have hk : ruleId < rules.length := ruleId_lt_of_encodeRom_words henc hluBa
        have hkX : ruleId < xs.length := by simpa [rules] using hk
        let cr := RareRomEntry.toCertified (xs[ruleId]'hkX)
        have hwf : (rules[ruleId]'hk).wf = true := by simpa [rules, cr] using cr.wf
        have hdec := decodeRomRule_encodeRom henc ruleId hk hwf
        refine ⟨rules[ruleId]'hk, hdec, hwf, ?_, ?_⟩
        · simpa [rules, cr] using cr.theoryWf
        · simpa [rules, cr] using cr.sound
      · simp only [hclen, ↓reduceIte]; exact emptyRomBytes_sound
  · simp only [hrlen, ↓reduceIte]; exact emptyRomBytes_sound

/-- `SemRomSound` of `(encodeCertifiedRomSized xs).toByteArray` (`<= std3`). -/
public theorem encodeCertifiedRomSized_semSound {α : Type} [RareRomEntry α] (xs : List α) :
    SemRomSound (encodeCertifiedRomSized xs).toByteArray :=
  (romBytesSound_toList_iff (encodeCertifiedRomSized xs)).mp
    (encodeCertifiedRomSized_sound xs)

public section

/-- Declarative macros building `#assert_std3`-clean `CertifiedRewriteRule` & `CertifiedRule`s. -/
macro "rare_pure_theory_wf" : tactic =>
  `(tactic| (
    dsimp only [
      rewriteTheoryWfPure, ruleTheoryWfPure, patTheoryWfPure, patTheoryWfPure.listTheoryWfPure,
      Dsl.mkRule, Dsl.mkRewriteRule,
      Dsl.pvar, Dsl.pwild, Dsl.plist, Dsl.pnum, Dsl.pnumx, Dsl.pbvlit, Dsl.pbvx,
      Dsl.pguard, Dsl.withBvWidth, Dsl.withNumv,
      Dsl.bvxVal, Dsl.bvxZero, Dsl.bvxOnes, Dsl.bvxPow2, Dsl.bvxNegPow2, Dsl.papp, Dsl.pappv,
      Dsl.pTrue, Dsl.pFalse, Dsl.pNot, Dsl.pImp, Dsl.pAnd2, Dsl.pOr2, Dsl.pXor2,
      Dsl.pEq, Dsl.pDistinct, Dsl.pIte, Dsl.pAndV, Dsl.pOrV, Dsl.pXorV,
      Dsl.pBvNot, Dsl.pBvNeg, Dsl.pBvNego, Dsl.pBvAnd2, Dsl.pBvOr2, Dsl.pBvXor2,
      Dsl.pBvAdd2, Dsl.pBvMul2, Dsl.pBvNand, Dsl.pBvNor, Dsl.pBvXnor, Dsl.pBvSub,
      Dsl.pBvUdiv, Dsl.pBvUrem, Dsl.pBvSdiv, Dsl.pBvSrem, Dsl.pBvSmod,
      Dsl.pBvShl, Dsl.pBvLshr, Dsl.pBvAshr, Dsl.pBvComp, Dsl.pBvConcat, Dsl.pBvExtract,
      Dsl.pBvZeroExt, Dsl.pBvSignExt, Dsl.pBvRepeat, Dsl.pBvRotL, Dsl.pBvRotR,
      Dsl.pIntToBv, Dsl.pUbvToInt, Dsl.pSbvToInt,
      Dsl.pBvUlt, Dsl.pBvUle, Dsl.pBvUgt, Dsl.pBvUge,
      Dsl.pBvSlt, Dsl.pBvSle, Dsl.pBvSgt, Dsl.pBvSge,
      Dsl.pBvAndV, Dsl.pBvOrV, Dsl.pBvXorV, Dsl.pBvAddV, Dsl.pBvMulV,
      Dsl.pIntNeg, Dsl.pIntAbs, Dsl.pIntPow2, Dsl.pIntLog2, Dsl.pIntIsPow2,
      Dsl.pIntAdd2, Dsl.pIntSub, Dsl.pIntMul2, Dsl.pIntDivTotal, Dsl.pIntModTotal,
      Dsl.pIntLe, Dsl.pIntLt, Dsl.pIntGe, Dsl.pIntGt, Dsl.pIntAddV, Dsl.pIntMulV
    ]
    try simp only [NodeOp.ofUInt16?_toUInt16]
    dsimp only [isRareConstOp, isRarePureOp, isVariadicOp]
    try rfl
    try simp only [Bool.and_true, Bool.true_and]))

macro "rare_rule" n:ident ":" pLhs:term "↦" pRhs:term "by" tac:tacticSeq : command =>
  `(def $n : CertifiedRewriteRule :=
      certifyRewriteRule (Dsl.mkRewriteRule $pLhs $pRhs [] [])
        (by decide) (by rare_pure_theory_wf) (by $tac))

macro "rare_rule" n:ident ":"
    pLhs:term "↦" pRhs:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : CertifiedRewriteRule :=
      certifyRewriteRule (Dsl.mkRewriteRule $pLhs $pRhs [] $pGuards)
        (by decide) (by rare_pure_theory_wf) (by $tac))

macro "rare_rule" n:ident ":"
    pPrems:term "⊢" pLhs:term "↦" pRhs:term "by" tac:tacticSeq : command =>
  `(def $n : CertifiedRewriteRule :=
      certifyRewriteRule (Dsl.mkRewriteRule $pLhs $pRhs $pPrems [])
        (by decide) (by rare_pure_theory_wf) (by $tac))

macro "rare_rule" n:ident ":"
    pPrems:term "⊢" pLhs:term "↦" pRhs:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : CertifiedRewriteRule :=
      certifyRewriteRule (Dsl.mkRewriteRule $pLhs $pRhs $pPrems $pGuards)
        (by decide) (by rare_pure_theory_wf) (by $tac))

macro "rare_infer" n:ident ":"
    pPrems:term "⊢" pConcl:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : CertifiedRule :=
      certifyRule (Dsl.mkRule $pConcl $pPrems $pGuards)
        (by decide) (by rare_pure_theory_wf) (by $tac))

/-! ## 3. Public `rare_rom!` Command Macro & Compile-Time Literal ROM Emitter -/

/-- Emit a deterministic `"CPCR"` `SizedBytes` ROM, `<name>_valid`, `<name>_nRules` & per-rule
`<name>_rule_k : decodeRuleK <name>.n k = some <rule_k> := by t_kernel_rfl` (for explicit
`[r0, ...]` rule lists), `<name>_sound : RomBytesSound <name>.toList` (`#assert_std3`-clean!),
and `<name>_semSound : SemRomSound <name>.toByteArray` (`<= std3`, zero `public meta import`). -/
syntax (name := rareRomNamedAssignCmd) "rare_rom! " ident " := " term : command
syntax (name := rareRomNamedCmd) "rare_rom! " ident ppSpace colGt term : command
syntax (name := rareRomDefaultCmd) "rare_rom!" : command

macro_rules
  | `(rareRomDefaultCmd| rare_rom!) =>
    `(command| rare_rom! rom := LeanQbe.T.Examples.Cpc.Rare.starterCertifiedRules)
  | `(rareRomNamedCmd| rare_rom! $romId:ident $vrsTerm:term) =>
    `(command| rare_rom! $romId := $vrsTerm)
  | `(rareRomNamedAssignCmd| rare_rom! $romId:ident := []) => do
    let baseStr := romId.getId.toString
    let mkSubId (suf : String) : Lean.Ident := Lean.mkIdent (Lean.Name.mkSimple (baseStr ++ suf))
    let validId := mkSubId "_valid"
    let nRulesId := mkSubId "_nRules"
    let soundId := mkSubId "_sound"
    let semSoundId := mkSubId "_semSound"
    let mut cmds : Array (Lean.TSyntax `command) := #[]
    cmds := cmds.push (← `(command|
      def $romId : LeanQbe.T.Native.SizedBytes :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized
          ([] : List LeanQbe.T.Examples.Cpc.Rare.CertifiedRule)))
    cmds := cmds.push (← `(command|
      theorem $validId : ($romId).Valid := by
        unfold LeanQbe.T.Native.SizedBytes.Valid; t_kernel_rfl))
    cmds := cmds.push (← `(command|
      theorem $nRulesId :
          LeanQbe.T.Examples.Cpc.Rare.romHeaderNRulesK ($romId).n = some 0 := by
        t_kernel_rfl))
    cmds := cmds.push (← `(command|
      theorem $soundId :
          LeanQbe.T.Examples.Cpc.Rare.RomBytesSound ($romId).toList :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_sound
          ([] : List LeanQbe.T.Examples.Cpc.Rare.CertifiedRule)))
    cmds := cmds.push (← `(command|
      theorem $semSoundId :
          LeanQbe.T.Examples.Cpc.Rare.SemRomSound ($romId).toByteArray :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_semSound
          ([] : List LeanQbe.T.Examples.Cpc.Rare.CertifiedRule)))
    return Lean.mkNullNode cmds
  | `(rareRomNamedAssignCmd| rare_rom! $romId:ident := [ $elems,* ]) => do
    let arr := elems.getElems
    let baseStr := romId.getId.toString
    let mkSubId (suf : String) : Lean.Ident := Lean.mkIdent (Lean.Name.mkSimple (baseStr ++ suf))
    let validId := mkSubId "_valid"
    let nRulesId := mkSubId "_nRules"
    let lenEqId := mkSubId "_rules_len"
    let allMatchId := mkSubId "_allMatchK"
    let semSoundId := mkSubId "_semSound"
    let soundId := mkSubId "_sound"
    let mLit : Lean.Term := Lean.Syntax.mkNumLit (toString arr.size)
    let mut cmds : Array (Lean.TSyntax `command) := #[]
    cmds := cmds.push (← `(command|
      def $romId : LeanQbe.T.Native.SizedBytes :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized [ $elems,* ]))
    cmds := cmds.push (← `(command|
      theorem $validId : ($romId).Valid := by
        unfold LeanQbe.T.Native.SizedBytes.Valid; t_kernel_rfl))
    cmds := cmds.push (← `(command|
      theorem $nRulesId :
          LeanQbe.T.Examples.Cpc.Rare.romHeaderNRulesK ($romId).n = some $mLit := by
        t_kernel_rfl))
    let mut ruleIds : Array Lean.Ident := #[]
    for h : k in [:arr.size] do
      let rId := mkSubId s!"_rule_{k}"
      let kLit : Lean.Term := Lean.Syntax.mkNumLit (toString k)
      let vrStx := arr[k]
      cmds := cmds.push (← `(command|
        theorem $rId :
            LeanQbe.T.Examples.Cpc.Rare.decodeRuleK ($romId).n $kLit =
              some (LeanQbe.T.Examples.Cpc.Rare.RareRomEntry.toCertified $vrStx).rule := by
          t_kernel_rfl))
      ruleIds := ruleIds.push rId
    let mut conjProof : Lean.Term ← ``(True.intro)
    for rId in ruleIds.reverse do
      conjProof ← ``(And.intro $rId $conjProof)
    cmds := cmds.push (← `(command|
      theorem $lenEqId : ([ $elems,* ]).length = $mLit := by
        t_kernel_rfl))
    cmds := cmds.push (← `(command|
      theorem $allMatchId :
          LeanQbe.T.Examples.Cpc.Rare.AllCertifiedRulesMatchK ($romId).n 0 [ $elems,* ] :=
        $conjProof))
    cmds := cmds.push (← `(command|
      theorem $soundId :
          LeanQbe.T.Examples.Cpc.Rare.RomBytesSound ($romId).toList :=
        LeanQbe.T.Examples.Cpc.Rare.romBytesSound_of_allCertifiedRulesMatchK
          $romId [ $elems,* ] $mLit $validId $nRulesId $lenEqId $allMatchId))
    cmds := cmds.push (← `(command|
      theorem $semSoundId :
          LeanQbe.T.Examples.Cpc.Rare.SemRomSound ($romId).toByteArray :=
        LeanQbe.T.Examples.Cpc.Rare.semRomSound_of_allCertifiedRulesMatchK
          $romId [ $elems,* ] $mLit $validId $nRulesId $lenEqId $allMatchId))
    return Lean.mkNullNode cmds
  | `(rareRomNamedAssignCmd| rare_rom! $romId:ident := $vrsTerm:term) => do
    let baseStr := romId.getId.toString
    let mkSubId (suf : String) : Lean.Ident := Lean.mkIdent (Lean.Name.mkSimple (baseStr ++ suf))
    let validId := mkSubId "_valid"
    let semSoundId := mkSubId "_semSound"
    let soundId := mkSubId "_sound"
    let mut cmds : Array (Lean.TSyntax `command) := #[]
    cmds := cmds.push (← `(command|
      def $romId : LeanQbe.T.Native.SizedBytes :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized $vrsTerm))
    cmds := cmds.push (← `(command|
      theorem $validId : ($romId).Valid :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_valid $vrsTerm))
    cmds := cmds.push (← `(command|
      theorem $soundId :
          LeanQbe.T.Examples.Cpc.Rare.RomBytesSound ($romId).toList :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_sound $vrsTerm))
    cmds := cmds.push (← `(command|
      theorem $semSoundId :
          LeanQbe.T.Examples.Cpc.Rare.SemRomSound ($romId).toByteArray :=
        LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_semSound $vrsTerm))
    return Lean.mkNullNode cmds

end

open Lean Elab Meta Command

private meta def evalClosedNatGo : Nat → Lean.Expr → MetaM Nat
  | 0, e => throwError "rare_rom_lit!: Nat evaluation fuel exhausted on:{indentExpr e}"
  | fuel + 1, e => do
    let e' ← whnf e
    if let some n := e'.rawNatLit? then
      return n
    else if e'.isConstOf ``Nat.zero then
      return 0
    else if e'.isAppOfArity ``Nat.succ 1 then
      return (← evalClosedNatGo fuel e'.appArg!) + 1
    else if e'.isAppOfArity ``OfNat.ofNat 3 then
      evalClosedNatGo fuel (e'.getAppArgs[1]!)
    else
      throwError "rare_rom_lit!: expected closed Nat literal, got:{indentExpr e'}"

private meta def evalClosedNat (e : Lean.Expr) : MetaM Nat :=
  evalClosedNatGo 4096 e

private meta def evalClosedBool (e : Lean.Expr) : MetaM Bool := do
  let e' ← whnf e
  if e'.isConstOf ``Bool.true then return true
  else if e'.isConstOf ``Bool.false then return false
  else throwError "rare_rom_lit!: expected closed Bool, got:{indentExpr e'}"

private meta def evalClosedUInt16 (e : Lean.Expr) : MetaM UInt16 := do
  let n ← evalClosedNat (mkApp (mkConst ``UInt16.toNat) e)
  return UInt16.ofNat n

private meta def evalClosedUInt64 (e : Lean.Expr) : MetaM UInt64 := do
  let n ← evalClosedNat (mkApp (mkConst ``UInt64.toNat) e)
  return UInt64.ofNat n

private meta def extractListGo : Nat → Lean.Expr → Array Lean.Expr → MetaM (Array Lean.Expr)
  | 0, e, _ => throwError "rare_rom_lit!: list length exceeded fuel on:{indentExpr e}"
  | fuel + 1, e, acc => do
    let e' ← whnf e
    if e'.isAppOfArity ``List.nil 1 then
      return acc
    else if e'.isAppOfArity ``List.cons 3 then
      let args := e'.getAppArgs
      extractListGo fuel args[2]! (acc.push args[1]!)
    else
      throwError "rare_rom_lit!: expected closed List constructor, got:{indentExpr e'}"

private meta def reifyList {α : Type} (f : Lean.Expr → MetaM α) (e : Lean.Expr) :
    MetaM (List α) := do
  let elems ← extractListGo 65536 e #[]
  let mut out : Array α := #[]
  for x in elems do
    out := out.push (← f x)
  return out.toList

private meta def reifyExprOp (e : Lean.Expr) : MetaM ExprOp := do
  let e' ← whnf e
  if e'.isAppOfArity ``ExprOp.pushr 1 then
    return .pushr (← evalClosedNat e'.appArg!)
  else if e'.isAppOfArity ``ExprOp.pushi 1 then
    return .pushi (← evalClosedUInt64 e'.appArg!)
  else if e'.isConstOf ``ExprOp.add then return .add
  else if e'.isConstOf ``ExprOp.sub then return .sub
  else if e'.isConstOf ``ExprOp.mul then return .mul
  else if e'.isConstOf ``ExprOp.pow2 then return .pow2
  else if e'.isConstOf ``ExprOp.div then return .div
  else if e'.isConstOf ``ExprOp.mod then return .mod
  else throwError "rare_rom_lit!: unsupported ExprOp:{indentExpr e'}"

private meta def reifyBvxKind (e : Lean.Expr) : MetaM BvxKind := do
  let e' ← whnf e
  if e'.isConstOf ``BvxKind.val then return .val
  else if e'.isConstOf ``BvxKind.zero then return .zero
  else if e'.isConstOf ``BvxKind.ones then return .ones
  else if e'.isConstOf ``BvxKind.pow2 then return .pow2
  else if e'.isConstOf ``BvxKind.negpow2 then return .negpow2
  else throwError "rare_rom_lit!: unsupported BvxKind:{indentExpr e'}"

private meta def reifySortGuard (e : Lean.Expr) : MetaM SortGuard := do
  let e' ← whnf e
  if e'.isConstOf ``SortGuard.bool then return .bool
  else if e'.isConstOf ``SortGuard.int then return .int
  else if e'.isConstOf ``SortGuard.real then return .real
  else if e'.isAppOfArity ``SortGuard.bv 1 then
    return .bv (← evalClosedNat e'.appArg!)
  else if e'.isAppOfArity ``SortGuard.same 1 then
    return .same (← evalClosedNat e'.appArg!)
  else if e'.isConstOf ``SortGuard.seq then return .seq
  else throwError "rare_rom_lit!: unsupported SortGuard:{indentExpr e'}"

private meta def reifyNumRel (e : Lean.Expr) : MetaM NumRel := do
  let e' ← whnf e
  if e'.isConstOf ``NumRel.eq then return .eq
  else if e'.isConstOf ``NumRel.ne then return .ne
  else if e'.isConstOf ``NumRel.lt then return .lt
  else if e'.isConstOf ``NumRel.le then return .le
  else throwError "rare_rom_lit!: unsupported NumRel:{indentExpr e'}"

private meta def reifyLitPred (e : Lean.Expr) : MetaM LitPred := do
  let e' ← whnf e
  if e'.isConstOf ``LitPred.zero then return .zero
  else if e'.isConstOf ``LitPred.one then return .one
  else if e'.isConstOf ``LitPred.ones then return .ones
  else if e'.isConstOf ``LitPred.pow2 then return .pow2
  else if e'.isConstOf ``LitPred.pos then return .pos
  else if e'.isConstOf ``LitPred.neg then return .neg
  else if e'.isConstOf ``LitPred.odd then return .odd
  else if e'.isConstOf ``LitPred.eqnum then return .eqnum
  else throwError "rare_rom_lit!: unsupported LitPred:{indentExpr e'}"

private meta def reifyGuard (e : Lean.Expr) : MetaM Guard := do
  let e' ← whnf e
  let args := e'.getAppArgs
  if e'.isAppOfArity ``Guard.sort 2 then
    return .sort (← evalClosedNat args[0]!) (← reifySortGuard args[1]!)
  else if e'.isAppOfArity ``Guard.numv 2 then
    return .numv (← evalClosedNat args[0]!) (← evalClosedNat args[1]!)
  else if e'.isAppOfArity ``Guard.width 2 then
    return .width (← evalClosedNat args[0]!) (← evalClosedNat args[1]!)
  else if e'.isAppOfArity ``Guard.gnum 3 then
    return .gnum (← reifyNumRel args[0]!) (← reifyList reifyExprOp args[1]!)
      (← reifyList reifyExprOp args[2]!)
  else if e'.isAppOfArity ``Guard.glit 3 then
    return .glit (← reifyLitPred args[0]!) (← evalClosedNat args[1]!)
      (← reifyList reifyExprOp args[2]!)
  else throwError "rare_rom_lit!: unsupported Guard:{indentExpr e'}"

private meta def reifyPatGo : Nat → Lean.Expr → MetaM Pat
  | 0, e => throwError "rare_rom_lit!: Pat depth exceeded fuel on:{indentExpr e}"
  | fuel + 1, e => do
    let e' ← whnf e
    let args := e'.getAppArgs
    if e'.isAppOfArity ``Pat.var 1 then
      return .var (← evalClosedNat args[0]!)
    else if e'.isAppOfArity ``Pat.wild 1 then
      return .wild (← evalClosedNat args[0]!)
    else if e'.isAppOfArity ``Pat.app 2 then
      return .app (← evalClosedUInt16 args[0]!) (← reifyList (reifyPatGo fuel) args[1]!)
    else if e'.isAppOfArity ``Pat.appv 3 then
      return .appv (← evalClosedUInt16 args[0]!) (← evalClosedBool args[1]!)
        (← reifyList (reifyPatGo fuel) args[2]!)
    else if e'.isAppOfArity ``Pat.list 1 then
      return .list (← evalClosedNat args[0]!)
    else if e'.isAppOfArity ``Pat.const 1 then
      return .const (← evalClosedUInt16 args[0]!)
    else if e'.isAppOfArity ``Pat.num 1 then
      return .num (← evalClosedNat args[0]!)
    else if e'.isAppOfArity ``Pat.numx 1 then
      return .numx (← reifyList reifyExprOp args[0]!)
    else if e'.isAppOfArity ``Pat.bvlit 2 then
      return .bvlit (← evalClosedNat args[0]!) (← evalClosedNat args[1]!)
    else if e'.isAppOfArity ``Pat.bvx 3 then
      return .bvx (← reifyBvxKind args[0]!) (← reifyList reifyExprOp args[1]!)
        (← reifyList reifyExprOp args[2]!)
    else if e'.isAppOfArity ``Pat.withGuard 2 then
      return .withGuard (← reifyGuard args[0]!) (← reifyPatGo fuel args[1]!)
    else
      throwError "rare_rom_lit!: unsupported Pat:{indentExpr e'}"

private meta def reifyRule (e : Lean.Expr) : MetaM Rule := do
  let e' ← whnf e
  if e'.isAppOfArity ``Rule.mk 3 then
    let args := e'.getAppArgs
    return {
      concl := (← reifyPatGo 2048 args[0]!)
      prems := (← reifyList (reifyPatGo 2048) args[1]!)
      guards := (← reifyList reifyGuard args[2]!)
    }
  else
    throwError "rare_rom_lit!: expected Rule.mk, got:{indentExpr e'}"

private meta def mkNatStx (n : Nat) : Term :=
  Syntax.mkNumLit (toString n)

private meta def quoteListStx (xs : List Term) : MacroM Term := do
  let arr := xs.toArray
  `([$arr,*])

private meta def quoteExprOp (op : ExprOp) : MacroM Term :=
  match op with
  | .pushr rn => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.pushr $(mkNatStx rn))
  | .pushi imm => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.pushi (UInt64.ofNat $(mkNatStx imm.toNat)))
  | .add => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.add)
  | .sub => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.sub)
  | .mul => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.mul)
  | .pow2 => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.pow2)
  | .div => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.div)
  | .mod => ``(LeanQbe.T.Examples.Cpc.Rare.ExprOp.mod)

private meta def quoteBvxKind : BvxKind → MacroM Term
  | .val => ``(LeanQbe.T.Examples.Cpc.Rare.BvxKind.val)
  | .zero => ``(LeanQbe.T.Examples.Cpc.Rare.BvxKind.zero)
  | .ones => ``(LeanQbe.T.Examples.Cpc.Rare.BvxKind.ones)
  | .pow2 => ``(LeanQbe.T.Examples.Cpc.Rare.BvxKind.pow2)
  | .negpow2 => ``(LeanQbe.T.Examples.Cpc.Rare.BvxKind.negpow2)

private meta def quoteSortGuard : SortGuard → MacroM Term
  | .bool => ``(LeanQbe.T.Examples.Cpc.Rare.SortGuard.bool)
  | .int => ``(LeanQbe.T.Examples.Cpc.Rare.SortGuard.int)
  | .real => ``(LeanQbe.T.Examples.Cpc.Rare.SortGuard.real)
  | .bv rw => ``(LeanQbe.T.Examples.Cpc.Rare.SortGuard.bv $(mkNatStx rw))
  | .same r2 => ``(LeanQbe.T.Examples.Cpc.Rare.SortGuard.same $(mkNatStx r2))
  | .seq => ``(LeanQbe.T.Examples.Cpc.Rare.SortGuard.seq)

private meta def quoteNumRel : NumRel → MacroM Term
  | .eq => ``(LeanQbe.T.Examples.Cpc.Rare.NumRel.eq)
  | .ne => ``(LeanQbe.T.Examples.Cpc.Rare.NumRel.ne)
  | .lt => ``(LeanQbe.T.Examples.Cpc.Rare.NumRel.lt)
  | .le => ``(LeanQbe.T.Examples.Cpc.Rare.NumRel.le)

private meta def quoteLitPred : LitPred → MacroM Term
  | .zero => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.zero)
  | .one => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.one)
  | .ones => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.ones)
  | .pow2 => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.pow2)
  | .pos => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.pos)
  | .neg => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.neg)
  | .odd => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.odd)
  | .eqnum => ``(LeanQbe.T.Examples.Cpc.Rare.LitPred.eqnum)

private meta def quoteGuard (g : Guard) : MacroM Term := do
  match g with
  | .sort r kind =>
    ``(LeanQbe.T.Examples.Cpc.Rare.Guard.sort $(mkNatStx r) $(← quoteSortGuard kind))
  | .numv rn r =>
    ``(LeanQbe.T.Examples.Cpc.Rare.Guard.numv $(mkNatStx rn) $(mkNatStx r))
  | .width rn r =>
    ``(LeanQbe.T.Examples.Cpc.Rare.Guard.width $(mkNatStx rn) $(mkNatStx r))
  | .gnum rel e1 e2 =>
    let s1 ← quoteListStx (← e1.mapM quoteExprOp)
    let s2 ← quoteListStx (← e2.mapM quoteExprOp)
    ``(LeanQbe.T.Examples.Cpc.Rare.Guard.gnum $(← quoteNumRel rel) $s1 $s2)
  | .glit pred r e =>
    let se ← quoteListStx (← e.mapM quoteExprOp)
    ``(LeanQbe.T.Examples.Cpc.Rare.Guard.glit $(← quoteLitPred pred) $(mkNatStx r) $se)

private meta def quotePat : Pat → MacroM Term
  | .var r => ``(LeanQbe.T.Examples.Cpc.Rare.Pat.var $(mkNatStx r))
  | .wild w => ``(LeanQbe.T.Examples.Cpc.Rare.Pat.wild $(mkNatStx w))
  | .app op args => do
    let sArgs ← quoteListStx (← quotePatList args)
    ``(LeanQbe.T.Examples.Cpc.Rare.Pat.app (UInt16.ofNat $(mkNatStx op.toNat)) $sArgs)
  | .appv op se items => do
    let sSe : Term ← if se then ``(true) else ``(false)
    let sItems ← quoteListStx (← quotePatList items)
    ``(LeanQbe.T.Examples.Cpc.Rare.Pat.appv (UInt16.ofNat $(mkNatStx op.toNat)) $sSe $sItems)
  | .list l => ``(LeanQbe.T.Examples.Cpc.Rare.Pat.list $(mkNatStx l))
  | .const c => ``(LeanQbe.T.Examples.Cpc.Rare.Pat.const (UInt16.ofNat $(mkNatStx c.toNat)))
  | .num r => ``(LeanQbe.T.Examples.Cpc.Rare.Pat.num $(mkNatStx r))
  | .numx e => do
    let se ← quoteListStx (← e.mapM quoteExprOp)
    ``(LeanQbe.T.Examples.Cpc.Rare.Pat.numx $se)
  | .bvlit rv rw => ``(LeanQbe.T.Examples.Cpc.Rare.Pat.bvlit $(mkNatStx rv) $(mkNatStx rw))
  | .bvx k e1 e2 => do
    let s1 ← quoteListStx (← e1.mapM quoteExprOp)
    let s2 ← quoteListStx (← e2.mapM quoteExprOp)
    ``(LeanQbe.T.Examples.Cpc.Rare.Pat.bvx $(← quoteBvxKind k) $s1 $s2)
  | .withGuard g body => do
    ``(LeanQbe.T.Examples.Cpc.Rare.Pat.withGuard $(← quoteGuard g) $(← quotePat body))
where
  quotePatList : List Pat → MacroM (List Term)
    | [] => pure []
    | p :: ps => do pure ((← quotePat p) :: (← quotePatList ps))

private meta def quoteRule (r : Rule) : MacroM Term := do
  let sc ← quotePat r.concl
  let sp ← quoteListStx (← r.prems.mapM quotePat)
  let sg ← quoteListStx (← r.guards.mapM quoteGuard)
  ``(LeanQbe.T.Examples.Cpc.Rare.Rule.mk $sc $sp $sg)

private meta def mkConjProofStx : List Ident → MacroM Term
  | [] => ``(True.intro)
  | h :: hs => do
    let tail ← mkConjProofStx hs
    ``(And.intro $h $tail)

local syntax (name := rareRomLitCmd) "rare_rom_lit! " ident " := " term : command

@[local command_elab rareRomLitCmd]
private meta def elabRareRomLit : CommandElab := fun stx => do
  let `(rareRomLitCmd| rare_rom_lit! $romId:ident := $vrsTerm:term) := stx
    | throwUnsupportedSyntax
  let rules : Array Rule ← liftTermElabM do
    let listTy ← mkAppM ``List #[mkConst ``CertifiedRule]
    let vrsExpr ← Term.withoutErrToSorry <| Term.elabTermEnsuringType vrsTerm listTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let vrsExpr ← instantiateMVars vrsExpr
    let vrElems ← extractListGo 65536 vrsExpr #[]
    let mut out : Array Rule := #[]
    for vrE in vrElems do
      let ruleE := mkApp (mkConst ``CertifiedRule.rule) vrE
      out := out.push (← reifyRule ruleE)
    return out
  let some romBa := encodeRom rules.toList
    | throwErrorAt vrsTerm "rare_rom_lit!: encodeRom failed (ROM bounds exceeded)"
  let sb := SizedBytes.ofByteArray romBa
  let baseStr := romId.getId.toString
  let mkSubId (suf : String) : Ident := mkIdent (Name.mkSimple (baseStr ++ suf))
  let validId := mkSubId "_valid"
  let nRulesId := mkSubId "_nRules"
  let lenEqId := mkSubId "_rules_len"
  let allMatchId := mkSubId "_allMatchK"
  let soundId := mkSubId "_sound"
  let semSoundId := mkSubId "_semSound"
  let lenLit := mkNatStx sb.len
  let nLit := mkNatStx sb.n
  let mLit := mkNatStx rules.size
  elabCommand (← `(command|
    @[expose] public def $romId : LeanQbe.T.Native.SizedBytes := ⟨$lenLit, $nLit⟩))
  elabCommand (← `(command|
    public theorem $validId : ($romId).Valid := by
      unfold LeanQbe.T.Native.SizedBytes.Valid; t_kernel_rfl))
  elabCommand (← `(command|
    public theorem $nRulesId :
        LeanQbe.T.Examples.Cpc.Rare.romHeaderNRulesK ($romId).n = some $mLit := by
      t_kernel_rfl))
  let mut ruleThmIds : Array Ident := #[]
  for h : k in [:rules.size] do
    let rId := mkSubId s!"_rule_{k}"
    let kLit := mkNatStx k
    let rStx ← liftMacroM (quoteRule rules[k])
    elabCommand (← `(command|
      public theorem $rId :
          LeanQbe.T.Examples.Cpc.Rare.decodeRuleK ($romId).n $kLit = some $rStx := by
        t_kernel_rfl))
    ruleThmIds := ruleThmIds.push rId
  let conjProof ← liftMacroM (mkConjProofStx ruleThmIds.toList)
  elabCommand (← `(command|
    public theorem $lenEqId :
        ($vrsTerm : List LeanQbe.T.Examples.Cpc.Rare.CertifiedRule).length = $mLit :=
      by t_kernel_rfl))
  elabCommand (← `(command|
    public theorem $allMatchId :
        LeanQbe.T.Examples.Cpc.Rare.AllCertifiedRulesMatchK ($romId).n 0 $vrsTerm :=
      $conjProof))
  elabCommand (← `(command|
    public theorem $soundId :
        LeanQbe.T.Examples.Cpc.Rare.RomBytesSound ($romId).toList :=
      LeanQbe.T.Examples.Cpc.Rare.romBytesSound_of_allCertifiedRulesMatchK
        $romId $vrsTerm $mLit $validId $nRulesId $lenEqId $allMatchId))
  elabCommand (← `(command|
    public theorem $semSoundId :
        LeanQbe.T.Examples.Cpc.Rare.SemRomSound ($romId).toByteArray :=
      LeanQbe.T.Examples.Cpc.Rare.semRomSound_of_allCertifiedRulesMatchK
        $romId $vrsTerm $mLit $validId $nRulesId $lenEqId $allMatchId))

/-! ## 4. Canonical Starter `Rare.rom` (`Nat` Literal `SizedBytes`) -/

open LeanQbe.T.Examples.Cpc.Rare.Dsl

@[expose] public def sRw00 : RewriteRule :=
  mkRewriteRule (pNot (pNot (pvar 0))) (pvar 0) [] [gBool 0]
@[expose] public def sRw01 : RewriteRule :=
  mkRewriteRule (pAndV [plist 0, pTrue, plist 1]) (pAndV [plist 0, plist 1])
@[expose] public def sRw02 : RewriteRule :=
  mkRewriteRule (pOrV [plist 0, pFalse, plist 1]) (pOrV [plist 0, plist 1])
@[expose] public def sRw03 : RewriteRule := mkRewriteRule (pEq (pvar 0) (pvar 0)) pTrue
@[expose] public def sRw04 : RewriteRule :=
  mkRewriteRule (pEq (pvar 0) (pvar 1)) (pEq (pvar 1) (pvar 0))
@[expose] public def sRw05 : RewriteRule :=
  mkRewriteRule (pIte pTrue (pvar 0) (pvar 1)) (pvar 0) [] [gSame 0 1]
@[expose] public def sRw06 : RewriteRule :=
  mkRewriteRule (pIte (pvar 0) (pvar 1) (pvar 1)) (pvar 1) [] [gBool 0]
@[expose] public def sRw07 : RewriteRule :=
  mkRewriteRule (pIte (pNot (pvar 0)) (pvar 1) (pvar 2)) (pIte (pvar 0) (pvar 2) (pvar 1))
    [] [gBool 0, gSame 1 2]
@[expose] public def sRw08 : RewriteRule :=
  mkRewriteRule (pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0)))) (pvar 0) [] [gWidth 0 0]
@[expose] public def sRw09 : RewriteRule :=
  mkRewriteRule (pBvAnd2 (pvar 0) (pBvNot (pvar 0))) (withBvWidth 0 0 (bvxZero (eReg 0)))
    [] [gWidth 0 0]
@[expose] public def sRw10 : RewriteRule :=
  mkRewriteRule (pBvXor2 (pvar 0) (pvar 0)) (withBvWidth 0 0 (bvxZero (eReg 0))) [] [gWidth 0 0]
@[expose] public def sRw11 : RewriteRule :=
  mkRewriteRule (pIntAdd2 (pvar 0) (pnumx (eLit 0))) (pvar 0) [] [gInt 0]
@[expose] public def sRw12 : RewriteRule :=
  mkRewriteRule (pIntSub (pvar 0) (pvar 0)) (pnumx (eLit 0)) [] [gInt 0]
@[expose] public def sRw13 : RewriteRule :=
  mkRewriteRule (pIntNeg (pIntNeg (pvar 0))) (pvar 0) [] [gInt 0]

public theorem sRw00_s : sRw00.Sound := by unfold sRw00; rare_bool
public theorem sRw01_s : sRw01.Sound := by unfold sRw01; rare_bool
public theorem sRw02_s : sRw02.Sound := by unfold sRw02; rare_bool
public theorem sRw03_s : sRw03.Sound := by unfold sRw03; rare_bool
public theorem sRw04_s : sRw04.Sound := by unfold sRw04; rare_bool
public theorem sRw05_s : sRw05.Sound := by unfold sRw05; rare_bool
public theorem sRw06_s : sRw06.Sound := by unfold sRw06; rare_bool
public theorem sRw07_s : sRw07.Sound := by unfold sRw07; rare_bool
public theorem sRw08_s : sRw08.Sound := by unfold sRw08; rare_bv
public theorem sRw09_s : sRw09.Sound := by unfold sRw09; rare_bv
public theorem sRw10_s : sRw10.Sound := by unfold sRw10; rare_bv
public theorem sRw11_s : sRw11.Sound := by unfold sRw11; rare_arith
public theorem sRw12_s : sRw12.Sound := by unfold sRw12; rare_arith
public theorem sRw13_s : sRw13.Sound := by unfold sRw13; rare_arith

@[expose] public def starterCertifiedRules : List CertifiedRule :=
  [ toCertifiedRule
      (certifyRewriteRule sRw00 (by decide) (by unfold sRw00; rare_pure_theory_wf) sRw00_s)
  , toCertifiedRule
      (certifyRewriteRule sRw01 (by decide) (by unfold sRw01; rare_pure_theory_wf) sRw01_s)
  , toCertifiedRule
      (certifyRewriteRule sRw02 (by decide) (by unfold sRw02; rare_pure_theory_wf) sRw02_s)
  , toCertifiedRule
      (certifyRewriteRule sRw03 (by decide) (by unfold sRw03; rare_pure_theory_wf) sRw03_s)
  , toCertifiedRule
      (certifyRewriteRule sRw04 (by decide) (by unfold sRw04; rare_pure_theory_wf) sRw04_s)
  , toCertifiedRule
      (certifyRewriteRule sRw05 (by decide) (by unfold sRw05; rare_pure_theory_wf) sRw05_s)
  , toCertifiedRule
      (certifyRewriteRule sRw06 (by decide) (by unfold sRw06; rare_pure_theory_wf) sRw06_s)
  , toCertifiedRule
      (certifyRewriteRule sRw07 (by decide) (by unfold sRw07; rare_pure_theory_wf) sRw07_s)
  , toCertifiedRule
      (certifyRewriteRule sRw08 (by decide) (by unfold sRw08; rare_pure_theory_wf) sRw08_s)
  , toCertifiedRule
      (certifyRewriteRule sRw09 (by decide) (by unfold sRw09; rare_pure_theory_wf) sRw09_s)
  , toCertifiedRule
      (certifyRewriteRule sRw10 (by decide) (by unfold sRw10; rare_pure_theory_wf) sRw10_s)
  , toCertifiedRule
      (certifyRewriteRule sRw11 (by decide) (by unfold sRw11; rare_pure_theory_wf) sRw11_s)
  , toCertifiedRule
      (certifyRewriteRule sRw12 (by decide) (by unfold sRw12; rare_pure_theory_wf) sRw12_s)
  , toCertifiedRule
      (certifyRewriteRule sRw13 (by decide) (by unfold sRw13; rare_pure_theory_wf) sRw13_s)
  ]

-- Emit `Rare.rom : SizedBytes` (concrete `⟨len, n⟩` `Nat` literal!), `Rare.rom_valid`,
-- `Rare.rom_nRules`, `Rare.rom_rule_0`..`Rare.rom_rule_13` (`by t_kernel_rfl`),
-- `Rare.rom_sound` (`#assert_std3`-clean!), and `Rare.rom_semSound`:
rare_rom_lit! rom := starterCertifiedRules

end LeanQbe.T.Examples.Cpc.Rare

namespace LeanQbe.T.Examples.Cpc

open LeanQbe.T.Native

/-- Ruling 2 / Ruling 4 `List UInt8 → Prop` RARE ROM soundness specialization for `cpcPost`. -/
public abbrev RareRomSound (rom : List UInt8) : Prop :=
  Rare.RomBytesSound rom

/-- Ruling 2 `cpcPost` instantiated with `Rare.RomBytesSound`. -/
public abbrev cpcRarePost : NativePost :=
  cpcPost Rare.RomBytesSound

/-- Ruling 2 `cpc_refute` specialized to any verified RARE ROM `romPin` (`<= std3`). -/
public theorem cpc_refute_of_rareRom
    (romPin : SizedBytes) (hromValid : romPin.Valid)
    (hromSound : Rare.RomBytesSound romPin.toList)
    (in0 cert : SizedBytes) (hv : in0.Valid)
    (hpost : cpcRarePost #[in0.toList, cert.toList] ⟨1#64, #[]⟩)
    (hrom : Wire.romSliceK in0.n = romPin.n)
    (M : Wire.KModel) (hfit : Wire.fitsK M in0.n = true)
    (hlem : Wire.lemmasK M in0.n) : ¬ Wire.assertsK M in0.n :=
  cpc_refute romPin hromValid hromSound in0 cert hv hpost hrom M hfit hlem

/-- Ruling 2 `cpc_refute` specialized to the pinned `Rare.rom` (`hrom : Wire.romSliceK in0.n =
Rare.rom.n` discharges in one kernel shift + `Nat.beq`, `<= std3`). -/
public theorem cpc_refute_rareRom
    (in0 cert : SizedBytes) (hv : in0.Valid)
    (hpost : cpcRarePost #[in0.toList, cert.toList] ⟨1#64, #[]⟩)
    (hrom : Wire.romSliceK in0.n = Rare.rom.n)
    (M : Wire.KModel) (hfit : Wire.fitsK M in0.n = true)
    (hlem : Wire.lemmasK M in0.n) : ¬ Wire.assertsK M in0.n :=
  cpc_refute Rare.rom Rare.rom_valid Rare.rom_sound in0 cert hv hpost hrom M hfit hlem

end LeanQbe.T.Examples.Cpc
