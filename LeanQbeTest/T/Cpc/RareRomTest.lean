/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.Rare.DecodeK
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import LeanQbe.T.Examples.Cpc.Dag.Sound
import Init.Omega
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.Rare.DecodeK

/-!
# `Cpc.RareRomTest`: M6 Leaf Test for `encode`/`decode`, `decodeRuleK`, `rare_rom!`, & `RomSound`

Comprehensive leaf verification suite (`[M6]` private imports only, `<= std3`, `0` sorry,
`0` warnings) for CPC Phase 2 PR 2.2 (`Rare/{Bytecode,DecodeK,Rom}.lean`):

1. **Single-Rule Round-Trip & Fail-Closed Rejection**:
   - `decode (encode r) = some r` (`decode_of_encode`, `#guard`, and kernel `decodeSizedRuleK`)
     across Bool, Eq, ITE, BitVec (width-polymorphic, indexed, variadic), and Int rules, plus
     malformed/unaligned/corrupted byte-slice rejection.
2. **`decodeRuleK` Kernel Reduction**:
   - Direct C++ kernel `Eq.refl` (`t_kernel_rfl` & `Lean.Kernel.isDefEq`) on `Rare.rom.n` for all
     14 starter rules, out-of-bounds indices, and corrupted `"CPCR"` headers/sentinels, plus
     `decodeRuleK_eq_decodeRomRule` and `decodeRuleK_encodeBytes`.
3. **`rare_rom!` Deterministic ROM Emission**:
   - Tests `rare_rom!` across explicit `[r0, ...]`, `:= [r0, ...]`, identifier, `Dsl.sample*`,
     and empty `[]` forms, proving bit-for-bit determinism in the kernel (`customRomA = customRomB`,
     `Rare.rom = sampleAliasRom`).
4. **`RomSound <= std3` & End-to-End `cpc_refute_rareRom`**:
   - Verifies `RomBytesSound` (`DecodeK.RomSound`), `romBytesSound_iff` (`romEntry` + `decode`),
     `SemRomSound`, parametric `Rom.RomSound` (`encodeRom_romSound` & `romSound_of_decodeRuleK`),
     `Dag.DagView` step soundness, and `Wire.romSliceK in0.n = Rare.rom.n` + `cpc_refute_rareRom`.
5. **`#assert_std3` & Module-Import Firewall Audit**:
   - Audits all theorems `<= {propext, Classical.choice, Quot.sound}` (`0` `unsafe`) and verifies
     `Rare.{Bytecode,BytecodeLemmas,Rom,DecodeK}` expose zero `public meta` or `Stage1` imports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareRomTest

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl

/-! ## 1. Verified Custom Rules & Single-Rule `decode (encode r) = some r` Round-Trip -/

-- Stress-test & multi-feature certified RARE rules (`bv_ult_zero_2`, `bool_implies_or_distrib`,
-- conditional premise step, indexed BV zero-extend, variadic Int add, distinct refl):
rare_rule tBvUltZero2 :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pFalse with [gWidth 0 0]
  by rare_bv

rare_rule tBoolImpOrDistrib :
  pImp (pOr2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pAnd2 (pImp (pvar 0) (pvar 2)) (pImp (pvar 1) (pvar 2))
  with [gBool 0, gBool 1, gBool 2]
  by
    rare_bool
    all_goals (simp [boolVariadicFold, foldLeft1]; rw [WellFounded.fix_eq]; exact not_false)

rare_infer tBoolModusContra :
  [pvar 0, pNot (pvar 0)] ⊢ pFalse with [gBool 0]
  by rare_bool

rare_rule tBvZeroExtZero :
  pBvZeroExt (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by rare_bv

rare_rule tIntAddZeroVariadic :
  pIntAddV [plist 0, pnumx (eLit 0), plist 1] ↦ pIntAddV [plist 0, plist 1]
  by rare_arith

rare_rule tDistinctReflFalse :
  pDistinct (pvar 0) (pvar 0) ↦ pFalse
  by rare_bool

private def customCertifiedRules : List CertifiedRule :=
  [ toCertifiedRule tBvUltZero2
  , toCertifiedRule tBoolImpOrDistrib
  , tBoolModusContra
  , toCertifiedRule tBvZeroExtZero
  , toCertifiedRule tIntAddZeroVariadic
  , toCertifiedRule tDistinctReflFalse
  ]

-- Computable `#guard` round-trip across all 14 starter rules + 6 custom rules:
#guard starterCertifiedRules.length == 14
#guard customCertifiedRules.length == 6
#guard (starterCertifiedRules ++ customCertifiedRules).all
  (fun cr => decode (encode cr.rule) == some cr.rule)
#guard (starterCertifiedRules ++ customCertifiedRules).all
  (fun cr => decodeRule (encodeRule cr.rule) == some cr.rule)
#guard (starterCertifiedRules ++ customCertifiedRules).all
  (fun cr => decodeSizedRuleK (encodeSized cr.rule) == some cr.rule)

-- Theorem-level round-trip `decode (encode r) = some r` (`<= std3`):
private theorem roundtrip_bvUltZero2 :
    decode (encode (toCertifiedRule tBvUltZero2).rule) =
      some (toCertifiedRule tBvUltZero2).rule :=
  decode_of_encode _ (toCertifiedRule tBvUltZero2).wf

private theorem roundtrip_boolImpOrDistrib :
    decode (encode (toCertifiedRule tBoolImpOrDistrib).rule) =
      some (toCertifiedRule tBoolImpOrDistrib).rule :=
  decode_of_encode _ (toCertifiedRule tBoolImpOrDistrib).wf

private theorem roundtrip_modusContra :
    decode (encode tBoolModusContra.rule) = some tBoolModusContra.rule :=
  decode_of_encode _ tBoolModusContra.wf

-- Kernel `Eq.refl` single-rule `SizedBytes` decoding:
private theorem sizedRuleK_bvUltZero2 :
    decodeSizedRuleK (encodeSized (toCertifiedRule tBvUltZero2).rule) =
      some (toCertifiedRule tBvUltZero2).rule := by
  t_kernel_rfl

private theorem sizedRuleK_boolImpOrDistrib :
    decodeSizedRuleK (encodeSized (toCertifiedRule tBoolImpOrDistrib).rule) =
      some (toCertifiedRule tBoolImpOrDistrib).rule := by
  t_kernel_rfl

-- Fail-closed malformed single-rule byte slices:
#guard decode [] == none
#guard decode [0x01] == none
#guard decode [0x01, 0x00, 0x00] == none
#guard decode [0x01, 0x00, 0x00, 0x00] == none
#guard decode [0xFF, 0x00, 0x00, 0x00] == none
#guard decode (wordsToByteListLE [pack4x8 opcConcl 0 0 0, pack4x8 opcList 0 0 0, 0]) == none

private theorem sizedRuleK_reject_unaligned :
    decodeSizedRuleK ⟨3, encodeBytes [1, 0, 0]⟩ = none := by
  t_kernel_rfl

private theorem sizedRuleK_reject_bad_sentinel :
    decodeSizedRuleK ⟨4, 0⟩ = none := by
  t_kernel_rfl

/-! ## 2. `decodeRuleK` Kernel Reduction & Fail-Closed Header/Bounds Checks -/

-- Verify `Rare.rom` is an exposed `Nat`-literal `SizedBytes` reducible across module boundaries:
private theorem rareRom_nRules_check :
    romHeaderNRulesK Rare.rom.n = some 14 := by
  t_kernel_rfl

private theorem rareRom_decode0_check :
    decodeRuleK Rare.rom.n 0 = some (sRw00.toRule NodeOp.eq.toUInt16) := by
  t_kernel_rfl

private theorem rareRom_decode1_check :
    decodeRuleK Rare.rom.n 1 = some (sRw01.toRule NodeOp.eq.toUInt16) := by
  t_kernel_rfl

private theorem rareRom_decode7_check :
    decodeRuleK Rare.rom.n 7 = some (sRw07.toRule NodeOp.eq.toUInt16) := by
  t_kernel_rfl

private theorem rareRom_decode8_check :
    decodeRuleK Rare.rom.n 8 = some (sRw08.toRule NodeOp.eq.toUInt16) := by
  t_kernel_rfl

private theorem rareRom_decode13_check :
    decodeRuleK Rare.rom.n 13 = some (sRw13.toRule NodeOp.eq.toUInt16) := by
  t_kernel_rfl

-- Out-of-bounds rule IDs reject in the kernel via `Eq.refl`:
private theorem rareRom_decode_oob14 :
    decodeRuleK Rare.rom.n 14 = none := by
  t_kernel_rfl

private theorem rareRom_decode_oob999 :
    decodeRuleK Rare.rom.n 999 = none := by
  t_kernel_rfl

-- Corrupted `"CPCR"` headers (bad magic, bad version, bad sentinel/length, bad slice bounds)
-- all reject to `none` in the kernel via `Eq.refl`:
private theorem decodeRuleK_reject_bad_magic :
    decodeRuleK (encodeWordsSizedFast [0xDEADBEEF, 1, 0, 0]).n 0 = none := by
  t_kernel_rfl

private theorem decodeRuleK_reject_bad_version :
    decodeRuleK (encodeWordsSizedFast [Wire.romMagic, 2, 0, 0]).n 0 = none := by
  t_kernel_rfl

private theorem decodeRuleK_reject_truncated_body :
    decodeRuleK (encodeWordsSizedFast [Wire.romMagic, 1, 1, 0]).n 0 = none := by
  t_kernel_rfl

private theorem decodeRuleK_reject_oob_index_slice :
    decodeRuleK (encodeWordsSizedFast [Wire.romMagic, 1, 1, 2, 5, 1, 0, 0]).n 0 = none := by
  t_kernel_rfl

-- Bridge theorem `decodeRuleK_eq_decodeRomRule` on `Rare.rom`:
private theorem rareRom_decodeRuleK_agrees (k : Nat) :
    decodeRuleK Rare.rom.n k = decodeRomRule Rare.rom.toByteArray k :=
  decodeRuleK_eq_decodeRomRule Rare.rom Rare.rom_valid k

/-! ## 3. `rare_rom!` Deterministic Multi-Rule ROM Emission -/

-- Form 1: `rare_rom! <name> [ ... ]` (explicit rule list, emits per-rule `_rule_0`..`_rule_5`):
rare_rom! customRomA
  [ toCertifiedRule tBvUltZero2
  , toCertifiedRule tBoolImpOrDistrib
  , tBoolModusContra
  , toCertifiedRule tBvZeroExtZero
  , toCertifiedRule tIntAddZeroVariadic
  , toCertifiedRule tDistinctReflFalse
  ]

-- Form 2: `rare_rom! <name> := [ ... ]` (assign syntax, must emit bit-identical `SizedBytes`):
rare_rom! customRomB :=
  [ toCertifiedRule tBvUltZero2
  , toCertifiedRule tBoolImpOrDistrib
  , tBoolModusContra
  , toCertifiedRule tBvZeroExtZero
  , toCertifiedRule tIntAddZeroVariadic
  , toCertifiedRule tDistinctReflFalse
  ]

-- Form 3: `rare_rom! <name> <ident>` (list identifier form):
rare_rom! customRomC customCertifiedRules

-- Form 4: `rare_rom!` directly over `CertifiedRewriteRule` entries via `RareRomEntry`:
rare_rom! directCrwRom [ tBvUltZero2, tDistinctReflFalse ]

-- Form 5: `rare_rom! <name> := Dsl.sampleVerifiedRules` (cross-module `VerifiedRule` list):
rare_rom! sampleAliasRom := Dsl.sampleVerifiedRules

-- Form 6: Empty 0-rule ROM edge case:
rare_rom! emptyCustomRom []

-- Bit-for-bit determinism proved directly in the kernel:
private theorem customRom_deterministic_AB : customRomA = customRomB := by
  t_kernel_rfl

private theorem customRom_deterministic_AC : customRomA = customRomC := by
  t_kernel_rfl

private theorem starter_matches_encoded_starter :
    Rare.rom = encodeCertifiedRomSized starterCertifiedRules := by
  t_kernel_rfl

#guard Rare.rom == sampleAliasRom

private theorem emptyCustomRom_oob0 :
    decodeRuleK emptyCustomRom.n 0 = none := by
  t_kernel_rfl

#guard Rare.rom.toByteArray ==
  (Dsl.encodeVerifiedRom Dsl.sampleVerifiedRules).getD ByteArray.empty
#guard customRomA.toList == encodeRomBytes (customCertifiedRules.map CertifiedRule.rule)
#guard (List.range 6).all (fun k =>
  decodeRuleK customRomA.n k == decodeRomRule customRomA.toByteArray k)

/-! ## 4. `RomSound <= std3`, `Dag.DagView` Execution, & `cpc_refute_rareRom` Bridge -/

-- Ruling 4 `DecodeK.RomSound` (`RomBytesSound`) & `romEntry` + `decode` transfer:
private theorem customRomA_entry_decode_sound (k : Nat) (rmeta : RomEntryMeta)
    (code : List UInt8) (he : romEntry customRomA.toList k = some (rmeta, code)) :
    ∃ r : Rule, decode code = some r ∧ r.wf = true ∧ ruleTheoryWfPure r = true ∧ r.Sound := by
  rcases (romBytesSound_iff customRomA.toList).mp customRomA_sound k rmeta code he with
    ⟨r, hdec, _, _, hwf, htwf, hsnd⟩
  exact ⟨r, hdec, hwf, htwf, hsnd⟩

-- Parametric `Rom.RomSound` (`Rom.lean`) proved via both `encodeRom_romSound` and
-- `romSound_of_decodeRuleK` over `termAlgebra` with trivial `Holds := fun _ => True`:
private theorem trivialRuleSound (r : Rule) : RuleSound termAlgebra (fun _ => True) r := by
  unfold RuleSound; intros; trivial

private theorem emptyCustomRom_algRomSound :
    Rare.RomSound termAlgebra (fun _ => True) emptyCustomRom.toByteArray := by
  refine romSound_of_decodeRuleK termAlgebra (fun _ => True) emptyCustomRom 0
    emptyCustomRom_valid emptyCustomRom_nRules ?_
  intro k hk; omega

private theorem encodeRom_algRomSound_single :
    ∀ {romBa : ByteArray},
      encodeRom [(toCertifiedRule tBvUltZero2).rule] = some romBa →
      Rare.RomSound termAlgebra (fun _ => True) romBa := by
  intro romBa henc
  refine encodeRom_romSound termAlgebra (fun _ => True) henc ?_
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨(toCertifiedRule tBvUltZero2).wf, trivialRuleSound _⟩

-- End-to-end `Dag.DagView` execution + `cpc_refute_rareRom` on `in0 = PROB ‖ Rare.rom`:
private def buildUnsatEqProb : Prob :=
  let sorts : Array SortRec := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16,      ar := .inline1, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.not.toUInt16,      ar := .inline1, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16,       ar := .inline2, sortId := 0 }
     , { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16,      ar := .inline1, sortId := 0 } ]
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := 1, nSyms := 0, nNodes := 5, nPool := 0, nLit := 0,
      nAsserts := 1, nLemmas := 0, nDt := 0, probBytes := 0,
      romBytes := UInt32.ofNat Rare.rom.len }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms := #[], nodes, pool := #[], lits := #[],
    asserts := #[4], lemmas := #[], dt := #[] }

private def emptyCert : Cert :=
  { header :=
      { magic := certMagic, version := formatVersion,
        nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
        nSteps := 0, stepWords := 0, maxDepth := 0, scratchBytes := 0, auxBytes := 0 }
    sortsX := #[], symsX := #[], nodesX := #[], poolX := #[],
    litsX := #[], steps := #[], aux := [] }

private def testDag : Dag.DagView :=
  { prob := buildUnsatEqProb, cert := emptyCert }

#guard testDag.checkWf
#guard rareVmExecStep (toRareDagView testDag) Rare.rom.toByteArray 0 3 #[] #[]

-- Combine `in0 = PROB ‖ Rare.rom` in `O(log |PROB|)` kernel steps (zero `WellFounded` `ofByteArray`
-- or `Rare.rom.toList` byte-by-byte decoding) and verify `Wire.romSliceK in0.n = Rare.rom.n`:
private def leFast : Nat → List UInt8 → Nat × Nat
  | 0, bs => (littleEndian bs, 1 <<< (8 * bs.length))
  | _ + 1, [] => (0, 1)
  | _ + 1, [b] => (b.toNat, 256)
  | fuel + 1, bs =>
    let h := bs.length / 2
    let lo := leFast fuel (bs.take h)
    let hi := leFast fuel (bs.drop h)
    (lo.1 + lo.2 * hi.1, lo.2 * hi.2)

private def concatProbAndRom (probBytes : List UInt8) (romSb : SizedBytes) : SizedBytes :=
  let pr := leFast 10 probBytes
  ⟨probBytes.length + romSb.len, pr.1 + pr.2 * romSb.n⟩

private def testIn0 : SizedBytes :=
  concatProbAndRom buildUnsatEqProb.toBytes Rare.rom

private def testKModel : KModel :=
  { R := Rat
    realField := instRealFieldRat
    U := fun _ => PUnit
    uNonempty := fun _ => ⟨PUnit.unit⟩
    D := fun _ => PUnit
    dNonempty := fun _ => ⟨PUnit.unit⟩
    divZ := fun _ => 0
    modZ := fun _ => 0
    divR := fun _ => 0
    sorts := .leaf .bool
    syms := .leaf ⟨[], .bool, True⟩ }

private theorem testIn0_valid : testIn0.Valid := by
  unfold SizedBytes.Valid; t_kernel_rfl

private theorem testIn0_romSlice : Wire.romSliceK testIn0.n = Rare.rom.n := by
  t_kernel_rfl

private theorem testIn0_fits : Wire.fitsK testKModel testIn0.n = true := by
  t_kernel_rfl

private theorem testIn0_lemmas : Wire.lemmasK testKModel testIn0.n = True := by
  t_kernel_rfl

private theorem testIn0_refute_via_rareRom (cert : SizedBytes)
    (hpost : cpcRarePost #[testIn0.toList, cert.toList] ⟨1#64, #[]⟩) :
    ¬ Wire.assertsK testKModel testIn0.n := by
  have hgo : ∀ (b c : SizedBytes), b.Valid →
      cpcRarePost #[b.toList, c.toList] ⟨1#64, #[]⟩ →
      Wire.romSliceK b.n = Rare.rom.n →
      Wire.fitsK testKModel b.n = true →
      True = Wire.lemmasK testKModel b.n →
      ¬ Wire.assertsK testKModel b.n :=
    fun b c hv hp hr hf hl =>
      cpc_refute_rareRom b c hv hp hr testKModel hf (hl ▸ trivial)
  exact hgo testIn0 cert testIn0_valid hpost testIn0_romSlice testIn0_fits testIn0_lemmas.symm

/-! ## 5. Strict `#assert_std3`, `AxiomAudit`, Kernel `isDefEq`, & Firewall Checks -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Rule.Sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.RomBytesSound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.DecodeK.RomSound
#assert_std3 LeanQbe.T.Examples.Cpc.RareRomSound

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.decode_encode
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.decodeRomRule_encodeRom
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.decode_of_encode
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.wf_of_decode
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.romLookupK_encodeBytes
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.romLookupK_eq_romLookupEntry
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.decodeRuleK_encodeBytes
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.decodeRuleK_eq_decodeRomRule
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.decodeSizedRuleK_encodeSized
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.romBytesSound_iff
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.encodeRom_romSound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.romSound_of_decodeRuleK
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.romBytesSound_of_allCertifiedRulesMatchK
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_valid
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom_valid
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom_nRules
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom_rule_0
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom_rule_8
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom_rule_13
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rom_sound
#assert_std3 LeanQbe.T.Examples.Cpc.cpc_refute_of_rareRom
#assert_std3 LeanQbe.T.Examples.Cpc.cpc_refute_rareRom
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.roundtrip_bvUltZero2
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.roundtrip_boolImpOrDistrib
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.roundtrip_modusContra
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.customRomA_sound
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.customRomA_rule_0
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.customRomA_rule_1
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.directCrwRom_sound
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.customRom_deterministic_AB
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.customRom_deterministic_AC
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.starter_matches_encoded_starter
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.customRomA_entry_decode_sound
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.emptyCustomRom_algRomSound
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.encodeRom_algRomSound_single
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.testIn0_romSlice
#assert_std3 LeanQbeTest.T.Cpc.RareRomTest.testIn0_refute_via_rareRom

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Rare.decode_of_encode,
    ``LeanQbe.T.Examples.Cpc.Rare.wf_of_decode,
    ``LeanQbe.T.Examples.Cpc.Rare.romLookupK_encodeBytes,
    ``LeanQbe.T.Examples.Cpc.Rare.decodeRuleK_encodeBytes,
    ``LeanQbe.T.Examples.Cpc.Rare.decodeRuleK_eq_decodeRomRule,
    ``LeanQbe.T.Examples.Cpc.Rare.decodeSizedRuleK_encodeSized,
    ``LeanQbe.T.Examples.Cpc.Rare.romBytesSound_toList_iff,
    ``LeanQbe.T.Examples.Cpc.Rare.romBytesSound_iff,
    ``LeanQbe.T.Examples.Cpc.Rare.encodeRom_romSound,
    ``LeanQbe.T.Examples.Cpc.Rare.romSound_of_decodeRuleK,
    ``LeanQbe.T.Examples.Cpc.Rare.semRomSound_of_allCertifiedRulesMatchK,
    ``LeanQbe.T.Examples.Cpc.Rare.romBytesSound_of_allCertifiedRulesMatchK,
    ``LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_valid,
    ``LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.encodeCertifiedRomSized_semSound,
    ``LeanQbe.T.Examples.Cpc.Rare.rom_valid,
    ``LeanQbe.T.Examples.Cpc.Rare.rom_nRules,
    ``LeanQbe.T.Examples.Cpc.Rare.rom_rule_0,
    ``LeanQbe.T.Examples.Cpc.Rare.rom_rule_13,
    ``LeanQbe.T.Examples.Cpc.Rare.rom_semSound,
    ``LeanQbe.T.Examples.Cpc.Rare.rom_sound,
    ``LeanQbe.T.Examples.Cpc.cpc_refute_of_rareRom,
    ``LeanQbe.T.Examples.Cpc.cpc_refute_rareRom,
    ``LeanQbeTest.T.Cpc.RareRomTest.customRomA_sound,
    ``LeanQbeTest.T.Cpc.RareRomTest.customRomA_semSound,
    ``LeanQbeTest.T.Cpc.RareRomTest.sampleAliasRom_sound,
    ``LeanQbeTest.T.Cpc.RareRomTest.sampleAliasRom_semSound,
    ``LeanQbeTest.T.Cpc.RareRomTest.customRom_deterministic_AB,
    ``LeanQbeTest.T.Cpc.RareRomTest.starter_matches_encoded_starter,
    ``LeanQbeTest.T.Cpc.RareRomTest.testIn0_refute_via_rareRom
  ]

-- Direct C++ `Lean.Kernel.isDefEq` check on `decodeRuleK Rare.rom.n k` across `0..14`:
run_cmd do
  let env ← getEnv
  let romNExpr := mkApp (mkConst ``SizedBytes.n) (mkConst ``LeanQbe.T.Examples.Cpc.Rare.rom)
  let ruleTy := mkConst ``LeanQbe.T.Examples.Cpc.Rare.Rule
  let eqOpExpr := mkApp (mkConst ``NodeOp.toUInt16) (mkConst ``NodeOp.eq)
  let starterNms : Array Name :=
    #[ ``sRw00, ``sRw01, ``sRw02, ``sRw03, ``sRw04, ``sRw05, ``sRw06
     , ``sRw07, ``sRw08, ``sRw09, ``sRw10, ``sRw11, ``sRw12, ``sRw13 ]
  for h : k in [:starterNms.size] do
    let lhs := mkApp2 (mkConst ``LeanQbe.T.Examples.Cpc.Rare.decodeRuleK) romNExpr (mkNatLit k)
    let rExpr := mkApp2 (mkConst ``RewriteRule.toRule) (mkConst starterNms[k]) eqOpExpr
    let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) ruleTy rExpr
    match Lean.Kernel.isDefEq env {} lhs rhs with
    | Except.ok true => pure ()
    | _ => throwError "Kernel.isDefEq failed for decodeRuleK Rare.rom.n {k}"
  let oobLhs := mkApp2 (mkConst ``LeanQbe.T.Examples.Cpc.Rare.decodeRuleK) romNExpr (mkNatLit 14)
  let oobRhs := mkApp (mkConst ``Option.none [Level.zero]) ruleTy
  match Lean.Kernel.isDefEq env {} oobLhs oobRhs with
  | Except.ok true => pure ()
  | _ => throwError "Kernel.isDefEq failed for OOB decodeRuleK Rare.rom.n 14"

-- Verify `[M3]`/`[M4]` & `Stage1`/arch isolation on `Rare.{Bytecode,BytecodeLemmas,Rom,DecodeK}`:
run_cmd do
  let env ← getEnv
  for modNm in
      [ `LeanQbe.T.Examples.Cpc.Rare.Bytecode
      , `LeanQbe.T.Examples.Cpc.Rare.BytecodeLemmas
      , `LeanQbe.T.Examples.Cpc.Rare.Rom
      , `LeanQbe.T.Examples.Cpc.Rare.DecodeK ] do
    let some idx := env.getModuleIdx? modNm
      | throwError "Missing module {modNm}"
    let imps := env.header.moduleData[idx.toNat]!.imports
    for imp in imps do
      let modStr := imp.module.toString
      if imp.isMeta && imp.isExported && modStr != "Init" && !modStr.startsWith "Init." then
        throwError "{modNm} exposes public meta import {imp.module}"
      if imp.isExported && (modStr.endsWith "Tactics" || imp.module == `Lean) then
        throwError "{modNm} publicly imports forbidden meta/tactic module {imp.module}"
      if modStr == "LeanQbe.T.Examples.Cpc.Stage1" ||
          modStr.startsWith "LeanQbe.T.Examples.Cpc.Stage1." ||
          (modStr.splitOn "Amd64").length > 1 ||
          (modStr.splitOn "Arm64").length > 1 ||
          modStr.startsWith "Kraken.X64" ||
          modStr.startsWith "Kraken.AArch64" then
        throwError "{modNm} imports forbidden Stage1/arch module {imp.module}"

end

end LeanQbeTest.T.Cpc.RareRomTest
