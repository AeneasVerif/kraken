/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Xed.Spec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Xed.Spec
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Intel XED `v2026.08.23` D0 Specification & Verified Parser Tests (`XedSpecD0Test.lean`)

1. Constructive `<= std3` theorem witnesses exercising the proved round-trip and
   ILD soundness theorems across all metadata, enum, pattern/action, and spine specs.
2. Pure `#guard` checks covering `CompatMode` strict rejections, pattern/action parsing,
   `shlexSplit`, and ILD framing predicates.
3. Live IO harness (`runD0Checks` / `main`) parsing ALL 25 vendored XED `v2026.08.23`
   files (`17` `dgen/all-*.txt` + `8` `enum/*.txt`), checking exact empirical counts,
   verifying `parseBytes (pretty ast).toUTF8 == .ok ast` live on all 25 files,
   and running `IldSpec` spine + map consistency validation.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.XedSpecD0Test

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaEnumParser
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.MetaParser3
open LeanQbe.T.Examples.Xed.Spec.PatTokParser
open LeanQbe.T.Examples.Xed.Spec.ActionParser
open LeanQbe.T.Examples.Xed.Spec.PatParser
open LeanQbe.T.Examples.Xed.Spec.IldSpec

-- ============================================================================
-- 1. Constructive `<= std3` Theorem Witnesses
-- ============================================================================

theorem xed_d0_fields_roundtrip (fs : List FieldDecl)
    (h : ∀ f ∈ fs, FieldDeclWf f) :
    parseFields (prettyFields fs) = .ok fs :=
  parseFields_pretty fs h

theorem xed_d0_registers_roundtrip (rs : List RegDecl)
    (h : ∀ r ∈ rs, RegDeclWf r) :
    parseRegisters (prettyRegisters rs) = .ok rs :=
  parseRegisters_pretty rs h

theorem xed_d0_widths_roundtrip (ws : List WidthDecl)
    (h : ∀ w ∈ ws, WidthDeclWf w) :
    parseWidths (prettyWidths ws) = .ok ws :=
  parseWidths_pretty ws h

theorem xed_d0_extra_widths_roundtrip (es : List ExtraWidthDecl)
    (h : ∀ e ∈ es, ExtraWidthDeclWf e) :
    parseExtraWidths (prettyExtraWidths es) = .ok es :=
  parseExtraWidths_pretty es h

theorem xed_d0_elem_types_roundtrip (es : List ElemType)
    (h : ∀ e ∈ es, ElemTypeWf e) :
    parseElemTypes (prettyElemTypes es) = .ok es :=
  parseElemTypes_pretty es h

theorem xed_d0_ptr_names_roundtrip (ps : List PtrName)
    (h : ∀ p ∈ ps, PtrNameWf p) :
    parsePtrNames (prettyPtrNames ps) = .ok ps :=
  parsePtrNames_pretty ps h

theorem xed_d0_state_roundtrip (ms : List StateMacro)
    (h : ∀ m ∈ ms, StateMacroWf m) :
    parseState (prettyState ms) = .ok ms :=
  parseState_pretty ms h

theorem xed_d0_metaenum_roundtrip (m : MetaEnum) (h : MetaEnumWf m) :
    parseMetaEnum (prettyMetaEnum m) = .ok m :=
  parseMetaEnum_pretty m h

theorem xed_d0_conv_tables_roundtrip (ts : List ConvTable)
    (h : ∀ t ∈ ts, ConvTableWf t) :
    parseConvTables (prettyConvTables ts) = .ok ts :=
  parseConvTables_pretty ts h

theorem xed_d0_chip_models_roundtrip (cs : List ChipDecl)
    (h : ∀ c ∈ cs, ChipDeclWf c) :
    parseChipDecls (prettyChipDecls cs) = .ok cs :=
  parseChipDecls_pretty cs h

theorem xed_d0_cpuid_roundtrip (es : List CpuidEntry)
    (h : ∀ e ∈ es, CpuidEntryWf e) :
    parseCpuidEntries (prettyCpuidEntries es) = .ok es :=
  parseCpuidEntries_pretty es h

theorem xed_d0_map_descs_roundtrip (ms : List MapDesc)
    (h : ∀ m ∈ ms, MapDescWf m) :
    parseMapDescs (prettyMapDescs ms) = .ok ms :=
  parseMapDescs_pretty ms h

theorem xed_d0_pat_items_roundtrip (isEnc : Bool) (items : List PatItem)
    (h : ∀ it ∈ items, PatItemWf isEnc it) :
    parsePatItems isEnc (prettyPatItems items) = .ok items :=
  parsePatItems_pretty isEnc items h

theorem xed_d0_pat_tok_roundtrip (t : PatTok) (h : PatTokWf t) :
    parsePatTok (prettyPatTok t) = .ok t :=
  parsePatTok_pretty t h

theorem xed_d0_action_roundtrip (a : Action) (h : ActionWf a) :
    parseAction (prettyAction a) = .ok a :=
  parseAction_pretty a h

theorem xed_d0_ild_spine_sound (spine : NtDef) (decNts : Array NtDef)
    (h : checkSpineValid spine decNts = true) :
    spine.name = "ISA" ∧ spine.isEnc = false ∧ spine.rules ≠ [] ∧
    ntCallsAny spine ["PREFIXES"] = true ∧
    ∃ mnt, findNt? decNts "MODRM" = some mnt ∧ ntUsesModrm mnt = true :=
  checkSpineValid_sound spine decNts h

theorem xed_d0_ild_maps_sound (maps : List MapDesc) (decNts : Array NtDef)
    (h : checkMapIldConsistency maps decNts = true) :
    maps ≠ [] ∧
    ∃ mnt, findNt? decNts "MODRM" = some mnt ∧ ntUsesModrm mnt = true :=
  checkMapIldConsistency_nonempty maps decNts h

-- ============================================================================
-- 2. Pure Lean `#guard` Checks
-- ============================================================================

#guard ((parsePatTok "MOD[0b01]").toOption == some (.capture "MOD" [.b0, .b1]))
#guard ((parsePatTok "REG[1-7]").toOption == some (.range "REG" 1 7))
#guard ((parsePatTok "REXB[b]=1").toOption ==
  some (.captureEq "REXB" [.wild 'b'] .eq (.num 1 none)))
#guard ((parsePatTok "MOD!=3").toOption == some (.guard "MOD" .neq (.num 3 none)))
#guard ((parsePatTok "MODRM()").toOption == some (.ntCall "MODRM" none))
#guard ((parsePatTok "BASE0=Ar10()").toOption == some (.guard "BASE0" .eq (.ntCall "Ar10" none)))
#guard ((parsePatTok "BASE0=@").toOption == some (.guard "BASE0" .eq .any))
#guard ((parsePatTok "0xf3").toOption == some (.bits [.b1, .b1, .b1, .b1, .b0, .b0, .b1, .b1]))
#guard ((parsePatTok "otherwise").toOption == some .otherwise)
#guard ((parsePatTok "XED_RESET").toOption == some .reset)
#guard ((parseAction "OUTREG=XMM_N_32():").toOption == some (.bindNt "OUTREG" "XMM_N_32" true))
#guard ((parseAction "BASE0=Ar10()").toOption == some (.bindNt "BASE0" "Ar10" false))
#guard ((parseAction "MODRM()").toOption == some (.call "MODRM" none))
#guard ((parseAction "no_return").toOption == some .noReturn)
#guard ((shlexSplit "legacy-map0 legacy N/A N/A 0 var var var 0 ''").toOption ==
  some ["legacy-map0", "legacy", "N/A", "N/A", "0", "var", "var", "var", "0", ""])

-- ============================================================================
-- 3. Live IO Corpus Verification Across All 25 Vendored XED `v2026.08.23` Files
-- ============================================================================

def xedRoot : String := "third_party/xed-v2026.08.23"

def expectOk {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"[{label}] parse error: {e}")

def assertTrue (label : String) (cond : Bool) : IO Unit :=
  if cond then pure ()
  else throw (IO.userError s!"[{label}] assertion failed")

def checkFileRoundTrip {α : Type} [BEq α] (label : String) (path : String)
    (parseBytes : ByteArray → Except String α) (pretty : α → String) : IO α := do
  let raw ← IO.FS.readBinFile path
  let ast ← expectOk label (parseBytes raw)
  let ast2 ← expectOk s!"{label} (round-trip)" (parseBytes (pretty ast).toUTF8)
  assertTrue s!"{label} round-trip equality" (ast == ast2)
  pure ast

def enumFiles : List String :=
  [ "xed-addr-width-enum.txt"
  , "xed-flag-action-enum.txt"
  , "xed-flag-enum.txt"
  , "xed-machine-modes-enum.txt"
  , "xed-operand-action-enum.txt"
  , "xed-operand-visibility-enum.txt"
  , "xed-reg-role.enum.txt"
  , "xed-syntax-enum.txt"
  ]

def checkCompatRejections (rawWidths rawElems rawConvs : ByteArray)
    (rawRegs : List RegDecl) : IO Unit := do
  let strictCompat : CompatMode :=
    { allowDupDfvs := false
    , allowDupWidths := false
    , allowDupElemTypes := false
    , fixRegWidthCmp := true }
  let ws ← expectOk "widths-strict-parse" (parseWidthsBytes rawWidths)
  match mergeWidths strictCompat ws with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "strict CompatMode failed to reject dup width I8")
  let es ← expectOk "elems-strict-parse" (parseElemTypesBytes rawElems)
  match mergeElemTypes strictCompat es with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "strict CompatMode failed to reject dup xtype 2bf16")
  let cts ← expectOk "conv-strict-parse" (parseConvTablesBytes rawConvs)
  match mergeConvTables strictCompat cts with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "strict CompatMode failed to reject dup DFVSTR key 12")
  let mergedNumeric := mergeRegisters { strictCompat with fixRegWidthCmp := true } rawRegs
  let xmm0 := mergedNumeric.find? (·.name == "XMM0")
  assertTrue "XMM0 numeric width merge == 128"
    (xmm0.map (·.width) == some (.fixed 128))

public def runD0Checks : IO Unit := do
  let dgen := s!"{xedRoot}/dgen"
  let compat : CompatMode := {}
  -- 1..13: Metadata files in dgen/
  let fields ← checkFileRoundTrip "all-fields.txt" s!"{dgen}/all-fields.txt"
    parseFieldsBytes prettyFields
  assertTrue s!"fields count == 144 (got {fields.length})" (fields.length == 144)

  let rawRegsBytes ← IO.FS.readBinFile s!"{dgen}/all-registers.txt"
  let rawRegs ← checkFileRoundTrip "all-registers.txt" s!"{dgen}/all-registers.txt"
    parseRegistersBytes prettyRegisters
  assertTrue s!"raw registers count == 398 (got {rawRegs.length})" (rawRegs.length == 398)
  let regs := mergeRegisters compat rawRegs
  assertTrue s!"unique registers count == 366 (got {regs.length})" (regs.length == 366)
  let _ := rawRegsBytes

  let rawWidthsBytes ← IO.FS.readBinFile s!"{dgen}/all-widths.txt"
  let rawWidths ← checkFileRoundTrip "all-widths.txt" s!"{dgen}/all-widths.txt"
    parseWidthsBytes prettyWidths
  assertTrue s!"raw widths count == 140 (got {rawWidths.length})" (rawWidths.length == 140)
  let widths ← expectOk "mergeWidths" (mergeWidths compat rawWidths)
  assertTrue s!"unique widths count == 139 (got {widths.length})" (widths.length == 139)

  let extraWidths ← checkFileRoundTrip "all-extra-widths.txt" s!"{dgen}/all-extra-widths.txt"
    parseExtraWidthsBytes prettyExtraWidths
  assertTrue s!"extra widths count == 115 (got {extraWidths.length})"
    (extraWidths.length == 115)

  let rawElemsBytes ← IO.FS.readBinFile s!"{dgen}/all-element-types.txt"
  let rawElems ← checkFileRoundTrip "all-element-types.txt" s!"{dgen}/all-element-types.txt"
    parseElemTypesBytes prettyElemTypes
  assertTrue s!"raw elem types count == 39 (got {rawElems.length})" (rawElems.length == 39)
  let elemTypes ← expectOk "mergeElemTypes" (mergeElemTypes compat rawElems)
  assertTrue s!"unique elem types count == 38 (got {elemTypes.length})"
    (elemTypes.length == 38)

  let elemTypeBases ← checkFileRoundTrip "all-element-type-base.txt"
    s!"{dgen}/all-element-type-base.txt" parseMetaEnumBytes prettyMetaEnum
  assertTrue "all-element-type-base non-empty" (!elemTypeBases.entries.isEmpty)

  let errorsEnum ← checkFileRoundTrip "all-errors.txt" s!"{dgen}/all-errors.txt"
    parseMetaEnumBytes prettyMetaEnum
  assertTrue "all-errors non-empty" (!errorsEnum.entries.isEmpty)

  let stateMacros ← checkFileRoundTrip "all-state.txt" s!"{dgen}/all-state.txt"
    parseStateBytes prettyState
  assertTrue s!"state macros count == 152 (got {stateMacros.length})"
    (stateMacros.length == 152)

  let rawConvBytes ← IO.FS.readBinFile s!"{dgen}/all-conversion-table.txt"
  let rawConvs ← checkFileRoundTrip "all-conversion-table.txt"
    s!"{dgen}/all-conversion-table.txt" parseConvTablesBytes prettyConvTables
  let convTables ← expectOk "mergeConvTables" (mergeConvTables compat rawConvs)
  assertTrue s!"conv tables count == 5 (got {convTables.length})" (convTables.length == 5)

  let ptrNames ← checkFileRoundTrip "all-pointer-names.txt" s!"{dgen}/all-pointer-names.txt"
    parsePtrNamesBytes prettyPtrNames
  assertTrue s!"ptr names count == 7 (got {ptrNames.length})" (ptrNames.length == 7)

  let chips ← checkFileRoundTrip "all-chip-models.txt" s!"{dgen}/all-chip-models.txt"
    parseChipDeclsBytes prettyChipDecls
  assertTrue s!"chips count == 73 (got {chips.length})" (chips.length == 73)

  let cpuid ← checkFileRoundTrip "all-cpuid.txt" s!"{dgen}/all-cpuid.txt"
    parseCpuidEntriesBytes prettyCpuidEntries
  assertTrue s!"cpuid entries non-empty (got {cpuid.length})" (!cpuid.isEmpty)

  let maps ← checkFileRoundTrip "all-map-descriptions.txt" s!"{dgen}/all-map-descriptions.txt"
    parseMapDescsBytes prettyMapDescs
  assertTrue s!"opcode maps count == 20 (got {maps.length})" (maps.length == 20)

  -- CompatMode strict rejections & XMM0 numeric fix
  checkCompatRejections rawWidthsBytes rawElemsBytes rawConvBytes rawRegs

  -- 14..17: Pattern & spine files in dgen/
  let spineItems ← checkFileRoundTrip "all-dec-spine.txt" s!"{dgen}/all-dec-spine.txt"
    (parsePatItemsBytes false) prettyPatItems
  let spineNts := mergeNts (extractNtDefs spineItems)
  assertTrue s!"spine NTs count == 1 (got {spineNts.length})" (spineNts.length == 1)
  let some decSpine := spineNts.head? | throw (IO.userError "missing spine NT")

  let decItems ← checkFileRoundTrip "all-dec-patterns.txt" s!"{dgen}/all-dec-patterns.txt"
    (parsePatItemsBytes false) prettyPatItems
  let decNtBlocks := extractNtDefs decItems
  let decNts := mergeNts decNtBlocks
  assertTrue s!"dec NTs unique count == 264 (got {decNts.length})" (decNts.length == 264)

  let encDecItems ← checkFileRoundTrip "all-enc-dec-patterns.txt"
    s!"{dgen}/all-enc-dec-patterns.txt" (parsePatItemsBytes false) prettyPatItems
  let encDecNts := mergeNts (extractNtDefs encDecItems)
  assertTrue s!"enc-dec NTs count == 188 (got {encDecNts.length})" (encDecNts.length == 188)

  let encItems ← checkFileRoundTrip "all-enc-patterns.txt" s!"{dgen}/all-enc-patterns.txt"
    (parsePatItemsBytes true) prettyPatItems
  let encNts := mergeNts (extractNtDefs encItems)
  let encSeqs := mergeSeqs (extractSeqDefs encItems)
  assertTrue s!"enc NTs unique count == 127 (got {encNts.length})" (encNts.length == 127)
  assertTrue s!"enc SEQUENCEs unique count == 23 (got {encSeqs.length})" (encSeqs.length == 23)

  -- 18..25: All 8 standalone enum/*.txt files
  let mut enumPairs : Array (String × MetaEnum) := #[]
  for fname in enumFiles do
    let m ← checkFileRoundTrip fname s!"{xedRoot}/enum/{fname}"
      parseMetaEnumBytes prettyMetaEnum
    assertTrue s!"{fname} non-empty" (!m.entries.isEmpty)
    enumPairs := enumPairs.push (fname, m)

  -- Build full XedDb and validate ILD specification
  let db : XedDb :=
    { fields := fields.toArray
    , registers := regs.toArray
    , widths := widths.toArray
    , extraWidths := extraWidths.toArray
    , elemTypes := elemTypes.toArray
    , elemTypeBases := elemTypeBases
    , errors := errorsEnum
    , enums := enumPairs
    , maps := maps.toArray
    , state := stateMacros.toArray
    , convTables := convTables.toArray
    , ptrNames := ptrNames.toArray
    , chips := chips.toArray
    , cpuid := cpuid.toArray
    , decSpine := decSpine
    , decNts := decNts.toArray
    , encDecNts := encDecNts.toArray
    , encNts := encNts.toArray
    , encSeqs := encSeqs.toArray }
  let sum := ildSummary db.decSpine db.maps.toList db.decNts
  assertTrue "ILD spineValid" sum.spineValid
  assertTrue "ILD mapsConsistent" sum.mapsConsistent
  IO.println s!"XED v2026.08.23 D0 OK: 25/25 files parsed & round-tripped;"
  IO.println (s!"  fields={db.fields.size} regs={db.registers.size}/{rawRegs.length} " ++
    s!"widths={db.widths.size}/{rawWidths.length} extraWidths={db.extraWidths.size} " ++
    s!"elemTypes={db.elemTypes.size}/{rawElems.length} state={db.state.size}")
  IO.println (s!"  convTables={db.convTables.size} ptrNames={db.ptrNames.size} " ++
    s!"chips={db.chips.size} cpuid={db.cpuid.size} maps={db.maps.size} " ++
    s!"enums={db.enums.size}")
  IO.println (s!"  decNts={db.decNts.size}/{decNtBlocks.length} " ++
    s!"encDecNts={db.encDecNts.size} encNts={db.encNts.size} " ++
    s!"encSeqs={db.encSeqs.size} ildModrm={sum.modrmNtCount} " ++
    s!"ildDisp={sum.dispNtCount} ildImm={sum.immNtCount}")


#assert_std3 xed_d0_fields_roundtrip
#assert_std3 xed_d0_registers_roundtrip
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``xed_d0_widths_roundtrip, ``xed_d0_extra_widths_roundtrip, ``xed_d0_elem_types_roundtrip,
  ``xed_d0_ptr_names_roundtrip, ``xed_d0_state_roundtrip, ``xed_d0_metaenum_roundtrip,
  ``xed_d0_conv_tables_roundtrip, ``xed_d0_chip_models_roundtrip, ``xed_d0_cpuid_roundtrip,
  ``xed_d0_map_descs_roundtrip, ``xed_d0_pat_items_roundtrip, ``xed_d0_pat_tok_roundtrip,
  ``xed_d0_action_roundtrip, ``xed_d0_ild_spine_sound, ``xed_d0_ild_maps_sound]

end LeanQbeTest.T.XedSpecD0Test

public def main : IO Unit := LeanQbeTest.T.XedSpecD0Test.runD0Checks
