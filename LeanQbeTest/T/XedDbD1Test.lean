/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Xed.Spec
import LeanQbe.T.Examples.Xed.Db
import LeanQbeTest.T.XedDbD1KernelTest
meta import LeanQbe.T.Examples.Xed.Spec
meta import LeanQbe.T.Examples.Xed.Db

/-!
# Intel XED `v2026.08.23` D1 Full-Corpus Parse, Round-Trip, Lowering & Live Decode Tests

1. Live IO harness (`runD1Checks` / `main`) parsing and round-tripping ALL `28/28`
   vendored XED `v2026.08.23` files (`20` `dgen/all-*.txt` incl.
   `all-{dec,enc,enc2}-instructions.txt` + `8` `enum/*.txt`).
2. Runs `lowerDb` in both default compat (`ignoreEncVersion := true`) and strict modes,
   reconciling exact `v2026.08.23` `read_xed_db` (`10,994`), `generator` (`11,018` /
   `11,019` table nodes with `INVALID`), `read-encfile` (`11,013`), and `enc2` (`0`) counts.
3. Validates `checkDbWfStatic` (forms, fields, and full 264-NT stratification/acyclicity)
   on the full lowered `v2026.08.23` DB.
4. Executes live `decodeOne?` directly against the full 11,018-form `LoweredXedDb` across
   legacy, REX, `0F`, ModRM/SIB/disp/RIP-rel, branches, VEX2, and VEX3 x86-64 encodings.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.XedDbD1Test

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaEnumParser
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.MetaParser3
open LeanQbe.T.Examples.Xed.Spec.PatParser
open LeanQbe.T.Examples.Xed.Spec.InstParser
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Lower
open LeanQbe.T.Examples.Xed.Db.Semantics

private def xedRoot : String := "third_party/xed-v2026.08.23"

private def enumFiles : List String :=
  [ "xed-addr-width-enum.txt"
  , "xed-flag-action-enum.txt"
  , "xed-flag-enum.txt"
  , "xed-machine-modes-enum.txt"
  , "xed-operand-action-enum.txt"
  , "xed-operand-visibility-enum.txt"
  , "xed-reg-role.enum.txt"
  , "xed-syntax-enum.txt" ]

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label}: parse/merge failed: {e}")

private def assertTrue (label : String) (b : Bool) : IO Unit :=
  if b then pure () else throw (IO.userError s!"assertion failed: {label}")

private def checkFileRoundTrip {α : Type} [BEq α] (label path : String)
    (parseBytes : ByteArray → Except String α) (pretty : α → String) : IO α := do
  let raw ← IO.FS.readBinFile path
  let ast ← expectOk s!"{label} (raw)" (parseBytes raw)
  let txt := pretty ast
  let ast2 ← expectOk s!"{label} (roundtrip)" (parseBytes txt.toUTF8)
  if ast != ast2 then
    throw (IO.userError s!"{label}: round-trip AST mismatch")
  pure ast

private def mkBytes (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private def splitItems (items : List InstItem) : Array String × Array InstBlock :=
  let udels := items.filterMap fun | .udelete u => some u | .block _ => none
  let blks := items.filterMap fun | .block b => some b | .udelete _ => none
  (udels.toArray, blks.toArray)

private def explicitOps (i : XedDecodedInst) : List DecOp :=
  i.ops.filter fun (o : DecOp) => o.vis != .supp

private def opRegs (i : XedDecodedInst) : List (Option String) :=
  (explicitOps i).map fun (o : DecOp) => o.reg?

private def opImms (i : XedDecodedInst) : List (Option Nat) :=
  (explicitOps i).map fun (o : DecOp) => o.imm?

private def hasSuppReg (i : XedDecodedInst) (reg : String) : Bool :=
  i.ops.any fun (o : DecOp) => o.vis == .supp && o.reg? == some reg

private def checkLiveDecode (db : LoweredXedDb) (label : String) (bs : List UInt8)
    (expIclass : String) (expLen : Nat) (extra : XedDecodedInst → Bool := fun _ => true) :
    IO Unit := do
  match decodeOne? db .long64 (mkBytes bs) with
  | none =>
    throw (IO.userError s!"live decode failed (none): {label}")
  | some inst =>
    if inst.iclass != expIclass || inst.len != expLen || !extra inst then
      throw (IO.userError
        (s!"live decode mismatch for {label}: got iclass={inst.iclass} len={inst.len} " ++
         s!"iform={inst.iform} regs={repr (opRegs inst)} " ++
         s!"imms={repr (opImms inst)}"))
    pure ()

private def loadD0Db (compat : CompatMode) : IO XedDb := do
  let dgen := s!"{xedRoot}/dgen"
  let fields ← checkFileRoundTrip "all-fields.txt" s!"{dgen}/all-fields.txt"
    parseFieldsBytes prettyFields
  let rawRegs ← checkFileRoundTrip "all-registers.txt" s!"{dgen}/all-registers.txt"
    parseRegistersBytes prettyRegisters
  let regs := mergeRegisters compat rawRegs
  let rawWidths ← checkFileRoundTrip "all-widths.txt" s!"{dgen}/all-widths.txt"
    parseWidthsBytes prettyWidths
  let widths ← expectOk "mergeWidths" (mergeWidths compat rawWidths)
  let extraWidths ← checkFileRoundTrip "all-extra-widths.txt" s!"{dgen}/all-extra-widths.txt"
    parseExtraWidthsBytes prettyExtraWidths
  let rawElems ← checkFileRoundTrip "all-element-types.txt" s!"{dgen}/all-element-types.txt"
    parseElemTypesBytes prettyElemTypes
  let elemTypes ← expectOk "mergeElemTypes" (mergeElemTypes compat rawElems)
  let elemTypeBases ← checkFileRoundTrip "all-element-type-base.txt"
    s!"{dgen}/all-element-type-base.txt" parseMetaEnumBytes prettyMetaEnum
  let errorsEnum ← checkFileRoundTrip "all-errors.txt" s!"{dgen}/all-errors.txt"
    parseMetaEnumBytes prettyMetaEnum
  let stateMacros ← checkFileRoundTrip "all-state.txt" s!"{dgen}/all-state.txt"
    parseStateBytes prettyState
  let rawConvs ← checkFileRoundTrip "all-conversion-table.txt"
    s!"{dgen}/all-conversion-table.txt" parseConvTablesBytes prettyConvTables
  let convTables ← expectOk "mergeConvTables" (mergeConvTables compat rawConvs)
  let ptrNames ← checkFileRoundTrip "all-pointer-names.txt" s!"{dgen}/all-pointer-names.txt"
    parsePtrNamesBytes prettyPtrNames
  let chips ← checkFileRoundTrip "all-chip-models.txt" s!"{dgen}/all-chip-models.txt"
    parseChipDeclsBytes prettyChipDecls
  let cpuid ← checkFileRoundTrip "all-cpuid.txt" s!"{dgen}/all-cpuid.txt"
    parseCpuidEntriesBytes prettyCpuidEntries
  let maps ← checkFileRoundTrip "all-map-descriptions.txt" s!"{dgen}/all-map-descriptions.txt"
    parseMapDescsBytes prettyMapDescs
  let spineItems ← checkFileRoundTrip "all-dec-spine.txt" s!"{dgen}/all-dec-spine.txt"
    (parsePatItemsBytes false) prettyPatItems
  let some decSpine := (mergeNts (extractNtDefs spineItems)).head?
    | throw (IO.userError "missing spine NT")
  let decItems ← checkFileRoundTrip "all-dec-patterns.txt" s!"{dgen}/all-dec-patterns.txt"
    (parsePatItemsBytes false) prettyPatItems
  let decNts := mergeNts (extractNtDefs decItems)
  let encDecItems ← checkFileRoundTrip "all-enc-dec-patterns.txt"
    s!"{dgen}/all-enc-dec-patterns.txt" (parsePatItemsBytes false) prettyPatItems
  let encDecNts := mergeNts (extractNtDefs encDecItems)
  let encItems ← checkFileRoundTrip "all-enc-patterns.txt" s!"{dgen}/all-enc-patterns.txt"
    (parsePatItemsBytes true) prettyPatItems
  let encNts := mergeNts (extractNtDefs encItems)
  let encSeqs := mergeSeqs (extractSeqDefs encItems)
  let mut enumPairs : Array (String × MetaEnum) := #[]
  for fname in enumFiles do
    let m ← checkFileRoundTrip fname s!"{xedRoot}/enum/{fname}"
      parseMetaEnumBytes prettyMetaEnum
    enumPairs := enumPairs.push (fname, m)
  pure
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

public def runD1Checks : IO Unit := do
  let dgen := s!"{xedRoot}/dgen"
  let compat : CompatMode := { ignoreEncVersion := true }
  -- 1..25: Full D0 corpus parse + live round-trip
  let d0Db ← loadD0Db compat
  -- 26..28: All 3 D1 instruction files parse + live round-trip
  let decInstItems ← checkFileRoundTrip "all-dec-instructions.txt"
    s!"{dgen}/all-dec-instructions.txt" parseInstItemsBytes prettyInstItems
  let encInstItems ← checkFileRoundTrip "all-enc-instructions.txt"
    s!"{dgen}/all-enc-instructions.txt" parseInstItemsBytes prettyInstItems
  let enc2InstItems ← checkFileRoundTrip "all-enc2-instructions.txt"
    s!"{dgen}/all-enc2-instructions.txt" parseInstItemsBytes prettyInstItems

  let (decUDel, decBlks) := splitItems decInstItems
  let (encUDel, encBlks) := splitItems encInstItems
  let (_, enc2Blks) := splitItems enc2InstItems
  let fullDb : XedDb :=
    { d0Db with
      decInsts := decBlks
    , decUDel := decUDel
    , encInsts := encBlks
    , encUDel := encUDel }

  -- Lower full v2026.08.23 DB (compat mode + strict enc version mode)
  let lowered ← expectOk "lowerDb (compat)" (lowerDb compat fullDb enc2Blks)
  let loweredStrict ← expectOk "lowerDb (strict)"
    (lowerDb { compat with ignoreEncVersion := false } fullDb enc2Blks)
  let c := lowered.counts

  assertTrue s!"rawDecBlocks == 9141 (got {c.rawDecBlocks})" (c.rawDecBlocks == 9141)
  assertTrue s!"rawDecForms == 11013 (got {c.rawDecForms})" (c.rawDecForms == 11013)
  assertTrue s!"rawEncBlocks == 9141 (got {c.rawEncBlocks})" (c.rawEncBlocks == 9141)
  assertTrue s!"rawEncForms == 11013 (got {c.rawEncForms})" (c.rawEncForms == 11013)
  assertTrue s!"rawEnc2Blocks == 0 (got {c.rawEnc2Blocks})" (c.rawEnc2Blocks == 0)
  assertTrue s!"rawEnc2Forms == 0 (got {c.rawEnc2Forms})" (c.rawEnc2Forms == 0)
  assertTrue s!"udeleteDroppedDec == 16 (got {c.udeleteDroppedDec})"
    (c.udeleteDroppedDec == 16)
  assertTrue s!"versionDroppedDec == 3 (got {c.versionDroppedDec})"
    (c.versionDroppedDec == 3)
  assertTrue s!"rangeExpandedDec == 24 (got {c.rangeExpandedDec})"
    (c.rangeExpandedDec == 24)
  assertTrue s!"readXedDbCount == 10994 (got {c.readXedDbCount})"
    (c.readXedDbCount == 10994)
  assertTrue s!"generatorDecCount == 11018 (got {c.generatorDecCount})"
    (c.generatorDecCount == 11018)
  assertTrue s!"generatorTableNodes == 11019 (got {c.generatorTableNodes})"
    (c.generatorTableNodes == 11019)
  assertTrue s!"decForms.size == 11018 (got {lowered.decForms.size})"
    (lowered.decForms.size == 11018)
  assertTrue s!"encDeleteDropped == 6 (got {c.encDeleteDropped})"
    (c.encDeleteDropped == 6)
  assertTrue s!"encRangeExpanded == 6 (got {c.encRangeExpanded})"
    (c.encRangeExpanded == 6)
  assertTrue s!"encFormsCount == 11013 (got {c.encFormsCount})"
    (c.encFormsCount == 11013)
  assertTrue s!"encForms.size == 11013 (got {lowered.encForms.size})"
    (lowered.encForms.size == 11013)
  assertTrue s!"enc2Forms.size == 0 (got {lowered.enc2Forms.size})"
    (lowered.enc2Forms.size == 0)
  assertTrue s!"strict encForms.size == 10994 (got {loweredStrict.encForms.size})"
    (loweredStrict.encForms.size == 10994)

  -- Static WF + 264-NT stratification + pairwise disjointness on the FULL 11,018-form DB
  assertTrue "checkDbWfStatic lowered == true" (checkDbWfStatic lowered)
  assertTrue "checkFormsDisjoint lowered == true"
    (checkFormsDisjoint lowered.decForms.toList)
  assertTrue "checkDbWf lowered == true" (checkDbWf lowered)

  -- Live decodeOne? checks directly against the FULL 11,018-form DB
  checkLiveDecode lowered "NOP (90)" [0x90] "NOP" 1
  checkLiveDecode lowered "RET_NEAR (C3)" [0xC3] "RET_NEAR" 1
  checkLiveDecode lowered "MOV RAX, RBX (48 89 D8)" [0x48, 0x89, 0xD8] "MOV" 3 fun i =>
    opRegs i == [some "RAX", some "RBX"]
  checkLiveDecode lowered "ADD RAX, RDI (48 01 F8)" [0x48, 0x01, 0xF8] "ADD" 3 fun i =>
    opRegs i == [some "RAX", some "RDI"] && hasSuppReg i "RFLAGS"
  checkLiveDecode lowered "ADD RAX, 1 (48 83 C0 01)" [0x48, 0x83, 0xC0, 0x01] "ADD" 4 fun i =>
    opRegs i == [some "RAX", none] && opImms i == [none, some 1]
  checkLiveDecode lowered "MOV RAX, imm64"
    [0x48, 0xB8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08] "MOV" 10 fun i =>
    opRegs i == [some "RAX", none] && opImms i == [none, some 0x0807060504030201]
  checkLiveDecode lowered "IMUL RAX, RBX (48 0F AF C3)" [0x48, 0x0F, 0xAF, 0xC3] "IMUL" 4 fun i =>
    opRegs i == [some "RAX", some "RBX"]
  checkLiveDecode lowered "MOVZX EAX, CL (0F B6 C1)" [0x0F, 0xB6, 0xC1] "MOVZX" 3 fun i =>
    opRegs i == [some "EAX", some "CL"]
  checkLiveDecode lowered "LEA RAX, [RSP+RCX*4+0x10]" [0x48, 0x8D, 0x44, 0x8C, 0x10] "LEA" 5
    fun i => i.env.get "SIB" == 1 && i.env.get "SIBSCALE" == 2 && i.env.get "DISP" == 0x10
  checkLiveDecode lowered "MOV RAX, [RIP+0x12345678]"
    [0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12] "MOV" 7 fun i =>
    i.env.get "DISP" == 0x12345678 && i.env.get "DISP_WIDTH" == 32
  checkLiveDecode lowered "JMP rel8 (EB 04)" [0xEB, 0x04] "JMP" 2 fun i =>
    (opImms i).head? == some (some 4)
  checkLiveDecode lowered "CALL_NEAR rel32 (E8 10 00 00 00)"
    [0xE8, 0x10, 0x00, 0x00, 0x00] "CALL_NEAR" 5 fun i =>
    (opImms i).head? == some (some 0x10)
  checkLiveDecode lowered "JZ rel32 (0F 84 20 00 00 00)"
    [0x0F, 0x84, 0x20, 0x00, 0x00, 0x00] "JZ" 6 fun i =>
    (opImms i).head? == some (some 0x20)
  checkLiveDecode lowered "SHLX RAX, RBX, RDX (C4 E2 E9 F7 C3)"
    [0xC4, 0xE2, 0xE9, 0xF7, 0xC3] "SHLX" 5 fun i =>
    opRegs i == [some "RAX", some "RBX", some "RDX"]
  checkLiveDecode lowered "RORX RAX, RBX, 7 (C4 E3 FB F0 C3 07)"
    [0xC4, 0xE3, 0xFB, 0xF0, 0xC3, 0x07] "RORX" 6 fun i =>
    opRegs i == [some "RAX", some "RBX", none] && opImms i == [none, none, some 7]
  checkLiveDecode lowered "VZEROUPPER (C5 F8 77)" [0xC5, 0xF8, 0x77] "VZEROUPPER" 3
  checkLiveDecode lowered "BSWAP EAX (0F C8)" [0x0F, 0xC8] "BSWAP" 2 fun i =>
    opRegs i == [some "EAX"]
  checkLiveDecode lowered "BSWAP RAX (48 0F C8)" [0x48, 0x0F, 0xC8] "BSWAP" 3 fun i =>
    opRegs i == [some "RAX"]
  checkLiveDecode lowered "BSWAP R8D (41 0F C8)" [0x41, 0x0F, 0xC8] "BSWAP" 3 fun i =>
    opRegs i == [some "R8D"]
  checkLiveDecode lowered "BSWAP R15 (49 0F CF)" [0x49, 0x0F, 0xCF] "BSWAP" 3 fun i =>
    opRegs i == [some "R15"]

  IO.println "XED v2026.08.23 D1 OK: 28/28 files parsed & round-tripped;"
  IO.println (s!"  dec: rawBlocks={c.rawDecBlocks} rawForms={c.rawDecForms} " ++
    s!"udelDrop={c.udeleteDroppedDec} verDrop={c.versionDroppedDec} " ++
    s!"readXedDb={c.readXedDbCount} rangeExp=+{c.rangeExpandedDec} " ++
    s!"generator={c.generatorDecCount} tableNodes={c.generatorTableNodes}")
  IO.println (s!"  enc: rawBlocks={c.rawEncBlocks} rawForms={c.rawEncForms} " ++
    s!"encDelDrop={c.encDeleteDropped} rangeExp=+{c.encRangeExpanded} " ++
    s!"compat={c.encFormsCount} strict={loweredStrict.encForms.size} enc2={c.rawEnc2Forms}")
  IO.println "  checkDbWf=true; 20/20 live full-DB decodes passed!"

end LeanQbeTest.T.XedDbD1Test

public def main : IO Unit := LeanQbeTest.T.XedDbD1Test.runD1Checks
