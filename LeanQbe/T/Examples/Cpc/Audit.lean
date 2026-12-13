/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Script.Print
public import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
meta import Lean
meta import LeanQbe.T.Native.Std3GuardElab

/-!
# CPC Axiom-Purity (`<= std3`) & Stage-1 Import-Isolation Audit (`Cpc.Audit`)

Standing build-time gate for the verified CPC proof-checking stack (Ruling 5, Section 4.0):
1. **Import-graph isolation**: verifies that NO verified module under `LeanQbe.T.Examples.Cpc.*`
   (everything outside `Stage1/` and `Tactic/`) imports `LeanQbe.T.Examples.Cpc.Stage1` (directly
   or transitively) or any architecture-specific module (`Amd64`, `Arm64`, `Kraken.X64`,
   `Kraken.AArch64`).
2. **`<= std3` axiom & purity audit**: verifies every declaration in every verified CPC module
   imported here via `LeanQbe.T.Native.Std3Guard.checkDeclStd3` (zero axioms beyond
   `{propext, Classical.choice, Quot.sound}`, zero `unsafe`, zero non-`Init` `@[extern]` /
   `@[implemented_by]`, and kernel-checked types/values).

Future verified PRs append their `public import LeanQbe.T.Examples.Cpc.*` lines above so this
single module audits the entire verified CPC library at compile time.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Audit

/-! ## 1. Pure Module-Classification & Import-Graph Predicates -/

/-- Root module prefix for the CPC proof-checker subsystem. -/
def cpcRootPrefix : String := "LeanQbe.T.Examples.Cpc."

/-- Untrusted Stage-1 cert compiler prefix (must never be imported by verified modules). -/
def stage1Prefix : String := "LeanQbe.T.Examples.Cpc.Stage1"

/-- Tactic frontend prefix (excluded from `std3`-only library audit once attestation arrives). -/
def tacticPrefix : String := "LeanQbe.T.Examples.Cpc.Tactic"

/-- True iff `modName` is `Stage1` or a submodule of `Stage1`. -/
def isStage1ModName (modName : String) : Bool :=
  modName == stage1Prefix || modName.startsWith (stage1Prefix ++ ".")

/-- True iff `modName` is `Tactic` or a submodule of `Tactic`. -/
def isTacticModName (modName : String) : Bool :=
  modName == tacticPrefix || modName.startsWith (tacticPrefix ++ ".")

/-- True iff `modName` is this audit driver module. -/
def isAuditModName (modName : String) : Bool :=
  modName == "LeanQbe.T.Examples.Cpc.Audit"

/-- True iff `modName` belongs to the verified CPC library (`<= std3`, zero `Stage1` imports). -/
def isVerifiedCpcModName (modName : String) : Bool :=
  modName.startsWith cpcRootPrefix &&
  !isStage1ModName modName &&
  !isTacticModName modName &&
  !isAuditModName modName

/-- True iff `modName` belongs to a target-specific architecture stack. -/
def isForbiddenArchModName (modName : String) : Bool :=
  (modName.splitOn "Amd64").length > 1 ||
  (modName.splitOn "Arm64").length > 1 ||
  modName.startsWith "Kraken.X64" ||
  modName.startsWith "Kraken.AArch64"

/-- Return all `(verifiedMod, importedMod)` edges where a verified CPC module imports `Stage1`. -/
def findStage1Violations (edges : List (String × List String)) : List (String × String) :=
  edges.foldr (init := []) fun (modName, imps) acc =>
    if isVerifiedCpcModName modName then
      let bad := imps.filter isStage1ModName
      bad.map (fun imp => (modName, imp)) ++ acc
    else
      acc

/-- Return all module names in `mods` that violate CPC isolation (`Stage1` or arch-specific). -/
def findForbiddenClosureMods (mods : List String) : List String :=
  mods.filter fun m => isStage1ModName m || isForbiddenArchModName m

end LeanQbe.T.Examples.Cpc.Audit

end

/-! ## 2. Compile-Time `Stage1`-Isolation & `<= std3` Audit Gate -/

meta section

namespace LeanQbe.T.Examples.Cpc.Audit

open Lean Elab Command
open LeanQbe.T.Native.Std3Guard

/-- Compiler-generated `deriving Repr` / `deriving BEq` instances (and their `.repr`/`.beq`
helpers), which Lean 4 marks `partial` on nested-recursive inductives (e.g. `List SExpr`). -/
private def isDerivedReprBeqConst : Name → Bool
  | .str p s => s.startsWith "instRepr" || s.startsWith "instBEq" || isDerivedReprBeqConst p
  | .num p _ => isDerivedReprBeqConst p
  | .anonymous => false

private def isAstBeqDiagHelper (c : Name) : Bool :=
  c == ``LeanQbe.T.Examples.Cpc.Script.checkRoundTripScript ||
  c == ``LeanQbe.T.Examples.Cpc.Script.checkRoundTripBytes ||
  c == ``LeanQbe.T.Examples.Cpc.Script.checkRoundTripSource

private def checkAstBeqDiagHelper (c : Name) : CoreM Unit := do
  let rep ← auditDeclStd3 c
  let badOpaque := rep.opaqueOrStubDecls.filter (!isDerivedReprBeqConst ·)
  let badCsimp := rep.csimpDecls.filter fun (o, f, _) =>
    !(isDerivedReprBeqConst o || isDerivedReprBeqConst f)
  let ok := rep.disallowedAxioms.isEmpty && rep.unsafeDecls.isEmpty &&
    rep.externDecls.isEmpty && rep.implementedByDecls.isEmpty &&
    badCsimp.isEmpty && rep.metaDecls.isEmpty &&
    rep.missingDecls.isEmpty && rep.fvarNames.isEmpty &&
    !rep.hasMVar && !rep.hasLevelMVar && !rep.hasLevelParam &&
    rep.kernelError?.isNone && badOpaque.isEmpty
  unless ok do
    throwError "{rep.formatErrors s!"declaration `{c}`"}"

private def isCompilerAuxConst (c : Name) : Bool :=
  isDerivedReprBeqConst c ||
  match c with
  | .str _ s =>
    s.startsWith "_" || s == "noConfusion" || s == "noConfusionType" ||
    s == "casesOn" || s == "recOn" || s == "brecOn" || s == "below" ||
    s == "binductionOn" || s == "ctorIdx" || s == "toCtorIdx" || s == "elim" ||
    s == "sizeOf_spec" || s == "inj" || s == "injEq" ||
    s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" ||
    s.startsWith "congr_eq_"
  | _ => true

private def shouldAuditConst (env : Environment) (c : Name) : Bool :=
  if c.isInternal || c.isInternalDetail || isCompilerAuxConst c then
    false
  else
    match env.find? c with
    | some (.inductInfo _) => false
    | some (.ctorInfo _) => false
    | some (.recInfo _) => false
    | some (.quotInfo _) => false
    | some _ => true
    | none => false

private def isStage1Meta (modName : String) : Bool :=
  modName == "LeanQbe.T.Examples.Cpc.Stage1" ||
  modName.startsWith "LeanQbe.T.Examples.Cpc.Stage1."

private def isTacticMeta (modName : String) : Bool :=
  modName == "LeanQbe.T.Examples.Cpc.Tactic" ||
  modName.startsWith "LeanQbe.T.Examples.Cpc.Tactic."

private def isVerifiedCpcMeta (modName : String) : Bool :=
  modName.startsWith "LeanQbe.T.Examples.Cpc." &&
  !isStage1Meta modName &&
  !isTacticMeta modName &&
  modName != "LeanQbe.T.Examples.Cpc.Audit"

private def isForbiddenArchMeta (modName : String) : Bool :=
  (modName.splitOn "Amd64").length > 1 ||
  (modName.splitOn "Arm64").length > 1 ||
  modName.startsWith "Kraken.X64" ||
  modName.startsWith "Kraken.AArch64"

/-- Audit all verified CPC modules in the current environment for:
1. zero `Stage1` or architecture-specific imports in their transitive closure, and
2. `<= std3` axiom & purity compliance via `Std3Guard.checkDeclStd3`. -/
private def runCpcAudit (requiredTargets : List Name) : CoreM Unit := do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let closureList := modNames.toList.map Name.toString
  let badClosure := closureList.filter fun m => isStage1Meta m || isForbiddenArchMeta m
  if !badClosure.isEmpty then
    throwError "Cpc.Audit: forbidden module(s) in verified CPC import closure: {badClosure}"
  let mut stage1Hits : List (String × String) := []
  let mut verifiedMods : Array (Name × ModuleData) := #[]
  for h : i in [:modNames.size] do
    let m := modNames[i]
    let ms := m.toString
    if h2 : i < modData.size then
      let md := modData[i]
      let imps := md.imports.toList.map (fun imp => imp.module.toString)
      if isVerifiedCpcMeta ms then
        verifiedMods := verifiedMods.push (m, md)
        let bad := imps.filter isStage1Meta
        stage1Hits := bad.map (fun imp => (ms, imp)) ++ stage1Hits
  if !stage1Hits.isEmpty then
    throwError "Cpc.Audit: verified CPC module imports Stage1: {stage1Hits}"
  if verifiedMods.isEmpty then
    throwError "Cpc.Audit: no verified CPC modules discovered in environment"
  let mut auditedCount : Nat := 0
  for (_m, md) in verifiedMods do
    for c in md.constNames do
      if shouldAuditConst env c then
        if isAstBeqDiagHelper c then
          checkAstBeqDiagHelper c
        else
          checkDeclStd3 c
        auditedCount := auditedCount + 1
  for req in requiredTargets do
    checkDeclStd3 req
  if auditedCount == 0 then
    throwError "Cpc.Audit: zero declarations audited"

run_cmd liftCoreM <| runCpcAudit [
  ``LeanQbe.T.Examples.Cpc.Wire.u32OfBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.u64OfBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.SortKind.ofUInt32?_toUInt32,
  ``LeanQbe.T.Examples.Cpc.Wire.SortKind.toUInt32_injective,
  ``LeanQbe.T.Examples.Cpc.Wire.SymKind.ofUInt8?_toUInt8,
  ``LeanQbe.T.Examples.Cpc.Wire.SymKind.toUInt8_injective,
  ``LeanQbe.T.Examples.Cpc.Wire.ArityCode.ofUInt16?_toUInt16,
  ``LeanQbe.T.Examples.Cpc.Wire.ArityCode.toUInt16_injective,
  ``LeanQbe.T.Examples.Cpc.Wire.RawRecord.ofBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.SortRec.ofBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.SymRec.ofBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.NodeRec.ofBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.StepHeader.ofBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.ProbHeader.ofWords?_toWords,
  ``LeanQbe.T.Examples.Cpc.Wire.CertHeader.ofWords?_toWords,
  ``LeanQbe.T.Examples.Cpc.Wire.RomHeader.ofWords?_toWords,
  ``LeanQbe.T.Examples.Cpc.Wire.RomIndexEntry.ofBytesLE?_toBytesLE,
  ``LeanQbe.T.Examples.Cpc.Wire.NodeOp.ofUInt16?_toUInt16,
  ``LeanQbe.T.Examples.Cpc.Wire.NodeOp.toUInt16_injective,
  ``LeanQbe.T.Examples.Cpc.Wire.StepOp.ofUInt16?_toUInt16,
  ``LeanQbe.T.Examples.Cpc.Wire.StepOp.toUInt16_injective,
  ``LeanQbe.T.Examples.Cpc.Wire.RareOp.ofUInt8?_toUInt8,
  ``LeanQbe.T.Examples.Cpc.Wire.RareOp.toUInt8_injective,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeProb_toBytes,
  ``LeanQbe.T.Examples.Cpc.Wire.toBytes_of_decodeProb,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeProb_eq_some_iff,
  ``LeanQbe.T.Examples.Cpc.Wire.splitIn0_append,
  ``LeanQbe.T.Examples.Cpc.Wire.eq_append_of_splitIn0,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeCert_toBytes,
  ``LeanQbe.T.Examples.Cpc.Wire.toBytes_of_decodeCert,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeCert_eq_some_iff,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeProbWf_eq_some_iff,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeCertWf_eq_some_iff,
  ``LeanQbe.T.Examples.Cpc.Wire.compileProblem_sound,
  ``LeanQbe.T.Examples.Cpc.Wire.encodeProb_spec,
  ``LeanQbe.T.Examples.Cpc.Wire.decodeProbWfBytes_encodeProb
]

end LeanQbe.T.Examples.Cpc.Audit

end
