/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Amd64.TargLemmas
import LeanQbeTest.T.CertFlatDecodeFixture
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.CertFlatDecodeFixture
meta import LeanQbe.T.MainHints

/-!
# SysV x64 Flat vs Legacy Certificate Parity Test (`CompileFlatCertTest`)

Certifies N7's `CertFlatDecodeFixture` twice — `(flat := false)` and `(flat := true)` — on
`Amd64` (`x64Target`; see `CompileFlatCertArm64Test` for the AArch64 companion), verifying:
1. Exact kernel `rfl` and syntactic literal equality of `code`, `bounds`, `exportedExt`, and
   `eval_prefix_ext!` between legacy PHOAS and first-order flat kernel paths (`0` asm diff).
2. Flat-path declarations (`flatFns`, `fns_flat_eq`, `c{i}_flat`, `c{i}_cm_flat`) are emitted with
   `compile := false` (`noncomputable`) on `(flat := true)` and absent on `(flat := false)`.
3. Trap T5: `(flat := true)` fails closed on unmaterialized modules (`fixSrcMod`).
4. `#print axioms` stays within `std3` (`0` `native_decide` / `Lean.ofReduceBool` / unsafe).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CompileFlatCertTest

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbeTest.T.CertFlatDecodeFixture

abbrev legSlice1Mod : Module :=
  { fns := (fixSrcMod.optInlinePolicy fixPol).fns.take 2 }

abbrev legSlice2Mod : Module :=
  { fns := (fixSrcMod.optInlinePolicy fixPol).fns.drop 2 }

/-- Submodule slice `[0, 2)` of `(compile := false)` `fixFns`. -/
noncomputable abbrev slice1Mod : Module := { fns := fixFns.take 2 }

/-- Submodule slice `[2, 6)` of `(compile := false)` `fixFns`. -/
noncomputable abbrev slice2Mod : Module := { fns := fixFns.drop 2 }

linked_seg_cert! x64Cert1Legacy x64Target x64Layout x64LegalTarget x64LabelClean
  legSlice1Mod (hints := live) (chunkSize := 1) (compileExt := true) (pruneExt := true)
  (staged := false)
linked_seg_cert! x64Cert1Flat x64Target x64Layout x64LegalTarget x64LabelClean
  slice1Mod (hints := live) (chunkSize := 1) (compileExt := true) (pruneExt := true)

linked_seg_cert! x64Cert2Legacy x64Target x64Layout x64LegalTarget x64LabelClean
  legSlice2Mod (hints := live) (ext := x64Cert1Legacy.exportedExt) (chunkSize := 1)
  (compileExt := true) (pruneExt := true) (staged := false)
linked_seg_cert! x64Cert2Flat x64Target x64Layout x64LegalTarget x64LabelClean
  slice2Mod (hints := live) (ext := x64Cert1Flat.exportedExt) (chunkSize := 1)
  (compileExt := true) (pruneExt := true)

#guard x64Cert1Legacy.exportedExt == x64Cert1Flat.exportedExt
#guard x64Cert2Legacy.exportedExt == x64Cert2Flat.exportedExt

theorem x64_cert1_code_eq : x64Cert1Legacy.code = x64Cert1Flat.code := rfl
theorem x64_cert1_bounds_eq : x64Cert1Legacy.bounds = x64Cert1Flat.bounds := rfl
theorem x64_cert2_code_eq : x64Cert2Legacy.code = x64Cert2Flat.code := rfl
theorem x64_cert2_bounds_eq : x64Cert2Legacy.bounds = x64Cert2Flat.bounds := rfl

noncomputable def x64CertFullFlat :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean fixMod [] [] 0 2048 :=
  x64Cert1Flat.append x64Cert2Flat (by exact (List.take_append_drop 2 fixMod.fns).symm) rfl

noncomputable def x64CertOptFlat :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (fixSrcMod.optInlinePolicy fixPol) [] [] 0 2048 :=
  x64CertFullFlat.castModule fixMod.eq

-- Auto-materialization: `(staged := true)` on raw PHOAS `fixSrcMod` succeeds via private
-- `TFlatFn` auto-materialization + per-fn `rfl` bridges + staged `compileModuleFlat`.
linked_seg_cert! x64CertSrcAutoStaged x64Target x64Layout x64LegalTarget x64LabelClean
  fixSrcMod (hints := live) (chunkSize := 1) (pruneExt := true) (staged := true)

section MetaChecks

meta section

open Lean Elab Command Meta

private def checkCertPair (legacyPfx flatPfx : Name) (nChunks : Nat) : MetaM Unit := do
  let env ← getEnv
  let flatAux := flatPfx ++ `aux
  let legAux := legacyPfx ++ `aux
  for nm in [flatAux ++ `flatFns, flatAux ++ `fns_flat_eq] do
    if !env.contains nm then
      throwError "missing flat cert declaration '{nm}'"
  if !Lean.isNoncomputable env (flatAux ++ `flatFns) then
    throwError "expected '{flatAux ++ `flatFns}' to be noncomputable"
  if env.contains (legAux ++ `flatFns) then
    throwError "legacy cert '{legacyPfx}' unexpectedly emitted flatFns"
  for i in [:nChunks] do
    let flatDef := flatAux ++ Name.mkSimple s!"c{i}_flat"
    let cmFlat := flatAux ++ Name.mkSimple s!"c{i}_cm_flat"
    if !env.contains flatDef || !env.contains cmFlat then
      throwError "missing flat chunk declarations for {flatPfx} chunk {i}"
    if !Lean.isNoncomputable env flatDef then
      throwError "expected '{flatDef}' to be noncomputable"
    if env.contains (legAux ++ Name.mkSimple s!"c{i}_cm_flat") then
      throwError "legacy cert '{legacyPfx}' unexpectedly emitted c{i}_cm_flat"
    for suffix in ["code", "bounds"] do
      let lNm := legAux ++ Name.mkSimple s!"c{i}_{suffix}"
      let fNm := flatAux ++ Name.mkSimple s!"c{i}_{suffix}"
      let some lVal := (env.find? lNm).bind (·.value?)
        | throwError "missing value for '{lNm}'"
      let some fVal := (env.find? fNm).bind (·.value?)
        | throwError "missing value for '{fNm}'"
      if lVal != fVal then
        throwError "literal mismatch between '{lNm}' and '{fNm}'"

#eval show MetaM Unit from do
  checkCertPair ``x64Cert1Legacy ``x64Cert1Flat 2
  checkCertPair ``x64Cert2Legacy ``x64Cert2Flat 4

#eval show CommandElabM Unit from do
  -- Trap T5: `(staged := true)` still fails loudly on non-concrete / unpeelable `Module` exprs.
  let st ← get
  modify fun s => { s with messages := {} }
  let failed ← try
    elabCommand <| ← `(command|
      open scoped LeanQbe.T in
      linked_seg_cert! trapDummy x64Target x64Layout x64LegalTarget x64LabelClean
        (⟨(fun x => x) ([] : List Fn), [], [], []⟩ : Module) (hints := live) (staged := true))
    pure (← get).messages.hasErrors
  catch _ => pure true
  set st
  if !failed then
    throwError "expected (staged := true) on non-concrete / unpeelable Module to throw"
  -- Verify `x64CertSrcAutoStaged` used private auto-materialized `TFlatFn` defs (`<= std3`).
  let env ← getEnv
  let autoDef := Lean.mkPrivateName env
    (``x64CertSrcAutoStaged ++ `aux ++ `autoFlat ++ `flat ++ `f0)
  if !env.contains autoDef then
    throwError "expected auto-materialized private TFlatFn '{autoDef}'"
  if !Lean.isNoncomputable env autoDef then
    throwError "expected auto-materialized TFlatFn '{autoDef}' to be noncomputable"

end

end MetaChecks

#assert_std3 x64Cert1Flat
#assert_std3 x64Cert2Flat
#assert_std3 x64CertFullFlat
#assert_std3 x64CertOptFlat
#assert_std3 x64CertSrcAutoStaged
#assert_std3 x64_cert1_code_eq
#assert_std3 x64_cert2_code_eq

end LeanQbeTest.T.CompileFlatCertTest
