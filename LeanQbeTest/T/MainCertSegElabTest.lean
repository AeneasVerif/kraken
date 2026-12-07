/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Amd64.TargLemmas
import LeanQbeTest.T.SegCertToy.Src1
import LeanQbeTest.T.SegCertToy.Build.Inl.S1
import LeanQbeTest.T.SegCertToy.Build.Inl.S2
import LeanQbeTest.T.SegCertToy.Build.Amd64.S1
import LeanQbeTest.T.SegCertToy.Build.Amd64.S2
import LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2
import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.SegCertToy.Src1
meta import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1
meta import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Live-Hint & `linked_seg_cert!` Verification (`MainCertSegElabTest`)

Tests `(hints := live)` across flat `seg_cert!` (unstaged, staged, and `exclude`), flat `fn_cert!`
(unstaged and staged), PHOAS fallback `seg_cert!`, and `linked_seg_cert!` (flat + PHOAS, live +
oracle), verifying exact kernel `rfl` parity with oracle-backed certs and `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.MainCertSegElabTest

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.Common.AxiomAudit
open scoped LeanQbe.T

#eval show Lean.CoreM Unit from do
  checkNoForbiddenMods "MainCertSegElabTest" (← Lean.getEnv).allImportedModuleNames
    isForbiddenArmMod

noncomputable def liveFlatMod : Module :=
  { fns := LeanQbeTest.T.SegCertToy.Build.Inl.S1.inl.fns, externs := [], exits := [] }

-- 1. Flat `seg_cert!` with `(hints := live)` (unstaged, staged, and `exclude`).
seg_cert! flatLiveCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S1.inl.fns
  (hints := live) (ext := []) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)

seg_cert! flatLiveStagedCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S1.inl.fns
  (hints := live) (ext := []) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (staged := true)

seg_cert! flatLiveExclCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.fns
  (hints := live) (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (exclude := ["toy_mix2"])

-- 2. Flat `fn_cert!` with `(hints := live)` (unstaged and staged).
fn_cert! fnLiveCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.flat.f1
  (hints := live) (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2)
  (maxBound := 2048) (staged := false)

fn_cert! fnLiveStagedCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.flat.f1
  (hints := live) (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2)
  (maxBound := 2048) (staged := true)

-- 3. Flat `linked_seg_cert!` with `(hints := live)` and `(compileExt := true)`.
linked_seg_cert! flatLinkedLiveCert x64Target x64Layout x64LegalTarget x64LabelClean
  liveFlatMod (hints := live) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (compileExt := true)

-- 4. PHOAS fallback `seg_cert!` with `(hints := live)`.
seg_cert! phoasLiveCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Src1.fns
  (hints := live) (chunkSize := 1) (maxBound := 2048)

-- 5. PHOAS `linked_seg_cert!` with `(hints := live)` and oracle `(hints := ...)`.
linked_seg_cert! phoasLinkedLiveCert x64Target x64Layout x64LegalTarget x64LabelClean
  ({ fns := LeanQbeTest.T.SegCertToy.Src1.fns, externs := [], exits := [] } : Module)
  (hints := live) (chunkSize := 1) (maxBound := 2048)

linked_seg_cert! phoasLinkedOracleCert x64Target x64Layout x64LegalTarget x64LabelClean
  ({ fns := LeanQbeTest.T.SegCertToy.Src1.fns, externs := [], exits := [] } : Module)
  (hints := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.hints)
  (chunkSize := 1) (maxBound := 2048)

theorem flat_live_code_eq :
    (linkCompiledList x64Layout x64LabelClean [] flatLiveCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean []
      LeanQbeTest.T.SegCertToy.Build.Amd64.S1.cert.chunks (by rfl)).code := rfl

theorem flat_live_staged_code_eq :
    (linkCompiledList x64Layout x64LabelClean [] flatLiveStagedCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean []
      LeanQbeTest.T.SegCertToy.Build.Amd64.S1.cert.chunks (by rfl)).code := rfl

theorem flat_live_excl_code_eq :
    (linkCompiledList x64Layout x64LabelClean [] flatLiveExclCert.part0.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean []
      LeanQbeTest.T.SegCertToy.Build.Amd64.S2.cert.part0.chunks (by rfl)).code := rfl

theorem fn_live_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      fnLiveCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2.cert.chunks (by rfl)).code := rfl

theorem fn_live_staged_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      fnLiveStagedCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2.cert.chunks (by rfl)).code := rfl

theorem flat_linked_live_code_eq :
    flatLinkedLiveCert.code =
    (linkCompiledList x64Layout x64LabelClean []
      LeanQbeTest.T.SegCertToy.Build.Amd64.S1.cert.chunks (by rfl)).code := rfl

theorem phoas_live_code_eq :
    (linkCompiledList x64Layout x64LabelClean [] phoasLiveCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean []
      LeanQbeTest.T.SegCertToy.Build.Amd64.S1.cert.chunks (by rfl)).code := rfl

theorem phoas_linked_live_code_eq :
    phoasLinkedLiveCert.code = flatLinkedLiveCert.code := rfl

theorem phoas_linked_oracle_code_eq :
    phoasLinkedOracleCert.code = flatLinkedLiveCert.code := rfl

theorem phoas_linked_live_chunks_eq : phoasLinkedLiveCert.numChunks = 2 := rfl

theorem phoas_linked_oracle_chunks_eq : phoasLinkedOracleCert.numChunks = 2 := rfl

#guard flatLinkedLiveCert.exportedExt.length == 2

#eval show Lean.MetaM Unit from
  checkAllowedAxioms
    [ ``flatLiveCert, ``flatLiveStagedCert, ``flatLiveExclCert.part0
    , ``fnLiveCert, ``fnLiveStagedCert, ``flatLinkedLiveCert
    , ``phoasLiveCert, ``phoasLinkedLiveCert, ``phoasLinkedOracleCert
    , ``flat_live_code_eq, ``flat_live_staged_code_eq, ``flat_live_excl_code_eq
    , ``fn_live_code_eq, ``fn_live_staged_code_eq, ``flat_linked_live_code_eq
    , ``phoas_live_code_eq, ``phoas_linked_live_code_eq, ``phoas_linked_oracle_code_eq
    , ``phoas_linked_live_chunks_eq, ``phoas_linked_oracle_chunks_eq ]

end LeanQbeTest.T.MainCertSegElabTest
