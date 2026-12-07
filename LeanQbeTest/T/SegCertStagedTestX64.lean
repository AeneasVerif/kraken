/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Amd64.TargLemmas
import LeanQbeTest.T.SegCertToy.Build.Inl.S1
import LeanQbeTest.T.SegCertToy.Build.Inl.S2
import LeanQbeTest.T.SegCertToy.Build.Amd64.S1
import LeanQbeTest.T.SegCertToy.Build.Amd64.S2
import LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2
import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1
import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1
meta import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Staged `fn_cert!` & Multi-Function `seg_cert!` Verification on SysV x64 (`SegCertStagedTestX64`)

Verifies `(staged := true)` on `S2.toy_mix2` via `fn_cert!` / singleton `seg_cert!`, and on
multi-function `S1.inl.fns` (`chunkSize := 1` and `chunkSize := 2`) and `S2.inl.fns`
(`exclude := ["toy_mix2"]`), confirming exact kernel `rfl` parity with unstaged certs and `<= std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SegCertStagedTestX64

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

fn_cert! stagedFnCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.flat.f1
  (hints := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.hint_toy_mix2)
  (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2) (maxBound := 2048)
  (pruneExt := true) (staged := true)

noncomputable def mix2Fns : List Fn :=
  [LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.flat.f1.toFn]

meta def mix2Hints : List x64Isa.Hints :=
  [LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.hint_toy_mix2]

seg_cert! stagedSegCert x64Target x64Layout x64LegalTarget x64LabelClean
  mix2Fns
  (hints := mix2Hints)
  (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2) (maxBound := 2048)
  (pruneExt := true) (staged := true)

/-- Exact kernel `rfl` code parity between staged `fn_cert!` and unstaged `ToyMix2.cert`. -/
theorem staged_fn_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      stagedFnCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2.cert.chunks (by rfl)).code := rfl

/-- Exact kernel `rfl` code parity between staged `seg_cert!` and unstaged `ToyMix2.cert`. -/
theorem staged_seg_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      stagedSegCert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext_toy_mix2
      LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2.cert.chunks (by rfl)).code := rfl

seg_cert! stagedMulti1Cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S1.inl.fns
  (hints := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.hints)
  (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true) (staged := true)

seg_cert! stagedMulti2Cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S1.inl.fns
  (hints := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.hints)
  (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.ext)
  (chunkSize := 2) (maxDirs := 600) (maxBound := 2048) (pruneExt := true) (staged := true)

seg_cert! stagedExclCert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.fns
  (hints := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.hints)
  (ext := LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := ["toy_mix2"]) (staged := true)

/-- Exact kernel `rfl` code parity for multi-fn `chunkSize := 1` staged `seg_cert!`. -/
theorem staged_multi1_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.ext
      stagedMulti1Cert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.ext
      LeanQbeTest.T.SegCertToy.Build.Amd64.S1.cert.chunks (by rfl)).code := rfl

/-- Exact kernel `rfl` code parity for multi-fn `chunkSize := 2` staged `seg_cert!`. -/
theorem staged_multi2_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.ext
      stagedMulti2Cert.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1.ext
      LeanQbeTest.T.SegCertToy.Build.Amd64.S1.cert.chunks (by rfl)).code := rfl

/-- Exact kernel `rfl` code parity for excluded-run staged `seg_cert!`. -/
theorem staged_excl_code_eq :
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext
      stagedExclCert.part0.chunks (by rfl)).code =
    (linkCompiledList x64Layout x64LabelClean
      LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2.ext
      LeanQbeTest.T.SegCertToy.Build.Amd64.S2.cert.part0.chunks (by rfl)).code := rfl


#assert_std3 staged_fn_code_eq
#assert_std3 staged_seg_code_eq
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``staged_multi1_code_eq, ``staged_multi2_code_eq, ``staged_excl_code_eq]

end LeanQbeTest.T.SegCertStagedTestX64
