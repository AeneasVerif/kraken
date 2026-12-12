/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.SegCertStagedDualCommon
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Amd64.TargLemmas
import LeanQbeTest.T.SegCertToy.Build.Amd64.S1
import LeanQbeTest.T.SegCertToy.Build.Amd64.S2
import LeanQbeTest.T.SegCertToy.Build.Amd64.S2.ToyMix2
import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1
import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.SegCertStagedDualCommon
meta import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1
meta import LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Staged `fn_cert!` & Multi-Function `seg_cert!` on SysV x64 (`SegCertStagedTestX64`) -/

set_option autoImplicit false

section
namespace LeanQbeTest.T.SegCertStagedTestX64

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.SegCertStagedDualCommon LeanQbeTest.T.SegCertToy.Build
open scoped LeanQbe.T

fn_cert! stagedFnCert x64Target x64Layout x64LegalTarget x64LabelClean mix2FlatFn
  (hints := Oracle.Amd64.S2.hint_toy_mix2) (ext := Oracle.Amd64.S2.ext_toy_mix2) (maxBound := 2048)
  (pruneExt := true) (staged := true)

meta def mix2Hints : List x64Isa.Hints := [Oracle.Amd64.S2.hint_toy_mix2]

seg_cert! stagedSegCert x64Target x64Layout x64LegalTarget x64LabelClean mix2Fns
  (hints := mix2Hints) (ext := Oracle.Amd64.S2.ext_toy_mix2) (maxBound := 2048)
  (pruneExt := true) (staged := true)

theorem staged_fn_code_eq :
    LinkedChunksCodeEq x64Layout x64LabelClean Oracle.Amd64.S2.ext_toy_mix2
      stagedFnCert.chunks Amd64.S2.ToyMix2.cert.chunks := rfl

theorem staged_seg_code_eq :
    LinkedChunksCodeEq x64Layout x64LabelClean Oracle.Amd64.S2.ext_toy_mix2
      stagedSegCert.chunks Amd64.S2.ToyMix2.cert.chunks := rfl

seg_cert! stagedMulti1Cert x64Target x64Layout x64LegalTarget x64LabelClean s1InlFns
  (hints := Oracle.Amd64.S1.hints) (ext := Oracle.Amd64.S1.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true) (staged := true)

seg_cert! stagedMulti2Cert x64Target x64Layout x64LegalTarget x64LabelClean s1InlFns
  (hints := Oracle.Amd64.S1.hints) (ext := Oracle.Amd64.S1.ext)
  (chunkSize := 2) (maxDirs := 600) (maxBound := 2048) (pruneExt := true) (staged := true)

seg_cert! stagedExclCert x64Target x64Layout x64LegalTarget x64LabelClean s2InlFns
  (hints := Oracle.Amd64.S2.hints) (ext := Oracle.Amd64.S2.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := ["toy_mix2"]) (staged := true)

theorem staged_multi1_code_eq :
    LinkedChunksCodeEq x64Layout x64LabelClean Oracle.Amd64.S1.ext
      stagedMulti1Cert.chunks Amd64.S1.cert.chunks := rfl
theorem staged_multi2_code_eq :
    LinkedChunksCodeEq x64Layout x64LabelClean Oracle.Amd64.S1.ext
      stagedMulti2Cert.chunks Amd64.S1.cert.chunks := rfl
theorem staged_excl_code_eq :
    LinkedChunksCodeEq x64Layout x64LabelClean Oracle.Amd64.S2.ext
      stagedExclCert.part0.chunks Amd64.S2.cert.part0.chunks := rfl

#assert_std3 staged_fn_code_eq
#assert_std3 staged_seg_code_eq
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``staged_multi1_code_eq, ``staged_multi2_code_eq, ``staged_excl_code_eq]

end LeanQbeTest.T.SegCertStagedTestX64
end
