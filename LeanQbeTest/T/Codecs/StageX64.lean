/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Codecs.Cert
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Codecs.Cert
meta import LeanQbe.T.MainHints

/-!
# Staged SysV x86-64 `LinkedCert` Shard for `Codecs` (`Codecs.StageX64`)

Isolates the `public import LeanQbe.T.Amd64.TargLemmas` requirement for `(staged := true)`
certificate elaboration so `Codecs.CertX64` can privately import `codecsX64Cert` and expose a
strictly architecture-isolated `Realization x64ByteSem codecsUnit`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

public section

namespace LeanQbeTest.T.Codecs

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.Codecs

open scoped LeanQbe.T in
linked_seg_cert! codecsX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean codecsUnit.mod
  (hints := live) (chunkSize := 1) (staged := true)

end LeanQbeTest.T.Codecs
