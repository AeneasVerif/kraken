/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbeTest.T.CodecsCborJson.DualCommon
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Codecs.CborJsonCert
meta import LeanQbeTest.T.CodecsCborJson.DualCommon
meta import LeanQbe.T.MainHints

/-!
# Staged AAPCS64 `LinkedCert` Shards for `Codecs.CborJson`

Isolates `public import LeanQbe.T.Arm64.TargLemmas` for `(staged := true)` elaboration of
`cborArm64Cert` and `jsonArm64Cert` so `CertArm64` stays strictly architecture-isolated.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

public section

namespace LeanQbeTest.T.CodecsCborJson

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.Codecs

open scoped LeanQbe.T in
linked_seg_cert! cborArm64Cert
  armTarget armLayout armLegalTarget armLabelClean cborStageMod
  (hints := live) (chunkSize := 1) (staged := true)

open scoped LeanQbe.T in
linked_seg_cert! jsonArm64Cert
  armTarget armLayout armLegalTarget armLabelClean jsonStageMod
  (hints := live) (chunkSize := 1) (staged := true)

end LeanQbeTest.T.CodecsCborJson
