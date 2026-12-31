/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.MainHints

/-!
# Staged AAPCS64 AArch64 `LinkedCert` Shard for `hmacHkdfUnit` (`StageArm64.lean`)

Isolates `public import LeanQbe.T.Arm64.TargLemmas` for 4-chunk `linked_seg_cert!` compilation so
`Arm64Cert.lean` can privately import `hmacHkdfArm64Cert` and expose an architecture-isolated
`Realization arm64ByteSem hmacHkdfUnit`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.CryptoHmacHkdfTest.StageArm64

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.Crypto.HmacHkdf

open scoped LeanQbe.T in
linked_seg_cert! hmacHkdfArm64Cert
  armTarget armLayout armLegalTarget armLabelClean hmacHkdfUnit.mod
  (hints := live) (chunkSize := 5)

end LeanQbeTest.T.CryptoHmacHkdfTest.StageArm64
