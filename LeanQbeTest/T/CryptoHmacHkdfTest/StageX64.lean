/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.MainHints

/-!
# Staged SysV x86-64 `LinkedCert` Shard for `hmacHkdfUnit` (`StageX64.lean`)

Isolates `public import LeanQbe.T.Amd64.TargLemmas` for 4-chunk `linked_seg_cert!` compilation so
`X64Cert.lean` can privately import `hmacHkdfX64Cert` and expose an architecture-isolated
`Realization x64ByteSem hmacHkdfUnit`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.CryptoHmacHkdfTest.StageX64

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.Crypto.HmacHkdf

open scoped LeanQbe.T in
linked_seg_cert! hmacHkdfX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean hmacHkdfUnit.mod
  (hints := live) (chunkSize := 5)

end LeanQbeTest.T.CryptoHmacHkdfTest.StageX64
