/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH2

/-! # Amd64 Host Cert Sub-Shard H2e -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2e

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
seg_cert! seg x64Target x64Layout x64LegalTarget x64LabelClean
  ((bitblastFlatMod.fns.drop 44).take 10)
  (hints := (OracleH2.hints.drop 44).take 10)
  (ext := OracleH2.allExt)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2e
