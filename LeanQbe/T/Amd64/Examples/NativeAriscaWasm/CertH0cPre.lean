/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH0

/-! # Amd64 Host Cert Sub-Shard H0cPre (`ariscaModule.fns[18..23]`, `6` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0cPre

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
seg_cert! seg x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 18).take 6)
  (hints := (OracleH0.hints.drop 18).take 6)
  (ext := OracleH0.allExt)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0cPre
