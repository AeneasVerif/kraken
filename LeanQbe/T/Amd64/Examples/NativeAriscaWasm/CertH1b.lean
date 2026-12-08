/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.WasmFullFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH1

/-! # Amd64 Host Cert Sub-Shard H1b -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1b

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH1
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! seg x64Target x64Layout x64LegalTarget x64LabelClean
  wasmFullFlatMod.flat.f1
  (hints := hint_arisca_full_solve_and_check_bytes) (ext := ext_arisca_full_solve_and_check_bytes)
  (maxBound := 32768) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1b
