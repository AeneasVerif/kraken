/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle

/-! # Vibesat x64 Tail Cardinality Slice (`vibesat_card_uf_find..vibesat_card_refute`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64.TailCard

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
open scoped LeanQbe.T

/-- Cardinality slice (`f18..f19`) of `TailInl.s2Fns`. -/
@[expose] noncomputable def fns : List Fn :=
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s2Fns.drop 5

/-- Oracle hints for `TailCard.fns`. -/
@[expose] def hints : List x64Isa.Hints :=
  [hint_vibesat_card_uf_find, hint_vibesat_card_refute]

/-- External callee bounds for `TailCard.fns`. -/
@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.ext

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean fns
  (hints := hints) (ext := ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.Vibesat.Link.Amd64.TailCard
