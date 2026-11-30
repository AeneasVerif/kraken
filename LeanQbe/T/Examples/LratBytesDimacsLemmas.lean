/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesSpec
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsRoundTrip
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_parse_dimacs_header
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_parse_dimacs_body

/-!
# Compatibility Shell for `LratBytesDimacsLemmas`

Re-exports DIMACS scanner/round-trip lemmas and `lbParseDimacs{Header,Body}_correct`
aliases backed by `LratBytes.Proofs.Prog.{lb_parse_dimacs_header,lb_parse_dimacs_body}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open LeanQbe.T

public theorem lbParseDimacsHeader_correct (Γ : Env) :
    ∀ args m Q X, lbParseDimacsHeaderSpec args m Q X →
      Func.spec Γ lbParseDimacsHeader args m Q X :=
  Proofs.Prog.lb_parse_dimacs_header_wp Γ

public theorem lbParseDimacsBody_correct (Γ : Env) :
    ∀ args m Q X, lbParseDimacsBodySpec args m Q X →
      Func.spec Γ lbParseDimacsBody args m Q X :=
  Proofs.Prog.lb_parse_dimacs_body_wp Γ

end LeanQbe.T.Examples.LratBytes
