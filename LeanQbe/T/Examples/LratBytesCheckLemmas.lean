/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesSpec
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_check_prf
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lrat_check_bytes

/-!
# Compatibility Shell for `LratBytesCheckLemmas`

Re-exports pure proof-stream soundness and `lbCheckPrf_correct_of` /
`lratCheckBytes_exact_of` aliases backed by `LratBytes.Proofs.Prog`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open LeanQbe.T

public theorem lbCheckPrf_correct_of (Γ : Env)
    (hReadAddLits : ∀ args m Q X,
      lbReadAddLitsSpec args m Q X → Γ "lb_read_add_lits" [i64, i64] [i64] args m Q X)
    (hRupCheck : ∀ args m Q X,
      lbRupCheckSpec args m Q X → Γ "lb_rup_check" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbCheckPrfSpec args m Q X → Func.spec Γ lbCheckPrf args m Q X :=
  Proofs.Prog.lb_check_prf_wp Γ hReadAddLits hRupCheck

public theorem lratCheckBytes_exact_of (Γ : Env)
    (hParseHeader : ∀ args m Q X,
      lbParseDimacsHeaderSpec args m Q X →
      Γ "lb_parse_dimacs_header" [i64, i64, i64] [i64] args m Q X)
    (hParseBody : ∀ args m Q X,
      lbParseDimacsBodySpec args m Q X →
      Γ "lb_parse_dimacs_body" [i64, i64] [i64] args m Q X)
    (hCheckPrf : ∀ args m Q X,
      lbCheckPrfSpec args m Q X →
      Γ "lb_check_prf" [i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lratCheckBytesExactSpec args m Q X → Func.spec Γ lratCheckBytes args m Q X :=
  Proofs.Prog.lrat_check_bytes_wp Γ hParseHeader hParseBody hCheckPrf

end LeanQbe.T.Examples.LratBytes
