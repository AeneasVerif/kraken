/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesSpec
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_read_add_lits
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rat_exhaustive
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rat_check
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rup_check

/-!
# Compatibility Shell for `LratBytesRupLemmas`

Re-exports `rupCheckPure_sound`, `clauseCheckPure_sound`, and
`lbReadAddLits_correct`/`lbRatExhaustive_correct`/`lbRatCheck_correct`/`lbRupCheck_correct`
aliases backed by `LratBytes.Proofs.Prog`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open LeanQbe.T

public theorem lbReadAddLits_correct (Γ : Env) :
    ∀ args m Q X, lbReadAddLitsSpec args m Q X →
      Func.spec Γ lbReadAddLits args m Q X :=
  Proofs.Prog.lb_read_add_lits_wp Γ

public theorem lbRatExhaustive_correct (Γ : Env) :
    ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Func.spec Γ lbRatExhaustive args m Q X :=
  Proofs.Prog.lb_rat_exhaustive_wp Γ

public theorem lbRatCheck_correct (Γ : Env)
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbRatCheckSpec args m Q X →
      Func.spec Γ lbRatCheck args m Q X :=
  Proofs.Prog.lb_rat_check_wp Γ hRatExh

public theorem lbRupCheck_correct (Γ : Env)
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X)
    (hRatChk : ∀ args m Q X, lbRatCheckSpec args m Q X →
      Γ "lb_rat_check" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbRupCheckSpec args m Q X →
      Func.spec Γ lbRupCheck args m Q X :=
  Proofs.Prog.lb_rup_check_wp Γ hRatExh hRatChk

end LeanQbe.T.Examples.LratBytes
