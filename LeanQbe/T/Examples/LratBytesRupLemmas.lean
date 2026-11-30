/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesSpec
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_read_add_lits
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rup_check

/-!
# Compatibility Shell for `LratBytesRupLemmas`

Re-exports `rupCheckPure_sound` and `lbReadAddLits_correct`/`lbRupCheck_correct`
aliases backed by `LratBytes.Proofs.Prog.{lb_read_add_lits,lb_rup_check}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open LeanQbe.T

public theorem lbReadAddLits_correct (Γ : Env) :
    ∀ args m Q X, lbReadAddLitsSpec args m Q X →
      Func.spec Γ lbReadAddLits args m Q X :=
  Proofs.Prog.lb_read_add_lits_wp Γ

public theorem lbRupCheck_correct (Γ : Env) :
    ∀ args m Q X, lbRupCheckSpec args m Q X →
      Func.spec Γ lbRupCheck args m Q X :=
  Proofs.Prog.lb_rup_check_wp Γ

end LeanQbe.T.Examples.LratBytes
