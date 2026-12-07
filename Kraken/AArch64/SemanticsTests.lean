module

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics

/-! `interp!` resolves labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20
