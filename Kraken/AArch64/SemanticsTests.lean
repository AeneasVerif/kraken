module

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics

/-! `interp?` resolves a constant only when all of its labels do; `interp!` agrees when it does. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp? (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == some 20
#guard (letI := known; ConstExpr.interp? (.add (.label "missing") (.int64 4)) ⟨0, 5⟩) == none
#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20
