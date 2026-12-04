module

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics

/-! `interp?` resolves a constant only when all of its labels do; `interp!` agrees when it does. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp? (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == some 20
#guard (letI := known; ConstExpr.interp? (.add (.label "missing") (.int64 4)) ⟨0, 5⟩) == none
#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known
    Operation.interp (w := .W64) (.B_cond .EQ (.label "known")) ⟨0, 4⟩
      { status := { n := false, z := true, c := false, v := false } }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false
