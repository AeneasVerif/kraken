module

public import KrakenSDM.Statement

/-!
# `ConstExpr.value` is Kraken's evaluation

The statement values an instruction's constants with `ConstExpr.value`, a copy of Kraken's
`ConstExpr.interp!` that gives `none` at an unresolved label. If the copy disagreed, the encoder
would write different numbers from the ones Kraken computes with; if it gave `none` too often,
theorems would be vacuous. Two lemmas say neither happens:

- `interp!_of_value`: where `value` gives a constant a value, Kraken computes with that value;
- `value_isSome_iff`: `value` gives a value exactly when every label the constant uses
  (`ConstExpr.usedLabels`, Kraken's own) resolves.
-/

@[expose] public section

namespace KrakenSDM

theorem interp!_of_value [Labels] {e : ConstExpr} {p : Std.Rco Int64} {v : Int64}
    (h : e.value p = some v) : e.interp! p = v := by
  induction e generalizing v with
  | label l => simp [ConstExpr.value, ConstExpr.interp!] at h ⊢; simp [h]
  | int64 i => simp_all [ConstExpr.value, ConstExpr.interp!]
  | before_current_instruction => simp_all [ConstExpr.value, ConstExpr.interp!]
  | after_current_instruction => simp_all [ConstExpr.value, ConstExpr.interp!]
  | add a b iha ihb =>
    simp only [ConstExpr.value] at h
    cases ha : a.value p <;> cases hb : b.value p <;> simp_all [Option.bind, ConstExpr.interp!]
  | sub a b iha ihb =>
    simp only [ConstExpr.value] at h
    cases ha : a.value p <;> cases hb : b.value p <;> simp_all [Option.bind, ConstExpr.interp!]

theorem value_isSome_iff [Labels] (e : ConstExpr) (p : Std.Rco Int64) :
    (e.value p).isSome ↔ ∀ l ∈ e.usedLabels, (label? l).isSome := by
  induction e with
  | label l => simp [ConstExpr.value, ConstExpr.usedLabels]
  | int64 i => simp [ConstExpr.value, ConstExpr.usedLabels]
  | before_current_instruction => simp [ConstExpr.value, ConstExpr.usedLabels]
  | after_current_instruction => simp [ConstExpr.value, ConstExpr.usedLabels]
  | add a b iha ihb =>
    simp only [ConstExpr.value, ConstExpr.usedLabels, List.mem_append, or_imp, forall_and, ← iha, ← ihb]
    cases a.value p <;> cases b.value p <;> simp
  | sub a b iha ihb =>
    simp only [ConstExpr.value, ConstExpr.usedLabels, List.mem_append, or_imp, forall_and, ← iha, ← ihb]
    cases a.value p <;> cases b.value p <;> simp

end KrakenSDM
