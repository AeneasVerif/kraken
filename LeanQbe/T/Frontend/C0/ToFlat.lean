module

public import LeanQbe.T.Frontend.C0.Lir
public import LeanQbe.T.FlatLemmas

/-!
# C0 Lowered `LExpr` → Scope-Checked `TFlat` Well-Formedness Bridge (`ToFlat`)

Zero-`Parser`/zero-`Lower`/zero-`HashMap` bridge re-exporting `LeanQbe.T.Frontend.C0.Lir` together
with universal `Func.Wf` soundness theorems (`TFlatFn.toFn_wf`, `tflatFnsToFns_wf`) via
`Func.wf_of_denote`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

public section

/-- Universal `Func.Wf` theorem for every `TFlatFn` via `Func.wf_of_denote`. -/
theorem TFlatFn.toFn_wf (tf : TFlatFn) : tf.toFn.Wf :=
  Func.wf_of_denote tf.flat rfl

/-- Every reified `TFlatFn` satisfies `Func.Wf`. -/
theorem tflatFnsToFns_wf (tfs : List TFlatFn) :
    ∀ f ∈ tflatFnsToFns tfs, f.Wf := by
  intro f hf
  simp only [tflatFnsToFns, List.mem_map] at hf
  rcases hf with ⟨tf, _, rfl⟩
  exact tf.toFn_wf

end

end LeanQbe.T.Frontend.C0
