/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Extend.Spec
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Extend.WpPush
import LeanQbe.T.Examples.Kissat.Proof.Extend.WpExtend

/-!
# Canonical `SegCert` Assembly for `Kissat.Src.Extend` (`5` Functions)

Proves `SegCert [] Src.Extend.fns Spec.specs` using `Env.Sat.has`, `TableImpl`,
and the WP proofs in `Proof.Extend.WpPush` and `Proof.Extend.WpExtend`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Extend

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Extend

public section

private theorem mem_specs_has {Γ : Env} (hSat : Γ.Sat Spec.specs)
    {nm : Sym} {as bs : List Ty} {sp : Spec as bs}
    (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ Spec.specs) (hx : sp.XFree) :
    Γ.Has nm sp :=
  Env.Sat.has hSat hmem hx

theorem cert : SegCert [] Src.Extend.fns Spec.specs := by
  intro Γ _ hOwn
  have hCore : Γ.Has "kissat_extend_stack" Spec.fullExtendCoreFidSpec :=
    mem_specs_has hOwn (by simp [Spec.specs]) Spec.fullExtendCoreFidSpec_xfree
  have hUnperm : Γ.Has "kissat_unpermute_model" Spec.fullUnpermFidSpec :=
    mem_specs_has hOwn (by simp [Spec.specs]) Spec.fullUnpermFidSpec_xfree
  simp only [TableImpl, Src.Extend.fns, Src.Extend.extend_fns, Spec.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_weaken_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_weaken_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_extend_stack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_unpermute_model_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_extend_wp Γ hCore hUnperm⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Extend
