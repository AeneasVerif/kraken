/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Extend.Shim

/-!
# Canonical Specifications for `Kissat.Src.Extend` (`5` Functions)

Defines one canonical `Spec` per function in `Src.Extend.fns`, proves `Spec.XFree`, provides
`Spec.Le` adapters to `Proof.Spec.fullExtendPush{2,Cl}Spec` when downstream callers only need
the base slice, and aligns `Spec.specs` 1:1 with `Src.Extend.fns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Extend.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src.Extend

public section

/-- Canonical specification for `kissat_weaken_binary` (strengthened with `tarjan_mark`
preservation for `Eliminate` callers). -/
@[expose] def fullExtendPush2Spec : Spec [i64, i32, i32] [.bool] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, _blk, _ot, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
    (fun c _ _ s s' =>
      s'.scratch.last_learned = s.scratch.last_learned ∧
      s'.scratch.extend_len ≤ c.extend_cap ∧
      s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
      s'.scratch.tarjan_mark = s.scratch.tarjan_mark)

/-- Canonical specification for `kissat_weaken_clause` (strengthened with `tarjan_mark`
preservation for `Eliminate` callers). -/
@[expose] def fullExtendPushClSpec : Spec [i64, i32, i32] [.bool] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, _blk, _cref, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
    (fun c _ _ s s' =>
      s'.scratch.last_learned = s.scratch.last_learned ∧
      s'.scratch.extend_len ≤ c.extend_cap ∧
      s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
      s'.scratch.tarjan_mark = s.scratch.tarjan_mark)

/-- Canonical specification for `kissat_extend_stack`. -/
abbrev fullExtendCoreFidSpec : Spec [i64] [] :=
  Proof.Spec.fullExtendSpec

/-- Canonical specification for `kissat_unpermute_model`. -/
abbrev fullUnpermFidSpec : Spec [i64] [] :=
  Proof.Spec.fullExtendSpec

/-- Canonical specification for `kissat_extend`. -/
abbrev fullExtendSpec : Spec [i64] [] :=
  Proof.Spec.fullExtendSpec

/-- Weakening adapter from canonical `fullExtendPush2Spec` to base
`Proof.Spec.fullExtendPush2Spec`. -/
theorem base_le_fullExtendPush2Spec :
    Proof.Spec.fullExtendPush2Spec.Le fullExtendPush2Spec := by
  rintro ⟨h_ptr, blk, ot, ⟨⟩⟩ m Q X ⟨c, s, R, hpre, hlen, hm, hQ⟩
  exact ⟨c, s, R, hpre, hlen, hm,
    fun r s' m' hcore hlen' ⟨h1, h2, h3, _⟩ hm' => hQ r s' m' hcore hlen' ⟨h1, h2, h3⟩ hm'⟩

/-- Weakening adapter from canonical `fullExtendPushClSpec` to base
`Proof.Spec.fullExtendPushClSpec`. -/
theorem base_le_fullExtendPushClSpec :
    Proof.Spec.fullExtendPushClSpec.Le fullExtendPushClSpec := by
  rintro ⟨h_ptr, blk, cref, ⟨⟩⟩ m Q X ⟨c, s, R, hpre, hlen, hm, hQ⟩
  exact ⟨c, s, R, hpre, hlen, hm,
    fun r s' m' hcore hlen' ⟨h1, h2, h3, _⟩ hm' => hQ r s' m' hcore hlen' ⟨h1, h2, h3⟩ hm'⟩

theorem fullExtendPush2Spec_xfree : fullExtendPush2Spec.XFree := by xfree
theorem fullExtendPushClSpec_xfree : fullExtendPushClSpec.XFree := by xfree
theorem fullExtendCoreFidSpec_xfree : fullExtendCoreFidSpec.XFree := by xfree
theorem fullUnpermFidSpec_xfree : fullUnpermFidSpec.XFree := by xfree
theorem fullExtendSpec_xfree : fullExtendSpec.XFree := by xfree

/-- Canonical `SpecEntry` list matching `Src.Extend.fns` order 1:1 (flipped to `Spec.Extend`). -/
@[expose] def specs : List SpecEntry := Spec.Extend.specs

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := Spec.Extend.specs_nodup
theorem specs_noExit : specs.all SpecEntry.noExit = true := Spec.Extend.specs_noExit
theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := Spec.Extend.specs_xfree
theorem specs_sigs : specs.map SpecEntry.sig = Src.Extend.fns.map Fn.sig := rfl

theorem has_kissat_weaken_binary {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_weaken_binary" fullExtendPush2Spec :=
  (Spec.Extend.has_kissat_weaken_binary h).of_le Shim.weakenBinary_legacy_le

theorem has_kissat_weaken_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_weaken_clause" fullExtendPushClSpec :=
  (Spec.Extend.has_kissat_weaken_clause h).of_le Shim.weakenClause_legacy_le

theorem has_kissat_extend_stack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_extend_stack" fullExtendCoreFidSpec :=
  (Spec.Extend.has_kissat_extend_stack h).of_le Shim.extendStack_legacy_le

theorem has_kissat_unpermute_model {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_unpermute_model" fullUnpermFidSpec :=
  (Spec.Extend.has_kissat_unpermute_model h).of_le Shim.unpermuteModel_legacy_le

theorem has_kissat_extend {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_extend" fullExtendSpec :=
  (Spec.Extend.has_kissat_extend h).of_le Shim.extend_legacy_le

end

end LeanQbe.T.Examples.Kissat.Proof.Extend.Spec
