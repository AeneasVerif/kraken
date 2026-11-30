/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mhas_from
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_sigbit
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_munion
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_compact
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_sort_combine
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_gallop
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_merge_products
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_apply
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_add_q
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_sp0
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_load_rule
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_store_rule
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_R
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Poly` (`Arisca.Spec.Poly`)

Re-exports all `16` per-function `Poly` contracts and defines `specs`,
`specs_nodup`, `specs_noExit`, `specs_xfree`, `mem_*`, and `has_*`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T

/-- Canonical `16`-row `SpecEntry` table matching `Poly` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_mcmp", [i64, i64], [i32], arMcmpCombSpec, true⟩
  , ⟨"ar_mhas_from", [i64, i32, i32], [.bool], arMhasFromSpec, true⟩
  , ⟨"ar_sigbit", [i32], [i64], arSigbitSpec, true⟩
  , ⟨"ar_msig", [i64], [i64], arMsigSpec, true⟩
  , ⟨"ar_mvanish", [i64, i64], [.bool], arMvanishSpec, true⟩
  , ⟨"ar_munion", [i64, i64, i32, i64], [i64], arMunionSpec, true⟩
  , ⟨"ar_compact", [i64], [], arCompactSpec, true⟩
  , ⟨"ar_sort_combine", [i64], [i32], arSortCombineSpec, true⟩
  , ⟨"ar_gallop", [i64, i64, i32, i32, i64], [i32], arGallopSpec, true⟩
  , ⟨"ar_merge_products", [i64, i32], [], arMergeProductsSpec, true⟩
  , ⟨"ar_apply", [i64, i32], [.bool], arApplySpec, true⟩
  , ⟨"ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool], arAddQSpec, true⟩
  , ⟨"ar_build_sp0", [i64], [.bool], arBuildSp0Spec, true⟩
  , ⟨"ar_load_rule", [i64, i32], [.bool], arLoadRuleSpec, true⟩
  , ⟨"ar_store_rule", [i64, i32], [.bool], arStoreRuleSpec, true⟩
  , ⟨"ar_build_R", [i64, i32], [.bool], arBuildRSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact arMcmpCombSpec_xfree
  · exact arMhasFromSpec_xfree
  · exact arSigbitSpec_xfree
  · exact arMsigSpec_xfree
  · exact arMvanishSpec_xfree
  · exact arMunionSpec_xfree
  · exact arCompactSpec_xfree
  · exact arSortCombineSpec_xfree
  · exact arGallopSpec_xfree
  · exact arMergeProductsSpec_xfree
  · exact arApplySpec_xfree
  · exact arAddQSpec_xfree
  · exact arBuildSp0Spec_xfree
  · exact arLoadRuleSpec_xfree
  · exact arStoreRuleSpec_xfree
  · exact arBuildRSpec_xfree

theorem mem_ar_mcmp :
    ⟨"ar_mcmp", [i64, i64], [i32], arMcmpCombSpec, true⟩ ∈ specs :=
List.mem_cons_self

theorem mem_ar_mhas_from :
    ⟨"ar_mhas_from", [i64, i32, i32], [.bool], arMhasFromSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_ar_sigbit :
    ⟨"ar_sigbit", [i32], [i64], arSigbitSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_ar_msig :
    ⟨"ar_msig", [i64], [i64], arMsigSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_ar_mvanish :
    ⟨"ar_mvanish", [i64, i64], [.bool], arMvanishSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_ar_munion :
    ⟨"ar_munion", [i64, i64, i32, i64], [i64], arMunionSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_ar_compact :
    ⟨"ar_compact", [i64], [], arCompactSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_ar_sort_combine :
    ⟨"ar_sort_combine", [i64], [i32], arSortCombineSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_ar_gallop :
    ⟨"ar_gallop", [i64, i64, i32, i32, i64], [i32], arGallopSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))

theorem mem_ar_merge_products :
    ⟨"ar_merge_products", [i64, i32], [], arMergeProductsSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_apply :
    ⟨"ar_apply", [i64, i32], [.bool], arApplySpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_add_q :
    ⟨"ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool], arAddQSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_build_sp0 :
    ⟨"ar_build_sp0", [i64], [.bool], arBuildSp0Spec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_load_rule :
    ⟨"ar_load_rule", [i64, i32], [.bool], arLoadRuleSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_store_rule :
    ⟨"ar_store_rule", [i64, i32], [.bool], arStoreRuleSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_build_R :
    ⟨"ar_build_R", [i64, i32], [.bool], arBuildRSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem has_ar_mcmp {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_mcmp" arMcmpCombSpec :=
  T.Env.Sat.has h mem_ar_mcmp arMcmpCombSpec_xfree

theorem has_ar_mhas_from {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_mhas_from" arMhasFromSpec :=
  T.Env.Sat.has h mem_ar_mhas_from arMhasFromSpec_xfree

theorem has_ar_sigbit {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_sigbit" arSigbitSpec :=
  T.Env.Sat.has h mem_ar_sigbit arSigbitSpec_xfree

theorem has_ar_msig {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_msig" arMsigSpec :=
  T.Env.Sat.has h mem_ar_msig arMsigSpec_xfree

theorem has_ar_mvanish {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_mvanish" arMvanishSpec :=
  T.Env.Sat.has h mem_ar_mvanish arMvanishSpec_xfree

theorem has_ar_munion {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_munion" arMunionSpec :=
  T.Env.Sat.has h mem_ar_munion arMunionSpec_xfree

theorem has_ar_compact {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_compact" arCompactSpec :=
  T.Env.Sat.has h mem_ar_compact arCompactSpec_xfree

theorem has_ar_sort_combine {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_sort_combine" arSortCombineSpec :=
  T.Env.Sat.has h mem_ar_sort_combine arSortCombineSpec_xfree

theorem has_ar_gallop {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_gallop" arGallopSpec :=
  T.Env.Sat.has h mem_ar_gallop arGallopSpec_xfree

theorem has_ar_merge_products {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_merge_products" arMergeProductsSpec :=
  T.Env.Sat.has h mem_ar_merge_products arMergeProductsSpec_xfree

theorem has_ar_apply {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_apply" arApplySpec :=
  T.Env.Sat.has h mem_ar_apply arApplySpec_xfree

theorem has_ar_add_q {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_add_q" arAddQSpec :=
  T.Env.Sat.has h mem_ar_add_q arAddQSpec_xfree

theorem has_ar_build_sp0 {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_build_sp0" arBuildSp0Spec :=
  T.Env.Sat.has h mem_ar_build_sp0 arBuildSp0Spec_xfree

theorem has_ar_load_rule {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_load_rule" arLoadRuleSpec :=
  T.Env.Sat.has h mem_ar_load_rule arLoadRuleSpec_xfree

theorem has_ar_store_rule {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_store_rule" arStoreRuleSpec :=
  T.Env.Sat.has h mem_ar_store_rule arStoreRuleSpec_xfree

theorem has_ar_build_R {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_build_R" arBuildRSpec :=
  T.Env.Sat.has h mem_ar_build_R arBuildRSpec_xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
