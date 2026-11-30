/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_ttsim
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dzero
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dlit
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dmul
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_daxpy
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dcanon
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_install_rule
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_mask6
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_gate
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_cone
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_setup_dynamic
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_check_main
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Driver` (`Arisca.Spec.Driver`)

Re-exports all `14` per-function `Driver` contracts and defines `specs`,
`specs_nodup`, `specs_noExit`, `specs_xfree`, `mem_*`, and `has_*`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T

/-- Canonical `14`-row `SpecEntry` table matching `Driver` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_ttsim", [i64, i32, i32, i64], [.bool, i64], arTtsimSpec, true⟩
  , ⟨"ar_dzero", [i64], [], arDzeroSpec, true⟩
  , ⟨"ar_dlit", [i64, i32, i32], [], arDlitSpec, true⟩
  , ⟨"ar_dmul", [i64, i64, i64], [], arDmulSpec, true⟩
  , ⟨"ar_daxpy", [i64, i64, i64], [], arDaxpySpec, true⟩
  , ⟨"ar_dcanon", [i64, i64], [i32], arDcanonSpec, true⟩
  , ⟨"ar_install_rule", [i64, i32, i32], [.bool], arInstallRuleSpec, true⟩
  , ⟨"ar_mask6", [i32], [i64], arMask6Spec, true⟩
  , ⟨"ar_do_gate", [i64], [.bool], arDoGateSpec, true⟩
  , ⟨"ar_do_cone", [i64], [.bool], arDoConeSpec, true⟩
  , ⟨"ar_setup_dynamic", [i64], [.bool], arSetupDynamicSpec, true⟩
  , ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigSpec, true⟩
  , ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainSpec, true⟩
  , ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], ariscaCheckBytesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact arTtsimSpec_xfree
  · exact arDzeroSpec_xfree
  · exact arDlitSpec_xfree
  · exact arDmulSpec_xfree
  · exact arDaxpySpec_xfree
  · exact arDcanonSpec_xfree
  · exact arInstallRuleSpec_xfree
  · exact arMask6Spec_xfree
  · exact arDoGateSpec_xfree
  · exact arDoConeSpec_xfree
  · exact arSetupDynamicSpec_xfree
  · exact ariscaCheckAigSpec_xfree
  · exact arCheckMainSpec_xfree
  · exact ariscaCheckBytesSpec_xfree

theorem mem_ar_ttsim :
    ⟨"ar_ttsim", [i64, i32, i32, i64], [.bool, i64], arTtsimSpec, true⟩ ∈ specs :=
List.mem_cons_self

theorem mem_ar_dzero :
    ⟨"ar_dzero", [i64], [], arDzeroSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_ar_dlit :
    ⟨"ar_dlit", [i64, i32, i32], [], arDlitSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_ar_dmul :
    ⟨"ar_dmul", [i64, i64, i64], [], arDmulSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_ar_daxpy :
    ⟨"ar_daxpy", [i64, i64, i64], [], arDaxpySpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_ar_dcanon :
    ⟨"ar_dcanon", [i64, i64], [i32], arDcanonSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_ar_install_rule :
    ⟨"ar_install_rule", [i64, i32, i32], [.bool], arInstallRuleSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_ar_mask6 :
    ⟨"ar_mask6", [i32], [i64], arMask6Spec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_ar_do_gate :
    ⟨"ar_do_gate", [i64], [.bool], arDoGateSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))

theorem mem_ar_do_cone :
    ⟨"ar_do_cone", [i64], [.bool], arDoConeSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_setup_dynamic :
    ⟨"ar_setup_dynamic", [i64], [.bool], arSetupDynamicSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_arisca_check_aig :
    ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_ar_check_main :
    ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_arisca_check_bytes :
    ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaCheckBytesSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem has_ar_ttsim {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_ttsim" arTtsimSpec :=
  T.Env.Sat.has h mem_ar_ttsim arTtsimSpec_xfree

theorem has_ar_dzero {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_dzero" arDzeroSpec :=
  T.Env.Sat.has h mem_ar_dzero arDzeroSpec_xfree

theorem has_ar_dlit {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_dlit" arDlitSpec :=
  T.Env.Sat.has h mem_ar_dlit arDlitSpec_xfree

theorem has_ar_dmul {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_dmul" arDmulSpec :=
  T.Env.Sat.has h mem_ar_dmul arDmulSpec_xfree

theorem has_ar_daxpy {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_daxpy" arDaxpySpec :=
  T.Env.Sat.has h mem_ar_daxpy arDaxpySpec_xfree

theorem has_ar_dcanon {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_dcanon" arDcanonSpec :=
  T.Env.Sat.has h mem_ar_dcanon arDcanonSpec_xfree

theorem has_ar_install_rule {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_install_rule" arInstallRuleSpec :=
  T.Env.Sat.has h mem_ar_install_rule arInstallRuleSpec_xfree

theorem has_ar_mask6 {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_mask6" arMask6Spec :=
  T.Env.Sat.has h mem_ar_mask6 arMask6Spec_xfree

theorem has_ar_do_gate {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_do_gate" arDoGateSpec :=
  T.Env.Sat.has h mem_ar_do_gate arDoGateSpec_xfree

theorem has_ar_do_cone {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_do_cone" arDoConeSpec :=
  T.Env.Sat.has h mem_ar_do_cone arDoConeSpec_xfree

theorem has_ar_setup_dynamic {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_setup_dynamic" arSetupDynamicSpec :=
  T.Env.Sat.has h mem_ar_setup_dynamic arSetupDynamicSpec_xfree

theorem has_arisca_check_aig {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "arisca_check_aig" ariscaCheckAigSpec :=
  T.Env.Sat.has h mem_arisca_check_aig ariscaCheckAigSpec_xfree

theorem has_ar_check_main {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_check_main" arCheckMainSpec :=
  T.Env.Sat.has h mem_ar_check_main arCheckMainSpec_xfree

theorem has_arisca_check_bytes {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "arisca_check_bytes" ariscaCheckBytesSpec :=
  T.Env.Sat.has h mem_arisca_check_bytes ariscaCheckBytesSpec_xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
