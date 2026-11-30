/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_rd32
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Spec.Header.u64_mul128
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cmul
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_csub
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cfrom_small
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cpow2
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Header` (`Arisca.Spec.Header`)

Re-exports all `10` per-function `Header` contracts and defines `specs`,
`specs_nodup`, `specs_noExit`, `specs_xfree`, `mem_*`, and `has_*`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T

/-- Canonical `10`-row `SpecEntry` table matching `Header` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_rd32", [i64], [i32], arRd32Spec, true⟩
  , ⟨"ar_next_word", [i64], [.bool, i32], arNextWordSpec, true⟩
  , ⟨"ar_aalloc", [i64, i64], [i64], arAallocSpec, true⟩
  , ⟨"u64_mul128", [i64, i64], [i64, i64], u64Mul128Spec, true⟩
  , ⟨"ar_cmul", [i64, i64, i64, i64, i64], [i64, i64], arCmulSpec, true⟩
  , ⟨"ar_cadd", [i64, i64, i64, i64, i64], [i64, i64], arCaddSpec, true⟩
  , ⟨"ar_csub", [i64, i64, i64, i64, i64], [i64, i64], arCsubSpec, true⟩
  , ⟨"ar_cneg", [i64, i64, i64], [i64, i64], arCnegSpec, true⟩
  , ⟨"ar_cfrom_small", [i64, i64], [i64, i64], arCfromSmallSpec, true⟩
  , ⟨"ar_cpow2", [i64, i32], [i64, i64], arCpow2Spec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact arRd32Spec_xfree
  · exact arNextWordSpec_xfree
  · exact arAallocSpec_xfree
  · exact u64Mul128Spec_xfree
  · exact arCmulSpec_xfree
  · exact arCaddSpec_xfree
  · exact arCsubSpec_xfree
  · exact arCnegSpec_xfree
  · exact arCfromSmallSpec_xfree
  · exact arCpow2Spec_xfree

theorem mem_ar_rd32 :
    ⟨"ar_rd32", [i64], [i32], arRd32Spec, true⟩ ∈ specs :=
List.mem_cons_self

theorem mem_ar_next_word :
    ⟨"ar_next_word", [i64], [.bool, i32], arNextWordSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_ar_aalloc :
    ⟨"ar_aalloc", [i64, i64], [i64], arAallocSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_u64_mul128 :
    ⟨"u64_mul128", [i64, i64], [i64, i64], u64Mul128Spec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_ar_cmul :
    ⟨"ar_cmul", [i64, i64, i64, i64, i64], [i64, i64], arCmulSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_ar_cadd :
    ⟨"ar_cadd", [i64, i64, i64, i64, i64], [i64, i64], arCaddSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_ar_csub :
    ⟨"ar_csub", [i64, i64, i64, i64, i64], [i64, i64], arCsubSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_ar_cneg :
    ⟨"ar_cneg", [i64, i64, i64], [i64, i64], arCnegSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_ar_cfrom_small :
    ⟨"ar_cfrom_small", [i64, i64], [i64, i64], arCfromSmallSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))

theorem mem_ar_cpow2 :
    ⟨"ar_cpow2", [i64, i32], [i64, i64], arCpow2Spec, true⟩ ∈ specs :=
  by simp [specs]

theorem has_ar_rd32 {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_rd32" arRd32Spec :=
  T.Env.Sat.has h mem_ar_rd32 arRd32Spec_xfree

theorem has_ar_next_word {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_next_word" arNextWordSpec :=
  T.Env.Sat.has h mem_ar_next_word arNextWordSpec_xfree

theorem has_ar_aalloc {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_aalloc" arAallocSpec :=
  T.Env.Sat.has h mem_ar_aalloc arAallocSpec_xfree

theorem has_u64_mul128 {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "u64_mul128" u64Mul128Spec :=
  T.Env.Sat.has h mem_u64_mul128 u64Mul128Spec_xfree

theorem has_ar_cmul {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_cmul" arCmulSpec :=
  T.Env.Sat.has h mem_ar_cmul arCmulSpec_xfree

theorem has_ar_cadd {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_cadd" arCaddSpec :=
  T.Env.Sat.has h mem_ar_cadd arCaddSpec_xfree

theorem has_ar_csub {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_csub" arCsubSpec :=
  T.Env.Sat.has h mem_ar_csub arCsubSpec_xfree

theorem has_ar_cneg {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_cneg" arCnegSpec :=
  T.Env.Sat.has h mem_ar_cneg arCnegSpec_xfree

theorem has_ar_cfrom_small {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_cfrom_small" arCfromSmallSpec :=
  T.Env.Sat.has h mem_ar_cfrom_small arCfromSmallSpec_xfree

theorem has_ar_cpow2 {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_cpow2" arCpow2Spec :=
  T.Env.Sat.has h mem_ar_cpow2 arCpow2Spec_xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
