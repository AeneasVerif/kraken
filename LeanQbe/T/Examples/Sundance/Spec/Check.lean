/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_validate_prob
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_validate_cert
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_tseitin
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_dt_quant
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_cc
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_lfk
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_bvp
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_lia_bb
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_lrat
public import LeanQbe.T.Examples.Sundance.Spec.Check.sundance_check_bytes

/-!
# Canonical Upward-Only Specification Hub for `Sundance.Spec.Check`

Re-exports all `10` per-function FrameCalc contracts for `P1-6` (`sundance_check_bytes` and
its `9` helper functions) and defines the canonical `specs : List SpecEntry` table together
with `specs_nodup`, `specs_noExit`, `specs_xfree`, and `has_*` capability extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open LeanQbe.T

@[expose] public section

/-- Canonical `10`-row `SpecEntry` table for `SundanceChecker`'s orchestrator functions
(`noExit = true`, ready for `P1-6` `ModuleOk.ofCanonical` alongside the 59 reused fns). -/
def specs : List SpecEntry :=
  [ ⟨"sc_validate_prob",     [i64, i64, i64], [i64], scValidateProbSpec,     true⟩
  , ⟨"sc_validate_cert",     [i64, i64, i64], [i64], scValidateCertSpec,     true⟩
  , ⟨"sc_check_tseitin",     [i64, i64],      [i64], scCheckTseitinSpec,     true⟩
  , ⟨"sc_check_dt_quant",    [i64, i64],      [i64], scCheckDtQuantSpec,     true⟩
  , ⟨"sc_check_sub_cc",      [i64, i64],      [i64], scCheckSubCcSpec,       true⟩
  , ⟨"sc_check_sub_lfk",     [i64, i64],      [i64], scCheckSubLfkSpec,      true⟩
  , ⟨"sc_check_sub_bvp",     [i64, i64],      [i64], scCheckSubBvpSpec,      true⟩
  , ⟨"sc_check_sub_lia_bb",  [i64, i64],      [i64], scCheckSubLiaBbSpec,    true⟩
  , ⟨"sc_check_sub_lrat",    [i64, i64],      [i64], scCheckSubLratSpec,     true⟩
  , ⟨"sundance_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      sundanceCheckBytesSpec, true⟩ ]

end

public section

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scValidateProbSpec_xfree
  · exact scValidateCertSpec_xfree
  · exact scCheckTseitinSpec_xfree
  · exact scCheckDtQuantSpec_xfree
  · exact scCheckSubCcSpec_xfree
  · exact scCheckSubLfkSpec_xfree
  · exact scCheckSubBvpSpec_xfree
  · exact scCheckSubLiaBbSpec_xfree
  · exact scCheckSubLratSpec_xfree
  · exact sundanceCheckBytesSpec_xfree

theorem has_sc_validate_prob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_validate_prob" scValidateProbSpec :=
  Env.Sat.has h List.mem_cons_self scValidateProbSpec_xfree

theorem has_sc_validate_cert {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_validate_cert" scValidateCertSpec :=
  Env.Sat.has h (.tail _ List.mem_cons_self) scValidateCertSpec_xfree

theorem has_sc_check_tseitin {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_tseitin" scCheckTseitinSpec :=
  Env.Sat.has h (.tail _ (.tail _ List.mem_cons_self)) scCheckTseitinSpec_xfree

theorem has_sc_check_dt_quant {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_dt_quant" scCheckDtQuantSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ List.mem_cons_self))) scCheckDtQuantSpec_xfree

theorem has_sc_check_sub_cc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_sub_cc" scCheckSubCcSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    scCheckSubCcSpec_xfree

theorem has_sc_check_sub_lfk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_sub_lfk" scCheckSubLfkSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    scCheckSubLfkSpec_xfree

theorem has_sc_check_sub_bvp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_sub_bvp" scCheckSubBvpSpec :=
  Env.Sat.has h
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    scCheckSubBvpSpec_xfree

theorem has_sc_check_sub_lia_bb {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_sub_lia_bb" scCheckSubLiaBbSpec :=
  Env.Sat.has h
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    scCheckSubLiaBbSpec_xfree

theorem has_sc_check_sub_lrat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sc_check_sub_lrat" scCheckSubLratSpec :=
  Env.Sat.has h
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ List.mem_cons_self))))))))
    scCheckSubLratSpec_xfree

theorem has_sundance_check_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "sundance_check_bytes" sundanceCheckBytesSpec :=
  Env.Sat.has h
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ List.mem_cons_self)))))))))
    sundanceCheckBytesSpec_xfree

end

end LeanQbe.T.Examples.Sundance.Spec.Check
