/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_round_pack
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add_slow
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_inv_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.u64_mul128
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64s_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4

/-!
# Canonical Upward-Only Specification Hub for `Float64` (`Spec.Float64`)

Re-exports all `16` per-function `Float64` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Canonical `16`-row `SpecEntry` table aligned 1-to-1 with `Src.Float64.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"f64u_msb64",            [i64],      [i64],      f64uMsb64Spec,       true⟩
  , ⟨"f64u_round_pack",       [i64, i64], [i64],      f64uRoundPackSpec,   true⟩
  , ⟨"f64u_add_slow",         [i64, i64], [i64],      f64uAddSlowSpec,     true⟩
  , ⟨"f64u_add",              [i64, i64], [i64],      f64uAddSpec,         true⟩
  , ⟨"f64u_sub",              [i64, i64], [i64],      f64uSubSpec,         true⟩
  , ⟨"f64u_mul",              [i64, i64], [i64],      f64uMulSpec,         true⟩
  , ⟨"f64u_div",              [i64, i64], [i64],      f64uDivSpec,         true⟩
  , ⟨"f64u_inv_u64",          [i64],      [i64],      f64uInvU64Spec,      true⟩
  , ⟨"f64u_from_u64",         [i64],      [i64],      f64uFromU64Spec,     true⟩
  , ⟨"f64u_to_u64",           [i64],      [i64],      f64uToU64Spec,       true⟩
  , ⟨"u64_mul128",            [i64, i64], [i64, i64], u64Mul128Spec,       true⟩
  , ⟨"f64s_add",              [i64, i64], [i64],      f64sAddSpec,         true⟩
  , ⟨"f64u_log10_u64",        [i64],      [i64],      f64uLog10U64Spec,    true⟩
  , ⟨"kissat_nlogpown",       [i64, i64], [i64],      kissatNlogpownSpec,  true⟩
  , ⟨"kissat_get_watermark4", [i64],      [i64],      getWatermark4Spec,   true⟩
  , ⟨"kissat_set_watermark4", [i64, i64], [],         setWatermark4Spec,   true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact f64uMsb64Spec_xfree
  · exact f64uRoundPackSpec_xfree
  · exact f64uAddSlowSpec_xfree
  · exact f64uAddSpec_xfree
  · exact f64uSubSpec_xfree
  · exact f64uMulSpec_xfree
  · exact f64uDivSpec_xfree
  · exact f64uInvU64Spec_xfree
  · exact f64uFromU64Spec_xfree
  · exact f64uToU64Spec_xfree
  · exact u64Mul128Spec_xfree
  · exact f64sAddSpec_xfree
  · exact f64uLog10U64Spec_xfree
  · exact kissatNlogpownSpec_xfree
  · exact getWatermark4Spec_xfree
  · exact setWatermark4Spec_xfree

theorem mem_f64u_msb64 :
    ⟨"f64u_msb64", [i64], [i64], f64uMsb64Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_round_pack :
    ⟨"f64u_round_pack", [i64, i64], [i64], f64uRoundPackSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_add_slow :
    ⟨"f64u_add_slow", [i64, i64], [i64], f64uAddSlowSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_add :
    ⟨"f64u_add", [i64, i64], [i64], f64uAddSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_sub :
    ⟨"f64u_sub", [i64, i64], [i64], f64uSubSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_mul :
    ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_div :
    ⟨"f64u_div", [i64, i64], [i64], f64uDivSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_inv_u64 :
    ⟨"f64u_inv_u64", [i64], [i64], f64uInvU64Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_from_u64 :
    ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_to_u64 :
    ⟨"f64u_to_u64", [i64], [i64], f64uToU64Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_u64_mul128 :
    ⟨"u64_mul128", [i64, i64], [i64, i64], u64Mul128Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64s_add :
    ⟨"f64s_add", [i64, i64], [i64], f64sAddSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_f64u_log10_u64 :
    ⟨"f64u_log10_u64", [i64], [i64], f64uLog10U64Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_nlogpown :
    ⟨"kissat_nlogpown", [i64, i64], [i64], kissatNlogpownSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_get_watermark4 :
    ⟨"kissat_get_watermark4", [i64], [i64], getWatermark4Spec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_set_watermark4 :
    ⟨"kissat_set_watermark4", [i64, i64], [], setWatermark4Spec, true⟩ ∈ specs := by simp [specs]

theorem has_f64u_msb64 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_msb64" f64uMsb64Spec :=
  Env.Sat.has h mem_f64u_msb64 f64uMsb64Spec_xfree

theorem has_f64u_round_pack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_round_pack" f64uRoundPackSpec :=
  Env.Sat.has h mem_f64u_round_pack f64uRoundPackSpec_xfree

theorem has_f64u_add_slow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_add_slow" f64uAddSlowSpec :=
  Env.Sat.has h mem_f64u_add_slow f64uAddSlowSpec_xfree

theorem has_f64u_add {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_add" f64uAddSpec :=
  Env.Sat.has h mem_f64u_add f64uAddSpec_xfree

theorem has_f64u_sub {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_sub" f64uSubSpec :=
  Env.Sat.has h mem_f64u_sub f64uSubSpec_xfree

theorem has_f64u_mul {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_mul" f64uMulSpec :=
  Env.Sat.has h mem_f64u_mul f64uMulSpec_xfree

theorem has_f64u_div {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_div" f64uDivSpec :=
  Env.Sat.has h mem_f64u_div f64uDivSpec_xfree

theorem has_f64u_inv_u64 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_inv_u64" f64uInvU64Spec :=
  Env.Sat.has h mem_f64u_inv_u64 f64uInvU64Spec_xfree

theorem has_f64u_from_u64 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_from_u64" f64uFromU64Spec :=
  Env.Sat.has h mem_f64u_from_u64 f64uFromU64Spec_xfree

theorem has_f64u_to_u64 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_to_u64" f64uToU64Spec :=
  Env.Sat.has h mem_f64u_to_u64 f64uToU64Spec_xfree

theorem has_u64_mul128 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "u64_mul128" u64Mul128Spec :=
  Env.Sat.has h mem_u64_mul128 u64Mul128Spec_xfree

theorem has_f64s_add {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64s_add" f64sAddSpec :=
  Env.Sat.has h mem_f64s_add f64sAddSpec_xfree

theorem has_f64u_log10_u64 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "f64u_log10_u64" f64uLog10U64Spec :=
  Env.Sat.has h mem_f64u_log10_u64 f64uLog10U64Spec_xfree

theorem has_kissat_nlogpown {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_nlogpown" kissatNlogpownSpec :=
  Env.Sat.has h mem_kissat_nlogpown kissatNlogpownSpec_xfree

theorem has_kissat_get_watermark4 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_get_watermark4" getWatermark4Spec :=
  Env.Sat.has h mem_kissat_get_watermark4 getWatermark4Spec_xfree

theorem has_kissat_set_watermark4 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_set_watermark4" setWatermark4Spec :=
  Env.Sat.has h mem_kissat_set_watermark4 setWatermark4Spec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
