/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_inv_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Float64` (`Spec.Float64`)

Coalesces internal `Float64` contracts (`f64u_msb64`, `f64u_round_pack`, `f64u_add_slow`,
`f64u_div`, `u64_mul128`, `f64s_add`, `f64u_log10_u64`), re-exports cross-subsystem leaves, and
defines `specs` (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Pure memory-preserving contract for `f64u_msb64(x)`, certifying `MsbBound x r`. -/
@[expose] def f64uMsb64Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => ∀ r : BitVec 64, MsbBound x r → Q (r, ()) m

/-- Pure memory-preserving contract for `f64u_round_pack(exp, sig55)`. -/
@[expose] def f64uRoundPackSpec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

/-- Pure memory-preserving contract for `f64u_add_slow(a, b)`. -/
@[expose] def f64uAddSlowSpec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

/-- Pure memory-preserving contract for `f64u_div(a, b)`. -/
@[expose] def f64uDivSpec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

/-- Pure memory-preserving contract for `u64_mul128(a, b)` returning `(lo, hi)`. -/
@[expose] def u64Mul128Spec : Spec [i64, i64] [i64, i64] :=
  fun _ m Q _ => ∀ lo hi : BitVec 64, Q (lo, hi, ()) m

/-- Pure memory-preserving contract for `f64s_add(a, b)`. -/
@[expose] def f64sAddSpec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

/-- Pure memory-preserving contract for `f64u_log10_u64(x)`. -/
@[expose] def f64uLog10U64Spec : Spec [i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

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

theorem has_f64u_mul {Γ : Env} (h : Γ.Sat specs) : Γ.Has "f64u_mul" f64uMulSpec :=
  Env.Sat.has h (List.mem_of_getElem? (i := 5) rfl) (fun _ _ _ _ _ h => h)

theorem has_f64u_to_u64 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "f64u_to_u64" f64uToU64Spec :=
  Env.Sat.has h (List.mem_of_getElem? (i := 9) rfl) (fun _ _ _ _ _ h => h)

theorem has_kissat_nlogpown {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_nlogpown" kissatNlogpownSpec :=
  Env.Sat.has h (List.mem_of_getElem? (i := 13) rfl) (fun _ _ _ _ _ h => h)

theorem has_kissat_get_watermark4 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_get_watermark4" getWatermark4Spec :=
  Env.Sat.has h (List.mem_of_getElem? (i := 14) rfl) (fun _ _ _ _ _ h => h)

theorem has_kissat_set_watermark4 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_set_watermark4" setWatermark4Spec :=
  Env.Sat.has h (List.mem_of_getElem? (i := 15) rfl) (fun _ _ _ _ _ h => h)

end LeanQbe.T.Examples.Kissat.Spec.Float64
