/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_isqrt
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ilog10
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_tick_reluctant
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_scale_delta_probe
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_update_smooth
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_scale_delta
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_fill_u64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_max_u64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_elim_delta_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_lcg_next
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_swap_averages
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical FrameCalc Certification Hub for `Limits` (`Proofs.Limits`)

Collects all `15` per-function FrameCalc WP proofs in `Proofs.Limits.*` (`framecalc.check true`,
`0` `Proof.*` imports) into `cert : SegCert Spec.Float64.specs Src.Limits.fns Spec.Limits.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem maxU64Spec_xfree : maxU64Spec.XFree := by xfree
public theorem elimDeltaTicksSpec_xfree : elimDeltaTicksSpec.XFree := by xfree
public theorem isqrtSpec_xfree : isqrtSpec.XFree := by xfree
public theorem ilog10Spec_xfree : ilog10Spec.XFree := by xfree
public theorem lcgNextSpec_xfree : lcgNextSpec.XFree := by xfree
public theorem tickReluctantSpec_xfree : tickReluctantSpec.XFree := by xfree
public theorem fillU64Spec_xfree : fillU64Spec.XFree := by xfree
public theorem sortU32Spec_xfree : sortU32Spec.XFree := by xfree
public theorem scaleDeltaProbeSpec_xfree : scaleDeltaProbeSpec.XFree := by xfree
public theorem updateSmoothSpec_xfree : updateSmoothSpec.XFree := by xfree
public theorem scaleDeltaSpec_xfree : scaleDeltaSpec.XFree := by xfree
public theorem extGet64Spec_xfree : extGet64Spec.XFree := by xfree
public theorem extSet64Spec_xfree : extSet64Spec.XFree := by xfree
public theorem decClauseCountSpec_xfree : decClauseCountSpec.XFree := by xfree
public theorem markAddedLiteralSpec_xfree : markAddedLiteralSpec.XFree := by xfree
public theorem modeStateInitSpec_xfree : modeStateInitSpec.XFree := by xfree
public theorem swapAveragesSpec_xfree : swapAveragesSpec.XFree := by xfree

public theorem specs_nodup : (Spec.Limits.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Limits.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Limits.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Limits.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> xfree

public theorem specs_sigs :
    Spec.Limits.specs.map SpecEntry.sig = Src.Limits.fns.map Fn.sig := by
  decide

public theorem mem_kissat_max_u64 :
    ⟨"kissat_max_u64", [i64, i64], [i64], maxU64Spec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem mem_kissat_elim_delta_ticks :
    ⟨"kissat_elim_delta_ticks", [i64, Ty.bool], [i64], elimDeltaTicksSpec, true⟩ ∈
      Spec.Limits.specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem mem_kissat_isqrt :
    ⟨"kissat_isqrt", [i64], [i64], isqrtSpec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem mem_kissat_ilog10 :
    ⟨"kissat_ilog10", [i64], [i64], ilog10Spec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem mem_kissat_lcg_next :
    ⟨"kissat_lcg_next", [i64], [i64], lcgNextSpec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem mem_kissat_tick_reluctant :
    ⟨"kissat_tick_reluctant", [i64], [], tickReluctantSpec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem mem_kissat_fill_u64 :
    ⟨"kissat_fill_u64", [i64, i64, i64], [], fillU64Spec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem mem_kissat_sort_u32 :
    ⟨"kissat_sort_u32", [i64, i32], [], sortU32Spec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem mem_kissat_scale_delta_probe :
    ⟨"kissat_scale_delta_probe", [i64, i64], [i64], scaleDeltaProbeSpec, true⟩ ∈
      Spec.Limits.specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem mem_kissat_update_smooth :
    ⟨"kissat_update_smooth", [i64, i64], [], updateSmoothSpec, true⟩ ∈
      Spec.Limits.specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem mem_kissat_scale_delta :
    ⟨"kissat_scale_delta", [i64, i64], [i64], scaleDeltaSpec, true⟩ ∈
      Spec.Limits.specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem mem_kissat_ext_get64 :
    ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem mem_kissat_ext_set64 :
    ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem mem_kissat_mode_state_init :
    ⟨"kissat_mode_state_init", [i64], [], modeStateInitSpec, true⟩ ∈ Spec.Limits.specs :=
  List.mem_of_getElem? (i := 15) rfl

public theorem mem_kissat_swap_averages :
    ⟨"kissat_swap_averages", [i64, i64, i64], [], swapAveragesSpec, true⟩ ∈
      Spec.Limits.specs :=
  List.mem_of_getElem? (i := 16) rfl

public theorem has_kissat_max_u64 {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_max_u64" maxU64Spec :=
  Env.Sat.has h mem_kissat_max_u64 maxU64Spec_xfree

public theorem has_kissat_elim_delta_ticks {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_elim_delta_ticks" elimDeltaTicksSpec :=
  Env.Sat.has h mem_kissat_elim_delta_ticks elimDeltaTicksSpec_xfree

public theorem has_kissat_isqrt {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_isqrt" isqrtSpec :=
  Env.Sat.has h mem_kissat_isqrt isqrtSpec_xfree

public theorem has_kissat_ilog10 {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_ilog10" ilog10Spec :=
  Env.Sat.has h mem_kissat_ilog10 ilog10Spec_xfree

public theorem has_kissat_lcg_next {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_lcg_next" lcgNextSpec :=
  Env.Sat.has h mem_kissat_lcg_next lcgNextSpec_xfree

public theorem has_kissat_tick_reluctant {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_tick_reluctant" tickReluctantSpec :=
  Env.Sat.has h mem_kissat_tick_reluctant tickReluctantSpec_xfree

public theorem has_kissat_fill_u64 {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_fill_u64" fillU64Spec :=
  Env.Sat.has h mem_kissat_fill_u64 fillU64Spec_xfree

public theorem has_kissat_sort_u32 {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_sort_u32" sortU32Spec :=
  Env.Sat.has h mem_kissat_sort_u32 sortU32Spec_xfree

public theorem has_kissat_scale_delta_probe {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec :=
  Env.Sat.has h mem_kissat_scale_delta_probe scaleDeltaProbeSpec_xfree

public theorem has_kissat_update_smooth {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_update_smooth" updateSmoothSpec :=
  Env.Sat.has h mem_kissat_update_smooth updateSmoothSpec_xfree

public theorem has_kissat_scale_delta {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_scale_delta" scaleDeltaSpec :=
  Env.Sat.has h mem_kissat_scale_delta scaleDeltaSpec_xfree

public theorem has_kissat_ext_get64 {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_ext_get64" extGet64Spec :=
  Env.Sat.has h mem_kissat_ext_get64 extGet64Spec_xfree

public theorem has_kissat_ext_set64 {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_ext_set64" extSet64Spec :=
  Env.Sat.has h mem_kissat_ext_set64 extSet64Spec_xfree

public theorem has_kissat_mode_state_init {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_mode_state_init" modeStateInitSpec :=
  Env.Sat.has h mem_kissat_mode_state_init modeStateInitSpec_xfree

public theorem has_kissat_swap_averages {Γ : Env} (h : Γ.Sat Spec.Limits.specs) :
    Γ.Has "kissat_swap_averages" swapAveragesSpec :=
  Env.Sat.has h mem_kissat_swap_averages swapAveragesSpec_xfree

public theorem cert : SegCert Spec.Float64.specs Src.Limits.fns Spec.Limits.specs := by
  intro Γ hdeps hrows
  have hFromU64 := Spec.Float64.has_f64u_from_u64 hdeps
  have hAdd := Spec.Float64.has_f64u_add hdeps
  have hSub := Spec.Float64.has_f64u_sub hdeps
  have hMul := Spec.Float64.has_f64u_mul hdeps
  have hToU64 := Spec.Float64.has_f64u_to_u64 hdeps
  have hLog10 := Spec.Float64.has_f64u_log10_u64 hdeps
  have hMax := has_kissat_max_u64 hrows
  have hGet64 := has_kissat_ext_get64 hrows
  have hSet64 := has_kissat_ext_set64 hrows
  have hInit := has_kissat_mode_state_init hrows
  exact ⟨SpecEntry.Impl.of (kissat_isqrt_wp Γ),
         SpecEntry.Impl.of (kissat_ilog10_wp Γ),
         SpecEntry.Impl.of (kissat_tick_reluctant_wp Γ),
         SpecEntry.Impl.of (kissat_scale_delta_probe_wp Γ hLog10 hSub hMul hAdd hFromU64 hToU64),
         SpecEntry.Impl.of (kissat_update_smooth_wp Γ hFromU64 hSub hMul hAdd),
         SpecEntry.Impl.of (kissat_scale_delta_wp Γ hLog10 hSub hMul hAdd hFromU64 hToU64),
         SpecEntry.Impl.of (kissat_fill_u64_wp Γ),
         SpecEntry.Impl.of (kissat_sort_u32_wp Γ),
         SpecEntry.Impl.of (kissat_max_u64_wp Γ),
         SpecEntry.Impl.of (kissat_elim_delta_ticks_wp Γ hMax),
         SpecEntry.Impl.of (kissat_lcg_next_wp Γ),
         SpecEntry.Impl.of (kissat_ext_get64_wp Γ),
         SpecEntry.Impl.of (kissat_ext_set64_wp Γ),
         SpecEntry.Impl.of (kissat_dec_clause_count_wp Γ),
         SpecEntry.Impl.of (kissat_mark_added_literal_wp Γ hGet64 hSet64),
         SpecEntry.Impl.of (kissat_mode_state_init_wp Γ hGet64 hSet64),
         SpecEntry.Impl.of (kissat_swap_averages_wp Γ hInit hGet64 hSet64),
         ⟨⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Limits
