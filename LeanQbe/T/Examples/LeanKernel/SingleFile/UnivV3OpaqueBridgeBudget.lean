/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-3 Budgeted TypeChecker Allocator & Adapter WPs (`KernelV3Opaque` + `SimpleInductV3`)

Arch-free compiled-C++0 FrameCalc WPs (`XPost` arbitrary, so total memory safety with `X := False`
and `0` leaks, `<= std3` axioms) for ALL Stage-3 budgeted TypeChecker entrypoints:

1. **`KernelV3Opaque.lk_sf_v3o_alloc_tc`** (`MR 151`): exact clamping `max_rec_depth ∈ [1, 512]`
   (default `128`) and `fuel ∈ [1, 262144]` (default `256`), initializing `tc->rec_depth = 0` via
   `lk_tc_init`.
2. **All `4` `KernelV3Opaque.lk_sf_v3o_ad_*` adapters** (`check`, `ensure_sort`, `is_prop`,
   `is_def_eq`) routing through `lk_sf_v3o_alloc_tc`.
3. **`SimpleInductV3.lk_sf_v3_alloc_tc_budget`** (`MR 145`): exact clamping
   `max_rec_depth ∈ [1, 128]` (default `128`) and `fuel ∈ [1, 65536]` (default `256`).
4. **All `5` `SimpleInductV3.lk_v2_ind_tc_*` adapters** (`whnf`, `infer`, `check`, `ensure_sort`,
   `is_def_eq`) routing `&st->tc_ctx` through `lk_sf_v3_alloc_tc_budget`.
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m => let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "UnivV3OpaqueBridgeBudget leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact Clamping Arithmetic (`KernelV3Opaque` & `SimpleInductV3`) -/

/-- Stage-3 `KernelV3Opaque.lk_sf_v3o_alloc_tc` recursion-depth clamp (`0 → 128`, cap `512`). -/
@[expose] def lkSfV3oClampMrd (mrd : BitVec 64) : BitVec 64 :=
  if mrd = 0#64 then 128#64 else if (512#64 : BitVec 64).ult mrd then 512#64 else mrd

/-- Stage-3 `KernelV3Opaque.lk_sf_v3o_alloc_tc` fuel clamp (`0 → 256`, cap `262144`). -/
@[expose] def lkSfV3oClampFuel (fuel : BitVec 64) : BitVec 64 :=
  if fuel = 0#64 then 256#64 else if (262144#64 : BitVec 64).ult fuel then 262144#64 else fuel

/-- Stage-3 `SimpleInductV3.lk_sf_v3_alloc_tc_budget` recursion-depth clamp (`0 ∨ >128 → 128`). -/
@[expose] def lkSfV3IndClampMrd (mrd : BitVec 64) : BitVec 64 :=
  if mrd = 0#64 ∨ (128#64 : BitVec 64).ult mrd = true then 128#64 else mrd

/-- Stage-3 `SimpleInductV3.lk_sf_v3_alloc_tc_budget` fuel clamp (`0 → 256`, cap `65536`). -/
@[expose] def lkSfV3IndClampFuel (fuel : BitVec 64) : BitVec 64 :=
  if fuel = 0#64 then 256#64 else if (65536#64 : BitVec 64).ult fuel then 65536#64 else fuel

/-- Exact range bounds for `lkSfV3oClampMrd`: always in `[1, 512]`. -/
theorem lkSfV3oClampMrd_bounds (mrd : BitVec 64) :
    1 ≤ (lkSfV3oClampMrd mrd).toNat ∧ (lkSfV3oClampMrd mrd).toNat ≤ 512 := by
  unfold lkSfV3oClampMrd
  by_cases h0 : mrd = 0#64
  · rw [ite_eq_left h0]; decide
  · rw [ite_eq_right h0]
    by_cases hhi : (512#64 : BitVec 64).ult mrd = true
    · rw [ite_eq_left hhi]; decide
    · rw [ite_eq_right hhi]
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hhi
      have hpos : 0 < mrd.toNat := by
        cases Nat.eq_zero_or_pos mrd.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h0
        | inr hp => exact hp
      omega

/-- Exact range bounds for `lkSfV3oClampFuel`: always in `[1, 262144]`. -/
theorem lkSfV3oClampFuel_bounds (fuel : BitVec 64) :
    1 ≤ (lkSfV3oClampFuel fuel).toNat ∧ (lkSfV3oClampFuel fuel).toNat ≤ 262144 := by
  unfold lkSfV3oClampFuel
  by_cases h0 : fuel = 0#64
  · rw [ite_eq_left h0]; decide
  · rw [ite_eq_right h0]
    by_cases hhi : (262144#64 : BitVec 64).ult fuel = true
    · rw [ite_eq_left hhi]; decide
    · rw [ite_eq_right hhi]
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hhi
      have hpos : 0 < fuel.toNat := by
        cases Nat.eq_zero_or_pos fuel.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h0
        | inr hp => exact hp
      omega

/-- Exact identity preservation for in-range `mrd ∈ [1, 512]` in `lkSfV3oClampMrd`. -/
theorem lkSfV3oClampMrd_in_range {mrd : BitVec 64} (hlo : 1 ≤ mrd.toNat) (hhi : mrd.toNat ≤ 512) :
    lkSfV3oClampMrd mrd = mrd := by
  unfold lkSfV3oClampMrd
  have hne : mrd ≠ 0#64 := fun h => by subst h; simp at hlo
  have hnu : ¬ ((512#64 : BitVec 64).ult mrd = true) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  rw [ite_eq_right hne, ite_eq_right hnu]

/-- Exact identity preservation for in-range `fuel ∈ [1, 262144]` in `lkSfV3oClampFuel` (including
`65536` and `262144`!). -/
theorem lkSfV3oClampFuel_in_range {fuel : BitVec 64} (hlo : 1 ≤ fuel.toNat)
    (hhi : fuel.toNat ≤ 262144) : lkSfV3oClampFuel fuel = fuel := by
  unfold lkSfV3oClampFuel
  have hne : fuel ≠ 0#64 := fun h => by subst h; simp at hlo
  have hnu : ¬ ((262144#64 : BitVec 64).ult fuel = true) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  rw [ite_eq_right hne, ite_eq_right hnu]

/-- Exact range bounds for `lkSfV3IndClampMrd`: always in `[1, 128]`. -/
theorem lkSfV3IndClampMrd_bounds (mrd : BitVec 64) :
    1 ≤ (lkSfV3IndClampMrd mrd).toNat ∧ (lkSfV3IndClampMrd mrd).toNat ≤ 128 := by
  unfold lkSfV3IndClampMrd
  by_cases h : mrd = 0#64 ∨ (128#64 : BitVec 64).ult mrd = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have hne : mrd ≠ 0#64 := fun h0 => h (Or.inl h0)
    have hle : ¬ ((128#64 : BitVec 64).ult mrd = true) := fun hu => h (Or.inr hu)
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hle
    have hpos : 0 < mrd.toNat := by
      cases Nat.eq_zero_or_pos mrd.toNat with
      | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
      | inr hp => exact hp
    omega

/-- Exact range bounds for `lkSfV3IndClampFuel`: always in `[1, 65536]`. -/
theorem lkSfV3IndClampFuel_bounds (fuel : BitVec 64) :
    1 ≤ (lkSfV3IndClampFuel fuel).toNat ∧ (lkSfV3IndClampFuel fuel).toNat ≤ 65536 := by
  unfold lkSfV3IndClampFuel
  by_cases h0 : fuel = 0#64
  · rw [ite_eq_left h0]; decide
  · rw [ite_eq_right h0]
    by_cases hhi : (65536#64 : BitVec 64).ult fuel = true
    · rw [ite_eq_left hhi]; decide
    · rw [ite_eq_right hhi]
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hhi
      have hpos : 0 < fuel.toNat := by
        cases Nat.eq_zero_or_pos fuel.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h0
        | inr hp => exact hp
      omega

/-- Exact identity preservation for in-range `mrd ∈ [1, 128]` in `lkSfV3IndClampMrd`. -/
theorem lkSfV3IndClampMrd_in_range {mrd : BitVec 64} (hlo : 1 ≤ mrd.toNat) (hhi : mrd.toNat ≤ 128) :
    lkSfV3IndClampMrd mrd = mrd := by
  unfold lkSfV3IndClampMrd
  have h : ¬ (mrd = 0#64 ∨ (128#64 : BitVec 64).ult mrd = true) := by
    rintro (rfl | hu)
    · simp at hlo
    · simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hu; omega
  rw [ite_eq_right h]

/-- Exact identity preservation for in-range `fuel ∈ [1, 65536]` in `lkSfV3IndClampFuel`. -/
theorem lkSfV3IndClampFuel_in_range {fuel : BitVec 64} (hlo : 1 ≤ fuel.toNat)
    (hhi : fuel.toNat ≤ 65536) : lkSfV3IndClampFuel fuel = fuel := by
  unfold lkSfV3IndClampFuel
  have hne : fuel ≠ 0#64 := fun h => by subst h; simp at hlo
  have hnu : ¬ ((65536#64 : BitVec 64).ult fuel = true) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  rw [ite_eq_right hne, ite_eq_right hnu]

/-! ## 2. Parametric Budgeted TC Allocator Spec & Compiled WPs -/

/-- Exact CPS contract for Stage-3 budgeted TC allocators parameterized by `(clampMrd, clampFuel)`:
checks `ctx`/`ctx->st`, syncs `st->env`, allocates `120` bytes from `st->rt->mh`, clamps
`(max_rec_depth, fuel)`, calls `lk_tc_init` (which initializes `rec_depth = 0`), and optionally
clones `lctx`. -/
@[expose] def lkSfV3AllocTcSpec (clampMrd clampFuel : BitVec 64 → BitVec 64)
    (S_sync : Spec [i64, i64] []) (S_mal : Spec [i64, i64] [i64])
    (S_init : Spec [i64, i64, i32, i64, i64, i64] []) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    if ctx = 0#64 then Q (0#64, ()) m
    else ∃ (st : BitVec 64) (R0 : Mem 64 → Prop), (cell64 ctx st ⋆ R0) m ∧
      if st = 0#64 then Q (0#64, ()) m
      else lkCps S_sync (st, env, ()) (fun () m1 =>
        ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        lkCps S_mal (rt, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
             cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
            lkCps S_init (raw, st, safety, clampMrd mrd, clampFuel fuel, hooks, ())
              (fun () m3 =>
              if lctx = 0#64 then Q (raw, ()) m3
              else ∃ (lh : BitVec 64) (R3 : Mem 64 → Prop), (cell64 lctx lh ⋆ R3) m3 ∧
                lkCps lkIncSpec (lh, ()) (fun () m4 =>
                  ∃ (lh2 ln2 lp2 oh on op : BitVec 64) (R4 : Mem 64 → Prop),
                    (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆ cell64 (lctx + 16#64) lp2 ⋆
                     cell64 (raw + 8#64) oh ⋆ cell64 (raw + 16#64) on ⋆
                     cell64 (raw + 24#64) op ⋆ R4) m4 ∧
                    ∀ m5, (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆
                           cell64 (lctx + 16#64) lp2 ⋆ cell64 (raw + 8#64) lh2 ⋆
                           cell64 (raw + 16#64) ln2 ⋆ cell64 (raw + 24#64) lp2 ⋆ R4) m5 →
                      Q (raw, ()) m5) m3) m2) m1) m

/-- Monotonicity of `lkSfV3AllocTcSpec`. -/
theorem lkSfV3AllocTcSpec_mono {clampMrd clampFuel : BitVec 64 → BitVec 64}
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init) :
    SpecMono (lkSfV3AllocTcSpec clampMrd clampFuel S_sync S_mal S_init) := by
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV3AllocTcSpec] at h ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hc] at h ⊢; rcases h with ⟨st, R0, hm0, hbr⟩
    refine ⟨st, R0, hm0, ?_⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hs] at hbr ⊢
      refine hSyM _ _ _ _ _ _ hbr fun () m1 ⟨rt, R1, hm1, hma⟩ =>
        ⟨rt, R1, hm1, hMaM _ _ _ _ _ _ hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_⟩
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hr] at h2 ⊢; rcases h2 with ⟨hooks, mrd, fl, R2, hm2, hin⟩
        refine ⟨hooks, mrd, fl, R2, hm2, hInM _ _ _ _ _ _ hin fun () m3 h3 => ?_⟩
        by_cases hl : lctx = 0#64
        · rw [ite_eq_left hl] at h3 ⊢; exact himp _ _ h3
        · rw [ite_eq_right hl] at h3 ⊢; rcases h3 with ⟨lh, R3, hm3, hinc⟩
          exact ⟨lh, R3, hm3, lkIncSpec_mono _ _ _ _ _ _ hinc
            fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hk4⟩ =>
              ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, fun m5 hm5 => himp _ _ (hk4 m5 hm5)⟩⟩

/-- Complete FrameCalc WP for compiled `KernelV3Opaque.lk_sf_v3o_alloc_tc` (`MR 151`):
total-memory-safe (`∀ X`), `0` leaks, enforcing exact Stage-3 clamping `max_rec_depth ∈ [1, 512]`
and `fuel ∈ [1, 262144]`! -/
theorem lk_sf_v3o_alloc_tc_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync) (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkSfV3AllocTcSpec lkSfV3oClampMrd lkSfV3oClampFuel S_sync S_mal S_init xs m Q X →
      Func.wp Γ lk_sf_v3o_alloc_tc.body xs m Q X := by
  dsimp [lk_sf_v3o_alloc_tc]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3o_alloc_tc_body; dsimp only [lkSfV3AllocTcSpec] at h
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; rcases h with ⟨st, R0, hm0, hbr⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hSync hSyM hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ?_
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMaM hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
          by_cases hr : raw = 0#64
          · rw [ite_eq_left hr] at h2; subst hr; sym => fsteps
          · rw [ite_eq_right hr] at h2; rcases h2 with ⟨hooks, mrd, fl, R2, hm2, hin⟩
            have hMrd : mrd = 0#64 ∨ (mrd ≠ 0#64 ∧ (512#64 : BitVec 64).ult mrd = true) ∨
                (mrd ≠ 0#64 ∧ (512#64 : BitVec 64).ult mrd = false) := by
              by_cases h1 : mrd = 0#64
              · exact Or.inl h1
              · by_cases h2 : (512#64 : BitVec 64).ult mrd = true
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            have hFl : fl = 0#64 ∨ (fl ≠ 0#64 ∧ (262144#64 : BitVec 64).ult fl = true) ∨
                (fl ≠ 0#64 ∧ (262144#64 : BitVec 64).ult fl = false) := by
              by_cases h1 : fl = 0#64
              · exact Or.inl h1
              · by_cases h2 : (262144#64 : BitVec 64).ult fl = true
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            rcases hMrd with hmrd0 | ⟨hmrdNe, hmrdU⟩ | ⟨hmrdNe, hmrdF⟩ <;>
            rcases hFl with hfl0 | ⟨hflNe, hflU⟩ | ⟨hflNe, hflF⟩ <;>
            · simp only [lkSfV3oClampMrd, lkSfV3oClampFuel,
                Bool.false_eq_true, ↓reduceIte, *] at hin
              sym => fsteps; ftactic =>
                refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                by_cases hl : lctx = 0#64
                · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInc lkIncSpec_mono hinc
                      fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hk4⟩ => ?_
                    sym => fsteps; ftactic => framecalc

/-- Complete FrameCalc WP for compiled `SimpleInductV3.lk_sf_v3_alloc_tc_budget` (`MR 145`):
total-memory-safe (`∀ X`), `0` leaks, enforcing exact inductive Stage-3 clamping
`max_rec_depth ∈ [1, 128]` and `fuel ∈ [1, 65536]`! -/
theorem lk_sf_v3_alloc_tc_budget_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync) (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkSfV3AllocTcSpec lkSfV3IndClampMrd lkSfV3IndClampFuel
        S_sync S_mal S_init xs m Q X →
      Func.wp Γ lk_sf_v3_alloc_tc_budget.body xs m Q X := by
  dsimp [lk_sf_v3_alloc_tc_budget]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3_alloc_tc_budget_body; dsimp only [lkSfV3AllocTcSpec] at h
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; rcases h with ⟨st, R0, hm0, hbr⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hSync hSyM hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ?_
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMaM hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
          by_cases hr : raw = 0#64
          · rw [ite_eq_left hr] at h2; subst hr; sym => fsteps
          · rw [ite_eq_right hr] at h2; rcases h2 with ⟨hooks, mrd, fl, R2, hm2, hin⟩
            have hMrd : mrd = 0#64 ∨ (mrd ≠ 0#64 ∧ (128#64 : BitVec 64).ult mrd = true) ∨
                (mrd ≠ 0#64 ∧ (128#64 : BitVec 64).ult mrd = false) := by
              by_cases h1 : mrd = 0#64
              · exact Or.inl h1
              · by_cases h2 : (128#64 : BitVec 64).ult mrd = true
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            have hFl : fl = 0#64 ∨ (fl ≠ 0#64 ∧ (65536#64 : BitVec 64).ult fl = true) ∨
                (fl ≠ 0#64 ∧ (65536#64 : BitVec 64).ult fl = false) := by
              by_cases h1 : fl = 0#64
              · exact Or.inl h1
              · by_cases h2 : (65536#64 : BitVec 64).ult fl = true
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            rcases hMrd with hmrd0 | ⟨hmrdNe, hmrdU⟩ | ⟨hmrdNe, hmrdF⟩ <;>
            rcases hFl with hfl0 | ⟨hflNe, hflU⟩ | ⟨hflNe, hflF⟩ <;>
            · simp only [lkSfV3IndClampMrd, lkSfV3IndClampFuel, or_true, true_or, or_false,
                Bool.false_eq_true, ↓reduceIte, *] at hin
              sym => fsteps; ftactic =>
                refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                by_cases hl : lctx = 0#64
                · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInc lkIncSpec_mono hinc
                      fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hk4⟩ => ?_
                    sym => fsteps; ftactic => framecalc

/-! ## 3. All `4` Compiled `KernelV3Opaque.lk_sf_v3o_ad_*` Adapter WPs -/

/-- Exact CPS contract for `KernelV3Opaque.lk_sf_v3o_ad_is_prop`:
on OOM (`tc = 0`) writes `15#32` and returns `2#32`; otherwise calls `S_op`, maps `tc->diag.err`,
writes `(if r = 2#32 ∧ e0 = 0#32 then 13#32 else e0)`, frees `tc`, and returns `r`. -/
@[expose] def lkSfV3oAdIsPropSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64] [i32]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i32, i64, i64] [i32] :=
  fun (ctx, env, safety, ty, outErr, ()) m Q _ =>
    lkCps S_alloc (ctx, env, 0#64, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (2#32, ()) m2)
      else lkCps S_op (tc, ty, ()) (fun (r, ()) m2 =>
        ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
          let e0 := lkSfTcErrToAdErr te
          sfWriteOptU32 outErr (if r = 2#32 ∧ e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
            lkCps S_free (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m1) m

private theorem sfWriteOptU32_mono_v3 {p : BitVec 64} {v : BitVec 32} {m : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : sfWriteOptU32 p v m P1) (hi : ∀ m', P1 m' → P2 m') :
    sfWriteOptU32 p v m P2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h ⊢; exact hi _ h
  · rw [ite_eq_right hp] at h ⊢
    rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

/-- Monotonicity of `lkSfV3oAdIsPropSpec`. -/
theorem lkSfV3oAdIsPropSpec_mono {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64] [i32]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free) :
    SpecMono (lkSfV3oAdIsPropSpec S_alloc S_op S_free) := by
  rintro ⟨ctx, env, safety, ty, outErr, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV3oAdIsPropSpec] at h ⊢
  refine hAlM _ _ _ _ _ _ h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1 ⊢
    exact sfWriteOptU32_mono_v3 h1 fun m2 h2 => himp _ _ h2
  · rw [ite_eq_right htc] at h1 ⊢
    refine hOpM _ _ _ _ _ _ h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ =>
      ⟨te, R, hm2, sfWriteOptU32_mono_v3 h3 fun m3 h4 =>
        hFrM _ _ _ _ _ _ h4 fun () m4 h5 => himp _ _ h5⟩

/-- Exact CPS contract for `KernelV3Opaque.lk_sf_v3o_ad_is_def_eq`:
on OOM (`tc = 0`) writes `15#32` and returns `2#32`; otherwise calls `S_op`, maps `tc->diag.err`,
writes `(if r = 2#32 ∧ e0 = 0#32 then 13#32 else e0)`, frees `tc`, and returns `r`. -/
@[expose] def lkSfV3oAdIsDefEqSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64, i64] [i32]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i32, i64, i64, i64] [i32] :=
  fun (ctx, env, safety, t, s, outErr, ()) m Q _ =>
    lkCps S_alloc (ctx, env, 0#64, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (2#32, ()) m2)
      else lkCps S_op (tc, t, s, ()) (fun (r, ()) m2 =>
        ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
          let e0 := lkSfTcErrToAdErr te
          sfWriteOptU32 outErr (if r = 2#32 ∧ e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
            lkCps S_free (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m1) m

/-- Monotonicity of `lkSfV3oAdIsDefEqSpec`. -/
theorem lkSfV3oAdIsDefEqSpec_mono {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i32]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free) :
    SpecMono (lkSfV3oAdIsDefEqSpec S_alloc S_op S_free) := by
  rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV3oAdIsDefEqSpec] at h ⊢
  refine hAlM _ _ _ _ _ _ h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1 ⊢
    exact sfWriteOptU32_mono_v3 h1 fun m2 h2 => himp _ _ h2
  · rw [ite_eq_right htc] at h1 ⊢
    refine hOpM _ _ _ _ _ _ h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ =>
      ⟨te, R, hm2, sfWriteOptU32_mono_v3 h3 fun m3 h4 =>
        hFrM _ _ _ _ _ _ h4 fun () m4 h5 => himp _ _ h5⟩

/-- Complete FrameCalc WP for compiled `KernelV3Opaque.lk_sf_v3o_ad_check` (`MR 151`). -/
theorem lk_sf_v3o_ad_check_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v3o_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_check" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 13#32 xs m Q X →
      Func.wp Γ lk_sf_v3o_ad_check.body xs m Q X := by
  dsimp [lk_sf_v3o_ad_check]; rintro ⟨ctx, env, safety, e, lps, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3o_ad_check_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Complete FrameCalc WP for compiled `KernelV3Opaque.lk_sf_v3o_ad_ensure_sort` (`MR 151`). -/
theorem lk_sf_v3o_ad_ensure_sort_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v3o_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_sort" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 7#32 xs m Q X →
      Func.wp Γ lk_sf_v3o_ad_ensure_sort.body xs m Q X := by
  dsimp [lk_sf_v3o_ad_ensure_sort]; rintro ⟨ctx, env, safety, se, oe, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3o_ad_ensure_sort_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Complete FrameCalc WP for compiled `KernelV3Opaque.lk_sf_v3o_ad_is_prop` (`MR 151`). -/
theorem lk_sf_v3o_ad_is_prop_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v3o_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_prop" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfV3oAdIsPropSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v3o_ad_is_prop.body xs m Q X := by
  dsimp [lk_sf_v3o_ad_is_prop]; rintro ⟨ctx, env, safety, ty, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3o_ad_is_prop_body; dsimp only [lkSfV3oAdIsPropSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 2#32 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr2 : r = 2#32
        · subst hr2
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr2, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Complete FrameCalc WP for compiled `KernelV3Opaque.lk_sf_v3o_ad_is_def_eq` (`MR 151`). -/
theorem lk_sf_v3o_ad_is_def_eq_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v3o_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_def_eq" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfV3oAdIsDefEqSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v3o_ad_is_def_eq.body xs m Q X := by
  dsimp [lk_sf_v3o_ad_is_def_eq]; rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3o_ad_is_def_eq_body; dsimp only [lkSfV3oAdIsDefEqSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 2#32 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr2 : r = 2#32
        · subst hr2
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr2, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-! ## 4. All `5` Compiled `SimpleInductV3.lk_v2_ind_tc_*` Budgeted Adapter WPs -/

/-- Exact CPS contract for Stage-3 inductive expr-returning TC wrappers (`SimpleInductV3`)
routing `&st->tc_ctx` through `lk_sf_v3_alloc_tc_budget`. -/
@[expose] def v3IndTcExprWrapSpec (Γc : Env) {as : List Ty} (tcFn : Sym)
    (mkArgs : BitVec 64 → Tup Val as) (errFallback : BitVec 32)
    (st : BitVec 64) (Q : Post [i64]) (m : Mem 64) : Prop :=
  v2Wr32 (st + 164#64) 0#32 (fun m0 =>
    v2Rd64 (st + 16#64) (fun env =>
      v2Call1 Γc "lk_sf_v3_alloc_tc_budget" [i64, i64, i64, i32] i64
        (st + 4912#64, env, st + 168#64, 1#32, ()) (fun tc m1 =>
          if tc = 0#64 then v2Wr32 (st + 164#64) 15#32 (Q (0#64, ())) m1
          else v2Call1 Γc tcFn as i64 (mkArgs tc) (fun r m2 =>
            v2Rd32 (tc + 72#64) (fun te =>
              v2Call0 Γc "lk_sf_v2_free_tc" [i64] (tc, ())
                (v2IndTcExprTail Γc st r te errFallback Q)) m2) m1)) m0) m

/-- CPS spec for `SimpleInductV3.lk_v2_ind_tc_whnf(st, e)`. -/
@[expose] def v3IndTcWhnfSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    v3IndTcExprWrapSpec Γc (as := [i64, i64]) "lk_tc_whnf" (fun tc => (tc, e, ())) 13#32 st Q m

/-- CPS spec for `SimpleInductV3.lk_v2_ind_tc_infer(st, e)`. -/
@[expose] def v3IndTcInferSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    v3IndTcExprWrapSpec Γc (as := [i64, i64]) "lk_tc_infer" (fun tc => (tc, e, ())) 13#32 st Q m

/-- CPS spec for `SimpleInductV3.lk_v2_ind_tc_check(st, e, lparams)`. -/
@[expose] def v3IndTcCheckSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (st, e, lp, ()) m Q _ =>
    v3IndTcExprWrapSpec Γc (as := [i64, i64, i64]) "lk_tc_check" (fun tc => (tc, e, lp, ()))
      13#32 st Q m

/-- CPS spec for `SimpleInductV3.lk_v2_ind_tc_ensure_sort(st, e)`. -/
@[expose] def v3IndTcEnsureSortSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    v3IndTcExprWrapSpec Γc (as := [i64, i64, i64]) "lk_tc_ensure_sort" (fun tc => (tc, e, e, ()))
      7#32 st Q m

/-- CPS spec for `SimpleInductV3.lk_v2_ind_tc_is_def_eq(st, t, s)`. -/
@[expose] def v3IndTcIsDefEqSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (st, t, s, ()) m Q _ =>
    v2Wr32 (st + 164#64) 0#32 (fun m0 =>
      v2Rd64 (st + 16#64) (fun env =>
        v2Call1 Γc "lk_sf_v3_alloc_tc_budget" [i64, i64, i64, i32] i64
          (st + 4912#64, env, st + 168#64, 1#32, ()) (fun tc m1 =>
            if tc = 0#64 then v2Wr32 (st + 164#64) 15#32 (Q (0#32, ())) m1
            else v2Call1 Γc "lk_tc_is_def_eq" [i64, i64, i64] i32 (tc, t, s, ()) (fun r m2 =>
              v2Rd32 (tc + 72#64) (fun te =>
                v2Call0 Γc "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                  if r = 2#32 ∨ te ≠ 0#32 then
                    if te ≠ 0#32 then
                      v2Call1 Γc "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
                        (fun ae m4 => v2Wr32 (st + 164#64) ae (Q (0#32, ())) m4) m3
                    else v2Wr32 (st + 164#64) 13#32 (Q (0#32, ())) m3
                  else Q (if r = 1#32 then 1#32 else 0#32, ()) m3)) m2) m1)) m0) m

private theorem wp_v3IndTcExprTail {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st r : BitVec 64} {te errFallback : BitVec 32} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (htail : v2IndTcExprTail Γc st r te errFallback Q m3) :
    wp Γ Q X
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p2 =>
            v2Add (.var st) (.imm 164#64) fun p3 => .store (.var p2.1) (.var p3.1)
              (.ret (.imm 0#64, ()))) Blocks.nil)
          fun Js2 => v2Cmp .ne (.var te) (.imm 0#32)
            (.call (as := [i32]) (bs := [i32]) "lk_sf_v2_tc_err_to_ad_err" (.var te, ())
              fun p3 => .jump Js2.1 (.var p3.1, ()))
            (.jump Js2.1 (.imm errFallback, ()))) Blocks.nil)
        fun Js1 => v2Cmp .ne (.var r) (.imm 0#64)
          (.load i64 (.var st) fun rt =>
            .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var r, ()) fun _ =>
              .jump Js1.1 ())
          (.jump Js1.1 ())) Blocks.nil)
      fun Js0 => v2Cmp .eq (.var r) (.imm 0#64) (.jump Js0.1 ())
        (v2Cmp .ne (.var te) (.imm 0#32) (.jump Js0.1 ()) (.ret (.var r, ())))) m3 := by
  dsimp only [v2IndTcExprTail] at htail
  refine wp_join_group (ts := []) (fun _ m' => m' = m3 ∧ (r = 0#64 ∨ te ≠ 0#32)) ?_ ?_
  · rintro _ ⟨⟩ _ ⟨rfl, hyes⟩
    rw [ite_eq_left hyes] at htail
    refine wp_join_group (ts := []) (fun _ m1 =>
      if te ≠ 0#32 then
        v2Call1 Γc "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
          (fun ae m2 => v2Wr32 (st + 164#64) ae (Q (0#64, ())) m2) m1
      else v2Wr32 (st + 164#64) errFallback (Q (0#64, ())) m1) ?_ ?_
    · rintro _ ⟨⟩ m1 h1
      refine wp_join_group (ts := [i32])
        (fun ae m2 => v2Wr32 (st + 164#64) ae.1 (Q (0#64, ())) m2) ?_ ?_
      · rintro _ ⟨ae, ⟨⟩⟩ m2 h2
        exact wp_v2Wr32_off h2 fun _ hq => hq
      · intro _ hJ2
        exact wp_v2Ne32 (fun hte => by
            have hte' : te ≠ 0#32 := hte; rw [ite_eq_left hte'] at h1
            exact wp_v2Call1 hsub h1 fun ae m2 h2 => hJ2 (ae, ()) m2 h2)
          (fun hte0 => by
            have hte0' : te = 0#32 := hte0
            rw [ite_eq_right (Classical.not_not.mpr hte0')] at h1
            exact hJ2 (errFallback, ()) m1 h1)
    · intro _ hJ1
      exact wp_v2Ne64 (fun hrn => by
          have hrn' : r ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at htail
          exact wp_v2Rd64 htail fun rt hrt =>
            wp_v2Call hsub hrt fun _ m1 h1 => hJ1 () m1 h1)
        (fun hr0 => by
          have hr0' : r = 0#64 := hr0; rw [ite_eq_left hr0'] at htail
          exact hJ1 () _ htail)
  · intro _ hJ0
    exact wp_v2Eq64 (fun hr0 => by
        have hr0' : r = 0#64 := hr0; exact hJ0 () m3 ⟨rfl, Or.inl hr0'⟩)
      (fun hrn => wp_v2Ne32 (fun hte => by
          have hte' : te ≠ 0#32 := hte; exact hJ0 () m3 ⟨rfl, Or.inr hte'⟩)
        (fun hte0 => by
          have hrn' : r ≠ 0#64 := hrn; have hte0' : te = 0#32 := hte0
          rw [ite_eq_right (by rintro (h | h); exact hrn' h; exact h hte0')] at htail
          exact htail))

/-- Compiled FrameCalc WP for `SimpleInductV3.lk_v2_ind_tc_whnf` routing through
`lk_sf_v3_alloc_tc_budget` (zero-grind direct stepper). -/
theorem lk_v3_ind_tc_whnf_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v3IndTcWhnfSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_whnf.body xs m Q X := by
  dsimp [SimpleInductV3.lk_v2_ind_tc_whnf]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp SimpleInductV3.lk_v2_ind_tc_whnf_body
  dsimp only [v3IndTcWhnfSpec, v3IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v3IndTcExprTail hsub htail)

/-- Compiled FrameCalc WP for `SimpleInductV3.lk_v2_ind_tc_infer` routing through
`lk_sf_v3_alloc_tc_budget` (zero-grind direct stepper). -/
theorem lk_v3_ind_tc_infer_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v3IndTcInferSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_infer.body xs m Q X := by
  dsimp [SimpleInductV3.lk_v2_ind_tc_infer]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp SimpleInductV3.lk_v2_ind_tc_infer_body
  dsimp only [v3IndTcInferSpec, v3IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v3IndTcExprTail hsub htail)

/-- Compiled FrameCalc WP for `SimpleInductV3.lk_v2_ind_tc_check` routing through
`lk_sf_v3_alloc_tc_budget` (zero-grind direct stepper). -/
theorem lk_v3_ind_tc_check_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v3IndTcCheckSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_check.body xs m Q X := by
  dsimp [SimpleInductV3.lk_v2_ind_tc_check]; rintro ⟨st, e, lp, ⟨⟩⟩ m Q X h
  unfold Func.wp SimpleInductV3.lk_v2_ind_tc_check_body
  dsimp only [v3IndTcCheckSpec, v3IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v3IndTcExprTail hsub htail)

/-- Compiled FrameCalc WP for `SimpleInductV3.lk_v2_ind_tc_ensure_sort` routing through
`lk_sf_v3_alloc_tc_budget` (zero-grind direct stepper). -/
theorem lk_v3_ind_tc_ensure_sort_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v3IndTcEnsureSortSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_ensure_sort.body xs m Q X := by
  dsimp [SimpleInductV3.lk_v2_ind_tc_ensure_sort]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp SimpleInductV3.lk_v2_ind_tc_ensure_sort_body
  dsimp only [v3IndTcEnsureSortSpec, v3IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v3IndTcExprTail hsub htail)

/-- Compiled FrameCalc WP for `SimpleInductV3.lk_v2_ind_tc_is_def_eq` routing through
`lk_sf_v3_alloc_tc_budget` (zero-grind direct stepper). -/
theorem lk_v3_ind_tc_is_def_eq_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v3IndTcIsDefEqSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_is_def_eq.body xs m Q X := by
  dsimp [SimpleInductV3.lk_v2_ind_tc_is_def_eq]; rintro ⟨st, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp SimpleInductV3.lk_v2_ind_tc_is_def_eq_body
  dsimp only [v3IndTcIsDefEqSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail =>
              wp_join_group (ts := []) (fun _ m' => m' = m3 ∧ (r = 2#32 ∨ te ≠ 0#32))
                (by
                  rintro _ ⟨⟩ _ ⟨rfl, hyes⟩
                  rw [ite_eq_left hyes] at htail
                  exact wp_join_group (ts := [i32])
                    (fun ae m4 => v2Wr32 (st + 164#64) ae.1 (Q (0#32, ())) m4)
                    (by rintro _ ⟨ae, ⟨⟩⟩ m4 h4'; exact wp_v2Wr32_off h4' fun _ hq => hq)
                    (fun _ hJ => wp_v2Ne32 (fun hte => by
                        have hte' : te ≠ 0#32 := hte; rw [ite_eq_left hte'] at htail
                        exact wp_v2Call1 hsub htail fun ae m4 h4' => hJ (ae, ()) m4 h4')
                      (fun hte0 => by
                        have hte0' : te = 0#32 := hte0
                        rw [ite_eq_right (Classical.not_not.mpr hte0')] at htail
                        exact hJ (13#32, ()) _ htail)))
                (fun _ hJ0 => wp_v2Eq32 (fun hr2 => by
                      have hr2' : r = 2#32 := hr2; exact hJ0 () m3 ⟨rfl, Or.inl hr2'⟩)
                  (fun hrn => wp_v2Ne32 (fun hte => by
                        have hte' : te ≠ 0#32 := hte; exact hJ0 () m3 ⟨rfl, Or.inr hte'⟩)
                    (fun hte0 => by
                        have hrn' : r ≠ 2#32 := hrn; have hte0' : te = 0#32 := hte0
                        rw [ite_eq_right (by rintro (h | h); exact hrn' h; exact h hte0')] at htail
                        exact wp_join_group (ts := [i32])
                          (fun v m' => v.1 = (if r = 1#32 then 1#32 else 0#32) ∧ m' = m3)
                          (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact htail)
                          (fun _ hJ => wp_v2Eq32 (fun h1 => by
                                have h1' : r = 1#32 := h1
                                exact hJ (1#32, ()) m3 ⟨by simp [h1'], rfl⟩)
                            (fun hn => by
                                have hn' : r ≠ 1#32 := hn
                                exact hJ (0#32, ()) m3 ⟨by simp [hn'], rfl⟩))))))

#assert_std3 lkSfV3oClampMrd
#assert_std3 lkSfV3oClampFuel
#assert_std3 lkSfV3IndClampMrd
#assert_std3 lkSfV3IndClampFuel
#assert_std3 lkSfV3oClampMrd_bounds
#assert_std3 lkSfV3oClampFuel_bounds
#assert_std3 lkSfV3oClampMrd_in_range
#assert_std3 lkSfV3oClampFuel_in_range
#assert_std3 lkSfV3IndClampMrd_bounds
#assert_std3 lkSfV3IndClampFuel_bounds
#assert_std3 lkSfV3IndClampMrd_in_range
#assert_std3 lkSfV3IndClampFuel_in_range
#assert_std3 lkSfV3AllocTcSpec
#assert_std3 lkSfV3AllocTcSpec_mono
#assert_std3 lk_sf_v3o_alloc_tc_wp
#assert_std3 lk_sf_v3_alloc_tc_budget_wp
#assert_std3 lkSfV3oAdIsPropSpec
#assert_std3 lkSfV3oAdIsPropSpec_mono
#assert_std3 lkSfV3oAdIsDefEqSpec
#assert_std3 lkSfV3oAdIsDefEqSpec_mono
#assert_std3 lk_sf_v3o_ad_check_wp
#assert_std3 lk_sf_v3o_ad_ensure_sort_wp
#assert_std3 lk_sf_v3o_ad_is_prop_wp
#assert_std3 lk_sf_v3o_ad_is_def_eq_wp
#assert_std3 v3IndTcExprWrapSpec
#assert_std3 v3IndTcWhnfSpec
#assert_std3 v3IndTcInferSpec
#assert_std3 v3IndTcCheckSpec
#assert_std3 v3IndTcEnsureSortSpec
#assert_std3 v3IndTcIsDefEqSpec
#assert_std3 lk_v3_ind_tc_whnf_wp
#assert_std3 lk_v3_ind_tc_infer_wp
#assert_std3 lk_v3_ind_tc_check_wp
#assert_std3 lk_v3_ind_tc_ensure_sort_wp
#assert_std3 lk_v3_ind_tc_is_def_eq_wp

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget
