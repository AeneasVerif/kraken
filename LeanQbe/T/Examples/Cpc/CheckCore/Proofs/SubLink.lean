/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubFns
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs3
public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofs
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProofs
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
public import LeanQbe.T.Examples.GrindCheckers.AC.Proofs3
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64CheckProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.Proc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Sub-Checker Closed-Module Linker (`Cpc.CheckCore.Proofs.SubLink`)

Generalized `lift_closed_module` linking all **10 already-verified sub-checker engines** (`210`
deduplicated verified C0 functions across `LcnfC0BigNum` 10, `lratBytesModule` 8, `cc_module` 14,
`lfkCore` 10, `ordC0_module` 4, `bvpoly_module` 16, `ac_module` 15, `liaFast+liaBn` 26,
`crpMon+crpBv64Core+crpIntCore` 44, and `bbCoreModule` 63) into a single acyclic, zero-extern
function table `sharedSubCheckerFns` and unified environment `sharedSubEnv` with **ZERO re-proofs**
(`<= std3`).

Shared `Cpc.CheckCore` dispatchers (`0x0081..0x0088`) extract any sub-checker contract in `O(1)` via
`AgreesSharedSubs Γ`:
- `has_ac_check_mode0`, `has_ac_check_bytes` (`0x0081` `StepOp.subAc`)
- `has_cc_solve_bytes` (`0x0082` `StepOp.subCc`)
- `has_lb_parse_dimacs_header`, `has_lrat_check_bytes` (`0x0083` `StepOp.subLrat`)
- `has_lfk_check_bytes`, `has_order_check_unsat_bytes` (`0x0084` `StepOp.subLfk` `flags = 0/1`)
- `has_bvpoly_width_mask`, `has_bvpoly_poly_end`, `has_bvpoly_mul_acc`, `has_bvpoly_sort`,
  `has_bvpoly_check_zero`, `has_bvpoly_check_bytes` (`0x0085` `StepOp.subBvp`)
- `has_crp_bv64_check`, `has_crp_int_check` (`0x0086` `StepOp.subCrp` `flags = 0/1`)
- `has_lia_check_bytes` (`0x0087` `StepOp.subLia` `flags = 1` `Cutsat`)
- `has_bv_validate`, `has_bv_init_workspace`, `has_bv_eval_program`, `has_bv_coi_mark`,
  `has_bv_dimacs_write` (`0x0088` `StepOp.subArt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src

@[expose] public section

export LeanQbe.T.Examples.Cpc.CheckCore.Src (sharedSubCheckerFns sharedSubCheckersMod)

/-- Unified contract environment for all `210` verified functions in `sharedSubCheckerFns`. -/
def sharedSubEnv : Env :=
  Env.override (lratBytesFns.map Fn.name) (Env.ofTable LratBytes.Spec.Prog.specs) <|
  Env.override (cc_fns.map Fn.name) ccEnv <|
  Env.override (lfkCore_fns.map Fn.name) lfkEnv <|
  Env.override (ordC0_fns.map Fn.name) orderEnv <|
  Env.override (bvpoly_fns.map Fn.name) bvPolyEnv <|
  Env.override (ac_fns.map Fn.name) acEnv <|
  Env.override (liaFns.map Fn.name) liaEnv <|
  Env.override (crpBv64Core_fns.map Fn.name) crpBv64Env <|
  Env.override (bbCoreFns.map Fn.name) bitblastEnv <|
  crpIntEnv

/-- Agreement predicate stating that `Γbig` agrees with `sharedSubEnv` on every function in
`sharedSubCheckerFns`. -/
def AgreesSharedSubs (Γbig : Env) : Prop :=
  ∀ fn ∈ sharedSubCheckerFns, ∀ xs m Q X,
    Γbig fn.name fn.as fn.rs xs m Q X ↔ sharedSubEnv fn.name fn.as fn.rs xs m Q X

end -- @[expose] public section

public theorem sharedSubCheckerFns_len : sharedSubCheckerFns.length = 210 := by
  t_kernel_rfl

public theorem sharedSubCheckersMod_checkAcyclic :
    sharedSubCheckersMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem sharedSubCheckerFns_nodup :
    (sharedSubCheckerFns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic sharedSubCheckersMod_checkAcyclic

private theorem list_split_of_mem {α : Type _} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨[], ys, rfl⟩
    · rcases list_split_of_mem htail with ⟨pre, post, hsplit⟩
      exact ⟨y :: pre, post, by simp [hsplit]⟩

/-- Generic closed-module lifter (`<= std3`): if `M` is closed (`M.externs = []`) and verified
under `Γsub`, and `Γbig` agrees with `Γsub` on every `fn ∈ M.fns`, then every `fn ∈ M.fns` is
well-formed and satisfies `Func.wp Γbig` with **ZERO re-proofs**. -/
theorem lift_closed_module {Γsub Γbig : Env} {M : Module}
    (hM : ModuleOk Γsub M) (hext : M.externs = [])
    (hagree : ∀ fn ∈ M.fns, ∀ xs m Q X,
      Γbig fn.name fn.as fn.rs xs m Q X ↔ Γsub fn.name fn.as fn.rs xs m Q X) :
    (∀ fn ∈ M.fns, fn.Wf) ∧
    (∀ fn ∈ M.fns, ∀ xs m Q X,
      Γbig fn.name fn.as fn.rs xs m Q X → Func.wp Γbig fn.body xs m Q X) := by
  constructor
  · intro fn hfn
    rcases list_split_of_mem hfn with ⟨pre, post, hsplit⟩
    exact (hM.fnsOk pre fn post hsplit).1
  · intro fn hfn xs m Q X hspec
    rcases list_split_of_mem hfn with ⟨pre, post, hsplit⟩
    have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
    have hwpR := hM.wp_restrict hsplit ((hagree fn hfn xs m Q X).mp hspec)
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls (fun f as bs hmem xs' m' Q' X' hrest => ?_) m hwpR
    rw [hext, List.map_nil, List.append_nil] at hmem
    rcases List.mem_map.mp hmem with ⟨g, hgPre, hsig⟩
    have hgMem : g ∈ M.fns := hsplit ▸ List.mem_append_left _ hgPre
    cases hsig
    exact (hagree g hgMem xs' m' Q' X').mpr hrest.2

/-- Closed `ModuleOk` for `bbCoreModule` (`63` Bitblast core functions, `externs = []`), derived
directly from `bitblast_moduleOk` with **ZERO re-proofs** (`<= std3`). -/
public theorem bbCoreModule_ok : ModuleOk bitblastEnv bbCoreModule := by
  refine Module.moduleOk_of_checkAcyclic bbCoreModule_checkAcyclic bbCoreModule_wf ?_
  intro fn hfn xs m Q X hspec
  rcases list_split_of_mem hfn with ⟨pre, post, hsplit⟩
  have hbig : Bitblast.Src.Full.bitblastModule.fns =
      pre ++ fn :: (post ++ [Split.bvSolveBytesFn]) := by
    rw [Bitblast.Src.Full.bitblastModule_fns, bitblastFns_split]
    change bbCoreModule.fns ++ [Split.bvSolveBytesFn] = _
    rw [hsplit]
    simp [List.append_assoc]
  exact (bitblast_moduleOk.fnsOk pre fn (post ++ [Split.bvSolveBytesFn]) hbig).2.2 xs m Q X hspec

/-! ## 1. Pairwise Disjointness & Per-Engine `sharedSubEnv` Projections -/

private theorem not_mem_of_contains_false {xs : List Sym} {s : Sym}
    (h : (!xs.contains s) = true) : s ∉ xs := by
  intro hm
  have hc : xs.contains s = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h

private abbrev pfx1 : List Sym := lratBytesFns.map Fn.name
private abbrev pfx2 : List Sym := pfx1 ++ cc_fns.map Fn.name
private abbrev pfx3 : List Sym := pfx2 ++ lfkCore_fns.map Fn.name
private abbrev pfx4 : List Sym := pfx3 ++ ordC0_fns.map Fn.name
private abbrev pfx5 : List Sym := pfx4 ++ bvpoly_fns.map Fn.name
private abbrev pfx6 : List Sym := pfx5 ++ ac_fns.map Fn.name
private abbrev pfx7 : List Sym := pfx6 ++ liaFns.map Fn.name
private abbrev pfx8 : List Sym := pfx7 ++ crpBv64Core_fns.map Fn.name
private abbrev pfx9 : List Sym := pfx8 ++ bbCoreFns.map Fn.name

private theorem disj_cc_pfx1 :
    (cc_fns.map Fn.name).all (fun s => !pfx1.contains s) = true := by decide
private theorem disj_lfkCore_pfx2 :
    (lfkCore_fns.map Fn.name).all (fun s => !pfx2.contains s) = true := by decide
private theorem disj_ord_pfx3 :
    (ordC0_fns.map Fn.name).all (fun s => !pfx3.contains s) = true := by decide
private theorem disj_bvp_pfx4 :
    (bvpoly_fns.map Fn.name).all (fun s => !pfx4.contains s) = true := by decide
private theorem disj_ac_pfx5 :
    (ac_fns.map Fn.name).all (fun s => !pfx5.contains s) = true := by decide
private theorem disj_lia_pfx6 :
    (liaFns.map Fn.name).all (fun s => !pfx6.contains s) = true := by decide
private theorem disj_crpBv64Core_pfx7 :
    (crpBv64Core_fns.map Fn.name).all (fun s => !pfx7.contains s) = true := by decide
private theorem disj_bbCore_pfx8 :
    (bbCoreFns.map Fn.name).all (fun s => !pfx8.contains s) = true := by decide
private theorem disj_crpMon_pfx9 :
    (crpMon_fns.map Fn.name).all (fun s => !pfx9.contains s) = true := by decide
private theorem disj_crpIntCore_pfx9 :
    (crpIntCore_fns.map Fn.name).all (fun s => !pfx9.contains s) = true := by decide

private theorem not_mem_append_left {α : Type _} {s : α} {a b : List α}
    (h : s ∉ a ++ b) : s ∉ a := fun ha => h (List.mem_append_left _ ha)

private theorem not_mem_append_right {α : Type _} {s : α} {a b : List α}
    (h : s ∉ a ++ b) : s ∉ b := fun hb => h (List.mem_append_right _ hb)

theorem sharedSubEnv_lrat (fn : Fn) (h : fn ∈ lratBytesFns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔
      Env.ofTable LratBytes.Spec.Prog.specs fn.name fn.as fn.rs xs m Q X := by
  unfold sharedSubEnv
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_cc (fn : Fn) (h : fn ∈ cc_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ ccEnv fn.name fn.as fn.rs xs m Q X := by
  have hnm := not_mem_of_contains_false
    (List.all_eq_true.mp disj_cc_pfx1 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  unfold sharedSubEnv
  rw [Env.override_neg hnm]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_lfkCore (fn : Fn) (h : fn ∈ lfkCore_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ lfkEnv fn.name fn.as fn.rs xs m Q X := by
  have h2 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_lfkCore_pfx2 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_ord (fn : Fn) (h : fn ∈ ordC0_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ orderEnv fn.name fn.as fn.rs xs m Q X := by
  have h3 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_ord_pfx3 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_bvp (fn : Fn) (h : fn ∈ bvpoly_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ bvPolyEnv fn.name fn.as fn.rs xs m Q X := by
  have h4 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_bvp_pfx4 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  have h3 := not_mem_append_left h4
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3),
      Env.override_neg (not_mem_append_right h4)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_ac (fn : Fn) (h : fn ∈ ac_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ acEnv fn.name fn.as fn.rs xs m Q X := by
  have h5 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_ac_pfx5 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  have h4 := not_mem_append_left h5
  have h3 := not_mem_append_left h4
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3),
      Env.override_neg (not_mem_append_right h4),
      Env.override_neg (not_mem_append_right h5)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_lia (fn : Fn) (h : fn ∈ liaFns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ liaEnv fn.name fn.as fn.rs xs m Q X := by
  have h6 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_lia_pfx6 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  have h5 := not_mem_append_left h6
  have h4 := not_mem_append_left h5
  have h3 := not_mem_append_left h4
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3),
      Env.override_neg (not_mem_append_right h4),
      Env.override_neg (not_mem_append_right h5),
      Env.override_neg (not_mem_append_right h6)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

private theorem peel_pfx9 {s : Sym} (h9 : s ∉ pfx9) (as rs xs m Q X) :
    sharedSubEnv s as rs xs m Q X ↔ crpIntEnv s as rs xs m Q X := by
  have h8 := not_mem_append_left h9
  have h7 := not_mem_append_left h8
  have h6 := not_mem_append_left h7
  have h5 := not_mem_append_left h6
  have h4 := not_mem_append_left h5
  have h3 := not_mem_append_left h4
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3),
      Env.override_neg (not_mem_append_right h4),
      Env.override_neg (not_mem_append_right h5),
      Env.override_neg (not_mem_append_right h6),
      Env.override_neg (not_mem_append_right h7),
      Env.override_neg (not_mem_append_right h8),
      Env.override_neg (not_mem_append_right h9)]

theorem sharedSubEnv_bb (fn : Fn) (h : fn ∈ bbCoreFns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ bitblastEnv fn.name fn.as fn.rs xs m Q X := by
  have h8 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_bbCore_pfx8 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  have h7 := not_mem_append_left h8
  have h6 := not_mem_append_left h7
  have h5 := not_mem_append_left h6
  have h4 := not_mem_append_left h5
  have h3 := not_mem_append_left h4
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3),
      Env.override_neg (not_mem_append_right h4),
      Env.override_neg (not_mem_append_right h5),
      Env.override_neg (not_mem_append_right h6),
      Env.override_neg (not_mem_append_right h7),
      Env.override_neg (not_mem_append_right h8)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_crpBv64Core (fn : Fn) (h : fn ∈ crpBv64Core_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ crpBv64Env fn.name fn.as fn.rs xs m Q X := by
  have h7 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_crpBv64Core_pfx7 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  have h6 := not_mem_append_left h7
  have h5 := not_mem_append_left h6
  have h4 := not_mem_append_left h5
  have h3 := not_mem_append_left h4
  have h2 := not_mem_append_left h3
  unfold sharedSubEnv
  rw [Env.override_neg (not_mem_append_left h2),
      Env.override_neg (not_mem_append_right h2),
      Env.override_neg (not_mem_append_right h3),
      Env.override_neg (not_mem_append_right h4),
      Env.override_neg (not_mem_append_right h5),
      Env.override_neg (not_mem_append_right h6),
      Env.override_neg (not_mem_append_right h7)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem sharedSubEnv_crpMon_int (fn : Fn) (h : fn ∈ crpMon_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ crpIntEnv fn.name fn.as fn.rs xs m Q X := by
  have h9 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_crpMon_pfx9 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  exact peel_pfx9 h9 fn.as fn.rs xs m Q X

theorem sharedSubEnv_crpIntCore (fn : Fn) (h : fn ∈ crpIntCore_fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ crpIntEnv fn.name fn.as fn.rs xs m Q X := by
  have h9 := not_mem_of_contains_false
    (List.all_eq_true.mp disj_crpIntCore_pfx9 fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩))
  exact peel_pfx9 h9 fn.as fn.rs xs m Q X

theorem sharedSubEnv_lfk (fn : Fn) (h : fn ∈ lfkFns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ lfkEnv fn.name fn.as fn.rs xs m Q X := by
  simp only [lfkFns, List.mem_append] at h
  rcases h with hbn | hcore
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbn
    rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sharedSubEnv_lia _ (by simp [liaFns, liaBnPrims]) xs m Q X
  · exact sharedSubEnv_lfkCore fn hcore xs m Q X

theorem sharedSubEnv_crpBv64 (fn : Fn) (h : fn ∈ crpBv64Fns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ crpBv64Env fn.name fn.as fn.rs xs m Q X := by
  simp only [crpBv64Fns, List.mem_append] at h
  rcases h with hmon | hcore
  · have h1 := sharedSubEnv_crpMon_int fn hmon xs m Q X
    simp only [crpMon_fns, List.mem_cons, List.not_mem_nil, or_false] at hmon
    rcases hmon with rfl | rfl | rfl | rfl | rfl <;> exact h1
  · exact sharedSubEnv_crpBv64Core fn hcore xs m Q X

theorem sharedSubEnv_crpInt (fn : Fn) (h : fn ∈ crpIntFns) (xs m Q X) :
    sharedSubEnv fn.name fn.as fn.rs xs m Q X ↔ crpIntEnv fn.name fn.as fn.rs xs m Q X := by
  simp only [crpIntFns, List.mem_append] at h
  rcases h with (hbn | hmon) | hcore
  · simp only [crpBnLimbFns, List.mem_cons, List.not_mem_nil, or_false] at hbn
    rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sharedSubEnv_lia _ (by simp [liaFns, liaBnPrims]) xs m Q X
  · exact sharedSubEnv_crpMon_int fn hmon xs m Q X
  · exact sharedSubEnv_crpIntCore fn hcore xs m Q X

/-! ## 2. Membership Inclusion Helpers & Master Zero-Reproof Theorem (`<= std3`) -/

private theorem mem_shared_of_lia {fn : Fn} (h : fn ∈ liaFns) : fn ∈ sharedSubCheckerFns := by
  simp only [liaFns, List.mem_append] at h
  simp only [sharedSubCheckerFns, List.mem_append]; left
  rcases h with (h1 | h2) | h3
  · left; left; left; left; left; left; left; left; left; left; left; exact h1
  · left; left; left; left; right; exact h2
  · left; left; left; right; exact h3

private theorem mem_shared_of_lfk {fn : Fn} (h : fn ∈ lfkFns) : fn ∈ sharedSubCheckerFns := by
  simp only [lfkFns, List.mem_append] at h
  rcases h with hbn | hcore
  · refine mem_shared_of_lia ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbn
    rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [liaFns, liaBnPrims]
  · simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; left; left; right; exact hcore

private theorem mem_shared_of_crpBv64 {fn : Fn} (h : fn ∈ crpBv64Fns) :
    fn ∈ sharedSubCheckerFns := by
  simp only [crpBv64Fns, List.mem_append] at h
  simp only [sharedSubCheckerFns, List.mem_append]; left
  rcases h with hmon | hcore
  · left; left; right; exact hmon
  · left; right; exact hcore

private theorem mem_shared_of_crpInt {fn : Fn} (h : fn ∈ crpIntFns) :
    fn ∈ sharedSubCheckerFns := by
  simp only [crpIntFns, List.mem_append] at h
  rcases h with (hbn | hmon) | hcore
  · refine mem_shared_of_lia ?_
    simp only [crpBnLimbFns, List.mem_cons, List.not_mem_nil, or_false] at hbn
    rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [liaFns, liaBnPrims]
  · simp only [sharedSubCheckerFns, List.mem_append]; left; left; left; right; exact hmon
  · simp only [sharedSubCheckerFns, List.mem_append]; left; right; exact hcore

public section

/-- **Master 210-Function Sub-Checker Linking Theorem (`<= std3`, `0` re-proofs):**
Every function in `sharedSubCheckerFns` is well-formed and satisfies `Func.wp Γbig` in any
environment `Γbig` agreeing with `sharedSubEnv`. -/
theorem sharedSubCheckers_ok {Γbig : Env} (hAgree : AgreesSharedSubs Γbig) :
    (∀ fn ∈ sharedSubCheckerFns, fn.Wf) ∧
    (∀ fn ∈ sharedSubCheckerFns, ∀ xs m Q X,
      Γbig fn.name fn.as fn.rs xs m Q X → Func.wp Γbig fn.body xs m Q X) := by
  have hLia := lift_closed_module liaModule_ok rfl (fun fn hf xs m Q X =>
    (hAgree fn (mem_shared_of_lia hf) xs m Q X).trans (sharedSubEnv_lia fn hf xs m Q X))
  have hLrat := lift_closed_module LratBytes.Proofs.Prog.lratBytes_moduleOk rfl
    (fun fn hf xs m Q X =>
      have hm : fn ∈ sharedSubCheckerFns := by
        simp only [sharedSubCheckerFns, List.mem_append]; left
        left; left; left; left; left; left; left; left; left; left; right; exact hf
      (hAgree fn hm xs m Q X).trans (sharedSubEnv_lrat fn hf xs m Q X))
  have hCc := lift_closed_module ccModule_ok rfl (fun fn hf xs m Q X =>
    have hm : fn ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; left
      left; left; left; left; left; left; left; left; left; right; exact hf
    (hAgree fn hm xs m Q X).trans (sharedSubEnv_cc fn hf xs m Q X))
  have hLfk := lift_closed_module lfkModule_ok rfl (fun fn hf xs m Q X =>
    (hAgree fn (mem_shared_of_lfk hf) xs m Q X).trans (sharedSubEnv_lfk fn hf xs m Q X))
  have hOrd := lift_closed_module orderModule_ok rfl (fun fn hf xs m Q X =>
    have hm : fn ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; left
      left; left; left; left; left; left; left; right; exact hf
    (hAgree fn hm xs m Q X).trans (sharedSubEnv_ord fn hf xs m Q X))
  have hBvp := lift_closed_module bvPolyModule_ok rfl (fun fn hf xs m Q X =>
    have hm : fn ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; left
      left; left; left; left; left; left; right; exact hf
    (hAgree fn hm xs m Q X).trans (sharedSubEnv_bvp fn hf xs m Q X))
  have hAc := lift_closed_module acModule_ok rfl (fun fn hf xs m Q X =>
    have hm : fn ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; left
      left; left; left; left; left; right; exact hf
    (hAgree fn hm xs m Q X).trans (sharedSubEnv_ac fn hf xs m Q X))
  have hCrpBv := lift_closed_module crpBv64_moduleOk rfl (fun fn hf xs m Q X =>
    (hAgree fn (mem_shared_of_crpBv64 hf) xs m Q X).trans (sharedSubEnv_crpBv64 fn hf xs m Q X))
  have hCrpInt := lift_closed_module crpInt_moduleOk rfl (fun fn hf xs m Q X =>
    (hAgree fn (mem_shared_of_crpInt hf) xs m Q X).trans (sharedSubEnv_crpInt fn hf xs m Q X))
  have hBb := lift_closed_module bbCoreModule_ok rfl (fun fn hf xs m Q X =>
    have hm : fn ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; right; exact hf
    (hAgree fn hm xs m Q X).trans (sharedSubEnv_bb fn hf xs m Q X))
  constructor
  · intro fn hfn
    simp only [sharedSubCheckerFns, List.mem_append] at hfn
    rcases hfn with
      (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact hLia.1 fn (by simp [liaModule, liaFns, h])
    · exact hLrat.1 fn h
    · exact hCc.1 fn h
    · exact hLfk.1 fn (by simp [lfkModule, lfkFns, h])
    · exact hOrd.1 fn h
    · exact hBvp.1 fn h
    · exact hAc.1 fn h
    · exact hLia.1 fn (by simp [liaModule, liaFns, h])
    · exact hLia.1 fn (by simp [liaModule, liaFns, h])
    · exact hCrpBv.1 fn (by simp [crpBv64Module, crpBv64Fns, h])
    · exact hCrpBv.1 fn (by simp [crpBv64Module, crpBv64Fns, h])
    · exact hCrpInt.1 fn (by simp [crpIntModule, crpIntFns, h])
    · exact hBb.1 fn h
  · intro fn hfn xs m Q X hspec
    simp only [sharedSubCheckerFns, List.mem_append] at hfn
    rcases hfn with
      (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact hLia.2 fn (by simp [liaModule, liaFns, h]) xs m Q X hspec
    · exact hLrat.2 fn h xs m Q X hspec
    · exact hCc.2 fn h xs m Q X hspec
    · exact hLfk.2 fn (by simp [lfkModule, lfkFns, h]) xs m Q X hspec
    · exact hOrd.2 fn h xs m Q X hspec
    · exact hBvp.2 fn h xs m Q X hspec
    · exact hAc.2 fn h xs m Q X hspec
    · exact hLia.2 fn (by simp [liaModule, liaFns, h]) xs m Q X hspec
    · exact hLia.2 fn (by simp [liaModule, liaFns, h]) xs m Q X hspec
    · exact hCrpBv.2 fn (by simp [crpBv64Module, crpBv64Fns, h]) xs m Q X hspec
    · exact hCrpBv.2 fn (by simp [crpBv64Module, crpBv64Fns, h]) xs m Q X hspec
    · exact hCrpInt.2 fn (by simp [crpIntModule, crpIntFns, h]) xs m Q X hspec
    · exact hBb.2 fn h xs m Q X hspec

/-- Closed `ModuleOk` for `sharedSubCheckersMod` itself (`<= std3`). -/
theorem sharedSubCheckersMod_ok : ModuleOk sharedSubEnv sharedSubCheckersMod := by
  have h := sharedSubCheckers_ok (Γbig := sharedSubEnv) (fun _ _ _ _ _ _ => Iff.rfl)
  exact Module.moduleOk_of_checkAcyclic sharedSubCheckersMod_checkAcyclic h.1 h.2

/-! ## 3. O(1) Capability Extractors for `AgreesSharedSubs Γ` -/

private theorem sharedSubs_sat_lrat {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec ∧
    Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec := by
  have hSat : (Env.ofTable LratBytes.Spec.Prog.specs).Sat LratBytes.Spec.Prog.specs :=
    Env.Sat.ofTable_self LratBytes.Spec.Prog.specs_nodup
  constructor
  · intro xs m Q X hs
    let fnHdr : Fn := ⟨"lb_parse_dimacs_header", [i64, i64, i64], [i64], lbParseDimacsHeader⟩
    have hmem : fnHdr ∈ lratBytesFns := by simp [fnHdr, lratBytesFns]
    have hm : fnHdr ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; left
      left; left; left; left; left; left; left; left; left; left; right; exact hmem
    exact (h fnHdr hm xs m Q X).mpr
      ((sharedSubEnv_lrat fnHdr hmem xs m Q X).mpr
        (LratBytes.Spec.Prog.has_lb_parse_dimacs_header hSat xs m Q X hs))
  · intro xs m Q X hs
    let fnLrat : Fn :=
      ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
    have hmem : fnLrat ∈ lratBytesFns := by simp [fnLrat, lratBytesFns]
    have hm : fnLrat ∈ sharedSubCheckerFns := by
      simp only [sharedSubCheckerFns, List.mem_append]; left
      left; left; left; left; left; left; left; left; left; left; right; exact hmem
    exact (h fnLrat hm xs m Q X).mpr
      ((sharedSubEnv_lrat fnLrat hmem xs m Q X).mpr
        (LratBytes.Spec.Prog.has_lrat_check_bytes hSat xs m Q X hs))

theorem has_lb_parse_dimacs_header {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec :=
  (sharedSubs_sat_lrat h).1

theorem has_lrat_check_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec :=
  (sharedSubs_sat_lrat h).2

theorem has_cc_solve_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "cc_solve_bytes" CC.solveBytesSpec := by
  intro xs m Q X hs
  have hmem : cc_solve_bytes ∈ cc_fns := by simp [cc_fns]
  have hm : cc_solve_bytes ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; left; left; left; right; exact hmem
  exact (h cc_solve_bytes hm xs m Q X).mpr
    ((sharedSubEnv_cc cc_solve_bytes hmem xs m Q X).mpr hs)

theorem has_lfk_check_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "lfk_check_bytes" lfkCheckBytesSpec := by
  intro xs m Q X hs
  have hmem : lfk_check_bytes ∈ lfkFns := by simp [lfkFns, lfkCore_fns]
  exact (h lfk_check_bytes (mem_shared_of_lfk hmem) xs m Q X).mpr
    ((sharedSubEnv_lfk lfk_check_bytes hmem xs m Q X).mpr hs)

theorem has_order_check_unsat_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec := by
  intro xs m Q X hs
  have hmem : order_check_unsat_bytes ∈ ordC0_fns := by simp [ordC0_fns]
  have hm : order_check_unsat_bytes ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; left; right; exact hmem
  exact (h order_check_unsat_bytes hm xs m Q X).mpr
    ((sharedSubEnv_ord order_check_unsat_bytes hmem xs m Q X).mpr hs)

theorem has_bvpoly_width_mask {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bvpoly_width_mask" widthMaskSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_width_mask ∈ bvpoly_fns := by simp [bvpoly_fns]
  have hm : bvpoly_width_mask ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; right; exact hmem
  exact (h bvpoly_width_mask hm xs m Q X).mpr
    ((sharedSubEnv_bvp bvpoly_width_mask hmem xs m Q X).mpr hs)

theorem has_bvpoly_poly_end {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bvpoly_poly_end" polyEndSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_poly_end ∈ bvpoly_fns := by simp [bvpoly_fns]
  have hm : bvpoly_poly_end ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; right; exact hmem
  exact (h bvpoly_poly_end hm xs m Q X).mpr
    ((sharedSubEnv_bvp bvpoly_poly_end hmem xs m Q X).mpr hs)

theorem has_bvpoly_mul_acc {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bvpoly_mul_acc" mulAccSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_mul_acc ∈ bvpoly_fns := by simp [bvpoly_fns]
  have hm : bvpoly_mul_acc ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; right; exact hmem
  exact (h bvpoly_mul_acc hm xs m Q X).mpr
    ((sharedSubEnv_bvp bvpoly_mul_acc hmem xs m Q X).mpr hs)

theorem has_bvpoly_sort {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bvpoly_sort" BvPoly.sortSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_sort ∈ bvpoly_fns := by simp [bvpoly_fns]
  have hm : bvpoly_sort ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; right; exact hmem
  exact (h bvpoly_sort hm xs m Q X).mpr
    ((sharedSubEnv_bvp bvpoly_sort hmem xs m Q X).mpr hs)

theorem has_bvpoly_check_zero {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bvpoly_check_zero" checkZeroSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_check_zero ∈ bvpoly_fns := by simp [bvpoly_fns]
  have hm : bvpoly_check_zero ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; right; exact hmem
  exact (h bvpoly_check_zero hm xs m Q X).mpr
    ((sharedSubEnv_bvp bvpoly_check_zero hmem xs m Q X).mpr hs)

theorem has_bvpoly_check_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bvpoly_check_bytes" BvPoly.checkBytesSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_check_bytes ∈ bvpoly_fns := by simp [bvpoly_fns]
  have hm : bvpoly_check_bytes ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; left; right; exact hmem
  exact (h bvpoly_check_bytes hm xs m Q X).mpr
    ((sharedSubEnv_bvp bvpoly_check_bytes hmem xs m Q X).mpr hs)

theorem has_ac_check_mode0 {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "ac_check_mode0" AC.mode0Spec := by
  intro xs m Q X hs
  have hmem : ac_check_mode0 ∈ ac_fns := by simp [ac_fns]
  have hm : ac_check_mode0 ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; right; exact hmem
  exact (h ac_check_mode0 hm xs m Q X).mpr
    ((sharedSubEnv_ac ac_check_mode0 hmem xs m Q X).mpr hs)

theorem has_ac_check_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "ac_check_bytes" AC.checkBytesSpec := by
  intro xs m Q X hs
  have hmem : ac_check_bytes ∈ ac_fns := by simp [ac_fns]
  have hm : ac_check_bytes ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; left
    left; left; left; left; left; right; exact hmem
  exact (h ac_check_bytes hm xs m Q X).mpr
    ((sharedSubEnv_ac ac_check_bytes hmem xs m Q X).mpr hs)

theorem has_lia_check_bytes {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "lia_check_bytes" liaCheckBytesSpec := by
  intro xs m Q X hs
  have hmem : lia_check_bytes ∈ liaFns := by simp [liaFns, liaBn_fns]
  exact (h lia_check_bytes (mem_shared_of_lia hmem) xs m Q X).mpr
    ((sharedSubEnv_lia lia_check_bytes hmem xs m Q X).mpr hs)

theorem has_crp_bv64_check {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "crp_bv64_check" bv64CheckSpec := by
  intro xs m Q X hs
  have hmem : crp_bv64_check ∈ crpBv64Fns := by simp [crpBv64Fns, crpBv64Core_fns]
  exact (h crp_bv64_check (mem_shared_of_crpBv64 hmem) xs m Q X).mpr
    ((sharedSubEnv_crpBv64 crp_bv64_check hmem xs m Q X).mpr hs)

theorem has_crp_int_check {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "crp_int_check" intCheckSpec := by
  intro xs m Q X hs
  have hmem : crp_int_check ∈ crpIntFns := by simp [crpIntFns, crpIntCore_fns]
  exact (h crp_int_check (mem_shared_of_crpInt hmem) xs m Q X).mpr
    ((sharedSubEnv_crpInt crp_int_check hmem xs m Q X).mpr hs)

private theorem mem_bbCoreFns_of_mem_full {fn : Fn} (h : fn ∈ Bitblast.Src.Full.bitblastFns)
    (hne : fn.name ≠ "bv_solve_bytes") : fn ∈ bbCoreFns := by
  rw [bitblastFns_split, List.mem_append, List.mem_singleton] at h
  exact h.resolve_right fun heq => hne (by rw [heq, Split.bvSolveBytesFn_name])

private theorem has_bbCore_fn {Γ : Env} (h : AgreesSharedSubs Γ)
    {as bs : List Ty} {name : Sym} {body : Func as bs} {spec : Spec as bs}
    (hfn : (⟨name, as, bs, body⟩ : Fn) ∈ bbCoreFns)
    (he : ⟨name, as, bs, spec, true⟩ ∈ bitblastSpecTable) (hX : Spec.XFree spec) :
    Γ.Has name spec := by
  have hsatBb : bitblastEnv.Sat bitblastSpecTable := Env.Sat.ofTable_self bitblastSpecTable_nodup
  have hbb := Env.Sat.has hsatBb he hX
  have hm : (⟨name, as, bs, body⟩ : Fn) ∈ sharedSubCheckerFns := by
    simp only [sharedSubCheckerFns, List.mem_append]; right; exact hfn
  intro xs m Q X hs
  exact (h _ hm xs m Q X).mpr ((sharedSubEnv_bb _ hfn xs m Q X).mpr (hbb xs m Q X hs))

theorem has_bv_validate {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bv_validate" bvValidateSpec :=
  has_bbCore_fn h (body := Bitblast.Src.Validate.bv_validate_body)
    (mem_bbCoreFns_of_mem_full (by
      rw [Bitblast.Src.Full.bitblastFns]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_of_getElem? (i := 3) rfl))))))) (by decide))
    (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Validate.specs])
    bvValidateSpec_xfree

theorem has_bv_init_workspace {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bv_init_workspace" bvInitWorkspaceSpec :=
  has_bbCore_fn h (body := Bitblast.Src.Driver.bv_init_workspace_body)
    (mem_bbCoreFns_of_mem_full (by
      rw [Bitblast.Src.Full.bitblastFns]
      exact List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl)) (by decide))
    (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Driver.specs])
    bvInitWorkspaceSpec_xfree

theorem has_bv_eval_program {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bv_eval_program" bvEvalProgramSpec :=
  has_bbCore_fn h (body := Bitblast.Src.Driver.bv_eval_program_body)
    (mem_bbCoreFns_of_mem_full (by
      rw [Bitblast.Src.Full.bitblastFns]
      exact List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl)) (by decide))
    (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Driver.specs])
    bvEvalProgramSpec_xfree

theorem has_bv_coi_mark {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bv_coi_mark" bvCoiMarkSpec :=
  has_bbCore_fn h (body := Bitblast.Src.Tseitin.bv_coi_mark_body)
    (mem_bbCoreFns_of_mem_full (by
      rw [Bitblast.Src.Full.bitblastFns]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_getElem? (i := 0) rfl)))))) (by decide))
    (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Tseitin.specs])
    bvCoiMarkSpec_xfree

theorem has_bv_dimacs_write {Γ : Env} (h : AgreesSharedSubs Γ) :
    Γ.Has "bv_dimacs_write" bvDimacsWriteSpec :=
  has_bbCore_fn h (body := Bitblast.Src.Tseitin.bv_dimacs_write_body)
    (mem_bbCoreFns_of_mem_full (by
      rw [Bitblast.Src.Full.bitblastFns]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_getElem? (i := 7) rfl)))))) (by decide))
    (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Tseitin.specs])
    bvDimacsWriteSpec_xfree

/-! ## 4. Compile-Time `#assert_std3` Kernel Axiom Audits -/

#assert_std3 bbCoreModule_ok

#assert_std3 sharedSubCheckersMod_checkAcyclic
#assert_std3 sharedSubCheckerFns_nodup
#assert_std3 sharedSubCheckers_ok
#assert_std3 sharedSubCheckersMod_ok

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
