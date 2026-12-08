/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog
public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs3
public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofs
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProofs
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
public import LeanQbe.T.Examples.Sundance.Check.Full

/-!
# Closed Sub-Checker Module Linking (`Sundance.Proofs.Lib.SubLink`)

Lifts all `59` already-verified functions from the 5 closed sub-checker modules
(`lratBytesModule` 8, `cc_module` 14, `lfkModule` 17, `ordC0_module` 4, `bvpoly_module` 16)
into a unified `subCheckersEnv` with **ZERO re-proofs**, using `ModuleOk.wp_restrict` and
`wp_env_agree_of_callsOk`.

Also provides capability extractors (`has_lb_parse_dimacs_header`, `has_lrat_check_bytes`,
`has_cc_solve_bytes`, `has_lfk_check_bytes`, `has_order_check_unsat_bytes`,
`has_bvpoly_width_mask`, `has_bvpoly_poly_end`, `has_bvpoly_mul_acc`, `has_bvpoly_sort`,
`has_bvpoly_check_zero`, `has_bvpoly_check_bytes`) for any environment agreeing on
`subCheckersEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

/-- Combined contract environment for the `59` reused verified sub-checker functions. -/
def subCheckersEnv : Env :=
  Env.override (lratBytesFns.map Fn.name) (Env.ofTable LratBytes.Spec.Prog.specs) <|
  Env.override (cc_fns.map Fn.name) ccEnv <|
  Env.override (lfkFns.map Fn.name) lfkEnv <|
  Env.override (ordC0_fns.map Fn.name) orderEnv <|
  bvPolyEnv

/-- Predicate stating that `Γ` agrees with `subCheckersEnv` on every sub-checker function. -/
def AgreesSubCheckers (Γ : Env) : Prop :=
  ∀ fn ∈ sundanceSubCheckerFns, ∀ xs m Q X,
    Γ fn.name fn.as fn.rs xs m Q X ↔ subCheckersEnv fn.name fn.as fn.rs xs m Q X

end -- @[expose] public section

public section

private theorem list_split_of_mem {α : Type _} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨[], ys, rfl⟩
    · rcases list_split_of_mem htail with ⟨pre, post, hsplit⟩
      exact ⟨y :: pre, post, by simp [hsplit]⟩

/-- Generic closed-module lifter: if `M` is closed (`M.externs = []`) and verified under `Γsub`,
and `Γbig` agrees with `Γsub` on every `fn ∈ M.fns`, then every `fn ∈ M.fns` is well-formed and
satisfies `Func.wp Γbig` with ZERO re-proofs! -/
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

private theorem sub_disj_lrat_cc :
    (cc_fns.map Fn.name).all (fun s => !(lratBytesFns.map Fn.name).contains s) = true := by
  decide

private theorem sub_disj_lfk_prev :
    (lfkFns.map Fn.name).all (fun s =>
      !(lratBytesFns.map Fn.name).contains s && !(cc_fns.map Fn.name).contains s) = true := by
  decide

private theorem sub_disj_ord_prev :
    (ordC0_fns.map Fn.name).all (fun s =>
      !(lratBytesFns.map Fn.name).contains s && !(cc_fns.map Fn.name).contains s &&
      !(lfkFns.map Fn.name).contains s) = true := by
  decide

private theorem sub_disj_bvp_prev :
    (bvpoly_fns.map Fn.name).all (fun s =>
      !(lratBytesFns.map Fn.name).contains s && !(cc_fns.map Fn.name).contains s &&
      !(lfkFns.map Fn.name).contains s && !(ordC0_fns.map Fn.name).contains s) = true := by
  decide

private theorem not_mem_of_contains_false {xs : List Sym} {s : Sym}
    (h : (!xs.contains s) = true) : s ∉ xs := by
  intro hm
  have hc : xs.contains s = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h

theorem subCheckersEnv_lrat (fn : Fn) (h : fn ∈ lratBytesFns) (xs m Q X) :
    subCheckersEnv fn.name fn.as fn.rs xs m Q X ↔
      Env.ofTable LratBytes.Spec.Prog.specs fn.name fn.as fn.rs xs m Q X := by
  unfold subCheckersEnv
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem subCheckersEnv_cc (fn : Fn) (h : fn ∈ cc_fns) (xs m Q X) :
    subCheckersEnv fn.name fn.as fn.rs xs m Q X ↔ ccEnv fn.name fn.as fn.rs xs m Q X := by
  have hall := List.all_eq_true.mp sub_disj_lrat_cc fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩)
  unfold subCheckersEnv
  rw [Env.override_neg (not_mem_of_contains_false hall)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem subCheckersEnv_lfk (fn : Fn) (h : fn ∈ lfkFns) (xs m Q X) :
    subCheckersEnv fn.name fn.as fn.rs xs m Q X ↔ lfkEnv fn.name fn.as fn.rs xs m Q X := by
  have hall := List.all_eq_true.mp sub_disj_lfk_prev fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩)
  simp only [Bool.and_eq_true] at hall
  unfold subCheckersEnv
  rw [Env.override_neg (not_mem_of_contains_false hall.1),
      Env.override_neg (not_mem_of_contains_false hall.2)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem subCheckersEnv_ord (fn : Fn) (h : fn ∈ ordC0_fns) (xs m Q X) :
    subCheckersEnv fn.name fn.as fn.rs xs m Q X ↔ orderEnv fn.name fn.as fn.rs xs m Q X := by
  have hall := List.all_eq_true.mp sub_disj_ord_prev fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩)
  simp only [Bool.and_eq_true] at hall
  unfold subCheckersEnv
  rw [Env.override_neg (not_mem_of_contains_false hall.1.1),
      Env.override_neg (not_mem_of_contains_false hall.1.2),
      Env.override_neg (not_mem_of_contains_false hall.2)]
  exact Env.override_pos (List.mem_map.mpr ⟨fn, h, rfl⟩)

theorem subCheckersEnv_bvp (fn : Fn) (h : fn ∈ bvpoly_fns) (xs m Q X) :
    subCheckersEnv fn.name fn.as fn.rs xs m Q X ↔ bvPolyEnv fn.name fn.as fn.rs xs m Q X := by
  have hall := List.all_eq_true.mp sub_disj_bvp_prev fn.name (List.mem_map.mpr ⟨fn, h, rfl⟩)
  simp only [Bool.and_eq_true] at hall
  unfold subCheckersEnv
  rw [Env.override_neg (not_mem_of_contains_false hall.1.1.1),
      Env.override_neg (not_mem_of_contains_false hall.1.1.2),
      Env.override_neg (not_mem_of_contains_false hall.1.2),
      Env.override_neg (not_mem_of_contains_false hall.2)]

/-- All `59` reused sub-checker functions are well-formed and verified in any `Γ` agreeing
with `subCheckersEnv`. -/
theorem subCheckers_all_ok {Γ : Env} (hagree : AgreesSubCheckers Γ) :
    (∀ fn ∈ sundanceSubCheckerFns, fn.Wf) ∧
    (∀ fn ∈ sundanceSubCheckerFns, ∀ xs m Q X,
      Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X) := by
  have hLrat := lift_closed_module LratBytes.Proofs.Prog.lratBytes_moduleOk rfl
    (fun fn hf xs m Q X =>
      have hf' : fn ∈ lratBytesFns := hf
      (hagree fn (by simp [sundanceSubCheckerFns, hf']) xs m Q X).trans
        (subCheckersEnv_lrat fn hf' xs m Q X))
  have hCc := lift_closed_module ccModule_ok rfl
    (fun fn hf xs m Q X =>
      have hf' : fn ∈ cc_fns := hf
      (hagree fn (by simp [sundanceSubCheckerFns, hf']) xs m Q X).trans
        (subCheckersEnv_cc fn hf' xs m Q X))
  have hLfk := lift_closed_module lfkModule_ok rfl
    (fun fn hf xs m Q X =>
      have hf' : fn ∈ lfkFns := hf
      (hagree fn (by simp [sundanceSubCheckerFns, hf']) xs m Q X).trans
        (subCheckersEnv_lfk fn hf' xs m Q X))
  have hOrd := lift_closed_module orderModule_ok rfl
    (fun fn hf xs m Q X =>
      have hf' : fn ∈ ordC0_fns := hf
      (hagree fn (by simp [sundanceSubCheckerFns, hf']) xs m Q X).trans
        (subCheckersEnv_ord fn hf' xs m Q X))
  have hBvp := lift_closed_module bvPolyModule_ok rfl
    (fun fn hf xs m Q X =>
      have hf' : fn ∈ bvpoly_fns := hf
      (hagree fn (by simp [sundanceSubCheckerFns, hf']) xs m Q X).trans
        (subCheckersEnv_bvp fn hf' xs m Q X))
  constructor
  · intro fn hfn
    simp only [sundanceSubCheckerFns, List.mem_append] at hfn
    rcases hfn with (((h | h) | h) | h) | h
    · exact hLrat.1 fn h
    · exact hCc.1 fn h
    · exact hLfk.1 fn h
    · exact hOrd.1 fn h
    · exact hBvp.1 fn h
  · intro fn hfn xs m Q X hspec
    simp only [sundanceSubCheckerFns, List.mem_append] at hfn
    rcases hfn with (((h | h) | h) | h) | h
    · exact hLrat.2 fn h xs m Q X hspec
    · exact hCc.2 fn h xs m Q X hspec
    · exact hLfk.2 fn h xs m Q X hspec
    · exact hOrd.2 fn h xs m Q X hspec
    · exact hBvp.2 fn h xs m Q X hspec

/-! ## Capability Extractors for `AgreesSubCheckers Γ` -/

private theorem subCheckers_sat_lrat {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec ∧
    Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec := by
  have hSat : (Env.ofTable LratBytes.Spec.Prog.specs).Sat LratBytes.Spec.Prog.specs :=
    Env.Sat.ofTable_self LratBytes.Spec.Prog.specs_nodup
  constructor
  · intro xs m Q X hs
    let fnHdr : Fn := ⟨"lb_parse_dimacs_header", [i64, i64, i64], [i64], lbParseDimacsHeader⟩
    have hmem : fnHdr ∈ lratBytesFns := by simp [fnHdr, lratBytesFns]
    exact (h fnHdr (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
      ((subCheckersEnv_lrat fnHdr hmem xs m Q X).mpr
        (LratBytes.Spec.Prog.has_lb_parse_dimacs_header hSat xs m Q X hs))
  · intro xs m Q X hs
    let fnLrat : Fn :=
      ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
    have hmem : fnLrat ∈ lratBytesFns := by simp [fnLrat, lratBytesFns]
    exact (h fnLrat (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
      ((subCheckersEnv_lrat fnLrat hmem xs m Q X).mpr
        (LratBytes.Spec.Prog.has_lrat_check_bytes hSat xs m Q X hs))

theorem has_lb_parse_dimacs_header {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec :=
  (subCheckers_sat_lrat h).1

theorem has_lrat_check_bytes {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec :=
  (subCheckers_sat_lrat h).2

theorem has_cc_solve_bytes {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "cc_solve_bytes" CC.solveBytesSpec := by
  intro xs m Q X hs
  have hmem : cc_solve_bytes ∈ cc_fns := by simp [cc_fns]
  exact (h cc_solve_bytes (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_cc cc_solve_bytes hmem xs m Q X).mpr hs)

theorem has_lfk_check_bytes {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "lfk_check_bytes" lfkCheckBytesSpec := by
  intro xs m Q X hs
  have hmem : lfk_check_bytes ∈ lfkFns := by simp [lfkFns, lfkCore_fns]
  exact (h lfk_check_bytes (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_lfk lfk_check_bytes hmem xs m Q X).mpr hs)

theorem has_order_check_unsat_bytes {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec := by
  intro xs m Q X hs
  have hmem : order_check_unsat_bytes ∈ ordC0_fns := by simp [ordC0_fns]
  exact (h order_check_unsat_bytes (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_ord order_check_unsat_bytes hmem xs m Q X).mpr hs)

theorem has_bvpoly_width_mask {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "bvpoly_width_mask" widthMaskSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_width_mask ∈ bvpoly_fns := by simp [bvpoly_fns]
  exact (h bvpoly_width_mask (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_bvp bvpoly_width_mask hmem xs m Q X).mpr hs)

theorem has_bvpoly_poly_end {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "bvpoly_poly_end" polyEndSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_poly_end ∈ bvpoly_fns := by simp [bvpoly_fns]
  exact (h bvpoly_poly_end (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_bvp bvpoly_poly_end hmem xs m Q X).mpr hs)

theorem has_bvpoly_mul_acc {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "bvpoly_mul_acc" mulAccSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_mul_acc ∈ bvpoly_fns := by simp [bvpoly_fns]
  exact (h bvpoly_mul_acc (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_bvp bvpoly_mul_acc hmem xs m Q X).mpr hs)

theorem has_bvpoly_sort {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "bvpoly_sort" sortSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_sort ∈ bvpoly_fns := by simp [bvpoly_fns]
  exact (h bvpoly_sort (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_bvp bvpoly_sort hmem xs m Q X).mpr hs)

theorem has_bvpoly_check_zero {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "bvpoly_check_zero" checkZeroSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_check_zero ∈ bvpoly_fns := by simp [bvpoly_fns]
  exact (h bvpoly_check_zero (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_bvp bvpoly_check_zero hmem xs m Q X).mpr hs)

theorem has_bvpoly_check_bytes {Γ : Env} (h : AgreesSubCheckers Γ) :
    Γ.Has "bvpoly_check_bytes" checkBytesSpec := by
  intro xs m Q X hs
  have hmem : bvpoly_check_bytes ∈ bvpoly_fns := by simp [bvpoly_fns]
  exact (h bvpoly_check_bytes (by simp [sundanceSubCheckerFns, hmem]) xs m Q X).mpr
    ((subCheckersEnv_bvp bvpoly_check_bytes hmem xs m Q X).mpr hs)

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
