/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Lower-Layer Base Combinators (`SingleFile/UnivTcMemSafeLowerBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) shared combinators for
discharging Parts 2–4 of `TcMemSafeLower` (`TcMsVecLctxOps`, `TcMsExprOps`, `TcMsEnvOps`) directly
inside closed zero-mock `sfTcTotalTermCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerBase leaked arch imports: {arch.toList}"

private theorem sfLowerExtraSpecs_nodup_b (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

local macro "mem_spec_lb" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Compiled `.Has` Lifts Into `sfTcTotalTermCompiledEnv Ψ` -/

/-- Lift any compiled `sfLowerExtraSpecs Ψ` entry directly into `sfTcTotalTermCompiledEnv Ψ`. -/
theorem sfMs_lift_lowerExtra {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ sfLowerExtraSpecs Ψ) :
    (sfTcTotalTermCompiledEnv Ψ).Has nm S := by
  have hSat : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_b Ψ)
  have hHas : (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S :=
    Env.Sat.has_of_noExit_false hSat hmem rfl
  exact sfMs_lift_asm (sfUnified_lift_core fun xs m Q X hs => Or.inl (Or.inr (hHas xs m Q X hs)))

theorem sfMs_has_litMkNat (Ψ : CodeSpecEnv) :
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
  sfMs_lift_lowerExtra (by mem_spec_lb sfLowerExtraSpecs)

theorem sfMs_has_exprMkLit (Ψ : CodeSpecEnv) :
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
  sfMs_lift_lowerExtra (by mem_spec_lb sfLowerExtraSpecs)

theorem sfMs_has_exprMkConst (Ψ : CodeSpecEnv) :
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
  sfMs_lift_lowerExtra (by mem_spec_lb sfLowerExtraSpecs)

theorem sfMs_has_exprMkApp (Ψ : CodeSpecEnv) :
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
  sfMs_lift_lowerExtra (by mem_spec_lb sfLowerExtraSpecs)

theorem sfMs_has_applyRevArgs (Ψ : CodeSpecEnv) :
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_apply_rev_args"
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
  sfMs_lift_lowerExtra (by mem_spec_lb sfLowerExtraSpecs)

/-! ## 2. `SfTcMemSafeInvAtMem` Projections & `LkAlgRcState` Combinators -/

/-- Exact live-heap projection from `SfTcMemSafeInvAtMem`. -/
theorem msMem_to_liveHeapInv {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) : LkLiveHeapInv cfg.rt H m :=
  let ⟨_, _, _, h⟩ := hm; ms_to_liveHeapInv h

/-- Exact `LkHeapNoDanglingH` projection from `SfTcMemSafeInvAtMem`. -/
theorem msMem_to_noDangling {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) : LkHeapNoDanglingH H := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnd, _⟩; exact hnd

/-- Exact `LkHeapWf` projection from `SfTcMemSafeInvAtMem`. -/
theorem msMem_to_heapWf {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) : LkHeapWf H := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩; exact hwf

/-- Exact `LkHeapMpzBoundWf` projection from `SfTcMemSafeInvAtMem`. -/
theorem msMem_to_mpzBound {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) : LkHeapMpzBoundWf H := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmpzB, _⟩; exact hmpzB

/-- Exact `LkHeapTcWf` projection from `SfTcMemSafeInvAtMem`. -/
theorem msMem_to_heapTcWf {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) : LkHeapTcWf cfg.M H := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnd, hmd, _, hmpzB, _⟩
  exact ⟨hmpzB, hnd, hmd⟩

/-- Extract `envP = cfg.envP` and live environment footprint from `SfTcMemSafeInvAtMem`. -/
theorem msMem_to_envMem {cfg Ψ H R A F d k envP m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (henv : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m) :
    envP = cfg.envP ∧
    ∃ F0, (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ F0) m := by
  obtain ⟨R4, h4⟩ := henv
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hmem⟩
  have heq : envP = cfg.envP :=
    Option.some.inj ((loadVal_cell64 h4).symm.trans (loadVal_cell64 (by fperm hmem)))
  exact ⟨heq, _, by fperm hmem⟩

/-- Pure `rcAdd1` commutation with `msLocRc + rcFull`. -/
theorem ms_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun p => R_loc p + rcFull R_env (rcAdd1 R x) p) =
      rcAdd1 (fun p => R_loc p + rcFull R_env R p) x := by
  funext p; by_cases hpx : p = x <;> simp only [rcAdd1, rcFull, hpx, ↓reduceIte] <;> omega

/-- Pure `if r = 0#64` `rcAdd1` commutation with `msLocRc + rcFull`. -/
theorem ms_rcAdd1_ite_eq (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (fun p => R_loc p + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) p) =
      (if r = 0#64 then (fun p => R_loc p + rcFull R_env R p)
       else rcAdd1 (fun p => R_loc p + rcFull R_env R p) r) := by
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; exact ms_rcAdd1_eq R_loc R_env R r

/-- Generic `SfTcMemSafeInvAtMem` algebraic-RC step wrapper preserving `R` (no RC change). -/
theorem msMem_algRc_sameR {cfg Ψ H R A F d k m} {P : Prop}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hk : ∀ (ext : AllocMap) (R_loc : BitVec 64 → Nat) (F_rest : Mem 64 → Prop),
      LkExtFramed ext F_rest →
      LkAlgRcState cfg.M H (fun p => R_loc p + rcFull cfg.R_env R p) →
      (∀ p, RcReachMs cfg.R_env R H p →
        HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) p) →
      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ H' m',
        LkHeapLeOn (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H' →
        LkAlgRcState cfg.M H' (fun p => R_loc p + rcFull cfg.R_env R p) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
        MsStep cfg.R_env R H H' ∧ SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m') → P) : P := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  exact hk _ (msLocRc dyn cs R_pin ngPfx) _ hExtFr hSt
    (fun _ hp => ms_reach_of_rcReachMs hp) hmU fun H' m' hle hSt' hm' =>
    ⟨ms_msStep_of_totLeOn hle,
      ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle hSt' hm'⟩⟩

/-- Generic `SfTcMemSafeInvAtMem` algebraic-RC step wrapper for ops that optionally return a fresh
owned root (`R` -> `if r = 0#64 then R else rcAdd1 R r`). -/
theorem msMem_algRc_add1 {cfg Ψ H R A F d k m} {P : Prop}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hk : ∀ (ext : AllocMap) (R_loc : BitVec 64 → Nat) (F_rest : Mem 64 → Prop),
      LkExtFramed ext F_rest →
      LkAlgRcState cfg.M H (fun p => R_loc p + rcFull cfg.R_env R p) →
      (∀ p, RcReachMs cfg.R_env R H p →
        HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) p) →
      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) H' m',
        LkHeapLeOn (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H' →
        LkAlgRcState cfg.M H'
          (if r = 0#64 then (fun p => R_loc p + rcFull cfg.R_env R p)
           else rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) r) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
        MsStep cfg.R_env R H H' ∧
        SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m') → P) :
    P := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  exact hk _ (msLocRc dyn cs R_pin ngPfx) _ hExtFr hSt
    (fun _ hp => ms_reach_of_rcReachMs hp) hmU fun r H' m' hle hSt' hm' =>
    ⟨ms_msStep_of_totLeOn hle,
      ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle (ms_rcAdd1_ite_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R r ▸ hSt') hm'⟩⟩

/-- Generic `SfTcMemSafeInvAtMem` algebraic-RC step wrapper for ops consuming `R_in` (`R ≤ R_in`)
and producing `if r = 0#64 then R else rcAdd1 R r`! Covers `consume1`, `consume2`, `consume3`,
and `rcAddList` cleanly in ONE helper! -/
theorem msMem_algRc_consume {cfg Ψ H R R_in A F d k m} {P : Prop}
    (hleR : ∀ p, R p ≤ R_in p)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R_in A F d k m)
    (hk : ∀ (ext : AllocMap) (R_loc : BitVec 64 → Nat) (F_rest : Mem 64 → Prop),
      LkExtFramed ext F_rest →
      LkAlgRcState cfg.M H (fun p => R_loc p + rcFull cfg.R_env R_in p) →
      (∀ p, RcReachMs cfg.R_env R H p →
        HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) p) →
      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) H' m',
        LkHeapLeOn (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H' →
        LkAlgRcState cfg.M H'
          (if r = 0#64 then (fun p => R_loc p + rcFull cfg.R_env R p)
           else rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) r) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
        MsStep cfg.R_env R H H' ∧
        SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m') → P) :
    P := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hLiveSub : ∀ p,
      rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H p := fun p hp =>
    hLive p (by
      have := hleR p
      unfold rcSupp msLocRc rcFull at hp
      unfold rcSupp rcFull
      dsimp only at hp ⊢
      omega)
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  exact hk _ (msLocRc dyn cs R_pin ngPfx) _ hExtFr hSt
    (fun _ hp => ms_reach_of_rcReachMs hp) hmU fun r H' m' hle hSt' hm' =>
    ⟨ms_msStep_of_totLeOn hle,
      ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle (ms_rcAdd1_ite_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R r ▸ hSt') hm'⟩⟩

/-! ## 3. `BufTok` & `ObjVecTok` Array/Frame Helpers -/

/-- Extract `array64 data ptrs` from `SfTcMemSafeInvAtMem` holding `bufF data capB ptrs F` when
`data ≠ 0#64`! -/
theorem msMem_buf_array64 {cfg Ψ H R A F d k data capB ptrs m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd : data ≠ 0#64) :
    ∃ Rarr, (array64 data ptrs ⋆ Rarr) m := by
  rcases hm with ⟨mF, hmF, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hmem⟩
  rw [bufF, ite_eq_right hd] at hmF
  have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF) (by fperm hmem)
  unfold u64VecMem at h1
  exact ⟨_, by fperm h1⟩

/-- Extract `array64 data ptrs` from `SfTcMemSafeInvAtMem` holding `ObjVecTok`
when `data ≠ 0#64`! -/
theorem msMem_objVec_array64 {cfg Ψ H R A_base F_base A F d k data sz cap capB ptrs m}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hd : data ≠ 0#64) :
    ∃ Rarr, (array64 data ptrs ⋆ Rarr) m := by
  obtain ⟨_, _, _, _, _, hA, hF⟩ := htok.2.2.2.2 hd
  subst hA; subst hF
  rcases hm with ⟨mF, hmF, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hmem⟩
  have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF) (by fperm hmem)
  unfold u64VecMem at h1
  exact ⟨_, by fperm h1⟩

/-- Convert an `ObjVecTok` into the `bufA`/`bufF` form (`A = bufA A_base data capB`,
`F = bufF data capB ptrs F_base`, `data = 0#64 → ptrs = []`, `ptrs.length ≤ 0x01000000`). -/
theorem objVecTok_to_buf {A_base F_base data sz cap capB ptrs A F}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F) :
    A = bufA A_base data capB ∧ F = bufF data capB ptrs F_base ∧
    (data = 0#64 → ptrs = []) ∧ ptrs.length ≤ 0x01000000 := by
  obtain ⟨hsz, hle, hcap, h0, hne⟩ := htok
  by_cases hd : data = 0#64
  · obtain ⟨_, _, _, hptrs, hA, hF⟩ := h0 hd
    exact ⟨by rw [bufA, ite_eq_left hd]; exact hA,
      by rw [bufF, ite_eq_left hd]; exact hF, fun _ => hptrs, by omega⟩
  · obtain ⟨_, _, _, _, _, hA, hF⟩ := hne hd
    exact ⟨by rw [bufA, ite_eq_right hd]; exact hA,
      by rw [bufF, ite_eq_right hd]; exact hF, fun h => absurd h hd, by omega⟩

/-! ## 4. `LiveLctxChainMemSafe` → `lkLctxFindDeclSpec` / `lkLctxFindDeclFvarSpec` Bridge -/

/-- Build `lkLctxChainAt (LiveNatIn H) m` directly from `LiveLctxChainMemSafe H nodes head`,
recording that every node's `declPtr` satisfies `LiveLctxEntryMemSafe H` and is reachable from
`head`! -/
theorem liveLctxChainMemSafe_to_chainAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {addrs : List (BitVec 64)} {head : BitVec 64},
      LiveLctxChainMemSafe H addrs head →
      ∃ nds : List LkLctxNode,
        lkLctxChainAt (LiveNatIn H) m nds head ∧
        ∀ nd ∈ nds,
          nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
          LiveLctxEntryMemSafe H nd.declPtr nd.fvarName ∧
          HeapReach H (fun q => q = head) nd.declPtr
  | _, _, .nil => ⟨[], Or.inr (by decide), fun _ h => nomatch h⟩
  | _, _, @LiveLctxChainMemSafe.cons _ head dp np _ fid _ hc hent hrest => by
    obtain ⟨nds, hch, hall⟩ := liveLctxChainMemSafe_to_chainAt hinv hrest
    obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
    have h24 : head + BitVec.ofNat 64 (8 + [dp, np].length * 8) = head + 24#64 := rfl
    rw [array64_cons, array64_cons, array64_nil,
      show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
      h24,
      show bytes (head + 24#64) (scalarToBytes i64 fid.hash) = cell64 (head + 24#64) fid.hash
        from rfl] at hmNode
    have hfidM : ∃ fidp, LiveNameIn H fidp fid ∧
        ∃ Rf, (cell64 (dp + 16#64) fidp ⋆ Rf) m ∧ dp ≠ 0#64 := by
      rcases hent with ⟨idxp, fidp, unp, typ, _, _, _, _, hcd, _, hfid, _, _⟩ |
          ⟨idxp, fidp, unp, typ, valp, _, _, _, _, hcd, _, hfid, _, _, _⟩
      · obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hinv hcd
        rw [array64_cons, array64_cons,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmD
        exact ⟨fidp, hfid, _, by fperm hmD, hcd.1⟩
      · obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hinv hcd
        rw [array64_cons, array64_cons,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmD
        exact ⟨fidp, hfid, _, by fperm hmD, hcd.1⟩
    obtain ⟨fidp, hfid, Rf, hRf, hdp0⟩ := hfidM
    let nd0 : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
    have hch0 : lkLctxChainAt (LiveNatIn H) m (nd0 :: nds) head :=
      ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨Rf, hRf⟩,
        liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hch⟩
    have hreachDp : HeapReach H (fun q => q = head) dp :=
      TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hreachNp : HeapReach H (fun q => q = head) np :=
      TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    refine ⟨nd0 :: nds, hch0, fun nd hnd => ?_⟩
    rcases List.mem_cons.mp hnd with rfl | htl
    · exact ⟨rfl, hdp0, hent, hreachDp⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hall nd htl
      have hlift : ∀ {q}, HeapReach H (fun x => x = np) q → HeapReach H (fun x => x = head) q := by
        intro q hq
        induction hq with
        | root hr => exact hr ▸ hreachNp
        | step _ hstep ih => exact TwoZoneReach.step ih hstep
      exact ⟨h1, h2, h3, hlift h4⟩

/-- Discharge `lkLctxFindDeclFvarSpec (cfg.tc + 8#64, e, ())` directly from
`SfTcMemSafeInvAtMem` and `LiveExprIn H e eE`! -/
theorem msMem_lctxFindDeclFvar_spec {cfg Ψ H R A F d k e eE m} {Q : Post [i64]} {X : XPost}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ dp, (dp ≠ 0#64 → ∃ fid, LiveLctxEntryMemSafe H dp fid) →
      Q (dp, ()) m) :
    lkLctxFindDeclFvarSpec (cfg.tc + 8#64, e, ()) m Q X := by
  have hinv := msMem_to_liveHeapInv hm
  have hwf := msMem_to_heapWf hm
  have hmpzB := msMem_to_mpzBound hm
  rcases hm with ⟨mF, _, _, _, dyn, _, _, _, _, _, nodes, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hch, _, _, _, hmem⟩
  dsimp only [lkLctxFindDeclFvarSpec]
  have ⟨he0, hns, hhdr⟩ : e ≠ 0#64 ∧ isTaggedScalar e = false ∧
      ∃ o, H e = some o ∧ o.hdr.tag.toNat = lkExprTag eE := by
    have fromC : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
        tag = lkExprTag eE →
        e ≠ 0#64 ∧ isTaggedScalar e = false ∧
          ∃ o, H e = some o ∧ o.hdr.tag.toNat = lkExprTag eE := fun hc htag => by
      rcases hc with ⟨h0, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
      · exact ⟨h0, hns, o, ho, ht.trans htag⟩
      · cases hp
    cases eE with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact fromC hc rfl
    | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact fromC hc rfl
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact fromC hc rfl
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact fromC hc rfl
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact cfg.tc8Ne h
                       · exact he0 h
                       · exact absurd h (by rw [hns]; decide))]
  obtain ⟨o, ho, htag⟩ := hhdr
  obtain ⟨Fo, hmO⟩ := lkLiveHeapInv_obj_sep hinv ho
  dsimp only [LkHeapObj.atPtr] at hmO
  refine ⟨o.hdr, _, by fperm hmO, ?_⟩
  by_cases hfv : o.hdr.tag ≠ 1#8
  · rw [ite_eq_left hfv]
    exact hQ 0#64 (fun h => absurd rfl h)
  · rw [ite_eq_right hfv]
    have htag1 : o.hdr.tag.toNat = 1 := by
      have : o.hdr.tag = 1#8 := Decidable.of_not_not hfv; rw [this]; rfl
    have heFvar : ∃ fid, eE = .fvar fid := by
      cases eE <;> simp only [lkExprTag] at htag <;> first | exact ⟨_, rfl⟩ | omega
    obtain ⟨fid, rfl⟩ := heFvar
    obtain ⟨fidp, hcF, hfid⟩ := he
    obtain ⟨_, _, _, _, _, hmF⟩ := liveCtor_sep hinv hcF
    rw [array64_cons, array64_nil] at hmF
    refine ⟨fidp, _, by fperm hmF, ?_⟩
    dsimp only [lkLctxFindDeclSpec]
    have hfid0 : fidp ≠ 0#64 := by
      cases fid with
      | anonymous => rw [hfid]; decide
      | str _ _ => rcases hfid with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hfid with ⟨_, _, hc, _⟩; exact hc.1
    rw [ite_eq_right (by intro h; rcases h with h | h
                         · exact cfg.tc8Ne h
                         · exact hfid0 h)]
    obtain ⟨nds, hchAt, hall⟩ := liveLctxChainMemSafe_to_chainAt hinv hch
    have hLctxM : ∃ Rctx,
        (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
      unfold lkTypeCheckerMem at hmem
      exact ⟨_, by fperm hmem⟩
    obtain ⟨Rctx, hRctx⟩ := hLctxM
    refine ⟨LiveNatIn H, fid, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
      lkNatPairCompat_of_liveHeapInv hinv hmpzB, lkNameMemAt_det_of_wf hwf,
      liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchAt, ?_⟩
    refine hQ (lkLctxChainLookup fid.hash fid nds) fun hne => ?_
    have hmemL : ∃ nd' ∈ nds, lkLctxChainLookup fid.hash fid nds = nd'.declPtr := by
      clear hall hchAt
      induction nds with
      | nil => simp [lkLctxChainLookup] at hne
      | cons a rest ih =>
        unfold lkLctxChainLookup at hne ⊢
        by_cases hh : a.hashVal = fid.hash
        · rw [ite_eq_left hh] at hne ⊢
          by_cases hb : (a.fvarName == fid) = true
          · rw [ite_eq_left hb]; exact ⟨a, List.mem_cons_self, rfl⟩
          · rw [ite_eq_right hb] at hne ⊢
            obtain ⟨x, hx, heq⟩ := ih hne
            exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
        · rw [ite_eq_right hh] at hne ⊢
          obtain ⟨x, hx, heq⟩ := ih hne
          exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
    obtain ⟨nd', hnd', heq⟩ := hmemL
    rw [heq]; exact ⟨nd'.fvarName, (hall nd' hnd').2.2.1⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfMs_lift_lowerExtra
#assert_std3 sfMs_has_litMkNat
#assert_std3 sfMs_has_exprMkLit
#assert_std3 sfMs_has_exprMkConst
#assert_std3 sfMs_has_exprMkApp
#assert_std3 sfMs_has_applyRevArgs
#assert_std3 msMem_to_liveHeapInv
#assert_std3 msMem_to_noDangling
#assert_std3 msMem_to_heapWf
#assert_std3 msMem_to_mpzBound
#assert_std3 msMem_to_heapTcWf
#assert_std3 msMem_to_envMem
#assert_std3 ms_rcAdd1_eq
#assert_std3 ms_rcAdd1_ite_eq
#assert_std3 msMem_algRc_sameR
#assert_std3 msMem_algRc_add1
#assert_std3 msMem_algRc_consume
#assert_std3 msMem_buf_array64
#assert_std3 msMem_objVec_array64
#assert_std3 objVecTok_to_buf
#assert_std3 liveLctxChainMemSafe_to_chainAt
#assert_std3 msMem_lctxFindDeclFvar_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
