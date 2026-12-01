/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part1
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part2
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_max_vars
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_extend_cap
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_scratch_cap
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_arenas
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part1
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part2
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_fixed_bytes
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_header
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_extend_cap
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_scratch_cap
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_arenas
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# LegacyBridge Compatibility Shims for Wave 3 `INT-init` (`Proof.Internal.ShimInit`)

Bridges `Proof.Internal.Spec` (`FullCfg`/`FullState` legacy contracts) onto canonical
`Proofs.Internal` WP proofs across all `9` `INT-init` rows (`0..8`), without module-wide
`public section` or public `*_wp` definitions (R10b).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Internal.ShimInit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Proof.Spec LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC ProofUtil

private theorem fullFixedBytes_eq (n : Nat) :
    Proof.Spec.fullFixedBytes n = Spec.Internal.fullFixedBytes n := rfl

private def dummyDimacs : KissatDimacs := ⟨0#64, 0#64, 0#64, 0#64⟩

private theorem fullZeroTables1Spec_le_kissat :
    Spec.fullZeroTables1Spec.Le kissatZeroTables1Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  legacy_open [.vals, .walk_vals, .lit_mark, .wvec, .repr, .tarjan_mark, .tarjan_reach,
    .wstk, .min_stk, .glue_used, .last_learned] at hm
  have hco := hlen.core_ok; have hsc := hlen.scratch_ok
  have hmx := c.hmaxv; have hmdepth : c.minDepth ≤ 1000 := Proof.Spec.fullMinDepthOf_le c.max_vars
  have hwcap := c.hwcap
  have hmx_bv : (toFullHdr c s).max_vars.toNat = c.max_vars := by
    unfold dimacsBound at hmx; dsimp [toFullHdr]; bv_omega
  have hmd_bv : (toFullHdr c s).min_depth.toNat = c.minDepth := by dsimp [toFullHdr]; bv_omega
  have hw_bv : (toFullHdr c s).wcap.toNat = c.wcap := by
    unfold dimacsBound at hwcap; dsimp [toFullHdr]; bv_omega
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i8) (toFullHdr c s).values s.core.vals ⋆
      array (t := i8) (toFullHdr c s).walk_vals s.scratch.walk_vals ⋆
      array (t := i8) (toFullHdr c s).lit_mark s.core.lit_mark ⋆
      array (t := i32) (toFullHdr c s).watch_vec s.core.wvec ⋆
      array (t := i32) (toFullHdr c s).repr s.core.repr ⋆
      array (t := i32) (toFullHdr c s).tarjan_mark s.scratch.tarjan_mark ⋆
      array (t := i32) (toFullHdr c s).tarjan_reach s.scratch.tarjan_reach ⋆
      array (t := i32) (toFullHdr c s).watch_stk s.core.wstk ⋆
      array (t := i32) (toFullHdr c s).min_stk s.core.min_stk ⋆
      array (t := i32) (toFullHdr c s).glue_used s.scratch.glue_used ⋆
      array (t := i32) (toFullHdr c s).last_learned s.scratch.last_learned ⋆
      (hole c s [.vals, .walk_vals, .lit_mark, .wvec, .repr, .tarjan_mark, .tarjan_reach,
        .wstk, .min_stk, .glue_used, .last_learned] ⋆ R)) m := by
    dsimp only [toFullHdr]; exact sep_ac hm
  refine ⟨toFullHdr c s, s.core.vals, s.scratch.walk_vals, s.core.lit_mark, s.core.wvec,
    s.core.repr, s.scratch.tarjan_mark, s.scratch.tarjan_reach, s.core.wstk, s.core.min_stk,
    s.scratch.glue_used, s.scratch.last_learned, _, hmx_bv ▸ hmx, hmd_bv ▸ hmdepth, hw_bv ▸ hwcap,
    hmx_bv ▸ hco.vals_len, hmx_bv ▸ hsc.walk_vals_len, hmx_bv ▸ hco.lit_mark_len,
    hmx_bv ▸ hco.wvec_len, hmx_bv ▸ hco.repr_len, hmx_bv ▸ hsc.tarjan_mark_len,
    hmx_bv ▸ hsc.tarjan_reach_len, hw_bv ▸ hco.wstk_len_arr, hmd_bv ▸ hco.min_stk_len,
    hsc.glue_used_len, hsc.last_learned_len, hm', fun m' hpost => ?_⟩
  rw [hmx_bv, hmd_bv, hw_bv] at hpost
  let wstk' := if 0 < c.wcap then s.core.wstk.set 0 0#32 else s.core.wstk
  let mstk' := List.replicate (2 * c.minDepth) 0#32
  let repr' := (List.range (2 * c.max_vars)).map (BitVec.ofNat 32)
  let sc' : FullScratch :=
    { s.scratch with
      walk_vals := List.replicate (2 * c.max_vars) 0#8,
      tarjan_mark := List.replicate (2 * c.max_vars) 0#32,
      tarjan_reach := List.replicate (2 * c.max_vars) 0#32,
      glue_used := List.replicate 64 0#32, last_learned := List.replicate 16 0xFFFFFFFF#32 }
  let s' : FullState :=
    { s with
      core := { s.core with vals := List.replicate (2 * c.max_vars) 0#8,
                            lit_mark := List.replicate (2 * c.max_vars) 0#8,
                            wvec := List.replicate (4 * c.max_vars) 0#32,
                            wstk := wstk', min_stk := mstk', repr := repr' }
      scratch := sc' }
  have hlen' : sc'.LengthsOk c :=
    ⟨by simp [sc'], hsc.phases_len, hsc.phases_target_len, hsc.phases_best_len, hsc.walk_best_len,
     hsc.heap_len_arr, hsc.pos_len, hsc.shrink_stk_len, hsc.q_prev_len, hsc.q_next_len,
     hsc.q_stamp_len, hsc.wsort_len, hsc.work_stk1_len, hsc.work_stk2_len, by simp [sc'],
     by simp [sc'], hsc.score_len, hsc.sim_sig_len, by simp [sc'], by simp [sc'],
     hsc.delayed_len_arr, hsc.red_refs_len, hsc.extend_stk_len, hsc.scratch_buf_len⟩
  refine hQ wstk' mstk' repr' sc' m' (by dsimp [wstk']; split <;> simp [hco.wstk_len_arr])
    (by simp [mstk']) (by simp [repr']) hlen' rfl
    (fun i hi => by simp only [sc', List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]) ?_
  rw [fullMem_open _ s' [.vals, .walk_vals, .lit_mark, .wvec, .repr, .tarjan_mark,
    .tarjan_reach, .wstk, .min_stk, .glue_used, .last_learned] (by decide) R]
  dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy]
  have hhole : hole c s' [.vals, .walk_vals, .lit_mark, .wvec, .repr, .tarjan_mark, .tarjan_reach,
      .wstk, .min_stk, .glue_used, .last_learned] =
      hole c s [.vals, .walk_vals, .lit_mark, .wvec, .repr, .tarjan_mark, .tarjan_reach,
        .wstk, .min_stk, .glue_used, .last_learned] :=
    hole_congr fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
  rw [hhole, show toFullHdr c s' = toFullHdr c s from rfl]
  dsimp only [s', sc', wstk', mstk', repr']; dsimp only [toFullHdr] at hpost ⊢; exact sep_ac hpost

private theorem fullZeroTables2Spec_le_kissat :
    Spec.fullZeroTables2Spec.Le kissatZeroTables2Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  legacy_open [.mrk, .phases, .phases_target, .phases_best, .walk_best, .flags, .lvl, .rsns,
    .heap, .pos, .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec, .score, .sim_sig] at hm
  have hco := hlen.core_ok; have hsc := hlen.scratch_ok; have hmx := c.hmaxv
  have hmx_bv : (toFullHdr c s).max_vars.toNat = c.max_vars := by
    unfold dimacsBound at hmx; dsimp [toFullHdr]; bv_omega
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i8) (toFullHdr c s).mark s.core.mrk ⋆
      array (t := i8) (toFullHdr c s).phases s.scratch.phases ⋆
      array (t := i8) (toFullHdr c s).phases_target s.scratch.phases_target ⋆
      array (t := i8) (toFullHdr c s).phases_best s.scratch.phases_best ⋆
      array (t := i8) (toFullHdr c s).walk_best s.scratch.walk_best ⋆
      array (t := i32) (toFullHdr c s).flags s.core.flags ⋆
      array (t := i32) (toFullHdr c s).level s.core.lvl ⋆
      array (t := i32) (toFullHdr c s).reason s.core.rsns ⋆
      array (t := i32) (toFullHdr c s).heap s.scratch.heap ⋆
      array (t := i32) (toFullHdr c s).pos s.scratch.pos ⋆
      array (t := i32) (toFullHdr c s).q_prev s.scratch.q_prev ⋆
      array (t := i32) (toFullHdr c s).q_next s.scratch.q_next ⋆
      array (t := i32) (toFullHdr c s).q_stamp s.scratch.q_stamp ⋆
      array (t := i32) (toFullHdr c s).frame_trail s.core.frame_trail ⋆
      array (t := i32) (toFullHdr c s).frame_dec s.core.frame_dec ⋆
      array64 (toFullHdr c s).score s.scratch.score ⋆
      array64 (toFullHdr c s).sim_sig s.scratch.sim_sig ⋆
      (hole c s [.mrk, .phases, .phases_target, .phases_best, .walk_best, .flags, .lvl, .rsns,
        .heap, .pos, .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec, .score, .sim_sig] ⋆
        R)) m := by dsimp only [toFullHdr]; exact sep_ac hm
  refine ⟨toFullHdr c s, s.core.mrk, s.scratch.phases, s.scratch.phases_target,
    s.scratch.phases_best, s.scratch.walk_best, s.core.flags, s.core.lvl, s.core.rsns,
    s.scratch.heap, s.scratch.pos, s.scratch.q_prev, s.scratch.q_next, s.scratch.q_stamp,
    s.core.frame_trail, s.core.frame_dec, s.scratch.score, s.scratch.sim_sig, _,
    hmx_bv ▸ hmx, hmx_bv ▸ hco.mrk_len, hmx_bv ▸ hsc.phases_len, hmx_bv ▸ hsc.phases_target_len,
    hmx_bv ▸ hsc.phases_best_len, hmx_bv ▸ hsc.walk_best_len, hmx_bv ▸ hco.flags_len,
    hmx_bv ▸ hco.lvl_len, hmx_bv ▸ hco.rsns_len, hmx_bv ▸ hsc.heap_len_arr,
    hmx_bv ▸ hsc.pos_len, hmx_bv ▸ hsc.q_prev_len, hmx_bv ▸ hsc.q_next_len,
    hmx_bv ▸ hsc.q_stamp_len, hmx_bv ▸ hco.frame_trail_len, hmx_bv ▸ hco.frame_dec_len,
    hmx_bv ▸ hsc.score_len, hmx_bv ▸ hsc.sim_sig_len, hm', fun m' hpost => ?_⟩
  rw [hmx_bv] at hpost
  let flags' := List.replicate c.max_vars 0#32
  let fdec' := List.replicate (c.max_vars + 1) 0xFFFFFFFF#32
  let sc' : FullScratch :=
    { s.scratch with
      phases := List.replicate c.max_vars 0#8, phases_target := List.replicate c.max_vars 0#8,
      phases_best := List.replicate c.max_vars 0#8, walk_best := List.replicate c.max_vars 1#8,
      heap := List.replicate c.max_vars 0#32, pos := List.replicate c.max_vars 0xFFFFFFFF#32,
      q_prev := List.replicate c.max_vars 0xFFFFFFFF#32,
      q_next := List.replicate c.max_vars 0xFFFFFFFF#32,
      q_stamp := List.replicate c.max_vars 0#32, score := List.replicate c.max_vars 0#64,
      sim_sig := List.replicate c.max_vars 0#64 }
  let s' : FullState :=
    { s with
      core := { s.core with mrk := List.replicate c.max_vars 0#8, flags := flags',
                            lvl := List.replicate c.max_vars 0#32,
                            rsns := List.replicate c.max_vars 0xFFFFFFFF#32,
                            frame_trail := List.replicate (c.max_vars + 1) 0#32,
                            frame_dec := fdec' }
      scratch := sc' }
  have hlen' : sc'.LengthsOk c :=
    ⟨hsc.walk_vals_len, by simp [sc'], by simp [sc'], by simp [sc'], by simp [sc'],
     by simp [sc'], by simp [sc'], hsc.shrink_stk_len, by simp [sc'], by simp [sc'],
     by simp [sc'], hsc.wsort_len, hsc.work_stk1_len, hsc.work_stk2_len, hsc.tarjan_mark_len,
     hsc.tarjan_reach_len, by simp [sc'], by simp [sc'], hsc.glue_used_len, hsc.last_learned_len,
     hsc.delayed_len_arr, hsc.red_refs_len, hsc.extend_stk_len, hsc.scratch_buf_len⟩
  refine hQ flags' fdec' sc' m' (by simp [flags']) (by simp [fdec']) hlen' ⟨rfl, rfl⟩ ?_
  rw [fullMem_open _ s' [.mrk, .phases, .phases_target, .phases_best, .walk_best, .flags, .lvl,
    .rsns, .heap, .pos, .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec, .score, .sim_sig]
    (by decide) R]
  dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy]
  try simp only [← array64_eq_array]
  have hhole : hole c s' [.mrk, .phases, .phases_target, .phases_best, .walk_best, .flags, .lvl,
      .rsns, .heap, .pos, .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec, .score,
      .sim_sig] =
      hole c s [.mrk, .phases, .phases_target, .phases_best, .walk_best, .flags, .lvl, .rsns,
        .heap, .pos, .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec, .score, .sim_sig] :=
    hole_congr fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
  rw [hhole, show toFullHdr c s' = toFullHdr c s from rfl]
  dsimp only [s', sc', flags', fdec']; dsimp only [toFullHdr] at hpost ⊢; exact sep_ac hpost

private theorem fullFixedBytesSpec_le_kissat :
    Spec.fullFixedBytesSpec.Le kissatFixedBytesSpec := by
  rintro ⟨max_v, ⟨⟩⟩ m Q X ⟨hmax, hQ⟩
  exact ⟨hmax, fullFixedBytes_eq max_v.toNat ▸ hQ⟩

private theorem fullCalcMaxVSpec_le_kissat :
    Spec.fullCalcMaxVSpec.Le kissatCalcMaxVarsSpec := by
  rintro ⟨avail, mv, nc, f0, ⟨⟩⟩ m Q X ⟨hmv, hnc, hf0, hfit, hQ⟩
  refine ⟨hmv, hnc, fullFixedBytes_eq mv.toNat ▸ hf0, hfit, fun r hr1 hr2 hr3 => ?_⟩
  exact hQ r hr1 hr2 (fullFixedBytes_eq r.toNat ▸ hr3)

private theorem fullCalcExtCapM5Spec_le_kissat :
    LeanQbe.T.Spec.Le Spec.fullCalcExtCapM5Spec kissatCalcExtendCapSpec :=
  fun _ _ _ _ h => h

private theorem fullCalcScrCapM5Spec_le_kissat :
    LeanQbe.T.Spec.Le Spec.fullCalcScrCapM5Spec kissatCalcScratchCapSpec :=
  fun _ _ _ _ h => h

/-- `Proof.Internal` shim for row 0 (`kissat_zero_tables_part1`). -/
public theorem kissat_zero_tables_part1_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullZeroTables1Spec a m Q X →
      Func.wp Γ kissat_zero_tables_part1_body a m Q X :=
  fun a m Q X h =>
    Proofs.Internal.kissat_zero_tables_part1_wp Γ a m Q X (fullZeroTables1Spec_le_kissat a m Q X h)

/-- `Proof.Internal` shim for row 1 (`kissat_zero_tables_part2`). -/
public theorem kissat_zero_tables_part2_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullZeroTables2Spec a m Q X →
      Func.wp Γ kissat_zero_tables_part2_body a m Q X :=
  fun a m Q X h =>
    Proofs.Internal.kissat_zero_tables_part2_wp Γ a m Q X (fullZeroTables2Spec_le_kissat a m Q X h)

/-- `Proof.Internal` shim for row 2 (`kissat_fixed_bytes`). -/
public theorem kissat_fixed_bytes_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullFixedBytesSpec a m Q X →
      Func.wp Γ kissat_fixed_bytes_body a m Q X :=
  fun a m Q X h =>
    Proofs.Internal.kissat_fixed_bytes_wp Γ a m Q X (fullFixedBytesSpec_le_kissat a m Q X h)

/-- `Proof.Internal` shim for row 5 (`kissat_calc_max_vars`). -/
public theorem kissat_calc_max_vars_shim (Γ : Env)
    (hFixed : ∀ a m Q X, Proof.Internal.Spec.fullFixedBytesSpec a m Q X →
      Γ "kissat_fixed_bytes" [i64] [i64] a m Q X) :
    ∀ a m Q X, Proof.Internal.Spec.fullCalcMaxVSpec a m Q X →
      Func.wp Γ kissat_calc_max_vars_body a m Q X := by
  have hFixed' : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec := by
    rintro ⟨max_v, ⟨⟩⟩ m Q X ⟨hmax, hQ⟩
    exact hFixed (max_v, ()) m Q X ⟨hmax, fullFixedBytes_eq max_v.toNat ▸ hQ⟩
  exact fun a m Q X h =>
    Proofs.Internal.kissat_calc_max_vars_wp Γ hFixed' a m Q X (fullCalcMaxVSpec_le_kissat a m Q X h)

/-- `Proof.Internal` shim for row 6 (`kissat_calc_extend_cap`). -/
public theorem kissat_calc_extend_cap_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullCalcExtCapM5Spec a m Q X →
      Func.wp Γ kissat_calc_extend_cap_body a m Q X :=
  fun a m Q X h =>
    Proofs.Internal.kissat_calc_extend_cap_wp Γ a m Q X (fullCalcExtCapM5Spec_le_kissat a m Q X h)

/-- `Proof.Internal` shim for row 7 (`kissat_calc_scratch_cap`). -/
public theorem kissat_calc_scratch_cap_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullCalcScrCapM5Spec a m Q X →
      Func.wp Γ kissat_calc_scratch_cap_body a m Q X :=
  fun a m Q X h =>
    Proofs.Internal.kissat_calc_scratch_cap_wp Γ a m Q X (fullCalcScrCapM5Spec_le_kissat a m Q X h)

/-- `Proof.Internal` shim for row 3 (`kissat_init_ptrs`). -/
public theorem kissat_init_ptrs_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullInitPtrsSpec a m Q X →
      Func.wp Γ kissat_init_ptrs_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, ⟨⟩⟩ m Q X ⟨ws, R, rfl, hws, hmax, _, hm, hQ⟩
  obtain ⟨hd, htl⟩ : ∃ hd : FullHdr, hdrWords140 hd = ws :=
    ⟨hdrOfDimacsTail dummyDimacs ws, (hdrOfDimacsTail_d (d := dummyDimacs) hws).2⟩
  rw [← htl] at hm
  refine kissat_init_ptrs_wp_gen Γ hd hp hp max_v m R Q X hmax hm
    fun m' hpost => ?_
  let ws' := hdrWords140 (initPtrsUpd hd hp max_v.toNat)
  refine hQ ws' m' (hdrWords140_len _) (fun c hc hmv => ?_) (fun i hi => ?_) hpost
  · simp only [ws']
    repeat' first
      | rw [hdrWords140_lt35 _ (by omega)] | rw [hdrWords140_lt70 _ (by omega) (by omega)]
      | rw [hdrWords140_lt105 _ (by omega) (by omega)] | rw [hdrWords140_ge105 _ (by omega)]
    simp only [hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    dsimp only [initPtrsUpd, FullCfg.pVals, FullCfg.pWalkVals, FullCfg.pLitMark, FullCfg.pMark,
      FullCfg.pPhases, FullCfg.pPhasesTarget, FullCfg.pPhasesBest, FullCfg.pWalkBest,
      FullCfg.pFlags, FullCfg.pLevel, FullCfg.pReason, FullCfg.pTrail, FullCfg.pTrailPos,
      FullCfg.pTmp, FullCfg.pHeap, FullCfg.pPos, FullCfg.pMinClr, FullCfg.pShrinkStk,
      FullCfg.pQPrev, FullCfg.pQNext, FullCfg.pQStamp, FullCfg.pFrameTrail, FullCfg.pFrameDec,
      FullCfg.pWvec, FullCfg.pRepr, FullCfg.pWsort, FullCfg.pWorkStk1, FullCfg.pWorkStk2,
      FullCfg.pTarjanMark, FullCfg.pTarjanReach, FullCfg.pScore, FullCfg.pSimSig, FullCfg.pMinStk,
      FullCfg.pGlueUsed, FullCfg.pLastLearned, FullCfg.pArena, FullCfg.minDepth,
      Proof.Spec.fullMinDepthOf, Spec.Internal.fullMinDepthOf, Proof.Spec.u32FullBytes,
      Spec.Internal.u32FullBytes, Proof.Spec.valsBytes, Spec.Internal.valsBytes,
      Proof.Spec.markBytes, Spec.Internal.markBytes]
    rw [hc, hmv]; simp only [and_self]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [← htl]; simp only [ws']
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · repeat' first
        | rw [hdrWords140_lt35 _ (by omega)] | rw [hdrWords140_lt70 _ (by omega) (by omega)]
        | rw [hdrWords140_ge105 _ (by omega)]
      simp only [hdrChunkA, hdrChunkB, hdrChunkD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, initPtrsUpd]

private theorem tailChunk0_len (c : FullCfg) (s : FullState) :
    (HdrWordField.tailChunk0 c s).length = 35 := rfl
private theorem tailChunk1_len (c : FullCfg) (s : FullState) :
    (HdrWordField.tailChunk1 c s).length = 35 := rfl
private theorem tailChunk2_len (c : FullCfg) (s : FullState) :
    (HdrWordField.tailChunk2 c s).length = 35 := rfl

private theorem hdrTailWords_lt35 (c : FullCfg) (s : FullState) {i : Nat} (hi : i < 35) :
    (hdrTailWords c s)[i]? = (HdrWordField.tailChunk0 c s)[i]? := by
  rw [hdrTailWords, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [tailChunk0_len]; exact hi)]

private theorem hdrTailWords_lt70 (c : FullCfg) (s : FullState) {i : Nat}
    (h1 : 35 ≤ i) (h2 : i < 70) :
    (hdrTailWords c s)[i]? = (HdrWordField.tailChunk1 c s)[i - 35]? := by
  rw [hdrTailWords, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [tailChunk0_len]; exact h1), tailChunk0_len,
    List.getElem?_append_left (by rw [tailChunk1_len]; omega)]

private theorem hdrTailWords_lt105 (c : FullCfg) (s : FullState) {i : Nat}
    (h1 : 70 ≤ i) (h2 : i < 105) :
    (hdrTailWords c s)[i]? = (HdrWordField.tailChunk2 c s)[i - 70]? := by
  rw [hdrTailWords, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [tailChunk0_len]; omega), tailChunk0_len,
    List.getElem?_append_right (by rw [tailChunk1_len]; omega), tailChunk1_len,
    List.getElem?_append_left (by rw [tailChunk2_len]; omega), Nat.sub_sub]

private theorem hdrTailWords_ge105 (c : FullCfg) (s : FullState) {i : Nat} (h1 : 105 ≤ i) :
    (hdrTailWords c s)[i]? = (HdrWordField.tailChunk3 c s)[i - 105]? := by
  rw [hdrTailWords, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [tailChunk0_len]; omega), tailChunk0_len,
    List.getElem?_append_right (by rw [tailChunk1_len]; omega), tailChunk1_len,
    List.getElem?_append_right (by rw [tailChunk2_len]; omega), tailChunk2_len,
    Nat.sub_sub, Nat.sub_sub]

private def sInitHdr (c : FullCfg) (mv fuel : BitVec 64) : FullState :=
  { core :=
      { d_cur := 0#64, d_val := 0#64, cur_vars := c.mv, unassigned := 0#64, arena_len := 0,
        wlen := 1, wusable := 0#64, arena_garbage := 0#64, first_reducible := 0xFFFFFFFF#64,
        num_irred := 0#64, num_redundant := 0#64, num_binary := 0#64, unflushed := 0#64,
        probing := 0#64, trail_end := 0, propagated := 0, cur_level := 0, fuel := fuel,
        confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, confl_lit0 := 0#64, confl_lit1 := 0#64,
        tmp_cnt := 0, tmp_len := 0, min_clr_len := 0, min_clr_full := 0#64, oom := 0#64,
        dense_mode := 0#64, inconsistent := 0#64, vals := [], lit_mark := [], mrk := [],
        flags := [], lvl := [], rsns := [], trl := [], trail_pos := [], tmp := [], min_clr := [],
        frame_trail := [], frame_dec := [], wvec := [], repr := [], min_stk := [], arena := [],
        wstk := [] }
    scratch :=
      { heap_len := 0, scinc := 0x3FF0000000000000#64, rel_period := 1024#64,
        rel_limit := 1048576#64, rel_wait := 1024#64, rel_u := 1#64, rel_v := 1#64,
        rel_trigger := 0#64, conflicts := 0#64, learned_lits := 0#64, min_removed := 0#64,
        delayed_len := 0, stable := 0#64, switched := 0#64, mode_count := 0#64,
        mode_confl_lim := 1000#64, mode_tick_lim := 0#64, mode_saved_ticks := 0#64,
        search_ticks := 0#64, q_first := 0xFFFFFFFF#64, q_last := 0xFFFFFFFF#64,
        q_search_idx := 0xFFFFFFFF#64, q_search_stamp := 0#64, q_cur_stamp := 0#64,
        target_assigned := 0#64, best_assigned := 0#64, rephase_limit := 1000#64, rephased := 0#64,
        reduce_limit := 1000#64, reductions := 0#64, tier1 := 2#64, tier2 := 6#64, restarts := 0#64,
        restart_limit := 1#64, ema_fast_biased := 0#64, ema_fast_exp := 0x3FF0000000000000#64,
        ema_slow_biased := 0#64, ema_slow_exp := 0x3FF0000000000000#64, extend_len := 0,
        rng_state := 0x9E3779B97F4A7C15#64 ^^^ (mv + 1#64), chrono_levels := 100#64,
        otfs_cnt := 0#64, eager_sub_cnt := 0#64, probe_limit := 2000#64, probings := 0#64,
        elim_limit := 5000#64, eliminations := 0#64, elim_bound := 0#64, iterating := 0#64,
        hbr_cnt := 0#64, trans_cnt := 0#64, viv_cnt := 0#64, subst_cnt := 0#64, cong_cnt := 0#64,
        sweep_cnt := 0#64, bve_cnt := 0#64, bce_cnt := 0#64, bva_cnt := 0#64, walk_cnt_stat := 0#64,
        fwd_sub_cnt := 0#64, fwd_str_cnt := 0#64, ant_sz := 0#64, res_sz := 0#64, walk_vals := [],
        phases := [], phases_target := [], phases_best := [], walk_best := [], heap := [],
        pos := [],
        shrink_stk := [], q_prev := [], q_next := [], q_stamp := [], wsort := [], work_stk1 := [],
        work_stk2 := [], tarjan_mark := [], tarjan_reach := [], score := [], sim_sig := [],
        glue_used := [], last_learned := [], delayed := [], red_refs := [], extend_stk := [],
        scratch_buf := [] } }

@[expose] public def fullInitHdrPrefixSpec (d : KissatDimacs) : Spec [i64, i64, i64, i64] [] :=
  fun (h, mv, max_v, fuel, ()) m Q _ =>
    ∃ (c : FullCfg) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      h = c.hdr ∧ mv = BitVec.ofNat 64 c.mv ∧ max_v = BitVec.ofNat 64 c.max_vars ∧
      ws.length = 140 ∧
      (∀ (s0 : FullState),
        ∀ i ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22, 23, 24, 25, 26, 29, 41, 42, 43,
                44, 45, 46, 47, 48, 49, 50, 51, 52, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105,
                106, 107, 108, 109, 111, 112, 113],
          ws[i]? = (hdrTailWords c s0)[i]?) ∧
      (Eq (d.At h) ⋆ array64 (c.hdr + 32) ws ⋆ R) m ∧
      ∀ (s : FullState) m',
        s.core.cur_vars = c.mv → s.core.arena_len = 0 → s.core.wlen = 1 → s.core.trail_end = 0 →
        s.core.propagated = 0 → s.core.cur_level = 0 → s.core.tmp_len = 0 → s.core.fuel = fuel →
        s.core.unflushed = 0#64 → s.core.probing = 0#64 → s.core.min_clr_len = 0 →
        s.core.min_clr_full = 0#64 → s.core.oom = 0#64 → s.core.dense_mode = 0#64 →
        s.core.inconsistent = 0#64 → s.scratch.extend_len = 0 →
        (Eq (d.At h) ⋆ array64 (c.hdr + 32) (hdrTailWords c s) ⋆ R) m' → Q () m'

/-- `Proof.Internal` shim for row 4 (`kissat_init_header`). -/
public theorem kissat_init_header_shim (Γ : Env) :
    ∀ a m Q X, Proof.Internal.Spec.fullInitHdrSpec a m Q X →
      Func.wp Γ kissat_init_header_body a m Q X := by
  rintro ⟨hp, mv, max_v, fuel, ⟨⟩⟩ m Q X ⟨c, ws, R, rfl, hmv, hmax, hws, hagree, hm, hQ⟩
  obtain ⟨hd, htl⟩ : ∃ hd : FullHdr, hdrWords140 hd = ws :=
    ⟨hdrOfDimacsTail dummyDimacs ws, (hdrOfDimacsTail_d (d := dummyDimacs) hws).2⟩
  rw [← htl] at hm
  refine kissat_init_header_wp_gen Γ hd c.hdr mv max_v fuel m R Q X hm fun m' hpost => ?_
  let s := sInitHdr c mv fuel; let hd' := initHeaderUpd hd mv max_v fuel
  have hbva : max_v - mv = BitVec.ofNat 64 c.bva_cap := by
    have hmx := c.hmaxv; unfold dimacsBound at hmx
    have hsum : c.mv + c.bva_cap < 2 ^ 64 := by have := c.hbva; omega
    rw [hmax, hmv, c.hbva]; bv_omega
  let cfgIdxs : List Nat :=
    [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22, 23, 24, 25, 26, 29, 41, 42, 43, 44, 45, 46,
      47, 48, 49, 50, 51, 52, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
      111, 112, 113]
  have hcfg : ∀ i ∈ cfgIdxs, (hdrWords140 hd)[i]? = (hdrTailWords c s)[i]? := fun i hi => by
    rw [htl]; exact hagree s i hi
  have hcfgA (i : Nat) (h1 : i < 35) (h2 : i ∈ cfgIdxs := by decide) :
      (hdrChunkA hd)[i]? = (HdrWordField.tailChunk0 c s)[i]? := by
    have hg := hcfg i h2; rwa [hdrWords140_lt35 hd h1, hdrTailWords_lt35 c s h1] at hg
  have hcfgB (i : Nat) (h1 : 35 ≤ i) (h1' : i < 70) (h2 : i ∈ cfgIdxs := by decide) :
      (hdrChunkB hd)[i - 35]? = (HdrWordField.tailChunk1 c s)[i - 35]? := by
    have hg := hcfg i h2; rwa [hdrWords140_lt70 hd h1 h1', hdrTailWords_lt70 c s h1 h1'] at hg
  have hcfgC (i : Nat) (h1 : 70 ≤ i) (h1' : i < 105) (h2 : i ∈ cfgIdxs := by decide) :
      (hdrChunkC hd)[i - 70]? = (HdrWordField.tailChunk2 c s)[i - 70]? := by
    have hg := hcfg i h2; rwa [hdrWords140_lt105 hd h1 h1', hdrTailWords_lt105 c s h1 h1'] at hg
  have hcfgD (i : Nat) (h1 : 105 ≤ i) (h2 : i ∈ cfgIdxs := by decide) :
      (hdrChunkD hd)[i - 105]? = (HdrWordField.tailChunk3 c s)[i - 105]? := by
    have hg := hcfg i h2; rwa [hdrWords140_ge105 hd h1, hdrTailWords_ge105 c s h1] at hg
  have hA : hdrChunkA hd' = HdrWordField.tailChunk0 c s := by
    simp only [hdrChunkA, HdrWordField.tailChunk0, hd', initHeaderUpd, s, sInitHdr,
      List.cons.injEq, true_and, and_true]
    exact ⟨Option.some.inj (hcfgA 0 (by omega)), Option.some.inj (hcfgA 1 (by omega)),
      Option.some.inj (hcfgA 4 (by omega)), Option.some.inj (hcfgA 5 (by omega)),
      Option.some.inj (hcfgA 6 (by omega)), Option.some.inj (hcfgA 7 (by omega)),
      Option.some.inj (hcfgA 8 (by omega)), Option.some.inj (hcfgA 9 (by omega)),
      Option.some.inj (hcfgA 10 (by omega)), Option.some.inj (hcfgA 11 (by omega)),
      Option.some.inj (hcfgA 12 (by omega)), Option.some.inj (hcfgA 13 (by omega)),
      Option.some.inj (hcfgA 21 (by omega)), Option.some.inj (hcfgA 22 (by omega)),
      Option.some.inj (hcfgA 23 (by omega)), Option.some.inj (hcfgA 24 (by omega)),
      Option.some.inj (hcfgA 25 (by omega)), Option.some.inj (hcfgA 26 (by omega)),
      Option.some.inj (hcfgA 29 (by omega))⟩
  have hB : hdrChunkB hd' = HdrWordField.tailChunk1 c s := by
    simp only [hdrChunkB, HdrWordField.tailChunk1, hd', initHeaderUpd, s, sInitHdr,
      List.cons.injEq, true_and, and_true]
    exact ⟨Option.some.inj (hcfgB 41 (by omega) (by omega)),
      Option.some.inj (hcfgB 42 (by omega) (by omega)),
      Option.some.inj (hcfgB 43 (by omega) (by omega)),
      Option.some.inj (hcfgB 44 (by omega) (by omega)),
      Option.some.inj (hcfgB 45 (by omega) (by omega)),
      Option.some.inj (hcfgB 46 (by omega) (by omega)),
      Option.some.inj (hcfgB 47 (by omega) (by omega)),
      Option.some.inj (hcfgB 48 (by omega) (by omega)),
      Option.some.inj (hcfgB 49 (by omega) (by omega)),
      Option.some.inj (hcfgB 50 (by omega) (by omega)),
      Option.some.inj (hcfgB 51 (by omega) (by omega)),
      Option.some.inj (hcfgB 52 (by omega) (by omega))⟩
  have hC : hdrChunkC hd' = HdrWordField.tailChunk2 c s := by
    simp only [hdrChunkC, HdrWordField.tailChunk2, hd', initHeaderUpd, s, sInitHdr,
      List.cons.injEq, true_and, and_true]
    exact ⟨hmax, hmv, hbva, Option.some.inj (hcfgC 96 (by omega) (by omega)),
      Option.some.inj (hcfgC 97 (by omega) (by omega)),
      Option.some.inj (hcfgC 98 (by omega) (by omega)),
      Option.some.inj (hcfgC 99 (by omega) (by omega)),
      Option.some.inj (hcfgC 100 (by omega) (by omega)),
      Option.some.inj (hcfgC 101 (by omega) (by omega)),
      Option.some.inj (hcfgC 102 (by omega) (by omega)),
      Option.some.inj (hcfgC 103 (by omega) (by omega)),
      Option.some.inj (hcfgC 104 (by omega) (by omega))⟩
  have hD : hdrChunkD hd' = HdrWordField.tailChunk3 c s := by
    simp only [hdrChunkD, HdrWordField.tailChunk3, hd', initHeaderUpd, s, sInitHdr,
      List.cons.injEq, true_and, and_true]
    exact ⟨Option.some.inj (hcfgD 105 (by omega)), Option.some.inj (hcfgD 106 (by omega)),
      Option.some.inj (hcfgD 107 (by omega)), Option.some.inj (hcfgD 108 (by omega)),
      Option.some.inj (hcfgD 109 (by omega)), Option.some.inj (hcfgD 111 (by omega)),
      Option.some.inj (hcfgD 112 (by omega)), Option.some.inj (hcfgD 113 (by omega))⟩
  have htail : hdrWords140 hd' = hdrTailWords c s := by
    simp only [hdrWords140, hdrTailWords, hA, hB, hC, hD, List.append_assoc]
  exact hQ s m' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rw [← htail]; exact hpost)

private theorem arenasTailUpd_same (hd1 : FullHdr) (adyn : Nat) {i : Nat}
    (hi : i ∈ [4, 5, 6, 7, 8, 9, 10, 13, 21, 22, 23, 24, 25, 26, 29, 41, 42, 43, 44, 45, 46,
      47, 48, 50, 52, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 112, 113]) :
    (hdrWords140 (arenasTailUpd hd1 adyn))[i]? = (hdrWords140 hd1)[i]? := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · repeat' first
      | rw [hdrWords140_lt35 _ (by omega)] | rw [hdrWords140_lt70 _ (by omega) (by omega)]
      | rw [hdrWords140_lt105 _ (by omega) (by omega)] | rw [hdrWords140_ge105 _ (by omega)]
    simp only [hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_cons_succ, arenasTailUpd]

/-- `Proof.Internal` shim for row 8 (`kissat_init_arenas`). -/
public theorem kissat_init_arenas_shim (Γ : Env)
    (hPtrs : ∀ a m Q X, Proof.Internal.Spec.fullInitPtrsSpec a m Q X →
      Γ "kissat_init_ptrs" [i64, i64, i64] [] a m Q X) :
    ∀ a m Q X, Proof.Internal.Spec.fullInitArenasSpec a m Q X →
      Func.wp Γ kissat_init_arenas_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, avail_dyn, ⟨⟩⟩ m Q X
    ⟨ws, dcap, ecap, scap, R, rfl, hws, hmax, hdcap, hecap, hscap, h52, h109, h112, hfit, hm, hQ⟩
  obtain ⟨hd, htl⟩ : ∃ hd : FullHdr, hdrWords140 hd = ws :=
    ⟨hdrOfDimacsTail dummyDimacs ws, (hdrOfDimacsTail_d (d := dummyDimacs) hws).2⟩
  rw [← htl] at hm
  have hdel_eq : hd.delayed_cap = BitVec.ofNat 64 dcap := by
    have h0 : (hdrChunkB hd)[52 - 35]? = some (BitVec.ofNat 64 dcap) := by
      rw [← hdrWords140_lt70 hd (by omega) (by omega), htl]; exact h52
    exact Option.some.inj h0
  have hext_eq : hd.extend_cap = BitVec.ofNat 64 ecap := by
    have h0 : (hdrChunkD hd)[109 - 105]? = some (BitVec.ofNat 64 ecap) := by
      rw [← hdrWords140_ge105 hd (by omega), htl]; exact h109
    exact Option.some.inj h0
  have hscr_eq : hd.scratch_cap = BitVec.ofNat 64 scap := by
    have h0 : (hdrChunkD hd)[112 - 105]? = some (BitVec.ofNat 64 scap) := by
      rw [← hdrWords140_ge105 hd (by omega), htl]; exact h112
    exact Option.some.inj h0
  have hd_lt : hd.delayed_cap.toNat < dimacsBound := by
    have hb := hdcap; unfold dimacsBound at hb ⊢; rw [hdel_eq]; bv_omega
  have he_lt : hd.extend_cap.toNat < dimacsBound := by
    have hb := hecap; unfold dimacsBound at hb ⊢; rw [hext_eq]; bv_omega
  let P1 : FullHdr → Prop := fun hd1 =>
    let ws1 := hdrWords140 hd1
    hd1.scratch_cap = hd.scratch_cap ∧
    ∀ (c : FullCfg), c.hdr = hp → c.max_vars = max_v.toNat →
      ws1[4]? = some c.pVals ∧ ws1[5]? = some c.pMark ∧ ws1[6]? = some c.pLevel ∧
      ws1[7]? = some c.pReason ∧ ws1[8]? = some c.pTrail ∧ ws1[9]? = some c.pWvec ∧
      ws1[10]? = some c.pArena ∧ ws1[13]? = some c.pTmp ∧ ws1[21]? = some c.pHeap ∧
      ws1[22]? = some c.pPos ∧ ws1[23]? = some c.pScore ∧ ws1[24]? = some c.pPhases ∧
      ws1[25]? = some c.pMinStk ∧ ws1[26]? = some c.pMinClr ∧
      ws1[29]? = some (BitVec.ofNat 64 c.minDepth) ∧ ws1[41]? = some c.pTrailPos ∧
      ws1[42]? = some c.pQPrev ∧ ws1[43]? = some c.pQNext ∧ ws1[44]? = some c.pQStamp ∧
      ws1[45]? = some c.pPhasesTarget ∧ ws1[46]? = some c.pPhasesBest ∧
      ws1[47]? = some c.pWsort ∧ ws1[48]? = some c.pShrinkStk ∧ ws1[50]? = some c.pGlueUsed ∧
      ws1[96]? = some c.pFlags ∧ ws1[97]? = some c.pLitMark ∧ ws1[98]? = some c.pRepr ∧
      ws1[99]? = some c.pSimSig ∧ ws1[100]? = some c.pFrameTrail ∧
      ws1[101]? = some c.pFrameDec ∧ ws1[102]? = some c.pWorkStk1 ∧
      ws1[103]? = some c.pWorkStk2 ∧ ws1[104]? = some c.pTarjanMark ∧
      ws1[105]? = some c.pTarjanReach ∧ ws1[106]? = some c.pWalkVals ∧
      ws1[107]? = some c.pWalkBest ∧ ws1[113]? = some c.pLastLearned
  refine kissat_init_arenas_wp_gen Γ hd P1 hp hp max_v avail_dyn m R Q X
    (fun m0 Q0 X0 hm0 hQ0 => ?_) hmax hd_lt he_lt hm
    fun hd1 m' hp1 hdel1 hext1 hpost => ?_
  · refine hPtrs (hp, hp, max_v, ()) m0 Q0 X0
      ⟨hdrWords140 hd, R, rfl, hdrWords140_len hd, hmax, by omega, hm0,
        fun ws1 m1 hws1 hfields hpres hm1 => ?_⟩
    obtain ⟨_, htl1⟩ := hdrOfDimacsTail_d (d := dummyDimacs) hws1
    let hd1 := hdrOfDimacsTail dummyDimacs ws1
    have hdel1 : hd1.delayed_cap = hd.delayed_cap := by
      have hp52 := hpres 52 (by decide)
      rw [← htl1, hdrWords140_lt70 hd1 (by omega) (by omega),
        hdrWords140_lt70 hd (by omega) (by omega)] at hp52
      exact Option.some.inj hp52
    have hext1 : hd1.extend_cap = hd.extend_cap := by
      have hp109 := hpres 109 (by decide)
      rw [← htl1, hdrWords140_ge105 hd1 (by omega),
        hdrWords140_ge105 hd (by omega)] at hp109
      exact Option.some.inj hp109
    have hscr1 : hd1.scratch_cap = hd.scratch_cap := by
      have hp112 := hpres 112 (by decide)
      rw [← htl1, hdrWords140_ge105 hd1 (by omega),
        hdrWords140_ge105 hd (by omega)] at hp112
      exact Option.some.inj hp112
    exact hQ0 hd1 m1 ⟨hscr1, fun c hc hmv => by rw [htl1]; exact hfields c hc hmv⟩
      hdel1 hext1 (by rw [htl1]; exact hm1)
  · let ap := fullInitAp avail_dyn.toNat; let rp := fullInitRp avail_dyn.toNat
    let wp := fullInitWp avail_dyn.toNat; let hd2 := arenasTailUpd hd1 avail_dyn.toNat
    let ws' := hdrWords140 hd2
    have hap_rp : ap + rp ≤ avail_dyn.toNat / 8 := by
      have : ap ≤ (avail_dyn.toNat / 8 * 3) / 5 := Nat.min_le_left _ _
      dsimp [ap, rp]; unfold fullInitRp; omega
    have hap_b : 2 * ap < 2 * dimacsBound := by dsimp [ap]; unfold fullInitAp dimacsBound; omega
    have hwp_b : 2 * wp < 2 * dimacsBound := by dsimp [wp]; unfold fullInitWp dimacsBound; omega
    have hrp_b : 2 * rp < 2 * dimacsBound := by
      dsimp [rp]; unfold fullInitRp fullInitAp dimacsBound; omega
    refine hQ (2 * ap) (2 * wp) (2 * rp) ws' m' (hdrWords140_len hd2) hap_b hwp_b hrp_b
      (by dsimp [wp]; unfold fullInitWp; omega)
      (fun h40 => by dsimp [wp, rp, ap]; unfold fullInitWp fullInitRp fullInitAp; omega)
      (fun c hc hmv hac hwc hdc hrc hec hsc => ?_) hpost
    have hfields := hp1.2 c hc hmv
    have h10 : hd1.arena = c.pArena := by
      have h0 := hfields.2.2.2.2.2.2.1
      rw [hdrWords140_lt35 hd1 (by omega)] at h0
      exact Option.some.inj h0
    have hd1_del : hd1.delayed_cap = BitVec.ofNat 64 c.delayed_cap := by
      rw [hdel1, hdel_eq, hdc]
    have hd1_ext : hd1.extend_cap = BitVec.ofNat 64 c.extend_cap := by
      rw [hext1, hext_eq, hec]
    have hx2 (n : Nat) : (BitVec.ofNat 64 n <<< (2 : Nat) : BitVec 64) =
        BitVec.ofNat 64 (4 * n) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    have hmul12 : BitVec.ofNat 64 dcap * 12#64 = BitVec.ofNat 64 (12 * dcap) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]
    have hm2 (n : Nat) : 4 * (2 * n) = 8 * n := by omega
    have hsame (i : Nat) (hi : i ∈ [4, 5, 6, 7, 8, 9, 10, 13, 21, 22, 23, 24, 25, 26, 29, 41, 42,
        43, 44, 45, 46, 47, 48, 50, 52, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
        109, 112, 113] := by decide) :
        ws'[i]? = (hdrWords140 hd1)[i]? := arenasTailUpd_same hd1 avail_dyn.toNat hi
    have hw_mod : ws'[0]? = some (BitVec.ofNat 64 c.arena_cap) ∧
        ws'[1]? = some (BitVec.ofNat 64 c.wcap) ∧ ws'[11]? = some c.pWstk ∧
        ws'[12]? = some c.pDelayed ∧ ws'[49]? = some c.pRedRefs ∧
        ws'[51]? = some (BitVec.ofNat 64 c.red_cap) ∧
        ws'[52]? = some (BitVec.ofNat 64 c.delayed_cap) ∧
        ws'[108]? = some c.pExtendStk ∧ ws'[109]? = some (BitVec.ofNat 64 c.extend_cap) ∧
        ws'[111]? = some c.pScratchBuf ∧ ws'[112]? = some (BitVec.ofNat 64 c.scratch_cap) := by
      simp only [ws', hd2, arenasTailUpd]
      rw [hdrWords140_lt35 _ (by omega), hdrWords140_lt35 _ (by omega),
        hdrWords140_lt35 _ (by omega), hdrWords140_lt35 _ (by omega),
        hdrWords140_lt70 _ (by omega) (by omega), hdrWords140_lt70 _ (by omega) (by omega),
        hdrWords140_lt70 _ (by omega) (by omega), hdrWords140_ge105 _ (by omega),
        hdrWords140_ge105 _ (by omega), hdrWords140_ge105 _ (by omega),
        hdrWords140_ge105 _ (by omega)]
      simp only [hdrChunkA, hdrChunkB, hdrChunkD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq]
      dsimp only [ap, rp, wp, FullCfg.pWstk, FullCfg.pDelayed, FullCfg.pRedRefs,
        FullCfg.pExtendStk, FullCfg.pScratchBuf]
      rw [h10, hd1_del, hd1_ext, hp1.1, hscr_eq, hac, hwc, hdc, hrc, hec, hsc]
      dsimp only [ap, rp, wp]
      simp only [hx2, hmul12, hm2, and_self]
    refine ⟨hw_mod.1, hw_mod.2.1,
      (hsame 4).trans hfields.1, (hsame 5).trans hfields.2.1, (hsame 6).trans hfields.2.2.1,
      (hsame 7).trans hfields.2.2.2.1, (hsame 8).trans hfields.2.2.2.2.1,
      (hsame 9).trans hfields.2.2.2.2.2.1, (hsame 10).trans hfields.2.2.2.2.2.2.1,
      hw_mod.2.2.1, hw_mod.2.2.2.1,
      (hsame 13).trans hfields.2.2.2.2.2.2.2.1,
      (hsame 21).trans hfields.2.2.2.2.2.2.2.2.1,
      (hsame 22).trans hfields.2.2.2.2.2.2.2.2.2.1,
      (hsame 23).trans hfields.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 24).trans hfields.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 25).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 26).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 29).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 41).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 42).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 43).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 44).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 45).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 46).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 47).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 48).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hw_mod.2.2.2.2.1,
      (hsame 50).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hw_mod.2.2.2.2.2.1, hw_mod.2.2.2.2.2.2.1,
      (hsame 96).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 97).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 98).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 99).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 100).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 101).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 102).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 103).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 104).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 105).trans hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 106).trans
        hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsame 107).trans
        hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hw_mod.2.2.2.2.2.2.2.1, hw_mod.2.2.2.2.2.2.2.2.1,
      hw_mod.2.2.2.2.2.2.2.2.2.1, hw_mod.2.2.2.2.2.2.2.2.2.2,
      (hsame 113).trans
        hfields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end LeanQbe.T.Examples.Kissat.Proof.Internal.ShimInit