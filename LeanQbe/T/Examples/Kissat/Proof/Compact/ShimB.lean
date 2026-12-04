/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Compact.Inv
import LeanQbe.T.Examples.Kissat.Proof.Compact.ShimBBase
import LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_arena
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_assign_map
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_flush_trail
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_mark_live
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_record_extend
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compacting
import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_assign_map
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_binaries
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_flush_trail
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_mark_live
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_record_extend
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting

/-!
# Legacy-to-Canonical Spec Bridges for `Compact-B` (`Proof.Compact.ShimB`)

Bridges the remaining `8` `Kissat.Src.Compact` functions (`kissat_compacting`,
`kissat_compact_flush_trail`, `kissat_compact_mark_live`, `kissat_compact_assign_map`,
`kissat_compact_record_extend`, `kissat_compact_binaries`, `kissat_compact_arena`, and top-level
`kissat_compact`) from legacy `Proof.Compact.Spec` (`FullMem` / `FullM6HdrMem` +
`FullWitnessInv`) onto the canonical FrameCalc proofs in `Proofs.Compact.*`.

Zero `*_wp` public names per R10b, zero `public section`, zero direct `FullWitnessInv`
constructors (reuses `Proof.Dense.Shim.coreWitnessInv_{of,to}_legacy`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Compact.ShimB

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
open LeanQbe.T.Examples.Kissat.Proofs.Compact

/-! ## 1. Standalone `Compact-B` Bridges (`7` Functions) -/

/-- Legacy-contract bridge for `kissat_compacting`. -/
public theorem kissat_compacting_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactNeededSpec a m Q X →
      Func.wp Γ kissat_compacting_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, hcl_lt, hm, hQ⟩
  refine kissat_compacting_wp Γ (c.hdr, ()) m Q X ?_
  have hm_orig := hm
  rw [fullMem_carve_arrSet c s [] (by decide)] at hm
  simp only [ArrSet.nil, sep_emp, sep_assoc] at hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_lt : (toFullHdr c s).cur_vars.toNat < 2 ^ 60 := by
    rw [hcur.1]; have := hlen.core_ok.cur_vars_le; omega
  refine ⟨toFullHdr c s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ [])) (toArrVals s) ⋆ (c.pad ⋆ R),
    hcv_lt, hm, fun res hres => ?_⟩
  refine hQ (res, ()) s m hlen ⟨rfl, fun htr => ?_⟩ hm_orig
  · obtain ⟨hcl0, hdm0, hcv_pos, hun_lt, h10⟩ := hres htr
    have hcl_nat : s.core.cur_level = 0 := by
      have h0 : (BitVec.ofNat 64 s.core.cur_level).toNat = 0 := by
        change (toFullHdr c s).cur_level.toNat = 0; rw [hcl0]; rfl
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl_lt] at h0
    refine ⟨hcl_nat, hdm0, hcur.1 ▸ hcv_pos, hcur.1 ▸ hun_lt, hcur.1 ▸ h10⟩

/-- Legacy-contract bridge for `kissat_compact_flush_trail`. -/
public theorem kissat_compact_flush_trail_impl (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.Spec.flushTrailM6Spec) :
    ∀ a m Q X, Proof.Compact.Spec.compactFlushSpec a m Q X →
      Func.wp Γ kissat_compact_flush_trail_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext_ok, _, hinv, hm, hQ⟩
  let P_ex : FullState → FullHdr → Prop := fun s_ex _ => FullLitMarksClear c s_ex
  let F := denseExtraFrame c compactArrs P_ex
  have hFlush' : Γ.Has "kissat_flush_trail"
      (compactFlushSpecWith F compactArrs true M6ExtW2aRelLegacy) := by
    rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0
      ⟨h0, F0', ext0, vs0, R0, hreq0, hg0, hb0, hdc0, hlen0, ⟨F_cur0, hcw0⟩, hwat0, hnd0, hdm0, hm0,
        hQ0⟩
    obtain ⟨s_ex, s0, rfl, _, hmk_ex, hhdr0, hlen0_s, hel0, hin0, hout0,
      _, hal0, _, _, _, _, _, hcl0, _, hfl0, hdm0_s, _, _, _, _, _, hm_f⟩ :=
      reconstruct_denseM6 compactArrs_nodup compactArrs_min_stk hb0 hlen0 hm0
    have hcw0_s : CoreWitnessInv F0' F_cur0 (toFullHdr c s0) (toArrVals s0) := by
      rw [hhdr0]
      exact coreWitnessInv_congr_vals
        (hin0 .values (by decide)) (hin0 .level (by decide)) (hin0 .reason (by decide))
        (hin0 .trail (by decide)) (hin0 .trail_pos (by decide))
        (hin0 .frame_trail (by decide)) (hin0 .watch_vec (by decide))
        (hin0 .arena (by decide)) (hin0 .watch_stk (by decide)) hcw0
    have hwat0_s : DenseWatchLargeOk (toFullHdr c s0) (toArrVals s0) := by
      rw [hhdr0]
      exact Proofs.Dense.denseWatchLargeOk_congr hwat0 rfl rfl rfl rfl
        (hin0 .arena (by decide)) (hin0 .watch_vec (by decide))
        (hin0 .watch_stk (by decide))
    have hfd0_s : FrameDecOk (toFullHdr c s0) s0.core.frame_dec := by
      have hfd_eq : (toArrVals s0).frame_dec = vs0.frame_dec := hin0 .frame_dec (by decide)
      rw [hhdr0]; change FrameDecOk h0 (toArrVals s0).frame_dec; rw [hfd_eq]; exact hreq0.2.2.1
    have hcl0_nat : (toFullHdr c s0).cur_level.toNat = s0.core.cur_level := by
      rw [hhdr0, hcl0]
    have hw0_leg := coreWitnessInv_to_legacy hlen0_s hcl0_nat hfd0_s hcw0_s hwat0_s
    have hmk0 := fullLitMarksClear_of_extra (by decide) (by decide) hout0 hmk_ex
    have hnd0_s := fullArenaVarsNodup_compactArrs_to_legacy (hhdr0 ▸ hal0) hin0 hnd0
    have hll0_s := fullLastLearnedWf_compactArrs_to_legacy (hhdr0 ▸ hal0) hin0 hreq0.2.2.2.2.1
    have hm6_0 : FullM6HdrInv c F0' ext0 s0 :=
      ⟨hcfg, hg0.len, ⟨⟨hlen0_s, F_cur0, hw0_leg⟩, hmk0, hnd0_s, ⟨hll0_s, hel0⟩,
        hdm0_s.trans hdm0⟩⟩
    refine hFlush (c.hdr, ()) m0 Q0 X0 ⟨c, F0', ext0, s0, R0, rfl, hm6_0, hm_f, ?_⟩
    intro r ext' s' m' hext' hw2a' ⟨hcfg', hext_ok', hsp'⟩ hap' _ _ _ _ hr hcv' _ hfl' _
      h20' h1' _ hm'
    obtain ⟨F_cur', hlen', hw', hmk', hnd', ⟨hll', hel'⟩, hdm'⟩ := hsp'.exists_witness
    have hcur' := hdr_cur_toNat_eqs c s' hlen'
    have hcl_nat' := hdr_cur_level_toNat hlen' hw'.cur_level_le
    have hhdr_eq' : (toFullHdr c s0).CfgEq (toFullHdr c s') := rfl
    have hcv_bv' : (toFullHdr c s').cur_vars = h0.cur_vars := by
      rw [← hhdr0]; dsimp only [toFullHdr]; rw [hcv']
    have hel_bv' : (toFullHdr c s').extend_len.toNat ≤ (toFullHdr c s').extend_cap.toNat := by
      rw [hdr_extend_len_toNat hel', (hdr_cap_toNat_eqs c s').2.2.2.2.2.2.1]; exact hel'
    have h1_ok : r = 1#64 → (toFullHdr c s').cur_level = 0#64 ∧
        (toFullHdr c s').inconsistent = 0#64 := fun hr1 => by
      obtain ⟨hcl_z, _, _, _, hinc_z, _⟩ := h1' hr1
      refine ⟨by dsimp only [toFullHdr]; rw [hcl_z],
        by dsimp only [toFullHdr]; exact hinc_z⟩
    have hm_open' := open_denseM6 compactArrs_nodup hlen' hel' (P_ex := P_ex) hmk' hm'
    have har0 : s0.core.arena = vs0.arena := hin0 .arena (by decide)
    exact hQ0 r (toFullHdr c s') ext' (toArrVals s') m' ⟨hcfg', hext'⟩
      hw2a' ⟨hhdr0 ▸ hhdr_eq', hcv_bv', hel_bv'⟩
      (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' (by decide))
      ⟨F_cur', coreWitnessInv_of_legacy hlen' hw'⟩ (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
      (hcur'.2.1 ▸ arenaVarsNodup_of_legacy hnd')
      hdm' (by rw [hcur'.2.1, hap'.1, ← har0, ← hal0]; exact (arenaPermEq_of_legacy hap').1)
      trivial hr (by dsimp only [toFullHdr]; rw [← hhdr0]; exact hfl') h20' h1_ok
      (fun _ => ⟨hcur'.2.1 ▸ lastLearnedWf_of_legacy hll', frameDecOk_of_legacy hlen' hw'⟩)
      hm_open'
  obtain ⟨_, hw_orig⟩ := hinv.2.2.1.2
  obtain ⟨hm6g, hb, hlen_vs, hcw, hfd, hnd, hll, hdm, hmk, hlen_s, hel⟩ :=
    fullM6HdrInv_to_compact hinv
  have hcur := hdr_cur_toNat_eqs c s hlen_s
  have hm_open := open_denseM6 compactArrs_nodup hlen_s hel (P_ex := P_ex) hmk hm
  refine kissat_compact_flush_trail_wp_framed Γ F compactArrs true M6ExtW2aRelLegacy hFlush'
    (c.hdr, ()) m Q X
    ⟨toFullHdr c s, F0, ext, toArrVals s, R,
      ⟨⟨_, hcw⟩, denseWatchLargeOk_of_legacy hlen_s hw_orig.bcp_ok,
        hfd, hnd, hll, hdm, (compactHdrBounds_of_legacy hlen_s hel).extend_len_le⟩,
      hm6g, hb.dense, hb.delayed_cap_lt, hlen_vs, hcw,
      denseWatchLargeOk_of_legacy hlen_s hw_orig.bcp_ok, hnd, hdm, hm_open, ?_⟩
  intro r h' ext' vs' m' hg' hw2a' ⟨hcfg_rel, hcv', hel'⟩ hb' hlen' ⟨F_cur', hcw'⟩
    hwat' hnd' hdm' _ _ hr hfu' h20' h1' hnw' hm'
  have ⟨hll', hfd'⟩ := hnw' rfl
  obtain ⟨s_ex', s', _, _, hmk_ex', hhdr', hlen_s', hel_le', hin', hout',
    hcv_s', hal_s', _, _, _, _, _, hcl_s', _, hfl_s', hdm_s', _, _, _, _, _, hm_f'⟩ :=
    reconstruct_denseM6 compactArrs_nodup compactArrs_min_stk hb' hlen' hm'
  have hinv' := fullM6HdrInv_of_compact hcfg hg'.len hlen_s' hhdr' hcl_s' hel_le'
    hin' hout' hmk_ex' hcw' hwat' hfd' hnd' hll' hdm'
  have hcl_nat' : s'.core.cur_level = 0 → s'.core.cur_level = 0 := id
  have hok_post : r = 1#64 → s'.core.cur_level = 0 ∧ s'.core.inconsistent = 0#64 := fun hr1 => by
    obtain ⟨hcl0, hinc0⟩ := h1' hr1
    have hcl_n : s'.core.cur_level = 0 := by
      rw [hcl_s', hcl0]; rfl
    have hinc_s : s'.core.inconsistent = 0#64 := by
      have h0 : s'.core.inconsistent = h'.inconsistent := by
        rw [← hhdr']; rfl
      rw [h0, hinc0]
    exact ⟨hcl_n, hinc_s⟩
  refine hQ (r, ()) ext' s' m' hg'.len hw2a' hlen_s'
    ⟨hinv', hr, ?_, ?_, h20', hok_post⟩ hm_f'
  · rw [hcv_s', hcv', hcur.1]
  · rw [← hhdr'] at hfu'; exact hfu'

/-- Legacy-contract bridge for `kissat_compact_mark_live`. -/
public theorem kissat_compact_mark_live_impl (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactMarkLiveSpec a m Q X →
      Func.wp Γ kissat_compact_mark_live_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur⟩, R, rfl, _, hsp, hm, hQ⟩
  obtain ⟨hlen, hw, hmk, hnd, ⟨hll, hel⟩, hdm⟩ := hsp
  have hb := denseHdrBounds_of_legacy hlen
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hwat : Spec.Dense.WatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
      s.core.arena s.core.wvec s.core.wstk := by
    have hm0 := modeWatchesInv_of_legacy hw.watches
    simp only [Spec.Dense.ModeWatchesInv, hdm, ↓reduceIte] at hm0
    exact hm0
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hml_ok : CompactMarkLiveOk (toFullHdr c s) s.core.vals s.core.flags s.core.wvec
      s.core.wstk s.core.arena s.scratch.work_stk1 :=
    ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
     hb.wlen_le, hlen.core_ok.vals_len.trans (by rw [hmv]),
     hlen.core_ok.flags_len.trans hmv.symm, hlen.core_ok.wvec_len.trans (by rw [hmv]),
     hlen.core_ok.wstk_len_arr.trans hwc.symm, hlen.core_ok.arena_len_arr.trans hac.symm,
     hlen.scratch_ok.work_stk1_len.trans (by rw [hmv]),
     fun l hl => hcur.2.2.1 ▸ hwat.layout.bounds l (hcur.1 ▸ hl)⟩
  let sub : List ArrayFieldTag := [.values, .flags, .watch_vec, .watch_stk, .arena, .work_stk1]
  rw [fullMem_carve_arrSet c s sub (by decide)] at hm
  simp only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  refine kissat_compact_mark_live_wp Γ hNext (c.hdr, ()) m Q X
    ⟨toFullHdr c s, s.core.vals, s.core.flags, s.core.wvec, s.core.wstk, s.core.arena,
      s.scratch.work_stk1, ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub))
        (toArrVals s) ⋆ c.pad ⋆ R,
      hml_ok, sep_cast hm (by ac_rfl), fun ws1' m' hws1' hm' => ?_⟩
  let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
     { hlen.scratch_ok with work_stk1_len := hws1'.trans hlen.scratch_ok.work_stk1_len }⟩
  have hmod' : ScratchModifies [.work_stk1] s s' := fun f hf => by
    cases f with
    | work_stk1 => exact absurd (by decide) hf
    | _ => rfl
  have hhdr' : toFullHdr c s' = toFullHdr c s := rfl
  have hsp' : FullSparseInvW c F0 F_cur s' := ⟨hlen', hw, hmk, hnd, ⟨hll, hel⟩, hdm⟩
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' sub (by decide), hhdr']
    have hrest :
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s') =
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) :=
      ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ sub := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]
    simpa only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, toArrVals, s'] using hm'
  exact hQ () s' m' hlen' ⟨rfl, hmod', hsp'⟩ hm_out

/-- Legacy-contract bridge for `kissat_compact_assign_map`. -/
public theorem kissat_compact_assign_map_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactAssignMapSpec a m Q X →
      Func.wp Γ kissat_compact_assign_map_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, _, hm, hQ⟩
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hmv_cap := (hdr_cap_toNat_eqs c s).1
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have hok : CompactAssignMapOk (toFullHdr c s) s.core.vals s.scratch.work_stk1
      s.scratch.work_stk2 :=
    ⟨by rw [hcur.1]; omega,
     by rw [hcur.1, hlen.core_ok.vals_len]; omega, by rw [hlen.core_ok.vals_len]; omega,
     by rw [hcur.1, hlen.scratch_ok.work_stk1_len]; omega,
     by rw [hlen.scratch_ok.work_stk1_len]; omega,
     by rw [hcur.1, hlen.scratch_ok.work_stk2_len]; omega,
     by rw [hlen.scratch_ok.work_stk2_len]; omega⟩
  let sub : List ArrayFieldTag := [.values, .work_stk1, .work_stk2]
  rw [fullMem_carve_arrSet c s sub (by decide)] at hm
  simp only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  refine kissat_compact_assign_map_wp Γ (c.hdr, ()) m Q X
    ⟨toFullHdr c s, s.core.vals, s.scratch.work_stk1, s.scratch.work_stk2,
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad ⋆ R,
      hok, sep_cast hm (by ac_rfl),
      fun ncv ws1' ws2' m' hws1' hws2' hbij hm' => ?_⟩
  let s' : FullState :=
    { s with scratch := { s.scratch with work_stk1 := ws1', work_stk2 := ws2' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
     { hlen.scratch_ok with
       work_stk1_len := hws1'.trans hlen.scratch_ok.work_stk1_len
       work_stk2_len := hws2'.trans hlen.scratch_ok.work_stk2_len }⟩
  have hmod' : ScratchModifies [.work_stk1, .work_stk2] s s' := fun f hf => by
    cases f with
    | work_stk1 => exact absurd (by decide) hf
    | work_stk2 => exact absurd (by decide) hf
    | _ => rfl
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' sub (by decide)]
    have hrest :
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s') =
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) :=
      ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ sub := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    change (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub (toArrVals s') ⋆
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s') ⋆ c.pad ⋆ R) m'
    rw [hrest]
    simpa only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, toArrVals, s'] using hm'
  exact hQ (ncv, ()) s' m' hlen'
    ⟨rfl, hmod', hcur.1 ▸ compactBijOk_to_legacy hbij⟩ hm_out

/-- Legacy-contract bridge for `kissat_compact_record_extend`. -/
public theorem kissat_compact_record_extend_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactRecordExtSpec a m Q X →
      Func.wp Γ kissat_compact_record_extend_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨⟩, R, rfl, hlen, ⟨hcv_eq, hncv_le, hel_le⟩, hm, hQ⟩
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hec_cap := (hdr_cap_toNat_eqs c s).2.2.2.2.2.2.1
  have hmx := c.hmaxv; have hec := c.hext; unfold dimacsBound at hmx hec
  have hcv_bv : (toFullHdr c s).cur_vars = old_cv := by
    apply BitVec.eq_of_toNat_eq; rw [hcur.1, hcv_eq]
  have hok : CompactRecordExtOk (toFullHdr c s) old_cv ncv s.core.vals s.scratch.work_stk2
      s.scratch.extend_stk :=
    ⟨by rw [← hcv_eq]; have := hlen.core_ok.cur_vars_le; exact Nat.lt_of_le_of_lt this c.hmaxv,
     hec_cap.symm ▸ c.hext, hcv_bv, hncv_le,
     by rw [hdr_extend_len_toNat hel_le, hec_cap]; exact hel_le,
     by rw [← hcv_eq, hlen.core_ok.vals_len]; have := hlen.core_ok.cur_vars_le; omega,
     by rw [hlen.core_ok.vals_len]; omega,
     by rw [hlen.scratch_ok.work_stk2_len]; have := hlen.core_ok.cur_vars_le; omega,
     by rw [hlen.scratch_ok.work_stk2_len]; omega,
     hlen.scratch_ok.extend_stk_len.trans hec_cap.symm⟩
  let sub : List ArrayFieldTag := [.values, .work_stk2, .extend_stk]
  rw [fullMem_carve_arrSet c s sub (by decide)] at hm
  simp only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  refine kissat_compact_record_extend_wp Γ (c.hdr, old_cv, ncv, ()) m Q X
    ⟨toFullHdr c s, s.core.vals, s.scratch.work_stk2, s.scratch.extend_stk,
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad ⋆ R,
      hok, sep_cast hm (by ac_rfl),
      fun ok elen' extStk' m' hext' hel' hfalse hm' => ?_⟩
  let s' : FullState :=
    { s with scratch := { s.scratch with extend_len := elen'.toNat, extend_stk := extStk' } }
  have hel_nat' : elen'.toNat ≤ c.extend_cap := hec_cap ▸ hel'
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
     { hlen.scratch_ok with extend_stk_len := hext'.trans hlen.scratch_ok.extend_stk_len }⟩
  have hmod' : ScratchModifies [.extend_stk, .extend_len] s s' := fun f hf => by
    cases f with
    | extend_stk => exact absurd (by decide) hf
    | extend_len => exact absurd (by decide) hf
    | _ => rfl
  have hhdr' : toFullHdr c s' = (toFullHdr c s).set_extend_len elen' := by
    have hel_bv : BitVec.ofNat 64 elen'.toNat = elen' := by simp [BitVec.ofNat_toNat]
    cases s; simp only [s', toFullHdr, FullHdr.set_extend_len, hel_bv]
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' sub (by decide), hhdr']
    have hrest_h :
        ArrSet ((toFullHdr c s).set_extend_len elen') (ArrayFieldTag.all.filter (· ∉ sub))
          (toArrVals s') =
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) := by
      rw [ArrSet.congr_hdr (show (toFullHdr c s).CfgEq ((toFullHdr c s).set_extend_len elen')
        from rfl)]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ sub := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    have hsub_h :
        ArrSet ((toFullHdr c s).set_extend_len elen') sub (toArrVals s') =
        ArrSet (toFullHdr c s) sub (toArrVals s') :=
      ArrSet.congr_hdr rfl
    rw [hsub_h, hrest_h]
    simpa only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, toArrVals, s'] using hm'
  have hf_eq : ok = false → s' = s := fun hokf => by
    obtain ⟨hel_f, hext_f⟩ := hfalse hokf
    have hel_n : elen'.toNat = s.scratch.extend_len := by
      rw [hel_f]; exact hdr_extend_len_toNat hel_le
    dsimp only [s']; cases s with | mk k sc =>
    congr 1; dsimp only at hel_n hext_f; cases sc; congr 1
  exact hQ (ok, ()) s' m' hlen' ⟨rfl, hmod', hel_nat', hf_eq⟩ hm_out

/-- Legacy-contract bridge for `kissat_compact_binaries`. -/
public theorem kissat_compact_binaries_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactBinsSpec a m Q X →
      Func.wp Γ kissat_compact_binaries_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨F0, F_cur⟩, R, rfl, _, ⟨hsp, hcv_eq, hncv_le, hbij⟩, hm, hQ⟩
  obtain ⟨hlen, hw, hmk, hnd, ⟨hll, hel⟩, hdm⟩ := hsp
  have hb := denseHdrBounds_of_legacy hlen
  have hcur := hdr_cur_toNat_eqs c s hlen
  obtain ⟨hmv, _, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hwat : Spec.Dense.WatchesInv F_cur old_cv.toNat s.core.arena_len s.core.wlen
      s.core.arena s.core.wvec s.core.wstk := by
    have hm0 := modeWatchesInv_of_legacy hw.watches
    simp only [Spec.Dense.ModeWatchesInv, hdm, ↓reduceIte] at hm0
    exact hcv_eq ▸ hm0
  have hcv_bv : (toFullHdr c s).cur_vars = old_cv := by
    apply BitVec.eq_of_toNat_eq; rw [hcur.1, hcv_eq]
  have hok : CompactBinsOk (toFullHdr c s) old_cv ncv s.core.vals s.scratch.work_stk1
      s.core.wvec s.core.wstk :=
    ⟨hb.max_vars_lt, hb.wcap_lt, hcv_bv, hb.cur_vars_le, hncv_le, hb.wlen_le,
     hlen.core_ok.vals_len.trans (by rw [hmv]),
     hlen.scratch_ok.work_stk1_len.trans (by rw [hmv]),
     hlen.core_ok.wvec_len.trans (by rw [hmv]),
     hlen.core_ok.wstk_len_arr.trans hwc.symm⟩
  let sub : List ArrayFieldTag := [.values, .work_stk1, .watch_vec, .watch_stk]
  rw [fullMem_carve_arrSet c s sub (by decide)] at hm
  simp only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  refine kissat_compact_binaries_wp Γ (c.hdr, old_cv, ncv, ()) m Q X
    ⟨toFullHdr c s, F_cur, s.scratch.work_stk2, s.core.vals, s.scratch.work_stk1,
      s.core.wvec, s.core.wstk,
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad ⋆ R,
      hok, compactBijOk_of_legacy hbij, ⟨s.core.arena_len, s.core.arena, hcur.2.2.1 ▸ hwat⟩,
      sep_cast hm (by ac_rfl), fun wu' nb' wvec' wstk' m' hwv' hws' hbin' hm' => ?_⟩
  let s' : FullState :=
    { s with core := { s.core with
        wvec := wvec', wstk := wstk', wusable := wu', num_binary := nb' } }
  have hlen' : s'.LengthsOk c :=
    ⟨{ hlen.core_ok with
       wvec_len := hwv'.trans hlen.core_ok.wvec_len
       wstk_len_arr := hws'.trans hlen.core_ok.wstk_len_arr }, hlen.scratch_ok⟩
  have hhdr' : toFullHdr c s' = ((toFullHdr c s).set_wusable wu').set_num_binary nb' := rfl
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' sub (by decide), hhdr']
    have hrest_h :
        ArrSet (((toFullHdr c s).set_wusable wu').set_num_binary nb')
          (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s') =
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) := by
      rw [ArrSet.congr_hdr rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ sub := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    have hsub_h :
        ArrSet (((toFullHdr c s).set_wusable wu').set_num_binary nb') sub (toArrVals s') =
        ArrSet (toFullHdr c s) sub (toArrVals s') := ArrSet.congr_hdr rfl
    rw [hsub_h, hrest_h]
    simpa only [sub, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, toArrVals, s'] using hm'
  exact hQ () s' m' hlen'
    ⟨rfl, compactUnmapBinsOk_to_legacy (by
      change Spec.Compact.CompactUnmapBinsOk ncv.toNat s.scratch.work_stk2 F_cur
        s.core.cur_vars s.core.wlen wvec' wstk'
      rw [hcv_eq, ← hcur.2.2.1]; exact hbin')⟩ hm_out

/-- Legacy-contract bridge for `kissat_compact_arena`. -/
public theorem kissat_compact_arena_impl (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactArenaSpec a m Q X →
      Func.wp Γ kissat_compact_arena_body a m Q X := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur, ncv⟩, R, rfl, hlen, hpre, hm, hQ⟩
  let F : BitVec 64 → FullHdr → Mem 64 → Prop := fun hp0 h0 m0 =>
    hp0 = c.hdr ∧ (toFullHdr c s).CfgEq h0 ∧
    h0.tmp_len = (toFullHdr c s).tmp_len ∧ h0.min_clr_len = (toFullHdr c s).min_clr_len ∧
    h0.cur_vars = (toFullHdr c s).cur_vars ∧ h0.trail_end = (toFullHdr c s).trail_end ∧
    h0.propagated = (toFullHdr c s).propagated ∧
    (ArrSet h0 (denseExtraTags compactArenaArrs) (toArrVals s) ⋆ c.pad) m0
  have hF : CompactFrameOk F := by
    rintro hp0 h1 h2 m0 ⟨hc, htl, hmc, hcv, hte, hpr, _⟩
      ⟨rfl, hc1, htl1, hmc1, hcv1, hte1, hpr1, hm_r⟩
    rw [ArrSet.congr_hdr hc] at hm_r
    exact ⟨rfl, hc1.trans hc, htl ▸ htl1, hmc ▸ hmc1, hcv ▸ hcv1, hte ▸ hte1, hpr ▸ hpr1, hm_r⟩
  have hpush' : Γ.Has "kissat_push_watch" (Proofs.Dense.pushWatchSpecWith compactArenaArrs F) := by
    rintro ⟨hp0, lit, w0, w1, cnt, ⟨⟩⟩ m0 Q0 X0
      ⟨h0, vs0, R0, hmv0, hac0, hwc0, hcv0, hal0, hwl0, hlen0, hlay0, hc1, hc2, hm0, hQ0⟩
    rw [sep_iff] at hm0; rcases hm0 with ⟨m123, m4, hu1, hd1, hm123, hm4⟩
    rw [sep_iff] at hm123; rcases hm123 with ⟨m12, m3, hu2, hd2, hm12, hP3⟩
    rcases hP3 with ⟨rfl, hc0, htl0, hmc0, hcv_e0, hte_e0, hpr_e0, hm3⟩
    have hb_s0 := denseHdrBounds_of_legacy hlen
    have hb0 : DenseHdrBounds h0 :=
      ⟨hmv0, hac0, hwc0, hcv0, hal0, hwl0,
       by rw [hte_e0, hcv_e0]; exact hb_s0.trail_end_le,
       by rw [hpr_e0, hte_e0]; exact hb_s0.propagated_le⟩
    have hm_flat : (Eq (h0.At c.hdr) ⋆ ArrSet h0 compactArenaArrs vs0 ⋆
        (ArrSet h0 (denseExtraTags compactArenaArrs) (toArrVals s) ⋆ c.pad) ⋆ R0) m0 :=
      sep_iff.mpr ⟨m123, m4, hu1, hd1, sep_iff.mpr ⟨m12, m3, hu2, hd2, hm12, hm3⟩, hm4⟩
    obtain ⟨s_cur, hhdr0, hlen_cur, hin0, hout0, hm_f0⟩ :=
      reconstruct_arenaMem hlen hb0 hlen0 rfl hc0 htl0 hmc0 hcv_e0 hte_e0 hpr_e0 hm_flat
    have hcur_c := hdr_cur_toNat_eqs c s_cur hlen_cur
    have hcv_c : s_cur.core.cur_vars = h0.cur_vars.toNat := hhdr0 ▸ hcur_c.1.symm
    have hwl_c : s_cur.core.wlen = h0.wlen.toNat := hhdr0 ▸ hcur_c.2.2.1.symm
    have hlay_c : Proof.Spec.WatchStackLayout s_cur.core := by
      have hwv : s_cur.core.wvec = vs0.watch_vec := hin0 .watch_vec (by decide)
      have hws : s_cur.core.wstk = vs0.watch_stk := hin0 .watch_stk (by decide)
      exact watchStackLayout_to_legacy (by rw [hcv_c, hwl_c, hwv, hws]; exact hlay0)
    refine hPush (c.hdr, lit, w0, w1, cnt, ()) m0 Q0 X0
      ⟨c, s_cur, R0, rfl, hlen_cur, hlay_c, hc1, hc2, hm_f0, ?_⟩
    intro ok wvec' wstk' wlen' wu' wsort' m' s' hlen' hlay' hoth honT honF hm'
    let wlen'_bv := BitVec.ofNat 64 wlen'
    have hwc_c := c.hwcap; unfold dimacsBound at hwc_c
    have hwlen'_n : wlen'_bv.toNat = wlen' := by
      have hwle : wlen' ≤ c.wcap := hlen'.core_ok.wlen_le
      exact ofNat64_toNat_of_lt (by omega)
    have hhdr' : toFullHdr c s' = (h0.set_wlen wlen'_bv).set_wusable wu' := by
      rw [← hhdr0]; cases s_cur; rfl
    have hcap' := hdr_cap_toNat_eqs c s'
    have hmv_eq : h0.max_vars.toNat = c.max_vars := by rw [← hhdr0]; exact hcap'.1
    have hwc_eq : h0.wcap.toNat = c.wcap := by rw [← hhdr0]; exact hcap'.2.2.1
    have hwv_eq : s_cur.core.wvec = vs0.watch_vec := hin0 .watch_vec (by decide)
    have hws_eq : s_cur.core.wstk = vs0.watch_stk := hin0 .watch_stk (by decide)
    have hpost : Proofs.Dense.PushWatchPost h0 vs0.watch_vec vs0.watch_stk lit w0 w1 cnt ok
        wlen'_bv wvec' wstk' wsort' := by
      refine ⟨by rw [hwlen'_n, hwc_eq]; exact hlen'.core_ok.wlen_le,
        hlen'.core_ok.wvec_len.trans (by rw [hmv_eq]),
        hlen'.core_ok.wstk_len_arr.trans hwc_eq.symm,
        hlen'.scratch_ok.wsort_len.trans (by rw [hmv_eq]),
        by rw [← hcv_c, hwlen'_n]; exact watchStackLayout_of_legacy hlay',
        fun l hl hne => by
          have hx := hoth l (hcv_c.symm ▸ hl) hne
          simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
            fullWatchOffCore, fullWatchSizeCore, s', hwv_eq, hws_eq] using hx,
        fun ht => by
          have hx := honT ht
          simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
            fullWatchOffCore, fullWatchSizeCore, s', hcv_c, hwv_eq, hws_eq] using hx,
        fun hf hl => by
          have hx := (honF hf).1 (hcv_c.symm ▸ hl)
          simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
            fullWatchOffCore, fullWatchSizeCore, s', hcv_c, hwv_eq, hws_eq] using hx⟩
    have hm_open' : (Eq ((toFullHdr c s').At c.hdr) ⋆
        ArrSet (toFullHdr c s') compactArenaArrs
          { vs0 with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } ⋆
        F c.hdr (toFullHdr c s') ⋆ R0) m' := by
      rw [fullMem_carve_arrSet c s' compactArenaArrs compactArenaArrs_nodup] at hm'
      have ha1 : ArrSet (toFullHdr c s') compactArenaArrs (toArrVals s') =
          ArrSet (toFullHdr c s') compactArenaArrs
            { vs0 with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
        ArrSet.congr_vals fun a ha => by
          cases a with
          | watch_vec | watch_stk | wsort => rfl
          | arena | values | work_stk1 | last_learned => exact hin0 _ ha
          | _ => exact absurd ha (by decide)
      have ha2 : ArrSet (toFullHdr c s') (denseExtraTags compactArenaArrs) (toArrVals s') =
          ArrSet (toFullHdr c s') (denseExtraTags compactArenaArrs) (toArrVals s) :=
        ArrSet.congr_vals fun a ha => by
          have hna : a ∉ compactArenaArrs := by
            simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
          have hx : (toArrVals s') a = (toArrVals s_cur) a := by
            cases a <;> first | rfl | exact absurd (by decide) hna
          exact hx.trans (hout0 a hna)
      change (Eq ((toFullHdr c s').At c.hdr) ⋆
        ArrSet (toFullHdr c s') compactArenaArrs (toArrVals s') ⋆
        ArrSet (toFullHdr c s') (denseExtraTags compactArenaArrs) (toArrVals s') ⋆
        c.pad ⋆ R0) m' at hm'
      rw [ha1, ha2] at hm'
      have hc' : (toFullHdr c s).CfgEq (toFullHdr c s') := rfl
      have htl' : (toFullHdr c s').tmp_len = (toFullHdr c s).tmp_len := by rw [hhdr']; exact htl0
      have hmc' : (toFullHdr c s').min_clr_len = (toFullHdr c s).min_clr_len := by
        rw [hhdr']; exact hmc0
      have hcv' : (toFullHdr c s').cur_vars = (toFullHdr c s).cur_vars := by
        rw [hhdr']; exact hcv_e0
      have hte' : (toFullHdr c s').trail_end = (toFullHdr c s).trail_end := by
        rw [hhdr']; exact hte_e0
      have hpr' : (toFullHdr c s').propagated = (toFullHdr c s).propagated := by
        rw [hhdr']; exact hpr_e0
      have hm_sw : ((Eq ((toFullHdr c s').At c.hdr) ⋆
          ArrSet (toFullHdr c s') compactArenaArrs
            { vs0 with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }) ⋆
          (ArrSet (toFullHdr c s') (denseExtraTags compactArenaArrs) (toArrVals s) ⋆ c.pad) ⋆
          R0) m' := by simpa only [denseExtraTags, sep_assoc] using hm'
      have hm_mid : ((Eq ((toFullHdr c s').At c.hdr) ⋆
          ArrSet (toFullHdr c s') compactArenaArrs
            { vs0 with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }) ⋆
          F c.hdr (toFullHdr c s') ⋆ R0) m' :=
        sep_mono (fun _ h1 => sep_mono_r (fun _ h2 =>
          ⟨rfl, hc', htl', hmc', hcv', hte', hpr', h2⟩) h1) hm_sw
      simpa only [sep_assoc] using hm_mid
    rw [hhdr'] at hm_open'
    exact hQ0 ok wlen'_bv wu' wvec' wstk' wsort' m' hpost hm_open'
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hcap := hdr_cap_toNat_eqs c s
  have hb := denseHdrBounds_of_legacy hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hpre.root_level]
  have hcv_bv : (toFullHdr c s).cur_vars = old_cv := by
    apply BitVec.eq_of_toNat_eq; rw [hcur.1, hpre.cur_vars_eq]
  have hpre_c : Spec.Compact.CompactArenaPre F0 F_cur ncv s.scratch.work_stk2 (toFullHdr c s)
      old_cv s.core.arena s.core.vals s.scratch.work_stk1 s.core.wvec s.core.wstk
      s.scratch.last_learned s.scratch.wsort :=
    ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hcv_bv, hb.cur_vars_le, hb.arena_len_le,
     hb.wlen_le, hlen.core_ok.arena_len_arr.trans hcap.2.1.symm,
     hlen.core_ok.vals_len.trans (by rw [hcap.1]),
     hlen.scratch_ok.work_stk1_len.trans (by rw [hcap.1]),
     hlen.core_ok.wvec_len.trans (by rw [hcap.1]),
     hlen.core_ok.wstk_len_arr.trans hcap.2.2.1.symm,
     hlen.scratch_ok.last_learned_len,
     hlen.scratch_ok.wsort_len.trans (by rw [hcap.1]),
     hpre.cur_vars_eq ▸ hpre.ext_sound,
     by rw [hcur.2.1, ← hpre.cur_vars_eq]; exact arenaClausesInv_of_legacy hpre.arena_inv,
     hcur.2.1 ▸ arenaVarsNodup_of_legacy hpre.nodup, hpre.dense_zero, hcl_bv, hpre.ncv_le,
     compactBijOk_of_legacy hpre.bij, hpre.vals_tri, hpre.false_entails,
     (by
       have hbn := compactUnmapBinsOk_of_legacy hpre.bins_ok
       rw [hpre.cur_vars_eq, ← hcur.2.2.1] at hbn
       exact hbn)⟩
  rw [fullMem_carve_arrSet c s compactArenaArrs compactArenaArrs_nodup] at hm
  have hm_open : (Eq ((toFullHdr c s).At c.hdr) ⋆
      array (t := i32) (toFullHdr c s).arena s.core.arena ⋆
      array (t := i8) (toFullHdr c s).values s.core.vals ⋆
      array (t := i32) (toFullHdr c s).work_stk1 s.scratch.work_stk1 ⋆
      array (t := i32) (toFullHdr c s).watch_vec s.core.wvec ⋆
      array (t := i32) (toFullHdr c s).watch_stk s.core.wstk ⋆
      array (t := i32) (toFullHdr c s).last_learned s.scratch.last_learned ⋆
      array (t := i32) (toFullHdr c s).wsort s.scratch.wsort ⋆
      F c.hdr (toFullHdr c s) ⋆ R) m := by
    have hm0 : ((Eq ((toFullHdr c s).At c.hdr) ⋆
        ArrSet (toFullHdr c s) compactArenaArrs (toArrVals s)) ⋆
        ((ArrSet (toFullHdr c s) (denseExtraTags compactArenaArrs) (toArrVals s) ⋆ c.pad) ⋆
          R)) m := by simpa only [denseExtraTags, sep_assoc] using hm
    have hm1 : ((Eq ((toFullHdr c s).At c.hdr) ⋆
        ArrSet (toFullHdr c s) compactArenaArrs (toArrVals s)) ⋆
        (F c.hdr (toFullHdr c s) ⋆ R)) m :=
      sep_mono_r (fun _ => sep_mono (fun _ h2 =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2⟩)) hm0
    simpa only [compactArenaArrs, ArrSet.cons, ArrSet.nil, arrAtom, toArrVals, sep_emp,
      sep_assoc] using hm1
  refine kissat_compact_arena_wp_framed Γ F hF hNext hpush' (c.hdr, old_cv, ()) m Q X
    ⟨toFullHdr c s, F0, F_cur, ncv, s.scratch.work_stk2, s.core.arena, s.core.vals,
      s.scratch.work_stk1, s.core.wvec, s.core.wstk, s.scratch.last_learned, s.scratch.wsort, R,
      hpre_c, hm_open, ?_⟩
  intro ast al' fred' ni' nr' wl' wu' nb' oom' ar' wvec' wstk' ll' ws' m' h' hpost hm'
  let s' : FullState :=
    { s with
      core := { s.core with
        arena := ar', arena_len := al'.toNat, arena_garbage := 0#64, first_reducible := fred',
        num_irred := ni', num_redundant := nr', wvec := wvec', wstk := wstk', wlen := wl'.toNat,
        wusable := wu', num_binary := nb', oom := oom' }
      scratch := { s.scratch with last_learned := ll', wsort := ws' } }
  have hlen' : s'.LengthsOk c :=
    { core_ok :=
        { hlen.core_ok with
          arena_len_arr := hpost.ar_len.trans hlen.core_ok.arena_len_arr
          wvec_len := hpost.wvec_len.trans hlen.core_ok.wvec_len
          wstk_len_arr := hpost.wstk_len.trans hlen.core_ok.wstk_len_arr
          arena_len_le := hcap.2.1 ▸ hpost.al_le
          wlen_le := hcap.2.2.1 ▸ hpost.wl_le }
      scratch_ok :=
        { hlen.scratch_ok with
          last_learned_len := hpost.ll_len
          wsort_len := hpost.ws_len.trans hlen.scratch_ok.wsort_len } }
  have hhdr' : toFullHdr c s' = h' := by
    dsimp only [h']; unfold toFullHdr compactArenaUpdHdr
    simp only [s', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ha1 : ArrSet h' compactArenaArrs (toArrVals s') =
      (array (t := i32) (toFullHdr c s).arena ar' ⋆
       array (t := i8) (toFullHdr c s).values s.core.vals ⋆
       array (t := i32) (toFullHdr c s).work_stk1 s.scratch.work_stk1 ⋆
       array (t := i32) (toFullHdr c s).watch_vec wvec' ⋆
       array (t := i32) (toFullHdr c s).watch_stk wstk' ⋆
       array (t := i32) (toFullHdr c s).last_learned ll' ⋆
       array (t := i32) (toFullHdr c s).wsort ws') := by
    simp only [compactArenaArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
      toArrVals, s']
    rfl
  have ha2 : ArrSet h' (denseExtraTags compactArenaArrs) (toArrVals s') =
      ArrSet h' (denseExtraTags compactArenaArrs) (toArrVals s) := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hna : a ∉ compactArenaArrs := by
      simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    cases a <;> first | rfl | exact absurd (by decide) hna
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' compactArenaArrs compactArenaArrs_nodup, hhdr']
    change (Eq (h'.At c.hdr) ⋆ ArrSet h' compactArenaArrs (toArrVals s') ⋆
      ArrSet h' (denseExtraTags compactArenaArrs) (toArrVals s') ⋆ c.pad ⋆ R) m'
    rw [ha1, ha2]
    have hpeel := sep_mono (fun _ => sep_mono_r (fun _ (hF : F c.hdr h' _) =>
      hF.2.2.2.2.2.2.2)) hm'
    simpa only [denseExtraTags, sep_assoc] using hpeel
  have hrefs' := arenaClauseRefs_eq_legacy s'.core
  have hal_bv : (BitVec.ofNat 64 al'.toNat) = al' := by simp [BitVec.ofNat_toNat]
  have hwl_bv : (BitVec.ofNat 64 wl'.toNat) = wl' := by simp [BitVec.ofNat_toNat]
  have hpost_leg : Proof.Compact.Spec.CompactArenaPost F0 F_cur ncv s s' ast :=
    ⟨rfl, rfl, hpost.ret_cases, hpost.unsat_of_2, hpost.oom_of_3,
     compactUnmapBinsOk_to_legacy (by
       change Spec.Compact.CompactUnmapBinsOk ncv s.scratch.work_stk2 F_cur s.core.cur_vars
         wl'.toNat wvec' wstk'
       rw [hpre.cur_vars_eq]; exact hpost.bins_ok),
     ⟨hpost.arena_ok.len_ok,
      fun r hr => by
        simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using
          hpost.arena_ok.refs_wf r (hrefs'.symm ▸ hr),
      fun r hr => hpost.arena_ok.no_shrk r (hrefs'.symm ▸ hr),
      fun r hr => hpost.arena_ok.no_garb r (hrefs'.symm ▸ hr),
      fun r hr => hpost.arena_ok.srch_2 r (hrefs'.symm ▸ hr),
      fun r hr => hpost.arena_ok.lits_lt r (hrefs'.symm ▸ hr),
      fun r hr => hpost.arena_ok.nodup r (hrefs'.symm ▸ hr),
      fun r hr => hpost.arena_ok.entails r (hrefs'.symm ▸ hr)⟩,
     lastLearnedWf_to_legacy hpost.last_learned_wf⟩
  exact hQ (ast, ()) s' m' hlen' hpost_leg hm_out

/-! ## 3. Top-Level `kissat_compact` Adapter & Bridge -/

private theorem adapt_compactFlushCall {Γ : Env} (c0 : FullCfg)
    (hFl : Γ.Has "kissat_compact_flush_trail" Proof.Compact.Spec.compactFlushSpec) :
    Γ.Has "kissat_compact_flush_trail"
      (compactFlushCallSpecWith (compactExtraFrame c0) true M6ExtW2aRelLegacy) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hreq, hg, hb, hdc, hlen, ⟨F_cur, hcw⟩, hwat, hnd, hll, hdm, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    _, _, hcl_s, hm_f⟩ := reconstruct_compactM6 hb hlen hm
  have hinv := fullM6HdrInv_of_compact hcfg hg.len hlen_s hhdr hcl_s hel_le hin hout hmk_ex
    hcw hwat hreq.2.2.1 hnd hll hdm
  refine hFl (c.hdr, ()) m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hg.len, hlen_s, hinv, hm_f, ?_⟩
  intro ⟨r, ⟨⟩⟩ ext' s' m' _ hw2a' _ ⟨hinv', hr, hcv', hfl', h20', h1'⟩ hm'
  obtain ⟨_, hw_post⟩ := hinv'.2.2.1.2
  obtain ⟨hm6g', hb', hlen_vs', ⟨F_cur', hcw'⟩, hfd', hnd', hll', hdm', hmk', hlen_s', hel'⟩ :=
    fullM6HdrInv_to_compact hinv'
  have hopen' := open_compactM6 hcmp hcfg hlen_s' hel' hmk' hm'
  have hcv_bv' : (toFullHdr c s').cur_vars = h.cur_vars := by
    rw [← hhdr]; dsimp only [toFullHdr]; rw [hcv']
  have hel_bv' : (toFullHdr c s').extend_len.toNat ≤ (toFullHdr c s').extend_cap.toNat := by
    rw [hdr_extend_len_toNat hel', (hdr_cap_toNat_eqs c s').2.2.2.2.2.2.1]; exact hel'
  have h1_ok' : r = 1#64 → (toFullHdr c s').cur_level = 0#64 ∧
      (toFullHdr c s').inconsistent = 0#64 := fun hr1 => by
    obtain ⟨hcl_z, hinc_z⟩ := h1' hr1
    exact ⟨by dsimp only [toFullHdr]; rw [hcl_z], by dsimp only [toFullHdr]; exact hinc_z⟩
  rw [← hcmp.hdr] at hopen'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m' hm6g' hw2a'
    ⟨hhdr ▸ rfl, hcv_bv', hel_bv'⟩ hb'.dense hlen_vs' hfd' ⟨F_cur', hcw'⟩
    (denseWatchLargeOk_of_legacy hlen_s' hw_post.bcp_ok) hnd' hll' hdm' trivial hr
    (by dsimp only [toFullHdr]; rw [← hhdr]; exact hfl') h20' h1_ok' hopen'

private theorem adapt_compactMarkLiveCall {Γ : Env} (c0 : FullCfg)
    (hMk : Γ.Has "kissat_compact_mark_live" Proof.Compact.Spec.compactMarkLiveSpec) :
    Γ.Has "kissat_compact_mark_live"
      (compactMarkLiveCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hreq, hok, hlen, hm, hQ⟩
  have hte_pr := compactExtraFrame_te_pr hm
  have hb : DenseHdrBounds h :=
    ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
     hok.wlen_le, hte_pr.1, hte_pr.2⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, _, _, _, _, hcl_s, _, _, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_compact hb hlen hm
  obtain ⟨F0, F_cur, hcw⟩ := hreq.1
  have hcw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide))
      (hin .arena (by decide)) (hin .watch_stk (by decide)) hcw
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hreq.2.1 rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide))
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have h1 : (toArrVals s).frame_dec = vs.frame_dec := hin .frame_dec (by decide)
    rw [hhdr]; change FrameDecOk h (toArrVals s).frame_dec; rw [h1]; exact hreq.2.2.1
  have hw_s := coreWitnessInv_to_legacy hlen_s (by rw [hhdr, hcl_s]) hfd_s hcw_s hwat_s
  have hmk_s := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
  have hnd_s := fullArenaVarsNodup_compactArrs_to_legacy hal_s hin hreq.2.2.2.1
  have hll_s := fullLastLearnedWf_compactArrs_to_legacy hal_s hin hreq.2.2.2.2.1
  have hdm_s' : s.core.dense_mode = 0#64 := hdm_s.trans hreq.2.2.2.2.2.1
  have hsp : FullSparseInvW c F0 F_cur s :=
    ⟨hlen_s, hw_s, hmk_s, hnd_s, ⟨hll_s, hel_le⟩, hdm_s'⟩
  refine hMk (c.hdr, ()) m Q X ⟨c, s, (F0, F_cur), R, rfl, hlen_s, hsp, hm_f, ?_⟩
  intro ⟨⟩ s' m' hlen' ⟨hco, hmod, hsp'⟩ hm'
  have hhdr' : toFullHdr c s' = h := (toFullHdr_of_scratchMod_keep hco hel_le fun f h1 _ _ =>
    hmod f (fun hf => by rcases List.mem_singleton.mp hf with rfl; exact h1 rfl)).trans hhdr
  have hws1' : s'.scratch.work_stk1.length = vs.work_stk1.length := by
    have h0 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
    rw [← h0]; exact hlen'.scratch_ok.work_stk1_len.trans hlen_s.scratch_ok.work_stk1_len.symm
  have hel_eq' : s'.scratch.extend_len = s.scratch.extend_len := hmod .extend_len (by decide)
  have hopen' := open_compact hcmp hcfg hlen' (hel_eq' ▸ hel_le) hsp'.2.2.1 hm'
  have ha_eq : ArrSet h compactArrs (toArrVals s') =
      ArrSet h compactArrs { vs with work_stk1 := s'.scratch.work_stk1 } :=
    arrSet_of_scratchMod (skip := [.work_stk1]) hco hmod hin
      (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)
      (fun a _ hna => by cases a <;> first | exact absurd (by decide) hna | rfl)
      (by decide)
  rw [← hcmp.hdr, hhdr', ha_eq] at hopen'
  exact hQ s'.scratch.work_stk1 m' hws1' hopen'

private theorem adapt_compactAssignMapCall {Γ : Env} (c0 : FullCfg)
    (hMp : Γ.Has "kissat_compact_assign_map" Proof.Compact.Spec.compactAssignMapSpec) :
    Γ.Has "kissat_compact_assign_map"
      (compactAssignMapCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hok, hlen, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ := reconstruct_compact hb hlen hm
  refine hMp (c.hdr, ()) m Q X ⟨c, s, (), R, rfl, hlen_s, trivial, hm_f, ?_⟩
  intro ⟨ncv, ⟨⟩⟩ s' m' hlen' ⟨hco, hmod, hbij⟩ hm'
  have hhdr' : toFullHdr c s' = h := (toFullHdr_of_scratchMod_keep hco hel_le fun f h1 h2 _ =>
    hmod f (fun hf => by
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact h1 rfl
      · exact h2 (List.mem_singleton.mp hf'))).trans hhdr
  have hws1' : s'.scratch.work_stk1.length = vs.work_stk1.length := by
    have h0 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
    rw [← h0]; exact hlen'.scratch_ok.work_stk1_len.trans hlen_s.scratch_ok.work_stk1_len.symm
  have hws2' : s'.scratch.work_stk2.length = vs.work_stk2.length := by
    have h0 : s.scratch.work_stk2 = vs.work_stk2 := hin .work_stk2 (by decide)
    rw [← h0]; exact hlen'.scratch_ok.work_stk2_len.trans hlen_s.scratch_ok.work_stk2_len.symm
  have hel_eq' : s'.scratch.extend_len = s.scratch.extend_len := hmod .extend_len (by decide)
  have hmk_s' : FullLitMarksClear c s' := by
    have hmk' := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
    exact ⟨fun v hv => by rw [hco]; exact hmk'.1 v hv,
      fun l hl => by rw [hco]; exact hmk'.2 l hl⟩
  have hopen' := open_compact hcmp hcfg hlen' (hel_eq' ▸ hel_le) hmk_s' hm'
  have ha_eq : ArrSet h compactArrs (toArrVals s') =
      ArrSet h compactArrs
        { vs with work_stk1 := s'.scratch.work_stk1, work_stk2 := s'.scratch.work_stk2 } :=
    arrSet_of_scratchMod (skip := [.work_stk1, .work_stk2]) hco hmod hin
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · obtain rfl := List.mem_singleton.mp ha'; rfl)
      (fun a _ hna => by
        cases a <;> first | exact absurd (by decide) hna | rfl)
      (by decide)
  rw [← hcmp.hdr, hhdr', ha_eq] at hopen'
  have hv_s : s.core.vals = vs.values := hin .values (by decide)
  have hbij' := compactBijOk_of_legacy hbij
  rw [hcv_s, hv_s] at hbij'
  exact hQ ncv s'.scratch.work_stk1 s'.scratch.work_stk2 m' hws1' hws2' hbij' hopen'

private theorem adapt_compactRecordExtCall {Γ : Env} (c0 : FullCfg)
    (hRe : Γ.Has "kissat_compact_record_extend" Proof.Compact.Spec.compactRecordExtSpec) :
    Γ.Has "kissat_compact_record_extend"
      (compactRecordExtCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hok, hlen, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ := reconstruct_compact hb hlen hm
  have hcv_eq : s.core.cur_vars = old_cv.toNat := by rw [hcv_s, hok.cur_vars_eq]
  refine hRe (c.hdr, old_cv, ncv, ()) m Q X
    ⟨c, s, (), R, rfl, hlen_s, ⟨hcv_eq, hok.ncv_le, hel_le⟩, hm_f, ?_⟩
  intro ⟨ok, ⟨⟩⟩ s' m' hlen' ⟨hco, hmod, hel', hf_eq⟩ hm'
  let elen' := BitVec.ofNat 64 s'.scratch.extend_len
  have hhdr' : toFullHdr c s' = h.set_extend_len elen' := by
    rw [toFullHdr_of_scratchMod hco fun f _ _ h3 h4 =>
      hmod f (fun hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact h3 rfl
        · exact h4 (List.mem_singleton.mp hf')),
      hhdr]
  have hext' : s'.scratch.extend_stk.length = vs.extend_stk.length := by
    have h0 : s.scratch.extend_stk = vs.extend_stk := hin .extend_stk (by decide)
    rw [← h0]; exact hlen'.scratch_ok.extend_stk_len.trans hlen_s.scratch_ok.extend_stk_len.symm
  have hel_bv : elen'.toNat ≤ h.extend_cap.toNat := by
    have hel_bv' : elen'.toNat = s'.scratch.extend_len := hdr_extend_len_toNat hel'
    rw [hel_bv', ← hhdr, (hdr_cap_toNat_eqs c s).2.2.2.2.2.2.1]; exact hel'
  have hf' : ok = false → elen' = h.extend_len ∧ s'.scratch.extend_stk = vs.extend_stk := by
    intro hokf; obtain rfl := hf_eq hokf
    exact ⟨by dsimp only [elen']; rw [← hhdr]; rfl, hin .extend_stk (by decide)⟩
  have hmk_s' : FullLitMarksClear c s' := by
    have hmk' := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
    exact ⟨fun v hv => by rw [hco]; exact hmk'.1 v hv,
      fun l hl => by rw [hco]; exact hmk'.2 l hl⟩
  have hopen' := open_compact hcmp hcfg hlen' hel' hmk_s' hm'
  have ha_eq : ArrSet (h.set_extend_len elen') compactArrs (toArrVals s') =
      ArrSet (h.set_extend_len elen') compactArrs { vs with extend_stk := s'.scratch.extend_stk } :=
    arrSet_of_scratchMod (skip := [.extend_stk]) hco hmod hin
      (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)
      (fun a _ hna => by cases a <;> first | exact absurd (by decide) hna | rfl)
      (by decide)
  rw [← hcmp.hdr, hhdr', ha_eq] at hopen'
  exact hQ ok elen' s'.scratch.extend_stk m' hext' hel_bv hf' hopen'

private theorem adapt_compactBinsCall {Γ : Env} (c0 : FullCfg)
    (hBn : Γ.Has "kissat_compact_binaries" Proof.Compact.Spec.compactBinsSpec) :
    Γ.Has "kissat_compact_binaries"
      (compactBinsCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, F_cur, inv, vs, R, ⟨hinv_eq, hb, hbr, F0, hcw⟩, hok, hbij, hwat, hlen, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, hwl_s, _, _, _, _, hcl_s, _, _, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_compact hb hlen hm
  have hcw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide))
      (hin .arena (by decide)) (hin .watch_stk (by decide)) hcw
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hbr.2.1 rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide))
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have h1 : (toArrVals s).frame_dec = vs.frame_dec := hin .frame_dec (by decide)
    rw [hhdr]; change FrameDecOk h (toArrVals s).frame_dec; rw [h1]; exact hbr.2.2.1
  have hsp : FullSparseInvW c F0 F_cur s :=
    ⟨hlen_s, coreWitnessInv_to_legacy hlen_s (by rw [hhdr, hcl_s]) hfd_s hcw_s hwat_s,
     fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex,
     fullArenaVarsNodup_compactArrs_to_legacy hal_s hin hbr.2.2.2.1,
     ⟨fullLastLearnedWf_compactArrs_to_legacy hal_s hin hbr.2.2.2.2.1, hel_le⟩,
     hdm_s.trans hbr.2.2.2.2.2.1⟩
  have hbij_s : Proof.Compact.Spec.CompactBijOk old_cv.toNat ncv.toNat
      s.core.vals s.scratch.work_stk1 s.scratch.work_stk2 := by
    have hv : s.core.vals = vs.values := hin .values (by decide)
    have hw1 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
    have hw2 : s.scratch.work_stk2 = vs.work_stk2 := hin .work_stk2 (by decide)
    rw [hv, hw1, hw2, ← hinv_eq]; exact compactBijOk_to_legacy hbij
  have hcv_s_eq : s.core.cur_vars = old_cv.toNat := by rw [hcv_s, hok.cur_vars_eq]
  refine hBn (c.hdr, old_cv, ncv, ()) m Q X
    ⟨c, s, (F0, F_cur), R, rfl, hlen_s, ⟨hsp, hcv_s_eq, hok.ncv_le, hbij_s⟩, hm_f, ?_⟩
  intro ⟨⟩ s' m' hlen' ⟨hmod, hbin'⟩ hm'
  obtain ⟨hc_eq, hsc_eq⟩ := compactBinsMask_elim hmod
  have hhdr' : toFullHdr c s' =
      (h.set_wusable s'.core.wusable).set_num_binary s'.core.num_binary := by
    rw [← hhdr]
    rcases s with ⟨k1, sc1⟩; rcases s' with ⟨k2, sc2⟩
    dsimp only at hc_eq hsc_eq; conv => lhs; rw [hc_eq, hsc_eq]
    cases k1; cases k2; rfl
  have hwv' : s'.core.wvec.length = vs.watch_vec.length := by
    have h0 : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
    rw [← h0]; exact hlen'.core_ok.wvec_len.trans hlen_s.core_ok.wvec_len.symm
  have hws' : s'.core.wstk.length = vs.watch_stk.length := by
    have h0 : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
    rw [← h0]; exact hlen'.core_ok.wstk_len_arr.trans hlen_s.core_ok.wstk_len_arr.symm
  have hmk' : FullLitMarksClear c s' := by
    have hmk0 := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
    exact ⟨fun v hv => by rw [hc_eq]; exact hmk0.1 v hv,
      fun l hl => by rw [hc_eq]; exact hmk0.2 l hl⟩
  have hopen' := open_compact hcmp hcfg hlen' (hsc_eq ▸ hel_le) hmk' hm'
  have ha_eq : ArrSet ((h.set_wusable s'.core.wusable).set_num_binary s'.core.num_binary)
      compactArrs (toArrVals s') =
      ArrSet ((h.set_wusable s'.core.wusable).set_num_binary s'.core.num_binary) compactArrs
        { vs with watch_vec := s'.core.wvec, watch_stk := s'.core.wstk } := by
    refine ArrSet.congr_vals fun a ha => ?_
    change (toArrVals s') a = _
    cases a with
    | watch_vec | watch_stk => rfl
    | values | flags | level | reason | trail | trail_pos | frame_trail | frame_dec
    | arena =>
        have h0 := hin _ ha
        dsimp only [toArrVals, ArrVals.get] at h0 ⊢
        rw [← h0, hc_eq]; try rfl
    | _ =>
        have h0 := hin _ ha
        dsimp only [toArrVals, ArrVals.get] at h0 ⊢
        first | exact absurd ha (by decide) | (rw [← h0, hsc_eq]; try rfl)
  rw [← hcmp.hdr, hhdr', ha_eq] at hopen'
  have hbin_c : Spec.Compact.CompactUnmapBinsOk ncv.toNat inv F_cur old_cv.toNat h.wlen.toNat
      s'.core.wvec s'.core.wstk := by
    have hcv_k : s'.core.cur_vars = old_cv.toNat := by rw [hc_eq]; exact hcv_s_eq
    have hwl_k : s'.core.wlen = h.wlen.toNat := by rw [hc_eq]; exact hwl_s
    have hinv_k : s.scratch.work_stk2 = inv := (hin .work_stk2 (by decide)).trans hinv_eq.symm
    rw [← hcv_k, ← hwl_k, ← hinv_k]
    exact compactUnmapBinsOk_of_legacy hbin'
  exact hQ s'.core.wusable s'.core.num_binary s'.core.wvec s'.core.wstk m' hwv' hws' hbin_c
    hopen'

private theorem adapt_compactDefragCall {Γ : Env} (c0 : FullCfg)
    (hDf : Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec) :
    Γ.Has "kissat_defrag_vectors"
      (compactDefragCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hws_ok, hlay, hlen, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, hwl_s, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_compact hb hlen hm
  have hwv_s : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hws_s : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  have hlay_s : Proof.Spec.WatchStackLayout s.core :=
    watchStackLayout_to_legacy
      ⟨by rw [hwv_s, hcv_s, hwl_s]; exact hlay.bounds,
       by rw [hwv_s, hcv_s]; exact hlay.pos_off,
       by rw [hwv_s, hcv_s]; exact hlay.disjoint,
       by rw [hwv_s, hws_s, hcv_s]; exact hlay.no_sentinel⟩
  refine hDf (c.hdr, ()) m Q X ⟨c, s, R, rfl, hlen_s, hlay_s, hm_f, ?_⟩
  intro wvec' wstk' wlen' wsort' m' s' hlen' hlay' hnz hpres hm'
  let wlen'_bv := BitVec.ofNat 64 wlen'
  have hwc := c.hwcap; unfold dimacsBound at hwc
  have hwlen'_n : wlen'_bv.toNat = wlen' := by
    have hwle : wlen' ≤ c.wcap := hlen'.core_ok.wlen_le
    exact ofNat64_toNat_of_lt (by omega)
  have hhdr' : toFullHdr c s' = Proofs.Learn.defragHdr h wlen'_bv := by
    rw [← hhdr]; cases s with | mk k sc => cases k; cases sc; rfl
  have hcap := hdr_cap_toNat_eqs c s'
  have hmv_eq : (Proofs.Learn.defragHdr h wlen'_bv).max_vars.toNat = c.max_vars := by
    rw [← hhdr']; exact hcap.1
  have hwc_eq : (Proofs.Learn.defragHdr h wlen'_bv).wcap.toNat = c.wcap := by
    rw [← hhdr']; exact hcap.2.2.1
  have hws_ok' : Proofs.Learn.WatchSortLengthsOk (Proofs.Learn.defragHdr h wlen'_bv)
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
    ⟨hmv_eq.symm ▸ hws_ok.max_vars_lt, hwc_eq.symm ▸ hws_ok.wcap_lt,
     hws_ok.cur_vars_le, hwlen'_n.symm ▸ hwc_eq.symm ▸ hlen'.core_ok.wlen_le,
     hlen'.core_ok.wvec_len.trans (by rw [hmv_eq]),
     hlen'.core_ok.wstk_len_arr.trans hwc_eq.symm,
     hlen'.scratch_ok.wsort_len.trans (by rw [hmv_eq])⟩
  have hlay_c' :
      Proofs.Learn.WatchStackLayout (Proofs.Learn.defragHdr h wlen'_bv) wvec' wstk' := by
    have hx := watchStackLayout_of_legacy hlay'
    refine ⟨fun l hl => ?_, fun l hl hp0 => ?_, fun l1 l2 h1' h2' hne p1 p2 => ?_,
      fun l hl idx hi => ?_⟩
    · change Reduce.watchOff wvec' l + Reduce.watchSize wvec' l ≤ wlen'_bv.toNat
      rw [hwlen'_n]; exact hx.bounds l (hcv_s.symm ▸ hl)
    · exact hx.pos_off l (hcv_s.symm ▸ hl) hp0
    · exact hx.disjoint l1 l2 (hcv_s.symm ▸ h1') (hcv_s.symm ▸ h2') hne p1 p2
    · exact hx.no_sentinel l (hcv_s.symm ▸ hl) idx hi
  have hmk' : FullLitMarksClear c s' :=
    fullLitMarksClear_of_extra (as := compactArrs) (by decide) (by decide)
      (fun a ha => by cases a <;> first | exact absurd (by decide) ha | exact hout _ ha)
      hmk_ex
  have hopen' := open_compact hcmp hcfg hlen' hel_le hmk' hm'
  have ha_eq : ArrSet (Proofs.Learn.defragHdr h wlen'_bv) compactArrs (toArrVals s') =
      ArrSet (Proofs.Learn.defragHdr h wlen'_bv) compactArrs
        { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
    ArrSet.congr_vals fun a ha => by
      cases a with
      | watch_vec | watch_stk | wsort => rfl
      | _ => change (toArrVals s') _ = vs _; rw [← hin _ ha]; rfl
  rw [← hcmp.hdr, hhdr', ha_eq] at hopen'
  refine hQ wvec' wstk' wsort' wlen'_bv m' hws_ok' hlay_c'
    (fun hpos => hwlen'_n ▸ hnz (hwl_s ▸ hpos)) (fun l hl => ?_) hopen'
  have hpr := hpres l (hcv_s ▸ hl)
  simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
    fullWatchOffCore, fullWatchSizeCore, hwv_s, hws_s] using hpr

private theorem adapt_compactArenaCall {Γ : Env} (c0 : FullCfg)
    (hAr : Γ.Has "kissat_compact_arena" Proof.Compact.Spec.compactArenaSpec) :
    Γ.Has "kissat_compact_arena" (compactArenaCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, ncv, inv, vs, R, hinv_eq, hpre, hlen, hm, hQ⟩
  have hte_pr := compactExtraFrame_te_pr hm
  have hb : DenseHdrBounds h :=
    ⟨hpre.max_vars_lt, hpre.arena_cap_lt, hpre.wcap_lt, hpre.cur_vars_le, hpre.arena_len_le,
     hpre.wlen_le, hte_pr.1, hte_pr.2⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, _, _, _, _, hcl_s, _, _, _, _, _, _, _, _, hm_f⟩ := reconstruct_compact hb hlen hm
  have har_s : s.core.arena = vs.arena := hin .arena (by decide)
  have hvl_s : s.core.vals = vs.values := hin .values (by decide)
  have hws1_s : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  have hwv_s : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hws_s : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  have hll_s : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
  have hwsr_s : s.scratch.wsort = vs.wsort := hin .wsort (by decide)
  have hws2_s : s.scratch.work_stk2 = inv := (hin .work_stk2 (by decide)).trans hinv_eq.symm
  have hpre_s : Spec.Compact.CompactArenaPre F0 F_cur ncv inv (toFullHdr c s) old_cv
      s.core.arena s.core.vals s.scratch.work_stk1 s.core.wvec s.core.wstk
      s.scratch.last_learned s.scratch.wsort := by
    rw [har_s, hvl_s, hws1_s, hwv_s, hws_s, hll_s, hwsr_s, hhdr]
    exact hpre
  have hpre_leg :=
    compactArenaPre_to_legacy hlen_s (hhdr ▸ hcl_s) hpre_s hws2_s
  refine hAr (c.hdr, old_cv, ()) m Q X
    ⟨c, s, (F0, F_cur, ncv), R, rfl, hlen_s, hpre_leg, hm_f, ?_⟩
  intro ⟨ast, ⟨⟩⟩ s' m' hlen' hpost hm'
  obtain ⟨hhdr', hpost'⟩ := compactArenaPost_of_legacy hlen_s hlen'
    (by rw [hcv_s, hpre.cur_vars_eq]) hws2_s hpost
  obtain ⟨hc_eq, hsc_eq⟩ := compactArenaMask_elim hpost.frame hpost.arena_garbage_zero
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hsc_eq]; exact hel_le
  have hmk' : FullLitMarksClear c s' := by
    have hmk0 := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
    exact ⟨fun v hv => by rw [hc_eq]; exact hmk0.1 v hv,
      fun l hl => by rw [hc_eq]; exact hmk0.2 l hl⟩
  have hopen' := open_compact hcmp hcfg hlen' hel' hmk' hm'
  have ha_eq : ArrSet (toFullHdr c s') compactArrs (toArrVals s') =
      ArrSet (toFullHdr c s') compactArrs
        { vs with
          arena := s'.core.arena, watch_vec := s'.core.wvec, watch_stk := s'.core.wstk,
          last_learned := s'.scratch.last_learned, wsort := s'.scratch.wsort } :=
    ArrSet.congr_vals fun a ha => by
      change (toArrVals s') a = _
      cases a with
      | arena | watch_vec | watch_stk | last_learned | wsort => rfl
      | values | flags | level | reason | trail | trail_pos | frame_trail | frame_dec =>
          have h0 := hin _ ha
          dsimp only [toArrVals, ArrVals.get] at h0 ⊢
          rw [← h0, hc_eq]; try rfl
      | _ =>
          have h0 := hin _ ha
          dsimp only [toArrVals, ArrVals.get] at h0 ⊢
          first | exact absurd ha (by decide) | (rw [← h0, hsc_eq]; try rfl)
  rw [← hcmp.hdr, ha_eq, hhdr', hhdr] at hopen'
  rw [hhdr, har_s, hwv_s, hws_s, hwsr_s] at hpost'
  exact hQ ast (BitVec.ofNat 64 s'.core.arena_len) s'.core.first_reducible
    s'.core.num_irred s'.core.num_redundant (BitVec.ofNat 64 s'.core.wlen)
    s'.core.wusable s'.core.num_binary s'.core.oom s'.core.arena s'.core.wvec
    s'.core.wstk s'.scratch.last_learned s'.scratch.wsort m' hpost' hopen'

private theorem adapt_compactVarsCall {Γ : Env} (c0 : FullCfg)
    (hVr : Γ.Has "kissat_compact_variables" Proof.Compact.Spec.compactVarsSpec) :
    Γ.Has "kissat_compact_variables" (compactVarsCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, _, hcv_eq, _, hncv_le, hlen, hinv_lt, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ := reconstruct_compact hb hlen hm
  have hcv_s_eq : s.core.cur_vars = old_cv.toNat := by rw [hcv_s, hcv_eq]
  have hws2_s : s.scratch.work_stk2 = vs.work_stk2 := hin .work_stk2 (by decide)
  have hinv_s : ∀ nv < ncv.toNat, (s.scratch.work_stk2[nv]?.getD 0#32).toNat < old_cv.toNat := by
    intro nv hnv; rw [hws2_s]; exact hinv_lt nv hnv
  refine hVr (c.hdr, old_cv, ncv, ()) m Q X
    ⟨c, s, (), R, rfl, hlen_s, ⟨hcv_s_eq, hncv_le, hinv_s⟩, hm_f, ?_⟩
  intro ⟨⟩ c' s' m' hcmp' hlen' hpost hm'
  have hmk' := FullLitMarksClear.of_compat hcmp'
    ⟨fun v hv => (congrArg FullCoreState.mrk hpost.core_frame).symm ▸
       (fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex).1 v hv,
     fun l hl => (congrArg FullCoreState.lit_mark hpost.core_frame).symm ▸
       (fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex).2 l hl⟩
  have hel' : s'.scratch.extend_len ≤ c'.extend_cap := by
    rw [hpost.ext_pres.2, hcmp'.extend_cap]; exact hel_le
  have hopen' := open_compact (hcmp.trans hcmp') (FullM6HdrCfgOk_of_compat hcmp' hcfg)
    hlen' hel' hmk' hm'
  rw [← hcmp.hdr] at hopen'
  have hcur' := hdr_cur_toNat_eqs c' s' hlen'
  have hcap := hdr_cap_toNat_eqs c s
  have hcap' := hdr_cap_toNat_eqs c' s'
  obtain ⟨hk_al, hk_wl, hk_inc, hk_dm, hk_oom, hk_fu, hk_ar, hk_wv, hk_ws⟩ :=
    compactVarsCoreMask_elim hpost.core_frame
  have h_el' : (toFullHdr c' s').extend_len = (toFullHdr c s).extend_len := by
    have hel1 := hdr_extend_len_toNat (c := c') hel'
    have hel0 := hdr_extend_len_toNat (c := c) hel_le
    apply BitVec.eq_of_toNat_eq; rw [hel1, hel0, hpost.ext_pres.2]
  have hbridge : CompactVarsBridgePost h vs old_cv ncv (toFullHdr c' s') (toArrVals s') :=
    ⟨hhdr ▸ compactCfgCompat_of_fullCompat hcmp' s s',
     by apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hpost.vars_eq.1],
     by dsimp only [toFullHdr]; rw [hpost.trail_reset.1],
     by dsimp only [toFullHdr]; rw [hpost.trail_reset.2.1],
     by dsimp only [toFullHdr]; rw [hpost.trail_reset.2.2.1],
     by rw [← hhdr]; apply BitVec.eq_of_toNat_eq
        rw [hcur'.2.1, (hdr_cur_toNat_eqs c s hlen_s).2.1, hk_al],
     by rw [← hhdr]; apply BitVec.eq_of_toNat_eq
        rw [hcur'.2.2.1, (hdr_cur_toNat_eqs c s hlen_s).2.2.1, hk_wl],
     by rw [← hhdr]; exact hk_inc,
     by rw [← hhdr]; exact hk_dm,
     by rw [← hhdr]; exact hk_oom,
     by rw [← hhdr]; exact hk_fu,
     hhdr ▸ h_el',
     by have h0 : s.core.arena = vs.arena := hin .arena (by decide)
        rw [← h0]; exact hk_ar,
     by have h0 : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
        rw [← h0]; exact hk_wv,
     by have h0 : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
        rw [← h0]; exact hk_ws,
     by have h0 : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
        exact hpost.ext_pres.1.trans h0,
     by rw [← hws2_s]; exact hpost.work_stk2_eq,
     by change (s'.core.frame_trail[0]?.getD 0#32).toNat = 0
        have hlen_ft : 0 < s.core.frame_trail.length := by
          have := hlen_s.core_ok.frame_trail_len; omega
        rw [hpost.frame_trail_zero, List.getElem?_set_self hlen_ft, Option.getD_some]; rfl,
     fun l hl1 hl2 => by
       have hl1' : l < 2 * c'.max_vars := by rw [hcmp'.max_vars, ← hcap.1, hhdr]; exact hl1
       exact hpost.vals_zero l hl1' hl2⟩
  exact hQ (toFullHdr c' s') (toArrVals s') m' (arrLensOk_of_legacy hlen' (by decide)) hbridge
    hopen'

private theorem compactPostCorePres_of_heur {c : FullCfg} {h : FullHdr} {vs : ArrVals}
    {s s' : FullState} (hhdr : toFullHdr c s = h) (hin : ∀ a ∈ compactArrs, (toArrVals s) a = vs a)
    (hco : CorePres s s') (hext : FullExtScratchPres s s')
    (_hw1 : s'.scratch.work_stk1 = s.scratch.work_stk1)
    (hw2 : s'.scratch.work_stk2 = s.scratch.work_stk2) :
    CompactPostCorePres h (toFullHdr c s') vs (toArrVals s') :=
  ⟨by rw [← hhdr]; rfl,
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) (congrArg FullCoreState.arena_len hco),
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) (congrArg FullCoreState.wlen hco),
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) (congrArg FullCoreState.cur_vars hco),
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) (congrArg FullCoreState.trail_end hco),
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) (congrArg FullCoreState.propagated hco),
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) (congrArg FullCoreState.cur_level hco),
   by rw [← hhdr]; exact congrArg FullCoreState.inconsistent hco,
   by rw [← hhdr]; exact congrArg FullCoreState.dense_mode hco,
   by rw [← hhdr]; exact congrArg FullCoreState.oom hco,
   by rw [← hhdr]; exact congrArg FullCoreState.fuel hco,
   by rw [← hhdr]; exact congrArg (BitVec.ofNat 64) hext.2,
   by have h0 : s.core.arena = vs.arena := hin .arena (by decide)
      rw [← h0]; exact congrArg FullCoreState.arena hco,
   by have h0 : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
      rw [← h0]; exact congrArg FullCoreState.wvec hco,
   by have h0 : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
      rw [← h0]; exact congrArg FullCoreState.wstk hco,
   by have h0 : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
      rw [← h0]; exact hext.1,
   by have h0 : s.scratch.work_stk2 = vs.work_stk2 := hin .work_stk2 (by decide)
      rw [← h0]; exact hw2,
   by have h0 : s.core.frame_trail = vs.frame_trail := hin .frame_trail (by decide)
      change s'.core.frame_trail[0]?.getD 0#32 = vs.frame_trail[0]?.getD 0#32
      rw [← h0, hco],
   by have h0 : s.core.vals = vs.values := hin .values (by decide)
      rw [← h0]; exact congrArg FullCoreState.vals hco⟩

private theorem adapt_compactQueueCall {Γ : Env} (c0 : FullCfg)
    (hQu : Γ.Has "kissat_compact_queue" Proof.Compact.Spec.compactHeurSpec) :
    Γ.Has "kissat_compact_queue" (compactQueueCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hncv, _, hlen, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ := reconstruct_compact hb hlen hm
  refine hQu (c.hdr, ncv, ()) m Q X
    ⟨c, s, (), R, rfl, hlen_s, by change ncv.toNat ≤ s.core.cur_vars; rw [hcv_s]; exact hncv,
      hm_f, ?_⟩
  intro ⟨⟩ s' m' hlen' ⟨hco, hext, hw1, hw2⟩ hm'
  have hmk' : FullLitMarksClear c s' := by
    have hmk0 := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
    exact ⟨fun v hv => by rw [hco]; exact hmk0.1 v hv,
      fun l hl => by rw [hco]; exact hmk0.2 l hl⟩
  have hopen' := open_compact hcmp hcfg hlen' (hext.2 ▸ hel_le) hmk' hm'
  rw [← hcmp.hdr] at hopen'
  exact hQ (toFullHdr c s') (toArrVals s') m' (arrLensOk_of_legacy hlen' (by decide))
    (compactPostCorePres_of_heur hhdr hin hco hext hw1 hw2) hopen'

private theorem adapt_compactHeapCall {Γ : Env} (c0 : FullCfg)
    (hHp : Γ.Has "kissat_compact_heap" Proof.Compact.Spec.compactHeurSpec) :
    Γ.Has "kissat_compact_heap" (compactHeapCallSpecWith (compactExtraFrame c0) true) := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hncv, _, hlen, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ := reconstruct_compact hb hlen hm
  refine hHp (c.hdr, ncv, ()) m Q X
    ⟨c, s, (), R, rfl, hlen_s, by change ncv.toNat ≤ s.core.cur_vars; rw [hcv_s]; exact hncv,
      hm_f, ?_⟩
  intro ⟨⟩ s' m' hlen' ⟨hco, hext, hw1, hw2⟩ hm'
  have hmk' : FullLitMarksClear c s' := by
    have hmk0 := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk_ex
    exact ⟨fun v hv => by rw [hco]; exact hmk0.1 v hv,
      fun l hl => by rw [hco]; exact hmk0.2 l hl⟩
  have hopen' := open_compact hcmp hcfg hlen' (hext.2 ▸ hel_le) hmk' hm'
  rw [← hcmp.hdr] at hopen'
  exact hQ (toFullHdr c s') (toArrVals s') m' (arrLensOk_of_legacy hlen' (by decide))
    (compactPostCorePres_of_heur hhdr hin hco hext hw1 hw2) hopen'

private theorem watchLargePairs_eq_arena_local {wstk : List (BitVec 32)} :
    ∀ rem p : Nat,
      watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | r + 1, p => by
    unfold watchLargePairs Spec.Arena.arenaWatchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl
      | succ r' => exact congrArg _ (watchLargePairs_eq_arena_local r' (p + 2))
    · simp only [hfl, ↓reduceIte]; exact watchLargePairs_eq_arena_local r (p + 1)

private theorem adapt_compactRewatchCall {Γ : Env} (c0 : FullCfg)
    (hRw : Γ.Has "kissat_rewatch_arena" Proof.Spec.fullRewatchArenaSpec) :
    Γ.Has "kissat_rewatch_arena" (compactRewatchSpecWith (compactExtraFrame c0)) := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, hnd_in, hdm, hcl, hdst, hnil, hflags, hm, hQ⟩
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk_ex, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, _, _, _, _, _, hcl_s, _, _, hdm_s, _, hoom_s, _, _, _, hm_f⟩ :=
    reconstruct_compact hb.dense hlen hm
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    intro L h1l hle; rw [hhdr, hcl] at hle; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  have hcw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide))
      (hin .arena (by decide)) (hin .watch_stk (by decide)) hcw
  have hnil_a : ∀ l < 2 * s.core.cur_vars,
      Spec.Arena.arenaWatchLargePairs s.core.wstk (watchOff s.core.wvec l)
        (watchSize s.core.wvec l) = [] := fun l hl => by
    have hl' : l < 2 * h.cur_vars.toNat := by rw [← hcv_s]; exact hl
    have hwv_s : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
    have hws_s : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
    rw [hwv_s, hws_s]; exact hnil l hl'
  have hnil_s : ∀ l < 2 * s.core.cur_vars,
      watchLargePairs s.core.wstk (fullWatchOff s l) (fullWatchSize s l) = [] := fun l hl => by
    rw [watchLargePairs_eq_arena_local]
    simpa only [fullWatchOff, fullWatchOffCore, fullWatchSize, fullWatchSizeCore,
      watchOff, watchSize] using hnil_a l hl
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) :=
    Proofs.Dense.denseWatchLargeOk_of_no_large fun _ l hl => by
      have hl' : l < 2 * s.core.cur_vars := by
        rw [← (hdr_cur_toNat_eqs c s hlen_s).1]; exact hl
      exact hnil_a l hl'
  have hw_s := coreWitnessInv_to_legacy hlen_s (by rw [hhdr, hcl_s]) hfd_s hcw_s hwat_s
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have har_s : s.core.arena = vs.arena := hin .arena (by decide)
  have hnd_s : FullArenaVarsNodup s :=
    fullArenaVarsNodup_compactArrs_to_legacy (hhdr ▸ hal_s) hin hnd_in
  have hflags_s : ∀ r ∈ fullArenaClauseRefs s, fullArenaClauseGarb s r = false ∧
      (fullArenaHdr s r &&& 0x00800000#32) = 0#32 := fun r hr => by
    have hr' : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
      rw [← har_s, ← hal_s, hrefs]; exact hr
    obtain ⟨hg0, hs0⟩ := hflags r hr'
    unfold arenaHdr at hg0 hs0
    exact ⟨by unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
              rw [har_s]; simp [hg0],
           by unfold fullArenaHdr fullArenaHdrCore; rw [har_s]; exact hs0⟩
  refine hRw (c.hdr, dst, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen_s, hw_s, hnd_s, hdm_s.trans hdm, hdst.trans hal_s.symm,
      hnil_s, hflags_s, hm_f, ?_⟩
  intro ok ar' wvec' wstk' wlen' wu' oom' ws' m' s' hlen' hw' hnd' href' hoomF hoomT hm'
  have hmk' : FullLitMarksClear c s' :=
    fullLitMarksClear_of_extra (as := compactArrs) (by decide) (by decide)
      (fun a ha => by cases a <;> first | exact absurd (by decide) ha | exact hout _ ha)
      hmk_ex
  have hopen' := open_compact hcmp hcfg hlen' hel_le hmk' hm'
  have hwl_bv : (BitVec.ofNat 64 wlen').toNat = wlen' := by
    have hwc := c.hwcap; unfold dimacsBound at hwc
    have hwl : wlen' ≤ c.wcap := by dsimp only [s'] at hlen'; exact hlen'.core_ok.wlen_le
    exact ofNat64_toNat_of_lt (by omega)
  have hhdr' : toFullHdr c s' =
      ((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wu').set_oom oom' := by
    rw [← hhdr]; cases s with | mk k sc => cases k; cases sc; rfl
  have hcur' := hdr_cur_toNat_eqs c s' hlen'
  have hrefs' := arenaClauseRefs_eq_legacy s'.core
  have hnd_c' : ArenaVarsNodup h.arena_len.toNat vs.arena →
      ArenaVarsNodup (toFullHdr c s').arena_len.toNat (toArrVals s').arena := fun hnd0 => by
    have := hnd' (fullArenaVarsNodup_compactArrs_to_legacy hal_s hin hnd0)
    rw [hcur'.2.1]; exact arenaVarsNodup_of_legacy this
  have href_c' : arenaClauseRefs (toArrVals s').arena (toFullHdr c s').arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [hcur'.2.1, show (toArrVals s').arena = s'.core.arena from rfl, hrefs']
    change fullArenaClauseRefs s' = arenaClauseRefs vs.arena h.arena_len.toNat
    rw [href']
    change fullArenaClauseRefsCore s.core = arenaClauseRefs vs.arena h.arena_len.toNat
    rw [← hrefs, ← hal_s, ← har_s]
  rw [hhdr'] at hopen' hnd_c' href_c'
  have ha_eq : ArrSet (((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wu').set_oom oom')
      compactArrs (toArrVals s') =
      ArrSet (((h.set_wusable wu').set_wlen (BitVec.ofNat 64 wlen')).set_oom oom')
        compactArrs
        { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := ws' } :=
    ArrSet.congr_vals fun a ha => by
      cases a with
      | arena | watch_vec | watch_stk | wsort => rfl
      | _ => change (toArrVals s') _ = vs _; rw [← hin _ ha]; rfl
  have hset_comm : (((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wu').set_oom oom') =
      (((h.set_wusable wu').set_wlen (BitVec.ofNat 64 wlen')).set_oom oom') := rfl
  rw [← hcmp.hdr, ha_eq] at hopen'
  have hcw' : CoreWitnessInv F0 F_cur
      (((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wu').set_oom oom')
      { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := ws' } := by
    have h0 := hhdr' ▸ coreWitnessInv_of_legacy hlen' hw'
    exact coreWitnessInv_congr_vals (vs₁ := toArrVals s')
      (hin .values (by decide)).symm (hin .level (by decide)).symm
      (hin .reason (by decide)).symm (hin .trail (by decide)).symm
      (hin .trail_pos (by decide)).symm (hin .frame_trail (by decide)).symm rfl rfl rfl h0
  have hlen_c' : ArrLensOk (((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wu').set_oom oom')
      compactArrs { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := ws' } :=
    fun a ha => by
      have h0 := hhdr' ▸ arrLensOk_of_legacy (as := compactArrs) hlen' (by decide) a ha
      have heq : (toArrVals s') a =
          ({ vs with
             arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := ws' } : ArrVals) a := by
        cases a with
        | arena | watch_vec | watch_stk | wsort => rfl
        | _ => exact hin _ ha
      rw [← heq]; exact h0
  have hwat_c' : DenseWatchLargeOk
      (((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wu').set_oom oom')
      { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := ws' } := by
    have h0 := hhdr' ▸ denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok
    exact Proofs.Dense.denseWatchLargeOk_congr h0 rfl rfl rfl rfl rfl rfl rfl
  exact hQ ok (BitVec.ofNat 64 wlen') wu' oom' ar' wvec' wstk' ws' m'
    (hhdr' ▸ compactHdrBounds_of_legacy hlen' hel_le)
    hlen_c' hcw' hwat_c' hnd_c' href_c' hoomF (fun hok => (hoomT hok).trans hoom_s) hopen'

/-- Legacy-contract bridge for top-level `kissat_compact`. -/
public theorem kissat_compact_impl (Γ : Env)
    (hFl : Γ.Has "kissat_compact_flush_trail" Proof.Compact.Spec.compactFlushSpec)
    (hMk : Γ.Has "kissat_compact_mark_live" Proof.Compact.Spec.compactMarkLiveSpec)
    (hMp : Γ.Has "kissat_compact_assign_map" Proof.Compact.Spec.compactAssignMapSpec)
    (hRe : Γ.Has "kissat_compact_record_extend" Proof.Compact.Spec.compactRecordExtSpec)
    (hBn : Γ.Has "kissat_compact_binaries" Proof.Compact.Spec.compactBinsSpec)
    (hDf : Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec)
    (hAr : Γ.Has "kissat_compact_arena" Proof.Compact.Spec.compactArenaSpec)
    (hVr : Γ.Has "kissat_compact_variables" Proof.Compact.Spec.compactVarsSpec)
    (hQu : Γ.Has "kissat_compact_queue" Proof.Compact.Spec.compactHeurSpec)
    (hHp : Γ.Has "kissat_compact_heap" Proof.Compact.Spec.compactHeurSpec)
    (hRw : Γ.Has "kissat_rewatch_arena" Proof.Spec.fullRewatchArenaSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactSpec a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c0, ext, s, F0, R, rfl, hcfg, hext_ok, _, hinv, hm, hQ⟩
  let cal : CompactCallees Γ (compactExtraFrame c0) true M6ExtW2aRelLegacy :=
    { frame := compactFrameOk_extra c0
      flush := adapt_compactFlushCall c0 hFl
      mark := adapt_compactMarkLiveCall c0 hMk
      map := adapt_compactAssignMapCall c0 hMp
      ext := adapt_compactRecordExtCall c0 hRe
      bins := adapt_compactBinsCall c0 hBn
      defrag := adapt_compactDefragCall c0 hDf
      arena := adapt_compactArenaCall c0 hAr
      vars := adapt_compactVarsCall c0 hVr
      queue := adapt_compactQueueCall c0 hQu
      heap := adapt_compactHeapCall c0 hHp
      rewatch := adapt_compactRewatchCall c0 hRw }
  obtain ⟨_, hw_orig⟩ := hinv.2.2.1.2
  obtain ⟨hm6g, hb, hlen_vs, hcw, hfd, hnd, hll, hdm, hmk, hlen_s, hel⟩ :=
    fullM6HdrInv_to_compact hinv
  have hm_open := open_compactM6 (FullCfgCompat.refl c0) hcfg hlen_s hel hmk hm
  refine kissat_compact_wp_framed Γ (compactExtraFrame c0) (needWit := true)
    (ExtRel := M6ExtW2aRelLegacy) cal (c0.hdr, ()) m Q X
    ⟨toFullHdr c0 s, F0, ext, toArrVals s, R,
      ⟨⟨_, hcw⟩, denseWatchLargeOk_of_legacy hlen_s hw_orig.bcp_ok,
        hfd, hnd, hll, hdm, hb.extend_len_le⟩,
      hm6g, hb, hlen_vs, hcw, denseWatchLargeOk_of_legacy hlen_s hw_orig.bcp_ok,
      hnd, hll, hdm, hm_open, ?_⟩
  intro r h' ext' vs' m' hg' _ hcmp_h' hb' hlen' ⟨F_cur', hcw'⟩ hwat' hnd' hll' hdm' hfd' hr hcv'
    hfu' h20' h1' hm'
  obtain ⟨c', s_ex', s', hcmp', hcfg', _, hmk_ex', hhdr', hlen_s', hel_le', hin', hout',
    hcv_s', _, hcl_s', hm_f'⟩ := reconstruct_compactM6 hb'.dense hlen' hm'
  have hinv' := fullM6HdrInv_of_compact hcfg' hg'.len hlen_s' hhdr' hcl_s' hel_le'
    hin' hout' hmk_ex' hcw' hwat' hfd' hnd' hll' hdm'
  have hcl_1 : r = 1#64 → s'.core.cur_level = 0 := fun hr1 => by
    rw [hcl_s', h1' hr1]; rfl
  refine hQ (r, ()) c' ext' s' m' hcmp' hcfg' hg'.len trivial hlen_s'
    ⟨hinv', hr, ?_, ?_, h20', hcl_1⟩ hm_f'
  · rw [hcv_s', ← (hdr_cur_toNat_eqs c0 s hlen_s).1]; exact hcv'
  · have hfu'' := hfu'; rw [← hhdr'] at hfu''; exact hfu''

end LeanQbe.T.Examples.Kissat.Proof.Compact.ShimB
