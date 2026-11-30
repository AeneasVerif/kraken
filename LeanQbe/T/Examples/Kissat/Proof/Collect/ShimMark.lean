/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Collect.BridgeMark
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv

/-!
# Legacy Spec Refinement Shim for `kissat_mark_reason_clauses*` (`Proof.Collect.ShimMark`)

Refines `Proof.Spec.fullMarkReasonsSpec` into `Spec.Collect.markReasonsSpec` via `legacy_open`,
`markReasonsEff_props`, `lengthsOk_of_arrays`, and `legacy_close`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Collect

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open Kraken.Bedrock2.Test

/-- Legacy `fullMarkReasonsSpec` refines the witness-free `Spec.Collect.markReasonsSpec`. -/
public theorem markReasonsSpec_legacy_le :
    fullMarkReasonsSpec.Le markReasonsSpec := by
  rintro ⟨hp, set_flag, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hm, hQ⟩
  legacy_open [.trl, .lvl, .rsns, .frame_trail, .arena] at hm
  have hmax_lt : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hcap_lt : c.arena_cap < 2 * dimacsBound := c.harena
  have hpre : MarkReasonsPre (toFullHdr c s) s.core.trl s.core.lvl s.core.rsns
      s.core.frame_trail s.core.arena := by
    intro hne
    have hcl_lt : s.core.cur_level < 2 ^ 64 := by
      have := hw.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; unfold dimacsBound at hmax_lt; omega
    have hcl_pos : 0 < s.core.cur_level := by
      rcases Nat.eq_zero_or_pos s.core.cur_level with h0 | hpos
      · exfalso; apply hne
        change BitVec.ofNat 64 s.core.cur_level = 0#64
        simp [h0]
      · exact hpos
    have hmv_pos : 0 < c.max_vars := by
      have := hw.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    have hft1 : (s.core.frame_trail[1]?.getD 0#32).toNat ≤ s.core.trail_end :=
      hw.frame_trail_lt 1 (by omega)
    have hte_lt : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le
      unfold dimacsBound at hmax_lt; omega
    have hcv_lt : s.core.cur_vars < 2 ^ 64 := by
      have := hlen.core_ok.cur_vars_le; unfold dimacsBound at hmax_lt; omega
    have hal_lt : s.core.arena_len < 2 ^ 64 := by
      have := hlen.core_ok.arena_len_le; unfold dimacsBound at hcap_lt; omega
    have hte_eq : (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
      change (BitVec.ofNat 64 s.core.trail_end).toNat = s.core.trail_end
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hte_lt]
    have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
      change (BitVec.ofNat 64 s.core.cur_vars).toNat = s.core.cur_vars
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt]
    have hal_eq : (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
      change (BitVec.ofNat 64 s.core.arena_len).toNat = s.core.arena_len
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]
    rw [hte_eq, hcv_eq, hal_eq]
    refine ⟨by rw [hlen.core_ok.frame_trail_len]; omega,
      by rw [hlen.core_ok.frame_trail_len]; unfold dimacsBound at hmax_lt ⊢; omega, hft1,
      by
        rw [hlen.core_ok.trl_len]
        exact Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le,
      by rw [hlen.core_ok.trl_len]; exact hmax_lt,
      by rw [hlen.core_ok.lvl_len]; exact hlen.core_ok.cur_vars_le,
      by rw [hlen.core_ok.lvl_len]; exact hmax_lt,
      by rw [hlen.core_ok.rsns_len]; exact hlen.core_ok.cur_vars_le,
      by rw [hlen.core_ok.rsns_len]; exact hmax_lt,
      by rw [hlen.core_ok.arena_len_arr]; exact hlen.core_ok.arena_len_le,
      by rw [hlen.core_ok.arena_len_arr]; exact hcap_lt⟩
  refine ⟨toFullHdr c s, s.core.trl, s.core.lvl, s.core.rsns, s.core.frame_trail, s.core.arena,
    hole c s [.trl, .lvl, .rsns, .frame_trail, .arena] ⋆ R, hpre,
    sep_eq_mp (by ac_rfl) hm, fun m' hm' => ?_⟩
  let ar' := markReasonsEff set_flag (toFullHdr c s) s.core.trl s.core.lvl s.core.rsns
    s.core.frame_trail s.core.arena
  let s' : FullState := { s with core := { s.core with arena := ar' } }
  obtain ⟨hlen', hrefs', hcl', hmk', hw'⟩ :=
    markReasonsEff_props set_flag c F0 F_cur s (toFullHdr c s) rfl rfl rfl rfl hlen hw
  have hm_close : (FullMem c s' ⋆ R) m' :=
    legacy_close [.trl, .lvl, .rsns, .frame_trail, .arena] (s' := s') at hm'
  exact hQ ar' m' hlen' hrefs' hcl' hmk' hw' hm_close

end LeanQbe.T.Examples.Kissat.Proof.Collect