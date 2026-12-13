/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases

/-!
# Sweep-Loop Keep-Step Helpers for `kissat_sparse_collect_impl`
(`Proofs.Collect.SparseCollectSweepStep`)

Sweep-loop transition and keep-step lemmas, split from `SparseCollectPhases` to keep every
module `< 2,500` lines.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 7. Sweep Loop Transitions & Keep-Step Helpers -/

public theorem sweepClauseCoreInv_to_coreWitness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hC : FullHdr} {vsC : ArrVals} {dst : Nat}
    (hcl0 : hC.cur_level = 0#64) (hdm0 : hC.dense_mode = 0#64)
    (hwC : SweepClauseCoreInv F0 F_cur dst hC vsC)
    (hte_len : hC.trail_end.toNat ≤ vsC.trail.length) (hdst_lt : dst < 2 ^ 64) :
    CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst)) vsC := by
  have hl0 := sweepClauseCoreInv_to_level0 hwC hcl0 hdm0 hdst_lt hte_len
  exact
    { ext_sound := hl0.ext_sound
      inconsistent_sound := hl0.inconsistent_sound
      arena := hl0.arena
      srch_ok := hl0.srch_ok
      watches := hl0.watches
      cur_level_le := by simp [hl0.cur_level_zero]
      trail_lits_lt := hl0.trail_lits_lt
      trail_vars_nodup := hl0.trail_vars_nodup
      vals_domain := hl0.vals_domain
      vals_neg_iff := hl0.vals_neg_iff
      trail_vals_true := hl0.trail_vals_true
      vals_pos_on_trail := fun l hl hv hlv => by
        have hz := hl0.vals_lvl_zero l hl hv; omega
      vals_lvl_le := fun l hl hv => by
        rw [hl0.cur_level_zero]; simp [hl0.vals_lvl_zero l hl hv]
      dec_earliest := fun _ j _ hj _ hdec => by
        have h0j := hl0.lvl_zero j hj; omega
      levels_inhabited := fun _ h1 h2 => by rw [hl0.cur_level_zero] at h2; simp at h2; omega
      vals_level0_sound := fun l hl hv _ => hl0.vals_level0_sound l hl hv
      trail_pos_inv := hl0.trail_pos_inv
      vals_level0_rsn_none := fun l hl hv _ => hl0.vals_level0_rsn_none l hl hv
      frame_trail_lt := hwC.trail_inv.frame_trail_lt
      frame_trail_mono := hwC.trail_inv.frame_trail_mono
      frame_trail_before_lt := hwC.trail_inv.frame_trail_before_lt
      reason_inv := fun i hi hne => absurd (hl0.level0_rsn_none i hi) hne
      reason_lit_mem := fun i hi hne => absurd (hl0.level0_rsn_none i hi) hne }

public theorem sweep_copy_new_props {F_cur : List (List Nat)}
    {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals} {start : Nat} {src dst st : BitVec 64}
    {old_sz : BitVec 32}
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hkeep_lt : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
      r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat)
    (hCL : hC = hL) (hna : ∀ a, a ≠ .arena → vsC a = vsL a)
    (hnew_lt : ∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 *
        hL.cur_vars.toNat)
    (hsub : List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
      (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat ∨
      (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vsL.values[l]?.getD 0#8 = 0xFF#8))
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)))
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vs0.arena src.toNat) :
    (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
      (arenaClauseLits vs0.arena src.toNat) ∧
    (∀ l ∈ arenaClauseLits vs0.arena src.toNat,
      l ∈ ((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat ∨
      (l < 2 * h0.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vsL.values[l]?.getD 0#8 = 0xFF#8)) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)) ∧
    WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
    ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l) := by
  have hwv_e : vsC.watch_vec = vsL.watch_vec := hna .watch_vec (by decide)
  have hws_e : vsC.watch_stk = vsL.watch_stk := hna .watch_stk (by decide)
  refine ⟨fun j hj => by rw [← hrelL.cf.cur_vars]; exact hnew_lt j hj,
    by rwa [hsrc_lits] at hsub,
    fun l hl => by rw [← hrelL.cf.cur_vars]; exact hdrop l (hsrc_lits ▸ hl),
    hent,
    by rw [hCL, hwv_e, hws_e]; exact hlayL,
    fun l hl => by
      rw [hCL] at hl ⊢; rw [hwv_e, hws_e]
      exact watchSliceLtOk_relocate (fun r hr hlt => by
          have h1 := hkeep_lt r hr hlt; rwa [hCL] at h1)
        (fun _ _ => rfl) (hltL l hl)⟩

public theorem sweep_write_hdr_wrap {F_cur : List (List Nat)}
    {h0 hC : FullHdr} {vs0 vsL vsC : ArrVals} {hp dst : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {start src st : Nat} {hdr0 : BitVec 32}
    (_hbC : DenseHdrBounds hC) (_hcv0 : hC.cur_vars = h0.cur_vars)
    (hcmpC : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena)
    (hst_dst : start ≤ dst.toNat)
    (hcongrC : ∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
      arenaClauseGarb vsC.arena r = arenaClauseGarb vsL.arena r ∧
      arenaClauseLits vsC.arena r = arenaClauseLits vsL.arena r)
    (hrefsC : arenaClauseRefs vsC.arena dst.toNat = arenaClauseRefs vsL.arena dst.toNat)
    (hnew3 : 3 ≤ st) (harC_len : vsC.arena.length = hC.arena_cap.toNat)
    (hfit : dst.toNat + 3 + st ≤ hC.arena_cap.toNat)
    (hd1_eq : (dst + 1#64).toNat = dst.toNat + 1) (hd2_eq : (dst + 2#64).toNat = dst.toNat + 2)
    (hnsz32_eq : (BitVec.ofNat 32 st).toNat = st)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vs0.arena src = false) (hhdr_orig : hdr0 = arenaHdr vs0.arena src)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hnew_lt : ∀ j < st, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnew_sub : List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat)
      (arenaClauseLits vs0.arena src))
    (hnew_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat)))
    (hm_raw : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
      (vsC.set .arena (((vsC.arena.set dst.toNat
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
        (dst + 1#64).toNat 2#32).set (dst + 2#64).toNat (BitVec.ofNat 32 st))) ⋆ R) m) :
    ∃ arH : List (BitVec 32), arH.length = hC.arena_cap.toNat ∧
      (∀ i < dst.toNat, arH[i]? = vsC.arena[i]?) ∧
      (∀ j, dst.toNat + 3 ≤ j → arH[j]? = vsC.arena[j]?) ∧
      arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) ∧
      (arH[dst.toNat + 2]?.getD 0#32).toNat = st ∧
      ((arH.drop (dst.toNat + 3)).take st).map BitVec.toNat =
        ((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat ∧
      CompactRangeOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st) arH ∧
      dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st) ∧
      (arenaClauseRefs arH (dst.toNat + 3 + st) =
          arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
        (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
          arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
          arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
        arenaClauseGarb arH dst.toNat = false ∧
        List.Sublist (arenaClauseLits arH dst.toNat) (arenaClauseLits vs0.arena src)) ∧
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena arH) ⋆ R) m := by
  let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
  let arH := ((vsC.arena.set dst.toNat nhdr).set (dst + 1#64).toNat 2#32).set
    (dst + 2#64).toNat (BitVec.ofNat 32 st)
  have harH_len : arH.length = hC.arena_cap.toNat := by simp [arH, harC_len]
  have hpreH : ∀ i < dst.toNat, arH[i]? = vsC.arena[i]? := fun idx hidx => by
    dsimp only [arH]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hbodyH : ∀ j, dst.toNat + 3 ≤ j → arH[j]? = vsC.arena[j]? := fun j hj => by
    dsimp only [arH]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have harH_0 : arH[dst.toNat]? = some nhdr := by
    dsimp only [arH]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  have hcl_bits := bv32_clear_shrk_rsn hdr0 (by
    have hng0 : (arenaHdr vs0.arena src &&& 0x00080000#32) = 0#32 := by
      unfold arenaClauseGarb at hng_src; simpa [bne_iff_ne] using hng_src
    rwa [hhdr_orig])
  have hnoshrkH : (arH[dst.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [harH_0, Option.getD_some]; exact hcl_bits.1
  have hnogarbH : (arH[dst.toNat]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    rw [harH_0, Option.getD_some]; exact hcl_bits.2.1
  have hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st := by
    dsimp only [arH]; rw [← hd2_eq, List.getElem?_set_self (by simp; omega), Option.getD_some,
      hnsz32_eq]
  have hdropH : ((arH.drop (dst.toNat + 3)).take st).map BitVec.toNat =
      ((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat := by
    congr 1; refine List.ext_getElem (by simp [harH_len, harC_len]) fun j hj1 _ => ?_
    have hj : j < st := by
      simp only [List.length_take, List.length_drop, harH_len] at hj1
      exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
    simp only [List.getElem_take, List.getElem_drop]
    have h1 := hbodyH (dst.toNat + 3 + j) (by omega)
    rw [List.getElem?_eq_getElem (by omega : dst.toNat + 3 + j < arH.length),
      List.getElem?_eq_getElem (by omega : dst.toNat + 3 + j < vsC.arena.length)] at h1
    exact Option.some.inj h1
  obtain ⟨hrefsN, hcmpN, holdN⟩ := compactRange_append_block hcmpC hst_dst hnew3
    (by omega) (by rw [harH_len]; exact hfit) hpreH hnoshrkH hnogarbH hszH
    (fun j hj => by rw [hbodyH (dst.toNat + 3 + j) (by omega)]; exact hnew_lt j hj)
    (by rw [hdropH]; exact hnew_ent)
    (by rw [hdropH]; exact (hnew_sub.map (· / 2)).nodup (hnd0 src hsrc_ref hng_src))
    (by
      have harH_1 : arH[dst.toNat + 1]? = some 2#32 := by
        dsimp only [arH]
        rw [List.getElem?_set_ne (by omega), ← hd1_eq,
          List.getElem?_set_self (by simp [harC_len]; omega)]
      simp only [harH_1, Option.getD_some]
      rw [show (2#32 : BitVec 32).toNat = 2 from rfl]
      exact ⟨Nat.le_refl 2, by omega⟩)
  have hgarb_dst : arenaClauseGarb arH dst.toNat = false := by
    unfold arenaClauseGarb arenaHdr; simp [hnogarbH]
  have hlits_dst : arenaClauseLits arH dst.toNat =
      ((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat := by
    unfold arenaClauseLits; rw [show arenaClauseSize arH dst.toNat = st from hszH]; exact hdropH
  refine ⟨arH, harH_len, hpreH, hbodyH, harH_0, hszH, hdropH, hcmpN,
    by rw [hrefsN, List.mem_append, List.mem_singleton]; exact Or.inr rfl,
    ⟨by rw [hrefsN, hrefsC], fun r hr => ?_, hgarb_dst, by rw [hlits_dst]; exact hnew_sub⟩, hm_raw⟩
  have hrC := hrefsC ▸ hr
  exact ⟨(holdN r hrC).2.1.trans (hcongrC r hr).1, (holdN r hrC).2.2.trans (hcongrC r hr).2⟩

public theorem sweep_rsn_hit_false_at_root {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hC : FullHdr} {vsC : ArrVals} {litI : BitVec 32} {src dst : Nat}
    (hwC : CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst)) vsC)
    (hcl0 : hC.cur_level = 0#64) (hsrc_lt : src < 0xFFFFFFFF)
    (hlitI_lt : litI.toNat < 2 * hC.cur_vars.toNat) (hlitI_v : litI.toNat < vsC.values.length)
    (hval_gt0 : (0#32).slt ((vsC.values[litI.toNat]'hlitI_v).signExtend 32) = true)
    (hrsn_eq : (vsC.reason[litI.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src) : False := by
  have hv1 : vsC.values[litI.toNat]?.getD 0#8 = 1#8 := by
    have hdom := hwC.vals_domain litI.toNat hlitI_lt
    have hg : vsC.values[litI.toNat]?.getD 0#8 = vsC.values[litI.toNat]'hlitI_v := by
      rw [List.getElem?_eq_getElem hlitI_v, Option.getD_some]
    rw [hg] at hdom ⊢; exact (sc_bv8_dom_gt0 hdom).mp hval_gt0
  have hlv : (vsC.level[litI.toNat / 2]?.getD 0#32).toNat = 0 := by
    have hle := hwC.vals_lvl_le litI.toNat hlitI_lt hv1
    change _ ≤ hC.cur_level.toNat at hle; rw [hcl0] at hle; simp at hle; exact hle
  have hr_ff := hwC.vals_level0_rsn_none litI.toNat hlitI_lt hv1 hlv
  rw [hr_ff] at hrsn_eq; simp at hrsn_eq; omega

end LeanQbe.T.Examples.Kissat.Proofs.Collect
