/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Vivify.Spec
public import LeanQbe.T.Examples.Kissat.Src.Vivify
import LeanQbe.T.Examples.Kissat.Proof.Vivify.InvArena
import LeanQbe.T.Examples.Kissat.Proof.Vivify.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpSortFidRed0
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation

/-!
# Kissat Vivify Redundant-Tier Incremental Sort WP Proof (`Proof.Vivify.WpSortFidRed`)

Proves `kissat_vivify_sort_sift_red_wp`, the `mode = 10#64` (`FID-3`) branch of
`kissat_vivify_sort_sift`: incremental per-scheduled-clause in-place literal sort,
2-pass `best_watch` repair, conditional unwatch/rewatch, and full lexicographic
`worse_candidate` Knuth Shell sort over `red_refs[0 ..< bn)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Vivify

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src.Vivify
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Vivify.VivTactics

@[simp] private theorem rrState_core' (sA : FullState) (rri : List (BitVec 32)) :
    (rrState sA rri).core = sA.core := rfl

@[simp] private theorem rrState_tarjan_reach' (sA : FullState) (rri : List (BitVec 32)) :
    (rrState sA rri).scratch.tarjan_reach = sA.scratch.tarjan_reach := rfl

@[simp] private theorem rrState_red_refs' (sA : FullState) (rri : List (BitVec 32)) :
    (rrState sA rri).scratch.red_refs = rri := rfl

private theorem c0_load_rr_arena' {c : FullCfg} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64} (hi : i.toNat < sA.core.arena.length)
    (hm : (FullMem c (rrState sA rri) ⋆ R) m) :
    loadVal m i32 (c.pArena + i * 4) = some sA.core.arena[i.toNat] :=
  c0_load_rr_arena hi hm

private theorem c0_load_rr_tarjan_reach' {c : FullCfg} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64} (hi : i.toNat < sA.scratch.tarjan_reach.length)
    (hm : (FullMem c (rrState sA rri) ⋆ R) m) :
    loadVal m i32 (c.pTarjanReach + i * 4) = some sA.scratch.tarjan_reach[i.toNat] :=
  c0_load_rr_tarjan_reach hi hm

private theorem c0_load_rr_red_refs' {c : FullCfg} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64} (hi : i.toNat < rri.length)
    (hm : (FullMem c (rrState sA rri) ⋆ R) m) :
    loadVal m i32 (c.pRedRefs + i * 4) = some rri[i.toNat] :=
  c0_load_rr_red_refs hi hm

attribute [local c0_load] c0_load_rr_arena' c0_load_rr_tarjan_reach' c0_load_rr_red_refs'

local macro "not_jnz" : tactic =>
  `(tactic| (fail_if_success (change wp _ _ _ (.jnz _ _ _) _);
             fail_if_success (change wp _ _ _ (.group _ _) _)))

local macro "rfast_line" : tactic =>
  `(tactic| repeat (first
    | (not_jnz; c0_hstep_np)
    | rw [wp_jump]; dsimp only [vals, Arg.val]
    | rw [wp_ret]; dsimp only [vals, Arg.val]))

local macro "rfast_blk" : tactic =>
  `(tactic| rfast_line)

public section

theorem kissat_vivify_sort_sift_red_wp (Γ : Env)
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" Spec.fullVivSortCountsM6Spec)
    (hWatchRank : Γ.Has "kissat_vivify_watch_rank" Spec.fullVivWatchRankM6Spec)
    (hUnwatch : Γ.Has "kissat_unwatch_large" fullUnwatchLargeSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec)
    (c : FullCfg) (F0 : CNF Nat) (s : FullState) (bn : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (R : Mem 64 → Prop)
    (hsp : FullSparseInv c F0 s) (hoom : s.core.oom = 0#64) (hbn_le : bn.toNat ≤ c.red_cap)
    (hmem : ∀ k < bn.toNat, (s.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s)
    (hm : (FullMem c s ⋆ R) m)
    (hQ : ∀ s' m',
      FullSparseInv c F0 s' →
      s'.core.cur_level = s.core.cur_level →
      s'.core.cur_vars = s.core.cur_vars →
      s'.core.arena_len = s.core.arena_len →
      s'.core.probing = s.core.probing →
      s'.core.fuel = s.core.fuel →
      fullArenaClauseRefs s' = fullArenaClauseRefs s →
      s'.scratch.red_refs.length = c.red_cap →
      (∀ k < bn.toNat, (s'.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s') →
      (FullMem c s' ⋆ R) m' → Q () m') :
    Func.wp Γ kissat_vivify_sort_sift_body (c.hdr, bn, 10#64, ()) m Q X := by
  have hred_bd := c.hred; have hmv_bd := c.hmaxv; have har_bd := c.harena
  unfold dimacsBound at hred_bd hmv_bd har_bd
  obtain ⟨F_cur, hspW0⟩ := hsp.exists_witness
  delta Func.wp kissat_vivify_sort_sift_body
  c0_hstep_np; c0_hsplit
  · rw [wp_ret]
    exact hQ s m hsp rfl rfl rfl rfl rfl rfl hsp.1.lengths.scratch_ok.red_refs_len hmem hm
  · have hbn_gt1 : 1 < bn.toNat := by bv_omega
    rfast_line; c0_hsplit
    · rfast_line
      refine wp_while_state1 (α := BitVec 64 × FullState) (fun st => st.1)
        (fun st => bn.toNat - st.1.toNat)
        (fun (bi, si) mi => RedLoop1Inv c F0 F_cur s R bn bi si mi) ?_ ?_
      · intro J1 hJ1; rfast_line
        exact hJ1 (0#64, s) m ⟨Nat.zero_le _, hspW0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hoom, hm⟩
      · rintro J1 ⟨bi, si⟩ mi
          ⟨hbi_le, hspW, hcl, hcv, hal, hprb, hfl, hrefs, hrr_eq, hoom_i, hm_i⟩ ih1
        rfast_blk; c0_hsplit
        · /- Loop 1 body (`bi < bn`) -/
          have hbi_lt : bi.toNat < bn.toNat := hc
          have hrr_len_i : si.scratch.red_refs.length = c.red_cap := hspW.1.scratch_ok.red_refs_len
          have hbi_rr : bi.toNat < si.scratch.red_refs.length := by omega
          have hcr_mem_i :
              (si.scratch.red_refs[bi.toNat]'hbi_rr).toNat ∈ fullArenaClauseRefs si := by
            rw [hrefs]; have hm_k := hmem bi.toNat hbi_lt
            rwa [← hrr_eq, List.getElem?_eq_getElem hbi_rr, Option.getD_some] at hm_k
          rfast_line
          refine wp_join_group (fun _ mj => ∃ sj, RedLoop1Inv c F0 F_cur s R bn bi sj mj)
            (fun _ _ mj ⟨sj, hinv_j⟩ => by
              rfast_blk; have hst := red_bv64_succ_le hbi_lt
              exact ih1 (bi + 1#64, sj) mj hst.2 ⟨hst.1, hinv_j.2⟩) (fun Jskip hJskip => ?_)
          have hinv_i : RedLoop1Inv c F0 F_cur s R bn bi si mi :=
            ⟨hbi_le, hspW, hcl, hcv, hal, hprb, hfl, hrefs, hrr_eq, hoom_i, hm_i⟩
          have hskip_i : Jskip () mi := hJskip () mi ⟨si, hinv_i⟩
          let cr := si.scratch.red_refs[bi.toNat]'hbi_rr
          have hcr_b := red_cref_bounds hspW.toSparse hcr_mem_i
          rfast_line; c0_hsplit
          · have hcr0_lt : (BitVec.setWidth 64 cr).toNat < si.core.arena.length := by
              dsimp only [cr]; have := hcr_b.1; have := hcr_b.2.1; bv_omega
            have hcr2_lt : (BitVec.setWidth 64 cr + 2#64).toNat < si.core.arena.length := by
              dsimp only [cr]; rw [hcr_b.2.2.2.1]; exact hcr_b.2.2.2.2.1
            rfast_line
            refine wp_join_group (fun _ mj => Jskip () mj)
              (fun _ _ mj h => by rfast_blk; exact h) fun Jskip2 hJskip2 => ?_
            have hskip2 : Jskip2 () mi := hJskip2 () mi hskip_i
            rfast_line; c0_hsplit
            · have hng_i : fullArenaClauseGarb si cr.toNat = false := by
                unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
                have hlt0 : cr.toNat < si.core.arena.length := by
                  dsimp only [cr]; have := hcr_b.1; have := hcr_b.2.1; omega
                rw [List.getElem?_eq_getElem hlt0, Option.getD_some]
                have h0 : ((si.core.arena[cr.toNat]'hlt0) &&& 0x00080000#32) = 0#32 := by
                  simpa [cr, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
                    have := hcr_b.1; have := hcr_b.2.2.1; omega : cr.toNat < 2 ^ 64)] using hc
                simp [h0]
              rfast_line; c0_hsplit
              · let sz := si.core.arena[(BitVec.setWidth 64 cr + 2#64).toNat]'hcr2_lt
                have hcr2_bd := hcr_b.2.2.2.2.1
                have hsz_val : sz = si.core.arena[cr.toNat + 2]'hcr2_bd :=
                  red_ar_getElem_eq (by dsimp only [cr]; exact hcr_b.2.2.2.1)
                have hsz_eq : fullArenaClauseSize si cr.toNat = sz.toNat := by
                  rw [hsz_val]; unfold fullArenaClauseSize fullArenaClauseSizeCore
                  dsimp only [cr]
                  rw [List.getElem?_eq_getElem hcr2_bd, Option.getD_some]
                have hcr_end : cr.toNat + 3 + sz.toNat ≤ si.core.arena.length := by
                  rw [hsz_val]; exact hcr_b.2.2.2.2.2
                have hcr2_mod : ((si.scratch.red_refs[bi.toNat]'hbi_rr).toNat +
                    BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 =
                    (BitVec.setWidth 64 cr + 2#64).toNat := by
                  dsimp only [cr]; rw [hcr_b.2.2.2.1]; bv_omega
                have hsz_ge3 : 3 ≤ sz.toNat := by
                  have h := hc
                  rw [red_ar_getElem_eq (h2 := hcr2_lt) hcr2_mod] at h; exact h
                rfast_line; c0_hsplit
                · have hsz_le_cv : sz.toNat ≤ si.core.cur_vars := by
                    have hcv_lt : si.core.cur_vars < 2 ^ 64 := by
                      have := hspW.1.core_ok.cur_vars_le; omega
                    have h := hc
                    rw [red_ar_getElem_eq (h2 := hcr2_lt) hcr2_mod, ← hcv,
                      Nat.mod_eq_of_lt hcv_lt] at h
                    exact h
                  have hsz_le_mx : sz.toNat ≤ c.max_vars :=
                    Nat.le_trans hsz_le_cv hspW.1.core_ok.cur_vars_le
                  rfast_line; c0_hsplit
                  · have hcr3_64 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
                      have := cr.isLt; bv_omega
                    have hcr4_64 : (BitVec.setWidth 64 cr + 4#64).toNat = cr.toNat + 4 := by
                      have := cr.isLt; bv_omega
                    have hcr3_lt : (BitVec.setWidth 64 cr + 3#64).toNat < si.core.arena.length := by
                      rw [hcr3_64]; omega
                    have hcr4_lt : (BitVec.setWidth 64 cr + 4#64).toNat < si.core.arena.length := by
                      rw [hcr4_64]; omega
                    rfast_line
                    refine red_copy_sort_wp hSortCounts hinv_i hcr_mem_i hng_i hsz_eq hsz_le_mx
                      hcr_end fun s2 m2 hinv2 hng2 hsz2_eq => ?_
                    have ⟨hoom2, hm2⟩ := hinv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    have hlen2 := hinv2.2.1; have har2_len := hlen2.core_ok.arena_len_arr
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, har2, _, _, _, _⟩ :=
                      hinv2.2.2.1
                    have hcr_end_cap : cr.toNat + 3 + sz.toNat ≤ c.arena_cap := by
                      rw [← hspW.1.core_ok.arena_len_arr]; exact hcr_end
                    have har2_3' : (BitVec.setWidth 64 cr + 3#64).toNat < s2.core.arena.length := by
                      rw [hcr3_64, har2_len]; omega
                    have har2_4' : (BitVec.setWidth 64 cr + 4#64).toNat < s2.core.arena.length := by
                      rw [hcr4_64, har2_len]; omega
                    have har2_3 : cr.toNat + 3 < s2.core.arena.length := hcr3_64 ▸ har2_3'
                    have har2_4 : cr.toNat + 4 < s2.core.arena.length := hcr4_64 ▸ har2_4'
                    have hcr_mem2 : cr.toNat ∈ fullArenaClauseRefs s2 := by
                      rw [hinv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrefs]; exact hcr_mem_i
                    have hl0_2_lt : (s2.core.arena[(BitVec.setWidth 64 cr +
                        3#64).toNat]'har2_3').toNat < 2 * s2.core.cur_vars := by
                      rw [red_ar_getElem_eq (h2 := har2_3) hcr3_64]
                      refine red_lit_lt_of_arena hlen2.core_ok har2 hcr_mem2 hng2 (j := 0) ?_ har2_3
                      unfold fullArenaClauseSize at hsz2_eq; rw [hsz2_eq]
                      exact Nat.lt_of_lt_of_le (by decide) hsz_ge3
                    have hl1_2_lt : (s2.core.arena[(BitVec.setWidth 64 cr +
                        4#64).toNat]'har2_4').toNat < 2 * s2.core.cur_vars := by
                      rw [red_ar_getElem_eq (h2 := har2_4) hcr4_64]
                      refine red_lit_lt_of_arena hlen2.core_ok har2 hcr_mem2 hng2 (j := 1) ?_ har2_4
                      unfold fullArenaClauseSize at hsz2_eq; rw [hsz2_eq]
                      exact Nat.lt_of_lt_of_le (by decide) hsz_ge3
                    have h3? : si.core.arena[cr.toNat + 3]? =
                        some (si.core.arena[(BitVec.setWidth 64 cr + 3#64).toNat]'hcr3_lt) := by
                      rw [← hcr3_64]; exact List.getElem?_eq_getElem hcr3_lt
                    have h4? : si.core.arena[cr.toNat + 4]? =
                        some (si.core.arena[(BitVec.setWidth 64 cr + 4#64).toNat]'hcr4_lt) := by
                      rw [← hcr4_64]; exact List.getElem?_eq_getElem hcr4_lt
                    have heq3_bv :
                      (si.core.arena[(BitVec.setWidth 64 cr + 3#64).toNat]'hcr3_lt).toNat =
                        (si.core.arena[cr.toNat + 3]'(hcr3_64 ▸ hcr3_lt)).toNat :=
                      congrArg BitVec.toNat (Option.some.inj (by
                        rw [← h3?, List.getElem?_eq_getElem (hcr3_64 ▸ hcr3_lt)]))
                    have heq4_bv :
                      (si.core.arena[(BitVec.setWidth 64 cr + 4#64).toNat]'hcr4_lt).toNat =
                        (si.core.arena[cr.toNat + 4]'(hcr4_64 ▸ hcr4_lt)).toNat :=
                      congrArg BitVec.toNat (Option.some.inj (by
                        rw [← h4?, List.getElem?_eq_getElem (hcr4_64 ▸ hcr4_lt)]))
                    have hold0_lt :
                      (si.core.arena[(BitVec.setWidth 64 cr + 3#64).toNat]'hcr3_lt).toNat <
                        2 * s2.core.cur_vars := by
                      rw [heq3_bv, hinv2.2.2.2.2.2.2.2.2.2.2.1, ← hcv]
                      exact red_lit_lt_of_sparse hspW hcr_mem_i hng_i (j := 0)
                        (by rw [hsz_eq]; omega) (hcr3_64 ▸ hcr3_lt)
                    have hold1_lt :
                      (si.core.arena[(BitVec.setWidth 64 cr + 4#64).toNat]'hcr4_lt).toNat <
                        2 * s2.core.cur_vars := by
                      rw [heq4_bv, hinv2.2.2.2.2.2.2.2.2.2.2.1, ← hcv]
                      exact red_lit_lt_of_sparse hspW hcr_mem_i hng_i (j := 1)
                        (by rw [hsz_eq]; omega) (hcr4_64 ▸ hcr4_lt)
                    rfast_line
                    refine wp_join_state (ts := [i32, i32])
                      (α := BitVec 32 × BitVec 32 × FullState) (fun st => (st.1, st.2.1, ()))
                      (fun (l0, l1, s3) m3 => RedMidInv c F0 F_cur s R bn bi cr
                        (si.core.arena[(BitVec.setWidth 64 cr + 3#64).toNat]'hcr3_lt)
                        (si.core.arena[(BitVec.setWidth 64 cr + 4#64).toNat]'hcr4_lt) s3 m3 ∧
                        fullArenaClauseGarb s3 cr.toNat = false ∧
                        fullArenaClauseSize s3 cr.toNat = sz.toNat ∧
                        s3.core.arena[cr.toNat + 3]? = some l0 ∧
                        s3.core.arena[cr.toNat + 4]? = some l1 ∧
                        l0.toNat < 2 * s3.core.cur_vars ∧ l1.toNat < 2 * s3.core.cur_vars) ?_ ?_
                    · rintro _ ⟨l0, l1, s3⟩ m3 ⟨hinv3, hng3, hsz3, hl0_eq3, hl1_eq3, _, _⟩
                      have hcr_mem3 : cr.toNat ∈ fullArenaClauseRefs s3 := by
                        rw [hinv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrefs]; exact hcr_mem_i
                      have hcv3_s2 : s3.core.cur_vars = s2.core.cur_vars :=
                        hinv3.2.2.2.2.2.2.2.2.2.2.1.trans hinv2.2.2.2.2.2.2.2.2.2.2.1.symm
                      rfast_blk
                      exact red_rewatch_wp hUnwatch hWatchPush hmem hinv3 hcr_mem3 hng3
                        (by rw [hsz3]; exact hsz_ge3) (hcv3_s2 ▸ hold0_lt) (hcv3_s2 ▸ hold1_lt)
                        hl0_eq3 hl1_eq3 (fun sj mj hj => hJskip2 () mj (hJskip () mj ⟨sj, hj⟩)) hQ
                    · intro _ hJbw
                      have h_old0 : si.core.arena[cr.toNat + 3]?.getD 0#32 =
                          si.core.arena[(BitVec.setWidth 64 cr + 3#64).toNat]'hcr3_lt := by
                        rw [h3?, Option.getD_some]
                      have h_old1 : si.core.arena[cr.toNat + 4]?.getD 0#32 =
                          si.core.arena[(BitVec.setWidth 64 cr + 4#64).toNat]'hcr4_lt := by
                        rw [h4?, Option.getD_some]
                      exact red_best_watch_wp hWatchRank hinv2 hcr_mem2 hng2 hsz2_eq hsz_ge3
                        hcr_end_cap
                        (by rw [List.getElem?_eq_getElem har2_3]
                            exact congrArg some
                              (red_ar_getElem_eq (h1 := har2_3) (h2 := har2_3') hcr3_64.symm))
                        (by rw [List.getElem?_eq_getElem har2_4]
                            exact congrArg some
                              (red_ar_getElem_eq (h1 := har2_4) (h2 := har2_4') hcr4_64.symm))
                        hl0_2_lt hl1_2_lt fun la lb s3 m3 hinv3 hng3 hsz3 hla3 hlb3 hla hlb =>
                        hJbw (la, lb, s3) m3 ⟨h_old0 ▸ h_old1 ▸ hinv3, hng3, hsz3, hla3, hlb3, hla,
                          hlb⟩
                  · exact hskip2
                · exact hskip2
              · exact hskip2
            · exact hskip2
          · exact hskip_i
        · /- Loop 1 done (`bi = bn`): Loop 2 (Knuth Shell sort with full lexicographic compare) -/
          have hspA : FullSparseInv c F0 si := hspW.toSparse
          have hmemA : ∀ k < bn.toNat,
              (si.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs si := fun k hk => by
            rw [hrefs, hrr_eq]; exact hmem k hk
          have hmA0 : (FullMem c (rrState si si.scratch.red_refs) ⋆ R) mi := by
            rwa [red_rrState_self]
          rfast_line
          refine wp_while_state1 (α := BitVec 64) (fun st => st) (fun st => bn.toNat - st.toNat)
            (fun g mg => mg = mi ∧ 0 < g.toNat ∧ g.toNat ≤ bn.toNat) ?_ ?_
          · intro Jg hJg; rfast_line
            exact hJg 1#64 mi ⟨rfl, by decide, by bv_omega⟩
          · rintro Jg g mg ⟨hmg, hg_pos, hg_le⟩ ihg
            subst mg; rfast_blk; c0_hsplit
            · have hg_step := red_knuth_gap_step bn.isLt hc
              rfast_line
              exact ihg (g * 3#64 + 1#64) mi (by omega) ⟨rfl, by omega, hg_step.1⟩
            · refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
                (fun st => st.1) (fun st => st.1.toNat)
                (fun (gap, rrg) mgg => RedShellInv c si R bn gap rrg mgg) ?_ ?_
              · intro Jsh hJsh; rfast_line
                exact hJsh (g, si.scratch.red_refs) mi
                  ⟨hg_le, hspW.1.scratch_ok.red_refs_len, hmemA, hmA0⟩
              · rintro Jsh ⟨gap, rrg⟩ mgg ⟨hgap_le, hrrg_len, hrrg_mem, hm_gg⟩ ihsh
                rfast_blk; c0_hsplit
                · have hgap_pos : 0 < gap.toNat := by simpa using hc
                  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
                    (fun st => st.1) (fun st => bn.toNat - st.1.toNat)
                    (fun (i2, rrl) mll => RedShellInv c si R bn i2 rrl mll) ?_ ?_
                  · intro Ji2 hJi2; rfast_line
                    exact hJi2 (gap, rrg) mgg ⟨hgap_le, hrrg_len, hrrg_mem, hm_gg⟩
                  · rintro Ji2 ⟨i2, rrl⟩ mll ⟨hi2_le, hrrl_len, hrrl_mem, hm_ll⟩ ihi2
                    rfast_blk; c0_hsplit
                    · have hi2_lt : i2.toNat < bn.toNat := hc
                      have hi2_rr : i2.toNat < rrl.length := by omega
                      have hcr2_mem := red_rr_get_mem (by omega) hi2_lt hrrl_mem
                      have hcr2_b := red_cref_bounds hspA hcr2_mem
                      let cr2 := rrl[i2.toNat]'hi2_rr
                      have hcr2_0 : (BitVec.setWidth 64 cr2).toNat < si.core.arena.length := by
                        dsimp only [cr2]; have := hcr2_b.1; have := hcr2_b.2.1; bv_omega
                      have hcr2_2 : (BitVec.setWidth 64 cr2 + 2#64).toNat <
                          si.core.arena.length := by
                        dsimp only [cr2]; rw [hcr2_b.2.2.2.1]; exact hcr2_b.2.2.2.2.1
                      rfast_line
                      refine wp_join_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                        (fun st => st.1)
                        (fun (jf, rrj) mj => jf.toNat < bn.toNat ∧ RedShellInv c si R bn jf rrj mj)
                        ?_ ?_
                      · rintro _ ⟨jf, rrj⟩ mj ⟨hjf_lt, _, hrrj_len, hrrj_mem, hm_j⟩
                        rfast_blk
                        apply red_rr_store_wp (bn := bn) hjf_lt (by omega) hrrj_mem hcr2_mem hm_j
                        intro rrj' mj' hrrj' hmem' hm_j'
                        rfast_line
                        have hst := red_bv64_succ_le hi2_lt
                        exact ihi2 (i2 + 1#64, rrj') mj' hst.2
                          ⟨hst.1, hrrj'.trans hrrj_len, hmem', hm_j'⟩
                      · intro Jbrk hJbrk
                        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                          (fun st => st.1) (fun st => st.1.toNat)
                          (fun (sj, rrj) mj =>
                            sj.toNat < bn.toNat ∧ RedShellInv c si R bn sj rrj mj)
                          ?_ ?_
                        · intro Jsj hJsj; rfast_line
                          exact hJsj (i2, rrl) mll ⟨hi2_lt, hi2_le, hrrl_len, hrrl_mem, hm_ll⟩
                        · rintro Jsj ⟨sj, rrj⟩ mj ⟨hsj_lt, hsj_le, hrrj_len, hrrj_mem, hm_j⟩ ihsj
                          rfast_blk; c0_hsplit
                          · have hsjg : gap.toNat ≤ sj.toNat := by bv_omega
                            have hsub := red_bv64_sub_dec hsj_lt hgap_pos hsjg
                            have hdiff_lt := hsub.1
                            have hdiff_rr : (sj - gap).toNat < rrj.length := by omega
                            have hpcr_mem := red_rr_get_mem (by omega) hdiff_lt hrrj_mem
                            have hpcr_b := red_cref_bounds hspA hpcr_mem
                            let pcr := rrj[(sj - gap).toNat]'hdiff_rr
                            have hpcr_0 : (BitVec.setWidth 64 pcr).toNat < si.core.arena.length :=
                              by
                              dsimp only [pcr]; have := hpcr_b.1; have := hpcr_b.2.1; bv_omega
                            have hpcr_2 : (BitVec.setWidth 64 pcr + 2#64).toNat <
                              si.core.arena.length := by
                              dsimp only [pcr]; rw [hpcr_b.2.2.2.1]; exact hpcr_b.2.2.2.2.1
                            rfast_line
                            refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b)
                              (fun _ mpw => mpw = mj) ?_ ?_
                            · rintro _ pw mpw hmpw; subst mpw; rfast_blk; c0_hsplit
                              · exact hJbrk (sj, rrj) mj ⟨hsj_lt, hsj_le, hrrj_len, hrrj_mem, hm_j⟩
                              · apply red_rr_store_wp (bn := bn) hsj_lt (by omega) hrrj_mem
                                  hpcr_mem hm_j
                                intro rrj' mj' hrrj' hmem' hm_j'; rfast_line
                                exact ihsj (sj - gap, rrj') mj' hsub.2
                                  ⟨hdiff_lt, by omega, hrrj'.trans hrrj_len, hmem', hm_j'⟩
                            · intro Jpw hJpw
                              refine wp_join_group (fun _ m1 => m1 = mj) ?_ ?_
                              · rintro _ _ m1 hm1; subst m1; rfast_blk
                                refine wp_join_state1 (t := .bool) (α := Bool) (fun b =>
                                  b) (fun _ m2 => m2 = mj)
                                  (fun _ b m2 hm2 => by
                                      subst m2; rfast_blk; exact hJpw b mj rfl) fun Jpw2 hJpw2 => ?_
                                rfast_line; c0_hsplit
                                · rfast_line
                                  refine wp_join_state (ts := [.bool, i32, i32, i32, .bool])
                                    (α := Bool × BitVec 32 × BitVec 32 × BitVec 32 × Bool)
                                    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
                                    (fun _ mk => mk = mj) ?_ ?_
                                  · rintro _ ⟨pw, a, b, k, dec⟩ mk hmk; subst mk; rfast_blk
                                    refine wp_join_state1 (t := .bool) (α := Bool) (fun x =>
                                      x) (fun _ m3 => m3 = mj)
                                      (fun _ x m3 hm3 => by
                                          subst m3; rfast_blk
                                          exact hJpw2 x mj rfl) fun Jd hJd => ?_
                                    rfast_line; c0_hsplit
                                    · rfast_line; exact hJd pw mj rfl
                                    · refine wp_join_state1 (t := .bool) (α := Bool) (fun x =>
                                        x) (fun _ m4 => m4 = mj)
                                        (fun _ x m4 hm4 => by
                                            subst m4; rfast_blk
                                            exact hJd x mj rfl) fun Jd2 hJd2 => ?_
                                      rfast_line; c0_hsplit
                                      · rfast_line; exact hJd2 true mj rfl
                                      · refine wp_join_state1 (t := .bool) (α := Bool) (fun x =>
                                          x) (fun _ m5 => m5 = mj)
                                          (fun _ x m5 hm5 => by
                                              subst m5; rfast_blk
                                              exact hJd2 x mj rfl) fun Jd3 hJd3 => ?_
                                        rfast_line; c0_hsplit
                                        · rfast_line; c0_hsplit
                                          · rfast_line; exact hJd3 true mj rfl
                                          · rfast_line; c0_hsplit
                                            · rfast_line; c0_hsplit
                                              · rfast_line; exact hJd3 true mj rfl
                                              · rfast_line; exact hJd3 pw mj rfl
                                            · rfast_line; exact hJd3 pw mj rfl
                                        · rfast_line; exact hJd3 pw mj rfl
                                  · intro Jkbrk hJkbrk
                                    let psz :=
                                      si.core.arena[(BitVec.setWidth 64 pcr + 2#64).toNat]'hpcr_2
                                    let sz2 :=
                                      si.core.arena[(BitVec.setWidth 64 cr2 + 2#64).toNat]'hcr2_2
                                    have hpcr2_bd := hpcr_b.2.2.2.2.1
                                    have hcr2_2_bd := hcr2_b.2.2.2.2.1
                                    have hpsz_val : psz = si.core.arena[pcr.toNat + 2]'hpcr2_bd :=
                                      red_ar_getElem_eq (by dsimp only [pcr]; exact hpcr_b.2.2.2.1)
                                    have hsz2_val : sz2 = si.core.arena[cr2.toNat + 2]'hcr2_2_bd :=
                                      red_ar_getElem_eq (by dsimp only [cr2]; exact hcr2_b.2.2.2.1)
                                    have hpcr_end :
                                        pcr.toNat + 3 + psz.toNat ≤ si.core.arena.length := by
                                      rw [hpsz_val]; exact hpcr_b.2.2.2.2.2
                                    have hcr2_end :
                                        cr2.toNat + 3 + sz2.toNat ≤ si.core.arena.length := by
                                      rw [hsz2_val]; exact hcr2_b.2.2.2.2.2
                                    have hp2_mod :
                                      ((rrj[(sj - gap).toNat]'hdiff_rr).toNat + BitVec.toNat
                                        (2 : BitVec 64)) % 2 ^ 64 =
                                        (BitVec.setWidth 64 pcr + 2#64).toNat := by
                                          dsimp only [pcr]; rw [hpcr_b.2.2.2.1]; bv_omega
                                    have hc2_mod :
                                      ((rrl[i2.toNat]'hi2_rr).toNat + BitVec.toNat (2 : BitVec 64))
                                        % 2 ^ 64 =
                                        (BitVec.setWidth 64 cr2 + 2#64).toNat := by
                                          dsimp only [cr2]; rw [hcr2_b.2.2.2.1]; bv_omega
                                    refine wp_while_state (ts := [i32, i32, i32])
                                      (α := BitVec 32 × BitVec 32 × BitVec 32)
                                      (fun st => (st.1, st.2.1, st.2.2, ()))
                                      (fun st => psz.toNat - st.2.2.toNat)
                                      (fun (_, _, k) mk => mk = mj ∧ k.toNat ≤ psz.toNat) ?_ ?_
                                    · intro Jk hJk; rfast_line
                                      exact hJk (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32) mj
                                        ⟨rfl, Nat.zero_le _⟩
                                    · rintro Jk ⟨a, b, k⟩ mk ⟨hmk, hk_le⟩ ihk; subst mk; rfast_blk
                                      c0_hsplit
                                      · have hk_lt_p : k.toNat < psz.toNat := by
                                          have h := hc
                                          simp only [rrState_core', rrState_red_refs'] at h
                                          have hsub_eq :
                                              (2 ^ 64 - gap.toNat + sj.toNat) % 2 ^ 64 =
                                              (sj - gap).toNat := by bv_omega
                                          rw [red_ar_getElem_eq (h2 := hpcr_2) (by
                                              rw [red_ar_getElem_eq (h2 := hdiff_rr) hsub_eq]
                                              exact hp2_mod)] at h; exact h
                                        rfast_line; c0_hsplit
                                        · have hk_lt_c : k.toNat < sz2.toNat := by
                                            have h := hc
                                            simp only [rrState_core', rrState_red_refs'] at h
                                            rw [red_ar_getElem_eq (h2 := hcr2_2) hc2_mod] at h
                                            exact h
                                          have hpa :
                                            (BitVec.setWidth 64 pcr + 3#64 + BitVec.setWidth 64
                                              k).toNat < si.core.arena.length := by
                                            have h1 : (BitVec.setWidth 64 pcr + 3#64 +
                                              BitVec.setWidth 64 k).toNat = pcr.toNat + 3 +
                                                k.toNat := by have := pcr.isLt; bv_omega
                                            rw [h1]; omega
                                          have hca :
                                            (BitVec.setWidth 64 cr2 + 3#64 + BitVec.setWidth 64
                                              k).toNat < si.core.arena.length := by
                                            have h1 : (BitVec.setWidth 64 cr2 + 3#64 +
                                              BitVec.setWidth 64 k).toNat = cr2.toNat + 3 +
                                                k.toNat := by have := cr2.isLt; bv_omega
                                            rw [h1]; omega
                                          rfast_line
                                          refine wp_join_state1 (t := i32) (α := BitVec 32)
                                            (fun v => v) (fun _ mu => mu = mj) ?_ ?_
                                          · rintro _ pu mu hmu; subst mu; rfast_blk
                                            refine wp_join_state1 (t := i32) (α := BitVec 32)
                                              (fun v => v) (fun _ mu2 => mu2 = mj) ?_ ?_
                                            · rintro _ cu mu2 hmu2; subst mu2; rfast_blk; c0_hsplit
                                              · rfast_line
                                                exact hJkbrk (true, _, _, k, true) mj rfl
                                              · rfast_line; c0_hsplit
                                                · rfast_line
                                                  exact hJkbrk (false, _, _, k, true) mj rfl
                                                · rfast_line; have hst := red_bv32_succ_le hk_lt_p
                                                  exact ihk (_, _, k + 1#32) mj hst.2 ⟨rfl, hst.1⟩
                                            · intro Jcu hJcu
                                              exact red_tarjan_guard_wp _ (by rw [hcv]) Jcu
                                                (fun v => hJcu v mj rfl) hspA hm_j
                                          · intro Jpu hJpu
                                            exact red_tarjan_guard_wp _ (by rw [hcv]) Jpu
                                              (fun v => hJpu v mj rfl) hspA hm_j
                                        · rfast_line; exact hJkbrk (false, a, b, k, false) mj rfl
                                      · rfast_line; exact hJkbrk (false, a, b, k, false) mj rfl
                                · rfast_line; exact hJpw2 false mj rfl
                              · intro Jelse hJelse; rfast_line; c0_hsplit
                                · rfast_line; exact hJelse () mj rfl
                                · rfast_line; c0_hsplit
                                  · rfast_line; exact hJpw true mj rfl
                                  · rfast_line; exact hJelse () mj rfl
                          · exact hJbrk (sj, rrj) mj ⟨hsj_lt, hsj_le, hrrj_len, hrrj_mem, hm_j⟩
                    · have hdiv_le : (gap / 3#64).toNat ≤ bn.toNat := by
                        have := red_knuth_gap_div3 hgap_pos; omega
                      rfast_line
                      exact ihsh (gap / 3#64, rrl) mll (red_knuth_gap_div3 hgap_pos)
                        ⟨hdiv_le, hrrl_len, hrrl_mem, hm_ll⟩
                · rfast_line
                  exact hQ _ mgg (viv_sparse_with_rr hspA hrrg_len) hcl hcv hal hprb hfl hrefs
                    hrrg_len hrrg_mem hm_gg
    · exact absurd rfl hc

end

end LeanQbe.T.Examples.Kissat.Proof.Vivify
