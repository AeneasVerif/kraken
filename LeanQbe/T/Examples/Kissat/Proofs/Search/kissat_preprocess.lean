/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.CompactCall
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_preprocess`
(`Proofs.Search.kissat_preprocess`)

Verifies `kissat_preprocess_body` against `Spec.Search.preprocessSpec` (`SearchPrepMem` over `39`
arrays + `M6HdrExt`), using `set_option framecalc.check true` and zero `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Src.Search

private theorem luckyArrays_subset_preprocessArrs : luckyArrays ⊆ preprocessArrs := by decide

private theorem call_lucky_prep {Γ : Env}
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    {hp : BitVec 64} {F0 : CNF Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 0#64 ∨ r = 2#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      h'.extend_len.toNat ≤ h'.extend_cap.toNat →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_lucky" (Arg.var hp, ()) k) m := by
  have hm_carved : (LuckyMem hp h ext vs ⋆
      (ArrSet h (preprocessArrs.filter (· ∉ luckyArrays)) vs ⋆ R)) m := by
    unfold LuckyMem
    unfold SearchPrepMem at hm
    rw [ArrSet.carve luckyArrays luckyArrays_subset_preprocessArrs preprocessArrs_nodup
      luckyArrays_nodup] at hm
    simpa only [sep_assoc] using hm
  c0_hcall hLucky
  refine ⟨F0, h, ext, vs, ArrSet h (preprocessArrs.filter (· ∉ luckyArrays)) vs ⋆ R,
    searchSparseInv_toLucky hm6 hb hl hsp, hm_carved, fun r h' ext' vs' m' post hm' => ?_⟩
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ luckyArrays then vs' a else vs a
  have heq_sub : ∀ a ∈ luckyArrays, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ luckyArrays, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' luckyArrays vs' = ArrSet h' luckyArrays vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (preprocessArrs.filter (· ∉ luckyArrays)) vs =
      ArrSet h' (preprocessArrs.filter (· ∉ luckyArrays)) vs'' := by
    rw [ArrSet.congr_hdr post.cfg_eq]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_prep : (SearchPrepMem hp h' ext' vs'' ⋆ R) m' := by
    unfold SearchPrepMem
    rw [← ArrSet.merge luckyArrays luckyArrays_subset_preprocessArrs preprocessArrs_nodup
      luckyArrays_nodup]
    rw [← hset_in, ← hset_rest]
    unfold LuckyMem at hm'
    simpa only [sep_assoc] using hm'
  have hb' := searchHdrBounds_of_cfgEq_lucky post.cfg_eq post.cur_vars_eq hb post.lengths
  have hl' : ArrLensOk h' preprocessArrs vs'' := by
    intro a ha
    by_cases hm : a ∈ luckyArrays
    · rw [heq_sub a hm]
      have hll := post.lengths
      cases a <;> first
        | exact absurd hm (by decide)
        | (dsimp only [expectedArrLen]; first
            | exact hll.values_len | exact hll.lit_mark_len | exact hll.mark_len
            | exact hll.flags_len | exact hll.level_len | exact hll.reason_len
            | exact hll.trail_len | exact hll.trail_pos_len | exact hll.tmp_lits_len
            | exact hll.min_clr_len_arr | exact hll.frame_trail_len | exact hll.frame_dec_len
            | exact hll.watch_vec_len | exact hll.repr_len | exact hll.arena_len_arr
            | exact hll.watch_stk_len | exact hll.phases_len | exact hll.phases_target_len
            | exact hll.phases_best_len | exact hll.walk_best_len | exact hll.heap_len_arr
            | exact hll.pos_len | exact hll.shrink_stk_len | exact hll.q_prev_len
            | exact hll.q_next_len | exact hll.q_stamp_len | exact hll.wsort_len
            | exact hll.work_stk1_len | exact hll.work_stk2_len | exact hll.tarjan_mark_len
            | exact hll.tarjan_reach_len | exact hll.score_len | exact hll.last_learned_len
            | exact hll.delayed_len_arr | exact hll.red_refs_len | exact hll.extend_stk_len
            | exact hll.scratch_buf_len)
    · rw [heq_out a hm, expectedArrLen_congr_hdr post.cfg_eq a]
      exact hl a ha
  refine hk r h' ext' vs'' m' post.m6 post.cfg_eq hb' hl' post.ret_cases post.fuel_le
    post.unsat_of_20 (fun h02 => ?_) post.lengths.extend_len_le hm_prep
  have ⟨hsp_lk, hcl_lk⟩ := post.on_02 h02
  exact ⟨searchSparseInv_congr_lucky heq_sub (searchSparseInv_ofLucky hsp_lk), hcl_lk⟩

private def PrepInv (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  M6Geom hp ext ∧ CompactCfgCompat h0 h ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
    SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧ h.fuel.toNat ≤ h0.fuel.toNat

private structure PrepLoopSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals

private theorem prepRet0 {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr} {R : Mem 64 → Prop}
    {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h0.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ R) m') : Q (0#64, ()) m' :=
  hQ 0#64 h ext vs m' hm6 hc hb hl (.inl rfl) hfl (fun x => absurd x (by decide))
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) hm'

private theorem prepRet20 {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr} {R : Mem 64 → Prop}
    {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h0.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hu : F0.Unsat) (hm' : (SearchPrepMem hp h ext vs ⋆ R) m') : Q (20#64, ()) m' :=
  hQ 20#64 h ext vs m' hm6 hc hb hl (.inr (.inr (.inr rfl))) hfl (fun _ => hu)
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) hm'

private theorem prepRet10 {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr} {R : Mem 64 → Prop}
    {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h0.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hex : h.extend_len.toNat ≤ h.extend_cap.toNat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ R) m') : Q (10#64, ()) m' :=
  hQ 10#64 h ext vs m' hm6 hc hb hl (.inr (.inr (.inl rfl))) hfl
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) (fun _ => hex) hm'

private abbrev prepSweepExpr (hp : Val i64) (J3 : Cont []) : Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 512)) fun p =>
          .store (t := i64) (Arg.imm 0) (Arg.var p.fst) (.jump J3 ())) .nil)
        (fun Js =>
          .group (sig := [[]]) (fun Js_2 => Blocks.cons (fun _ =>
            .jnz (Arg.imm true)
              (.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect" (Arg.var hp, ()) fun p =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 2, ())) fun p1 =>
                  .jnz (Arg.var p1.fst) (.ret (Arg.imm 20, ()))
                    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 3, ())) fun p2 =>
                      .jnz (Arg.var p2.fst) (.jump Js.fst ())
                        (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p3 =>
                          .load i64 (Arg.var p3.fst) fun ld =>
                            .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                              fun p4 =>
                              .jnz (Arg.var p4.fst) (.jump Js.fst ())
                                (.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                                  (Arg.var hp, ()) fun p5 =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                    (Arg.var p5.fst, Arg.imm 1, ())) fun p6 =>
                                    .jnz (Arg.var p6.fst) (.ret (Arg.imm 20, ()))
                                      (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                        (Arg.var p5.fst, Arg.imm 2, ())) fun p7 =>
                                        .jnz (Arg.var p7.fst) (.jump Js.fst ())
                                          (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                            (Arg.var p.fst, Arg.imm 0, ())) fun p8 =>
                                            .jnz (Arg.var p8.fst)
                                              (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 152))
                                                fun p9 =>
                                                .load i64 (Arg.var p9.fst) fun ld =>
                                                  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144))
                                                    fun q =>
                                                    .load i64 (Arg.var q.fst) fun ld1 =>
                                                      .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                                                        (Arg.var ld, Arg.var ld1, ())) fun c =>
                                                        .jnz (Arg.var c.fst) (.jump Js.fst ())
                                                          (.jump Js_2.fst ()))
                                              (.jump Js_2.fst ())))))))
              (.jump Js.fst ())) .nil)
            (fun Js_2 => .jump Js_2.fst ()))) .nil)
    (fun Js =>
      .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 512)) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst ())
              (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                    .jnz (Arg.var p.fst) (.jump Js.fst ()) (.jump J3 ())))

private theorem prepSweep_wp {Γ : Env}
    (hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h0.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    {J3 : Cont []}
    (hJ3 : ∀ m3, (∃ h3 ext3 vs3, PrepInv F0 hp h0 h3 ext3 vs3 ∧
        (SearchPrepMem hp h3 ext3 vs3 ⋆ R) m3) → J3 () m3)
    (hinv2 : PrepInv F0 hp h0 h2 ext2 vs2) (hm2 : (SearchPrepMem hp h2 ext2 vs2 ⋆ R) m2) :
    wp Γ Q X (prepSweepExpr hp J3) m2 := by
  dsimp only [prepSweepExpr]
  refine wp_join0 (fun ms => PrepInv F0 hp h0 h2 ext2 vs2 ∧ (SearchPrepMem hp h2 ext2 vs2 ⋆ R) ms)
    ?_ ?_
  · intro _ ms ⟨hinv_s, hms⟩
    refine wp_join0 (fun mb => ∃ hb_s extb vsb,
        PrepInv F0 hp h0 hb_s extb vsb ∧ (SearchPrepMem hp hb_s extb vsb ⋆ R) mb) ?_ ?_
    · intro _ mb ⟨hb_s, extb, vsb, ⟨hm6b, hcb, hbb, hlb, hspb, hclb, hflb⟩, hmb⟩
      unfold SearchPrepMem at hmb
      sym =>
        fsteps_nogrp
        ftactic =>
          let hbf := hb_s.set_unflushed 0#64
          have hvb : searchView hbf = searchView hb_s := rfl
          refine ⟨hbf, extb, vsb,
            ⟨hm6b, hcb.trans (.of_cfgEq rfl), searchHdrBounds_of_view hvb hbb,
              arrLensOk_of_cfgEq rfl hlb, searchSparseInv_of_view hvb hspb, hclb, hflb⟩, ?_⟩
          rw [← ArrSet.congr_hdr (h := hb_s) (h' := hbf) rfl]
          framecalc
    · intro Jb hJb
      refine wp_while_state0
        (fun st : PrepLoopSt => st.h.cur_vars.toNat - st.h.trail_end.toNat)
        (fun st ma => PrepInv F0 hp h0 st.h st.ext st.vs ∧
          (SearchPrepMem hp st.h st.ext st.vs ⋆ R) ma)
        (fun Jw hJw => hJw ⟨h2, ext2, vs2⟩ _ ⟨hinv_s, hms⟩)
        (fun _ ⟨ha, exta, vsa⟩ ma ⟨⟨hm6a, hca, hba, hla, hspa, hcla, hfla⟩, hma⟩ ih => ?_)
      refine wp_jnz_true rfl ?_
      c0_hcall hSparse
      refine ⟨F0, ha, exta, vsa, R, hm6a, hba, hla, hspa, hcla, hma,
        fun r_s hs exts vss ms' hm6s hcfs hbs hls hsps hcvs hcls hfls hrs _ hte_s h20s _
          hms' => ?_⟩
      have hcs := hca.trans (.of_cfgEq hcfs)
      have hfls_le := hfls ▸ hfla
      unfold SearchPrepMem at hms'
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact prepRet20 hQ hs exts vss ms' hm6s hcs hbs hls hfls_le
              (h20s (by assumption)) hms'
        · ftactic => exact ⟨hs, exts, vss, ⟨hm6s, hcs, hbs, hls, hsps, hcls, hfls_le⟩, hms'⟩
        · ftactic =>
            obtain ⟨Fcs, hws⟩ := hsps
            c0_hcall hProp
            refine ⟨F0, Fcs, hs, exts, vss, R, hm6s, hbs, hls, hws, hms',
              fun r_p hp_s extp vsp mp hm6p hcfp hbp hlp hwp hcvp hclp hflp htep hrp h0p h1p _
                hmp => ?_⟩
            have hcp := hcs.trans (.of_cfgEq hcfp)
            have hclp' := hclp.trans hcls
            have hflp_le := Nat.le_trans hflp hfls_le
            have hspp : SearchSparseInv F0 hp_s vsp := ⟨Fcs, hwp⟩
            unfold SearchPrepMem at hmp
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hconfl := (h1p (by assumption)).2.2
                  exact prepRet20 hQ hp_s extp vsp mp hm6p hcp hbp hlp hflp_le
                    (level0_unsat_of_conflict hwp hclp' hconfl) hmp
              · ftactic => exact ⟨hp_s, extp, vsp, ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
              · ftactic => exact ⟨hp_s, extp, vsp, ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
              · ftactic =>
                  have hr1s : r_s = 1#64 := by
                    rcases hrs with rfl | rfl | rfl | rfl
                    · exact absurd rfl (by assumption)
                    · rfl
                    · exact absurd rfl (by assumption)
                    · exact absurd rfl (by assumption)
                  have hte_lt : ha.trail_end.toNat < hp_s.trail_end.toNat :=
                    Nat.lt_of_lt_of_le (hte_s hr1s) htep
                  have hte_le_cv : hp_s.trail_end.toNat ≤ hp_s.cur_vars.toNat :=
                    hbp.dense.trail_end_le
                  have hcv_eq : hp_s.cur_vars.toNat = ha.cur_vars.toNat := by rw [hcvp, hcvs]
                  have hmeas : hp_s.cur_vars.toNat - hp_s.trail_end.toNat <
                      ha.cur_vars.toNat - ha.trail_end.toNat := by omega
                  exact ih ⟨hp_s, extp, vsp⟩ mp hmeas
                    ⟨⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
  · intro Js hJs
    obtain ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ := hinv2
    unfold SearchPrepMem at hm2
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨h2, ext2, vs2, ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩

/-- WP soundness proof for `kissat_preprocess` against `Spec.Search.preprocessSpec`. -/
public theorem kissat_preprocess_wp (Γ : Env)
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hCompact : Γ.Has "kissat_compact" compactSpec)
    (hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    (hCompacting : Γ.Has "kissat_compacting" compactNeededSpec) :
    ∀ xs m Q X, preprocessSpec xs m Q X → Func.wp Γ kissat_preprocess_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0, hQ⟩
  unfold Func.wp kissat_preprocess_body
  let ret0 := prepRet0 hQ
  let ret20 := prepRet20 hQ
  let ret10 := prepRet10 hQ
  unfold SearchPrepMem at hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact ret0 h0 ext0 vs0 m hm60 (.refl h0) hb0 hl0 (Nat.le_refl _) hm0
    · ftactic => exact ret0 h0 ext0 vs0 m hm60 (.refl h0) hb0 hl0 (Nat.le_refl _) hm0
    · ftactic =>
        refine call_lucky_prep hLucky hm60 hb0 hl0 hsp0 hm0
          fun r1 h1 ext1 vs1 m1 hm61 hcfg1 hb1 hl1 hr1 hfl1 h20_1 h02_1 hex1 hm1 => ?_
        unfold SearchPrepMem at hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hr1_eq : r1 = 20#64 := by assumption
              rw [hr1_eq]
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              refine ret20 h1s ext1 vs1 _ hm61 (.of_cfgEq hcfg1)
                (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1) hfl1
                (h20_1 hr1_eq) ?_
              rw [← ArrSet.congr_hdr (h := h1) (h' := h1s) rfl]
              framecalc
          · ftactic =>
              have hr1_eq : r1 = 10#64 := by assumption
              rw [hr1_eq]
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              refine ret10 h1s ext1 vs1 _ hm61 (.of_cfgEq hcfg1)
                (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1) hfl1 hex1 ?_
              rw [← ArrSet.congr_hdr (h := h1) (h' := h1s) rfl]
              framecalc
          · ftactic =>
              have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
                rcases hr1 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd rfl (by assumption)
                · exact absurd rfl (by assumption)
              have ⟨hsp1, _⟩ := h02_1 hr02
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              have hsp1s := searchSparseInv_of_view hv1 hsp1
              refine ret20 h1s ext1 vs1 _ hm61 (.of_cfgEq hcfg1)
                (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1) hfl1
                (searchSparseInv_inconsistent_unsat hsp1s (by assumption)) ?_
              rw [← ArrSet.congr_hdr (h := h1) (h' := h1s) rfl]
              framecalc
          · ftactic =>
              have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
                rcases hr1 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd rfl (by assumption)
                · exact absurd rfl (by assumption)
              have ⟨hsp1, hcl1⟩ := h02_1 hr02
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              have hb1s := searchHdrBounds_of_view hv1 hb1
              have hl1s := arrLensOk_of_cfgEq rfl hl1
              have hsp1s := searchSparseInv_of_view hv1 hsp1
              have hc1s : CompactCfgCompat h0 h1s := .of_cfgEq hcfg1
              obtain ⟨F_cur1, hw1s⟩ := hsp1s
              c0_hcall hProp
              refine ⟨F0, F_cur1, h1s, ext1, vs1, R, hm61, hb1s, hl1s, hw1s, ?_,
                fun r2 h2 ext2 vs2 m2 hm62 hcfg2 hb2 hl2 hw2 _ hcl2 hfl2 _ hr2 h0_2 h1_2 _
                  hm2 => ?_⟩
              · unfold SearchPrepMem
                rw [← ArrSet.congr_hdr (h := h1) (h' := h1s) rfl]
                framecalc
              have hcl2s : h2.cur_level = 0#64 := hcl2.trans hcl1
              have hc2 : CompactCfgCompat h0 h2 := hc1s.trans (.of_cfgEq hcfg2)
              have hfl2_le : h2.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hfl2 hfl1
              have hsp2 : SearchSparseInv F0 h2 vs2 := ⟨F_cur1, hw2⟩
              unfold SearchPrepMem at hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hconfl := (h1_2 (by assumption)).2.2
                    exact ret20 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 hfl2_le
                      (level0_unsat_of_conflict hw2 hcl2s hconfl) hm2
                · ftactic => exact ret0 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 hfl2_le hm2
                · ftactic => exact ret0 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 hfl2_le hm2
                · ftactic =>
                    refine wp_join0 (fun m3 => ∃ h3 ext3 vs3,
                        PrepInv F0 hp h0 h3 ext3 vs3 ∧ (SearchPrepMem hp h3 ext3 vs3 ⋆ R) m3)
                      ?_ ?_
                    · intro _ m3 ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3⟩
                      unfold SearchPrepMem at hm3
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join0 (fun m4 => ∃ h4 ext4 vs4,
                              PrepInv F0 hp h0 h4 ext4 vs4 ∧
                                (SearchPrepMem hp h4 ext4 vs4 ⋆ R) m4) ?_ ?_
                          · intro _ m4 ⟨h4, ext4, vs4,
                                ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩, hm4⟩
                            unfold SearchPrepMem at hm4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ret20 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 hfl4
                                    (searchSparseInv_inconsistent_unsat hsp4 (by assumption)) hm4
                              · ftactic => exact ret0 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 hfl4 hm4
                              · ftactic =>
                                  obtain ⟨_, hw4⟩ := hsp4
                                  exact ret10 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 hfl4
                                    hw4.extend_len_le hm4
                              · ftactic =>
                                  c0_hcall hScale
                                  refine ⟨h4, array64 (hp - 2304#64) ext4 ⋆
                                    ArrSet h4 preprocessArrs vs4 ⋆ R,
                                    by framecalc using hm4, fun d1 => ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      c0_hcall hScale
                                      refine ⟨h4.set_probe_limit d1,
                                        array64 (hp - 2304#64) ext4 ⋆
                                          ArrSet (h4.set_probe_limit d1) preprocessArrs vs4 ⋆ R,
                                        ?_, fun d2 => ?_⟩
                                      · rw [← ArrSet.congr_hdr (h := h4)
                                            (h' := h4.set_probe_limit d1) rfl]
                                        framecalc
                                      let h4p := (h4.set_probe_limit d1).set_elim_limit d2
                                      have hv4 : searchView h4p = searchView h4 := rfl
                                      have hb4p := searchHdrBounds_of_view hv4 hb4
                                      have hl4p := arrLensOk_of_cfgEq rfl hl4
                                      have hsp4p := searchSparseInv_of_view hv4 hsp4
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          c0_hcall hProbe
                                          refine ⟨F0, h4p, ext4, vs4, R, hm64, hb4p, hl4p, hsp4p,
                                            hcl4, ?_,
                                            fun rp hp' extp vsp mp hm6p hcp hbp hlp hflp hrp hp20
                                              hp1 hmp => ?_⟩
                                          · unfold SearchPrepMem
                                            rw [← ArrSet.congr_hdr (h := h4) (h' := h4p) rfl]
                                            framecalc
                                          have hc_p := hc4.trans (.of_cfgEq hcp)
                                          have hflp_le := Nat.le_trans hflp hfl4
                                          unfold SearchPrepMem at hmp
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ret20 hp' extp vsp mp hm6p hc_p hbp hlp
                                                  hflp_le (hp20 (by assumption)) hmp
                                            · ftactic =>
                                                have hr1p : rp = 1#64 :=
                                                  Or.resolve_right hrp (by assumption)
                                                have ⟨hspp, _⟩ := hp1 hr1p
                                                exact ret20 hp' extp vsp mp hm6p hc_p hbp hlp
                                                  hflp_le (searchSparseInv_inconsistent_unsat hspp
                                                    (by assumption)) hmp
                                            · ftactic =>
                                                exact ret0 hp' extp vsp mp hm6p hc_p hbp hlp
                                                  hflp_le hmp
                                            · ftactic =>
                                                exact ret0 hp' extp vsp mp hm6p hc_p hbp hlp
                                                  hflp_le hmp
                                            · ftactic =>
                                                have hr1p : rp = 1#64 :=
                                                  Or.resolve_right hrp (by assumption)
                                                have ⟨hspp, hclp⟩ := hp1 hr1p
                                                refine wp_join0 (fun m5 => ∃ h5 ext5 vs5,
                                                    PrepInv F0 hp h0 h5 ext5 vs5 ∧
                                                      (SearchPrepMem hp h5 ext5 vs5 ⋆ R) m5) ?_ ?_
                                                · intro _ m5 ⟨h5, ext5, vs5,
                                                      ⟨hm65, hc5, hb5, hl5, hsp5, hcl5, hfl5⟩,
                                                      hm5⟩
                                                  unfold SearchPrepMem at hm5
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact ret20 h5 ext5 vs5 m5 hm65 hc5 hb5 hl5
                                                          hfl5 (searchSparseInv_inconsistent_unsat
                                                            hsp5 (by assumption)) hm5
                                                    · ftactic =>
                                                        exact ret0 h5 ext5 vs5 m5 hm65 hc5 hb5 hl5
                                                          hfl5 hm5
                                                    · ftactic =>
                                                        obtain ⟨_, hw5⟩ := hsp5
                                                        exact ret10 h5 ext5 vs5 m5 hm65 hc5 hb5 hl5
                                                          hfl5 hw5.extend_len_le hm5
                                                    · ftactic =>
                                                        c0_hcall hScale
                                                        refine ⟨h5, array64 (hp - 2304#64) ext5 ⋆
                                                          ArrSet h5 preprocessArrs vs5 ⋆ R,
                                                          by framecalc using hm5, fun e1 => ?_⟩
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            c0_hcall hScale
                                                            refine ⟨h5.set_probe_limit e1,
                                                              array64 (hp - 2304#64) ext5 ⋆
                                                                ArrSet (h5.set_probe_limit e1)
                                                                  preprocessArrs vs5 ⋆ R,
                                                              ?_, fun e2 => ?_⟩
                                                            · rw [← ArrSet.congr_hdr (h := h5)
                                                                  (h' := h5.set_probe_limit e1) rfl]
                                                              framecalc
                                                            let h5p :=
                                                              (h5.set_probe_limit e1).set_elim_limit
                                                                e2
                                                            have hv5 : searchView h5p =
                                                              searchView h5 := rfl
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                refine hQ 1#64 h5p ext5 vs5 _
                                                                  hm65 (hc5.trans (.of_cfgEq rfl))
                                                                  (searchHdrBounds_of_view hv5 hb5)
                                                                  (arrLensOk_of_cfgEq rfl hl5)
                                                                  (.inr (.inl rfl)) hfl5
                                                                  (fun x => absurd x (by decide))
                                                                  (fun _ => ⟨searchSparseInv_of_view
                                                                    hv5 hsp5, hcl5⟩)
                                                                  (fun x => absurd x (by decide)) ?_
                                                                rw [← ArrSet.congr_hdr
                                                                  (h := h5) (h' := h5p) rfl]
                                                                framecalc
                                                · intro J5 hJ5
                                                  c0_hcall hCompacting
                                                  have hmp_s : (Eq (hp'.At hp) ⋆
                                                      (array64 (hp - 2304#64) extp ⋆
                                                      ArrSet hp' preprocessArrs vsp ⋆ R)) mp := by
                                                    framecalc using hmp
                                                  refine ⟨hp', array64 (hp - 2304#64) extp ⋆
                                                    ArrSet hp' preprocessArrs vsp ⋆ R,
                                                    searchHdrBounds_cur_vars_lt_2p60 hbp, hmp_s,
                                                    fun b _ => ?_⟩
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        refine call_compact_prep hCompact hm6p hbp
                                                          hlp hspp hmp fun rc hc' extc vsc mc hm6c
                                                          hcc hbc hlc hrc hflc hc20 hc1 hmc => ?_
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              exact ret20 hc' extc vsc mc hm6c
                                                                (hc_p.trans hcc) hbc hlc
                                                                (Nat.le_trans hflc hflp_le)
                                                                (hc20 (by assumption)) hmc
                                                          · ftactic =>
                                                              exact ret0 hc' extc vsc mc hm6c
                                                                (hc_p.trans hcc) hbc hlc
                                                                (Nat.le_trans hflc hflp_le) hmc
                                                          · ftactic =>
                                                              have ⟨hspc, hclc⟩ :=
                                                                hc1 (by assumption)
                                                              exact ⟨hc', extc, vsc,
                                                                ⟨hm6c, hc_p.trans hcc, hbc, hlc,
                                                                  hspc, hclc,
                                                                  Nat.le_trans hflc hflp_le⟩, hmc⟩
                                                    · ftactic =>
                                                        exact ⟨hp', extp, vsp,
                                                          ⟨hm6p, hc_p, hbp, hlp, hspp, hclp,
                                                            hflp_le⟩, hmp⟩
                          · intro J4 hJ4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine call_compact_prep hCompact hm63 hb3 hl3 hsp3 hm3
                                    fun rc hc' extc vsc mc hm6c hcc hbc hlc hrc hflc hc20 hc1
                                      hmc => ?_
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact ret20 hc' extc vsc mc hm6c (hc3.trans hcc) hbc hlc
                                          (Nat.le_trans hflc hfl3) (hc20 (by assumption)) hmc
                                    · ftactic =>
                                        exact ret0 hc' extc vsc mc hm6c (hc3.trans hcc) hbc hlc
                                          (Nat.le_trans hflc hfl3) hmc
                                    · ftactic =>
                                        have ⟨hspc, hclc⟩ := hc1 (by assumption)
                                        exact ⟨hc', extc, vsc,
                                          ⟨hm6c, hc3.trans hcc, hbc, hlc, hspc, hclc,
                                            Nat.le_trans hflc hfl3⟩, hmc⟩
                              · ftactic =>
                                  exact ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩,
                                    hm3⟩
                              · ftactic =>
                                  exact ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩,
                                    hm3⟩
                    · intro J3 hJ3
                      exact prepSweep_wp hSparse hProp hQ hJ3
                        ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ hm2

end LeanQbe.T.Examples.Kissat.Proofs.Search