/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeHelpers
public import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeLoops2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
/-!
# FrameCalc WP Proof of `kissat_large_on_the_fly_strengthen`
(`Proofs.Deduce.kissat_large_on_the_fly_strengthen`)
Small-footprint `6`-array WP proof of `kissat_large_on_the_fly_strengthen_body` against
`Spec.Deduce.largeOtfsSpec`.
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce
open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common
local macro "fs" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; ftactic => $t))
local macro "fsa" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; all_goals ftactic =>
    (first | (exfalso; first | omega | (simp_all; done)) | ($t))))
/-! ## 6. Tail Composition & Full `kissat_large_on_the_fly_strengthen_wp` -/
private theorem otfsActCnt_eq_zero_add (lvl ar : List (BitVec 32)) (cref : Nat) :
    ∀ m, (∀ k, 2 ≤ k → k < 2 + m →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) →
      otfsActCnt lvl ar cref (2 + m) = 0
  | 0, _ => otfsActCnt_two lvl ar cref
  | m + 1, h => by
    have hs := otfsActCnt_succ (lvl := lvl) (arena := ar) (cref := cref) (j := 2 + m) (by omega)
    have hz := h (2 + m) (by omega) (by omega)
    have ih := otfsActCnt_eq_zero_add lvl ar cref m (fun k hk1 hk2 => h k hk1 (by omega))
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, hs, ih, Nat.zero_add, ite_eq_right (by omega)]

private noncomputable def otfsShrinkTailAst (hp pArena pLevel : BitVec 64) (cref l0 uip : BitVec 32)
    (old_sz : Nat) : Expr Val Cont [.bool] :=
  otfsLoop2Ast pArena pLevel (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 old_sz) fun p =>
    otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref (BitVec.ofNat 32 old_sz) p.snd.fst uip
      (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) p.snd.snd.fst
        (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref))
private theorem otfs_shrink_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u old_sz : Nat} {hp pArena pLevel : BitVec 64}
    {h h2 h2_real : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {cref l0 uip bl_max l1 : BitVec 32}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hoom2_eq : h2 = h2_real.set_oom 1#64)
    (hact_ge : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hmax_inv : OtfsMaxLvlInv vs.arena vs.level cref.toNat old_sz bl_max l1)
    (hex2 : SparseWatchLargePairs0Except h2_real vs2 cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat))
    (har_p : pArena = h2_real.arena) (hlv_p : pLevel = h2_real.level)
    (hm2 : (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs vs2 ⋆ R) m2)
    (hPost : ∀ (h5 : FullHdr) (fl3 ar4 wstk5 gu3 : List (BitVec 32)) (m5 : Mem 64),
      let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5, glue_used := gu3 }
      OtfsLargeHdrPres h2_real h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur idx_u h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena → gu3[23]? = vs2.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb ar4 r = arenaClauseGarb vs.arena r) →
      cref.toNat ∈ arenaClauseRefs h5 ar4 →
      arenaClauseGarb ar4 cref.toNat = false → (∀ l ∈ arenaClauseLits ar4 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m5 → Q (true, ()) m5) :
    wp Γ Q X (otfsShrinkTailAst hp pArena pLevel cref l0 uip old_sz) m2 := by
  have h2r_ar : h2_real.arena = h2.arena := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_lv : h2_real.level = h2.level := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_cv : h2_real.cur_vars = h2.cur_vars := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_al : h2_real.arena_len = h2.arena_len := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_dm : h2_real.dense_mode = h2.dense_mode := by rw [hoom2_eq]; cases h2_real; rfl
  have hbl_pos : 0 < bl_max.toNat := by
    rcases Nat.eq_zero_or_pos bl_max.toNat with h0 | hpos
    · have hzb : bl_max = 0#32 := BitVec.eq_of_toNat_eq h0
      have h4_old := ctx.h4_old
      have hz_cnt := otfsActCnt_eq_zero_add vs.level vs.arena cref.toNat (old_sz - 2)
        (fun k hk1 hk2 => hmax_inv.1 hzb k hk1 (by omega))
      rw [show 2 + (old_sz - 2) = old_sz by omega] at hz_cnt; omega
    · exact hpos
  obtain ⟨j_max, hj2, hj_lt, hl1_eq, hbl_eq, hmax_lt, hmax_le⟩ := hmax_inv.2 hbl_pos
  subst har_p; subst hlv_p; rw [arrSet_unpack_otfsLarge] at hm2; unfold otfsShrinkTailAst
  refine otfs_loop2_wp (h2 := h2_real) (pArena := h2_real.arena) (pLevel := h2_real.level)
    (m := m2) ctx.hok ctx.h3o ctx.h4_old hs01 ctx.hvs2_ar ctx.hlits
    (by rw [← ctx.hvs2_lvl]; framecalc) rfl rfl
    _ fun _ nsz bp bl_v ar_cur origMap m3 hinv hnsz_lt _ hbp2 hbp_inv hm3 => by
    clear hm2
    have hnsz3 : 3 ≤ nsz := hinv.hact ▸ hact_ge
    refine otfs_hdr_wp hMark ctx hoom2_eq (m := m3) hnsz3 hnsz_lt hinv (by framecalc) rfl _
      fun fl3 ar3 gu3 m3' hok3 hw3 hrefs3 hgu3_23 hcref3 hsz3 hng3 har3_l0 hlits3 _ hout3
        hmap3 hm3' => by
        clear hm3
        have hbp_ge1 : 1 ≤ bp := (hbp2 (by omega)).1
        have hbp_lt : bp < arenaClauseSize ar3 cref.toNat := by rw [hsz3]; exact (hbp2 (by omega)).2
        dsimp only
        refine otfs_swap_bp_wp (pArena := h2_real.arena) (m := m3') hok3 hw3 ctx.hoom2 hcref3 hng3
          hbp_ge1 hbp_lt (by rw [← h2r_ar]; framecalc) h2r_ar _
          fun ar4 m4 hok4 hw4 hrefs4 hng4 hperm4 har4_3_s har4_bp_s hout4 hm4 => by
            clear hm3'
            have hcv2 := otfs_hcv ctx.hpr2
            let vs3 := { vs2 with flags := fl3, arena := ar3, glue_used := gu3 }
            obtain ⟨jb, hjb2, hjb_map, hjb_lv, _, hjb_all⟩ := hbp_inv (by omega)
            have hjb_in : jb ∈ origMap := List.mem_of_getElem? hjb_map
            have hjb_lt : jb < old_sz := hinv.hlt_map jb hjb_in
            have hj_in : j_max ∈ origMap :=
              hinv.hcov j_max hj2 hj_lt (by rw [← hl1_eq, ← hbl_eq]; exact hbl_pos)
            have hbl_eq' : bl_max =
                vs.level[(vs.arena[cref.toNat + 3 + j_max]?.getD 0#32).toNat / 2]?.getD 0#32 := by
              rw [← hl1_eq]; exact hbl_eq
            have hjb_eq_jmax : jb = j_max := by
              rcases Nat.lt_trichotomy jb j_max with hlt | heq | hgt
              · have h1 := hmax_lt jb hjb2 hlt
                have h2 := (hjb_all j_max hj_in hj2).2 (Nat.le_of_lt hlt)
                rw [← hjb_lv] at h1; rw [← hbl_eq'] at h2; omega
              · exact heq
              · have h1 := (hjb_all j_max hj_in hj2).1 hgt
                have h2 := hmax_le jb (Nat.le_of_lt hgt) hjb_lt
                rw [← hbl_eq'] at h1; rw [← hjb_lv] at h2; omega
            rw [hjb_eq_jmax] at hjb_map
            have har3_bp : ar3[cref.toNat + 3 + bp]? = some l1 := by
              rw [hmap3 bp (hbp2 (by omega)).2, hjb_map, Option.getD_some, hl1_eq,
                List.getElem?_eq_getElem (by rw [ctx.hok.arena_len_arr]; have := ctx.h3o; omega),
                Option.getD_some]
            have har4_3 : ar4[cref.toNat + 3]? = some l0 := har4_3_s.trans har3_l0
            have har4_4 : ar4[cref.toNat + 4]? = some l1 := har4_bp_s.trans har3_bp
            have hex2_mid : SparseWatchLargePairs0Except h2 vs2 cref.toNat
                (fun l => l = l0.toNat ∨ l = l1.toNat) := fun hdm l hl => by
              have hp := hex2 (h2r_dm ▸ hdm) l (h2r_cv.symm ▸ hl)
              exact ⟨hp.1, fun pr hmem => ⟨h2r_cv ▸ (hp.2 pr hmem).1,
                by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [← h2r_al],
                (hp.2 pr hmem).2.2⟩⟩
            have hex4_mid := otfs_except_arena_upd ctx.hw2 rfl rfl rfl (hrefs4.trans hrefs3)
              ctx.hcref2 ctx.hng2 (fun q hq => by
                rw [ctx.hsz2] at hq
                have hq3 : q < cref.toNat ∨
                    cref.toNat + 3 + arenaClauseSize ar3 cref.toNat ≤ q := by
                  rw [hsz3]; exact hq.elim Or.inl (fun h1 => Or.inr (by omega))
                exact (hout4 q hq3).trans (hout3 q hq)) hex2_mid
            have hex4 : SparseWatchLargePairs0Except h2_real { vs2 with arena := ar4 } cref.toNat
                (fun l => l = l0.toNat ∨ l = l1.toNat) := fun hdm l hl => by
              have hp := hex4_mid (h2r_dm.symm ▸ hdm) l (h2r_cv ▸ hl)
              exact ⟨hp.1, fun pr hmem => ⟨h2r_cv.symm ▸ (hp.2 pr hmem).1,
                by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [h2r_al],
                (hp.2 pr hmem).2.2⟩⟩
            have hex4_v4 : SparseWatchLargePairs0Except h2_real { vs3 with arena := ar4 }
                cref.toNat (fun l => l = l0.toNat ∨ l = l1.toNat) :=
              fun hdm l hl => hex4 hdm l hl
            obtain ⟨hw4_real, hlp4⟩ :=
              otfs_restore_after_swap_bp hoom2_eq hw4 hex4_v4 har4_3 har4_4
            have hok4_real : OtfsLargeOk h2_real { vs3 with arena := ar4 } := by
              have hal2r : h2_real.arena_len = h2.arena_len := h2r_al
              have hac2r : h2_real.arena_cap = h2.arena_cap := by
                rw [hoom2_eq]; cases h2_real; rfl
              have hmv2r : h2_real.max_vars = h2.max_vars := by
                rw [hoom2_eq]; cases h2_real; rfl
              have hwc2r : h2_real.wcap = h2.wcap := by rw [hoom2_eq]; cases h2_real; rfl
              have hwl2r : h2_real.wlen = h2.wlen := by rw [hoom2_eq]; cases h2_real; rfl
              have hcv_le2r : h2_real.cur_vars.toNat ≤ h2_real.max_vars.toNat := by
                rw [h2r_cv, hmv2r]; exact hok4.cur_vars_le
              have hte2r : h2_real.trail_end = h2.trail_end := by
                rw [hoom2_eq]; cases h2_real; rfl
              exact {
                max_vars_lt := hmv2r ▸ hok4.max_vars_lt
                arena_cap_lt := hac2r ▸ hok4.arena_cap_lt
                wcap_lt := hwc2r ▸ hok4.wcap_lt
                cur_vars_le := hcv_le2r
                trail_end_le := by rw [hte2r, h2r_cv]; exact hok4.trail_end_le
                arena_len_le := hac2r ▸ hal2r ▸ hok4.arena_len_le
                wlen_le := hwl2r ▸ hwc2r ▸ hok4.wlen_le
                arena_len_arr := hac2r ▸ hok4.arena_len_arr
                level_len := hmv2r ▸ hok4.level_len
                flags_len := hmv2r ▸ hok4.flags_len
                watch_vec_len := hmv2r ▸ hok4.watch_vec_len
                watch_stk_len := hwc2r ▸ hok4.watch_stk_len
                wsort_len := hmv2r ▸ hok4.wsort_len
                glue_used_len := hok4.glue_used_len }
            have hcref4_real : cref.toNat ∈ arenaClauseRefs h2_real ar4 := by
              have hr := hrefs4 ▸ hcref3; unfold arenaClauseRefs at hr ⊢; rwa [h2r_al]
            have hl1_bd : (ar4[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2_real.cur_vars.toNat := by
              rw [har4_4, Option.getD_some, h2r_cv, hcv2]; exact hl1_lt
            have hslot : ((ar4[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
                (ar4[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
                (ar4[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat := fun _ =>
              Or.inl (by rw [har4_3, Option.getD_some])
            refine otfs_loop4_wp (hp := hp) (pArena := h2_real.arena)
              (vs4 := { vs3 with arena := ar4 }) hok4_real hw4_real hlp4 hcref4_real hng4
              (by rw [h2r_cv, hcv2]; exact hl0_lt) hl1_bd hslot
              (by rw [arrSet_unpack_otfsLarge, ctx.hvs2_lvl, h2r_ar, h2r_lv]
                  dsimp only [vs3]; framecalc) rfl
              fun h5 wstk5 m5 hpr5 hok5 hw5 hlp5 hm5 => by
                let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5,
                                      glue_used := gu3 }
                have hrefs5 : arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena := by
                  have ha5 := otfs_hal hpr5
                  exact (show arenaClauseRefs h5 ar4 = arenaClauseRefs h2 ar4 by
                    unfold arenaClauseRefs; rw [ha5, h2r_al]).trans ((hrefs4.trans hrefs3).trans
                    ctx.hrefs_v12)
                have hcref5 : cref.toNat ∈ arenaClauseRefs h5 ar4 :=
                  hrefs5 ▸ ctx.hrefs_v12 ▸ hrefs3 ▸ hcref3
                have hsub4 : ∀ l ∈ arenaClauseLits ar4 cref.toNat,
                    l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat :=
                  fun l hl => hlits3 l (hperm4.mem_iff.mp hl)
                have hng_oth : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
                    arenaClauseGarb ar4 r = arenaClauseGarb vs.arena r :=
                  otfs_garb_pres_of_out ctx.hw ctx.hcref (fun q hq => by
                    have h3o := ctx.h3o
                    have hsz0 : arenaClauseSize vs.arena cref.toNat = old_sz := by
                      rw [← ctx.hsz2]; unfold arenaClauseSize; rw [ctx.hvs2_ar]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    rw [hsz0] at hq
                    have hq3 :
                        q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize ar3 cref.toNat ≤ q := by
                      rw [hsz3]; exact hq.elim Or.inl (fun h1 => Or.inr (by omega))
                    refine (hout4 q hq3).trans ((hout3 q hq).trans ?_)
                    rw [ctx.hvs2_ar, List.getElem?_set_ne (by omega),
                      List.getElem?_set_ne (by omega)])
                have hok5' := otfsLargeOk_with (vs' := vs5) hok5 (otfsLargeHdrPres_refl h5)
                  hok5.wlen_le hok5.arena_len_arr hok5.level_len hok5.flags_len hok5.watch_vec_len
                  hok5.watch_stk_len hok5.wsort_len hok5.glue_used_len
                rw [arrSet_unpack_otfsLarge] at hm5
                exact hPost h5 fl3 ar4 wstk5 gu3 m5 hpr5 hok5' hw5 hlp5 hrefs5 hgu3_23
                  hng_oth hcref5 hng4 hsub4 (by rw [arrSet_unpack_otfsLarge]; framecalc)
private theorem otfs_cref_mask_30 {cref : BitVec 32} (hlt30 : cref.toNat < 2 ^ 30) :
    (cref &&& 0xC0000000#32) = 0#32 := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h30 : 30 ≤ i
  · rw [BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt30
        (Nat.pow_le_pow_right (by decide) h30))]
    simp
  · have hm : (0xC0000000#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit,
        Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod,
        show (0xC0000000#32 : BitVec 32).toNat = 2 ^ 30 * 3 from rfl,
        show (2 ^ 30 * 3 : Nat) = 2 ^ i * (2 * (2 ^ (29 - i) * 3)) by
          have hi30 : i + 1 + (29 - i) = 30 := by omega
          rw [← hi30, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl,
        Nat.mul_div_right _ (Nat.two_pow_pos i), Nat.mul_mod_right]
      rfl
    simp [hm]

private theorem otfs_oom_fail_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h h1 h_p : FullHdr} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {cref l1 : BitVec 32} {wv2 ws2 wso2 : List (BitVec 32)}
    {Q : Post [.bool]} {m_p' : Mem 64}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu_cut : idx_u < cut)
    (hpr_hp : OtfsLargeHdrPres h h_p) (hpr1 : OtfsLargeHdrPres h h1)
    (hpr_p : OtfsLargeHdrPres h1 h_p) (hoom_p : h_p.oom = h1.oom)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h1 vs1)
    (hlp1 : SparseWatchLargePairs0 h1 vs1)
    (hwl2 : h_p.wlen.toNat ≤ h_p.wcap.toNat) (hmv1 : h1.max_vars = h.max_vars)
    (hwc1 : h1.wcap = h.wcap) (hwv2 : wv2.length = 4 * h1.max_vars.toNat)
    (hws2 : ws2.length = h1.wcap.toNat) (hwso2 : wso2.length = 2 * h1.max_vars.toNat)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat) (hvs1_ar : vs1.arena = vs.arena)
    (hlay2_p : WatchStackLayout h_p wv2 ws2)
    (hokF_p : false = false → l1.toNat < 2 * h1.cur_vars.toNat →
      watchSize wv2 l1.toNat = watchSize vs1.watch_vec l1.toNat ∧
      ∀ k < watchSize vs1.watch_vec l1.toNat,
        ws2[watchOff wv2 l1.toNat + k]? = vs1.watch_stk[watchOff vs1.watch_vec l1.toNat + k]?)
    (hoth_p : ∀ l < 2 * h1.cur_vars.toNat, l ≠ l1.toNat →
      watchSize wv2 l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        ws2[watchOff wv2 l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]?)
    (hm_p' : (Eq ((h_p.set_oom 1#64).At hp) ⋆ ArrSet (h_p.set_oom 1#64) otfsLargeArrs
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } ⋆ R) m_p')
    (hPost_h : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) : Q (false, ()) m_p' := by
  have hcv1 := otfs_hcv hpr1
  have hslices_f : ∀ l < 2 * h1.cur_vars.toNat,
      watchSize wv2 l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        ws2[watchOff wv2 l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]? :=
    fun l hl => by
      by_cases hll : l = l1.toNat
      · subst hll; exact hokF_p rfl (by rw [hcv1]; exact hl1_lt)
      · exact hoth_p l hl hll
  have hw1_ar : SparseWatchesInv F_cur h1 vs.arena vs1.watch_vec vs1.watch_stk :=
    hvs1_ar ▸ hw1.watches
  have hmw_f := sparseWatchesInv_of_defrag hw1_ar (h' := h_p)
    (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
    (congrArg DeduceStaticHdr.arena_len hpr_p.static) hlay2_p hslices_f hoom_p
  have hlp_f : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 h_p
        { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } :=
    fun _ hdm l hl => by
      have hcv_p : h_p.cur_vars = h1.cur_vars := congrArg DeduceStaticHdr.cur_vars hpr_p.static
      have hal_p : h_p.arena_len = h1.arena_len := congrArg DeduceStaticHdr.arena_len hpr_p.static
      have hdm_p : h_p.dense_mode = h1.dense_mode :=
        congrArg DeduceStaticHdr.dense_mode hpr_p.static
      have hp_ := hlp1 (hdm_p ▸ hdm) l (hcv_p ▸ hl)
      have hcongr := arenaWatchLargePairs_congr_slice
        (w1 := ws2) (w2 := vs1.watch_stk) (p1 := watchOff wv2 l)
        (p2 := watchOff vs1.watch_vec l) (rem := watchSize vs1.watch_vec l)
        (hslices_f l (hcv_p ▸ hl)).2
      rw [(hslices_f l (hcv_p ▸ hl)).1, hcongr]
      exact ⟨hp_.1, fun pr hmem => ⟨hcv_p ▸ (hp_.2 pr hmem).1,
        by have hr := (hp_.2 pr hmem).2.1
           unfold arenaClauseRefs at hr ⊢; dsimp only
           rw [← hal_p, hvs1_ar] at hr; exact hr,
        fun hoom hng => hvs1_ar ▸ (hp_.2 pr hmem).2.2 hoom (hvs1_ar ▸ hng)⟩⟩
  exact otfs_oom_post hok hw hiu_cut hpr_hp hwl2 (hmv1 ▸ hwv2)
    (hwc1 ▸ hws2) (hmv1 ▸ hwso2) hmw_f hlp_f hm_p' hPost_h

private theorem otfs_after_push_swap01 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut j_max : Nat}
    {h h1 : FullHdr} {vs : ArrVals} {cref l0 l1 uip : BitVec 32}
    {wlen2 wus2 : BitVec 64} {wv1 ws1 wso1 wv2 ws2 wso2 : List (BitVec 32)}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hpr1 : OtfsLargeHdrPres h h1)
    (hok1 : OtfsLargeOk h1 { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h1
      { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hlp1 : SparseWatchLargePairs0 h1
      { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hj2 : 2 ≤ j_max) (hj_lt : j_max < arenaClauseSize vs.arena cref.toNat)
    (hl1_eq : l1 = vs.arena[cref.toNat + 3 + j_max]?.getD 0#32)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hpost_p : PushWatchPost h1 wv1 ws1 l1 (l0 &&& pwLitMask) cref 2#32
      true wlen2 wv2 ws2 wso2) :
    let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
    let h_p := (h1.set_wlen wlen2).set_wusable wus2
    let vs_p := { vs1 with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
    let ar1 := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
    let vs_sw := { vs_p with arena := ar1 }
    WatchStackLayout h_p wv2 ws2 ∧ h_p.dense_mode = 0#64 ∧
    OtfsLargeOk h_p vs_sw ∧ OtfsLargeOk (h_p.set_oom 1#64) vs_p ∧
    DeduceCutCoreInvW F0 F_cur cut (h_p.set_oom 1#64) vs_sw ∧
    arenaClauseRefs (h_p.set_oom 1#64) vs_sw.arena =
      arenaClauseRefs (h_p.set_oom 1#64) vs_p.arena ∧
    arenaClauseGarb vs_sw.arena cref.toNat = false ∧
    SparseWatchLargePairs0Except h_p vs_sw cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat ∨ l = uip.toNat) := by
  intro vs1 h_p vs_p ar1 vs_sw
  have hac := hok.arena_cap_lt; unfold dimacsBound at hac
  have hwf := hw.arena.refs_wf cref.toNat hcref; have h3_old : 3 ≤ _ := hwf.2.1
  have hal1 := otfs_hal hpr1; have hcv1 := otfs_hcv hpr1
  have hcref1 : cref.toNat ∈ arenaClauseRefs h1 vs1.arena := by
    unfold arenaClauseRefs; rw [hal1]; exact hcref
  obtain ⟨hwl2, hwv2, hws2, hwso2, hlay2, hoth_p, hokT_p, _⟩ := hpost_p
  have hpr_p := otfsLargeHdr_set_wlen_wusable h1 wlen2 wus2
  have hlay2_p : WatchStackLayout h_p wv2 ws2 := by
    dsimp only [h_p]; cases h1
    exact ⟨hlay2.bounds, hlay2.pos_off, hlay2.disjoint, hlay2.no_sentinel⟩
  obtain ⟨_, _, hsz_p, hpref_p, hw0_p, hw1_p⟩ := hokT_p rfl
  have hl0_mask_lt : (l0 &&& pwLitMask).toNat < 2 * h1.cur_vars.toNat := by
    have hle : (l0 &&& pwLitMask).toNat ≤ l0.toNat := by
      rw [pwLitMask, BitVec.toNat_and,
        show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_le _ _
    rw [hcv1]; omega
  have hcr_lt1 : cref.toNat < 0x80000000 := by
    have := hwf.2.2.1; have := hok.arena_len_le; omega
  obtain ⟨_, _, hnot_in⟩ := otfs_l1_not_watched hok1 hw1 hlp1 hcref1 hng
    hj2 hj_lt hl1_eq (by rw [hcv1]; exact hl1_lt) hs01
  have hok_p := otfsLargeOk_with (vs' := vs_p) hok1 hpr_p hwl2
    hok1.arena_len_arr hok1.level_len hok1.flags_len hwv2 hws2 hwso2
  have hcr_bin0 : (cref &&& pwBinFlag) = 0#32 :=
    (bv32_lt_highbit_iff cref).mp (by have := hok.arena_len_le; omega)
  have hpairs_p := otfs_except_of_push_large (wso' := wso2) hw1.watches hlp1
    (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
    (congrArg DeduceStaticHdr.arena_len hpr_p.static)
    (congrArg DeduceStaticHdr.dense_mode hpr_p.static)
    (by rw [hcv1]; exact hl1_lt) hcref1 hl0_mask_lt hcr_bin0 hs01
    hnot_in hoth_p hsz_p hpref_p hw0_p (hw1_p rfl)
  let h_p_mid := h_p.set_oom 1#64
  have hpr_pmid := otfsLargeHdr_set_oom h_p 1#64
  have hoom_pmid : h_p_mid.oom = 1#64 := by cases h1; rfl
  have hcv_pm : h_p_mid.cur_vars = h_p.cur_vars := by cases h1; rfl
  have hal_pm : h_p_mid.arena_len = h_p.arena_len := by cases h1; rfl
  have hdm_pm : h_p_mid.dense_mode = h_p.dense_mode := by cases h1; rfl
  have hwl_pm : h_p_mid.wlen = h_p.wlen := by cases h1; rfl
  have hcv_p1 : h_p_mid.cur_vars = h1.cur_vars :=
    hcv_pm.trans (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
  have hal_p1 : h_p_mid.arena_len = h1.arena_len :=
    hal_pm.trans (congrArg DeduceStaticHdr.arena_len hpr_p.static)
  have hmw_pmid : SparseWatchesInv F_cur h_p_mid vs_p.arena vs_p.watch_vec vs_p.watch_stk :=
    { bounds := fun l hl => hwl_pm ▸ hlay2_p.bounds l (hcv_pm ▸ hl)
      pos_off := fun l hl => hlay2_p.pos_off l (hcv_pm ▸ hl)
      disjoint := fun l1 l2 a1 a2 => hlay2_p.disjoint l1 l2 (hcv_pm ▸ a1) (hcv_pm ▸ a2)
      no_sentinel := fun l hl => hlay2_p.no_sentinel l (hcv_pm ▸ hl)
      slices := fun l hl => by
        rw [hcv_p1] at hl
        have hrefs_p1 : ∀ r ∈ arenaClauseRefs h1 vs_p.arena,
            r ∈ arenaClauseRefs h_p_mid vs_p.arena := fun r hr => by
          unfold arenaClauseRefs at hr ⊢; rwa [hal_p1]
        by_cases hle : l = l1.toNat
        · subst hle; rw [hsz_p]
          have hpre_p := sparseWatchSliceOk_reloc (by rw [hcv_p1]; exact Nat.le_refl _)
            hrefs_p1 hpref_p (hw1.watches.slices l1.toNat hl)
          exact sparseWatchSliceOk_append_large hpre_p hw0_p (hw1_p rfl)
            (by simpa [pwLitMask, pwBinFlag] using bv32_and_litmask_pwBin l0)
            hcr_lt1 (hrefs_p1 _ hcref1)
        · obtain ⟨hsz', hk'⟩ := hoth_p l hl hle
          rw [hsz']
          exact sparseWatchSliceOk_reloc (by rw [hcv_p1]; exact Nat.le_refl _) hrefs_p1 hk'
            (hw1.watches.slices l hl)
      srch_ok := by unfold arenaClauseRefs; rw [hal_p1]; exact hw1.watches.srch_ok
      large_pairs_ok := fun l hl => by
        rw [hcv_p1] at hl
        by_cases hle : l = l1.toNat
        · subst hle
          have hpre_s := sparseWatchSliceOk_reloc (Nat.le_refl _)
            (fun _ h0 => h0) hpref_p (hw1.watches.slices l1.toNat hl)
          have hb0 : (l0 &&& pwLitMask &&& 0x80000000#32) = 0#32 := by
            simpa [pwLitMask, pwBinFlag] using bv32_and_litmask_pwBin l0
          dsimp only [vs_p]
          rw [hsz_p, show (2#32 : BitVec 32).toNat = 2 from rfl,
            arenaWatchLargePairs_append_large hpre_s hw0_p (hw1_p rfl) hb0,
            arenaWatchLargePairs_congr_slice hpref_p]
          have hprev := hw1.watches.large_pairs_ok l1.toNat hl
          refine ⟨?_, fun pr hmem => ?_⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hprev.1, by simp, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy
            obtain ⟨pr, hpr_mem, hpr_eq⟩ := List.mem_map.mp hx
            exact hnot_in pr hpr_mem (hpr_eq.trans (heq.trans hy))
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · have hp := hprev.2 pr hmem
              refine ⟨hcv_p1 ▸ hp.1, ?_, fun ho => absurd (hoom_pmid ▸ ho) (by decide)⟩
              unfold arenaClauseRefs; rw [hal_p1]; exact hp.2.1
            · exact ⟨hcv_p1 ▸ hl0_mask_lt,
                by unfold arenaClauseRefs; rw [hal_p1]; exact hcref1,
                fun ho => absurd (hoom_pmid ▸ ho) (by decide)⟩
        · obtain ⟨hsz', hk'⟩ := hoth_p l hl hle
          dsimp only [vs_p]
          rw [hsz', arenaWatchLargePairs_congr_slice hk']
          have hprev := hw1.watches.large_pairs_ok l hl
          refine ⟨hprev.1, fun pr hmem => ?_⟩
          have hp := hprev.2 pr hmem
          exact ⟨hcv_p1 ▸ hp.1, by unfold arenaClauseRefs; rw [hal_p1]; exact hp.2.1,
            fun ho => absurd (hoom_pmid ▸ ho) (by decide)⟩ }
  have hok_p_mid := otfsLargeOk_with (vs' := vs_p) hok_p hpr_pmid
    (by cases h1; exact hok_p.wlen_le) hok_p.arena_len_arr
    hok_p.level_len hok_p.flags_len hok_p.watch_vec_len hok_p.watch_stk_len hok_p.wsort_len
  have hw_p_mid := otfs_cutCore_watches (wso' := wso2) hw1
    (otfsLargeHdrPres_trans hpr_p hpr_pmid) hmw_pmid
  have hcref_pm : cref.toNat ∈ arenaClauseRefs h_p_mid vs_p.arena := by
    unfold arenaClauseRefs; rw [hal_p1]; exact hcref1
  obtain ⟨hw_sw_mid, _, hrefs_sw, _, hng_sw, _, _, _⟩ :=
    otfs_large_swap01 hok_p_mid hw_p_mid (by rw [hoom_pmid]; decide) hcref_pm hng hs01
  have hok_sw : OtfsLargeOk h_p vs_sw := otfsLargeOk_with
    (vs' := vs_sw) hok_p (otfsLargeHdrPres_refl h_p) hok_p.wlen_le
    (by dsimp only [vs_sw, ar1]; simp only [List.length_set]; exact hok_p.arena_len_arr)
    hok_p.level_len hok_p.flags_len hok_p.watch_vec_len hok_p.watch_stk_len hok_p.wsort_len
  have hrefs_sw_p : arenaClauseRefs h_p vs_sw.arena = arenaClauseRefs h_p vs_p.arena := by
    unfold arenaClauseRefs; rw [← hal_pm]; exact hrefs_sw
  have hcref_sw_p : cref.toNat ∈ arenaClauseRefs h_p vs_p.arena := by
    unfold arenaClauseRefs; rw [otfs_hal hpr_p]; exact hcref1
  have hpairs_sw := otfs_except_arena_upd hw_p_mid hcv_pm.symm
    hal_pm.symm hdm_pm.symm hrefs_sw_p hcref_sw_p hng
    (fun q hq => by
      dsimp only [vs_sw, ar1, vs_p, vs1] at hq ⊢
      rcases hq with hq | hq <;>
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    hpairs_p
  have hdm_p0 : h_p.dense_mode = 0#64 := by
    have := hw_p_mid.dense_zero; rwa [hdm_pm] at this
  exact ⟨hlay2_p, hdm_p0, hok_sw, hok_p_mid, hw_sw_mid, hrefs_sw, hng_sw, hpairs_sw⟩

private theorem otfs_after_unwatch_ctx {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {h h1 : FullHdr} {vs : ArrVals} {cref l0 l1 uip : BitVec 32}
    {wv1 ws1 wso1 wv2 ws2 wso2 wv2' ws2' : List (BitVec 32)}
    {wlen2 wus2 wus2' : BitVec 64}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat) (hiu_cut : idx_u < cut)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlu_eq : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hent_orig : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((arenaClauseLits vs.arena cref.toNat).filter fun l => decide (l ≠ uip.toNat ∧
        (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨ l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat)))))
    (h3o : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_cap.toNat)
    (h4_old : 4 ≤ arenaClauseSize vs.arena cref.toNat)
    (hlits : ∀ j < arenaClauseSize vs.arena cref.toNat,
      (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hpr1 : OtfsLargeHdrPres h h1)
    (hlay2_p : WatchStackLayout ((h1.set_wlen wlen2).set_wusable wus2) wv2 ws2)
    (hdm_p0 : ((h1.set_wlen wlen2).set_wusable wus2).dense_mode = 0#64)
    (hok_p_mid : OtfsLargeOk (((h1.set_wlen wlen2).set_wusable wus2).set_oom 1#64)
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hw_sw_mid : DeduceCutCoreInvW F0 F_cur cut
      (((h1.set_wlen wlen2).set_wusable wus2).set_oom 1#64)
      { vs with arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip,
                watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hrefs_sw : arenaClauseRefs (((h1.set_wlen wlen2).set_wusable wus2).set_oom 1#64)
        ((vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip) =
      arenaClauseRefs (((h1.set_wlen wlen2).set_wusable wus2).set_oom 1#64) vs.arena)
    (hng_sw : arenaClauseGarb ((vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip)
      cref.toNat = false)
    (hpairs_sw : SparseWatchLargePairs0Except ((h1.set_wlen wlen2).set_wusable wus2)
      { vs with arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip,
                watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
      cref.toNat (fun l => l = l0.toNat ∨ l = l1.toNat ∨ l = uip.toNat))
    (hwv2' : wv2'.length = 4 * ((h1.set_wlen wlen2).set_wusable wus2).max_vars.toNat)
    (hws2' : ws2'.length = ((h1.set_wlen wlen2).set_wusable wus2).wcap.toNat)
    (hmw_u : ∀ (Fc : List (List Nat)) (ar : List (BitVec 32)),
      SparseWatchSlicesInv Fc ((h1.set_wlen wlen2).set_wusable wus2) ar wv2 ws2 →
      SparseWatchSlicesInv Fc (((h1.set_wlen wlen2).set_wusable wus2).set_wusable wus2') ar
        wv2' ws2')
    (hsub_u : ((h1.set_wlen wlen2).set_wusable wus2).dense_mode = 0#64 →
      ∀ (Fc : List (List Nat)) (ar : List (BitVec 32)),
        ((h1.set_wlen wlen2).set_wusable wus2).arena_len.toNat < 2 ^ 30 →
        SparseWatchSlicesInv Fc ((h1.set_wlen wlen2).set_wusable wus2) ar wv2 ws2 →
        ∀ l < 2 * ((h1.set_wlen wlen2).set_wusable wus2).cur_vars.toNat,
          (arenaWatchLargePairs ws2' (watchOff wv2' l) (watchSize wv2' l)).Sublist
            (arenaWatchLargePairs ws2 (watchOff wv2 l) (watchSize wv2 l)))
    (hne_u : uip.toNat < 2 * ((h1.set_wlen wlen2).set_wusable wus2).cur_vars.toNat →
      (cref &&& 0xC0000000#32) = 0#32 →
      ((h1.set_wlen wlen2).set_wusable wus2).dense_mode = 0#64 →
      ∀ (Fc : List (List Nat)) (ar : List (BitVec 32)),
        ((h1.set_wlen wlen2).set_wusable wus2).arena_len.toNat < 2 ^ 30 →
        SparseWatchSlicesInv Fc ((h1.set_wlen wlen2).set_wusable wus2) ar wv2 ws2 →
        ((arenaWatchLargePairs ws2 (watchOff wv2 uip.toNat)
          (watchSize wv2 uip.toNat)).map (·.2.toNat)).Nodup →
        ∀ pr ∈ arenaWatchLargePairs ws2' (watchOff wv2' uip.toNat) (watchSize wv2' uip.toNat),
          pr.2 ≠ cref) :
    let h_p := (h1.set_wlen wlen2).set_wusable wus2
    let h2_real := h_p.set_wusable wus2'
    let vs_sw := { ({ vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 } : ArrVals) with
      arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip,
      watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
    let vs2 := { vs_sw with watch_vec := wv2', watch_stk := ws2' }
    OtfsTailCtx F0 F_cur cut idx_u (arenaClauseSize vs.arena cref.toNat)
      h (h2_real.set_oom 1#64) vs vs2 cref l0 uip ∧
    SparseWatchLargePairs0Except h2_real vs2 cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat) := by
  intro h_p h2_real vs_sw vs2
  have hac := hok.arena_cap_lt; unfold dimacsBound at hac
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hiu_te := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  have hal1 := otfs_hal hpr1
  have hpr_p := otfsLargeHdr_set_wlen_wusable h1 wlen2 wus2
  have hpr_hp := otfsLargeHdrPres_trans hpr1 hpr_p
  have hpr_pmid := otfsLargeHdr_set_oom h_p 1#64
  have hpr_u := otfsLargeHdr_set_wusable h_p wus2'
  let h_p_mid := h_p.set_oom 1#64
  let h2_mid := h2_real.set_oom 1#64
  have hcv_pm : h_p_mid.cur_vars = h_p.cur_vars := by cases h1; rfl
  have hal_pm : h_p_mid.arena_len = h_p.arena_len := by cases h1; rfl
  have hpr_mid_u : OtfsLargeHdrPres h_p_mid h2_mid := by
    have hp0 := otfsLargeHdr_set_wusable h_p_mid wus2'
    have heq : h2_mid = h_p_mid.set_wusable wus2' := by cases h_p; rfl
    rwa [heq]
  have hpr2 := otfsLargeHdrPres_trans (otfsLargeHdrPres_trans hpr_hp hpr_pmid) hpr_mid_u
  have hok2_mid := otfsLargeOk_with (vs' := vs2) hok_p_mid hpr_mid_u hok_p_mid.wlen_le
    (by dsimp only [vs2, vs_sw]; simp only [List.length_set]; exact hok_p_mid.arena_len_arr)
    hok_p_mid.level_len hok_p_mid.flags_len
    (by cases h1; exact hwv2') (by cases h1; exact hws2') hok_p_mid.wsort_len
  have hsw_slices : SparseWatchSlicesInv F_cur h_p vs_sw.arena vs_sw.watch_vec vs_sw.watch_stk :=
    { bounds := hlay2_p.bounds, pos_off := hlay2_p.pos_off,
      disjoint := hlay2_p.disjoint, no_sentinel := hlay2_p.no_sentinel,
      slices := fun l hl => sparseWatchSliceOk_mono (hcv_pm ▸ Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [← hal_pm])
        (fun _ _ _ => rfl) (hw_sw_mid.watches.slices l (hcv_pm.symm ▸ hl)) }
  have hmw_u_real := hmw_u F_cur vs_sw.arena hsw_slices
  have hoom_m2 : h2_mid.oom = 1#64 := by cases h1; rfl
  have hcv_m2 : h2_mid.cur_vars = h2_real.cur_vars := by cases h1; rfl
  have hal_m2 : h2_mid.arena_len = h2_real.arena_len := by cases h1; rfl
  have hwl_m2 : h2_mid.wlen = h2_real.wlen := by cases h1; rfl
  have hmw2_mid : SparseWatchesInv F_cur h2_mid vs2.arena vs2.watch_vec vs2.watch_stk :=
    { bounds := fun l hl => hwl_m2 ▸ hmw_u_real.bounds l (hcv_m2 ▸ hl)
      pos_off := fun l hl => hmw_u_real.pos_off l (hcv_m2 ▸ hl)
      disjoint := fun l1 l2 a1 a2 => hmw_u_real.disjoint l1 l2 (hcv_m2 ▸ a1) (hcv_m2 ▸ a2)
      no_sentinel := fun l hl => hmw_u_real.no_sentinel l (hcv_m2 ▸ hl)
      slices := fun l hl => sparseWatchSliceOk_mono (hcv_m2 ▸ Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal_m2])
        (fun _ _ _ => rfl) (hmw_u_real.slices l (hcv_m2 ▸ hl))
      srch_ok := by
        have hs := hw_sw_mid.watches.srch_ok
        unfold arenaClauseRefs at hs ⊢
        rw [hal_m2, otfs_hal hpr_u, ← hal_pm]; exact hs
      large_pairs_ok := fun l hl => ⟨by
        have hl_p : l < 2 * h_p.cur_vars.toNat := by rw [hcv_m2, otfs_hcv hpr_u] at hl; exact hl
        have hsub_l := hsub_u hdm_p0 F_cur vs_sw.arena
          (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le; omega) hsw_slices l hl_p
        exact List.Sublist.nodup (hsub_l.map _) (hpairs_sw hdm_p0 l hl_p).1,
        fun pr hmem => by
          have hl_p : l < 2 * h_p.cur_vars.toNat := by rw [hcv_m2, otfs_hcv hpr_u] at hl; exact hl
          have hsub_l := hsub_u hdm_p0 F_cur vs_sw.arena
            (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le; omega) hsw_slices l hl_p
          have hp_sw := (hpairs_sw hdm_p0 l hl_p).2 pr (hsub_l.subset hmem)
          refine ⟨hcv_m2 ▸ otfs_hcv hpr_u ▸ hp_sw.1, ?_,
            fun ho => absurd (hoom_m2 ▸ ho) (by decide)⟩
          have hr := hp_sw.2.1; unfold arenaClauseRefs at hr ⊢
          rw [hal_m2, otfs_hal hpr_u]; exact hr⟩ }
  have hw2_mid := otfs_cutCore_watches (wso' := wso2) hw_sw_mid hpr_mid_u hmw2_mid
  have hsub_u_r := hsub_u hdm_p0 F_cur vs_sw.arena
    (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le; omega) hsw_slices
  have hcr_30 : (cref &&& 0xC0000000#32) = 0#32 :=
    otfs_cref_mask_30 (by have := hwf.2.2.1; have := hok.arena_len_le; omega)
  have hnd_u_sw := (hpairs_sw hdm_p0 uip.toNat (by rw [otfs_hcv hpr_hp]; exact huip_lt)).1
  have hne_u_r := hne_u (by rw [otfs_hcv hpr_hp]; exact huip_lt) hcr_30 hdm_p0 F_cur vs_sw.arena
    (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le; omega) hsw_slices hnd_u_sw
  have hex2 := otfs_except_unwatch_uip (wso' := wso2) hpairs_sw
    (otfs_hcv hpr_u) (otfs_hal hpr_u) (by cases h1; rfl) hsub_u_r hne_u_r
  have hal2 := otfs_hal hpr_mid_u; have hal_p := otfs_hal hpr_p
  have hrefs_v12 : arenaClauseRefs h2_mid vs2.arena = arenaClauseRefs h vs.arena := by
    have ht := hrefs_sw; unfold arenaClauseRefs at ht ⊢
    dsimp only [vs2, vs_sw] at ht ⊢
    rw [hal2]; rw [hal_pm, hal_p, hal1] at ht ⊢; exact ht
  have hcref2 : cref.toNat ∈ arenaClauseRefs h2_mid vs2.arena := hrefs_v12 ▸ hcref
  have hsz2 : arenaClauseSize vs2.arena cref.toNat = arenaClauseSize vs.arena cref.toNat := by
    unfold arenaClauseSize; dsimp only [vs2, vs_sw]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  exact ⟨⟨hok, hw, hok2_mid, hw2_mid, by rw [hoom_m2]; decide, hpr2, hrefs_v12,
    rfl, rfl, rfl, rfl, hcref, hng, hcref2, hng_sw, hsz2, hiu_cut, hiu_te, ht_u, hr_u,
    hlu_eq, hent_orig, h3o, h4_old, huip_lt, hlits⟩, hex2⟩

public theorem kissat_large_on_the_fly_strengthen_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ a m Q X, largeOtfsSpec a m Q X → Func.wp Γ kissat_large_on_the_fly_strengthen_body a m Q X
    := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, hlp, hcref, hng,
    huip_lt, hiu_cut, ht_u, hr_u, hlu_eq, hent_orig, hm, hPost⟩
  have hiu_te := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  let hPost_h : OtfsPostH F0 F_cur idx_u hp h vs R cref Q :=
    fun ok h' fl' ar' wv' ws' wso' m' h1 h2 h3 hlp' h4 hng_oth h5 hm' =>
      hPost ok h' fl' ar' wv' ws' wso' vs.glue_used m' h1 h2 h3 h4 rfl (hlp' hlp) hng_oth h5 hm'
  have hret_false_id := otfs_ret_false_id hok hw hiu_cut hm hPost_h
  let old_sz := arenaClauseSize vs.arena cref.toNat
  obtain ⟨h3o, hlits_all⟩ := otfs_lits_all_ok hok hw hcref hng
  have hwf := hw.arena.refs_wf cref.toNat hcref; have h3_old : 3 ≤ old_sz := hwf.2.1
  have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr; have hmv := hok.max_vars_lt
  unfold dimacsBound at hac hmv
  have hcr2_64 : (cref.setWidth 64 + 2#64).toNat = cref.toNat + 2 := by rw [BitVec.toNat_add,
    bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcr3_64 : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by rw [BitVec.toNat_add,
    bv32_setWidth64_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcr4_64 : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by rw [BitVec.toNat_add,
    hcr3_64, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcr2_bd : (cref.setWidth 64 + 2#64).toNat < vs.arena.length := by
    rw [hcr2_64, har_len]; omega
  have hcr3_bd : (cref.setWidth 64 + 3#64).toNat < vs.arena.length := by
    rw [hcr3_64, har_len]; omega
  have hcr4_bd : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs.arena.length := by
    rw [hcr4_64, har_len]; omega
  have hsz_eq : old_sz = (vs.arena[cref.toNat + 2]?.getD 0#32).toNat := rfl
  have huip_ne : uip ≠ 0xFFFFFFFF#32 := by
    intro h0; rw [h0] at huip_lt; have := hok.cur_vars_le
    rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at huip_lt; omega
  rw [arrSet_unpack_otfsLarge] at hm; unfold Func.wp kissat_large_on_the_fly_strengthen_body
  fs
    { refine wp_join_state1 (t := i32) (fun l0 : BitVec 32 => l0) (fun l0 m1 => m1 = m ∧
        ((l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
         (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip)))
        ?_ ?_
      · intro _ l0 m1 ⟨hm1, hs01⟩; subst hm1
        have hl0_bd := hs01.elim (fun h0 => h0.1 ▸ hlits_all 0 (by omega))
          (fun h0 => h0.1 ▸ hlits_all 1 (by omega))
        have hold_eq : vs.arena[cref.toNat + 2]'(by rw [har_len]; omega) = BitVec.ofNat 32 old_sz
          := by rw [show vs.arena[cref.toNat + 2]'(by rw [har_len]; omega) =
            vs.arena[cref.toNat + 2]?.getD 0#32 by rw [List.getElem?_eq_getElem
              (by rw [har_len]; omega), Option.getD_some], hsz_eq, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
        rw [Blocks.get_here]
        fs
          { rw [hold_eq]; refine otfs_loop1_wp hok h3o h3_old (fun j hj => (hlits_all j hj).1)
              (by framecalc) _ fun nsz_p1 _ h3_p1 => by
              sym =>
                fsteps_nogrp
                · ftactic => exact hret_false_id
                · ftactic =>
                    have hact_ge : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz :=
                      h3_p1 (by simp only [show (3 : BitVec 32).toNat = 3 from rfl] at *; omega)
                    have h4_old : 4 ≤ old_sz := by
                      have := otfsActCnt_le vs.level vs.arena cref.toNat old_sz; omega
                    refine otfs_maxlvl_wp (m := m1) hok h3o h3_old huip_lt huip_ne hlits_all
                      (by framecalc) _ fun _ bl_max l1 hl1_lt _ hmax_inv => by
                        have hbl_pos : 0 < bl_max.toNat := by
                          rcases Nat.eq_zero_or_pos bl_max.toNat with h0 | hpos
                          · have hzb : bl_max = 0#32 := BitVec.eq_of_toNat_eq h0
                            have hz_cnt := otfsActCnt_eq_zero_add vs.level vs.arena cref.toNat
                              (old_sz - 2) (fun k hk1 hk2 => hmax_inv.1 hzb k hk1 (by omega))
                            rw [show 2 + (old_sz - 2) = old_sz by omega] at hz_cnt; omega
                          · exact hpos
                        obtain ⟨j_max, hj2, hj_lt, hl1_eq, _, _, _⟩ := hmax_inv.2 hbl_pos
                        have hm_p1 : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m1 := by
                          rw [arrSet_unpack_otfsLarge]; exact hm
                        refine otfs_wstack_ensure2_wp hDefrag hok hw hiu_cut hm_p1 hPost_h _
                          fun h1 wv1 ws1 wso1 m1 hpr1 hok1 hw1 hlp1_imp hm1 => by
                          clear hm hm_p1 hret_false_id
                          have hlp1 := hlp1_imp hlp
                          let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
                          rw [arrSet_carve_sub otfsLargeArrs_nodup defragArrs_sub_otfsLarge
                            defragArrs_nodup] at hm1
                          have hcref_ne : cref ≠ 0xFFFFFFFF#32 := by
                            intro hc; rw [hc, show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295
                              from rfl] at hwf; have := hok.arena_len_le; omega
                          fs
                            { apply wp_call_of_spec
                              dsimp only [LeanQbe.T.vals, Arg.val]
                              apply hPush
                              refine ⟨h1, vs1, ArrSet h1 (otfsLargeArrs.filter
                                 (· ∉ defragArrs)) vs1 ⋆ R, hok1.max_vars_lt, hok1.wcap_lt,
                                 hok1.cur_vars_le, hok1.wlen_le, hok1.watch_vec_len,
                                 hok1.watch_stk_len, hok1.wsort_len, toWatchStackLayout hw1.watches,
                                 fun hc => absurd hc (by decide), fun _ => ⟨fun hc => by
                                   have := congrArg (fun v : BitVec 32 => v.getLsbD 31) hc
                                   simp at this, fun hc => absurd hc hcref_ne⟩, by framecalc, ?_⟩
                              intro ok_p wlen2 wus2 wv2 ws2 wso2 m_p h_p vs_p hpost_p hm_p
                              clear hm1
                              have hpr_p := otfsLargeHdr_set_wlen_wusable h1 wlen2 wus2
                              have hpr_hp := otfsLargeHdrPres_trans hpr1 hpr_p
                              have hm_p' :
                                  (Eq (h_p.At hp) ⋆ ArrSet h_p otfsLargeArrs vs_p ⋆ R) m_p :=
                                otfs_arrSet_lift (h1 := h1) (h2 := h_p) (vs1 := vs1) (vs2 := vs_p)
                                  defragArrs_sub_otfsLarge defragArrs_nodup hpr_p.cfg
                                  (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                                    first | rfl | exact absurd (by decide) ha) (by framecalc)
                              clear hm_p
                              by_cases hokp : ok_p = true
                              · subst hokp
                                obtain ⟨hlay2_p, hdm_p0, hok_sw, hok_p_mid, hw_sw_mid,
                                    hrefs_sw, hng_sw, hpairs_sw⟩ :=
                                  otfs_after_push_swap01 (wus2 := wus2) hok hw hcref hng hpr1
                                    hok1 hw1 hlp1 hj2 hj_lt hl1_eq hl0_bd.1 hl1_lt hs01 hpost_p
                                let ar1 := (vs.arena.set (cref.toNat + 3) l0).set
                                  (cref.toNat + 4) uip
                                let vs_sw := { vs_p with arena := ar1 }
                                have har_p_ptr := otfs_har hpr_hp
                                rw [arrSet_unpack_otfsLarge, har_p_ptr] at hm_p'
                                have hcr3_bd_p : (cref.setWidth 64 + 3#64).toNat < vs_p.arena.length
                                  := by dsimp only [vs_p, vs1]; exact hcr3_bd
                                have hcr4_set : (cref.setWidth 64 + 3#64 + 1#64).toNat <
                                    (vs_p.arena.set (cref.setWidth 64 + 3#64).toNat l0).length := by
                                  dsimp only [vs_p, vs1]; simp [har_len, hcr4_64]; omega
                                fs
                                  { let ar_swap := (vs_p.arena.set (cref.setWidth 64 + 3#64).toNat
                                      l0).set (cref.setWidth 64 + 3#64 + 1#64).toNat uip
                                    have hsw_eq : ar_swap = ar1 := by
                                      dsimp only [ar_swap, ar1]; rw [hcr3_64, hcr4_64]
                                    apply wp_call_of_spec
                                    dsimp only [LeanQbe.T.vals, Arg.val]
                                    apply hUnw
                                    refine ⟨h_p, vs_sw, ArrSet h_p (otfsLargeArrs.filter
                                      (· ∉ unwatchArrs)) vs_sw ⋆ R, hok_sw.max_vars_lt,
                                      hok_sw.wcap_lt, hok_sw.cur_vars_le, hok_sw.wlen_le,
                                      hok_sw.watch_vec_len, hok_sw.watch_stk_len,
                                      hlay2_p, hdm_p0, ?_, ?_⟩
                                    · rw [Std.ExtHashMap.sep_assoc (Eq (h_p.At hp)),
                                        ← Std.ExtHashMap.sep_assoc (ArrSet h_p unwatchArrs vs_sw),
                                        ← arrSet_carve_sub otfsLargeArrs_nodup
                                          unwatchArrs_sub_otfsLarge unwatchArrs_nodup,
                                        ← Std.ExtHashMap.sep_assoc (Eq (h_p.At hp)),
                                        arrSet_unpack_otfsLarge, har_p_ptr]
                                      dsimp only [vs_sw]; rw [← hsw_eq]; framecalc
                                    intro wus2' wv2' ws2' m2 h2_real vs2 hwv2' hws2' _
                                      hmw_u hsub_u hne_u hm2
                                    clear hm_p'
                                    have hpr_u := otfsLargeHdr_set_wusable h_p wus2'
                                    have hpr2_real := otfsLargeHdrPres_trans hpr_hp hpr_u
                                    have hm2' :
                                        (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs vs2 ⋆
                                          R) m2 :=
                                      otfs_arrSet_lift (h1 := h_p) (h2 := h2_real) (vs1 := vs_sw)
                                        (vs2 := vs2) unwatchArrs_sub_otfsLarge unwatchArrs_nodup
                                        hpr_u.cfg (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                                          first | rfl | exact absurd (by decide) ha) (by framecalc)
                                    obtain ⟨ctx, hex2⟩ := otfs_after_unwatch_ctx
                                      (wv1 := wv1) (ws1 := ws1) (wso1 := wso1)
                                      hok hw hcref hng huip_lt hiu_cut ht_u hr_u hlu_eq hent_orig
                                      h3o h4_old (fun j hj => (hlits_all j hj).1) hpr1 hlay2_p
                                      hdm_p0 hok_p_mid hw_sw_mid hrefs_sw hng_sw hpairs_sw
                                      hwv2' hws2' hmw_u hsub_u hne_u
                                    refine otfs_shrink_tail_wp hMark ctx rfl hact_ge hs01
                                      hl0_bd.1 hl1_lt hmax_inv hex2 (otfs_har hpr2_real).symm
                                      (otfs_hlv hpr2_real).symm hm2'
                                      fun h5 fl3 ar4 wstk5 gu3 m5 hpr5 hok5 hw5 hlp5 hrefs5 hgu5_23
                                        hng_oth hcref5 hng5 hsub4 hm5 => by
                                        have hpr_fin := otfsLargeHdrPres_trans hpr2_real hpr5
                                        let vs5 : ArrVals := { vs2 with
                                          flags := fl3, arena := ar4, watch_stk := wstk5,
                                          glue_used := gu3 }
                                        have hfin := otfs_large_fin (vs' := vs5) hok hw hcref hng
                                          hiu_cut hiu_te ht_u hr_u rfl rfl rfl (congrArg
                                          DeduceStaticHdr.cur_level hpr_fin.static) hsub4
                                        exact hPost true h5 fl3 ar4 wv2' wstk5 wso2 gu3 m5 hpr_fin
                                          hok5 hw5 hrefs5 hgu5_23 hlp5 hng_oth
                                          (fun _ => ⟨hcref5, hng5, hfin⟩) hm5 }
                              · have hokf : ok_p = false := Bool.eq_false_iff.mpr hokp; subst hokf
                                obtain ⟨hwl2, hwv2, hws2, hwso2, hlay2, hoth_p, _, hokF_p⟩ :=
                                  hpost_p
                                have hlay2_p : WatchStackLayout h_p wv2 ws2 := by
                                  dsimp only [h_p]; cases h1
                                  exact ⟨hlay2.bounds, hlay2.pos_off, hlay2.disjoint,
                                    hlay2.no_sentinel⟩
                                have hpr_oom := otfsLargeHdr_set_oom h_p 1#64
                                rw [ArrSet.congr_hdr hpr_oom.cfg] at hm_p'
                                fs {
                                  exact otfs_oom_fail_witness hok hw hiu_cut hpr_hp hpr1 hpr_p
                                    (by cases h1; rfl) hw1 hlp1 hwl2 (otfs_hmv hpr1)
                                    (otfs_hwc hpr1) hwv2 hws2 hwso2 hl1_lt rfl hlay2_p hokF_p
                                    hoth_p (by framecalc) hPost_h } } }
      · intro _ hJs
        have hm_d : vs.arena[cref.toNat + 3]?.getD 0#32 = vs.arena[cref.toNat + 3]'(by
            rw [har_len]; omega) := by
          rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
        have hm_d4 : vs.arena[cref.toNat + 4]?.getD 0#32 = vs.arena[cref.toNat + 3 + 1]'(by
            rw [har_len]; omega) := by
          rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
        sym => fsteps_nogrp; all_goals ftactic => (first
          | exact hret_false_id | exact ⟨rfl, Or.inr ⟨hm_d4.symm, hm_d.trans (by assumption)⟩⟩
          | exact ⟨rfl, Or.inl ⟨hm_d.symm, hm_d4.trans (by assumption)⟩⟩) }
end LeanQbe.T.Examples.Kissat.Proofs.Deduce
