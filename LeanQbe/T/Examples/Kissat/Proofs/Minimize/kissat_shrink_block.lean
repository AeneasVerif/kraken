/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_block
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_lower_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkBlkHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkBlkLoops
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_shrink_block` (`Proofs.Minimize.kissat_shrink_block`)

Proves `public theorem kissat_shrink_block_wp` against
`Spec.Minimize.kissatShrinkBlockSpec`, calling `kissat_shrink_lower_literal` and
`kissat_minimize_mark` specs via FrameCalc (`sym => fsteps_nogrp`, `shrink_after_wp`,
`shrink_blk_cl_iter_wp`).
(`0` `Proof.*` imports, `0` `public section`.)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize

/-! ## 1. Pure BitVec & Header Projection Helpers -/

private theorem bv8_and8_eq0_sw {a : BitVec 8}
    (h : BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 8#32) =
      BitVec.setWidth 32 (BitVec.setWidth 8 0#32)) :
    (a &&& 8#8) = 0#8 := by
  revert a h; decide

private theorem bv8_and8_ne0_sw {a : BitVec 8}
    (h : ¬ (BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 8#32) =
      BitVec.setWidth 32 (BitVec.setWidth 8 0#32))) :
    (a &&& 8#8) ≠ 0#8 := by
  revert a h; decide

private theorem bv8_or8_sw (a : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 a ||| 8#32) = a ||| 8#8 := by
  revert a; decide

private theorem list_set_eq {α : Type} {xs : List α} {i j : Nat} {v w : α}
    (hij : i = j) (hvw : v = w) : xs.set i v = xs.set j w := by
  subst hij; subst hvw; rfl

private theorem shrink_open1_uip_ne {uip : BitVec 32} {trl : List (BitVec 32)} {t mv : Nat}
    (ht : t < trl.length) (hlt : (trl[t]?.getD 0#32).toNat < 2 * mv)
    (hmv : mv < 2 ^ 31) (hueq : (trl[t]?.getD 0#32).toNat = uip.toNat) :
    uip ≠ 0xFFFFFFFF#32 := by
  intro heq
  have _ := ht
  have h2 := congrArg BitVec.toNat heq
  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
  rw [← hueq, hff] at h2
  omega

private theorem shrink_blk_reason_facts {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    {blvl uip rsn : BitVec 32} {t_uip : Nat}
    (har_len : h.arena_len.toNat ≤ ar.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (hblvl_lt : blvl.toNat < h.cur_level.toNat)
    (ht_te : t_uip < h.trail_end.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hulvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hrsn_eq : rsn = rsns[(trl[t_uip]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    {is_bin : Bool} (his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32) :
    (is_bin = false → rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar rsn.toNat = false ∧
      rsn.toNat + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize ar rsn.toNat ∧
      rsn.toNat + 3 + arenaClauseSize ar rsn.toNat ≤ h.arena_len.toNat) ∧
    (∀ k < (if is_bin then 1 else arenaClauseSize ar rsn.toNat),
      let q := shrinkRsnLit ar rsn is_bin k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨ ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
        (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat)) := by
  have hri := htr.reason_inv_below t_uip ht_te
  dsimp only at hri
  rw [← hrsn_eq, hueq, hulvl] at hri
  have hri' := hri hblvl_lt hrsn_ne
  by_cases hbin : (rsn &&& 0x80000000#32) ≠ 0#32
  · have hibt : is_bin = true := his_bin.mpr hbin
    simp [hbin] at hri'
    refine ⟨fun hf => by simp [hibt] at hf, fun k hk => ?_⟩
    simp only [hibt, ↓reduceIte, shrinkRsnLit] at hk ⊢
    obtain ⟨hot_lt, _, m, hm, hmeq, hmlvl⟩ := hri'
    exact ⟨hot_lt, Or.inr ⟨m, hm, hmeq, hmlvl⟩⟩
  · have hibf : is_bin = false := Bool.eq_false_iff.mpr fun ht => hbin (his_bin.mp ht)
    simp [hbin] at hri'
    obtain ⟨href, hgarb, hcl⟩ := hri'
    obtain ⟨ha3, ha2, hacsz, _⟩ := htr.arena.refs_wf rsn.toNat href
    refine ⟨fun _ => ⟨href, hgarb, ha3, ha2, hacsz⟩, fun k hk => ?_⟩
    simp only [hibf, Bool.false_eq_true, ↓reduceIte, shrinkRsnLit] at hk ⊢
    have hmem : (ar[rsn.toNat + 3 + k]?.getD 0#32).toNat ∈ arenaClauseLits ar rsn.toNat := by
      unfold arenaClauseLits
      have hdrop : k < (ar.drop (rsn.toNat + 3)).length := by
        simp only [List.length_drop]; omega
      have htake : k < ((ar.drop (rsn.toNat + 3)).take (arenaClauseSize ar rsn.toNat)).length := by
        rw [List.length_take]; omega
      rw [List.mem_map]
      refine ⟨ar[rsn.toNat + 3 + k]?.getD 0#32, ?_, rfl⟩
      have har_bd : rsn.toNat + 3 + k < ar.length := by omega
      rw [List.getElem?_eq_getElem har_bd, Option.getD_some]
      have hg : ((ar.drop (rsn.toNat + 3)).take (arenaClauseSize ar rsn.toNat))[k]'htake =
          ar[rsn.toNat + 3 + k]'har_bd := by
        rw [List.getElem_take, List.getElem_drop]
      rw [← hg]; exact List.getElem_mem htake
    refine ⟨htr.arena.lits_lt rsn.toNat href hgarb _ hmem, ?_⟩
    rcases hcl _ hmem with heq | ⟨m, hm, hmeq, hmlvl⟩
    · exact Or.inl heq
    · exact Or.inr ⟨m, hm, hmeq, hmlvl⟩

/-! ## 2. Factored Inner Loops (`shrink_blk_trail_find_wp`, `shrink_blk_reason_wp`) -/

private abbrev shrinkTrailFindExpr {V : Ty → Type} {C : List Ty → Type}
    (h pMark pTrail : V i64) (failed_i : V .bool) (uip_i : V i32) (t_i : V i64)
    (kBrk : V .bool → V i32 → V i64 → Expr V C [.bool]) : Expr V C [.bool] :=
  .group (sig := [.bool :: [i32, i64]]) (fun _Ba => .cons (fun ba =>
      kBrk ba.1 ba.2.1 ba.2.2.1) .nil) fun Ba =>
    .group (sig := [[i64]]) (fun La => .cons (fun ta =>
      let t_c := ta.1
      .jnz (.imm true)
        (.let_ (Op.mk (.add i64) (.var h, .imm 144, ())) fun pte =>
         .load i64 (.var pte.fst) fun te =>
         .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var t_c, .var te, ())) fun hge =>
         .jnz (.var hge.fst) (.jump Ba.fst (.imm true, .var uip_i, .var t_c, ()))
           (.let_ (Op.mk (.mul i64) (.var t_c, .imm 4, ())) fun off =>
            .let_ (Op.mk (.add i64) (.var pTrail, .var off.fst, ())) fun addr =>
            .load i32 (.var addr.fst) fun lit =>
            .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun lv =>
            .let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun lv64 =>
            .let_ (Op.mk (.add i64) (.var pMark, .var lv64.fst, ())) fun maddr =>
            .load i8 (.var maddr.fst) fun mv =>
            .let_ (Op.mk (.trunc 32 8) (.imm 8, ())) fun c8 =>
            .let_ (Op.mk (.zext 8 32) (.var mv, ())) fun mv32 =>
            .let_ (Op.mk (.zext 8 32) (.var c8.fst, ())) fun c832 =>
            .let_ (Op.mk (.and i32) (.var mv32.fst, .var c832.fst, ())) fun mand =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun z8 =>
            .let_ (Op.mk (.zext 8 32) (.var z8.fst, ())) fun z832 =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var mand.fst, .var z832.fst, ())) fun hnz =>
            .jnz (.var hnz.fst) (.jump Ba.fst (.var failed_i, .var lit, .var t_c, ()))
              (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var t_c, .imm 0, ())) fun hz =>
               .jnz (.var hz.fst) (.jump Ba.fst (.imm true, .var uip_i, .var t_c, ()))
                 (.let_ (Op.mk (.sub i64) (.var t_c, .imm 1, ())) fun tm1 =>
                  .jump La.fst (.var tm1.fst, ())))))
        (.jump Ba.fst (.var failed_i, .var uip_i, .var t_c, ()))) .nil)
      (fun La => .jump La.fst (.var t_i, ()))

private theorem shrink_blk_trail_find_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip_i : BitVec 32} {open_i t_i mcl_i mcf_i ticks_i : BitVec 64}
    {slen_n keepLen : Nat}
    {R : Mem 64 → Prop} {m_i : Mem 64} {Q : Post [.bool]} {X : XPost}
    {kBrk : Val .bool → Val i32 → Val i64 → Expr Val Cont [.bool]}
    (hbds : MinBaseBounds h mrk mclr lvl rsns sstk wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hb_i : ShrinkBaseInv h mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i ar trl
      mcl_i mcf_i slen_n keepLen)
    (h8_i : ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i t_i.toNat h.trail_end.toNat)
    (hcnt_i : trailCount8 trl mrk_i (min (t_i.toNat + 1) h.trail_end.toNat) ≤ open_i.toNat)
    (hm_i : (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_i).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_i)
    (hBrk : ∀ f_a (uip_a : BitVec 32) t_a,
      (f_a = false → t_a.toNat ≤ t_i.toNat ∧ t_a.toNat < h.trail_end.toNat ∧
        (trl[t_a.toNat]?.getD 0#32).toNat = uip_a.toNat ∧
        (mrk_i[uip_a.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
        (lvl[uip_a.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
        trailCount8 trl mrk_i t_a.toNat ≤ open_i.toNat - 1 ∧
        ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
          h.trail_end.toNat h.arena_len.toNat mrk_i (t_a.toNat - 1) t_a.toNat) →
      wp Γ Q X (kBrk f_a uip_a t_a) m_i) :
    wp Γ Q X (shrinkTrailFindExpr hp h.mark h.trail false uip_i t_i kBrk) m_i := by
  have hcv := hbds.cv_le
  dsimp only [shrinkTrailFindExpr]
  refine wp_loop_break_group (brkTs := [.bool, i32, i64]) (lpTs := [i64])
    (fun (f_a, uip_a, t_a, ()) m_a =>
      m_a = m_i ∧
      (f_a = false → t_a.toNat ≤ t_i.toNat ∧ t_a.toNat < h.trail_end.toNat ∧
        (trl[t_a.toNat]?.getD 0#32).toNat = uip_a.toNat ∧
        (mrk_i[uip_a.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
        (lvl[uip_a.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
        trailCount8 trl mrk_i t_a.toNat ≤ open_i.toNat - 1 ∧
        ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
          h.trail_end.toNat h.arena_len.toNat mrk_i (t_a.toNat - 1) t_a.toNat))
    (fun n_t (t_c, ()) m_c =>
      n_t = t_c.toNat ∧ t_c.toNat ≤ t_i.toNat ∧ m_c = m_i ∧
      ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
        h.trail_end.toNat h.arena_len.toNat mrk_i t_c.toNat h.trail_end.toNat ∧
      trailCount8 trl mrk_i (min (t_c.toNat + 1) h.trail_end.toNat) ≤ open_i.toNat) ?_ ?_ ?_
  · rintro Ba ⟨f_a, uip_a, t_a, ⟨⟩⟩ m_a ⟨rfl, hok_a⟩
    rw [Blocks.get_here]; exact hBrk f_a uip_a t_a hok_a
  · rintro Ba La _na ⟨t_c, ⟨⟩⟩ m_c hBa hLa ⟨rfl, htc_le, hm_c, h8_c, hcnt_c⟩
    subst m_c; rw [Blocks.get_here]
    have hBaw : Unit → _ := fun () => hBa
    have hLaw : Unit → _ := fun () => hLa
    clear hBa hLa
    sym =>
      fsteps_nogrp
      · ftactic => exact hBaw () (true, uip_i, t_c, ()) m_i ⟨rfl, fun h' => by cases h'⟩
      · ftactic =>
          have htc_te : t_c.toNat < h.trail_end.toNat := by
            have hnb : ¬ ((minDfsHdrUpd h mcl_i mcf_i ticks_i).trail_end.toNat ≤ t_c.toNat) := by
              assumption
            rw [minDfsHdrUpd_trail_end] at hnb
            omega
          have htc4 : (t_c * 4#64).toNat / 4 = t_c.toNat := by
            have := hbds.trl_end_le; have := hbds.mv_lt; bv_omega
          have htc_bd : (t_c * 4#64).toNat / 4 < trl.length := by
            rw [htc4]; exact lt_of_lt_of_le htc_te hbds.trl_len
          sym =>
            fsteps_nogrp
            ftactic =>
              have htc_arr : t_c.toNat < trl.length := lt_of_lt_of_le htc_te hbds.trl_len
              let lit := trl[(t_c * 4#64).toNat / 4]'htc_bd
              have hlit_eq : lit = trl[t_c.toNat]?.getD 0#32 := by
                rw [List.getElem?_eq_getElem htc_arr, Option.getD_some]
                dsimp only [lit]; congr 1
              have hlt2v : lit.toNat < 2 * h.cur_vars.toNat := by
                rw [hlit_eq]; exact htr.trail_lits_lt t_c.toNat htc_te
              have hlit_64 : ((lit >>> 1).setWidth 64).toNat = lit.toNat / 2 := by
                rw [BitVec.toNat_setWidth, bv32_lshr_1]; have := lit.isLt; omega
              have hmrk_bd : ((lit >>> 1).setWidth 64).toNat < mrk_i.length := by
                rw [hlit_64, hb_i.mrk_len]; exact lt_of_lt_of_le (by omega) hbds.mrk_len
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcmp : ¬ (BitVec.setWidth 32
                        (mrk_i[((lit >>> 1).setWidth 64).toNat]'hmrk_bd) &&&
                        BitVec.setWidth 32 (BitVec.setWidth 8 8#32) =
                        BitVec.setWidth 32 (BitVec.setWidth 8 0#32)) := by assumption
                    have hbd_m : lit.toNat / 2 < mrk_i.length := by
                      rw [← hlit_64]; exact hmrk_bd
                    have h8_lit : (mrk_i[(lit >>> 1).toNat]?.getD 0#8 &&& 8#8) ≠ 0#8 := by
                      rw [bv32_lshr_1, List.getElem?_eq_getElem hbd_m, Option.getD_some]
                      have hget_m :
                          mrk_i[lit.toNat / 2]'hbd_m =
                            mrk_i[((lit >>> 1).setWidth 64).toNat]'hmrk_bd := by
                        congr 1
                      rw [hget_m]; exact bv8_and8_ne0_sw hcmp
                    obtain ⟨hcnt', h8', _, hbl⟩ := shrink_trail_found
                      htr h8_c hcnt_c (le_refl _) htc_te hlit_eq
                      (fun _ _ _ => by omega) h8_lit
                    exact hBaw () (false, lit, t_c, ()) m_i ⟨rfl, fun _ =>
                      ⟨htc_le, htc_te, (congrArg BitVec.toNat hlit_eq).symm,
                        by rwa [← bv32_lshr_1], hbl, hcnt', h8'⟩⟩
                · ftactic =>
                    exact hBaw () (true, uip_i, t_c, ()) m_i ⟨rfl, fun h' => by cases h'⟩
                · ftactic =>
                    have hcmp : BitVec.setWidth 32
                        (mrk_i[((lit >>> 1).setWidth 64).toNat]'hmrk_bd) &&&
                        BitVec.setWidth 32 (BitVec.setWidth 8 8#32) =
                        BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by assumption
                    have hz_lit : (mrk_i[(trl[t_c.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 &&&
                        8#8) = 0#8 := by
                      have hbd_m : lit.toNat / 2 < mrk_i.length := by
                        rw [← hlit_64]; exact hmrk_bd
                      rw [← hlit_eq, List.getElem?_eq_getElem hbd_m, Option.getD_some]
                      have hget_m : mrk_i[lit.toNat / 2]'hbd_m =
                          mrk_i[((lit >>> 1).setWidth 64).toNat]'hmrk_bd := by
                        congr 1
                      rw [hget_m]; exact bv8_and8_eq0_sw hcmp
                    have htc_pos : 0 < t_c.toNat := by
                      have : ¬ t_c = 0#64 := by assumption
                      exact Nat.pos_of_ne_zero fun h0 => this (BitVec.eq_of_toNat_eq h0)
                    have htm1 : (t_c - 1#64).toNat = t_c.toNat - 1 := by bv_omega
                    have hcnt_step :
                        trailCount8 trl mrk_i (min ((t_c - 1#64).toNat + 1) h.trail_end.toNat) ≤
                          open_i.toNat := by
                      rw [htm1, show t_c.toNat - 1 + 1 = t_c.toNat by omega,
                        Nat.min_eq_left (by omega)]
                      have hste := trailCount8_step_zero hz_lit
                      have hcnt_c' := hcnt_c
                      rw [Nat.min_eq_left (by omega), hste] at hcnt_c'
                      exact hcnt_c'
                    have h8_step : ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar
                        h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
                        mrk_i (t_c - 1#64).toNat h.trail_end.toNat := by
                      intro w hw hw8
                      obtain ⟨hl, idx, hi, hv, hdisj⟩ := h8_c w hw hw8
                      refine ⟨hl, idx, hi, hv, ?_⟩
                      rcases hdisj with hle | hres | heq
                      · by_cases hit : idx = t_c.toNat
                        · subst hit; exfalso; rw [hv] at hz_lit; exact hw8 hz_lit
                        · exact Or.inl (by omega)
                      · exact Or.inr (Or.inl hres)
                      · exact Or.inr (Or.inr heq)
                    exact hLaw () (t_c - 1#64).toNat (t_c - 1#64, ()) m_i (by omega)
                      ⟨rfl, by rw [htm1]; omega, rfl, h8_step, hcnt_step⟩
  · intro _Ba La _hBa hLa; exact hLa t_i.toNat (t_i, ()) m_i ⟨rfl, le_refl _, rfl, h8_i, hcnt_i⟩

private abbrev shrinkReasonStepExpr {V : Ty → Type} {C : List Ty → Type}
    (h pMark pLevel pShrinkStk pArena cv alen : V i64)
    (blvl : V i32) (open_i slen_i : V i64)
    (f_a : V .bool) (uip_a : V i32) (t1_v uaddr_v : V i64)
    (B : C [i64, i64, .bool, i32, i64])
    (L : C [i64, i64, .bool, i32, i64]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .load i32 (.var uaddr_v) fun rsn =>
  .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var rsn, .imm (4294967295 : BitVec 32), ()))
    fun hrff =>
  .jnz (.var hrff.fst)
    (.jump B (.var open_i, .var slen_i, .imm true, .var uip_a, .var t1_v, ()))
    (.let_ (Op.mk (.and i32) (.var rsn, .imm (2147483648 : BitVec 32), ())) fun rbin =>
     .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rbin.fst, .imm 0, ())) fun is_bin =>
     .group (sig := [[.bool, i32]]) (fun _Jhdr => .cons (fun hdr =>
       let f_hdr := hdr.1; let csz_h := hdr.2.1
       shrinkClLoopExpr h pMark pLevel pShrinkStk pArena cv is_bin.fst uip_a rsn csz_h
         open_i slen_i f_hdr blvl
         (fun op_k sl_k f_k =>
           .group (sig := [[i64]]) (fun _Jo => .cons (fun op_d =>
             .jump L (.var op_d.fst, .var sl_k, .var f_k, .var uip_a, .var t1_v, ())) .nil)
             fun Jo =>
             .jnz (.var f_k) (.jump Jo.fst (.var op_k, ()))
               (.let_ (op64 (.sub i64) (.var op_k) (.imm 1)) fun op1 =>
                .jump Jo.fst (.var op1.fst, ())))) .nil) fun Jhdr =>
     .jnz (.var is_bin.fst) (.jump Jhdr.fst (.var f_a, .imm 1, ()))
       (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64 =>
        .let_ (op64 (.add i64) (.var r64.fst) (.imm 3)) fun r3 =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var r3.fst, .var alen, ())) fun hbad1 =>
        .jnz (.var hbad1.fst)
          (.jump B (.var open_i, .var slen_i, .imm true, .var uip_a, .var t1_v, ()))
          (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64b =>
           .let_ (op64 (.add i64) (.var r64b.fst) (.imm 2)) fun r2 =>
           .let_ (op64 (.mul i64) (.var r2.fst) (.imm 4)) fun r2off =>
           .let_ (op64 (.add i64) (.var pArena) (.var r2off.fst)) fun r2addr =>
           .load i32 (.var r2addr.fst) fun csz =>
           .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var csz, .imm 3, ())) fun hc3 =>
           .jnz (.var hc3.fst)
             (.jump B (.var open_i, .var slen_i, .imm true, .var uip_a, .var t1_v, ()))
             (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64c =>
              .let_ (op64 (.add i64) (.var r64c.fst) (.imm 3)) fun r3c =>
              .let_ (Op.mk (.zext 32 64) (.var csz, ())) fun c64 =>
              .let_ (op64 (.add i64) (.var r3c.fst) (.var c64.fst)) fun rend =>
              .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var rend.fst, .var alen, ())) fun hbad2 =>
              .jnz (.var hbad2.fst)
                (.jump B (.var open_i, .var slen_i, .imm true, .var uip_a, .var t1_v, ()))
                (.group (sig := [[]]) (fun _Jtk => .cons (fun _ =>
                   .jump Jhdr.fst (.var f_a, .var csz, ())) .nil) fun Jtk =>
                 .let_ (op64 (.add i64) (.var h) (.imm 520)) fun pprb =>
                 .load i64 (.var pprb.fst) fun prb =>
                 .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var prb, .imm 0, ())) fun hprb =>
                 .jnz (.var hprb.fst)
                   (.let_ (op64 (.add i64) (.var h) (.imm 600)) fun ptk1 =>
                    .load i64 (.var ptk1.fst) fun tk =>
                    .let_ (op64 (.add i64) (.var tk) (.imm 1)) fun tk1 =>
                    .let_ (op64 (.add i64) (.var h) (.imm 600)) fun ptk2 =>
                    .store (.var tk1.fst) (.var ptk2.fst) (.jump Jtk.fst ()))
                   (.jump Jtk.fst ()))))))

private theorem shrink_blk_reason_step_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip_a : BitVec 32} {beg end_b open_i slen_i t_a mcl_i mcf_i ticks_i : BitVec 64}
    {keepLen : Nat}
    {R : Mem 64 → Prop} {m_i : Mem 64} {Q : Post [.bool]} {X : XPost}
    {B L : Cont [i64, i64, .bool, i32, i64]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns sstk wsort ar trl vals)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hb_i : ShrinkBaseInv h mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i ar trl
      mcl_i mcf_i slen_i.toNat keepLen)
    (hstk_i : ShrinkStk8 mrk_i sstk_i slen_i.toNat)
    (hblk_i : ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat)
    (hop2 : 2 ≤ open_i.toNat) (hopl : open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat)
    (hte : t_a.toNat < h.trail_end.toNat) (ht_pos' : 0 < t_a.toNat)
    (hueq : (trl[t_a.toNat]?.getD 0#32).toNat = uip_a.toNat)
    (hulvl : (lvl[uip_a.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hcnt_a : trailCount8 trl mrk_i t_a.toNat ≤ open_i.toNat - 1)
    (h8_a : ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i (t_a.toNat - 1) t_a.toNat)
    (hm_i : (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_i).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_i)
    (hB : ∀ r m', (∃ mrk_b mclr_b sstk_b wsort_b mcl_b mcf_b ticks_b t_uip,
      ShrinkBaseInv h mrk mrk_b tmp mclr mclr_b lvl rsns sstk sstk_b wsort wsort_b ar trl
        mcl_b mcf_b r.2.1.toNat keepLen ∧
      (r.2.2.1 = false → ShrinkStk8 mrk_b sstk_b r.2.1.toNat ∧ r.2.2.2.1 ≠ 0xFFFFFFFF#32 ∧
        t_uip < h.trail_end.toNat ∧ (trl[t_uip]?.getD 0#32).toNat = r.2.2.2.1.toNat ∧
        (mrk_b[r.2.2.2.1.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
        (lvl[r.2.2.2.1.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
        ShrinkBlk8 tmp mrk_b beg.toNat end_b.toNat ∧
        (∀ w < h.cur_vars.toNat, (mrk_b[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
          w = r.2.2.2.1.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
            (trl[idx]?.getD 0#32).toNat / 2 = w ∧
            ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat trl lvl rsns ar
              mrk_b idx)) ∧
      (Eq ((minDfsHdrUpd h mcl_b mcf_b ticks_b).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
       array (t := i8) h.mark mrk_b ⋆ array (t := i32) h.level lvl ⋆
       array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
       array (t := i32) h.shrink_stk sstk_b ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort_b ⋆ array (t := i32) h.min_clr mclr_b ⋆ R) m') → B r m')
    (hL : ∀ ys m', ys.2.2.2.2.1.toNat < t_a.toNat →
      (∃ mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ticks_1,
        ShrinkBaseInv h mrk mrk_1 tmp mclr mclr_1 lvl rsns sstk sstk_1 wsort wsort_1 ar trl
          mcl_1 mcf_1 ys.2.1.toNat keepLen ∧
        (ys.2.2.1 = false → ShrinkStk8 mrk_1 sstk_1 ys.2.1.toNat ∧
          1 ≤ ys.1.toNat ∧ ys.1.toNat ≤ (end_b.toNat - beg.toNat) + ys.2.1.toNat ∧
          ShrinkBlk8 tmp mrk_1 beg.toNat end_b.toNat ∧
          ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
            h.trail_end.toNat h.arena_len.toNat mrk_1 ys.2.2.2.2.1.toNat h.trail_end.toNat ∧
          trailCount8 trl mrk_1 (min (ys.2.2.2.2.1.toNat + 1) h.trail_end.toNat) ≤ ys.1.toNat) ∧
        (Eq ((minDfsHdrUpd h mcl_1 mcf_1 ticks_1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_1 ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_1 ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_1 ⋆ array (t := i32) h.min_clr mclr_1 ⋆ R) m') →
      L ys m') :
    wp Γ Q X (shrinkReasonStepExpr hp h.mark h.level h.shrink_stk h.arena h.cur_vars
      h.arena_len blvl open_i slen_i false uip_a (t_a - 1#64)
      (h.reason + (uip_a >>> 1).setWidth 64 * 4#64) B L) m_i := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have htm1 : (t_a - 1#64).toNat = t_a.toNat - 1 := by bv_omega
  have huip_lt2v : uip_a.toNat < 2 * h.cur_vars.toNat := by
    rw [← hueq]; exact htr.trail_lits_lt t_a.toNat hte
  have hur4 : ((uip_a >>> 1).setWidth 64 * 4#64).toNat / 4 = uip_a.toNat / 2 := by
    have := uip_a.isLt
    have := bv32_lshr_1 uip_a
    bv_omega
  have hur_nat : ((uip_a >>> 1).setWidth 64 * 4#64).toNat / 4 = (uip_a >>> 1).toNat := by
    rw [hur4, bv32_lshr_1]
  have hur_bd : ((uip_a >>> 1).setWidth 64 * 4#64).toNat / 4 < rsns.length := by
    rw [hur4]; exact lt_of_lt_of_le (by omega) hbds.rsns_len
  have hur_bd' : (uip_a >>> 1).toNat < rsns.length := by rw [← hur_nat]; exact hur_bd
  dsimp only [shrinkReasonStepExpr]
  have hBw : Unit → _ := fun () => hB
  have hLw : Unit → _ := fun () => hL
  clear hB hL
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hBw () (open_i, slen_i, true, uip_a, t_a - 1#64, ()) m_i
          ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, 0, hb_i,
            (fun h' => by cases h'), hm_i⟩
    · ftactic =>
        let rsn := rsns[(uip_a >>> 1).toNat]'hur_bd'
        have hrsn_ne : rsn ≠ 0xFFFFFFFF#32 := by assumption
        have hrsn_eq : rsn = rsns[(trl[t_a.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
          have hbd_r : (trl[t_a.toNat]?.getD 0#32).toNat / 2 < rsns.length := by
            rw [hueq]; exact lt_of_lt_of_le (by omega) hbds.rsns_len
          rw [List.getElem?_eq_getElem hbd_r, Option.getD_some]
          dsimp only [rsn]; congr 1; rw [bv32_lshr_1, hueq]
        let is_bin := ((rsn &&& 0x80000000#32) != 0#32)
        have his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32 := by
          dsimp only [is_bin]; simp
        obtain ⟨hbig_f, hq_inv⟩ := shrink_blk_reason_facts hbds.ar_len
          htr hblvl_lt hte hueq hulvl hrsn_eq hrsn_ne his_bin
        refine wp_join_group (ts := [.bool, i32])
          (fun (f_hdr, csz_h, ()) m_hdr =>
            f_hdr = false ∧
            (f_hdr = false → (is_bin = true → csz_h = 1#32) ∧
              (is_bin = false → csz_h.toNat = arenaClauseSize ar rsn.toNat)) ∧
            ∃ ticks_h,
              (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_h).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
               array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
               array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
               array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.arena ar ⋆
               array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R)
                m_hdr) ?_ ?_
        · rintro _ ⟨f_hdr, csz_h, ⟨⟩⟩ m_hdr ⟨rfl, hcsz_h, ticks_h, hm_hdr⟩
          rw [Blocks.get_here]
          have hcsz_h' :
              (((rsns[(uip_a >>> 1).toNat] &&& 0x80000000#32) != 0#32, ()).fst = true →
                csz_h = 1#32) ∧
              (((rsns[(uip_a >>> 1).toNat] &&& 0x80000000#32) != 0#32, ()).fst = false →
                csz_h.toNat = arenaClauseSize ar rsn.toNat) := by
            simpa [is_bin, rsn] using hcsz_h rfl
          have his_bin' : ((rsns[(uip_a >>> 1).toNat] &&& 0x80000000#32) != 0#32, ()).fst = true ↔
              ¬ rsn &&& 0x80000000#32 = 0#32 := by
            dsimp only [is_bin, rsn] at his_bin; exact his_bin
          exact shrink_blk_cl_iter_wp hSL hbds htmp_len0 htr hblvl_lt hte ht_pos' htm1
            hend_le hueq hulvl hblk_lt hrsn_ne hrsn_eq his_bin'
            (by simpa [is_bin, rsn] using hbig_f) (by simpa [is_bin, rsn] using hq_inv)
            hcsz_h' hb_i hblk_i hstk_i h8_a hcnt_a hop2 hopl hm_hdr
            (fun _n' ys m' hn' hy => by
              rcases ys with ⟨open_n, slen_n, failed_n, uip_n, t_n, ⟨⟩⟩
              obtain ⟨rfl, hy'⟩ := hy
              exact hLw () (open_n, slen_n, failed_n, uip_n, t_n, ()) m'
                (by dsimp only; omega) hy')
        · intro Jhdr hJhdr
          have hJhdrw : Unit → _ := fun () => hJhdr; clear hJhdr
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hibt : is_bin = true := by
                  have hne0 : ¬ (rsn &&& 0x80000000#32) = 0#32 := by assumption
                  exact his_bin.mpr hne0
                exact hJhdrw () (false, 1#32, ()) m_i ⟨rfl, fun _ =>
                  ⟨fun _ => rfl, fun h' => by rw [hibt] at h'; cases h'⟩, ticks_i, hm_i⟩
            · ftactic =>
                have hibf : is_bin = false := by
                  have he0 : (rsn &&& 0x80000000#32) = 0#32 := by assumption
                  exact Bool.eq_false_iff.mpr fun ht => (his_bin.mp ht) he0
                obtain ⟨_, _, ha3, hcsz3, hacsz⟩ := hbig_f hibf
                exfalso
                have hbad : h.arena_len.toNat < (rsn.toNat + BitVec.toNat 3#64) % 2 ^ 64 := by
                  assumption
                have := hbds.alen_lt; bv_omega
            · ftactic =>
                have hibf : is_bin = false := by
                  have he0 : (rsn &&& 0x80000000#32) = 0#32 := by assumption
                  exact Bool.eq_false_iff.mpr fun ht => (his_bin.mp ht) he0
                obtain ⟨_, _, ha3, hcsz3, hacsz⟩ := hbig_f hibf
                have h4_ar2 : ((rsn.setWidth 64 + 2#64) * 4#64).toNat / 4 = rsn.toNat + 2 := by
                  have := hbds.alen_lt; bv_omega
                have har2_bd : ((rsn.setWidth 64 + 2#64) * 4#64).toNat / 4 < ar.length := by
                  rw [h4_ar2]; have := hbds.ar_len; omega
                let csz := ar[((rsn.setWidth 64 + 2#64) * 4#64).toNat / 4]'har2_bd
                have hcsz_eq : csz.toNat = arenaClauseSize ar rsn.toNat := by
                  have har2' : rsn.toNat + 2 < ar.length := by have := hbds.ar_len; omega
                  dsimp only [arenaClauseSize, csz]
                  rw [← Option.getD_some (b := 0#32)
                    (a := ar[((rsn.setWidth 64 + 2#64) * 4#64).toNat / 4]'har2_bd),
                    ← List.getElem?_eq_getElem har2_bd, h4_ar2]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exfalso
                      rw [← hcsz_eq] at hacsz
                      have := hbds.alen_lt
                      have : rsn.toNat < 2 ^ 32 := rsn.isLt
                      have : csz.toNat < 2 ^ 32 := csz.isLt
                      have hbad2 : h.arena_len.toNat <
                          (rsn.toNat + BitVec.toNat 3#64 + csz.toNat) % 2 ^ 64 := by
                        assumption
                      rw [show BitVec.toNat 3#64 = 3 from rfl] at hbad2
                      omega
                  · ftactic =>
                      refine wp_join_group (ts := []) (fun _ m_tk => ∃ ticks_h,
                          (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_h).At hp) ⋆
                           array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk_i ⋆
                           array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                           array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk_i ⋆
                           array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort_i ⋆
                           array (t := i32) h.min_clr mclr_i ⋆ R) m_tk) ?_ ?_
                      · rintro _ ⟨⟩ m_tk ⟨ticks_h, hm_tk⟩
                        rw [Blocks.get_here]
                        exact hJhdrw () (false, csz, ()) m_tk ⟨rfl, fun _ =>
                          ⟨(fun h' => by rw [hibf] at h'; cases h'), fun _ => hcsz_eq⟩,
                          ticks_h, hm_tk⟩
                      · intro Jtk hJtk
                        have hJtkw : Unit → _ := fun () => hJtk; clear hJtk
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hJtkw () () _ ⟨ticks_i + 1#64, by
                                rw [← minDfsHdrUpd_set_ticks h mcl_i mcf_i ticks_i]
                                framecalc⟩
                          · ftactic => exact hJtkw () () m_i ⟨ticks_i, hm_i⟩

/-! ## 3. Factored Outer Loop & Main WP Theorem (`kissat_shrink_block_wp`) -/

private abbrev shrinkOuterJtExpr {V : Ty → Type} {C : List Ty → Type}
    (h pMark pLevel pReason pShrinkStk pArena cv alen : V i64)
    (blvl : V i32) (open_i slen_i : V i64)
    (f_a : V .bool) (uip_a : V i32) (t_a : V i64)
    (B L : C [i64, i64, .bool, i32, i64]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[]]) (fun _Jt => .cons (fun _ =>
    .group (sig := [[.bool]]) (fun _J2 => .cons (fun f_j =>
      .jump B (.var open_i, .var slen_i, .var f_j.fst, .var uip_a, .var t_a, ()))
      .nil) fun J2 =>
    .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var open_i, .imm 1, ())) fun hne =>
    .jnz (.var hne.fst) (.jump J2.fst (.imm true, ())) (.jump J2.fst (.var f_a, ())))
    .nil) fun Jt =>
  .jnz (.var f_a) (.jump Jt.fst ())
    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var open_i, .imm 1, ())) fun ho1b =>
     .jnz (.var ho1b.fst) (.jump Jt.fst ())
       (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var t_a, .imm 0, ())) fun ht0 =>
        .jnz (.var ht0.fst) (.jump Jt.fst ())
          (.let_ (op64 (.sub i64) (.var t_a) (.imm 1)) fun t1 =>
           .let_ (Op.mk (.lshr i32) (.var uip_a, .imm 1, ())) fun uv =>
           .let_ (Op.mk (.zext 32 64) (.var uv.fst, ())) fun uv64 =>
           .let_ (op64 (.mul i64) (.var uv64.fst) (.imm 4)) fun uoff =>
           .let_ (op64 (.add i64) (.var pReason) (.var uoff.fst)) fun uaddr =>
           shrinkReasonStepExpr h pMark pLevel pShrinkStk pArena
             cv alen blvl open_i slen_i f_a uip_a t1.fst uaddr.fst B L)))

private abbrev shrinkOuterExpr {V : Ty → Type} {C : List Ty → Type}
    (h pTmp pMark pLevel pReason pTrail pShrinkStk pArena cv alen : V i64)
    (beg end_b : V i64) (blvl : V i32) (max_tr open0 slen : V i64) : Expr V C [.bool] :=
  .group (sig := [i64 :: [i64, .bool, i32, i64]]) (fun _B => .cons (fun b =>
      shrinkAfterExpr h pTmp pMark pShrinkStk beg end_b b.2.1 b.2.2.1 b.2.2.2.1) .nil)
    fun B =>
    .group (sig := [[i64, i64, .bool, i32, i64]]) (fun L => .cons (fun s =>
      let open_i := s.1; let slen_i := s.2.1; let failed_i := s.2.2.1
      let uip_i := s.2.2.2.1; let t_i := s.2.2.2.2.1
      .jnz (.var failed_i)
        (.jump B.fst (.var open_i, .var slen_i, .var failed_i, .var uip_i, .var t_i, ()))
        (shrinkTrailFindExpr h pMark pTrail failed_i uip_i t_i fun f_a uip_a t_a =>
          shrinkOuterJtExpr h pMark pLevel pReason pShrinkStk pArena
            cv alen blvl open_i slen_i f_a uip_a t_a B.fst L.fst)) .nil)
      (fun L => .jump L.fst (.var open0, .var slen, .imm false,
        .imm (4294967295 : BitVec 32), .var max_tr, ()))

private theorem shrink_blk_outer_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr lvl rsns sstk sstk1 wsort ar trl : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b max_tr slen : BitVec 64} {keepLen : Nat}
    {R : Mem 64 → Prop} {m_1 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns sstk wsort ar trl vals)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk_lvl : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hb1 : ShrinkBaseInv h mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort ar trl
      h.min_clr_len h.min_clr_full slen.toNat keepLen)
    (hstk8 : ShrinkStk8 mrk1 sstk1 slen.toNat)
    (hbp : ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat)
    (h8_0 : ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 max_tr.toNat h.trail_end.toNat)
    (hcnt1 : trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen.toNat)
    (hsl_eq : slen.toNat = end_b.toNat - beg.toNat)
    (hsub0 : (end_b - beg).toNat = end_b.toNat - beg.toNat)
    (hm1 : (Eq ((minDfsHdrUpd h h.min_clr_len h.min_clr_full h.search_ticks).At hp) ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk1 ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk1 ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort ⋆
      array (t := i32) h.min_clr mclr ⋆ R) m_1)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32)) (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort' ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (shrinkOuterExpr hp h.tmp_lits h.mark h.level h.reason h.trail h.shrink_stk h.arena
        h.cur_vars h.arena_len beg end_b blvl max_tr (end_b - beg) slen) m_1 := by
  dsimp only [shrinkOuterExpr]
  have hmv31 := hbds.mv_lt
  have hend_le : end_b.toNat ≤ h.cur_vars.toNat := le_trans hend_kl hkl_cv
  refine wp_loop_break_group (brkTs := [i64, i64, .bool, i32, i64])
    (lpTs := [i64, i64, .bool, i32, i64])
    (fun (open_b, slen_b, failed_b, uip_b, _t_b, ()) m_b =>
      ∃ mrk_b mclr_b sstk_b wsort_b mcl_b mcf_b ticks_b t_uip,
        ShrinkBaseInv h mrk mrk_b tmp mclr mclr_b lvl rsns sstk sstk_b wsort wsort_b
          ar trl mcl_b mcf_b slen_b.toNat keepLen ∧
        (failed_b = false → ShrinkStk8 mrk_b sstk_b slen_b.toNat ∧
          uip_b ≠ 0xFFFFFFFF#32 ∧ t_uip < h.trail_end.toNat ∧
          (trl[t_uip]?.getD 0#32).toNat = uip_b.toNat ∧
          (mrk_b[uip_b.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
          (lvl[uip_b.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
          ShrinkBlk8 tmp mrk_b beg.toNat end_b.toNat ∧
          (∀ w < h.cur_vars.toNat, (mrk_b[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
            w = uip_b.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
              (trl[idx]?.getD 0#32).toNat / 2 = w ∧
              ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat
                trl lvl rsns ar mrk_b idx)) ∧
        (Eq ((minDfsHdrUpd h mcl_b mcf_b ticks_b).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_b ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_b ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_b ⋆ array (t := i32) h.min_clr mclr_b ⋆ R) m_b)
    (fun n (open_i, slen_i, failed_i, uip_i, t_i, ()) m_i =>
      n = t_i.toNat ∧
      ∃ mrk_i mclr_i sstk_i wsort_i mcl_i mcf_i ticks_i,
        ShrinkBaseInv h mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i
          ar trl mcl_i mcf_i slen_i.toNat keepLen ∧
        (failed_i = false → ShrinkStk8 mrk_i sstk_i slen_i.toNat ∧ 1 ≤ open_i.toNat ∧
          open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat ∧
          ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat ∧
          ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
            h.trail_end.toNat h.arena_len.toNat mrk_i t_i.toNat h.trail_end.toNat ∧
          trailCount8 trl mrk_i (min (t_i.toNat + 1) h.trail_end.toNat) ≤ open_i.toNat) ∧
        (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_i).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_i) ?_ ?_ ?_
  · rintro _B ⟨open_b, slen_b, failed_b, uip_b, t_b, ⟨⟩⟩ m_b
      ⟨mrk_b, mclr_b, sstk_b, wsort_b, mcl_b, mcf_b, ticks_b, t_uip, hb_b, hok_b, hm_b⟩
    rw [Blocks.get_here]
    exact shrink_after_wp hMm hbds htmp_len0 htr hbeg_end hend_kl hkl_cv
      hblk_lvl hkeep rfl hb_b hok_b hm_b hQ
  · rintro B L _n ⟨open_i, slen_i, failed_i, uip_i, t_i, ⟨⟩⟩ m_i hB hL
      ⟨rfl, mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, hb_i, hok_i, hm_i⟩
    rw [Blocks.get_here]
    by_cases hfi : failed_i = true
    · subst hfi
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, 0, hb_i,
            (fun h' => False.elim (Bool.noConfusion h')), hm_i⟩
    · have hff : failed_i = false := Bool.eq_false_iff.mpr hfi
      subst hff
      obtain ⟨hstk_i, hop1, hopl, hblk_i, h8_i, hcnt_i⟩ := hok_i rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          dsimp only [shrinkTrailFindExpr]
          refine shrink_blk_trail_find_wp (uip_i := uip_i)
            (kBrk := fun f_a uip_a t_a => shrinkOuterJtExpr hp h.mark h.level h.reason
              h.shrink_stk h.arena h.cur_vars h.arena_len blvl open_i slen_i f_a uip_a t_a B L)
            hbds htr hb_i h8_i hcnt_i hm_i ?_
          intro f_a uip_a t_a hok_a
          refine wp_join_group (ts := []) (fun _ m_j => m_j = m_i) ?_ ?_
          · rintro _ ⟨⟩ m_j hm_j; rw [hm_j, Blocks.get_here]
            refine wp_join_group (ts := [.bool])
              (fun (f_j, ()) m_j2 => m_j2 = m_i ∧ (f_j = false → open_i = 1#64 ∧ f_a = false))
              ?_ ?_
            · rintro _ ⟨f_j, ⟨⟩⟩ m_j2 ⟨hm_j2, hok_j⟩; rw [hm_j2, Blocks.get_here]
              by_cases hf_j : f_j = true
              · subst hf_j
                exact hB (open_i, slen_i, true, uip_a, t_a, ()) m_i
                  ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, 0, hb_i,
                    (fun h' => False.elim (Bool.noConfusion h')), hm_i⟩
              · have hfj : f_j = false := Bool.eq_false_iff.mpr hf_j
                subst hfj
                obtain ⟨ho1, hfa⟩ := hok_j rfl
                obtain ⟨_, hte, hueq, hu8, hulvl, hcnt_a, h8_a⟩ := hok_a hfa
                have hcnt0 : trailCount8 trl mrk_i t_a.toNat = 0 := by
                  have : open_i.toNat = 1 := by simp [ho1]
                  omega
                have hne_ff : uip_a ≠ 0xFFFFFFFF#32 :=
                  shrink_open1_uip_ne (lt_of_lt_of_le hte hbds.trl_len)
                    (Nat.lt_of_lt_of_le (htr.trail_lits_lt t_a.toNat hte)
                      (Nat.mul_le_mul_left 2 hbds.cv_le)) hmv31 hueq
                exact hB (open_i, slen_i, false, uip_a, t_a, ()) m_i
                  ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, t_a.toNat, hb_i,
                    (fun _ => ⟨hstk_i, hne_ff, hte, hueq, hu8, hulvl, hblk_i,
                      shrink_open1_done hueq h8_a hcnt0⟩), hm_i⟩
            · intro J2 hJ2
              have hJ2w : Unit → _ := fun () => hJ2; clear hJ2
              sym =>
                fsteps_nogrp
                · ftactic => exact hJ2w () (true, ()) m_i ⟨rfl, fun h' => Bool.noConfusion h'⟩
                · ftactic =>
                    have ho1 : open_i = 1#64 := by assumption
                    exact hJ2w () (f_a, ()) m_i ⟨rfl, fun hfa => ⟨ho1, hfa⟩⟩
          · intro Jt hJt
            have hJtw : Unit → _ := fun () => hJt; clear hJt
            sym =>
              fsteps_nogrp
              · ftactic => exact hJtw () () m_i rfl
              · ftactic => exact hJtw () () m_i rfl
              · ftactic => exact hJtw () () m_i rfl
              · ftactic =>
                  have hfa' : f_a = false := by assumption
                  have hne1 : open_i ≠ 1#64 := by assumption
                  have ht_pos' : 0 < t_a.toNat := Nat.pos_of_ne_zero fun h0 =>
                    (by assumption : ¬ t_a = 0#64) (BitVec.eq_of_toNat_eq h0)
                  have hop2 : 2 ≤ open_i.toNat := by
                    have : open_i.toNat ≠ 1 := fun h' => hne1 (BitVec.eq_of_toNat_eq h')
                    omega
                  subst hfa'
                  obtain ⟨ht_le, hte, hueq, _hu8, hulvl, hcnt_a, h8_a⟩ := hok_a rfl
                  refine shrink_blk_reason_step_wp hSL hbds htmp_len0 htr hblvl_lt hend_le
                    hblk_lt hb_i hstk_i hblk_i hop2 hopl hte ht_pos' hueq hulvl hcnt_a h8_a hm_i
                    (fun r m' hr => hB r m' hr)
                    (fun ys m' hlt hy => by
                      revert hlt hy
                      rcases ys with ⟨open_n, slen_n, failed_n, uip_n, t_n, ⟨⟩⟩
                      intro hlt hy
                      exact hL _ (open_n, slen_n, failed_n, uip_n, t_n, ()) m'
                        (by dsimp only at hlt; omega) ⟨rfl, hy⟩)
  · intro _B L _hB hL
    exact hL max_tr.toNat (end_b - beg, slen, false, 0xFFFFFFFF#32, max_tr, ()) m_1
      ⟨rfl, mrk1, mclr, sstk1, wsort, h.min_clr_len, h.min_clr_full, h.search_ticks,
        hb1, fun _ => ⟨hstk8, by rw [hsub0]; omega, by rw [hsub0]; omega, hbp, h8_0,
          by rw [hsub0, ← hsl_eq]; exact hcnt1⟩, hm1⟩

private abbrev shrinkInitExpr {V : Ty → Type} {C : List Ty → Type}
    (pTmp pMark pShrinkStk beg end_b : V i64)
    (kAfter : V i64 → Expr V C [.bool]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64, i64]]) (fun L1 => .cons (fun s =>
    let slen := s.1; let k := s.2.1
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var k, .var end_b, ())) fun hlt =>
    .jnz (.var hlt.fst)
      (.let_ (op64 (.mul i64) (.var k) (.imm 4)) fun off =>
       .let_ (op64 (.add i64) (.var pTmp) (.var off.fst)) fun addr =>
       .load i32 (.var addr.fst) fun lit =>
       .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun v =>
       shrinkBit8SetExpr pMark v.fst
         (.let_ (op64 (.mul i64) (.var slen) (.imm 4)) fun soff =>
          .let_ (op64 (.add i64) (.var pShrinkStk) (.var soff.fst)) fun saddr =>
          .store (.var v.fst) (.var saddr.fst)
            (.let_ (op64 (.add i64) (.var slen) (.imm 1)) fun sl1 =>
             .let_ (op64 (.add i64) (.var k) (.imm 1)) fun k1 =>
             .jump L1.fst (.var sl1.fst, .var k1.fst, ()))))
      (kAfter slen)) .nil) fun L1 => .jump L1.fst (.imm 0, .var beg, ())

private theorem shrink_blk_init_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk : List (BitVec 8)}
    {tmp mclr lvl rsns sstk wsort ar trl tpos : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b max_tr : BitVec 64} {keepLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {kAfter : Val i64 → Expr Val Cont [.bool]}
    (hbds : MinBaseBounds h mrk mclr lvl rsns sstk wsort ar trl vals)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    (hmin0 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h.min_clr_len.toNat h.min_clr_full mrk mclr trl lvl rsns ar (activeTmpLits tmp keepLen))
    (hno8 : ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (lvl[l / 2]?.getD 0#32).toNat = blvl.toNat ∧ (tpos[l / 2]?.getD 0#32).toNat ≤ max_tr.toNat)
    (hm : (Eq ((minDfsHdrUpd h h.min_clr_len h.min_clr_full h.search_ticks).At hp) ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort ⋆
      array (t := i32) h.min_clr mclr ⋆ R) m)
    (hkAfter : ∀ slen mrk1 sstk1 m_1,
      slen.toNat = end_b.toNat - beg.toNat →
      ShrinkBaseInv h mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort ar trl
        h.min_clr_len h.min_clr_full slen.toNat keepLen →
      ShrinkStk8 mrk1 sstk1 slen.toNat →
      ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat →
      ShrinkAll8 h.cur_vars.toNat blvl trl lvl rsns ar h.cur_level.toNat
        h.trail_end.toNat h.arena_len.toNat mrk1 max_tr.toNat h.trail_end.toNat →
      trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen.toNat →
      (Eq ((minDfsHdrUpd h h.min_clr_len h.min_clr_full h.search_ticks).At hp) ⋆
       array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk1 ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk1 ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort ⋆
       array (t := i32) h.min_clr mclr ⋆ R) m_1 →
      wp Γ Q X (kAfter slen) m_1) :
    wp Γ Q X (shrinkInitExpr h.tmp_lits h.mark h.shrink_stk beg end_b kAfter) m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := fun j hj1 hj2 => by
    have := (hblk j hj1 hj2).1; omega
  have hb0 : ShrinkBaseInv h mrk mrk tmp mclr mclr lvl rsns sstk sstk wsort wsort ar trl
      h.min_clr_len h.min_clr_full 0 keepLen :=
    ⟨rfl, rfl, hbds.mcl_le, rfl, rfl, Nat.zero_le _, fun _ _ => rfl, hmin0,
      fun _ _ h' => h', fun w hw h8w => absurd (hno8 w hw) h8w, fun _ hj => by cases hj⟩
  dsimp only [shrinkInitExpr]
  refine wp_loop_group (ts := [i64, i64]) (fun n (slen, k, ()) m_1 =>
      n = end_b.toNat - k.toNat ∧ beg.toNat ≤ k.toNat ∧ k.toNat ≤ end_b.toNat ∧
      slen.toNat = k.toNat - beg.toNat ∧
      ∃ mrk1 sstk1, ShrinkBaseInv h mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort ar trl
        h.min_clr_len h.min_clr_full slen.toNat keepLen ∧
        ShrinkStk8 mrk1 sstk1 slen.toNat ∧
        (∀ j, beg.toNat ≤ j → j < k.toNat →
          (mrk1[(tmp[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
        trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen.toNat ∧
        (∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
          ∃ j, beg.toNat ≤ j ∧ j < k.toNat ∧ (tmp[j]?.getD 0#32).toNat / 2 = w) ∧
        (Eq ((minDfsHdrUpd h h.min_clr_len h.min_clr_full h.search_ticks).At hp) ⋆
         array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk1 ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk1 ⋆
         array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort ⋆
         array (t := i32) h.min_clr mclr ⋆ R) m_1) ?_ ?_
  · rintro L1 _n1 ⟨slen, k, ⟨⟩⟩ m_1 hL1 ⟨rfl, hbk, hke, hsl_k, mrk1, sstk1, hb1, hstk8, hbp,
        hcnt1, hno8o, hm1⟩
    rw [Blocks.get_here]
    have hL1w : Unit → _ := fun () => hL1; clear hL1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < end_b.toNat := by assumption
          have hk4 : (k * 4#64).toNat / 4 = k.toNat := by bv_omega
          have hk_bd : (k * 4#64).toNat / 4 < tmp.length := by rw [hk4]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              let v := tmp[(k * 4#64).toNat / 4]'hk_bd >>> 1
              have hk_bd' : k.toNat < tmp.length := by omega
              have hget_v : tmp[(k * 4#64).toNat / 4]'hk_bd = tmp[k.toNat]'hk_bd' := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem hk_bd,
                  ← List.getElem?_eq_getElem hk_bd', hk4]
              have hv_eq : v = tmp[k.toNat]'hk_bd' >>> 1 := by
                dsimp only [v]; exact congrArg (fun x : BitVec 32 => x >>> 1) hget_v
              have hv_lt : v.toNat < h.cur_vars.toNat := by
                rw [hv_eq, bv32_lshr_1]
                have := hblk_lt k.toNat hbk hk_lt
                rw [List.getElem?_eq_getElem hk_bd', Option.getD_some] at this
                exact this
              have hv_nat : (v.setWidth 64).toNat = v.toNat := by
                rw [BitVec.toNat_setWidth]; have := v.isLt; omega
              have hvm : (v.setWidth 64).toNat < mrk1.length := by
                rw [hv_nat, hb1.mrk_len]; exact lt_of_lt_of_le hv_lt (le_trans hcv hbds.mrk_len)
              have hsl4 : (slen * 4#64).toNat / 4 = slen.toNat := by bv_omega
              have hsl_bd : (slen * 4#64).toNat / 4 < sstk1.length := by
                rw [hsl4, hb1.sstk_len]; exact lt_of_lt_of_le (by omega) hbds.sstk_len
              sym =>
                fsteps_nogrp
                ftactic =>
                  let v0 := tmp[k.toNat]'hk_bd' >>> 1
                  obtain ⟨_hv_lt', _hsl_arr, _hvm_arr, hb2, hstk2, hbp2, hcnt2, hno8o2⟩ :=
                    shrink_init_step hbds htr hbk hk_lt hend_kl hkl_cv hblk hb1
                      hstk8 hbp hcnt1 hno8o hsl_k hk_bd'
                  let mrk2 := mrk1.set v0.toNat (mrk1[v0.toNat]?.getD 0#8 ||| 8#8)
                  have hv0_nat : (v.setWidth 64).toNat = v0.toNat := by
                    dsimp only [v0]; rw [hv_nat, ← hv_eq]
                  have hget_m2 :
                      mrk1[(v.setWidth 64).toNat]'hvm = mrk1[v0.toNat]?.getD 0#8 := by
                    rw [← Option.getD_some (b := 0#8) (a := mrk1[(v.setWidth 64).toNat]'hvm),
                      ← List.getElem?_eq_getElem hvm, hv0_nat]
                  have hm_eq :
                      mrk1.set (v.setWidth 64).toNat
                        (BitVec.setWidth 8
                          (BitVec.setWidth 32 (mrk1[(v.setWidth 64).toNat]'hvm) ||| 8#32)) =
                      mrk2 := by
                    refine list_set_eq hv0_nat ?_
                    rw [bv8_or8_sw, hget_m2]
                  have hsl1 : (slen + 1#64).toNat = slen.toNat + 1 := by bv_omega
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := by bv_omega
                  refine hL1w () (end_b.toNat - (k + 1#64).toNat) (slen + 1#64, k + 1#64, ()) _
                    (by rw [hk1]; omega) ⟨rfl, by rw [hk1]; omega, by rw [hk1]; omega,
                      by rw [hsl1, hk1]; omega, mrk2, sstk1.set slen.toNat v0,
                      by rw [hsl1]; exact hb2, by rw [hsl1]; exact hstk2,
                      by rw [hk1]; exact hbp2, by rw [hsl1]; exact hcnt2,
                      by rw [hk1]; exact hno8o2, ?_⟩
                  have hv_sub : v = v0 := hv_eq
                  rw [← hv_sub, ← hm_eq, ← hsl4]
                  framecalc
      · ftactic =>
          have hk_eq : k.toNat = end_b.toNat := by
            have : ¬ (k.toNat < end_b.toNat) := by assumption
            omega
          rw [hk_eq] at hbp hno8o
          have h8_0 := shrink_init_all8 htr htpos_inv hblk hno8o
          exact hkAfter slen mrk1 sstk1 m_1 (by rw [hsl_k, hk_eq]) hb1 hstk8 hbp h8_0 hcnt1 hm1
  · intro L1 hL1
    exact hL1 (end_b.toNat - beg.toNat) (0#64, beg, ()) m
      ⟨rfl, le_refl _, le_of_lt hbeg_end, by simp, mrk, sstk, hb0, fun _ hj => by simp at hj,
        fun _ h1 h2 => by omega,
        by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
          exact Nat.le_of_eq (trailCount8_zero_of_all_zero (fun i hi => by
              have := htr.trail_lits_lt i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)); omega)
            hno8 _ (le_refl _)),
        fun w hw h8 => absurd (hno8 w hw) h8, hm⟩

public theorem kissat_shrink_block_wp (Γ : Env)
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec) :
    ∀ args m Q X, kissatShrinkBlockSpec args m Q X →
      Func.wp Γ kissat_shrink_block_body args m Q X := by
  rintro ⟨hp, beg, end_b, blvl, max_tr, ⟨⟩⟩ m Q X
    ⟨F_cur, h, keepLen, vals, mrk, tmp, mclr, lvl, rsns, sstk, wsort, ar, trl, tpos, R,
      hpre, hm, hQ⟩
  obtain ⟨hbds, htmp_len0, _htpos_len0, htr, htpos_inv, hmin0, hno8, _hbeg1, hbeg_end, hend_kl,
    hkl_cv, ⟨_hblvl_pos, hblvl_lt⟩, hblk, hkeep⟩ := hpre
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := fun j hj1 hj2 => by
    have := (hblk j hj1 hj2).1; omega
  unfold Func.wp kissat_shrink_block_body; dsimp only [kissat_shrink_block_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine shrink_blk_init_wp
        (kAfter := fun slen => shrinkOuterExpr hp h.tmp_lits h.mark h.level h.reason h.trail
          h.shrink_stk h.arena h.cur_vars h.arena_len beg end_b blvl max_tr (end_b - beg) slen)
        hbds htmp_len0 htr htpos_inv hmin0 hno8 hbeg_end hend_kl hkl_cv
        hblk (by rw [minDfsHdrUpd_self]; exact hm) fun slen mrk1 sstk1 m_1 hsl_eq hb1 hstk8 hbp
        h8_0 hcnt1 hm1 => ?_
      have hsub0 : (end_b - beg).toNat = end_b.toNat - beg.toNat := by bv_omega
      exact shrink_blk_outer_wp hMm hSL hbds htmp_len0 htr hblvl_lt hbeg_end hend_kl hkl_cv
        (fun k hk1 hk2 => (hblk k hk1 hk2).2.2.1) hkeep hblk_lt hb1 hstk8 hbp h8_0 hcnt1
        hsl_eq hsub0 hm1 hQ
