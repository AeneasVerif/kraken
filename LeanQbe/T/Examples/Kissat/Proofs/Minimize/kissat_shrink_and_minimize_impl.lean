/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_and_minimize_impl
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_sort_deduced_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinShrinkRevLoops
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_shrink_and_minimize_impl`
(`Proofs.Minimize.kissat_shrink_and_minimize_impl`)

Proves `public theorem kissat_shrink_and_minimize_impl_wp` against the small-footprint
`kissatShrinkAndMinimizeImplSpec` using only `Spec.Minimize.has_kissat_sort_deduced_clause`,
`Spec.Minimize.has_kissat_minimize_mark`, `Spec.Minimize.has_kissat_shrink_block`, and
`Spec.Minimize.has_kissat_minimize_literal` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Minimize
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

private noncomputable abbrev minShrinkUsedStepExpr {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty}
    (hp ws2Ptr pgBv uiBv : V i64) (luBv ul : V i32) (J : L [i64, i32, i64]) : Expr V L rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  let op32 (c : OpCode [i32, i32] [i32]) (a b : Arg V i32) := Op.mk c (a, b, ())
  let cmp64 (c : CmpOp) (a b : Arg V i64) := Op.mk (.cmp c i64) (a, b, ())
  let cmp32 (c : CmpOp) (a b : Arg V i32) := Op.mk (.cmp c i32) (a, b, ())
  let zext3264 (a : Arg V i32) := Op.mk (OpCode.zext 32 64) (a, ())
  let ws2Addr (cont : V i64 → Expr V L rs) :=
    .let_ (zext3264 (.var ul)) fun p0 =>
    .let_ (op64 (.mul i64) (.var p0.fst) (.imm 4)) fun p1 =>
    .let_ (op64 (.add i64) (.var ws2Ptr) (.var p1.fst)) fun p2 =>
    cont p2.fst
  let guardMaxVars (onIn onOut : Expr V L rs) :=
    .let_ (zext3264 (.var ul)) fun p20 =>
    .let_ (op64 (.add i64) (.var hp) (.imm 768)) fun pmv =>
    .load i64 (.var pmv.fst) fun mv =>
    .let_ (cmp64 .ult (.var p20.fst) (.var mv)) fun pcmp =>
    .jnz (.var pcmp.fst) onIn onOut
  .group (sig := [[i64, i32]])
    (fun Js1 =>
      .cons
        (fun (q : V i64 × V i32 × PUnit) =>
          .let_ (op64 (.add i64) (.var uiBv) (.imm 1)) fun p19 =>
          .jump J (.var q.fst, .var q.snd.fst, .var p19.fst, ()))
        .nil)
    fun Js1 =>
    .let_ (cmp32 .ne (.var ul) (.var luBv)) fun p19 =>
    .jnz (.var p19.fst)
      (.group (sig := [[]])
        (fun Js2 =>
          .cons
            (fun _ =>
              .let_ (op64 (.add i64) (.var pgBv) (.imm 1)) fun pPg =>
              .jump Js1.fst (.var pPg.fst, .var ul, ()))
            .nil)
        fun Js2 =>
        guardMaxVars
          (ws2Addr fun pa => .store (t := i32) (.imm 1) (.var pa) (.jump Js2.fst ()))
          (.jump Js2.fst ()))
      (.group (sig := [[]])
        (fun Js2 => .cons (fun _ => .jump Js1.fst (.var pgBv, .var luBv, ())) .nil)
        fun Js2 =>
        guardMaxVars
          (ws2Addr fun pa =>
           ws2Addr fun pb =>
           .load i32 (.var pb) fun old =>
           .let_ (op32 (.add i32) (.var old) (.imm 1)) fun inc =>
           .store (.var inc.fst) (.var pa) (.jump Js2.fst ()))
          (.jump Js2.fst ()))

private theorem minShrink_used_step_wp {Γ : Env} {rs : List Ty}
    {hdr h : FullHdr} {hp pg_bv ui_bv : Val i64} {lu_bv ul : Val i32}
    {ws2 ws2_u : List (BitVec 32)} {R : Mem 64 → Prop} {m_u : Mem 64} {Q : Post rs} {X : XPost}
    {J : Cont [i64, i32, i64]}
    (hmv31 : hdr.max_vars.toNat < 2 ^ 31)
    (hws2_len : hdr.max_vars.toNat ≤ ws2.length)
    (hws2_u_len : ws2_u.length = ws2.length)
    (hm_u : (Eq (hdr.At hp) ⋆ array (t := i32) h.work_stk2 ws2_u ⋆ R) m_u)
    (hJ : ∀ (pg' : BitVec 64) (lu' : BitVec 32) (ws2' : List (BitVec 32)) (m' : Mem 64),
      ws2'.length = ws2.length →
      (Eq (hdr.At hp) ⋆ array (t := i32) h.work_stk2 ws2' ⋆ R) m' →
      J (pg', lu', ui_bv + 1#64, ()) m') :
    wp Γ Q X (minShrinkUsedStepExpr hp h.work_stk2 pg_bv ui_bv lu_bv ul J) m_u := by
  refine wp_join_group (ts := [i64, i32])
    (fun (pg', lu', ()) m_1 =>
      ∃ ws2_1 : List (BitVec 32),
        ws2_1.length = ws2.length ∧
        (Eq (hdr.At hp) ⋆ array (t := i32) h.work_stk2 ws2_1 ⋆ R) m_1)
    ?_ ?_
  · rintro _ ⟨pg', lu', ⟨⟩⟩ m_1 ⟨ws2_1, hws2_1_len, hm_1⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJ pg' lu' ws2_1 m_1 hws2_1_len hm_1
  · intro Js1 hJs1
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [])
            (fun () m_2 =>
              ∃ ws2_2 : List (BitVec 32),
                ws2_2.length = ws2.length ∧
                (Eq (hdr.At hp) ⋆ array (t := i32) h.work_stk2 ws2_2 ⋆ R) m_2)
            ?_ ?_
          · rintro _ ⟨⟩ m_2 ⟨ws2_2, hws2_2_len, hm_2⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨ws2_2, hws2_2_len, hm_2⟩
          · intro Js2 hJs2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨ws2_u.set ul.toNat 1#32, by simp [hws2_u_len], by framecalc⟩
              · ftactic => exact ⟨ws2_u, hws2_u_len, hm_u⟩
      · ftactic =>
          refine wp_join_group (ts := [])
            (fun () m_2 =>
              ∃ ws2_2 : List (BitVec 32),
                ws2_2.length = ws2.length ∧
                (Eq (hdr.At hp) ⋆ array (t := i32) h.work_stk2 ws2_2 ⋆ R) m_2)
            ?_ ?_
          · rintro _ ⟨⟩ m_2 ⟨ws2_2, hws2_2_len, hm_2⟩
            rw [Blocks.get_here]
            exact hJs1 (pg_bv, lu_bv, ()) m_2 ⟨ws2_2, hws2_2_len, hm_2⟩
          · intro Js2 hJs2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hul_bd : ul.toNat < ws2_u.length := by
                    have := BitVec.isLt ul; omega
                  exact ⟨ws2_u.set ul.toNat (ws2_u[ul.toNat] + 1#32),
                    by simp [hws2_u_len], by framecalc⟩
              · ftactic => exact ⟨ws2_u, hws2_u_len, hm_u⟩

private theorem minShrink_done_post {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 mrk' : List (BitVec 8)}
    {tmp0 mclr0 lvl sstk0 ws2 ws2' wsort0 ws10 tmp_o : List (BitVec 32)}
    {orig_tlen : Nat} {bf : MinShrinkScratch} {keep_bv : BitVec 64}
    (hws2_len : ws2'.length = ws2.length)
    (horig : orig_tlen = h.tmp_len.toNat)
    (hmrk'_len : mrk'.length = mrk0.length)
    (hmrk'_zero : ∀ w < h.max_vars.toNat, mrk'[w]?.getD 0#8 = 0#8)
    (hsh_len : bf.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10)
    (hout : MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep_bv.toNat tmp_o) :
    MinShrinkPost F_cur h vals mrk0 mrk' tmp0 tmp_o mclr0 bf.mclr lvl sstk0 bf.sstk ws2 ws2'
      wsort0 bf.wsort ws10 bf.ws1 keep_bv 0#64 := by
  subst horig
  exact ⟨hout.tmp_len, hmrk'_len, hsh_len.mclr_len, hsh_len.sstk_len, hws2_len,
    hsh_len.wsort_len, hsh_len.ws1_len, Nat.zero_le _, hmrk'_zero, hout.keep_ge1, hout.keep_le,
    hout.tmp0_eq, hout.nodup, hout.elem_ok, hout.ent⟩

private theorem minShrink_one_post {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 mclr0 lvl rsns sstk0 ws2 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    (hpre : MinShrinkPre F_cur h vals mrk0 tmp0 mclr0 lvl rsns sstk0 ws2 wsort0 ar trl tpos ws10)
    (ht1 : h.tmp_len.toNat = 1) :
    MinShrinkPost F_cur h vals mrk0 mrk0 tmp0 tmp0 mclr0 mclr0 lvl sstk0 sstk0 ws2 ws2 wsort0
      wsort0 ws10 ws10 h.tmp_len h.min_clr_len := by
  have h1 : h.tmp_len.toNat ≤ tmp0.length := by
    have := hpre.bounds.cv_le; have := hpre.tmp_len; have := hpre.tmp_len_le; omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpre.bounds.mcl_le, hpre.mrk_zero,
    hpre.tmp_len_pos, le_refl _, rfl, ?_, fun j hj1 hj2 => absurd hj1 (by omega), hpre.entails⟩
  rcases tmp0 with _ | ⟨x, xs⟩
  · rw [ht1] at h1; cases h1
  · simp [ht1]

/-- FrameCalc WP correctness proof for `kissat_shrink_and_minimize_impl`. -/
public theorem kissat_shrink_and_minimize_impl_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_deduced_clause" kissatSortDeducedClauseSpec)
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec)
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec) :
    ∀ args m Q X, kissatShrinkAndMinimizeImplSpec args m Q X →
      Func.wp Γ kissat_shrink_and_minimize_impl_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, vals, mrk0, tmp0, mclr0, lvl, rsns, sstk0, ws2, wsort0, ar,
    trl, tpos, ws10, R, hpre, hm, hQ⟩
  unfold Func.wp kissat_shrink_and_minimize_impl_body
  dsimp only [kissat_shrink_and_minimize_impl_body]
  have hbds := hpre.bounds
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have htr := hpre.trail_inv
  have htp_inv := hpre.trail_pos_inv
  have htmp0_len := hpre.tmp_len
  have hlvl_len := hbds.lvl_len
  have htpos0_len := hpre.tpos_len
  have hsstk0_len := hpre.sstk_len
  have hws10_len := hpre.ws1_len
  have hclear := hpre.mrk_zero
  have hot_pos := hpre.tmp_len_pos
  have hot_le := hpre.tmp_len_le
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun () m_0 => ∃ conf_bv : BitVec 64,
          (Eq ((h.set_conflicts conf_bv).At hp) ⋆
           array (t := i32) h.tmp_lits tmp0 ⋆ array (t := i8) h.mark mrk0 ⋆
           array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
           array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
           array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
           array (t := i32) h.wsort wsort0 ⋆ array (t := i32) h.min_clr mclr0 ⋆
           array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws10 ⋆ R) m_0) ?_ ?_
      · rintro _ ⟨⟩ m_0 ⟨conf_bv, hm_0⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun () m_r => h.tmp_len.toNat = 1 ∧
                (Eq ((h.set_conflicts conf_bv).At hp) ⋆
                 array (t := i32) h.tmp_lits tmp0 ⋆ array (t := i8) h.mark mrk0 ⋆
                 array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                 array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                 array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                 array (t := i32) h.wsort wsort0 ⋆ array (t := i32) h.min_clr mclr0 ⋆
                 array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws10 ⋆ R) m_r) ?_ ?_
            · rintro _ ⟨⟩ m_r ⟨hot1, hm_r⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hQ 0#64 mrk0 tmp0 mclr0 sstk0 ws2 wsort0 ws10 h.tmp_len h.min_clr_len
                    h.min_clr_full conf_bv (h.learned_lits + h.tmp_len) h.min_removed
                    h.search_ticks h.res_sz _ (minShrink_one_post hpre hot1)
                    (by dsimp only [minShrinkHdrUpd]
                        rw [show h.set_tmp_len h.tmp_len = h from by cases h; rfl]
                        framecalc)
            · intro Js_ret hJs_ret
              have hJs_retw : PUnit → _ := fun () => hJs_ret; clear hJs_ret
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hot1 : h.tmp_len.toNat = 1 := by
                      have : h.tmp_len.toNat ≤ 1 := by assumption
                      omega
                    exact hJs_retw () () m_0 ⟨hot1, hm_0⟩
                · ftactic =>
                  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hSort
                  have hpre_s : SortDeducedPre (h.set_conflicts conf_bv) tmp0 lvl wsort0 := by
                    cases h
                    exact ⟨lt_trans hmv31 (by decide), le_trans hot_le hcv, htmp0_len,
                      hbds.lvl_len, hbds.wsort_len, fun k hk1 hk2 =>
                        lt_of_lt_of_le (hpre.lits_falsified k hk2).1 (Nat.mul_le_mul_left 2 hcv)⟩
                  refine ⟨h.set_conflicts conf_bv, tmp0, lvl, wsort0,
                    array (t := i8) h.mark mrk0 ⋆ array (t := i32) h.reason rsns ⋆
                    array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                    array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                    array (t := i32) h.min_clr mclr0 ⋆ array (t := i32) h.arena ar ⋆
                    array (t := i32) h.work_stk1 ws10 ⋆ R,
                    hpre_s,
                    by rw [show (h.set_conflicts conf_bv).tmp_lits = h.tmp_lits
                          from by cases h; rfl,
                         show (h.set_conflicts conf_bv).level = h.level from by cases h; rfl,
                         show (h.set_conflicts conf_bv).wsort = h.wsort from by cases h; rfl]
                       framecalc,
                    fun tmp_s wsort_s m_s hsort_p hm_s => ?_⟩
                  have hsort_p' : SortDeducedPost h tmp0 lvl wsort0 tmp_s wsort_s := by
                    cases h
                    exact ⟨hsort_p.tmp_len, hsort_p.wsort_len,
                      hsort_p.perm, hsort_p.head_pres, hsort_p.tail_pres, hsort_p.fwd_mem,
                      hsort_p.bwd_mem, hsort_p.levels_sorted⟩
                  rw [show (h.set_conflicts conf_bv).tmp_lits = h.tmp_lits from by cases h; rfl,
                    show (h.set_conflicts conf_bv).level = h.level from by cases h; rfl,
                    show (h.set_conflicts conf_bv).wsort = h.wsort from by cases h; rfl] at hm_s
                  have hs_post := minShrink_sort_post hpre hsort_p'
                  obtain ⟨hnd_s, hent_s, h0eq_s, h0lvl_s, hlits_s, hlvls_s⟩ := hs_post
                  have htmp_s_len : tmp_s.length = tmp0.length := hsort_p'.tmp_len
                  have hw_s_len : wsort_s.length = wsort0.length := hsort_p'.wsort_len
                  have hsorted_s : ∀ i j, 1 ≤ i → i ≤ j → j < h.tmp_len.toNat →
                      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
                    fun i j hi hij hj => hsort_p'.levels_sorted i j hi hij hj
                  have hno8_0 : ∀ w < h.cur_vars.toNat, (mrk0[w]?.getD 0#8 &&& 8#8) = 0#8 :=
                    fun w hw => by rw [hclear w (lt_of_lt_of_le hw hcv)]; rfl
                  have hmin0 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat
                      h.arena_len.toNat 0 0#64 vals mrk0 mclr0 trl lvl rsns ar [] :=
                    ⟨fun v hv => by rw [hclear v (lt_of_lt_of_le hv hcv)]; decide,
                      fun _ v hv hnz => by
                        rw [hclear v (lt_of_lt_of_le hv hcv)] at hnz; exact absurd rfl hnz,
                      fun idx hi h2 => by
                        have hlt : (trl[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
                          have := htr.trail_lits_lt idx hi; omega
                        rw [hclear _ (lt_of_lt_of_le hlt hcv)] at h2; exact absurd rfl h2⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hmv31' : (h.set_conflicts conf_bv).max_vars.toNat < 2 ^ 31 := by
                        cases h; exact hmv31
                      have hws2_len' : (h.set_conflicts conf_bv).max_vars.toNat ≤ ws2.length := by
                        cases h; exact hbds.ws2_len
                      let R_ui0 : Mem 64 → Prop :=
                        array (t := i8) h.mark mrk0 ⋆ array (t := i32) h.reason rsns ⋆
                        array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                        array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.wsort wsort_s ⋆
                        array (t := i32) h.min_clr mclr0 ⋆ array (t := i32) h.arena ar ⋆
                        array (t := i32) h.work_stk1 ws10 ⋆ R
                      have hm_ui0 : (Eq ((h.set_conflicts conf_bv).At hp) ⋆
                          array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.tmp_lits tmp_s ⋆
                          array (t := i32) h.level lvl ⋆ R_ui0) m_s := by
                        dsimp only [R_ui0]; framecalc
                      clear hm_s
                      generalize hR_ui_eq : R_ui0 = R_ui at hm_ui0
                      refine wp_loop_group (ts := [i64, i32, i64])
                        (fun n (pg_bv, lu_bv, ui_bv, ()) m_u =>
                          ∃ ws2_u : List (BitVec 32),
                            n = h.tmp_len.toNat - ui_bv.toNat ∧
                            ws2_u.length = ws2.length ∧
                            (Eq ((h.set_conflicts conf_bv).At hp) ⋆
                              array (t := i32) h.work_stk2 ws2_u ⋆
                              array (t := i32) h.tmp_lits tmp_s ⋆
                              array (t := i32) h.level lvl ⋆ R_ui) m_u)
                        ?_ ?_
                      · rintro J n ⟨pg_bv, lu_bv, ui_bv, ⟨⟩⟩ m_u hJs ⟨ws2_u, hn, hws2_u_len, hm_u⟩
                        rw [Blocks.get_here]
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hui_nat : ui_bv.toNat < h.tmp_len.toNat := by assumption
                              have hui_4 : (ui_bv * 4#64).toNat / 4 = ui_bv.toNat := by
                                rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                                  Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
                              have hvar_lt : (BitVec.setWidth 64
                                  (tmp_s[(ui_bv * 4#64).toNat / 4] >>> OfNat.ofNat 1)).toNat <
                                  h.max_vars.toNat := by
                                have helem : tmp_s[(ui_bv * 4#64).toNat / 4] =
                                    tmp_s[(ui_bv * 4#64).toNat / 4]?.getD 0#32 := by
                                  rw [List.getElem?_eq_getElem (by rw [hui_4]; omega)]; rfl
                                rw [helem, BitVec.toNat_setWidth]
                                simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                have hidx_eq :
                                    ui_bv.toNat * 4 % 2 ^ 64 / 4 = ui_bv.toNat := by
                                  rw [Nat.mod_eq_of_lt (by omega)]
                                  exact Nat.mul_div_cancel _ (by decide)
                                rw [hidx_eq]
                                have hlt := lt_of_lt_of_le
                                  (Nat.div_lt_of_lt_mul (hlits_s ui_bv.toNat hui_nat).1) hcv
                                rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
                              have hvar_4 : (BitVec.setWidth 64
                                  (tmp_s[(ui_bv * 4#64).toNat / 4] >>> OfNat.ofNat 1) * 4).toNat /
                                  4 = (BitVec.setWidth 64
                                  (tmp_s[(ui_bv * 4#64).toNat / 4] >>> OfNat.ofNat 1)).toNat := by
                                rw [BitVec.toNat_mul,
                                  show (OfNat.ofNat 4 : BitVec 64).toNat = 4 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                                exact Nat.mul_div_cancel _ (by decide)
                              have hvar_mod : (BitVec.setWidth 64
                                  (tmp_s[(ui_bv * 4#64).toNat / 4] >>> OfNat.ofNat 1) * 4).toNat %
                                  4 = 0 := by
                                have hlt64 : (BitVec.setWidth 64
                                    (tmp_s[(ui_bv * 4#64).toNat / 4] >>> OfNat.ofNat 1)).toNat *
                                    4 < 2 ^ 64 := by omega
                                rw [BitVec.toNat_mul,
                                  show (OfNat.ofNat 4 : BitVec 64).toNat = 4 from rfl,
                                  Nat.mod_eq_of_lt hlt64, Nat.mul_mod_left]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine minShrink_used_step_wp (hdr := h.set_conflicts conf_bv)
                                    (h := h) (hp := hp)
                                    (R := array (t := i32) h.tmp_lits tmp_s ⋆
                                      array (t := i32) h.level lvl ⋆ R_ui)
                                    (m_u := m_u) hmv31' hws2_len' hws2_u_len (by framecalc)
                                    fun pg' lu' ws2' m' hws2'_len hm' => ?_
                                  have hadd : (ui_bv + 1#64).toNat = ui_bv.toNat + 1 := by
                                    rw [BitVec.toNat_add,
                                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  exact hJs (h.tmp_len.toNat - (ui_bv + 1#64).toNat)
                                    (pg', lu', ui_bv + 1#64, ()) m' (by omega)
                                    ⟨ws2', rfl, hws2'_len, by framecalc⟩
                          · ftactic =>
                              rw [← hR_ui_eq] at *
                              dsimp only [R_ui0] at *
                              have hbds_s :
                                  MinBaseBounds h mrk0 mclr0 lvl rsns ws2_u wsort_s ar trl vals :=
                                ⟨hbds.mv_lt, hbds.cv_le, hbds.alen_lt, hbds.trl_end_le, hbds.mcl_le,
                                  hbds.mrk_len, hbds.mclr_len, hbds.lvl_len, hbds.rsns_len,
                                  by rw [hws2_u_len]; exact hbds.ws2_len,
                                  by rw [hw_s_len]; exact hbds.wsort_len, hbds.ar_len, hbds.trl_len,
                                  hbds.vals_len⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine minShrink_mark_loop_wp hMm hbds_s htmp0_len htr htmp_s_len
                                    rfl hot_le (fun k hk => ⟨(hlits_s k hk).1, (hlits_s k hk).2.1⟩)
                                    hno8_0 hmin0
                                    (by rw [show minShrinkLoopHdr h conf_bv
                                          ⟨tmp_s, mrk0, mclr0, sstk0, wsort_s, ws10, 0#64, 0#64,
                                            h.search_ticks, h.res_sz⟩ =
                                          ((h.set_conflicts conf_bv).set_min_clr_len 0#64
                                            ).set_min_clr_full 0#64 from by cases h; rfl]
                                        framecalc)
                                    fun b1 m_mk hbt hbs hbw hbw1 hbtk hbr hb1_len hmin1 hno8_1 hab1
                                      hdone1 hm_mk => ?_
                                  have hnof := minShrink_take_filter_no_sent
                                    (by rw [htmp_s_len]
                                        exact le_trans hot_le (le_trans hcv htmp0_len))
                                    (fun k hk => (hlits_s k hk).2.2)
                                  have hmin1_f : MinMarkInv h.cur_vars.toNat h.cur_level.toNat
                                      h.trail_end.toNat h.arena_len.toNat b1.mcl.toNat b1.mcf vals
                                      b1.mrk b1.mclr trl lvl rsns ar
                                      (activeTmpLits b1.tmp h.tmp_len.toNat) := by
                                    dsimp only [activeTmpLits]; rw [hbt, hnof]; exact hmin1
                                  have hnd_act :
                                      ((activeTmpLits b1.tmp h.tmp_len.toNat).map
                                        (· / 2)).Nodup := by
                                    dsimp only [activeTmpLits]
                                    rw [hbt, hnof, List.map_map]
                                    exact hnd_s
                                  have hent_act : (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause (activeTmpLits b1.tmp h.tmp_len.toNat)) := by
                                    dsimp only [activeTmpLits]; rw [hbt, hnof]; exact hent_s
                                  have hinv1 : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0
                                      lvl rsns sstk0 wsort_s ar trl ws10 h.tmp_len.toNat 1 b1 :=
                                    ⟨le_refl _, hot_pos, hb1_len, by rw [hbt],
                                      fun _ _ _ => by rw [hbt],
                                      fun k hk _ => by
                                        rw [hbt] at *
                                        exact ⟨(hlits_s k hk).1, (hlits_s k hk).2.1, hdone1 k hk⟩,
                                      fun k hk1 hk2 _ => by rw [hbt]; exact hlvls_s k hk1 hk2,
                                      fun i j hi1 hij hj _ _ => by
                                        rw [hbt]; exact hsorted_s i j hi1 hij hj,
                                      fun _ k hk1 _ _ => absurd hk1 (by omega),
                                      hnd_act, hmin1_f, hent_act, hno8_1, hab1⟩
                                  refine minShrink_loop_wp (hp := hp) (conf_bv := conf_bv)
                                    (R := R) (m := m_mk) hSB hDfs hbds_s hsstk0_len htmp0_len
                                    htpos0_len hws10_len htr htp_inv rfl rfl hot_pos hot_le h0lvl_s
                                    hlits_s hlvls_s hsorted_s hinv1 (by framecalc)
                                    fun bf m_f hsh_f hm_f => ?_
                                  refine minShrink_compact_wp (rs := [i64]) (m := m_f)
                                    (k := fun keep =>
                                      let op64 (c : OpCode [i64, i64] [i64])
                                          (a b : Arg Val i64) :=
                                        Op.mk c (a, b, ())
                                      .let_ (op64 (.add i64) (.var hp) (.imm 72)) fun pm =>
                                      .load i64 (.var pm.fst) fun ld =>
                                      minShrinkClearExpr hp ld h.cur_vars
                                        (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun pmcl =>
                                         .store (t := i64) (.imm 0) (.var pmcl.fst)
                                         (.let_ (op64 (.add i64) (.var hp) (.imm 280)) fun pmcf =>
                                          .store (t := i64) (.imm 0) (.var pmcf.fst)
                                          (.let_ (op64 (.add i64) (.var hp) (.imm 192)) fun ptl =>
                                           .store (.var keep) (.var ptl.fst)
                                           (minShrinkDoubleRevExpr h.tmp_lits h.level keep
                                             (.let_ (op64 (.add i64) (.var hp) (.imm 352))
                                               fun pmr =>
                                              .load i64 (.var pmr.fst) fun mr =>
                                              .let_ (op64 (.sub i64) (.var h.tmp_len) (.var keep))
                                                fun rem =>
                                              .let_ (op64 (.add i64) (.var mr) (.var rem.fst))
                                                fun mr1 =>
                                              .let_ (op64 (.add i64) (.var hp) (.imm 352))
                                                fun pmr2 =>
                                              .store (.var mr1.fst) (.var pmr2.fst)
                                              (.let_ (op64 (.add i64) (.var hp) (.imm 344))
                                                fun pll =>
                                               .load i64 (.var pll.fst) fun ll =>
                                               .let_ (op64 (.add i64) (.var ll) (.var keep))
                                                 fun ll1 =>
                                               .let_ (op64 (.add i64) (.var hp) (.imm 344))
                                                 fun pll2 =>
                                               .store (.var ll1.fst) (.var pll2.fst)
                                                 (.ret (rs := [i64])
                                                   (Arg.var pg_bv, PUnit.unit)))))))))
                                    (P := Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
                                      array (t := i8) h.mark bf.mrk ⋆
                                      array (t := i32) h.level lvl ⋆
                                      array (t := i32) h.reason rsns ⋆
                                      array (t := i32) h.trail trl ⋆
                                      array (t := i32) h.trail_pos tpos ⋆
                                      array (t := i32) h.shrink_stk bf.sstk ⋆
                                      array (t := i32) h.work_stk2 ws2_u ⋆
                                      array (t := i32) h.wsort bf.wsort ⋆
                                      array (t := i32) h.min_clr bf.mclr ⋆
                                      array (t := i32) h.arena ar ⋆
                                      array (t := i32) h.work_stk1 bf.ws1 ⋆ R)
                                    htmp0_len hcv hmv31 rfl hot_pos hot_le h0eq_s
                                    (hlits_s 0 hot_pos).2.2 hsh_f (by framecalc)
                                    fun keep_bv tmp_c m_c hout_c hm_c => ?_
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine minShrink_clear_wp hbds.mrk_len hbds.mclr_len rfl hcv
                                        hmv31 hclear hsh_f (by framecalc)
                                        fun mrk' m_mrk hmrk'_len hmrk'_0 hm_mrk => ?_
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine minShrink_double_rev_wp
                                            (P := Eq ((minShrinkHdrUpd h keep_bv 0#64 0#64 conf_bv
                                              h.learned_lits h.min_removed bf.ticks bf.resSz).At hp)
                                              ⋆ array (t := i8) h.mark mrk' ⋆
                                              array (t := i32) h.reason rsns ⋆
                                              array (t := i32) h.trail trl ⋆
                                              array (t := i32) h.trail_pos tpos ⋆
                                              array (t := i32) h.shrink_stk bf.sstk ⋆
                                              array (t := i32) h.work_stk2 ws2_u ⋆
                                              array (t := i32) h.wsort bf.wsort ⋆
                                              array (t := i32) h.min_clr bf.mclr ⋆
                                              array (t := i32) h.arena ar ⋆
                                              array (t := i32) h.work_stk1 bf.ws1 ⋆ R)
                                            htmp0_len hbds.lvl_len hot_le hcv hmv31 hout_c
                                            (by rw [show minShrinkHdrUpd h keep_bv 0#64 0#64 conf_bv
                                                  h.learned_lits h.min_removed bf.ticks bf.resSz =
                                                  (((minShrinkLoopHdr h conf_bv bf).set_min_clr_len
                                                    0#64).set_min_clr_full 0#64).set_tmp_len
                                                    keep_bv from by cases h; rfl]
                                                framecalc)
                                            fun tmp_o m_o hout_o hm_o => ?_
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              have hlen_f :
                                                  bf.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0
                                                    ws10 :=
                                                ⟨hsh_f.len.tmp_len, hsh_f.len.mrk_len,
                                                  hsh_f.len.mclr_len, hsh_f.len.mcl_le,
                                                  hsh_f.len.sstk_len,
                                                  hsh_f.len.wsort_len.trans hw_s_len,
                                                  hsh_f.len.ws1_len⟩
                                              exact hQ pg_bv mrk' tmp_o bf.mclr bf.sstk ws2_u
                                                bf.wsort bf.ws1 keep_bv 0#64 0#64 conf_bv
                                                (h.learned_lits + keep_bv)
                                                (h.min_removed + (h.tmp_len - keep_bv)) bf.ticks
                                                bf.resSz _
                                                (minShrink_done_post hws2_u_len rfl hmrk'_len
                                                  hmrk'_0 hlen_f hout_o)
                                                (by rw [show minShrinkHdrUpd h keep_bv 0#64 0#64
                                                      conf_bv (h.learned_lits + keep_bv)
                                                      (h.min_removed + (h.tmp_len - keep_bv))
                                                      bf.ticks bf.resSz =
                                                      ((minShrinkHdrUpd h keep_bv 0#64 0#64 conf_bv
                                                        h.learned_lits h.min_removed bf.ticks
                                                        bf.resSz).set_learned_lits
                                                        (h.learned_lits + keep_bv)
                                                        ).set_min_removed
                                                        (h.min_removed + (h.tmp_len - keep_bv))
                                                    from by cases h; rfl]
                                                    framecalc)
                      · intro J hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJ (h.tmp_len.toNat - 1) (0#64, 4294967295#32, 1#64, ()) m_s
                              ⟨ws2, rfl, rfl, hm_ui0⟩
      · intro Js hJs
        have hJsw : PUnit → _ := fun () => hJs; clear hJs
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJsw () () _ ⟨h.conflicts + 1#64, by framecalc⟩
          · ftactic =>
              exact hJsw () () m ⟨h.conflicts, by cases h; framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
