/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_inner
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `kissat_sweep_schedule_inner`
(`Proofs.Sweep.kissat_sweep_schedule_inner`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private c0_subexpr_slice! siProlSlice from kissat_sweep_schedule_inner_body at [] cut
  [kNonLast at [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
   kElse at [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]]

private c0_subexpr! siNonLastSub from kissat_sweep_schedule_inner_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr_slice! siUnlinkPrevSlice from siNonLastSub at [] cut
  [kTail1 at [to_group, body 0]]

private c0_subexpr! siTailSub from siNonLastSub at [to_group, body 0]

private c0_subexpr! siElseSub from kissat_sweep_schedule_inner_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr_slice! siElseCheckSlice from siElseSub at [] cut
  [kTail2 at [to_group, entry, to_jnz, jnzT]]

private theorem si_vs_self (vs : ArrVals) :
    (vs.set .tarjan_reach vs.tarjan_reach).set .glue_used vs.glue_used = vs := by
  cases vs; rfl

private theorem siHeap_eq_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc gu : List (BitVec 32)} {R : Mem 64 → Prop} :
    (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.glue_used gu ⋆ R) =
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs
        ((vs.set .tarjan_reach trc).set .glue_used gu) ⋆ R) := by
  unfold sweepScheduleArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]

private theorem si_perm_in (H F T G R : Mem 64 → Prop) :
    (H ⋆ F ⋆ T ⋆ G ⋆ R) = (T ⋆ G ⋆ (H ⋆ F ⋆ R)) := by
  ac_rfl

private theorem si_perm_out (H F T G R : Mem 64 → Prop) :
    (T ⋆ G ⋆ (H ⋆ F ⋆ R)) = (H ⋆ F ⋆ T ⋆ G ⋆ R) := by
  ac_rfl

private theorem si_perm_gu (T G R : Mem 64 → Prop) :
    (T ⋆ G ⋆ R) = (G ⋆ (T ⋆ R)) := by
  ac_rfl

private theorem swp_not_mem_of_next_ff_ne_last {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32} (hcv : cv < 2 ^ 31)
    (hs : SweepSchedList cv gu trc nodes)
    (hnext : trc[cv + v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hlast : gu[swpGuLast]?.getD 0xFFFFFFFF#32 ≠ v) :
    v.toNat ∉ nodes := fun hmem => by
  obtain ⟨k, hk, hnk⟩ := List.getElem_of_mem hmem
  have hslot := hs.2.2.2.2.2 k hk
  rw [hnk] at hslot
  have hge : ¬ (k + 1 < nodes.length) := fun hlt => by
    have h2 := hslot.2; simp only [hlt, ↓reduceDIte] at h2
    have hlt_cv : nodes[k + 1]'hlt < cv := hs.2.1 _ (List.getElem_mem hlt)
    have hmod := congrArg BitVec.toNat (h2.symm.trans hnext)
    simp only [BitVec.toNat_ofNat] at hmod; omega
  have hgl : nodes.getLast? = some v.toNat := by
    have haux : ∀ (xs : List Nat) (h : 0 < xs.length),
        xs.getLast? = some (xs[xs.length - 1]'(by omega)) := by
      intro xs; induction xs with
      | nil => intro h; simp at h
      | cons a as ih =>
        cases as with
        | nil => intro _; rfl
        | cons b bs => intro _; exact ih (by simp)
    rw [haux nodes (by omega)]
    congr 1; rw [← hnk]; congr 1; omega
  have hl_eq : gu[swpGuLast]?.getD 0xFFFFFFFF#32 = v := by
    rw [hs.2.2.2.1, hgl]; simp
  exact hlast hl_eq

private theorem si_prol_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {v : BitVec 32} {h : FullHdr} {fl trc : List (BitVec 32)}
    (R1 : Mem 64 → Prop) {m : Mem 64}
    {kNonLast : Val i64 → Val i64 → Val i64 → Val i32 → Tup Cont [[]] → Expr Val Cont []}
    {kElse : Val i64 → Val i64 → Val i64 → Tup Cont [[]] → Expr Val Cont []}
    (hcv_fl : h.cur_vars.toNat ≤ fl.length)
    (hcv_trc : 2 * h.cur_vars.toNat ≤ trc.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.tarjan_reach trc ⋆ R1)
      m)
    (hRet : Q () m)
    (hNonLast : ∀ (Js : Cont []) (hv_lt : v.toNat < h.cur_vars.toNat),
      trc[h.cur_vars.toNat + v.toNat]'(by omega) ≠ 0xFFFFFFFF#32 →
      (∀ m', Q () m' → Js () m') →
      wp Γ Q X (kNonLast h.glue_used h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4)
        (trc[h.cur_vars.toNat + v.toNat]'(by omega)) (Js, ())) m)
    (hElse : ∀ (Js : Cont []) (hv_lt : v.toNat < h.cur_vars.toNat),
      trc[h.cur_vars.toNat + v.toNat]'(by omega) = 0xFFFFFFFF#32 →
      (∀ m', Q () m' → Js () m') →
      wp Γ Q X (kElse h.glue_used h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4) (Js, ())) m) :
    wp Γ Q X (siProlSlice hp v kNonLast kElse) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      have hv_lt : v.toNat < h.cur_vars.toNat := by
        have h1 : ¬(h.cur_vars.toNat ≤ v.toNat % 2 ^ 64) := by assumption
        have := v.isLt; omega
      have hv_trc : h.cur_vars.toNat + (v.setWidth 64).toNat < trc.length := by
        rw [Common.bv32_setWidth64_toNat]; omega
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state (fun _ : Unit => ()) (fun _ mj => Q () mj)
            (fun _ _ mj hmj => by rw [Blocks.get_here]; exact hmj)
            (fun J0 hJ0 => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hne : trc[h.cur_vars.toNat + v.toNat]'(by omega) ≠ 0xFFFFFFFF#32 := by
                      simpa only [Common.bv32_setWidth64_toNat] using (by assumption)
                    exact hNonLast J0 hv_lt hne (fun m' hm' => hJ0 () m' hm')
                · ftactic =>
                    have heq : trc[h.cur_vars.toNat + v.toNat]'(by omega) = 0xFFFFFFFF#32 := by
                      simpa only [Common.bv32_setWidth64_toNat] using (by assumption)
                    exact hElse J0 hv_lt heq (fun m' hm' => hJ0 () m' hm'))

private theorem si_unlink_prev_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pGu pTrc : BitVec 64} {cv : BitVec 64} {v next : BitVec 32}
    {trc gu : List (BitVec 32)} (Ridle : Mem 64 → Prop) {m : Mem 64}
    {kTail1 : Expr Val Cont []}
    (_hcv_lt31 : cv.toNat < 2 ^ 31)
    (hcv_trc : 2 * cv.toNat ≤ trc.length)
    (hgu_len : gu.length = 64)
    (hv_lt : v.toNat < cv.toNat)
    (hnext_lt : next.toNat < cv.toNat)
    (hprev_dom : trc[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (trc[v.toNat]?.getD 0xFFFFFFFF#32).toNat < cv.toNat)
    (hm : (array (t := i32) pTrc trc ⋆ array (t := i32) pGu gu ⋆ Ridle) m)
    (hk : ∀ trc2 gu1 m',
      trc2 = (if (trc[v.toNat]'(by omega)) = 0xFFFFFFFF#32
              then trc.set next.toNat (trc[v.toNat]'(by omega))
              else (trc.set next.toNat (trc[v.toNat]'(by omega))).set
                (cv.toNat + (trc[v.toNat]'(by omega)).toNat) next) →
      gu1 = (if (trc[v.toNat]'(by omega)) = 0xFFFFFFFF#32 then gu.set swpGuFirst next else gu) →
      (array (t := i32) pTrc trc2 ⋆ array (t := i32) pGu gu1 ⋆ Ridle) m' →
      wp Γ Q X kTail1 m') :
    wp Γ Q X (siUnlinkPrevSlice v pGu pTrc (pTrc + cv * 4) next kTail1) m := by
  let prev := trc[v.toNat]'(by omega)
  have hprev_get : prev = trc[v.toNat]?.getD 0xFFFFFFFF#32 := by
    dsimp only [prev]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hv_inb : (v.setWidth 64).toNat < trc.length := by
    rw [Common.bv32_setWidth64_toNat]; omega
  have hnext_inb : (next.setWidth 64).toNat < trc.length := by
    rw [Common.bv32_setWidth64_toNat]; omega
  let trc1 := trc.set next.toNat prev
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_mid trc1' htrc1' _ hm_mid
      have htrc1_eq : trc1' = trc1 := by rw [htrc1']
      rw [htrc1_eq] at hm_mid
      refine wp_join_state (fun _ : List (BitVec 32) × List (BitVec 32) => ())
        (fun st mj =>
          st.1 = (if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv.toNat + prev.toNat) next) ∧
          st.2 = (if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst next else gu) ∧
          (array (t := i32) pTrc st.1 ⋆ array (t := i32) pGu st.2 ⋆ Ridle) mj)
        (fun _ ⟨trc2, gu1⟩ mj ⟨htrc2, hgu1, hmj⟩ => by
          rw [Blocks.get_here]
          exact hk trc2 gu1 mj htrc2 hgu1 hmj)
        (fun J1 hJ1 => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m_end gu1' hgu1' _ hm_end
                have hpf : prev = 0xFFFFFFFF#32 := by
                  dsimp only [prev]; simpa only [Common.bv32_setWidth64_toNat] using (by assumption)
                refine hJ1 (trc1, gu1') m_end ⟨by simp [hpf], ?_, sep_cast hm_end (by ac_rfl)⟩
                simp only [hpf, ↓reduceIte]; rw [hgu1']; rfl
            · ftactic =>
                have hpne : prev ≠ 0xFFFFFFFF#32 := by
                  dsimp only [prev]; simpa only [Common.bv32_setWidth64_toNat] using (by assumption)
                have hp_lt : prev.toNat < cv.toNat := by
                  rcases hprev_dom with hff | hlt
                  · exact absurd (hprev_get.trans hff) hpne
                  · rwa [hprev_get]
                have hp_inb : cv.toNat + (prev.setWidth 64).toNat < trc1.length := by
                  dsimp only [trc1]; rw [List.length_set, Common.bv32_setWidth64_toNat]; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_end trc2' htrc2' _ hm_end
                    refine hJ1 (trc2', gu) m_end
                      ⟨?_, by simp [hpne], sep_cast hm_end (by ac_rfl)⟩
                    simp only [hpne, ↓reduceIte]
                    rw [htrc2'])

private theorem si_append_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pGu pTrc : BitVec 64} {cv : BitVec 64} {v : BitVec 32}
    {trc gu : List (BitVec 32)} (Ridle : Mem 64 → Prop) {m : Mem 64} {Js : Cont []}
    (_hcv_lt31 : cv.toNat < 2 ^ 31)
    (hcv_trc : 2 * cv.toNat ≤ trc.length)
    (hgu_len : gu.length = 64)
    (hv_lt : v.toNat < cv.toNat)
    (hlast_dom : gu[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (gu[swpGuLast]?.getD 0xFFFFFFFF#32).toNat < cv.toNat)
    (hm : (array (t := i32) pTrc trc ⋆ array (t := i32) pGu gu ⋆ Ridle) m)
    (hDone : ∀ trcF guF m',
      trcF = ((if (gu[swpGuLast]'(by unfold swpGuLast; omega)) = 0xFFFFFFFF#32 then trc
               else trc.set (cv.toNat + (gu[swpGuLast]'(by unfold swpGuLast; omega)).toNat) v).set
              v.toNat (gu[swpGuLast]'(by unfold swpGuLast; omega))).set
              (cv.toNat + v.toNat) 0xFFFFFFFF#32 →
      guF = (if (gu[swpGuLast]'(by unfold swpGuLast; omega)) = 0xFFFFFFFF#32
             then gu.set swpGuFirst v else gu).set swpGuLast v →
      (array (t := i32) pTrc trcF ⋆ array (t := i32) pGu guF ⋆ Ridle) m' →
      Js () m') :
    wp Γ Q X (siTailSub v pGu pTrc (pTrc + cv * 4) (Js, ())) m := by
  let last := gu[7]'(by omega)
  have hlast_get : last = gu[swpGuLast]?.getD 0xFFFFFFFF#32 := by
    dsimp only [last]; unfold swpGuLast; rw [List.getElem?_eq_getElem (by omega)]; rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun _ : List (BitVec 32) × List (BitVec 32) => ())
        (fun st mj =>
          st.1 = (if last = 0xFFFFFFFF#32 then trc else trc.set (cv.toNat + last.toNat) v) ∧
          st.2 = (if last = 0xFFFFFFFF#32 then gu.set swpGuFirst v else gu) ∧
          (array (t := i32) pTrc st.1 ⋆ array (t := i32) pGu st.2 ⋆ Ridle) mj)
        (fun _ ⟨trcA, guA⟩ mj ⟨htrcA, hguA, hmj⟩ => by
          rw [Blocks.get_here]
          dsimp only at htrcA hguA hmj
          have htrcA_len : trcA.length = trc.length := by rw [htrcA]; split <;> simp
          have hguA_len : guA.length = 64 := by rw [hguA]; split <;> simp [hgu_len]
          have hv1 : (v.setWidth 64).toNat < trcA.length := by
            rw [Common.bv32_setWidth64_toNat, htrcA_len]; omega
          have hv2 : cv.toNat + (v.setWidth 64).toNat < trcA.length := by
            rw [Common.bv32_setWidth64_toNat, htrcA_len]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ trcB htrcB _ _ _ trcC htrcC _ _ m_end guB hguB _ hm_end
              refine hDone trcC guB m_end ?_ ?_ (sep_cast hm_end (by ac_rfl))
              · rw [htrcC, htrcB, htrcA]; rfl
              · rw [hguB, hguA]; rfl)
        (fun J2 hJ2 => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m_end guA' hguA' _ hm_end
                have hlf : last = 0xFFFFFFFF#32 := by assumption
                refine hJ2 (trc, guA') m_end ⟨by simp [hlf], ?_, sep_cast hm_end (by ac_rfl)⟩
                simp only [hlf, ↓reduceIte]; rw [hguA']; rfl
            · ftactic =>
                have hlne : last ≠ 0xFFFFFFFF#32 := by assumption
                have hlast_cv : last.toNat < cv.toNat := by
                  rcases hlast_dom with hff | hlt
                  · exact absurd (hlast_get.trans hff) hlne
                  · rwa [hlast_get]
                have hl_inb : cv.toNat + (last.setWidth 64).toNat < trc.length := by
                  rw [Common.bv32_setWidth64_toNat]; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_end trcA' htrcA' _ hm_end
                    refine hJ2 (trcA', gu) m_end ⟨?_, by simp [hlne], sep_cast hm_end (by ac_rfl)⟩
                    simp only [hlne, ↓reduceIte]
                    rw [htrcA'])

private theorem si_else_check_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pGu : BitVec 64} {v : BitVec 32} {gu : List (BitVec 32)}
    (Ridle : Mem 64 → Prop) {m : Mem 64} {Js : Cont []}
    {kTail2 : Tup Cont [[]] → Expr Val Cont []}
    (hgu_len : gu.length = 64)
    (hm : (array (t := i32) pGu gu ⋆ Ridle) m)
    (hEq : Js () m)
    (hNe : ∀ Js' : Cont [],
      gu[swpGuLast]'(by unfold swpGuLast; omega) ≠ v →
      (∀ m', Js () m' → Js' () m') →
      wp Γ Q X (kTail2 (Js', ())) m) :
    wp Γ Q X (siElseCheckSlice v pGu (Js, ()) kTail2) m := by
  refine wp_join_state (fun _ : Unit => ()) (fun _ mj => Js () mj)
    (fun _ _ mj hmj => by rw [Blocks.get_here]; exact hmj)
    (fun J1 hJ1 => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hNe J1 (by assumption) (fun m' hm' => hJ1 () m' hm')
        · ftactic => exact hJ1 () m hEq)

/-- FrameCalc WP soundness proof for `kissat_sweep_schedule_inner`. -/
public theorem kissat_sweep_schedule_inner_wp (Γ : Env) :
    ∀ args m Q X, sweepScheduleInnerSpec args m Q X →
      Func.wp Γ kissat_sweep_schedule_inner_body args m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlens, ⟨nodes, hs⟩, hm, hQ⟩
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlens .flags (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    hlens .tarjan_reach (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlens .glue_used (by decide)
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hmv_lt; omega
  have hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆ R) m := by
    have heq := siHeap_eq_arrSet (hp := hp) (h := h) (vs := vs)
      (trc := vs.tarjan_reach) (gu := vs.glue_used) (R := R)
    rw [si_vs_self vs] at heq; exact heq ▸ hm
  have hRet0 : Q () m :=
    hQ vs.tarjan_reach vs.glue_used m htrc_len hgu_len (fun _ _ _ _ => rfl) ⟨nodes, hs⟩ hm
  clear hm
  let Ridle := Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ R
  have hm_tg : (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆ Ridle) m :=
    sep_cast hm0 (si_perm_in _ _ _ _ _)
  refine func_wp_eq (siProlSlice_eq hp v) ?_
  refine si_prol_wp (array (t := i32) h.glue_used vs.glue_used ⋆ R)
    (by rw [hfl_len]; exact hcv_le) (by rw [htrc_len]; omega)
    (sep_cast hm0 (by simp only [sep_assoc])) hRet0 ?_ ?_
  · intro Js hv_lt hnext_ne hJs
    let next := vs.tarjan_reach[h.cur_vars.toNat + v.toNat]'(by omega)
    have hnext_get : next =
        vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 := by
      dsimp only [next]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hnext_ne' :
        vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
      hnext_get ▸ hnext_ne
    obtain ⟨hnext_lt, hprev_dom, -, hs_u, -⟩ :=
      sweepSchedList_unlink_nonLast hcv_lt31 hgu_len (by omega) hs hv_lt hnext_ne'
    change wp Γ Q X
      (siNonLastSub v h.glue_used h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4) next (Js, ())) m
    rw [siUnlinkPrevSlice_eq v h.glue_used h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4) next
      (Js, ())]
    refine si_unlink_prev_wp Ridle hcv_lt31 (by rw [htrc_len]; omega) hgu_len hv_lt
      (by change next.toNat < h.cur_vars.toNat; rw [hnext_get]; exact hnext_lt) hprev_dom hm_tg ?_
    intro trc2 gu1 m1 htrc2 hgu1 hm1
    have hprev_get : vs.tarjan_reach[v.toNat]'(by omega) =
        vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have htrc2_len : trc2.length = 2 * h.max_vars.toNat := by
      rw [htrc2]; split <;> simp [htrc_len]
    have hgu1_len : gu1.length = 64 := by rw [hgu1]; split <;> simp [hgu_len]
    have hgu1_eq : gu1 =
        (if vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
         then vs.glue_used.set swpGuFirst
           (vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32)
         else vs.glue_used) := by
      rw [hgu1, ← hprev_get, ← hnext_get]
    have hlast_dom1 : gu1[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (gu1[swpGuLast]?.getD 0xFFFFFFFF#32).toNat < h.cur_vars.toNat := by
      rcases sweepSchedList_last_lt hcv_lt31 (hgu1_eq ▸ hs_u) with ⟨hff, _⟩ | ⟨_, a, _, ha, hla⟩
      · exact Or.inl hff
      · refine Or.inr ?_
        rw [hla, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha
    refine si_append_tail_wp Ridle hcv_lt31 (by rw [htrc2_len]; omega) hgu1_len hv_lt hlast_dom1
      hm1 ?_
    intro trc4 gu3 m_end htrc4 hgu3 hm_end
    have hmv := sweepSchedList_move_to_end hcv_lt31 hgu_len (by omega) hs hv_lt hnext_ne'
    have hgu_other : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast →
        gu3[i]? = vs.glue_used[i]? := fun i _ h1 h2 => by
      rw [hgu3, List.getElem?_set_ne (Ne.symm h2)]
      have hgu1_o : gu1[i]? = vs.glue_used[i]? := by
        rw [hgu1]; split
        · rw [List.getElem?_set_ne (Ne.symm h1)]
        · rfl
      split
      · rw [List.getElem?_set_ne (Ne.symm h1)]; exact hgu1_o
      · exact hgu1_o
    have hlast1_get : gu1[swpGuLast]'(by unfold swpGuLast; omega) =
        gu1[swpGuLast]?.getD 0xFFFFFFFF#32 := by
      rw [List.getElem?_eq_getElem (by unfold swpGuLast; omega)]; rfl
    refine hJs m_end (hQ trc4 gu3 m_end
      (by rw [htrc4]; simp only [List.length_set]; split <;> simp [htrc2_len])
      (by rw [hgu3]; simp only [List.length_set]; split <;> simp [hgu1_len]) hgu_other
      ⟨nodes.erase v.toNat ++ [v.toNat], ?_⟩
      (siHeap_eq_arrSet (vs := vs) ▸ sep_cast hm_end (si_perm_out _ _ _ _ _)))
    rw [htrc4, hgu3, hlast1_get, htrc2, hgu1_eq, hprev_get, hnext_get]
    exact hmv
  · intro Js hv_lt hnext_ff hJs
    change wp Γ Q X
      (siElseSub v h.glue_used h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4) (Js, ())) m
    rw [siElseCheckSlice_eq v h.glue_used h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4)
      (Js, ())]
    refine si_else_check_wp (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ Ridle) hgu_len
      (sep_cast hm_tg (si_perm_gu _ _ _)) (hJs m hRet0) ?_
    intro Js' hlne_v hJs'
    have hnext_get : vs.tarjan_reach[h.cur_vars.toNat + v.toNat]'(by omega) =
        vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hlast_get : vs.glue_used[swpGuLast]'(by unfold swpGuLast; omega) =
        vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 := by
      rw [List.getElem?_eq_getElem (by unfold swpGuLast; omega)]; rfl
    have hnm : v.toNat ∉ nodes :=
      swp_not_mem_of_next_ff_ne_last hcv_lt31 hs
        (hnext_get.symm.trans hnext_ff) (hlast_get ▸ hlne_v)
    have hlast_dom0 : vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32).toNat < h.cur_vars.toNat := by
      rcases sweepSchedList_last_lt hcv_lt31 hs with ⟨hff, _⟩ | ⟨_, a, _, ha, hla⟩
      · exact Or.inl hff
      · refine Or.inr ?_
        rw [hla, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha
    refine si_append_tail_wp Ridle hcv_lt31 (by rw [htrc_len]; omega) hgu_len hv_lt hlast_dom0
      hm_tg ?_
    intro trc2 gu2 m_end htrc2 hgu2 hm_end
    have happ := sweepSchedList_append_new hcv_lt31 hgu_len (by omega) hs hv_lt hnm
    have hgu_other : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast →
        gu2[i]? = vs.glue_used[i]? := fun i _ h1 h2 => by
      rw [hgu2, List.getElem?_set_ne (Ne.symm h2)]
      split
      · rw [List.getElem?_set_ne (Ne.symm h1)]
      · rfl
    refine hJs' m_end (hJs m_end (hQ trc2 gu2 m_end
      (by rw [htrc2]; simp only [List.length_set]; split <;> simp [htrc_len])
      (by rw [hgu2]; simp only [List.length_set]; split <;> simp [hgu_len]) hgu_other
      ⟨nodes ++ [v.toNat], ?_⟩
      (siHeap_eq_arrSet (vs := vs) ▸ sep_cast hm_end (si_perm_out _ _ _ _ _))))
    rw [htrc2, hgu2, hlast_get]
    exact happ

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
