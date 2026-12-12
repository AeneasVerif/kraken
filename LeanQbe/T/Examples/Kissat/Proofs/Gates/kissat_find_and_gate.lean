/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# FrameCalc WP Soundness Proof for `kissat_find_and_gate`
(`Proofs.Gates.kissat_find_and_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open LeanQbe.T.FC.Ext hiding bv32_xor1_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Common

c0_arr_set_lens!

private theorem bveGateM8Arrs_nodup : bveGateM8Arrs.Nodup := by decide

private abbrev gateLens (h : FullHdr) :=
  arrSetLens h bveGateM8Arrs bveGateM8Arrs_nodup

private def AndHdrBox (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ R

private def GMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Ws.At (gateLens h).toStateLens vs ⋆ AndHdrBox hp h R) m

private theorem gatesBveHdrRel_fields {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.arena_cap = h.arena_cap ∧ h'.scratch_cap = h.scratch_cap ∧
    h'.wlen = h.wlen ∧ h'.arena = h.arena ∧ h'.values = h.values ∧
    h'.lit_mark = h.lit_mark ∧ h'.scratch_buf = h.scratch_buf := by
  rcases hr with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lm_set0_preserve {lm : List (BitVec 8)} {idx : Nat} {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → P y) :
    ∀ y < (lm.set idx 0#8).length, (lm.set idx 0#8)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz
  rw [List.length_set] at hy
  by_cases heq : y = idx
  · subst heq; flist at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hnz; exact hprev y hy hnz

private theorem gateEntry_bin_lt {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hent : GateEntryOk ar nv w) (hbin : (w &&& 0x80000000#32) ≠ 0#32) :
    (w &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
  unfold GateEntryOk at hent; rwa [ite_eq_left hbin] at hent

private theorem scrFrame_win_elim {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4133 4134) (h12 : ScrFrame scr1 scr2 4002 4132) :
    scr2.length = scr0.length ∧
    ∀ i < scr0.length, (i < 4002 ∨ (4132 ≤ i ∧ i ≠ 4133)) → scr2[i]? = scr0[i]? := by
  refine ⟨h12.1.trans h01.1, fun i hi hor => ?_⟩
  exact (h12.2 i (h01.1 ▸ hi) (by omega)).trans (h01.2 i hi (by omega))

private theorem scrFrame_4133_trans {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4133 4134) (hlen2 : scr2.length = scr1.length)
    (h12 : ∀ k < scr1.length, k ≠ 4133 → scr2[k]? = scr1[k]?) :
    ScrFrame scr0 scr2 4133 4134 :=
  ⟨hlen2.trans h01.1, fun k hk hor =>
    (h12 k (h01.1 ▸ hk) (by omega)).trans (h01.2 k hk hor)⟩

private c0_subexpr_slice! andPrologueSub from kissat_find_and_gate_body at []
  cut [cont at [to_group 5]]
private c0_subexpr! andRest5 from kissat_find_and_gate_body at [to_group 5]
private c0_subexpr_slice! andMarkOppSub from andRest5 at []
  cut [after at [body 0, to_jnz, jnzF]]
private c0_subexpr! andClearOppSub from andRest5 at
  [body 0, to_jnz, jnzF, to_jnz, jnzT, to_group]
private c0_subexpr_slice! andSearchSub from andRest5 at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group]
  cut [raw after at [body 0]]
private c0_subexpr! andSearchCandSub from andRest5 at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, body 0, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]
private c0_subexpr_slice! andClauseLoopSub from andRest5 at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, body 0, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group]
  cut [raw kDone at [body 0]]
private c0_subexpr_slice! andUnmarkClauseSub from andRest5 at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]
  cut [after at [body 0, to_jnz, jnzF]]
private c0_subexpr! andFinishOppSub from andRest5 at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group,
   body 0, to_jnz, jnzF, to_group]

private theorem gmem_to_spec {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : GMem hp h vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h bveGateM8Arrs vs ⋆ R) m := by
  unfold GMem AndHdrBox at hm; rw [wsAt_eq_arrSet] at hm; framecalc using hm

private theorem gmem_with_scr_lm {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hm : GMem hp h (vs.set .lit_mark lm1) R m)
    (k : ∀ R_sub : Mem 64 → Prop,
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i8) h.lit_mark lm1 ⋆ R_sub) m →
      (∀ lm' m',
        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          array (t := i8) h.lit_mark lm' ⋆ R_sub) m' →
        GMem hp h (vs.set .lit_mark lm') R m') →
      (∀ scr' lm' m',
        (array (t := i32) h.scratch_buf scr' ⋆
          array (t := i8) h.lit_mark lm' ⋆ R_sub) m' →
        GMem hp h ((vs.set .lit_mark lm').set .scratch_buf scr') R m') →
      P) : P := by
  have hsub : ([.scratch_buf, .lit_mark] : List ArrayFieldTag) ⊆ bveGateM8Arrs := by decide
  unfold GMem at hm
  rw [wsAt_eq_arrSet, ArrSet.carve [.scratch_buf, .lit_mark] hsub bveGateM8Arrs_nodup (by decide),
    show ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark])) (vs.set .lit_mark lm1) =
      ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark])) vs by arr_congr] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  refine k (ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark])) vs ⋆ AndHdrBox hp h R)
    (by framecalc using hm)
    (fun lm' m' hm' => by
      unfold GMem
      rw [wsAt_eq_arrSet,
        ArrSet.carve [.scratch_buf, .lit_mark] hsub bveGateM8Arrs_nodup (by decide),
        show ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark]))
          (vs.set .lit_mark lm') =
          ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark])) vs by arr_congr]
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
      framecalc using hm')
    (fun scr' lm' m' hm' => by
      unfold GMem
      rw [wsAt_eq_arrSet,
        ArrSet.carve [.scratch_buf, .lit_mark] hsub bveGateM8Arrs_nodup (by decide),
        show ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark]))
          ((vs.set .lit_mark lm').set .scratch_buf scr') =
          ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .lit_mark])) vs by arr_congr]
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
      framecalc using hm')

private theorem gmem_with_ar_vals_lm {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hm : GMem hp h (vs.set .lit_mark lm1) R m)
    (k : ∀ R_sub : Mem 64 → Prop,
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i8) h.lit_mark lm1 ⋆ R_sub) m →
      (∀ lm' m',
        (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i8) h.lit_mark lm' ⋆ R_sub) m' →
        GMem hp h (vs.set .lit_mark lm') R m') →
      P) : P := by
  have hsub : ([.arena, .values, .lit_mark] : List ArrayFieldTag) ⊆ bveGateM8Arrs := by decide
  unfold GMem at hm
  rw [wsAt_eq_arrSet,
    ArrSet.carve [.arena, .values, .lit_mark] hsub bveGateM8Arrs_nodup (by decide),
    show ArrSet h (bveGateM8Arrs.filter (· ∉ [.arena, .values, .lit_mark]))
      (vs.set .lit_mark lm1) =
      ArrSet h (bveGateM8Arrs.filter (· ∉ [.arena, .values, .lit_mark])) vs by arr_congr] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  refine k
    (ArrSet h (bveGateM8Arrs.filter (· ∉ [.arena, .values, .lit_mark])) vs ⋆ AndHdrBox hp h R)
    (by framecalc using hm) fun lm' m' hm' => ?_
  unfold GMem
  rw [wsAt_eq_arrSet,
    ArrSet.carve [.arena, .values, .lit_mark] hsub bveGateM8Arrs_nodup (by decide),
    show ArrSet h (bveGateM8Arrs.filter (· ∉ [.arena, .values, .lit_mark]))
      (vs.set .lit_mark lm') =
      ArrSet h (bveGateM8Arrs.filter (· ∉ [.arena, .values, .lit_mark])) vs by arr_congr]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  framecalc using hm'

private theorem gmem_with_scr_vals_lm {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hm : GMem hp h vs R m)
    (k : ∀ R_sub : Mem 64 → Prop,
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R_sub) m →
      (∀ lm' m',
        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i8) h.lit_mark lm' ⋆ R_sub) m' →
        GMem hp h (vs.set .lit_mark lm') R m') →
      P) : P := by
  have hsub : ([.scratch_buf, .values, .lit_mark] : List ArrayFieldTag) ⊆ bveGateM8Arrs := by decide
  unfold GMem at hm
  rw [wsAt_eq_arrSet,
    ArrSet.carve [.scratch_buf, .values, .lit_mark] hsub bveGateM8Arrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  refine k
    (ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .values, .lit_mark])) vs ⋆
      AndHdrBox hp h R)
    (by framecalc using hm) fun lm' m' hm' => ?_
  unfold GMem
  rw [wsAt_eq_arrSet,
    ArrSet.carve [.scratch_buf, .values, .lit_mark] hsub bveGateM8Arrs_nodup (by decide),
    show ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .values, .lit_mark]))
      (vs.set .lit_mark lm') =
      ArrSet h (bveGateM8Arrs.filter (· ∉ [.scratch_buf, .values, .lit_mark])) vs by arr_congr]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  framecalc using hm'

private theorem and_clear_opp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {scrPtr lmPtr : BitVec 64} {scr : List (BitVec 32)} {lm1 : List (BitVec 8)} {nv : Nat}
    {R_sub : Mem 64 → Prop} {oppOff oppN : BitVec 32} {m1 : Mem 64}
    (hlm : 2 * nv ≤ lm1.length) (hscr16 : 16384 ≤ scr.length)
    (hoo : oppOff.toNat + oppN.toNat ≤ 4002) (_hon : oppN.toNat ≤ 2001)
    (hn_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (scr[oppOff.toNat + j]?.getD 0#32))
    (hmk1 : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (array (t := i32) scrPtr scr ⋆ array (t := i8) lmPtr lm1 ⋆ R_sub) m1)
    (hQ : ∀ (lm2 : List (BitVec 8)) (m2 : Mem 64),
      lm2.length = lm1.length → LitMarkClear lm2 →
      (array (t := i32) scrPtr scr ⋆ array (t := i8) lmPtr lm2 ⋆ R_sub) m2 → Q (false, ()) m2) :
    wp Γ Q X (andClearOppSub oppN oppOff scrPtr lmPtr) m1 := by
  unfold andClearOppSub
  floop_inv
    (inv := fun (jc, _) m2 => ∃ (lm2 : List (BitVec 8)),
      lm2.length = lm1.length ∧ jc.toNat ≤ oppN.toNat ∧
      (∀ x < lm1.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, jc.toNat ≤ u ∧ u < oppN.toNat ∧
          let w := scr[oppOff.toNat + u]?.getD 0#32
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (array (t := i32) scrPtr scr ⋆ array (t := i8) lmPtr lm2 ⋆ R_sub) m2)
    (μ := fun (jc, _) => oppN.toNat - jc.toNat)
  · fjump
    exact ⟨lm1, rfl, Nat.zero_le _, fun x hx hnz => by
      obtain ⟨u, hu, hw⟩ := hmk1 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hw⟩, hm1⟩
  · rename_i L2 m2 hRec2 lm2 hlm2 hjc_le hrem2 hm2
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hjc_lt : jc.toNat < oppN.toNat := hc
          have hoj_sc : (BitVec.setWidth 64 (oppOff + jc)).toNat < scr.length := by c0_grind
          have hoj_idx : oppOff.toNat + jc.toNat < scr.length := by omega
          let wc := scr[oppOff.toNat + jc.toNat]'hoj_idx
          have hwc_get : scr[oppOff.toNat + jc.toNat]?.getD 0#32 = wc := by flist; rfl
          have hjc1 : (jc + 1).toNat = jc.toNat + 1 := by c0_grind
          sym => fsteps_nogrp; ftactic =>
          fjoin0! (fun m2' => ∃ (lm2' : List (BitVec 8)),
            lm2'.length = lm1.length ∧
            (∀ x < lm1.length, lm2'[x]?.getD 0#8 ≠ 0#8 →
              ∃ u, jc.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                let w := scr[oppOff.toNat + u]?.getD 0#32
                (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
            (array (t := i32) scrPtr scr ⋆ array (t := i8) lmPtr lm2' ⋆ R_sub) m2')
          · rename_i m2' lm2' hlm2' hrem2' hm2'
            sym =>
              fsteps_nogrp
              · ftactic => rw [hjc1]; omega
              · ftactic =>
                  exact ⟨lm2', hlm2', by rw [hjc1]; omega, by simpa only [hjc1] using hrem2', hm2'⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hwc_bin : (wc &&& 0x80000000#32) ≠ 0#32 := by dsimp only [wc]; c0_grind
                  have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                    have h1 := hn_ok jc.toNat hjc_lt; rw [hwc_get] at h1; exact h1 hwc_bin
                  have hot_lm : ((wc &&& 0x7FFFFFFF#32).setWidth 64).toNat < lm2.length := by
                    rw [hlm2]; c0_grind
                  have hot_lm' :
                      ((scr[oppOff.toNat + jc.toNat] &&& 2147483647).setWidth 64).toNat <
                        lm2.length := hot_lm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m_st pk_st hpk_st _ hm_st
                        have hmod : wc.toNat % 2 ^ 31 = (wc &&& 0x7FFFFFFF#32).toNat := by c0_grind
                        have hpk_eq : pk_st = lm2.set (wc &&& 0x7FFFFFFF#32).toNat 0#8 := by
                          simpa only [wc, hmod] using hpk_st
                        have hlen_st : pk_st.length = lm1.length := by
                          rw [hpk_eq, List.length_set, hlm2]
                        refine ⟨pk_st, hlen_st, ?_, by
                          simpa only [Std.ExtHashMap.sep_assoc] using hm_st⟩
                        rw [hpk_eq, ← bv32_setWidth64_toNat (wc &&& 0x7FFFFFFF#32)]
                        have hclr := lm_clear_step hot_lm (P := fun y =>
                          ∃ u, jc.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                            let w := scr[oppOff.toNat + u]?.getD 0#32
                            (w &&& 0x80000000#32) ≠ 0#32 ∧ y = (w &&& 0x7FFFFFFF#32).toNat)
                          (fun y hy hnz => by
                            obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y (hlm2 ▸ hy) hnz
                            rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                            · left; rw [bv32_setWidth64_toNat, hyeq, hwc_get]
                            · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩)
                        intro y hy; exact hclr y (by rw [List.length_set, hlm2]; exact hy)
              · ftactic =>
                  have hwc_nb : (wc &&& 0x80000000#32) = 0#32 := by dsimp only [wc]; c0_grind
                  refine ⟨lm2, hlm2, fun y hy hnz => ?_, hm2⟩
                  obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y hy hnz
                  rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                  · rw [hwc_get] at hwu; exact absurd hwc_nb hwu
                  · exact ⟨u, by omega, hu2, hwu, hyeq⟩
      · ftactic =>
          have hclr2 : LitMarkClear lm2 := fun x hx =>
            Classical.byContradiction fun hnz => by
              obtain ⟨u, hu1, hu2, _⟩ := hrem2 x (hlm2 ▸ hx) hnz; omega
          exact hQ lm2 m2 hlm2 hclr2 hm2

private theorem and_unmark_clause_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {arPtr lmPtr valsPtr : BitVec 64} {ar scr : List (BitVec 32)} {vals lm1 : List (BitVec 8)}
    {nv : Nat} {R_sub : Mem 64 → Prop} {oppOff oppN cr lit sz : BitVec 32} {m1 : Mem 64}
    {after : Expr Val Cont [.bool]}
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm1.length)
    (hcr_ok : GateClauseOk ar nv cr.toNat)
    (hsz : sz.toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat)
    (hmk1 : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i8) lmPtr lm1 ⋆ R_sub) m1)
    (hAfter : ∀ (lm2 : List (BitVec 8)) (m2 : Mem 64),
      lm2.length = lm1.length →
      (∀ x < lm1.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) →
      (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i8) lmPtr lm2 ⋆ R_sub) m2 → wp Γ Q X after m2) :
    wp Γ Q X (andUnmarkClauseSub lit arPtr lmPtr valsPtr cr sz after) m1 := by
  have hcr_bd : cr.toNat + 3 + sz.toNat ≤ ar.length := by rw [hsz]; exact hcr_ok.1
  have hcr_lt : ∀ t < sz.toNat, (ar[cr.toNat + 3 + t]?.getD 0#32).toNat < 2 * nv := by
    intro t ht; rw [hsz] at ht; exact hcr_ok.2 t ht
  unfold andUnmarkClauseSub
  floop_inv
    (inv := fun (k, _) m2 => ∃ (lm2 : List (BitVec 8)),
      lm2.length = lm1.length ∧ k.toNat ≤ sz.toNat ∧
      (∀ x < lm1.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i8) lmPtr lm2 ⋆ R_sub) m2)
    (μ := fun (k, _) => sz.toNat - k.toNat)
  · fjump; exact ⟨lm1, rfl, Nat.zero_le _, hmk1, hm1⟩
  · rename_i L m2 hRec lm2 hlm2 hk_le hmk2 hm2
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := hc
          have hwk_ar : (cr.setWidth 64 + 3 + k.setWidth 64).toNat < ar.length := by c0_grind
          have hwk_idx : cr.toNat + 3 + k.toNat < ar.length := by omega
          let lu := ar[cr.toNat + 3 + k.toNat]'hwk_idx
          have hlu_norm : ar[cr.toNat + k.toNat + 3]'(by omega) = lu := by
            dsimp only [lu]; congr 1; omega
          have hlu_lt : lu.toNat < 2 * nv := by
            have := hcr_lt k.toNat hk_lt; flist at this; exact this
          have hlu_vals : ((ar[cr.toNat + k.toNat + 3]'(by omega)).setWidth 64).toNat <
              vals.length := by rw [hlu_norm]; c0_grind
          have hxor_lm :
              (ar[cr.toNat + k.toNat + 3]'(by omega)).toNat ^^^ 1 < lm2.length := by
            rw [hlu_norm, hlm2]; have := Common.nat_xor1_lt hlu_lt; omega
          have hk1 : (k + 1).toNat = k.toNat + 1 := by c0_grind
          sym => fsteps_nogrp; ftactic =>
          fjoin0! (fun m2' => ∃ (lm2' : List (BitVec 8)),
            lm2'.length = lm1.length ∧
            (∀ x < lm1.length, lm2'[x]?.getD 0#8 ≠ 0#8 →
              ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32
                (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
            (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
              array (t := i8) lmPtr lm2' ⋆ R_sub) m2')
          · rename_i m2' lm2' hlm2' hmk2' hm2'
            sym =>
              fsteps_nogrp
              · ftactic => rw [hk1]; omega
              · ftactic => exact ⟨lm2', hlm2', by rw [hk1]; omega, hmk2', hm2'⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_st pk_st hpk_st _ hm_st
                  have hlen_st : pk_st.length = lm1.length := by
                    rw [hpk_st, List.length_set, hlm2]
                  have hmk_st : ∀ x < lm1.length, pk_st[x]?.getD 0#8 ≠ 0#8 →
                      ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32
                        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat := by
                    rw [hpk_st]
                    intro x hx
                    exact lm_set0_preserve (fun y hy => hmk2 y (hlm2 ▸ hy))
                      x (by rw [List.length_set, hlm2]; exact hx)
                  exact ⟨pk_st, hlen_st, hmk_st, by
                    simpa only [Std.ExtHashMap.sep_assoc] using hm_st⟩
              · ftactic => exact ⟨lm2, hlm2, hmk2, hm2⟩
              · ftactic => exact ⟨lm2, hlm2, hmk2, hm2⟩
      · ftactic => exact hAfter lm2 m2 hlm2 hmk2 hm2

private theorem and_finish_opp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {scrPtr lmPtr : BitVec 64} {scr0 : List (BitVec 32)} {lm2 : List (BitVec 8)} {nv : Nat}
    {R_sub : Mem 64 → Prop} {oppOff oppN litMask oppMask foundI : BitVec 32} {m2 : Mem 64}
    (hlm : 2 * nv ≤ lm2.length) (hscr16 : 16384 ≤ scr0.length)
    (hoo : oppOff.toNat + oppN.toNat ≤ 4002) (hon : oppN.toNat ≤ 2001)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hfi_lt : foundI.toNat < 2001)
    (ho_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (scr0[oppOff.toNat + j]?.getD 0#32))
    (hmk2 : ∀ x < lm2.length, lm2[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < oppN.toNat, let w := scr0[oppOff.toNat + u]?.getD 0#32
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm2 : (array (t := i32) scrPtr scr0 ⋆ array (t := i8) lmPtr lm2 ⋆ R_sub) m2)
    (hQ : ∀ (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm2.length → LitMarkClear lm' → ScrFrame scr0 scr' 4002 4132 →
      (array (t := i32) scrPtr scr' ⋆ array (t := i8) lmPtr lm' ⋆ R_sub) m' → Q (true, ()) m') :
    wp Γ Q X (andFinishOppSub oppN oppOff litMask oppMask scrPtr lmPtr foundI) m2 := by
  unfold andFinishOppSub
  floop_inv
    (inv := fun (jf, _) mf => ∃ (lmf : List (BitVec 8)) (scrf : List (BitVec 32)),
      lmf.length = lm2.length ∧ jf.toNat ≤ oppN.toNat ∧ ScrFrame scr0 scrf 4002 4132 ∧
      (∀ x < lm2.length, lmf[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, jf.toNat ≤ u ∧ u < oppN.toNat ∧
          let w := scr0[oppOff.toNat + u]?.getD 0#32
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (array (t := i32) scrPtr scrf ⋆ array (t := i8) lmPtr lmf ⋆ R_sub) mf)
    (μ := fun (jf, _) => oppN.toNat - jf.toNat)
  · fjump
    exact ⟨lm2, scr0, rfl, Nat.zero_le _, scrFrame_refl scr0 _ _,
      fun x hx hnz => by obtain ⟨u, hu, hw⟩ := hmk2 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hw⟩,
      hm2⟩
  · rename_i L mf hRec lmf scrf hlmf hjf_le hfrf hremf hmf
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hjf_lt : jf.toNat < oppN.toNat := hc
          have hlenf : scrf.length = scr0.length := hfrf.1
          have hoj_sc : (BitVec.setWidth 64 (oppOff + jf)).toNat < scrf.length := by c0_grind
          have hoj_idx : oppOff.toNat + jf.toNat < scrf.length := by omega
          let wf := scrf[oppOff.toNat + jf.toNat]'hoj_idx
          have hwf_eq : scr0[oppOff.toNat + jf.toNat]?.getD 0#32 = wf := by
            rw [← hfrf.2 (oppOff.toNat + jf.toNat) (by omega) (Or.inl (by omega))]; flist; rfl
          have hjf1 : (jf + 1).toNat = jf.toNat + 1 := by c0_grind
          sym => fsteps_nogrp; ftactic =>
          fjoin0! (fun mf' => ∃ (lmf' : List (BitVec 8)) (scrf' : List (BitVec 32)),
            lmf'.length = lm2.length ∧ ScrFrame scr0 scrf' 4002 4132 ∧
            (∀ x < lm2.length, lmf'[x]?.getD 0#8 ≠ 0#8 →
              ∃ u, jf.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                let w := scr0[oppOff.toNat + u]?.getD 0#32
                (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
            (array (t := i32) scrPtr scrf' ⋆ array (t := i8) lmPtr lmf' ⋆ R_sub) mf')
          · rename_i mf' lmf' scrf' hlmf' hfrf' hremf' hmf'
            sym =>
              fsteps_nogrp
              · ftactic => rw [hjf1]; omega
              · ftactic =>
                  exact ⟨lmf', scrf', hlmf', by rw [hjf1]; omega, hfrf',
                    by simpa only [hjf1] using hremf', hmf'⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hwf_bin : (wf &&& 0x80000000#32) ≠ 0#32 := by dsimp only [wf]; c0_grind
                  have hot_lt : (wf &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                    have h1 := ho_ok jf.toNat hjf_lt; rw [hwf_eq] at h1; exact h1 hwf_bin
                  have hot_lm : ((wf &&& 0x7FFFFFFF#32).setWidth 64).toNat < lmf.length := by
                    rw [hlmf]; c0_grind
                  have hot_lm' :
                      ((scrf[oppOff.toNat + jf.toNat] &&& 2147483647).setWidth 64).toNat <
                        lmf.length := hot_lm
                  have hmf_bd := m8_mask_idx_lo oppMask jf hom_k (by omega)
                  have hmf_sc :
                      ((oppMask + (jf >>> (5 : BitVec 32))).setWidth 64).toNat < scrf.length := by
                    change ((oppMask + (jf >>> (5 : Nat))).setWidth 64).toNat < scrf.length
                    have := hmf_bd.2.2; c0_grind
                  sym => fsteps_nogrp; ftactic =>
                  fjoin0! (fun mf' => ∃ (lmf' : List (BitVec 8)) (scrf' : List (BitVec 32)),
                    lmf'.length = lm2.length ∧ ScrFrame scr0 scrf' 4002 4132 ∧
                    (∀ x < lm2.length, lmf'[x]?.getD 0#8 ≠ 0#8 →
                      ∃ u, jf.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                        let w := scr0[oppOff.toNat + u]?.getD 0#32
                        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
                    (array (t := i32) scrPtr scrf' ⋆ array (t := i8) lmPtr lmf' ⋆ R_sub) mf')
                  · rename_i mf' lmf' scrf' hlmf' hfrf' hremf' hmf'
                    exact ⟨lmf', scrf', hlmf', hfrf', hremf', hmf'⟩
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m_lm lm_st hlm_st _ hm_lm
                          have hmod : wf.toNat % 2 ^ 31 = (wf &&& 0x7FFFFFFF#32).toNat := by
                            c0_grind
                          have hpk_eq : lm_st = lmf.set (wf &&& 0x7FFFFFFF#32).toNat 0#8 := by
                            simpa only [wf, hmod] using hlm_st
                          have hlen_st : lm_st.length = lm2.length := by
                            rw [hpk_eq, List.length_set, hlmf]
                          refine ⟨lm_st, scrf, hlen_st, hfrf, ?_, by
                            simpa only [Std.ExtHashMap.sep_assoc] using hm_lm⟩
                          rw [hpk_eq, ← bv32_setWidth64_toNat (wf &&& 0x7FFFFFFF#32)]
                          have hclr := lm_clear_step hot_lm (P := fun y =>
                            ∃ u, jf.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                              let w := scr0[oppOff.toNat + u]?.getD 0#32
                              (w &&& 0x80000000#32) ≠ 0#32 ∧ y = (w &&& 0x7FFFFFFF#32).toNat)
                            (fun y hy hnz => by
                              obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y (hlmf ▸ hy) hnz
                              rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                              · left; rw [bv32_setWidth64_toNat, hyeq, hwf_eq]
                              · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩)
                          intro y hy; exact hclr y (by rw [List.length_set, hlmf]; exact hy)
                      · ftactic =>
                          have hmod : scrf[oppOff.toNat + jf.toNat].toNat % 2 ^ 31 =
                              (wf &&& 0x7FFFFFFF#32).toNat := by dsimp only [wf]; c0_grind
                          have hlm_z : lmf[(wf &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0#8 := by
                            have h0 := congrArg (BitVec.setWidth 8) hc
                            flist; simp only [← hmod] at *; simpa using h0
                          rename_i m_st scr_st hscr_st _ hm_st
                          have hlo_m : 4002 ≤ oppMask.toNat + jf.toNat / 32 := by
                            rw [← hmf_bd.1]; exact hmf_bd.2.1
                          have hhi_m : oppMask.toNat + jf.toNat / 32 < 4132 := by
                            have := hmf_bd.2.2; rw [hmf_bd.1] at this; omega
                          refine ⟨lmf, scr_st, hlmf, ?_, fun y hy hnz => ?_,
                            by simpa only [Std.ExtHashMap.sep_assoc] using hm_st⟩
                          · rw [hscr_st]
                            exact scrFrame_trans hfrf (scrFrame_set hlo_m hhi_m)
                          · obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
                            rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                            · rw [hwf_eq] at hyeq; rw [← hyeq] at hlm_z; exact absurd hlm_z hnz
                            · exact ⟨u, by omega, hu2, hwu, hyeq⟩
              · ftactic =>
                  have hwf_nb : (wf &&& 0x80000000#32) = 0#32 := by dsimp only [wf]; c0_grind
                  refine ⟨lmf, scrf, hlmf, hfrf, fun y hy hnz => ?_, hmf⟩
                  obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
                  rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                  · rw [hwf_eq] at hwu; exact absurd hwf_nb hwu
                  · exact ⟨u, by omega, hu2, hwu, hyeq⟩
      · ftactic =>
          have hclr_f : LitMarkClear lmf := fun x hx =>
            Classical.byContradiction fun hnz => by
              obtain ⟨u, hu1, hu2, _⟩ := hremf x (hlmf ▸ hx) hnz; omega
          have hfm_bd := m8_mask_idx_lo litMask foundI hlm_k hfi_lt
          have hlenf : scrf.length = scr0.length := hfrf.1
          have hfm_sc :
              ((litMask + (foundI >>> (5 : BitVec 32))).setWidth 64).toNat < scrf.length := by
            change ((litMask + (foundI >>> (5 : Nat))).setWidth 64).toNat < scrf.length
            have := hfm_bd.2.2; c0_grind
          have h4130_lt : 4130 < scrf.length := by omega
          have h4131_lt : 4131 < scrf.length := by omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ pk_1 hpk_1 _ _ _ pk_2 hpk_2 _ _ m_f pk_f hpk_f _ hm_f
                have hlo_f : 4002 ≤ litMask.toNat + foundI.toNat / 32 := by
                  rw [← hfm_bd.1]; exact hfm_bd.2.1
                have hhi_f : litMask.toNat + foundI.toNat / 32 < 4132 := by
                  have := hfm_bd.2.2; rw [hfm_bd.1] at this; omega
                refine hQ lmf pk_f m_f hlmf hclr_f ?_
                  (by simpa only [Std.ExtHashMap.sep_assoc] using hm_f)
                rw [hpk_f, hpk_2, hpk_1]
                exact scrFrame_trans (scrFrame_trans (scrFrame_trans hfrf
                  (scrFrame_set hlo_f hhi_f))
                  (scrFrame_set (lo := 4002) (hi := 4132) (by decide) (by decide)))
                  (scrFrame_set (lo := 4002) (hi := 4132) (by decide) (by decide))

private theorem and_clause_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {arPtr lmPtr valsPtr : BitVec 64} {ar : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {R_sub : Mem 64 → Prop} {cv32 w lit sz : BitVec 32} {m : Mem 64}
    {kDone : Tup Val [.bool, .bool, i32] → Expr Val Cont [.bool]}
    (hcv_lt : cv32.toNat < 2 ^ 31)
    (hvals_len : 2 * cv32.toNat ≤ vals.length)
    (hlm_len : 2 * cv32.toNat ≤ lm.length)
    (hw_sz : w.toNat + 3 + sz.toNat ≤ ar.length)
    (hm : (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i8) lmPtr lm ⋆ R_sub) m)
    (hkDone : ∀ (ok sat : Bool) (kf : BitVec 32),
      (ok = true → ∀ k' < sz.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv32.toNat) →
      (sat = true → ∀ k' < sz.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv32.toNat) →
      wp Γ Q X (kDone (ok, sat, kf, ())) m) :
    wp Γ Q X (andClauseLoopSub lit arPtr lmPtr valsPtr cv32 w sz kDone) m := by
  unfold andClauseLoopSub
  fwhile_brk_state
    (projB := (id : Tup Val [.bool, .bool, i32] → _))
    (invB := fun (ok_f, sat_f, _, _) =>
      (ok_f = true → ∀ k' < sz.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv32.toNat) ∧
      (sat_f = true → ∀ k' < sz.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv32.toNat))
    (projL := (id : Tup Val [.bool, .bool, i32] → _))
    (μ := fun (_, _, k, _) => sz.toNat - k.toNat)
    (invL := fun (_, _, k, _) => k.toNat ≤ sz.toNat ∧
      ∀ k' < k.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv32.toNat)
  · rename_i hok hsat
    rcases bst with ⟨ok_f, sat_f, kf, ⟨⟩⟩
    dsimp only [id] at *
    exact hkDone ok_f sat_f kf hok hsat
  · rename_i hB hL hk_le hok_lits
    rcases st with ⟨ok_k, sat_k, k, ⟨⟩⟩
    dsimp only [id] at *
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hwk_idx : w.toNat + 3 + k.toNat < ar.length := by omega
          let l := ar[w.toNat + 3 + k.toNat]'hwk_idx
          have hl_norm : ar[w.toNat + k.toNat + 3]'(by omega) = l := by
            dsimp only [l]; congr 1; omega
          have hl_lt : l.toNat < 2 * cv32.toNat := by
            rw [← hl_norm]; c0_grind
          have hl_vals : ((ar[w.toNat + k.toNat + 3]'(by omega)).setWidth 64).toNat <
              vals.length := by rw [hl_norm]; c0_grind
          have hxor_lm :
              (ar[w.toNat + k.toNat + 3]'(by omega)).toNat ^^^ 1 < lm.length := by
            rw [hl_norm]; have := Common.nat_xor1_lt hl_lt; omega
          have hk1 : (k + 1).toNat = k.toNat + 1 := by c0_grind
          fjoin_same
          · rename_i ok' sat'
            sym =>
              fsteps_nogrp
              · ftactic => rw [hk1]; omega
              · ftactic =>
                  refine ⟨rfl, by rw [hk1]; omega, fun k' hk' => ?_⟩
                  rw [hk1] at hk'
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | rfl
                  · exact hok_lits k' hlt
                  · flist; exact hl_lt
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  fjoin_same
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          fjoin_same
                          · cases ok_k <;> (sym => fsteps_nogrp)
      · ftactic =>
          have hk_eq : k.toNat = sz.toNat := by omega
          exact ⟨rfl, fun _ k' hk' => hok_lits k' (hk_eq ▸ hk'),
            fun _ k' hk' => hok_lits k' (hk_eq ▸ hk')⟩
  · fjump
    exact ⟨rfl, Nat.zero_le _, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩

private structure AndSearchInv (h : FullHdr) (hp : BitVec 64) (litOff litN : BitVec 32)
    (vs : ArrVals) (lm1 : List (BitVec 8)) (R : Mem 64 → Prop) (i : BitVec 32)
    (hi : FullHdr) (vsi : ArrVals) (mi : Mem 64) : Prop where
  i_le : i.toNat ≤ litN.toNat
  hdr_rel : GatesBveHdrRel h hi
  lens : ArrLensOk hi bveGateM8Arrs vsi
  vals_eq : vsi.values = vs.values
  wv_eq : vsi.watch_vec = vs.watch_vec
  ws_eq : vsi.watch_stk = vs.watch_stk
  qs_eq : vsi.q_stamp = vs.q_stamp
  sc_eq : vsi.score = vs.score
  fl_rel : BveFlagsRel vs.values vs.flags vsi.flags
  garb : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
    vs.arena vsi.arena
  scr_fr : ScrFrame vs.scratch_buf vsi.scratch_buf 4133 4134
  hidx_le : (vsi.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  mem_ok : GMem hp hi (vsi.set .lit_mark lm1) R mi

private theorem and_search_cand_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    {h hi : FullHdr} {hp : BitVec 64} {vs vsi : ArrVals} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {litOff litN lit i w sz : BitVec 32} {mi : Mem 64}
    {B2 : Cont [i32, i32]} {Js_2 : Cont [i32]}
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlen : ArrLensOk h bveGateM8Arrs vs) (hlm1 : lm1.length = 2 * h.max_vars.toNat)
    (hlo_bd : litOff.toNat + litN.toNat ≤ 4002)
    (_hi_le : i.toNat ≤ litN.toNat) (hi_lt : i.toNat < litN.toNat)
    (hrel_i : GatesBveHdrRel h hi) (hlen_i : ArrLensOk hi bveGateM8Arrs vsi)
    (hv_i : vsi.values = vs.values) (hwv_i : vsi.watch_vec = vs.watch_vec)
    (hws_i : vsi.watch_stk = vs.watch_stk) (hqs_i : vsi.q_stamp = vs.q_stamp)
    (hsc_i : vsi.score = vs.score) (hfl_i : BveFlagsRel vs.values vs.flags vsi.flags)
    (hgarb_i : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
      vs.arena vsi.arena)
    (hfr_i : ScrFrame vs.scratch_buf vsi.scratch_buf 4133 4134)
    (hhidx_i : (vsi.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hw_nb : (w &&& 0x80000000#32) = 0#32)
    (hw2_lt : w.toNat + 2 < vsi.arena.length)
    (hsz_val : sz = vsi.arena[w.toNat + 2]'hw2_lt)
    (hw_orig : vs.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w)
    (hw_cur : vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w)
    (hmi : GMem hp hi (vsi.set .lit_mark lm1) R mi)
    (hB2 : ∀ (fi io : BitVec 32) (mf : Mem 64),
      (∃ (hf : FullHdr) (vsf : ArrVals),
        AndSearchInv h hp litOff litN vs lm1 R 0#32 hf vsf mf ∧
        (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
          GateClauseOk vsf.arena h.cur_vars.toNat
            (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat)) →
      B2 (fi, io, ()) mf)
    (hJs_2 : ∀ (r : BitVec 32) (m_next : Mem 64),
      (∃ (hj : FullHdr) (vsj : ArrVals),
        AndSearchInv h hp litOff litN vs lm1 R (i + 1) hj vsj m_next) →
      Js_2 (r, ()) m_next) :
    wp Γ Q X (andSearchCandSub hp lit h.arena h.lit_mark h.values
      (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars)
      (B2, ()) i w (Js_2, ()) sz) mi := by
  have hmx := hb.max_vars_lt; have hac := hb.arena_cap_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hsc
  have hcv := hb.cur_vars_le
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  obtain ⟨_, hcv_i, _hmv, hac_i, hsc_i_cap, hwl_i, har_i, hv_f_i, hlm_f_i, _⟩ :=
    gatesBveHdrRel_fields hrel_i
  have hb_i : GatesBveBounds hi := gatesBveHdrRel_bounds hb hrel_i
  have har_i_len : vsi.arena.length = h.arena_cap.toNat :=
    (hlen_i .arena (by decide)).trans (by rw [expectedArrLen_arena, hac_i])
  have hscr_i_len : vsi.scratch_buf.length = h.scratch_cap.toNat :=
    (hlen_i .scratch_buf (by decide)).trans (by rw [expectedArrLen_scratch_buf, hsc_i_cap])
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlo_sc : litOff.toNat + i.toNat < vsi.scratch_buf.length := by omega
  have hi1 : (i + 1).toNat = i.toNat + 1 := by c0_grind
  have hinv_next : AndSearchInv h hp litOff litN vs lm1 R (i + 1) hi vsi mi :=
    ⟨by rw [hi1]; omega, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
      hgarb_i, hfr_i, hhidx_i, hmi⟩
  unfold andSearchCandSub
  fjoin! (fun (r, _) m_next => ∃ hj vsj,
    AndSearchInv h hp litOff litN vs lm1 R (i + 1) hj vsj m_next)
  · rename_i m_next hj vsj inv_j
    exact ⟨hj, vsj, inv_j⟩
  · rename_i Js_3 hJs_3
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsz_lt : w.toNat + 3 + sz.toNat ≤ vsi.arena.length := by rw [har_i_len]; c0_grind
          have hcv32_i : (BitVec.setWidth 32 hi.cur_vars).toNat = h.cur_vars.toNat := by
            rw [hcv_i]; c0_grind
          rw [← har_i, ← hv_f_i, ← hlm_f_i, ← hcv_i]
          refine gmem_with_ar_vals_lm hmi fun R_sub hmi_sub _ => ?_
          fsplit_wp (and_clause_loop_wp (ar := vsi.arena) (vals := vsi.values) (lm := lm1)
            (cv32 := BitVec.setWidth 32 hi.cur_vars)
            (by rw [hcv32_i]; omega) (by rw [hcv32_i, hv_i]; omega) (by rw [hcv32_i]; omega)
            hsz_lt hmi_sub)
          intro ok_f sat_f _kf hok_c hsat_c
          rw [hcv32_i] at hok_c hsat_c
          have hw_mask : ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat w.toNat :=
            ⟨i.toNat, hi_lt, by rw [hw_orig]; exact hw_nb, congrArg BitVec.toNat hw_orig.symm⟩
          fjoin0! (fun mj => ∃ hj vsj,
            AndSearchInv h hp litOff litN vs lm1 R (i + 1) hj vsj mj ∧
            (ok_f = true →
              vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w ∧
              GateClauseOk vsj.arena h.cur_vars.toNat w.toNat))
          · rename_i mj hj vsj inv_j hok_w
            sym =>
              fsteps_nogrp
              · ftactic =>
                  obtain ⟨hw_j_eq, hcl_j⟩ := hok_w (by assumption)
                  have inv_j0 : AndSearchInv h hp litOff litN vs lm1 R 0#32 hj vsj mj :=
                    { inv_j with i_le := Nat.zero_le _ }
                  have hlo_orig : litOff.toNat + i.toNat < vs.scratch_buf.length :=
                    hfr_i.1 ▸ hlo_sc
                  have hw_jf_eq : vsj.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by
                    rw [inv_j.scr_fr.2 _ hlo_orig (Or.inl (by omega)),
                      ← hfr_i.2 _ hlo_orig (Or.inl (by omega)), hw_j_eq]
                  exact ⟨hj, vsj, inv_j0, fun _ =>
                    ⟨hi_lt, by rw [hw_jf_eq]; exact hw_nb, by rw [hw_jf_eq]; exact hcl_j⟩⟩
              · ftactic => exact ⟨hj, vsj, inv_j⟩
          · rename_i Jsat hJsat
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hw_ok_i : GateClauseOk vsi.arena hi.cur_vars.toNat w.toNat := by
                    rw [hcv_i]
                    refine ⟨by flist; rw [← hsz_val]; exact hsz_lt, fun k' hk' => ?_⟩
                    flist at hk'; rw [← hsz_val] at hk'; exact hsat_c (by assumption) k' hk'
                  have hlay_i : WatchStackLayout hi.cur_vars.toNat hi.wlen.toNat
                      vsi.watch_vec vsi.watch_stk := by
                    rw [hcv_i, hwl_i, hwv_i, hws_i]; exact hlay
                  have hhidx_ii : (vsi.scratch_buf[bveHeapIdx hi]?.getD 0#32).toNat ≤
                      hi.cur_vars.toNat := by
                    rw [bveHeapIdx_eq_of_hdrRel hrel_i, hcv_i]; exact hhidx_i
                  have hmi_arr := hmi; unfold GMem AndHdrBox at hmi_arr
                  rw [wsAt_eq_arrSet, bveGateM8Arrs, ArrSet.cons, arrAtom_lit_mark,
                    show ArrSet hi bveElimClauseArrs (vsi.set .lit_mark lm1) =
                      ArrSet hi bveElimClauseArrs vsi by arr_congr] at hmi_arr
                  simp only [arrset_simp] at hmi_arr
                  refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
                  dsimp only [bveElimClauseSpec, vals, Arg.val]
                  refine ⟨hi, vsi, array (t := i8) hi.lit_mark lm1 ⋆ R, hb_i, by arr_lens_sub,
                    hw_ok_i, hlay_i, hhidx_ii, by framecalc using hmi_arr,
                    fun h' vs' m' hrel' hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb'
                      hfr' hhidx' hm' => ?_⟩
                  have hfr_f := scrFrame_4133_trans hfr_i hfr'.1 (fun k' hk' hne =>
                    hfr'.2 k' hk' (by
                      rw [bveHeapIdx_eq_of_hdrRel hrel_i, hhidx_eq]
                      exact if hlt : k' < 4133 then Or.inl hlt else Or.inr (by omega)))
                  have hgarb_f : GateClausesMarkedGarb
                      (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
                      vs.arena vs'.arena :=
                    gateClausesMarkedGarb_trans hgarb_i
                      (gateClausesMarkedGarb_mono hgarb' fun _ heq => heq ▸ hw_mask)
                  have hhidx_f : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                      h.cur_vars.toNat := by
                    rw [← bveHeapIdx_eq_of_hdrRel hrel_i, ← hcv_i]; exact hhidx'
                  have hv'_orig : vs'.values = vs.values := hv'.trans hv_i
                  have hfl'_i : BveFlagsRel vs.values vsi.flags vs'.flags := by
                    simpa only [hv_i] using hfl'
                  have hrel_tot := gatesBveHdrRel_trans hrel_i hrel'
                  obtain ⟨_, _, hmv_h', _, _, _, _, _, hlm_ptr_h', _⟩ :=
                    gatesBveHdrRel_fields hrel_tot
                  let vs'_m8 := vs'.set .lit_mark lm1
                  have hlen_m8 : ArrLensOk h' bveGateM8Arrs vs'_m8 := fun a ha => by
                    by_cases he : a = .lit_mark
                    · subst he; simp only [vs'_m8, arrset_simp]
                      rw [hmv_h']; exact hlm1
                    · dsimp only [vs'_m8]; rw [ArrVals.get_set_ne vs' he lm1]
                      exact hlen' a ((List.mem_cons.mp ha).resolve_left he)
                  have hcl_j : GateClauseOk vs'_m8.arena h.cur_vars.toNat w.toNat := by
                    simp only [vs'_m8, arrset_simp]
                    have h2_eq : vs'.arena[w.toNat + 2]? = vsi.arena[w.toNat + 2]? := by
                      rcases hgarb'.2 (w.toNat + 2) (by omega) with heq | ⟨_, _⟩
                      · exact heq
                      · omega
                    refine ⟨by rw [hgarb'.1, h2_eq]; flist; rw [← hsz_val]; exact hsz_lt,
                      fun k' hk' => ?_⟩
                    rw [h2_eq] at hk'; flist at hk'; rw [← hsz_val] at hk'
                    have hk_eq : vs'.arena[w.toNat + 3 + k']? = vsi.arena[w.toNat + 3 + k']? := by
                      rcases hgarb'.2 (w.toNat + 3 + k') (by omega) with heq | ⟨_, _⟩
                      · exact heq
                      · omega
                    rw [hk_eq, ← hcv_i]
                    exact hw_ok_i.2 k' (by flist; rw [← hsz_val]; exact hk')
                  refine hJsat m' ⟨h', vs'_m8, ⟨by rw [hi1]; omega, hrel_tot, hlen_m8,
                    hv'_orig, hwv'.trans hwv_i, hws'.trans hws_i, hqs'.trans hqs_i,
                    hsc'.trans hsc_i, bveFlagsRel_trans hfl_i hfl'_i,
                    hgarb_f, hfr_f, hhidx_f, ?_⟩, fun _ => ⟨hw_cur, hcl_j⟩⟩
                  unfold GMem AndHdrBox
                  rw [wsAt_eq_arrSet, bveGateM8Arrs, ArrSet.cons, arrAtom_lit_mark,
                    show vs'_m8.set .lit_mark lm1 = vs'.set .lit_mark lm1 from rfl,
                    show ArrSet h' bveElimClauseArrs (vs'.set .lit_mark lm1) =
                      ArrSet h' bveElimClauseArrs vs' by arr_congr,
                    hlm_ptr_h', ← hlm_f_i]
                  simp only [arrset_simp]
                  framecalc using hm'
              · ftactic =>
                  refine ⟨hi, vsi, hinv_next, fun hok_t => ⟨hw_cur,
                    ⟨by flist; rw [← hsz_val]; exact hsz_lt, fun k' hk' => ?_⟩⟩⟩
                  flist at hk'; rw [← hsz_val] at hk'; exact hok_c hok_t k' hk'
      · ftactic => exact ⟨hi, vsi, hinv_next⟩

private theorem and_search_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {litOff litN lit : BitVec 32} {m1 : Mem 64}
    {after : Tup Val [i32, i32] → Expr Val Cont [.bool]}
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlen : ArrLensOk h bveGateM8Arrs vs)
    (hlm1 : lm1.length = 2 * h.max_vars.toNat)
    (hln : litN.toNat ≤ 2001) (hlo_cases : litOff = 0#32 ∨ litOff = 2001#32)
    (hhidx : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm1 : GMem hp h (vs.set .lit_mark lm1) R m1)
    (hAfter : ∀ (fi io : BitVec 32) (hf : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      GatesBveHdrRel h hf → ArrLensOk hf bveGateM8Arrs vsf →
      vsf.values = vs.values →
      vsf.watch_vec = vs.watch_vec → vsf.watch_stk = vs.watch_stk →
      vsf.q_stamp = vs.q_stamp → vsf.score = vs.score →
      BveFlagsRel vs.values vs.flags vsf.flags →
      GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
        vs.arena vsf.arena →
      ScrFrame vs.scratch_buf vsf.scratch_buf 4133 4134 →
      (vsf.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
        (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
        GateClauseOk vsf.arena h.cur_vars.toNat
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat) →
      GMem hp hf (vsf.set .lit_mark lm1) R mf →
      wp Γ Q X (after (fi, io, ())) mf) :
    wp Γ Q X (andSearchSub hp lit litN litOff h.arena h.scratch_buf h.lit_mark h.values
      (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars) after) m1 := by
  have hmx := hb.max_vars_lt; have hac := hb.arena_cap_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hsc
  have hlo_bd : litOff.toNat + litN.toNat ≤ 4002 := by
    rcases hlo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
  unfold andSearchSub
  fwhile_brk_state
    (projB := (id : Tup Val [i32, i32] → _))
    (invB := fun (fi, _, _) mf => ∃ hf vsf,
      AndSearchInv h hp litOff litN vs lm1 R 0#32 hf vsf mf ∧
      (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
        (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
        GateClauseOk vsf.arena h.cur_vars.toNat
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat))
    (projL := (id : Tup Val [i32] → _))
    (μ := fun (i, _) => litN.toNat - i.toNat)
    (invL := fun (i, _) mi => ∃ hi vsi, AndSearchInv h hp litOff litN vs lm1 R i hi vsi mi)
  · rename_i mf hf vsf hinv hfi_ok
    rcases bst with ⟨fi, io, ⟨⟩⟩
    dsimp only [id] at *
    exact hAfter fi io hf vsf mf hinv.hdr_rel hinv.lens hinv.vals_eq
      hinv.wv_eq hinv.ws_eq hinv.qs_eq hinv.sc_eq hinv.fl_rel hinv.garb
      hinv.scr_fr hinv.hidx_le hfi_ok hinv.mem_ok
  · rename_i mi hB2 hL2 hi vsi inv
    rcases st with ⟨i, ⟨⟩⟩
    dsimp only [id] at *
    rcases inv with ⟨hi_le, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i,
      hfl_i, hgarb_i, hfr_i, hhidx_i, hmi⟩
    obtain ⟨_, _, _, hac_i, hsc_cap_i, _, har_ptr_i, hv_ptr_i, hlm_ptr_i, hscr_ptr_i⟩ :=
      gatesBveHdrRel_fields hrel_i
    have har_i_len : vsi.arena.length = h.arena_cap.toNat :=
      (hlen_i .arena (by decide)).trans (by rw [expectedArrLen_arena, hac_i])
    have hscr_i_len : vsi.scratch_buf.length = h.scratch_cap.toNat :=
      (hlen_i .scratch_buf (by decide)).trans (by rw [expectedArrLen_scratch_buf, hsc_cap_i])
    have hscr_i_ge : 16384 ≤ vsi.scratch_buf.length := by omega
    have hinv0 : AndSearchInv h hp litOff litN vs lm1 R 0#32 hi vsi mi :=
      ⟨Nat.zero_le _, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
        hgarb_i, hfr_i, hhidx_i, hmi⟩
    have hmi_fa := hmi
    dsimp only [GMem] at hmi_fa
    focus_slice [.scratch_buf, .arena] at hmi_fa
    rw [hscr_ptr_i, har_ptr_i] at hmi_fa
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < litN.toNat := hc
          have hlo_sc : (BitVec.setWidth 64 (litOff + i)).toNat < vsi.scratch_buf.length := by
            c0_grind
          have hlo_idx : litOff.toNat + i.toNat < vsi.scratch_buf.length := by omega
          let w := vsi.scratch_buf[litOff.toNat + i.toNat]'hlo_idx
          have hw_cur : vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by flist; rfl
          have hw_eq_orig : vs.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by
            have := hfr_i.1
            rw [← hfr_i.2 (litOff.toNat + i.toNat) (by omega) (Or.inl (by omega)), hw_cur]
          have hi1 : (i + 1).toNat = i.toNat + 1 := by c0_grind
          have hinv_next : AndSearchInv h hp litOff litN vs lm1 R (i + 1) hi vsi mi :=
            ⟨by rw [hi1]; omega, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
              hgarb_i, hfr_i, hhidx_i, hmi⟩
          sym => fsteps_nogrp; ftactic =>
          fjoin! (fun (_r, _) m_next => ∃ hj vsj,
            AndSearchInv h hp litOff litN vs lm1 R (i + 1) hj vsj m_next)
          · rename_i m_next hj vsj inv_j
            sym =>
              fsteps_nogrp
              · ftactic => rw [hi1]; omega
              · ftactic => exact ⟨hj, vsj, inv_j⟩
          · rename_i Js_2 hJs_2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  clear hmi_fa
                  have hw_nb : (w &&& 0x80000000#32) = 0#32 := by dsimp only [w]; c0_grind
                  have hw2_lt : w.toNat + 2 < vsi.arena.length := by
                    rw [har_i_len]; dsimp only [w]; c0_grind
                  fsplit_wp (and_search_cand_wp hElim hb hcap16 hlay hlen hlm1 hlo_bd hi_le
                    hi_lt hrel_i hlen_i hv_i hwv_i hws_i hqs_i hsc_i hfl_i hgarb_i hfr_i
                    hhidx_i hw_nb hw2_lt rfl hw_eq_orig hw_cur hmi
                    (fun fi io mf hex => hB2 (fi, io, ()) mf hex)
                    (fun r m_next hex => hJs_2 (r, ()) m_next hex))
              · ftactic => exact ⟨hi, vsi, hinv_next⟩
              · ftactic => exact ⟨hi, vsi, hinv_next⟩
              · ftactic => exact ⟨hi, vsi, hinv_next⟩
      · ftactic => exact ⟨hi, vsi, hinv0, fun hbad => absurd rfl hbad⟩
  · fjump
    have hm1_init : GMem hp h (vs.set .lit_mark lm1) R m1 := hm1
    exact ⟨h, vs, ⟨Nat.zero_le _, gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
      bveFlagsRel_refl vs.values vs.flags, gateClausesMarkedGarb_refl _ vs.arena,
      scrFrame_refl vs.scratch_buf _ _, hhidx, hm1_init⟩⟩

private def litOffSpec (lit : BitVec 32) : BitVec 32 :=
  if (lit &&& 1#32) = 0#32 then 0#32 else 2001#32

private def oppOffSpec (lit : BitVec 32) : BitVec 32 :=
  if (lit &&& 1#32) = 0#32 then 2001#32 else 0#32

private def litMaskSpec (lit : BitVec 32) : BitVec 32 :=
  if (lit &&& 1#32) = 0#32 then 4002#32 else 4066#32

private def oppMaskSpec (lit : BitVec 32) : BitVec 32 :=
  if (lit &&& 1#32) = 0#32 then 4066#32 else 4002#32

private theorem and_prologue_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {lit : BitVec 32} {h : FullHdr} {R_p : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i32 → Val i32 → Val i32 → Val i32 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hm0 : (Eq (h.At hp) ⋆ R_p) m0)
    (hcont : ∀ litOff oppOff litMask oppMask : BitVec 32,
      litOff = litOffSpec lit → oppOff = oppOffSpec lit →
      litMask = litMaskSpec lit → oppMask = oppMaskSpec lit →
      wp Γ Q X (cont litOff oppOff litMask oppMask h.arena h.scratch_buf h.lit_mark h.values
        (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars)) m0) :
    wp Γ Q X (andPrologueSub hp lit cont) m0 := by
  unfold andPrologueSub
  sym => fsteps_nogrp; ftactic =>
  fjoin_same (fun (litOff, _) => litOff = litOffSpec lit)
  rotate_left
  · sym => fsteps_nogrp <;> (ftactic => dsimp only [litOffSpec]; c0_grind)
  rename_i hlo
  fjoin_same (fun (oppOff, _) => oppOff = oppOffSpec lit)
  rotate_left
  · sym => fsteps_nogrp <;> (ftactic => dsimp only [oppOffSpec]; c0_grind)
  rename_i hoo
  fjoin_same (fun (litMask, _) => litMask = litMaskSpec lit)
  rotate_left
  · sym => fsteps_nogrp <;> (ftactic => dsimp only [litMaskSpec]; c0_grind)
  rename_i hlmk
  fjoin_same (fun (oppMask, _) => oppMask = oppMaskSpec lit)
  rotate_left
  · sym => fsteps_nogrp <;> (ftactic => dsimp only [oppMaskSpec]; c0_grind)
  rename_i homk
  sym =>
    fsteps_nogrp
    ftactic => exact hcont litOff oppOff litMask oppMask hlo hoo hlmk homk

private theorem and_mark_opp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {scrPtr lmPtr valsPtr : BitVec 64} {scr : List (BitVec 32)} {vals lm0 : List (BitVec 8)}
    {nv : Nat} {R_sub : Mem 64 → Prop} {oppOff oppN : BitVec 32} {m0 : Mem 64}
    {after : Val i32 → Expr Val Cont [.bool]}
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm0.length)
    (hscr16 : 16384 ≤ scr.length) (hoo_bd : oppOff.toNat + oppN.toNat ≤ 4002)
    (hlm_clr : LitMarkClear lm0)
    (ho_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (scr[oppOff.toNat + j]?.getD 0#32))
    (hm0 : (array (t := i32) scrPtr scr ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i8) lmPtr lm0 ⋆ R_sub) m0)
    (hAfter : ∀ (marked : BitVec 32) (lm1 : List (BitVec 8)) (m1 : Mem 64),
      lm1.length = lm0.length →
      (∀ x < lm0.length, lm1[x]?.getD 0#8 ≠ 0#8 →
        ∃ t < oppN.toNat,
          (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) →
      (array (t := i32) scrPtr scr ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i8) lmPtr lm1 ⋆ R_sub) m1 →
      wp Γ Q X (after marked) m1) :
    wp Γ Q X (andMarkOppSub oppN oppOff scrPtr lmPtr valsPtr after) m0 := by
  unfold andMarkOppSub
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (marked, j, _) m1 => ∃ (lm1 : List (BitVec 8)),
      lm1.length = lm0.length ∧ j.toNat ≤ oppN.toNat ∧
      (∀ x < lm0.length, lm1[x]?.getD 0#8 ≠ 0#8 →
        ∃ t < oppN.toNat,
          (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
      (array (t := i32) scrPtr scr ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i8) lmPtr lm1 ⋆ R_sub) m1)
    (μ := fun (_, j, _) => oppN.toNat - j.toNat)
  · fjump
    exact ⟨lm0, rfl, Nat.zero_le _, fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0⟩
  · rename_i L1 m1 hRec1 lm1 hlm1 hj_le hmk1 hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < oppN.toNat := hc
          have hoj_sc : (BitVec.setWidth 64 (oppOff + j)).toNat < scr.length := by c0_grind
          have hoj_idx : oppOff.toNat + j.toNat < scr.length := by omega
          let w1 := scr[oppOff.toNat + j.toNat]'hoj_idx
          have hw1_eq : scr[oppOff.toNat + j.toNat]?.getD 0#32 = w1 := by flist; rfl
          have hj1 : (j + 1).toNat = j.toNat + 1 := by c0_grind
          sym => fsteps_nogrp; ftactic =>
          fjoin! (fun (_, _) mj => ∃ (lm1' : List (BitVec 8)),
            lm1'.length = lm0.length ∧
            (∀ x < lm0.length, lm1'[x]?.getD 0#8 ≠ 0#8 →
              ∃ t < oppN.toNat,
                (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
            (array (t := i32) scrPtr scr ⋆ array (t := i8) valsPtr vals ⋆
              array (t := i8) lmPtr lm1' ⋆ R_sub) mj)
          · rename_i mj lm1' hlm1' hmk1' hmj
            sym =>
              fsteps_nogrp
              · ftactic => rw [hj1]; omega
              · ftactic => exact ⟨lm1', hlm1', by rw [hj1]; omega, hmk1', hmj⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hw1_bin : (w1 &&& 0x80000000#32) ≠ 0#32 := by dsimp only [w1]; c0_grind
                  have hot_lt : (w1 &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                    have h1 := ho_ok j.toNat hj_lt; rw [hw1_eq] at h1; exact h1 hw1_bin
                  have hot_vals :
                      ((scr[oppOff.toNat + j.toNat] &&& 2147483647).setWidth 64).toNat <
                        vals.length := by dsimp only [w1] at hot_lt; c0_grind
                  have hot_lm :
                      ((scr[oppOff.toNat + j.toNat] &&& 2147483647).setWidth 64).toNat <
                        lm1.length := by rw [hlm1]; dsimp only [w1] at hot_lt; c0_grind
                  sym => fsteps_nogrp; ftactic =>
                  fjoin! (fun (_, _) mj => ∃ (lm1' : List (BitVec 8)),
                    lm1'.length = lm0.length ∧
                    (∀ x < lm0.length, lm1'[x]?.getD 0#8 ≠ 0#8 →
                      ∃ t < oppN.toNat,
                        (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                        x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
                    (array (t := i32) scrPtr scr ⋆ array (t := i8) valsPtr vals ⋆
                      array (t := i8) lmPtr lm1' ⋆ R_sub) mj)
                  · rename_i mj lm1' hlm1' hmk1' hmj
                    exact ⟨lm1', hlm1', hmk1', hmj⟩
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m_st pk_st hpk_st _ hm_st
                          have hmod : w1.toNat % 2 ^ 31 = (w1 &&& 0x7FFFFFFF#32).toNat := by
                            c0_grind
                          have hpk_eq : pk_st = lm1.set (w1 &&& 0x7FFFFFFF#32).toNat 1#8 := by
                            simpa only [w1, hmod] using hpk_st
                          have hmk_st : ∀ x < lm0.length, pk_st[x]?.getD 0#8 ≠ 0#8 →
                              ∃ t < oppN.toNat,
                                (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                x = (scr[oppOff.toNat + t]?.getD 0#32 &&&
                                  0x7FFFFFFF#32).toNat := by
                            rw [hpk_eq]
                            have hset := lm_set_at (lm := lm1)
                              (l := (w1 &&& 0x7FFFFFFF#32).toNat) (v := 1#8)
                              (P := fun x => ∃ t < oppN.toNat,
                                (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
                              (fun y hy => hmk1 y (hlm1 ▸ hy))
                              ⟨j.toNat, hj_lt, hw1_eq ▸ hw1_bin,
                                congrArg BitVec.toNat (by rw [hw1_eq])⟩
                            intro x hx; simpa only [List.length_set, hlm1] using
                              hset x (by rw [List.length_set, hlm1]; exact hx)
                          exact ⟨pk_st, by rw [hpk_eq, List.length_set, hlm1], hmk_st,
                            by simpa only [Std.ExtHashMap.sep_assoc] using hm_st⟩
                      · ftactic => exact ⟨lm1, hlm1, hmk1, hm1⟩
                      · ftactic => exact ⟨lm1, hlm1, hmk1, hm1⟩
              · ftactic => exact ⟨lm1, hlm1, hmk1, hm1⟩
      · ftactic => exact hAfter marked lm1 m1 hlm1 hmk1 hm1

/-- Canonical FrameCalc WP proof for `kissat_find_and_gate`. -/
public theorem kissat_find_and_gate_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, findAndGateSpec a m Q X →
      Func.wp Γ kissat_find_and_gate_body a m Q X := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap16, hlen, hlm_clr, hlay, hln, hon, _hl_ok, ho_ok, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt; have hac := hb.arena_cap_lt
  have hwc := hb.wcap_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv := hb.cur_vars_le
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_ge : 16384 ≤ vs.scratch_buf.length := by dsimp only [gatesM8] at hcap16; omega
  have hln_le : lit_n.toNat ≤ 2001 := by dsimp only [gatesM8] at hln; exact hln
  have hon_le : opp_n.toNat ≤ 2001 := by dsimp only [gatesM8] at hon; exact hon
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  unfold Func.wp
  rw [andPrologueSub_eq]
  refine and_prologue_wp (by framecalc using hm0)
    fun litOff oppOff litMask oppMask hlo hoo hlmk homk => ?_
  have hlo_cases : litOff = 0#32 ∨ litOff = 2001#32 := by
    rw [hlo]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [litOffSpec, hp1]
  have hoo_cases : oppOff = 0#32 ∨ oppOff = 2001#32 := by
    rw [hoo]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [oppOffSpec, hp1]
  have hoo_bd : oppOff.toNat + opp_n.toNat ≤ 4002 := by
    rcases hoo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
  have hlm_k : litMask = 4002#32 ∨ litMask = 4066#32 := by
    rw [hlmk]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [litMaskSpec, hp1]
  have hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32 := by
    rw [homk]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [oppMaskSpec, hp1]
  have ho_ok' : ∀ j < opp_n.toNat,
      GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[oppOff.toNat + j]?.getD 0#32) := by
    intro j hj hbin; rw [hoo] at hbin ⊢; by_cases hp1 : (lit &&& 1#32) = 0#32
    · have := ho_ok j hj; simp [oppOffSpec, hp1, gatesM8] at this hbin ⊢
      exact gateEntry_bin_lt this hbin
    · have := ho_ok j hj; simp [oppOffSpec, hp1] at this hbin ⊢
      exact gateEntry_bin_lt this hbin
  have hlo_iff : (if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0) = litOff.toNat := by
    rw [hlo]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [litOffSpec, hp1, gatesM8]
  have hm0_g : GMem hp h vs R m0 := by
    rw [arrSet_eq_wsAt h bveGateM8Arrs bveGateM8Arrs_nodup] at hm0
    unfold GMem AndHdrBox; framecalc using hm0
  clear hm0
  refine wp_congr_expr
    (e₂ := andRest5 hp lit lit_n opp_n litOff oppOff litMask oppMask
      h.arena h.scratch_buf h.lit_mark h.values
      (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars))
    (by unfold andRest5; c0_ast_rfl) ?_
  rw [andMarkOppSub_eq]
  refine gmem_with_scr_vals_lm hm0_g fun R_mk hm0_mk hrec_mk => ?_
  clear hm0_g
  refine and_mark_opp_wp (nv := h.cur_vars.toNat) (by omega) (by omega)
    hscr_ge hoo_bd hlm_clr ho_ok' hm0_mk fun marked lm1 m1 hlm1 hmk1 hm1_mk => ?_
  have hm1_u : GMem hp h (vs.set .lit_mark lm1) R m1 := hrec_mk lm1 m1 hm1_mk
  clear hm0_mk hm1_mk hrec_mk
  have hlm1_mv : lm1.length = 2 * h.max_vars.toNat := hlm1.trans hlm_len
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine gmem_with_scr_lm hm1_u fun R_c hm1_c hrec_c _ => ?_
        fsplit_wp (and_clear_opp_wp (nv := h.cur_vars.toNat)
          (by omega) hscr_ge hoo_bd hon_le ho_ok' (fun x hx => hmk1 x (hlm1 ▸ hx)) hm1_c)
        intro lm' m' hlen' hclr' hm'
        have hm'_g := hrec_c lm' m' hm'
        exact hQ false h (vs.set .lit_mark lm') m' (gatesBveHdrRel_refl h)
          (arrLensOk_set hlen .lit_mark lm' ((hlen'.trans hlm1).trans hlm_len))
          rfl rfl rfl rfl rfl hclr' (bveFlagsRel_refl _ _)
          (gateClausesMarkedGarb_refl _ _) rfl (fun _ _ _ => rfl) hhidx (gmem_to_spec hm'_g)
    · ftactic =>
        fsplit_wp (and_search_wp hElim hb hcap16 hlay hlen hlm1_mv
          hln_le hlo_cases hhidx hm1_u)
        intro fi _ hf vsf mf hrel_f hlen_f hv_f hwv_f hws_f hqs_f hsc_f
          hfl_f hgarb_f hfr_f hhidx_f hfi_ok hmf
        obtain ⟨_, _hcv_f, hmv_f, _hac_f, hsc_cap_f, _hwl_f, har_f, hv_ptr_f, hlm_ptr_f,
          hscr_f⟩ := gatesBveHdrRel_fields hrel_f
        have hscr_f_len : vsf.scratch_buf.length = vs.scratch_buf.length := hfr_f.1
        have har_f_len : vsf.arena.length = h.arena_cap.toNat := by
          rw [hgarb_f.1, har_len]
        have ho_ok_f : ∀ j < opp_n.toNat,
            GateBinEntryOk h.cur_vars.toNat (vsf.scratch_buf[oppOff.toNat + j]?.getD 0#32) := by
          intro j hj
          rw [hfr_f.2 (oppOff.toNat + j) (by omega) (Or.inl (by omega))]
          exact ho_ok' j hj
        have hmk1_f : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
            ∃ u < opp_n.toNat,
              let w := vsf.scratch_buf[oppOff.toNat + u]?.getD 0#32
              (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat := by
          intro x hx hnz
          obtain ⟨t, ht, hbin, hxt⟩ := hmk1 x (hlm1 ▸ hx) hnz
          refine ⟨t, ht, ?_, ?_⟩ <;>
            rw [hfr_f.2 (oppOff.toNat + t) (by omega) (Or.inl (by omega))] <;> assumption
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_congr_expr (e₂ := andClearOppSub opp_n oppOff h.scratch_buf h.lit_mark)
                (by unfold andClearOppSub; c0_ast_rfl) ?_
              rw [← hscr_f, ← hlm_ptr_f]
              refine gmem_with_scr_lm hmf fun R_c hmf_c hrec_c _ => ?_
              refine and_clear_opp_wp (nv := h.cur_vars.toNat)
                (by omega) (by omega) hoo_bd hon_le ho_ok_f hmk1_f hmf_c ?_
              intro lm' m' hlen' hclr' hm'
              have hm'_g := hrec_c lm' m' hm'
              exact hQ false hf (vsf.set .lit_mark lm') m' hrel_f
                (arrLensOk_set hlen_f .lit_mark lm'
                  ((hlen'.trans hlm1).trans (by rw [expectedArrLen_lit_mark, hmv_f, hlm_len])))
                hv_f hwv_f hws_f hqs_f hsc_f hclr' hfl_f
                (hlo_iff ▸ hgarb_f) hscr_f_len
                (fun i hi hor => hfr_f.2 i hi (by
                  dsimp only [gatesM8] at hor; rw [hhidx_eq] at hor
                  exact if hlt : i < 4133 then Or.inl hlt else Or.inr (by omega)))
                hhidx_f (gmem_to_spec hm'_g)
          · ftactic =>
              have hfi_ne : fi ≠ 0xFFFFFFFF#32 := by c0_grind
              obtain ⟨hfi_lt, _, hcr_ok⟩ := hfi_ok hfi_ne
              have hlo_bd : litOff.toNat + lit_n.toNat ≤ 4002 := by
                rcases hlo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
              have hscr_f_ge : 16384 ≤ vsf.scratch_buf.length := by omega
              have hlo_sc : (BitVec.setWidth 64 (litOff + fi)).toNat <
                  vsf.scratch_buf.length := by c0_grind
              have hlo_idx : litOff.toNat + fi.toNat < vsf.scratch_buf.length := by omega
              let cr := vsf.scratch_buf[litOff.toNat + fi.toNat]'hlo_idx
              have hcr_eq : vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 = cr := by
                flist; rfl
              have hcr_ok' : GateClauseOk vsf.arena h.cur_vars.toNat cr.toNat := by
                rwa [hcr_eq] at hcr_ok
              have hcr_ar2 : cr.toNat + 2 < vsf.arena.length := by have := hcr_ok'.1; omega
              have hcr_ar2_c0 :
                  (vsf.scratch_buf[litOff.toNat + fi.toNat].setWidth 64 + 2).toNat <
                    vsf.arena.length := by dsimp only [cr] at hcr_ar2; c0_grind
              have hmf_fa := hmf
              dsimp only [GMem] at hmf_fa
              focus_slice [.scratch_buf, .arena] at hmf_fa
              rw [hscr_f, har_f] at hmf_fa
              sym =>
                fsteps_nogrp
                · ftactic =>
                    clear hmf_fa
                    rw [← har_f, ← hv_ptr_f, ← hlm_ptr_f]
                    refine gmem_with_ar_vals_lm hmf fun R_u hmf_u hrec_u => ?_
                    fsplit_wp (and_unmark_clause_wp (ar := vsf.arena) (scr := vsf.scratch_buf)
                      (vals := vsf.values) (nv := h.cur_vars.toNat)
                      (by rw [hv_f]; omega) (by omega) hcr_ok'
                      (by flist; rfl) hmk1_f hmf_u)
                    intro lm2 m2 hlen2 hmk2 hm2_u
                    have hm2 := hrec_u lm2 m2 hm2_u
                    clear hmf_u hm2_u hrec_u
                    rw [← hscr_f]
                    refine gmem_with_scr_lm hm2 fun R_f hm2_f _ hrec_f => ?_
                    fsplit_wp (and_finish_opp_wp (scr0 := vsf.scratch_buf) (nv := h.cur_vars.toNat)
                      (by omega) (by omega) hoo_bd hon_le hlm_k hom_k
                      (Nat.lt_of_lt_of_le hfi_lt hln_le) ho_ok_f (hlen2 ▸ hmk2) hm2_f)
                    intro lm' scr' m' hlen' hclr' hfr' hm'_f
                    have hm' := hrec_f scr' lm' m' hm'_f
                    clear hm2_f hm'_f hrec_f
                    let vs' := (vsf.set .lit_mark lm').set .scratch_buf scr'
                    have hlen'_1 : ArrLensOk hf bveGateM8Arrs (vsf.set .lit_mark lm') :=
                      arrLensOk_set hlen_f .lit_mark lm'
                        ((hlen'.trans (hlen2.trans hlm1)).trans
                          (by rw [expectedArrLen_lit_mark, hmv_f, hlm_len]))
                    have hlen'_2 : ArrLensOk hf bveGateM8Arrs vs' :=
                      arrLensOk_set hlen'_1 .scratch_buf scr'
                        ((hfr'.1.trans (hfr_f.1.trans hscr_len)).trans
                          (by rw [expectedArrLen_scratch_buf, hsc_cap_f]))
                    have hwin_elim := scrFrame_win_elim hfr_f hfr'
                    have hhidx' : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                        h.cur_vars.toNat := by
                      change (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
                      rw [hfr'.2 (bveHeapIdx h) (by rw [hscr_f_len, hscr_len]; omega)
                        (Or.inr (by rw [hhidx_eq]; decide))]
                      exact hhidx_f
                    exact hQ true hf vs' m' hrel_f hlen'_2 hv_f hwv_f hws_f hqs_f hsc_f
                      hclr' hfl_f (hlo_iff ▸ hgarb_f) hwin_elim.1
                      (fun i hi hor => hwin_elim.2 i hi (by
                        dsimp only [gatesM8] at hor; rw [hhidx_eq] at hor; exact hor))
                      hhidx' (gmem_to_spec hm')

end LeanQbe.T.Examples.Kissat.Proofs.Gates
