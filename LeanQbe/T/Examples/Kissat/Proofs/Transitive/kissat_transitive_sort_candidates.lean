/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_sort_candidates
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_transitive_sort_candidates`
(`Proofs.Transitive.kissat_transitive_sort_candidates`)

Verifies `Src.Transitive.kissat_transitive_sort_candidates_body` against
`Spec.Transitive.transitiveSortCandidatesSpec` (Knuth-gap Shell sort over `work_stk1[0 ..< n)`
keyed by `score` or `q_stamp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive

private theorem knuth_gap_step_lt {g n : Nat} (hg : 0 < g) (hlt : g < n / 3) :
    3 * g + 1 ≤ n ∧ n / 3 - (3 * g + 1) < n / 3 - g := by
  omega

private theorem transCandsSubset_set {ws0 ws : List (BitVec 32)} {n k : Nat} {v : BitVec 32}
    (hsub : TransCandsSubset ws0 ws n) (hk_len : k < ws.length)
    (hv : ∃ j < n, ws0[j]? = some v) :
    TransCandsSubset ws0 (ws.set k v) n := by
  intro i hi
  by_cases hik : i = k
  · subst hik
    obtain ⟨j, hj, hvj⟩ := hv
    exact ⟨j, hj, by rw [List.getElem?_set_self hk_len, hvj]⟩
  · rw [List.getElem?_set_ne (Ne.symm hik)]
    exact hsub i hi

private theorem transCandsSubset_elem {ws0 ws : List (BitVec 32)} {n i : Nat}
    (hsub : TransCandsSubset ws0 ws n) (hi : i < n) (hi_len : i < ws.length) :
    ∃ j < n, ws0[j]? = some (ws[i]'hi_len) := by
  obtain ⟨j, hj, heq⟩ := hsub i hi
  rw [List.getElem?_eq_getElem hi_len] at heq
  exact ⟨j, hj, heq.symm⟩

private theorem cand_lt_len {ws0 ws : List (BitVec 32)} {n bound i : Nat}
    (hsub : TransCandsSubset ws0 ws n)
    (hb : ∀ j < n, (ws0[j]?.getD 0#32).toNat < bound)
    (hi : i < n) (hi_len : i < ws.length) :
    ((ws[i]'hi_len).setWidth 64).toNat < bound := by
  have hlt := TransCandsSubset.lt_bound hsub hb i hi
  rw [List.getElem?_eq_getElem hi_len, Option.getD_some] at hlt
  rwa [tr_bv32_setWidth64]

private abbrev SortMem (hp : BitVec 64) (h : FullHdr) (ws1 : List (BitVec 32))
    (sc : List (BitVec 64)) (qs : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.score sc ⋆
    array (t := i32) h.q_stamp qs ⋆ R

/-- FrameCalc WP soundness proof for `kissat_transitive_sort_candidates` against
`Spec.Transitive.transitiveSortCandidatesSpec`. -/
public theorem kissat_transitive_sort_candidates_wp (Γ : Env) :
    ∀ xs m Q X, transitiveSortCandidatesSpec xs m Q X →
      Func.wp Γ kissat_transitive_sort_candidates_body xs m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m0 Q X ⟨h, ws1, sc, qs, R, hok, hm0, hQ⟩
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have hsc_lt := hok.sc_lt
  have hqs_lt := hok.qs_lt
  have hcands_sc := hok.cands_lt_sc
  have hcands_qs := hok.cands_lt_qs
  unfold Func.wp kissat_transitive_sort_candidates_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 m0 rfl (TransCandsSubset.refl ws1 n.toNat) hm0
    · ftactic =>
        have hn_gt1 : 1 < n.toNat := by bv_omega
        have hn3_eq : (n / 3#64).toNat = n.toNat / 3 := by
          rw [BitVec.toNat_udiv]; rfl
        refine wp_while_state_pure (α := BitVec 64) (fun g => (g, ()))
          (fun g => n.toNat / 3 - g.toNat) (fun g => 0 < g.toNat ∧ g.toNat ≤ n.toNat) ?_ ?_
        · intro Jk hJk
          sym =>
            fsteps
            ftactic => exact ⟨by decide, by bv_omega⟩
        · intro Jk gap0 ⟨hg0_pos, hg0_le⟩ ihk
          rw [Blocks.get_here]
          have h3g1_eq : (3 * gap0 + 1).toNat = 3 * gap0.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt_n3 : gap0.toNat < n.toNat / 3 := by
                  have h1 : gap0.toNat < (n / 3#64).toNat := by assumption
                  omega
                have hstep := knuth_gap_step_lt hg0_pos hlt_n3
                rw [h3g1_eq]; exact hstep.2
            · ftactic =>
                have hlt_n3 : gap0.toNat < n.toNat / 3 := by
                  have h1 : gap0.toNat < (n / 3#64).toNat := by assumption
                  omega
                have hstep := knuth_gap_step_lt hg0_pos hlt_n3
                rw [h3g1_eq]; exact ⟨by omega, hstep.1⟩
            · ftactic =>
                refine wp_while_state1 (t := i64)
                  (α := BitVec 64 × List (BitVec 32)) (·.1) (fun st => st.1.toNat)
                  (fun (gap, wsg) mg => gap.toNat ≤ n.toNat ∧ wsg.length = ws1.length ∧
                    TransCandsSubset ws1 wsg n.toNat ∧ SortMem hp h wsg sc qs R mg)
                  ?_ ?_
                · intro Jg hJg
                  sym =>
                    fsteps
                    ftactic =>
                      exact hJg (gap0, ws1) m0 ⟨hg0_le, rfl, TransCandsSubset.refl ws1 n.toNat, hm0⟩
                · intro Jg ⟨gap, wsg⟩ mg ⟨hgap_le, hwsg_len, hsubg, hmg⟩ ihg
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hgap_pos : 0 < gap.toNat := by bv_omega
                        refine wp_while_state1 (t := i64)
                          (α := BitVec 64 × List (BitVec 32)) (·.1) (fun st => n.toNat - st.1.toNat)
                          (fun (si, wss) msi => gap.toNat ≤ si.toNat ∧ si.toNat ≤ n.toNat ∧
                            wss.length = ws1.length ∧ TransCandsSubset ws1 wss n.toNat ∧
                            SortMem hp h wss sc qs R msi)
                          ?_ ?_
                        · intro Ji hJi
                          sym =>
                            fsteps
                            ftactic =>
                              exact hJi (gap, wsg) mg ⟨Nat.le_refl _, hgap_le, hwsg_len, hsubg, hmg⟩
                        · intro Ji ⟨si, wss⟩ msi ⟨hgsi, hsi_le, hwss_len, hsubs, hmsi⟩ ihi
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hsi_lt : si.toNat < n.toNat := by bv_omega
                                have hsi_len : si.toNat < wss.length := by omega
                                have hv_orig := transCandsSubset_elem hsubs hsi_lt hsi_len
                                have hv_sc :
                                    ((wss[si.toNat]'hsi_len).setWidth 64).toNat < sc.length :=
                                  cand_lt_len hsubs hcands_sc hsi_lt hsi_len
                                have hv_qs :
                                    ((wss[si.toNat]'hsi_len).setWidth 64).toNat < qs.length :=
                                  cand_lt_len hsubs hcands_qs hsi_lt hsi_len
                                let v := wss[si.toNat]'hsi_len
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_state1 (t := i64) (α := BitVec 64) id
                                      (fun _ mk => mk = msi) ?_ ?_
                                    · intro Jk kv mk rfl
                                      rw [Blocks.get_here]
                                      refine wp_while_break_state
                                        (α := BitVec 64 × List (BitVec 32))
                                        (β := BitVec 64 × List (BitVec 32))
                                        (fun st => (st.1, ()))
                                        (fun (sj_b, wsb) mb => sj_b.toNat < n.toNat ∧
                                          wsb.length = ws1.length ∧
                                          TransCandsSubset ws1 wsb n.toNat ∧
                                          SortMem hp h wsb sc qs R mb)
                                        (fun st => (st.1, ())) (fun st => st.1.toNat)
                                        (fun (sj, wsj) mj => sj.toNat < n.toNat ∧
                                          wsj.length = ws1.length ∧
                                          TransCandsSubset ws1 wsj n.toNat ∧
                                          SortMem hp h wsj sc qs R mj)
                                        ?_ ?_ ?_
                                      · intro B ⟨sj_b, wsb⟩ mb ⟨hsjb_lt, hwsb_len, hsubb, hmb⟩
                                        rw [Blocks.get_here]
                                        have hsjb_len : sj_b.toNat < wsb.length := by omega
                                        have hsi1 : (si + 1#64).toNat = si.toNat + 1 :=
                                          tr_bv64_add1 (by omega)
                                        have hsjb4 : (sj_b * 4#64).toNat / 4 = sj_b.toNat := by
                                          bv_omega
                                        have hsi4 : (si * 4#64).toNat / 4 = si.toNat := by bv_omega
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            have hdecr : n.toNat - (si + 1#64).toNat <
                                                n.toNat - si.toNat := by
                                              rw [hsi1]
                                              exact Nat.sub_lt_sub_left hsi_lt (Nat.lt_succ_self _)
                                            refine ihi (si + 1#64, wsb.set sj_b.toNat v) _ hdecr
                                              ⟨by rw [hsi1]; omega, by rw [hsi1]; omega,
                                               by simp [hwsb_len],
                                               transCandsSubset_set hsubb hsjb_len hv_orig,
                                               by simp only [hsjb4, hsi4] at *; framecalc⟩
                                      · intro B L ⟨sj, wsj⟩ mj hB hL ⟨hsj_lt, hwsj_len, hsubj, hmj⟩
                                        rw [Blocks.get_here]
                                        have hsj_len : sj.toNat < wsj.length := by omega
                                        have hsi4 : (si * 4#64).toNat / 4 = si.toNat := by bv_omega
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hsj_ge : gap.toNat ≤ sj.toNat := by bv_omega
                                              have hpj_eq : (sj - gap).toNat =
                                                  sj.toNat - gap.toNat := by bv_omega
                                              have hpj_len :
                                                  (sj - gap).toNat < wsj.length := by omega
                                              have hpj4 : ((sj - gap) * 4#64).toNat / 4 =
                                                  (sj - gap).toNat := by bv_omega
                                              let pv := wsj[(sj - gap).toNat]'hpj_len
                                              have hpv_orig :=
                                                transCandsSubset_elem hsubj (by omega) hpj_len
                                              have hpv_sc : (pv.setWidth 64).toNat < sc.length :=
                                                cand_lt_len hsubj hcands_sc (by omega) hpj_len
                                              have hpv_qs : (pv.setWidth 64).toNat < qs.length :=
                                                cand_lt_len hsubj hcands_qs (by omega) hpj_len
                                              refine wp_join_state1 (t := i64) (α := BitVec 64) id
                                                (fun _ mp => mp = mj) ?_ ?_
                                              · intro Jp kpv mp rfl
                                                rw [Blocks.get_here]
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hB (sj, wsj) mp
                                                        ⟨hsj_lt, hwsj_len, hsubj, hmj⟩
                                                  · ftactic =>
                                                      refine wp_join0 (fun mc => mc = mp) ?_ ?_
                                                      · intro Jc mc rfl
                                                        rw [Blocks.get_here]
                                                        have hsj4 : (sj * 4#64).toNat / 4 =
                                                            sj.toNat := by bv_omega
                                                        sym =>
                                                          fsteps
                                                          ftactic =>
                                                            refine hL (sj - gap,
                                                              wsj.set sj.toNat pv) _ ?_ ?_
                                                            · dsimp only
                                                              rw [hpj_eq]
                                                              exact Nat.sub_lt (by omega) hgap_pos
                                                            · refine ⟨by rw [hpj_eq]; omega,
                                                                by simp [hwsj_len],
                                                                transCandsSubset_set hsubj hsj_len
                                                                  hpv_orig,
                                                                by simp only [hsj4, hpj4] at *
                                                                   framecalc⟩
                                                      · intro Jc hJc
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              exact hB (sj, wsj) mp
                                                                ⟨hsj_lt, hwsj_len, hsubj, hmj⟩
                                                          · ftactic => rfl
                                                          · ftactic => rfl
                                              · intro Jp hJp
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => rfl
                                                  · ftactic => rfl
                                          · ftactic =>
                                              exact hB (sj, wsj) mj ⟨hsj_lt, hwsj_len, hsubj, hmj⟩
                                      · intro B L hB hL
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            exact hL (si, wss) mk ⟨hsi_lt, hwss_len, hsubs, hmsi⟩
                                    · intro Jk hJk
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                            · ftactic =>
                                have hdiv : (gap / 3#64).toNat = gap.toNat / 3 := by
                                  rw [BitVec.toNat_udiv]; rfl
                                refine ihg (gap / 3#64, wss) msi
                                  (by rw [hdiv]; exact Nat.div_lt_self hgap_pos (by decide))
                                  ⟨by rw [hdiv]; omega, hwss_len, hsubs, hmsi⟩
                    · ftactic => exact hQ wsg mg hwsg_len hsubg hmg
