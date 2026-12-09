/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sift_counts
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_sift_counts`
(`Proofs.Vivify.kissat_vivify_sift_counts`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private abbrev SiftMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (tmp : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach) ⋆ R) m

private theorem sift_swap_perm_lt {α : Type} (xs : List α) {a b : Nat}
    (hab : a < b) (hb : b < xs.length) :
    List.Perm ((xs.set a (xs[b]'hb)).set b (xs[a]'(by omega))) xs := by
  let pre := xs.take a
  let mid := (xs.drop (a + 1)).take (b - a - 1)
  let suf := xs.drop (b + 1)
  have hpre : pre.length = a := by simp [pre]; omega
  have hmid : mid.length = b - a - 1 := by simp [mid]; omega
  have hsuf : suf.length = xs.length - b - 1 := by simp [suf]; omega
  have hsplit : ∀ (ys : List α) (x y : α) (hl : ys.length = xs.length),
      ys[a]'(by omega) = x → ys[b]'(by omega) = y →
      (∀ j (hj : j < ys.length), j ≠ a → j ≠ b → ys[j]'hj = xs[j]'(by omega)) →
      ys = pre ++ (x :: (mid ++ [y])) ++ suf := by
    intro ys x y hl hya hyb hoth
    refine List.ext_getElem (by
      simp only [List.length_append, List.length_cons, List.length_nil, hpre, hmid, hsuf]; omega)
      fun j hj1 _ => ?_
    by_cases h1 : j < a
    · rw [List.getElem_append_left (by
          simp only [List.length_append, List.length_cons, List.length_nil, hpre, hmid]; omega),
        List.getElem_append_left (by simp only [hpre]; omega)]
      simp only [pre, List.getElem_take]; exact hoth j hj1 (by omega) (by omega)
    · by_cases h2 : j = a
      · subst j
        rw [List.getElem_append_left (by
            simp only [List.length_append, List.length_cons, List.length_nil, hpre, hmid]; omega),
          List.getElem_append_right (by simp only [hpre]; omega)]
        simp only [hpre, Nat.sub_self, List.getElem_cons_zero, hya]
      · by_cases h3 : j < b
        · have hj_sub : j - pre.length = (j - a - 1) + 1 := by simp only [hpre]; omega
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hpre, hmid]; omega),
            List.getElem_append_right (by simp only [hpre]; omega)]
          simp only [hj_sub, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp only [hmid]; omega)]
          simp only [mid, List.getElem_take, List.getElem_drop,
            show a + 1 + (j - a - 1) = j by omega]
          exact hoth j hj1 (by omega) (by omega)
        · by_cases h4 : j = b
          · subst j
            have hb_sub : b - pre.length = (b - a - 1) + 1 := by simp only [hpre]; omega
            rw [List.getElem_append_left (by
                simp only [List.length_append, List.length_cons, List.length_nil, hpre, hmid]
                omega),
              List.getElem_append_right (by simp only [hpre]; omega)]
            simp only [hb_sub, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp only [hmid]; omega)]
            simp only [hmid, Nat.sub_self, List.getElem_cons_zero, hyb]
          · rw [List.getElem_append_right (by
              simp only [List.length_append, List.length_cons, List.length_nil, hpre, hmid]; omega)]
            simp only [suf, List.getElem_drop, List.length_append, List.length_cons,
              List.length_nil, hpre, hmid, show b + 1 + (j - (a + (b - a - 1 + 1 + 1))) = j by
                omega]
            exact hoth j hj1 h2 h4
  have hxs := hsplit xs (xs[a]'(by omega)) (xs[b]'hb) rfl rfl rfl (fun _ _ _ _ => rfl)
  have hsw := hsplit ((xs.set a (xs[b]'hb)).set b (xs[a]'(by omega))) (xs[b]'hb)
    (xs[a]'(by omega)) (by simp)
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)])
    (by rw [List.getElem_set_self (by simp; omega)])
    (fun j _ hja hjb => by
      rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hja)])
  have h1 : List.Perm (mid ++ [xs[a]'(by omega)]) (xs[a]'(by omega) :: mid) := by simp
  have h2 : List.Perm (xs[b]'hb :: mid) (mid ++ [xs[b]'hb]) := by
    simpa using (List.perm_middle (l₁ := mid) (l₂ := []) (a := xs[b]'hb)).symm
  have hp : List.Perm (pre ++ (xs[b]'hb :: (mid ++ [xs[a]'(by omega)])) ++ suf)
      (pre ++ (xs[a]'(by omega) :: (mid ++ [xs[b]'hb])) ++ suf) :=
    (((h1.cons _).trans ((List.Perm.swap _ _ mid).trans (h2.cons _))).append_left pre).append_right
      suf
  exact (List.Perm.of_eq hsw).trans (hp.trans (List.Perm.of_eq hxs.symm))

private theorem sift_swap_take_perm {α : Type} {xs : List α} {n i j : Nat}
    {vi vj : α} (hij : i < j) (hj : j < n) (hn : n ≤ xs.length)
    (hvi : xs[i]? = some vi) (hvj : xs[j]? = some vj) :
    let xs' := (xs.set i vj).set j vi
    (xs'.take n).Perm (xs.take n) := by
  intro xs'
  have hi_len : i < xs.length := by omega
  have hj_len : j < xs.length := by omega
  rw [List.getElem?_eq_getElem hi_len, Option.some.injEq] at hvi
  rw [List.getElem?_eq_getElem hj_len, Option.some.injEq] at hvj
  have htlen : (xs.take n).length = n := List.length_take_of_le hn
  have hj_t : j < (xs.take n).length := by omega
  have h1 : xs'.take n =
      ((xs.take n).set i ((xs.take n)[j]'hj_t)).set j ((xs.take n)[i]'(by omega)) := by
    simp only [xs', List.take_set, List.getElem_take, hvi, hvj]
  rw [h1]
  exact sift_swap_perm_lt (xs.take n) hij hj_t

private theorem sift_swap_lt_bound {xs : List (BitVec 32)} {n i j m : Nat}
    {v1 v2 : BitVec 32} (hn : n ≤ xs.length)
    (hb : ∀ k < n, (xs[k]?.getD 0#32).toNat < 2 * xs.length)
    (hv1 : v1.toNat < 2 * xs.length) (hv2 : v2.toNat < 2 * xs.length)
    (hm : m < n) :
    (((xs.set i v1).set j v2)[m]?.getD 0#32).toNat < 2 * xs.length := by
  have hm_len : m < xs.length := by omega
  by_cases hmj : m = j
  · subst hmj
    rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_set_self (by simp; omega)]
    exact hv2
  · rw [List.getElem?_set_ne (Ne.symm hmj)]
    by_cases hmi : m = i
    · subst hmi
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_set_self (by simp; omega)]
      exact hv1
    · rw [List.getElem?_set_ne (Ne.symm hmi)]; exact hb m hm

/-- WP soundness proof for `kissat_vivify_sift_counts` against `vivSiftCountsSpec`. -/
public theorem kissat_vivify_sift_counts_wp (Γ : Env) :
    ∀ a m Q X, vivSiftCountsSpec a m Q X →
      Func.wp Γ kissat_vivify_sift_counts_body a m Q X := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X ⟨h, vs, R, sz, hmv, hlen, hn_le, hsz_le, hst_lt, htmp, hm, hQ⟩
  unfold dimacsBound at hmv
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp] at hm
  unfold Func.wp kissat_vivify_sift_counts_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let LpSt := BitVec 64 × List (BitVec 32)
      let LpInv : LpSt → Mem 64 → Prop := fun (r, tmpL) mL =>
        r.toNat < n.toNat ∧ tmpL.length = h.max_vars.toNat ∧
        (tmpL.take sz).Perm (vs.tmp_lits.take sz) ∧
        (∀ k, sz ≤ k → k < h.max_vars.toNat → tmpL[k]? = vs.tmp_lits[k]?) ∧
        (∀ k < sz, (tmpL[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
        SiftMem hp h vs tmpL R mL
      refine wp_while_state1 (α := LpSt) (fun st => st.1)
        (fun st => n.toNat - st.1.toNat) LpInv ?_ ?_
      · intro J hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hLoop (start, vs.tmp_lits) m
              ⟨hst_lt, htl, List.Perm.refl _, fun _ _ _ => rfl, htmp, hm⟩
      · rintro J ⟨r, tmpL⟩ mL ⟨hr_lt, htmpL_len, hperm, htail, hbd, hmL⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        have hr_sz : r.toNat < sz := by omega
        have hc1_eq : (r <<< (1 : Nat) + 1#64).toNat = 2 * r.toNat + 1 := by grind (instances := 0)
        have hc2_eq : (r <<< (1 : Nat) + 1#64 + 1#64).toNat = 2 * r.toNat + 2 := by
          grind (instances := 0)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc1_lt : 2 * r.toNat + 1 < n.toNat := by grind (instances := 0)
              have hc1_sz : 2 * r.toNat + 1 < sz := by omega
              have hc1_idx : ((r <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 = 2 * r.toNat + 1 := by
                grind (instances := 0)
              have hc1_len : 2 * r.toNat + 1 < tmpL.length := by omega
              have hl1_lt : (tmpL[2 * r.toNat + 1]?.getD 0#32).toNat < 2 * h.max_vars.toNat :=
                hbd (2 * r.toNat + 1) hc1_sz
              have hl1_elem : (tmpL[2 * r.toNat + 1]'hc1_len).toNat < 2 * h.max_vars.toNat := by
                rwa [List.getElem?_eq_getElem hc1_len, Option.getD_some] at hl1_lt
              let J1St := BitVec 64 × BitVec 32 × BitVec 32
              let J1Inv : J1St → Mem 64 → Prop := fun (wIdx, wLit, _wCnt) m1 =>
                m1 = mL ∧ r.toNat < wIdx.toNat ∧ wIdx.toNat < n.toNat ∧
                wLit = tmpL[wIdx.toNat]?.getD 0#32
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i64, i32, i32])
                    (fun (wIdx, wLit, _wCnt, ()) m1 =>
                      m1 = mL ∧ r.toNat < wIdx.toNat ∧ wIdx.toNat < n.toNat ∧
                      wLit = tmpL[wIdx.toNat]?.getD 0#32)
                    (fun _ (wIdx, wLit, wCnt, ()) m1 ⟨hm1_eq, hr_w, hw_lt, hwLit⟩ => by
                      subst m1
                      rw [Blocks.get_here]; dsimp only
                      have hw_sz : wIdx.toNat < sz := by omega
                      have hr_len : r.toNat < tmpL.length := by omega
                      have hw_len : wIdx.toNat < tmpL.length := by omega
                      have hli_lt : (tmpL[r.toNat]?.getD 0#32).toNat < 2 * h.max_vars.toNat :=
                        hbd r.toNat hr_sz
                      have hli_elem : (tmpL[r.toNat]'hr_len).toNat < 2 * h.max_vars.toNat := by
                        rwa [List.getElem?_eq_getElem hr_len, Option.getD_some] at hli_lt
                      have hlw_lt : (tmpL[wIdx.toNat]?.getD 0#32).toNat < 2 * h.max_vars.toNat :=
                        hbd wIdx.toNat hw_sz
                      have hr_idx : (r * 4#64).toNat / 4 = r.toNat := by grind (instances := 0)
                      have hw_idx : (wIdx * 4#64).toNat / 4 = wIdx.toNat := by
                        grind (instances := 0)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := []) (fun () m2 => m2 = mL) ?_ ?_
                          · rintro _ ⟨⟩ m2 hm2_eq
                            subst m2
                            rw [Blocks.get_here]
                            let vi := tmpL[r.toNat]'hr_len
                            let vc := tmpL[wIdx.toNat]'hw_len
                            let tmpL' := (tmpL.set r.toNat vc).set wIdx.toNat vi
                            have hvc_eq : vc = wLit := by
                              rw [hwLit]; simp only [vc]
                              rw [List.getElem?_eq_getElem hw_len, Option.getD_some]
                            have hvi_q : tmpL[r.toNat]? = some vi := List.getElem?_eq_getElem hr_len
                            have hvc_q : tmpL[wIdx.toNat]? = some vc :=
                              List.getElem?_eq_getElem hw_len
                            have hlw_elem : vc.toNat < 2 * h.max_vars.toNat := by
                              rwa [List.getElem?_eq_getElem hw_len, Option.getD_some] at hlw_lt
                            have htmpL'_eq :
                                tmpL' = (tmpL.set r.toNat wLit).set wIdx.toNat
                                  (tmpL[r.toNat]'hr_len) := by
                              simp only [tmpL', vi, hvc_eq]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hLoop (wIdx, tmpL') _ (by dsimp only; omega)
                                  ⟨hw_lt, by simp [tmpL', htmpL_len],
                                   (sift_swap_take_perm hr_w hw_sz (by omega) hvi_q hvc_q).trans
                                     hperm,
                                   fun k hk1 hk2 => by
                                     rw [List.getElem?_set_ne (by omega),
                                       List.getElem?_set_ne (by omega)]
                                     exact htail k hk1 hk2,
                                   fun k hk => by
                                     simpa [htmpL_len] using sift_swap_lt_bound (xs := tmpL)
                                       (by omega) (by simpa [htmpL_len] using hbd)
                                       (by simpa [htmpL_len] using hlw_elem)
                                       (by simpa [htmpL_len] using hli_elem) hk,
                                   by rw [htmpL'_eq]; framecalc⟩
                          · intro _ hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact rfl
                              · ftactic => exact rfl
                              · ftactic =>
                                  refine hQ tmpL mL htmpL_len hperm htail ?_
                                  simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL,
                                    arrset_simp, sep_emp]
                                  exact hmL
                              · ftactic =>
                                  refine hQ tmpL mL htmpL_len hperm htail ?_
                                  simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL,
                                    arrset_simp, sep_emp]
                                  exact hmL)
                    (fun _ hJ1 => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hc2_lt : 2 * r.toNat + 2 < n.toNat := by grind (instances := 0)
                            have hc2_sz : 2 * r.toNat + 2 < sz := by omega
                            have hc2_idx : ((r <<< (1 : Nat) + 1#64 + 1#64) * 4#64).toNat / 4 =
                                2 * r.toNat + 2 := by
                              grind (instances := 0)
                            have hc2_len : 2 * r.toNat + 2 < tmpL.length := by omega
                            have hl2_lt : (tmpL[2 * r.toNat + 2]?.getD 0#32).toNat <
                                2 * h.max_vars.toNat := hbd (2 * r.toNat + 2) hc2_sz
                            have hl2_elem : (tmpL[2 * r.toNat + 2]'hc2_len).toNat <
                                2 * h.max_vars.toNat := by
                              rwa [List.getElem?_eq_getElem hc2_len, Option.getD_some] at hl2_lt
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_group (ts := [i64, i32, i32])
                                  (fun (wIdx, wLit, _wCnt, ()) m2 =>
                                    m2 = mL ∧ r.toNat < wIdx.toNat ∧ wIdx.toNat < n.toNat ∧
                                    wLit = tmpL[wIdx.toNat]?.getD 0#32)
                                  (fun _ (wIdx, wLit, wCnt, ()) m2
                                      ⟨hm2_eq, hr_w, hw_lt, hwLit⟩ => by
                                    subst m2
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact ⟨rfl, hr_w, hw_lt, hwLit⟩)
                                  (fun _ hJ2 => by
                                    sym =>
                                      fsteps_nogrp
                                      all_goals ftactic =>
                                        refine ⟨rfl, by grind (instances := 0),
                                          by grind (instances := 0), ?_⟩
                                        rw [List.getElem?_eq_getElem (by grind (instances := 0)),
                                          Option.getD_some]
                                        congr 1; grind (instances := 0))
                        · ftactic =>
                            refine ⟨rfl, by grind (instances := 0), by grind (instances := 0), ?_⟩
                            rw [List.getElem?_eq_getElem (by grind (instances := 0)),
                              Option.getD_some]
                            congr 1; grind (instances := 0))
          · ftactic =>
              refine hQ tmpL mL htmpL_len hperm htail ?_
              simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp]
              exact hmL

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
