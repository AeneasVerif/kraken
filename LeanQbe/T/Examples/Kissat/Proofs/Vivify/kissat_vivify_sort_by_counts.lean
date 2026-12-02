/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sift_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_sort_by_counts`
(`Proofs.Vivify.kissat_vivify_sort_by_counts`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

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

private abbrev SortMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (tmp : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach) ⋆ R) m

private theorem sort_swap0_perm_lt {α : Type} (xs : List α) {b : Nat}
    (hb0 : 0 < b) (hb : b < xs.length) :
    List.Perm ((xs.set 0 (xs[b]'hb)).set b (xs[0]'(by omega))) xs := by
  let mid := (xs.drop 1).take (b - 1)
  let suf := xs.drop (b + 1)
  have hmid : mid.length = b - 1 := by simp [mid]; omega
  have hsuf : suf.length = xs.length - b - 1 := by simp [suf]; omega
  have hsplit : ∀ (ys : List α) (x y : α) (hl : ys.length = xs.length),
      ys[0]'(by omega) = x → ys[b]'(by omega) = y →
      (∀ j (hj : j < ys.length), j ≠ 0 → j ≠ b → ys[j]'hj = xs[j]'(by omega)) →
      ys = (x :: (mid ++ [y])) ++ suf := by
    intro ys x y hl hy0 hyb hoth
    refine List.ext_getElem (by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid, hsuf]; omega)
      fun j hj1 _ => ?_
    by_cases h0 : j = 0
    · subst j
      rw [List.getElem_append_left (by simp only [List.length_cons, List.length_append]; omega)]
      simp [hy0]
    · by_cases h3 : j < b
      · cases j with
        | zero => exact absurd rfl h0
        | succ j' =>
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hmid];
              omega)]
          rw [List.getElem_cons_succ, List.getElem_append_left (by simp only [hmid]; omega)]
          simp only [mid, List.getElem_take, List.getElem_drop,
            show 1 + j' = j' + 1 by omega]
          exact hoth (j' + 1) hj1 h0 (by omega)
      · by_cases h4 : j = b
        · subst j
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hmid]; omega)]
          rw [List.getElem_cons_succ, List.getElem_append_right (by simp only [hmid]; omega)]
          simp only [hmid, Nat.succ_sub_one, Nat.sub_self, List.getElem_cons_zero, hyb]
        · rw [List.getElem_append_right (by
            simp only [List.length_append, List.length_cons, List.length_nil, hmid]; omega)]
          simp only [suf, List.getElem_drop, List.length_cons, List.length_append,
            List.length_nil, hmid, show b + 1 + (j - (b - 1 + 1 + 1)) = j by omega]
          exact hoth j hj1 h0 h4
  have hxs := hsplit xs (xs[0]'(by omega)) (xs[b]'hb) rfl rfl rfl (fun _ _ _ _ => rfl)
  have hsw := hsplit ((xs.set 0 (xs[b]'hb)).set b (xs[0]'(by omega))) (xs[b]'hb)
    (xs[0]'(by omega)) (by simp)
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)])
    (by rw [List.getElem_set_self (by simp; omega)])
    (fun j _ hj0 hjb => by
      rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hj0)])
  have h1 : List.Perm (mid ++ [xs[0]'(by omega)]) (xs[0]'(by omega) :: mid) := by simp
  have h2 : List.Perm (xs[b]'hb :: mid) (mid ++ [xs[b]'hb]) := by
    simpa using (List.perm_middle (l₁ := mid) (l₂ := []) (a := xs[b]'hb)).symm
  have hp : List.Perm ((xs[b]'hb :: (mid ++ [xs[0]'(by omega)])) ++ suf)
      ((xs[0]'(by omega) :: (mid ++ [xs[b]'hb])) ++ suf) :=
    ((h1.cons _).trans ((List.Perm.swap _ _ mid).trans (h2.cons _))).append_right suf
  exact (List.Perm.of_eq hsw).trans (hp.trans (List.Perm.of_eq hxs.symm))

private theorem sort_swap0_take_perm {α : Type} {xs : List α} {n b : Nat}
    {v0 vb : α} (hb0 : 0 < b) (hb : b < n) (hn : n ≤ xs.length)
    (hv0 : xs[0]? = some v0) (hvb : xs[b]? = some vb) :
    let xs' := (xs.set 0 vb).set b v0
    (xs'.take n).Perm (xs.take n) := by
  intro xs'
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv0
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hvb
  have htlen : (xs.take n).length = n := List.length_take_of_le hn
  have hb_t : b < (xs.take n).length := by omega
  have h1 : xs'.take n =
      ((xs.take n).set 0 ((xs.take n)[b]'hb_t)).set b ((xs.take n)[0]'(by omega)) := by
    simp only [xs', List.take_set, List.getElem_take, hv0, hvb]
  rw [h1]
  exact sort_swap0_perm_lt (xs.take n) hb0 hb_t

private theorem sort_swap0_lt_bound {xs : List (BitVec 32)} {n b m : Nat}
    {v1 v2 : BitVec 32} (hn : n ≤ xs.length)
    (hb : ∀ k < n, (xs[k]?.getD 0#32).toNat < 2 * xs.length)
    (hv1 : v1.toNat < 2 * xs.length) (hv2 : v2.toNat < 2 * xs.length) (hm : m < n) :
    (((xs.set 0 v1).set b v2)[m]?.getD 0#32).toNat < 2 * xs.length := by
  have hm_len : m < xs.length := by omega
  by_cases hmb : m = b
  · subst hmb
    rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_set_self (by simp; omega)]
    exact hv2
  · rw [List.getElem?_set_ne (Ne.symm hmb)]
    by_cases hm0 : m = 0
    · subst hm0
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_set_self (by simp; omega)]
      exact hv1
    · rw [List.getElem?_set_ne (Ne.symm hm0)]; exact hb m hm

private theorem sort_perm_lt_bound {tmp' tmpL : List (BitVec 32)} {sz mv : Nat}
    (hlen' : tmp'.length = mv) (hlen : tmpL.length = mv) (hsz : sz ≤ mv)
    (hperm' : (tmp'.take sz).Perm (tmpL.take sz))
    (hbd : ∀ k < sz, (tmpL[k]?.getD 0#32).toNat < 2 * mv) :
    ∀ j < sz, (tmp'[j]?.getD 0#32).toNat < 2 * mv := by
  intro j hj
  have hmem_take : tmp'[j]?.getD 0#32 ∈ tmp'.take sz := by
    rw [List.mem_take_iff_getElem]
    refine ⟨j, by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hmem_old : tmp'[j]?.getD 0#32 ∈ tmpL.take sz := hperm'.mem_iff.mp hmem_take
  rw [List.mem_take_iff_getElem] at hmem_old
  obtain ⟨j0, hj0, heq0⟩ := hmem_old
  have hj0' : j0 < sz := by omega
  have hget0 : tmpL[j0]?.getD 0#32 = tmp'[j]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← heq0]
  rw [← hget0]; exact hbd j0 hj0'

/-- WP soundness proof for `kissat_vivify_sort_by_counts` against `vivSortCountsSpec`. -/
public theorem kissat_vivify_sort_by_counts_wp (Γ : Env)
    (hSift : Γ.Has "kissat_vivify_sift_counts" vivSiftCountsSpec) :
    ∀ a m Q X, vivSortCountsSpec a m Q X →
      Func.wp Γ kissat_vivify_sort_by_counts_body a m Q X := by
  rintro ⟨hp, sz, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hlen, hsz_le, htmp, hm, hQ⟩
  unfold dimacsBound at hmv
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom, sep_emp] at hm
  let SortInv (tmpL : List (BitVec 32)) (mL : Mem 64) : Prop :=
    tmpL.length = h.max_vars.toNat ∧
    (tmpL.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) ∧
    (∀ k, sz.toNat ≤ k → k < h.max_vars.toNat → tmpL[k]? = vs.tmp_lits[k]?) ∧
    (∀ k < sz.toNat, (tmpL[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
    SortMem hp h vs tmpL R mL
  unfold Func.wp kissat_vivify_sort_by_counts_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ vs.tmp_lits m htl (List.Perm.refl _) (fun _ _ _ => rfl) ?_
        simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
        exact hm
    · ftactic =>
        have hsz_gt1 : 1 < sz.toNat := by grind (instances := 0)
        have hmid_le : ((sz.setWidth 64) >>> 1#64).toNat ≤ sz.toNat := by grind (instances := 0)
        refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
          (fun st => st.1.toNat)
          (fun (k, tmpL) mL => k.toNat ≤ sz.toNat ∧ SortInv tmpL mL)
          (fun J hLoop => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hLoop ((sz.setWidth 64) >>> 1#64, vs.tmp_lits) m
                  ⟨hmid_le, htl, List.Perm.refl _, fun _ _ _ => rfl, htmp, hm⟩)
          (fun J (k, tmpL) mL ⟨hk_le, htmpL_len, hperm, htail, hbd, hmL⟩ hLoop => ?_)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_pos : 0 < k.toNat := by grind (instances := 0)
              have hk1_lt : (k - 1#64).toNat < sz.toNat := by grind (instances := 0)
              refine wp_call_of_spec _ _ (hSift (hp, k - 1#64, sz.setWidth 64, ()) mL _ X ?_)
              dsimp only [vivSiftCountsSpec, vals, Arg.val]
              refine ⟨h, { vs with tmp_lits := tmpL }, R, sz.toNat, hmv,
                fun a ha => by
                  rcases List.mem_cons.mp ha with rfl | ha
                  · exact htmpL_len
                  · rw [List.mem_singleton.mp ha]; exact htrl,
                by grind (instances := 0), hsz_le, by grind (instances := 0), hbd, ?_,
                fun tmp' m' hlen' hperm' htail' hm' => ?_⟩
              · simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
                exact hmL
              · simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom,
                  sep_emp] at hm'
                refine hLoop (k - 1#64, tmp') m' (by grind (instances := 0))
                  ⟨by grind (instances := 0), hlen', hperm'.trans hperm,
                   fun j hj1 hj2 => by rw [htail' j hj1 hj2]; exact htail j hj1 hj2,
                   sort_perm_lt_bound hlen' htmpL_len hsz_le hperm' hbd, hm'⟩
          · ftactic =>
              refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
                (fun st => st.1.toNat)
                (fun (mIdx, tmp2) m2 => mIdx.toNat ≤ sz.toNat ∧ SortInv tmp2 m2)
                (fun J2 hLoop2 => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hLoop2 (sz.setWidth 64, tmpL) mL
                        ⟨by grind (instances := 0), htmpL_len, hperm, htail, hbd, hmL⟩)
                (fun J2 (mIdx, tmp2) m2 ⟨hm_le, htmp2_len, hperm2, htail2, hbd2, hm2⟩ hLoop2 => ?_)
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hm_gt1 : 1 < mIdx.toNat := by grind (instances := 0)
                    have hm1_nat : (mIdx - 1#64).toNat = mIdx.toNat - 1 := by grind (instances := 0)
                    have hm1_lt : mIdx.toNat - 1 < sz.toNat := by omega
                    have hm1_pos : 0 < mIdx.toNat - 1 := by omega
                    have h0_lt : 0 < sz.toNat := by omega
                    have h0_len : 0 < tmp2.length := by omega
                    have hm1_len : mIdx.toNat - 1 < tmp2.length := by omega
                    have hl0_lt : (tmp2[0]?.getD 0#32).toNat < 2 * h.max_vars.toNat := hbd2 0 h0_lt
                    have hlm_lt : (tmp2[mIdx.toNat - 1]?.getD 0#32).toNat < 2 * h.max_vars.toNat :=
                      hbd2 (mIdx.toNat - 1) hm1_lt
                    let v0 := tmp2[0]'h0_len
                    let vm := tmp2[mIdx.toNat - 1]'hm1_len
                    have hv0_q : tmp2[0]? = some v0 := List.getElem?_eq_getElem h0_len
                    have hvm_q : tmp2[mIdx.toNat - 1]? = some vm :=
                      List.getElem?_eq_getElem hm1_len
                    have hv0_lt : v0.toNat < 2 * h.max_vars.toNat := by
                      rwa [hv0_q, Option.getD_some] at hl0_lt
                    have hvm_lt : vm.toNat < 2 * h.max_vars.toNat := by
                      rwa [hvm_q, Option.getD_some] at hlm_lt
                    let tmp2' := (tmp2.set 0 vm).set (mIdx.toNat - 1) v0
                    have hlen' : tmp2'.length = h.max_vars.toNat := by simp [tmp2', htmp2_len]
                    have hperm' : (tmp2'.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) :=
                      (sort_swap0_take_perm hm1_pos hm1_lt (by omega) hv0_q hvm_q).trans hperm2
                    have htail' : ∀ j, sz.toNat ≤ j → j < h.max_vars.toNat →
                        tmp2'[j]? = vs.tmp_lits[j]? := fun j hj1 hj2 => by
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                      exact htail2 j hj1 hj2
                    have hbd' : ∀ j < sz.toNat, (tmp2'[j]?.getD 0#32).toNat <
                        2 * h.max_vars.toNat := fun j hj => by
                      simpa [htmp2_len] using sort_swap0_lt_bound (xs := tmp2) (b := mIdx.toNat - 1)
                        (by omega) (by simpa [htmp2_len] using hbd2)
                        (by simpa [htmp2_len] using hvm_lt) (by simpa [htmp2_len] using hv0_lt) hj
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ _
                        refine wp_call_of_spec _ _ (hSift (hp, 0#64, mIdx - 1#64, ()) _ _ X ?_)
                        dsimp only [vivSiftCountsSpec, vals, Arg.val]
                        refine ⟨h, { vs with tmp_lits := tmp2' }, R, sz.toNat, hmv,
                          fun a ha => by
                            rcases List.mem_cons.mp ha with rfl | ha
                            · exact hlen'
                            · rw [List.mem_singleton.mp ha]; exact htrl,
                          by grind (instances := 0), hsz_le, by grind (instances := 0), hbd', ?_,
                          fun tmp'' m'' hlen'' hperm'' htail'' hm'' => ?_⟩
                        · simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom,
                            sep_emp]
                          dsimp only [tmp2', v0, vm]
                          rw [← hpk1, ← hpk2]
                          framecalc
                        · simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom,
                            sep_emp] at hm''
                          refine hLoop2 (mIdx - 1#64, tmp'') m'' (by grind (instances := 0))
                            ⟨by grind (instances := 0), hlen'', hperm''.trans hperm',
                             fun j hj1 hj2 => by rw [htail'' j hj1 hj2]; exact htail' j hj1 hj2,
                             sort_perm_lt_bound hlen'' hlen' hsz_le hperm'' hbd', hm''⟩
                · ftactic =>
                    refine hQ tmp2 m2 htmp2_len hperm2 htail2 ?_
                    simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
                    exact hm2

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
