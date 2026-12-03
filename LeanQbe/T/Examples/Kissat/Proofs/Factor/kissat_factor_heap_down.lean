/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_heap_down`
(`Proofs.Factor.kissat_factor_heap_down`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

private theorem bv32_shl1_add1_toNat {p : BitVec 32} (hp : p.toNat < 2 ^ 30) :
    ((p <<< 1#32) + 1#32).toNat = 2 * p.toNat + 1 := by
  have hsh : p <<< 1#32 = p <<< (1 : Nat) := rfl
  rw [BitVec.toNat_add, hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

private theorem bv32_shl1_add2_toNat {p : BitVec 32} (hp : p.toNat < 2 ^ 30) :
    (((p <<< 1#32) + 1#32) + 1#32).toNat = 2 * p.toNat + 2 := by
  have hp_lt := p.isLt
  rw [BitVec.toNat_add, bv32_shl1_add1_toNat hp, show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

/-- FrameCalc WP soundness proof for `kissat_factor_heap_down`. -/
public theorem kissat_factor_heap_down_wp (Γ : Env) :
    ∀ a m Q X, factorHeapDownSpec a m Q X →
      Func.wp Γ kissat_factor_heap_down_body a m Q X := by
  rintro ⟨hp, ps, deg, p0, n, ⟨⟩⟩ m Q X
    ⟨lim, hpa, psa, dg, R, hhpa, hpsa, hdg, hlim, hp0, hn, hok, hm, hQ⟩
  have hl0_lt : (hpa[p0.toNat]'(by omega)).toNat < lim := by
    have h1 := hok p0.toNat hp0
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
  let l := hpa[p0.toNat]'(by omega)
  let St := BitVec 32 × List (BitVec 32) × List (BitVec 32)
  let Inv : St → Mem 64 → Prop := fun (p, hpa1, psa1) m1 =>
    p.toNat < n.toNat ∧ hpa1.length = hpa.length ∧ psa1.length = psa.length ∧
    (∀ i < n.toNat, ∃ j < n.toNat, hpa1[i]? = hpa[j]?) ∧
    (∀ i, n.toNat ≤ i → hpa1[i]? = hpa[i]?) ∧
    (array (t := i32) hp hpa1 ⋆ array (t := i32) ps psa1 ⋆ array (t := i32) deg dg ⋆ R) m1
  unfold Func.wp kissat_factor_heap_down_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state (β := St) (α := St)
        (fun st => (st.1, ())) Inv
        (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat) Inv ?_ ?_ ?_
      · rintro _ ⟨p, hpa1, psa1⟩ m1 ⟨hp_lt, hlen1, hlen2, hsub, hout, hm1⟩
        rw [Blocks.get_here]
        dsimp only
        sym =>
          fsteps
          ftactic =>
            let hpa' := hpa1.set p.toNat l
            let psa' := psa1.set l.toNat p
            refine hQ hpa' psa' _ (by simp [hpa', hlen1]) (by simp [psa', hlen2])
              (fun i hi => ?_) (fun i hi => ?_) (by framecalc)
            · by_cases hie : i = p.toNat
              · subst hie
                refine ⟨p0.toNat, hp0, ?_⟩
                rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
              · rw [List.getElem?_set_ne (Ne.symm hie)]
                exact hsub i hi
            · rw [List.getElem?_set_ne (by omega)]
              exact hout i hi
      · rintro _ _ ⟨p, hpa1, psa1⟩ m1 hB hL ⟨hp_lt, hlen1, hlen2, hsub, hout, hm1⟩
        rw [Blocks.get_here]
        dsimp only
        have hlc_n : ((p <<< 1#32) + 1#32).toNat = 2 * p.toNat + 1 :=
          bv32_shl1_add1_toNat (by omega)
        have hrc_n : (((p <<< 1#32) + 1#32) + 1#32).toNat = 2 * p.toNat + 2 :=
          bv32_shl1_add2_toNat (by omega)
        have hlc_gt : p.toNat < ((p <<< 1#32) + 1#32).toNat := by rw [hlc_n]; omega
        have hrc_gt : p.toNat < (((p <<< 1#32) + 1#32) + 1#32).toNat := by rw [hrc_n]; omega
        sym =>
          fsteps_nogrp
          · ftactic => exact hB (p, hpa1, psa1) m1 ⟨hp_lt, hlen1, hlen2, hsub, hout, hm1⟩
          · ftactic =>
              have hlc_lt : ((p <<< 1#32) + 1#32).toNat < n.toNat := by
                rw [hlc_n]; assumption
              have hcl_lt : (hpa1[((p <<< 1#32) + 1#32).toNat]'(by omega)).toNat < lim := by
                obtain ⟨j, hj, heq⟩ := hsub ((p <<< 1#32) + 1#32).toNat hlc_lt
                have h1 := hok j hj
                rw [← heq, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                exact h1
              let JSt := BitVec 32 × BitVec 32
              let JInv : JSt → Mem 64 → Prop := fun (best, _bd) m2 =>
                p.toNat < best.toNat ∧ best.toNat < n.toNat ∧ m2 = m1
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state (ts := [i32, i32]) (α := JSt)
                    (fun (best, bd) => (best, bd, ())) JInv ?_ ?_
                  · rintro _ ⟨best, bd⟩ m2 ⟨hgt, hlt, hm2⟩
                    rcases hm2 with rfl
                    rw [Blocks.get_here]
                    dsimp only
                    have hbl_lt : (hpa1[best.toNat]'(by omega)).toNat < lim := by
                      obtain ⟨j, hj, heq⟩ := hsub best.toNat hlt
                      have h1 := hok j hj
                      rw [← heq, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                      exact h1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hB (p, hpa1, psa1) m2 ⟨hp_lt, hlen1, hlen2, hsub, hout, hm1⟩
                      · ftactic =>
                          let bl := hpa1[best.toNat]'(by omega)
                          let hpa' := hpa1.set p.toNat bl
                          let psa' := psa1.set bl.toNat p
                          refine hL (best, hpa', psa') _ (Nat.sub_lt_sub_left hp_lt hgt)
                            ⟨hlt, by simp [hpa', hlen1], by simp [psa', hlen2],
                             fun i hi => ?_,
                             fun i hi => by
                               dsimp only [hpa']
                               rw [List.getElem?_set_ne (by omega)]
                               exact hout i hi,
                             by framecalc⟩
                          by_cases hie : i = p.toNat
                          · subst hie
                            obtain ⟨j, hj, heq⟩ := hsub best.toNat hlt
                            refine ⟨j, hj, ?_⟩
                            dsimp only [hpa', bl]
                            rw [List.getElem?_set_self (by omega), ← heq,
                              List.getElem?_eq_getElem (by omega)]
                          · dsimp only [hpa']
                            rw [List.getElem?_set_ne (Ne.symm hie)]
                            exact hsub i hi
                  · intro _ hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hrc_lt :
                              (((p <<< 1#32) + 1#32) + 1#32).toNat < n.toNat := by
                            rw [hrc_n]; assumption
                          have hrl_lt :
                              (hpa1[(((p <<< 1#32) + 1#32) + 1#32).toNat]'(by omega)).toNat <
                                lim := by
                            obtain ⟨j, hj, heq⟩ :=
                              hsub (((p <<< 1#32) + 1#32) + 1#32).toNat hrc_lt
                            have h1 := hok j hj
                            rw [← heq, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                            exact h1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state (ts := [i32, i32]) (α := JSt)
                                (fun (best, bd) => (best, bd, ())) JInv
                                (fun _ st m2 hst => by rw [Blocks.get_here]; exact hJ st m2 hst) ?_
                              intro _ hJ1
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hJ1 (_, _) m1 ⟨hrc_gt, hrc_lt, rfl⟩
                                · ftactic => exact hJ1 (_, _) m1 ⟨hlc_gt, hlc_lt, rfl⟩
                      · ftactic => exact hJ (_, _) m1 ⟨hlc_gt, hlc_lt, rfl⟩
      · intro _ _ _ hL
        exact hL (p0, hpa, psa) m ⟨hp0, rfl, rfl, fun i hi => ⟨i, hi, rfl⟩, fun _ _ => rfl, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
