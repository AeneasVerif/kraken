/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_heap_up`
(`Proofs.Factor.kissat_factor_heap_up`)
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

private theorem bv32_sub1_ushr1_toNat {p : BitVec 32} (hp : 0 < p.toNat) :
    ((p - 1#32) >>> 1#32).toNat = (p.toNat - 1) / 2 := by
  have hp_lt := p.isLt
  have hsh : (p - 1#32) >>> 1#32 = (p - 1#32) >>> (1 : Nat) := rfl
  rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
    show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

/-- FrameCalc WP soundness proof for `kissat_factor_heap_up`. -/
public theorem kissat_factor_heap_up_wp (Γ : Env) :
    ∀ a m Q X, factorHeapUpSpec a m Q X →
      Func.wp Γ kissat_factor_heap_up_body a m Q X := by
  rintro ⟨hp, ps, deg, p0, ⟨⟩⟩ m Q X
    ⟨lim, hpa, psa, dg, R, hhpa, hpsa, hdg, hlim, hp0, hok, hm, hQ⟩
  have hl0_lt : (hpa[p0.toNat]'(by omega)).toNat < lim := by
    have h1 := hok p0.toNat (Nat.le_refl _)
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
  let l := hpa[p0.toNat]'(by omega)
  let St := BitVec 32 × List (BitVec 32) × List (BitVec 32)
  let Inv : St → Mem 64 → Prop := fun (p, hpa1, psa1) m1 =>
    p.toNat ≤ p0.toNat ∧ hpa1.length = hpa.length ∧ psa1.length = psa.length ∧
    (∀ i ≤ p0.toNat, ∃ j ≤ p0.toNat, hpa1[i]? = hpa[j]?) ∧
    (∀ i, p0.toNat < i → hpa1[i]? = hpa[i]?) ∧
    (array (t := i32) hp hpa1 ⋆ array (t := i32) ps psa1 ⋆ array (t := i32) deg dg ⋆ R) m1
  unfold Func.wp kissat_factor_heap_up_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state (β := St) (α := St)
        (fun st => (st.1, ())) Inv
        (fun st => (st.1, ())) (fun st => st.1.toNat) Inv ?_ ?_ ?_
      · rintro _ ⟨p, hpa1, psa1⟩ m1 ⟨hp_le, hlen1, hlen2, hsub, hout, hm1⟩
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
                refine ⟨p0.toNat, Nat.le_refl _, ?_⟩
                rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
              · rw [List.getElem?_set_ne (Ne.symm hie)]
                exact hsub i hi
            · rw [List.getElem?_set_ne (by omega)]
              exact hout i hi
      · rintro _ _ ⟨p, hpa1, psa1⟩ m1 hB hL ⟨hp_le, hlen1, hlen2, hsub, hout, hm1⟩
        rw [Blocks.get_here]
        dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hp_pos : 0 < p.toNat := by assumption
              have hpar_n : ((p - 1#32) >>> 1#32).toNat = (p.toNat - 1) / 2 :=
                bv32_sub1_ushr1_toNat hp_pos
              have hpar_lt : ((p - 1#32) >>> 1#32).toNat < p.toNat := by omega
              have hpl_lt :
                  (hpa1[((p - 1#32) >>> 1#32).toNat]'(by omega)).toNat < lim := by
                obtain ⟨j, hj, heq⟩ := hsub ((p - 1#32) >>> 1#32).toNat (by omega)
                have h1 := hok j hj
                rw [← heq, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                exact h1
              sym =>
                fsteps_nogrp
                · ftactic => exact hB (p, hpa1, psa1) m1 ⟨hp_le, hlen1, hlen2, hsub, hout, hm1⟩
                · ftactic =>
                    let par := (p - 1#32) >>> 1#32
                    let pl := hpa1[(p.toNat - 1) / 2]'(by omega)
                    let hpa' := hpa1.set p.toNat pl
                    let psa' := psa1.set pl.toNat p
                    refine hL (par, hpa', psa') _ (by dsimp only [par]; rw [hpar_n]; omega)
                      ⟨by dsimp only [par]; rw [hpar_n]; omega, by simp [hpa', hlen1],
                       by simp [psa', hlen2],
                       fun i hi => ?_,
                       fun i hi => by
                         dsimp only [hpa']
                         rw [List.getElem?_set_ne (by omega)]
                         exact hout i hi,
                       by framecalc⟩
                    by_cases hie : i = p.toNat
                    · subst hie
                      obtain ⟨j, hj, heq⟩ := hsub ((p.toNat - 1) / 2) (by omega)
                      refine ⟨j, hj, ?_⟩
                      dsimp only [hpa', pl]
                      rw [List.getElem?_set_self (by omega), ← heq,
                        List.getElem?_eq_getElem (by omega)]
                    · dsimp only [hpa']
                      rw [List.getElem?_set_ne (Ne.symm hie)]
                      exact hsub i hi
          · ftactic => exact hB (p, hpa1, psa1) m1 ⟨hp_le, hlen1, hlen2, hsub, hout, hm1⟩
      · intro _ _ _ hL
        exact hL (p0, hpa, psa) m ⟨Nat.le_refl _, rfl, rfl, fun i hi => ⟨i, hi, rfl⟩,
          fun _ _ => rfl, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
