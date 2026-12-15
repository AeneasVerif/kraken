/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality
public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Uf
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `vibesat_card_uf_find`
(`Vibesat.Proofs.Cardinality.vibesat_card_uf_find`)

Verifies `vibesat_card_uf_find_body` (root search + iterative two-pass path compression) against
`vibesatCardUfFindSpec` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality
open LeanQbe.T.Examples.Vibesat.Src.Cardinality

/-- FrameCalc WP soundness proof for `vibesat_card_uf_find` against `vibesatCardUfFindSpec`. -/
public theorem vibesat_card_uf_find_wp (Γ : Env) :
    ∀ a m Q X, vibesatCardUfFindSpec a m Q X → Func.wp Γ vibesat_card_uf_find_body a m Q X := by
  rintro ⟨parPtr, x0, ⟨⟩⟩ m Q X ⟨cv, r, par, R, hForest, hParLt, ⟨d0, hReach0⟩, hm, hQ⟩
  have hCvLe : cv ≤ par.length := hForest.1
  have hCvLt : cv < 2 ^ 31 := hForest.2.1
  have hrLt : r < cv := cardUfReach_lt_right hReach0
  let rBv : BitVec 32 := BitVec.ofNat 32 r
  have hrBv_toNat : rBv.toNat = r := by
    dsimp only [rBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let Inv1 : BitVec 32 × Nat → Prop := fun (rc, dc) =>
    CardUfReach cv par rc.toNat r dc
  let Inv2 : BitVec 32 × List (BitVec 32) × Nat → Prop := fun (xc, parC, dc) =>
    parC.length = par.length ∧
    (∀ i, cv ≤ i → parC[i]? = par[i]?) ∧
    CardUfForest cv parC ∧
    (∀ u < cv, parC[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32) ∧
    (∀ u r', u < cv → (CardHasRoot cv parC u r' ↔ CardHasRoot cv par u r')) ∧
    (∀ w rw, w < cv → rw < cv →
      par[w]? = some (BitVec.ofNat 32 rw) →
      par[rw]? = some (BitVec.ofNat 32 rw) →
      parC[w]? = some (BitVec.ofNat 32 rw)) ∧
    CardUfReach cv parC xc.toNat r dc ∧
    (xc = x0 ∨ parC[x0.toNat]? = some rBv)
  unfold Func.wp vibesat_card_uf_find_body
  sym =>
    fsteps_nogrp
    fwhile (proj := fun st : BitVec 32 × Nat => (st.1, ()))
      (μ := fun st => st.2)
      (inv := Inv1)
      (mem := fun _ => array (t := i32) parPtr par)
      (R := R)
    · fsteps_nogrp
      fjump (st := (x0, d0))
      · ftactic => exact hReach0
      · ftactic => exact hm
    · tactic =>
        rename BitVec 32 × Nat => st1
        rename Mem 64 => ml1
        have hReach1 : CardUfReach cv par st1.1.toNat r st1.2 := by assumption
        rcases st1 with ⟨rc, dc⟩
        dsimp only at hReach1 ⊢
        have hrc_lt : rc.toNat < cv := cardUfReach_lt_left hReach1
        have hrc_par : rc.toNat < par.length := by omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hne : par[rc.toNat] ≠ rc := by assumption
              cases hReach1 with
              | refl _ hpar =>
                exfalso
                have hget : par[rc.toNat] = BitVec.ofNat 32 rc.toNat := by
                  rw [List.getElem?_eq_getElem hrc_par] at hpar
                  exact Option.some.inj hpar
                have hof : BitVec.ofNat 32 rc.toNat = rc := by wnf_omega
                exact hne (hget.trans hof)
              | @step _ y _ d' _ hy_lt _ hpar hrest =>
                have hget : par[rc.toNat] = BitVec.ofNat 32 y := by
                  rw [List.getElem?_eq_getElem hrc_par] at hpar
                  exact Option.some.inj hpar
                have hy_toNat : (par[rc.toNat]).toNat = y := by
                  rw [hget, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fjump (st := (par[rc.toNat], d'))
                  · ftactic => omega
                  · ftactic => dsimp only [Inv1]; rw [hy_toNat]; exact hrest
                  · ftactic => fperm
          · ftactic =>
              have heq_r : par[rc.toNat] = rc := by assumption
              have hrc_eq_r : rc = rBv := by
                cases hReach1 with
                | refl _ _ =>
                  apply BitVec.eq_of_toNat_eq; rw [hrBv_toNat]
                | @step _ y _ _ _ hy_lt hne_y hpar _ =>
                  exfalso
                  rw [List.getElem?_eq_getElem hrc_par] at hpar
                  have hy_eq : BitVec.ofNat 32 y = rc := (Option.some.inj hpar).symm.trans heq_r
                  have hyt : y = rc.toNat := by
                    have ht := congrArg BitVec.toNat hy_eq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
                    exact ht
                  exact hne_y hyt
              subst hrc_eq_r
              sym =>
                fsteps_nogrp
                fwhile (proj := fun st : BitVec 32 × List (BitVec 32) × Nat => (st.1, ()))
                  (μ := fun st => st.2.2)
                  (inv := Inv2)
                  (mem := fun st => array (t := i32) parPtr st.2.1)
                  (R := R)
                · fsteps_nogrp
                  fjump (st := (x0, par, d0))
                  · ftactic =>
                      exact ⟨rfl, fun _ _ => rfl, hForest, fun _ _ => Iff.rfl,
                        fun _ _ _ => Iff.rfl, fun _ _ _ _ h _ => h, hReach0, .inl rfl⟩
                  · ftactic => fperm
                · tactic =>
                    rename BitVec 32 × List (BitVec 32) × Nat => st2
                    rename Mem 64 => ml2
                    have hLenC : st2.2.1.length = par.length := by assumption
                    have hTailC : ∀ i, cv ≤ i → st2.2.1[i]? = par[i]? := by assumption
                    have hForC : CardUfForest cv st2.2.1 := by assumption
                    have hSentC : ∀ u < cv,
                        st2.2.1[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32 := by
                      assumption
                    have hRootC : ∀ u r', u < cv →
                        (CardHasRoot cv st2.2.1 u r' ↔ CardHasRoot cv par u r') := by assumption
                    have hFlatC : ∀ w rw, w < cv → rw < cv →
                        par[w]? = some (BitVec.ofNat 32 rw) →
                        par[rw]? = some (BitVec.ofNat 32 rw) →
                        st2.2.1[w]? = some (BitVec.ofNat 32 rw) := by assumption
                    have hReachC : CardUfReach cv st2.2.1 st2.1.toNat r st2.2.2 := by assumption
                    have hX0C : st2.1 = x0 ∨ st2.2.1[x0.toNat]? = some rBv := by assumption
                    rcases st2 with ⟨xc, parC, dc2⟩
                    dsimp only at hLenC hTailC hForC hSentC hRootC hFlatC hReachC hX0C ⊢
                    have hxc_lt : xc.toNat < cv := cardUfReach_lt_left hReachC
                    have hxc_par : xc.toNat < parC.length := by omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hne2 : parC[xc.toNat] ≠ rBv := by assumption
                          cases hReachC with
                          | refl _ hpar =>
                            exfalso
                            have hget : parC[xc.toNat] = rBv := by
                              rw [List.getElem?_eq_getElem hxc_par] at hpar
                              exact Option.some.inj hpar
                            exact hne2 hget
                          | @step _ y _ d' _ hy_lt hne_y hpar hrest =>
                            have hget : parC[xc.toNat] = BitVec.ofNat 32 y := by
                              rw [List.getElem?_eq_getElem hxc_par] at hpar
                              exact Option.some.inj hpar
                            have hy_toNat : (parC[xc.toNat]).toNat = y := by
                              rw [hget, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            have hStep : CardUfReach cv parC xc.toNat r (d' + 1) :=
                              .step hxc_lt hy_lt hne_y hpar hrest
                            obtain ⟨hForN, hSentN, hRootN⟩ := cardUfForest_set_compress hForC hStep
                            have hTailN : ∀ i, cv ≤ i → (parC.set xc.toNat rBv)[i]? = par[i]? := by
                              intro i hi
                              rw [List.getElem?_set_ne (by omega), hTailC i hi]
                            have hReachN : CardUfReach cv (parC.set xc.toNat rBv) y r d' :=
                              cardUfReach_set_compress_tail hCvLt hStep hrest (Nat.le_refl _)
                            have hX0N : (parC.set xc.toNat rBv)[x0.toNat]? = some rBv := by
                              rcases hX0C with rfl | hx0_r
                              · exact List.getElem?_set_self hxc_par
                              · have hxne : xc.toNat ≠ x0.toNat := by
                                  intro heq
                                  rw [← heq, List.getElem?_eq_getElem hxc_par] at hx0_r
                                  exact hne2 (Option.some.inj hx0_r)
                                rw [List.getElem?_set_ne hxne]; exact hx0_r
                            have hFlatN : ∀ w rw, w < cv → rw < cv →
                                par[w]? = some (BitVec.ofNat 32 rw) →
                                par[rw]? = some (BitVec.ofNat 32 rw) →
                                (parC.set xc.toNat rBv)[w]? = some (BitVec.ofNat 32 rw) := by
                              intro w rw hw hrw hpw hprw
                              have hpwC := hFlatC w rw hw hrw hpw hprw
                              have hprwC := hFlatC rw rw hrw hrw hprw hprw
                              have hxne : xc.toNat ≠ w := by
                                intro heq
                                subst heq
                                have hwrw : CardHasRoot cv parC xc.toNat rw := by
                                  by_cases hwr : xc.toNat = rw
                                  · subst hwr; exact ⟨0, .refl hw hpwC⟩
                                  · exact ⟨1, .step hw hrw (Ne.symm hwr) hpwC (.refl hrw hprwC)⟩
                                have heqr : rw = r := cardHasRoot_det hCvLt hwrw ⟨d' + 1, hStep⟩
                                subst heqr
                                rw [List.getElem?_eq_getElem hxc_par] at hpwC
                                exact hne2 (Option.some.inj hpwC)
                              rw [List.getElem?_set_ne hxne]; exact hpwC
                            sym =>
                              fsteps_nogrp
                              fjump (st := (parC[xc.toNat], parC.set xc.toNat rBv, d'))
                              · ftactic => exact Nat.lt_succ_self d'
                              · ftactic =>
                                  refine ⟨by simp [hLenC], hTailN, hForN,
                                    fun u hu => (hSentN u hu).trans (hSentC u hu),
                                    fun u r' hu => (hRootN u r' hu).trans (hRootC u r' hu),
                                    hFlatN,
                                    by rw [hy_toNat]; exact hReachN, .inr hX0N⟩
                              · ftactic =>
                                  rw [← ‹_ = parC.set xc.toNat rBv›]; fperm
                      · ftactic =>
                          have heq2 : parC[xc.toNat] = rBv := by assumption
                          have hx0_done : parC[x0.toNat]? = some rBv := by
                            rcases hX0C with rfl | hx0_r
                            · rw [List.getElem?_eq_getElem hxc_par, heq2]
                            · exact hx0_r
                          exact hQ parC ml2 hLenC hTailC hForC hSentC hRootC hFlatC hx0_done
                            (by assumption)

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
