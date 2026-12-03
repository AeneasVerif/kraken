/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_congruence_find`
(`Proofs.Congruence.kissat_congruence_find`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem congRoot_step {repr : List (BitVec 32)} {f x : Nat}
    (hne : (repr[x]?.getD 0#32).toNat ≠ x) :
    congRoot repr (f + 1) x = congRoot repr f (repr[x]?.getD 0#32).toNat := by
  simp [congRoot, hne]

private theorem congRoot_set_gt {repr : List (BitVec 32)} {nlits p r : Nat}
    (hwf : CongReprWf nlits repr) :
    ∀ {f x : Nat}, x < nlits → x < p →
      congRoot (repr.set p (BitVec.ofNat 32 r)) f x = congRoot repr f x := by
  intro f; induction f with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro x hx hxp
    have hgt : (repr.set p (BitVec.ofNat 32 r))[x]?.getD 0#32 = repr[x]?.getD 0#32 := by
      rw [List.getElem?_set_ne (by omega)]
    simp only [congRoot, hgt]
    split
    · rfl
    · have hle := hwf.2 x hx
      exact ih (by omega) (by omega)

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_find`. -/
public theorem kissat_congruence_find_wp (Γ : Env) :
    ∀ a m Q X, congFindSpec a m Q X →
      Func.wp Γ kissat_congruence_find_body a m Q X := by
  rintro ⟨repr_ptr, l, ⟨⟩⟩ m0 Q X ⟨F_cur, nlits, repr0, R, hinv0, hl_lt, hm0, hQ⟩
  have hlen0 : nlits ≤ repr0.length := hinv0.1.1
  let root := congRoot repr0 (nlits + 1) l.toNat
  unfold Func.wp kissat_congruence_find_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state_pure (ts := [i32]) (α := BitVec 32)
        (fun r => (r, ())) (fun r => r.toNat)
        (fun r => r.toNat < nlits ∧ congRoot repr0 (r.toNat + 1) r.toNat = root ∧
          LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat)
        (fun J hL => hL l ⟨hl_lt,
          congRoot_fuel_ge hinv0.1 hl_lt (by omega) (by omega), LitEquiv.refl _ _⟩)
        (fun J r ⟨hr_lt, hrt_r, heqv_r⟩ ih => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hc
                have hp_ne : repr0[r.toNat]?.getD 0#32 ≠ r := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hc
                have hnxt_le := hinv0.1.2 r.toNat hr_lt
                have hnxt_eq : repr0[r.toNat]'(by omega) = repr0[r.toNat]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hnxt_ne : (repr0[r.toNat]'(by omega)).toNat ≠ r.toNat := fun he => hp_ne (by
                  rw [← hnxt_eq]; exact BitVec.eq_of_toNat_eq he)
                rw [← hnxt_eq] at hnxt_le; omega
            · ftactic =>
                rename_i hc
                have hp_ne : repr0[r.toNat]?.getD 0#32 ≠ r := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hc
                have hnxt_eq : repr0[r.toNat]'(by omega) = repr0[r.toNat]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hnxt_le := hinv0.1.2 r.toNat hr_lt
                have hnxt_ne : (repr0[r.toNat]'(by omega)).toNat ≠ r.toNat := fun he => hp_ne (by
                  rw [← hnxt_eq]; exact BitVec.eq_of_toNat_eq he)
                have hnxt_lt : (repr0[r.toNat]'(by omega)).toNat < r.toNat := by
                  rw [← hnxt_eq] at hnxt_le; omega
                have hrt_n : congRoot repr0 ((repr0[r.toNat]'(by omega)).toNat + 1)
                    (repr0[r.toNat]'(by omega)).toNat = root := by
                  have h1 := congRoot_step (repr := repr0) (f := r.toNat)
                    (fun h => hnxt_ne (hnxt_eq ▸ h))
                  rw [hrt_r, ← hnxt_eq] at h1
                  exact (congRoot_fuel_ge hinv0.1 (by omega) (by omega) (by omega)).trans h1.symm
                have heqv_n : LitEquiv (cnfOfClauses F_cur) l.toNat
                    (repr0[r.toNat]'(by omega)).toNat :=
                  heqv_r.trans (by rw [hnxt_eq]; exact hinv0.2 r.toNat hr_lt)
                exact ⟨by omega, hrt_n, heqv_n⟩
            · ftactic =>
                rename_i hc
                have hfix : (repr0[r.toNat]?.getD 0#32).toNat = r.toNat := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hc]
                have hr_eq_root : r.toNat = root := by rw [← hrt_r, congRoot_eq_of_fixed hfix]
                have hr_le_l : r.toNat ≤ l.toNat := by
                  rw [hr_eq_root]; exact congRoot_le hinv0.1 hl_lt
                let St2 := BitVec 32 × List (BitVec 32)
                refine wp_while_state1 (α := St2) (fun st => st.1) (fun st => st.1.toNat)
                  (fun (p, repr_k) mp =>
                    repr_k.length = repr0.length ∧ p.toNat < nlits ∧
                    CongReprInv F_cur nlits repr_k ∧
                    (repr_k[r.toNat]?.getD 0#32).toNat = r.toNat ∧
                    congRoot repr_k (nlits + 1) p.toNat = r.toNat ∧
                    (array (t := i32) repr_ptr repr_k ⋆ R) mp)
                  (fun J2 hJ2 => hJ2 (l, repr0) m0
                    ⟨rfl, hl_lt, hinv0, hfix, hr_eq_root ▸ rfl, hm0⟩)
                  (fun J2 st mp hst ih2 => by
                    rcases st with ⟨p, repr_k⟩
                    rcases hst with ⟨hlen_k, hp_lt, hinv_k, hfix_r, hrt_p, hmp⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc2 : repr_k[p.toNat]'(by omega) ≠ r := by assumption
                          have hp_ne_r : p.toNat ≠ r.toNat := fun he => hc2 (by
                            have hget : repr_k[p.toNat]'(by omega) =
                                repr_k[r.toNat]?.getD 0#32 := by
                              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                              simp [he]
                            rw [hget]; exact BitVec.eq_of_toNat_eq hfix_r)
                          let nxt := repr_k[p.toNat]'(by omega)
                          have hnxt_eq : nxt = repr_k[p.toNat]?.getD 0#32 := by
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          have hnxt_ne_p : nxt.toNat ≠ p.toNat := fun he => by
                            have hfix_p : (repr_k[p.toNat]?.getD 0#32).toNat = p.toNat := by
                              rw [← hnxt_eq, he]
                            rw [congRoot_eq_of_fixed hfix_p] at hrt_p
                            exact hp_ne_r hrt_p
                          have hnxt_le := hinv_k.1.2 p.toNat hp_lt
                          have hnxt_lt : nxt.toNat < p.toNat := by rw [← hnxt_eq] at hnxt_le; omega
                          let repr_k' := repr_k.set p.toNat r
                          have hinv_k' : CongReprInv F_cur nlits repr_k' := by
                            refine ⟨⟨by simp [repr_k', hlen_k, hlen0], fun x hx => ?_⟩,
                              fun x hx => ?_⟩
                            · by_cases hxp : x = p.toNat
                              · subst hxp; rw [List.getElem?_set_self (by omega), Option.getD_some]
                                rw [← hrt_p]; exact congRoot_le hinv_k.1 hp_lt
                              · rw [List.getElem?_set_ne (Ne.symm hxp)]; exact hinv_k.1.2 x hx
                            · by_cases hxp : x = p.toNat
                              · subst hxp; rw [List.getElem?_set_self (by omega), Option.getD_some]
                                exact (congRoot_litEquiv hinv_k hp_lt).trans (by
                                  rw [hrt_p]; exact LitEquiv.refl _ _)
                              · rw [List.getElem?_set_ne (Ne.symm hxp)]; exact hinv_k.2 x hx
                          have hfix_r' : (repr_k'[r.toNat]?.getD 0#32).toNat = r.toNat := by
                            dsimp only [repr_k']; rw [List.getElem?_set_ne hp_ne_r]; exact hfix_r
                          have hrt_n' : congRoot repr_k' (nlits + 1) nxt.toNat = r.toNat := by
                            have hr_eq_of : BitVec.ofNat 32 r.toNat = r :=
                              BitVec.eq_of_toNat_eq (by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.isLt])
                            rw [show repr_k' = repr_k.set p.toNat (BitVec.ofNat 32 r.toNat) from by
                              simp [repr_k', hr_eq_of]]
                            rw [congRoot_set_gt hinv_k.1 (by omega) hnxt_lt]
                            have hst := congRoot_step (repr := repr_k) (f := nlits)
                              (fun h => hnxt_ne_p (hnxt_eq ▸ h))
                            rw [hrt_p, ← hnxt_eq] at hst
                            exact (congRoot_fuel_ge hinv_k.1 (by omega) (by omega) (by omega)).trans
                              hst.symm
                          exact ih2 (nxt, repr_k') _ (by dsimp only; omega)
                            ⟨by simp [repr_k', hlen_k], by show nxt.toNat < nlits; omega,
                             hinv_k', hfix_r', by simpa [nxt] using hrt_n', by framecalc⟩
                      · ftactic => exact hQ r repr_k mp hlen_k hinv_k hr_le_l hr_lt heqv_r hmp))

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
