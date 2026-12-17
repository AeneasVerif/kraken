/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `pm_has_prior_ext`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

public theorem hasPriorExtAux_fuel_irrel (bs : List UInt8) (curOff target : Nat) :
    ∀ n p f1 f2, curOff - p = n → n ≤ f1 → n ≤ f2 →
      hasPriorExtAux f1 bs p curOff target = hasPriorExtAux f2 bs p curOff target := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p f1 f2 hn hf1 hf2
    by_cases hge : p ≥ curOff
    · cases f1 <;> cases f2 <;> simp [hasPriorExtAux, hge, show ¬ (p < curOff) by omega]
    · rcases f1 with _ | f1'; · omega
      rcases f2 with _ | f2'; · omega
      simp only [hasPriorExtAux, hge, ↓reduceIte]
      split; · rfl
      split; · rfl
      exact ih (curOff - (p + 4 + cwReadU16Nat bs (p + 2))) (by omega) _ f1' f2' rfl
        (by omega) (by omega)

/-- WP soundness proof for `pm_has_prior_ext` against `pmHasPriorExtSpec ro`. -/
public theorem pm_has_prior_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro)) :
    ∀ a m Q X, pmHasPriorExtSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ pm_has_prior_ext_body a m Q X := by
  rintro ⟨extsPtr, curOff, et, ⟨⟩⟩ m Q X ⟨bs, hbsL, hnoWrap, hbr, hQ⟩
  unfold Func.wpRoInd pm_has_prior_ext_body
  have hmax : bs.length < 2 ^ 64 := hbsL ▸ curOff.isLt
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (pBv, ()) mL =>
    mL = m ∧ pBv.toNat < curOff.toNat + 65540 ∧
    hasPriorExtAux (curOff.toNat - pBv.toNat) bs pBv.toNat curOff.toNat et.toNat =
      hasPriorExtPure bs curOff.toNat et.toNat
  refine wpRoInd_loop_inv Inv (fun (pBv, ()) _ => curOff.toNat - pBv.toNat)
    (fun J hJ => ?_) (fun J (pBv, ()) mL hInv hIH => ?_)
  · sym => fsteps_nogrp; tactic =>
      exact ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
        by simp [hasPriorExtPure]⟩
  · rcases hInv with ⟨rfl, hpBound, hEq⟩
    dsimp only [Blocks.get_here]
    by_cases hlt : pBv.toNat < curOff.toNat
    · have hultT : BitVec.ult pBv curOff = true := by
        rw [BitVec.ult]; exact decide_eq_true hlt
      have hfuel : curOff.toNat - pBv.toNat = (curOff.toNat - pBv.toNat - 1) + 1 := by omega
      rw [hfuel] at hEq
      simp only [hasPriorExtAux, show ¬ (pBv.toNat ≥ curOff.toNat) by omega, ↓reduceIte] at hEq
      have hp4Nat : (pBv + 4#64).toNat = pBv.toNat + 4 := by
        rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      by_cases h4 : pBv.toNat + 4 > curOff.toNat
      · rw [ite_eq_left h4] at hEq
        have hres : hasPriorExtPure bs curOff.toNat et.toNat = true := hEq.symm
        rw [hres] at hQ; simp only [↓reduceIte] at hQ
        have hugt : BitVec.ult curOff (pBv + 4#64) = true := by
          rw [BitVec.ult, hp4Nat]; exact decide_eq_true h4
        sym => fsteps_nogrp; all_goals tactic => first | exact hQ | (rw [hp4Nat] at *; omega)
      · rw [ite_eq_right h4] at hEq
        have hugtF : BitVec.ult curOff (pBv + 4#64) = false := by
          rw [BitVec.ult, hp4Nat]; exact decide_eq_false (by omega)
        have hpBvEq : pBv = BitVec.ofNat 64 pBv.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        sym =>
          fsteps_nogrp
          ftactic =>
            refine call_pm_read_u16 hU16 hbr (off := pBv.toNat) (by omega) hmax
              (by dsimp only [Arg.val]; rw [← hpBvEq]) ?_
            have hp2Bv : extsPtr + pBv + (2 : BitVec 64) =
                extsPtr + BitVec.ofNat 64 (pBv.toNat + 2) := by
              rw [BitVec.add_assoc]; rfl
            sym =>
              fsteps_nogrp; ftactic =>
                refine call_pm_read_u16 hU16 hbr (off := pBv.toNat + 2) (by omega) hmax
                  (by dsimp only [Arg.val]; exact hp2Bv) ?_
                let etRead := pmReadU16Bv (bs.getD pBv.toNat 0) (bs.getD (pBv.toNat + 1) 0)
                have hetReadNat : etRead.toNat = cwReadU16Nat bs pBv.toNat :=
                  pmReadU16Bv_toNat _ _
                obtain ⟨helNat, helLt⟩ := bv64_zext16_pmU16_lt bs (pBv.toNat + 2)
                by_cases hmatch : cwReadU16Nat bs pBv.toNat = et.toNat
                · have hbeqT : (cwReadU16Nat bs pBv.toNat == et.toNat) = true :=
                    beq_iff_eq.mpr hmatch
                  rw [hbeqT] at hEq; simp only [↓reduceIte] at hEq
                  have hres : hasPriorExtPure bs curOff.toNat et.toNat = true := hEq.symm
                  rw [hres] at hQ; simp only [↓reduceIte] at hQ
                  have heq16 : etRead = et := BitVec.eq_of_toNat_eq (by rw [hetReadNat, hmatch])
                  have heq32 : BitVec.setWidth 32 etRead = BitVec.setWidth 32 et := by
                    rw [heq16]
                  sym => fsteps_nogrp; all_goals tactic =>
                    first | exact hQ | exact absurd heq32 ‹_›
                · have hbeqF : (cwReadU16Nat bs pBv.toNat == et.toNat) = false :=
                    beq_eq_false_iff_ne.mpr hmatch
                  rw [hbeqF] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                  have hne32 : BitVec.setWidth 32 etRead ≠ BitVec.setWidth 32 et := by
                    intro h; apply hmatch
                    have h1 := congrArg BitVec.toNat h
                    rw [bv_zext_toNat (by decide : 16 ≤ 32),
                      bv_zext_toNat (by decide : 16 ≤ 32), hetReadNat] at h1
                    exact h1
                  have hpNextNat : (pBv + (4 : BitVec 64) + BitVec.setWidth 64
                      (pmReadU16Bv (bs.getD (pBv.toNat + 2) 0)
                        (bs.getD (pBv.toNat + 2 + 1) 0))).toNat =
                      pBv.toNat + 4 + cwReadU16Nat bs (pBv.toNat + 2) := by
                    rw [BitVec.toNat_add, show (pBv + (4 : BitVec 64)).toNat = pBv.toNat + 4 from
                      hp4Nat, helNat, Nat.mod_eq_of_lt (by omega)]
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        first
                        | exact absurd ‹_› hne32
                        | (rw [hpNextNat]; omega)
                    · tactic =>
                        first
                        | exact absurd ‹_› hne32
                        | (refine ⟨rfl, by rw [hpNextNat]; omega, ?_⟩
                           rw [hpNextNat,
                             hasPriorExtAux_fuel_irrel bs curOff.toNat et.toNat
                               (curOff.toNat - (pBv.toNat + 4 + cwReadU16Nat bs (pBv.toNat + 2)))
                               _ _ (curOff.toNat - pBv.toNat - 1) rfl (Nat.le_refl _) (by omega)]
                           exact hEq)
    · have hultF : BitVec.ult pBv curOff = false := by
        rw [BitVec.ult]; exact decide_eq_false hlt
      have hge : curOff.toNat ≤ pBv.toNat := Nat.le_of_not_lt hlt
      rw [Nat.sub_eq_zero_of_le hge] at hEq
      simp only [hasPriorExtAux, show ¬ (pBv.toNat < curOff.toNat) by omega, decide_false] at hEq
      have hres : hasPriorExtPure bs curOff.toNat et.toNat = false := hEq.symm
      rw [hres] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      sym => fsteps_nogrp; all_goals tactic => first | exact hQ | omega

#assert_std3 hasPriorExtAux_fuel_irrel
#assert_std3 pm_has_prior_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
