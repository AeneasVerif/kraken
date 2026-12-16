/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `sh_check_sv_ext`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem shCheckSvExtAux_ge_fuel :
    ∀ fuel1 fuel2 body pos endPos svSeen svVal,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      shCheckSvExtAux fuel1 body pos endPos svSeen svVal =
        shCheckSvExtAux fuel2 body pos endPos svSeen svVal
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, body, pos, endPos, svSeen, svVal, h1, _ => by
    have hge : pos ≥ endPos := by omega
    unfold shCheckSvExtAux
    rw [ite_eq_right (by omega : ¬ (pos < endPos)), ite_eq_left hge]
  | f1 + 1, 0, body, pos, endPos, svSeen, svVal, _, h2 => by
    have hge : pos ≥ endPos := by omega
    unfold shCheckSvExtAux
    rw [ite_eq_left hge, ite_eq_right (by omega : ¬ (pos < endPos))]
  | f1 + 1, f2 + 1, body, pos, endPos, svSeen, svVal, h1, h2 => by
    unfold shCheckSvExtAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      by_cases h4 : pos + 4 > endPos
      · rw [ite_eq_left h4, ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_right h4]
        dsimp only
        by_cases hel : pos + 4 + hsReadU16Nat body (pos + 2) > endPos
        · rw [ite_eq_left hel, ite_eq_left hel]
        · rw [ite_eq_right hel, ite_eq_right hel]
          by_cases het : (hsReadU16Nat body pos == 43) = true
          · rw [ite_eq_left het, ite_eq_left het]
            by_cases hs : svSeen = true
            · rw [ite_eq_left hs, ite_eq_left hs]
            · rw [ite_eq_right hs, ite_eq_right hs]
              by_cases hl2 : (hsReadU16Nat body (pos + 2) != 2) = true
              · rw [ite_eq_left hl2, ite_eq_left hl2]
              · rw [ite_eq_right hl2, ite_eq_right hl2]
                exact shCheckSvExtAux_ge_fuel f1 f2 body _ endPos true _ (by omega) (by omega)
          · rw [ite_eq_right het, ite_eq_right het]
            exact shCheckSvExtAux_ge_fuel f1 f2 body _ endPos svSeen svVal (by omega) (by omega)

/-- `sh_check_sv_ext(body_ptr, pos, end_pos)` pre-scans TLS 1.3 `ServerHello` extensions for a
unique `supported_versions` (`43`) extension with value `0x0304`, returning `1#32` or exact
alert. -/
public theorem sh_check_sv_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro)) :
    ∀ xs m Q X, shCheckSvExtSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ sh_check_sv_ext_body xs m Q X := by
  rintro ⟨bodyPtr, pos0, endPos, ⟨⟩⟩ m Q X ⟨body, hle0, hendLe, hendMax, hbodyMax, hbr, hQ0⟩
  unfold Func.wpRoInd sh_check_sv_ext_body
  let resOf : Except UInt8 Unit → BitVec 32
    | .ok () => 1#32
    | .error al => -BitVec.ofNat 32 al.toNat
  have hQ0' : Q (resOf (shCheckSvExtAux (endPos.toNat - pos0.toNat) body pos0.toNat endPos.toNat
      false 0), ()) m := by
    unfold shCheckSvExtPure at hQ0
    cases h : shCheckSvExtAux (endPos.toNat - pos0.toNat) body pos0.toNat endPos.toNat false 0 with
    | ok u => cases u; rw [h] at hQ0; exact hQ0
    | error al => rw [h] at hQ0; exact hQ0
  let Inv : Tup Val [i8, i16, i64] → Mem 64 → Prop := fun (svSeen, svVal, p, ()) m' =>
    m = m' ∧ p.toNat ≤ endPos.toNat ∧
    (svSeen = 0#8 ∨ svSeen = 1#8) ∧
    Q (resOf (shCheckSvExtAux (endPos.toNat - p.toNat) body p.toNat endPos.toNat
      (svSeen != 0#8) svVal.toNat), ()) m
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_loop_inv (ts := [i8, i16, i64]) Inv
        (fun (_, _, p, ()) _ => endPos.toNat - p.toNat)
        (fun J hJ => ?_) (fun J (svSeen, svVal, p, ()) m' hInv ih => ?_)
      · dsimp only [wpRoInd, Arg.val]
        exact hJ (0#8, 0#16, pos0, ()) m ⟨rfl, hle0, Or.inl rfl, by simpa using hQ0'⟩
      · rcases hInv with ⟨rfl, hpLe, hseen01, hQ⟩
        dsimp only [Blocks.get]
        by_cases hlt : p.toNat < endPos.toNat
        · obtain ⟨rem', hremEq⟩ := Nat.exists_eq_succ_of_ne_zero
            (by omega : endPos.toNat - p.toNat ≠ 0)
          rw [hremEq] at hQ
          unfold shCheckSvExtAux at hQ
          rw [ite_eq_right (by omega : ¬ (p.toNat ≥ endPos.toNat))] at hQ
          have hultT : BitVec.ult p endPos = true := by simp [BitVec.ult, hlt]
          have hp4To : (p + 4#64).toNat = p.toNat + 4 := by
            rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          by_cases h4 : p.toNat + 4 > endPos.toNat
          · rw [ite_eq_left h4] at hQ
            have hgtT : BitVec.ult endPos (p + 4#64) = true := by simp [BitVec.ult, hp4To, h4]
            sym =>
              fsteps_nogrp
              all_goals tactic =>
                first
                | (change Q (-50#32, ()) m; exact hQ)
                | (exfalso; bv_omega)
          · rw [ite_eq_right h4] at hQ
            have h4Le : p.toNat + 4 ≤ endPos.toNat := by omega
            have hofP : BitVec.ofNat 64 p.toNat = p := by simp
            have hofP2 : BitVec.ofNat 64 (p.toNat + 2) = p + 2#64 := by
              rw [BitVec.ofNat_add, hofP]
            have hofP4 : BitVec.ofNat 64 (p.toNat + 4) = p + 4#64 := by
              rw [BitVec.ofNat_add, hofP]
            have hU16_et : ∀ (xs : Tup Val [i64]) P E,
                (xs.1 = bodyPtr + p ∧ P (hsReadU16At body p.toNat, ()) m) →
                Γ "hs_read_u16" [i64] [i16] xs m P E := by
              rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
              exact hU16 _ _ _ _ (by
                rw [← hofP]; exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
            have hU16_el : ∀ (xs : Tup Val [i64]) P E,
                (xs.1 = bodyPtr + p + 2#64 ∧ P (hsReadU16At body (p.toNat + 2), ()) m) →
                Γ "hs_read_u16" [i64] [i16] xs m P E := by
              rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
              rw [BitVec.add_assoc]
              exact hU16 _ _ _ _ (by
                rw [← hofP2]; exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
            sym =>
              fsteps_nogrp
              all_goals (try (tactic => exfalso; bv_omega))
              fcall! hU16_et
              fsteps_nogrp
              fcall! hU16_el
              ftactic =>
                let et := hsReadU16At body p.toNat
                let elBv := hsReadU16At body (p.toNat + 2)
                have hetNat : et.toNat = hsReadU16Nat body p.toNat := hsReadU16At_toNat body p.toNat
                have helNat : elBv.toNat = hsReadU16Nat body (p.toNat + 2) :=
                  hsReadU16At_toNat body (p.toNat + 2)
                have helZ : (BitVec.setWidth 64 elBv).toNat = hsReadU16Nat body (p.toNat + 2) := by
                  rw [bv16_zext64_toNat, helNat]
                have helLt : hsReadU16Nat body (p.toNat + 2) < 65536 := helNat ▸ elBv.isLt
                have hnextTo :
                    (p + 4 + BitVec.setWidth 64 (hsReadU16At body (p.toNat + 2))).toNat =
                    p.toNat + 4 + hsReadU16Nat body (p.toNat + 2) := by
                  change (p + 4#64 + BitVec.setWidth 64 elBv).toNat = _
                  rw [BitVec.toNat_add, hp4To, helZ, Nat.mod_eq_of_lt (by omega)]
                by_cases hel : p.toNat + 4 + hsReadU16Nat body (p.toNat + 2) > endPos.toNat
                · rw [ite_eq_left hel] at hQ
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first | (change Q (-50#32, ()) m; exact hQ) | (exfalso; bv_omega)
                · rw [ite_eq_right hel] at hQ
                  have hfeq_keep := shCheckSvExtAux_ge_fuel rem'
                    (endPos.toNat - (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)))
                    body (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)) endPos.toNat
                    (svSeen != 0#8) svVal.toNat (by omega) (Nat.le_refl _)
                  by_cases het43 : et = 43#16
                  · have het43N : (hsReadU16Nat body p.toNat == 43) = true := by
                      simp [← hetNat, het43]
                    rw [ite_eq_left het43N] at hQ
                    by_cases hs1 : svSeen = 1#8
                    · have hsT : (svSeen != 0#8) = true := by simp [hs1]
                      rw [ite_eq_left hsT] at hQ
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first
                          | (change Q (-47#32, ()) m; exact hQ)
                          | (exfalso; rw [het43, hs1] at *; bv_omega)
                    · have hs0 : svSeen = 0#8 := hseen01.resolve_right hs1
                      have hsF : ¬ ((svSeen != 0#8) = true) := by simp [hs0]
                      rw [ite_eq_right hsF] at hQ
                      by_cases hel2 : elBv = 2#16
                      · have hel2N : hsReadU16Nat body (p.toNat + 2) = 2 := by
                          rw [← helNat, hel2]; decide
                        have hel2F : ¬ ((hsReadU16Nat body (p.toNat + 2) != 2) = true) := by
                          simp [hel2N]
                        rw [ite_eq_right hel2F] at hQ
                        have hU16_sv : ∀ (xs : Tup Val [i64]) P E,
                            (xs.1 = bodyPtr + (p + 4#64) ∧
                              P (hsReadU16At body (p.toNat + 4), ()) m) →
                            Γ "hs_read_u16" [i64] [i16] xs m P E := by
                          rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
                          exact hU16 _ _ _ _ (by
                            rw [← hofP4]
                            exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
                        have hsvNat : (hsReadU16At body (p.toNat + 4)).toNat =
                            hsReadU16Nat body (p.toNat + 4) :=
                          hsReadU16At_toNat body (p.toNat + 4)
                        have hfeq := shCheckSvExtAux_ge_fuel rem'
                          (endPos.toNat - (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)))
                          body (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)) endPos.toNat
                          true (hsReadU16Nat body (p.toNat + 4)) (by omega) (Nat.le_refl _)
                        rw [hfeq] at hQ
                        sym =>
                          fsteps
                          all_goals (try (tactic => exfalso; rw [het43, hs0, hel2] at *; bv_omega))
                          fcall! hU16_sv
                          fsteps
                          · tactic => rw [hnextTo]; omega
                          · tactic =>
                              exact ⟨rfl, by omega, Or.inr rfl, by rw [hnextTo, hsvNat]; exact hQ⟩
                      · have hel2T : (hsReadU16Nat body (p.toNat + 2) != 2) = true := by
                          simp only [bne_iff_ne, ne_eq, ← helNat]
                          intro h; exact hel2 (BitVec.eq_of_toNat_eq (by simpa using h))
                        rw [ite_eq_left hel2T] at hQ
                        sym =>
                          fsteps
                          all_goals tactic =>
                            first
                            | (change Q (-50#32, ()) m; exact hQ)
                            | (exfalso; first
                               | (rw [het43, hs0] at *; bv_omega)
                               | exact hel2 (BitVec.eq_of_toNat_eq (by
                                   have := congrArg BitVec.toNat (‹BitVec.setWidth 64 elBv = 2#64›)
                                   rwa [bv16_zext64_toNat] at this)))
                  · have het43F : ¬ ((hsReadU16Nat body p.toNat == 43) = true) := by
                      simp only [beq_iff_eq, ← hetNat]
                      intro h; exact het43 (BitVec.eq_of_toNat_eq (by simpa using h))
                    rw [ite_eq_right het43F, hfeq_keep] at hQ
                    sym =>
                      fsteps
                      all_goals (try (tactic => exfalso; first
                        | exact het43 ((bv16_zext32_eq_iff et 43#16).mp ‹_›)
                        | bv_omega))
                      · tactic => rw [hnextTo]; omega
                      · tactic => exact ⟨rfl, by omega, hseen01, by rw [hnextTo]; exact hQ⟩
        · have hpeq : p.toNat = endPos.toNat := by omega
          have hrem0 : endPos.toNat - p.toNat = 0 := by omega
          rw [hrem0] at hQ
          unfold shCheckSvExtAux at hQ
          rw [ite_eq_right (by omega : ¬ (p.toNat < endPos.toNat))] at hQ
          by_cases hbad : svSeen = 0#8 ∨ svVal ≠ 0x0304#16
          · have hbadB : (!(svSeen != 0#8) || svVal.toNat != 0x0304) = true := by
              rcases hbad with rfl | hne
              · simp
              · have hneN : svVal.toNat ≠ 0x0304 := fun h =>
                  hne (BitVec.eq_of_toNat_eq (by simpa using h))
                simp [hneN]
            rw [ite_eq_left hbadB] at hQ
            sym =>
              fsteps
              all_goals tactic =>
                first
                | (change Q (-70#32, ()) m; exact hQ)
                | (exfalso; rcases hbad with rfl | hne
                   · bv_omega
                   · exact hne (by bv_omega))
          · have hs1 : svSeen = 1#8 := hseen01.resolve_left (fun h => hbad (Or.inl h))
            have hsv : svVal = 0x0304#16 := Classical.byContradiction fun h => hbad (Or.inr h)
            have hokB : ¬ ((!(svSeen != 0#8) || svVal.toNat != 0x0304) = true) := by
              simp [hs1, hsv]
            rw [ite_eq_right hokB] at hQ
            sym =>
              fsteps
              all_goals tactic =>
                first | exact hQ | (exfalso; subst hs1; subst hsv; bv_omega)

#assert_std3 sh_check_sv_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
