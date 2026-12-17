/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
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
# FrameCalc V2.9 WP Proof of `pm_validate_nst_exts`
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

public theorem hasPriorExtAux_take (bs : List UInt8) (curOff target : Nat) :
    ∀ fuel p, hasPriorExtAux fuel (bs.take curOff) p curOff target =
      hasPriorExtAux fuel bs p curOff target
  | 0, _ => rfl
  | fuel + 1, p => by
    unfold hasPriorExtAux
    by_cases hge : p ≥ curOff
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      by_cases h4 : p + 4 > curOff
      · simp [h4]
      · simp only [h4, ↓reduceIte]
        have hget : ∀ k, k < curOff → (bs.take curOff).getD k 0 = bs.getD k 0 := fun k hk => by
          simp only [List.getD, List.getElem?_take, ite_eq_left hk]
        have het : cwReadU16Nat (bs.take curOff) p = cwReadU16Nat bs p := by
          dsimp only [cwReadU16Nat]
          rw [hget p (by omega), hget (p + 1) (by omega)]
        have hel : cwReadU16Nat (bs.take curOff) (p + 2) = cwReadU16Nat bs (p + 2) := by
          dsimp only [cwReadU16Nat]
          rw [hget (p + 2) (by omega), hget (p + 3) (by omega)]
        rw [het, hel]
        split
        · rfl
        · exact hasPriorExtAux_take bs curOff target fuel _

public theorem hasPriorExtPure_take (bs : List UInt8) (curOff target : Nat) :
    hasPriorExtPure (bs.take curOff) curOff target = hasPriorExtPure bs curOff target :=
  hasPriorExtAux_take bs curOff target curOff 0

public theorem validateNstExtsPureAux_fuel_irrel (bs : List UInt8) :
    ∀ n pos f1 f2, bs.length - pos = n → n ≤ f1 → n ≤ f2 →
      validateNstExtsPureAux f1 bs pos = validateNstExtsPureAux f2 bs pos := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos f1 f2 hn hf1 hf2
    by_cases hge : pos ≥ bs.length
    · cases f1 <;> cases f2 <;> simp [validateNstExtsPureAux, hge]
    · rcases f1 with _ | f1'; · omega
      rcases f2 with _ | f2'; · omega
      simp only [validateNstExtsPureAux, hge, ↓reduceIte]
      split; · rfl
      split; · rfl
      split; · rfl
      split
      · split; · rfl
        exact ih (bs.length - (pos + 4 + cwReadU16Nat bs (pos + 2))) (by omega) _ f1' f2' rfl
          (by omega) (by omega)
      · split
        · split; · rfl
          split; · rfl
          split; · rfl
          exact ih (bs.length - (pos + 4 + cwReadU16Nat bs (pos + 2))) (by omega) _ f1' f2' rfl
            (by omega) (by omega)
        · exact ih (bs.length - (pos + 4 + cwReadU16Nat bs (pos + 2))) (by omega) _ f1' f2' rfl
            (by omega) (by omega)

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `pm_validate_nst_exts` against `pmValidateNstExtsSpec ro`. -/
public theorem pm_validate_nst_exts_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hPrior : Γ.Has "pm_has_prior_ext" (pmHasPriorExtSpec ro)) :
    ∀ a m Q X, pmValidateNstExtsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ pm_validate_nst_exts_body a m Q X := by
  rintro ⟨extsPtr, extsLen, ⟨⟩⟩ m Q X ⟨bs, hbsL, hnoWrap, hbr, hQ⟩
  unfold Func.wpRoInd pm_validate_nst_exts_body
  have hmax : bs.length < 2 ^ 64 := hbsL ▸ extsLen.isLt
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (posBv, ()) mL =>
    mL = m ∧ posBv.toNat ≤ bs.length ∧
    validateNstExtsPureAux (bs.length - posBv.toNat) bs posBv.toNat = validateNstExtsPure bs
  refine wpRoInd_loop_inv Inv (fun (posBv, ()) _ => bs.length - posBv.toNat)
    (fun J hJ => ?_) (fun J (posBv, ()) mL hInv hIH => ?_)
  · sym => fsteps_nogrp; tactic =>
      exact ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
        by simp [validateNstExtsPure]⟩
  · rcases hInv with ⟨rfl, hposLe, hEq⟩
    dsimp only [Blocks.get_here]
    by_cases hlt : posBv.toNat < bs.length
    · have hfuel : bs.length - posBv.toNat = (bs.length - posBv.toNat - 1) + 1 := by omega
      rw [hfuel] at hEq
      simp only [validateNstExtsPureAux, show ¬ (posBv.toNat ≥ bs.length) by omega, ↓reduceIte]
        at hEq
      have hpos4Nat : (posBv + (4 : BitVec 64)).toNat = posBv.toNat + 4 := by
        rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      by_cases h4 : posBv.toNat + 4 > bs.length
      · rw [ite_eq_left h4] at hEq
        have hres : validateNstExtsPure bs = -50 := hEq.symm
        rw [hres] at hQ
        sym => fsteps_nogrp; all_goals tactic =>
          first | exact hQ | (rw [hpos4Nat] at *; omega) | omega
      · rw [ite_eq_right h4] at hEq
        have hpBvEq : posBv = BitVec.ofNat 64 posBv.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        sym =>
          fsteps_nogrp
          all_goals (try (tactic => exfalso; omega))
          ftactic =>
            refine call_pm_read_u16 hU16 hbr (off := posBv.toNat) (by omega) hmax
              (by dsimp only [Arg.val]; rw [← hpBvEq]) ?_
            have hp2Bv : extsPtr + posBv + (2 : BitVec 64) =
                extsPtr + BitVec.ofNat 64 (posBv.toNat + 2) := by
              rw [BitVec.add_assoc]; rfl
            sym =>
              fsteps_nogrp; ftactic =>
                refine call_pm_read_u16 hU16 hbr (off := posBv.toNat + 2) (by omega) hmax
                  (by dsimp only [Arg.val]; exact hp2Bv) ?_
                let etBv := pmReadU16Bv (bs.getD posBv.toNat 0) (bs.getD (posBv.toNat + 1) 0)
                have hetNat : etBv.toNat = cwReadU16Nat bs posBv.toNat := pmReadU16Bv_toNat _ _
                obtain ⟨helNat, helLt⟩ := bv64_zext16_pmU16_lt bs (posBv.toNat + 2)
                let el := cwReadU16Nat bs (posBv.toNat + 2)
                have hnextNat : (posBv + (4 : BitVec 64) + BitVec.setWidth 64
                    (pmReadU16Bv (bs.getD (posBv.toNat + 2) 0)
                      (bs.getD (posBv.toNat + 2 + 1) 0))).toNat = posBv.toNat + 4 + el := by
                  rw [BitVec.toNat_add, hpos4Nat, helNat, Nat.mod_eq_of_lt (by omega)]
                by_cases hoob : posBv.toNat + 4 + el > bs.length
                · rw [ite_eq_left hoob] at hEq
                  have hres : validateNstExtsPure bs = -50 := hEq.symm
                  rw [hres] at hQ
                  sym => fsteps_nogrp; all_goals tactic =>
                    first | exact hQ | (rw [hnextNat] at *; omega) | omega
                · rw [ite_eq_right hoob] at hEq
                  sym =>
                    fsteps_nogrp
                    all_goals (try (tactic => exfalso; omega))
                    ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hPrior _ _ _ _ ?_)
                      dsimp only [pmHasPriorExtSpec, vals, Arg.val]
                      refine ⟨bs.take posBv.toNat,
                        List.length_take_of_le hposLe, by omega,
                        bytesReadable_take posBv.toNat (by omega) hbr, ?_⟩
                      rw [hasPriorExtPure_take, hetNat]
                      by_cases hdup : hasPriorExtPure bs posBv.toNat (cwReadU16Nat bs posBv.toNat) =
                          true
                      · rw [hdup] at hEq ⊢; simp only [↓reduceIte] at hEq ⊢
                        have hres : validateNstExtsPure bs = -47 := hEq.symm
                        rw [hres] at hQ
                        sym => fsteps_nogrp; all_goals tactic => first | exact hQ | omega
                      · have hdupF : hasPriorExtPure bs posBv.toNat (cwReadU16Nat bs posBv.toNat) =
                            false := Bool.eq_false_iff.mpr hdup
                        rw [hdupF] at hEq ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢
                        have hstepNext : ∀ (_ : validateNstExtsPureAux (bs.length - posBv.toNat - 1)
                            bs (posBv.toNat + 4 + el) = validateNstExtsPure bs),
                            J (posBv + (4 : BitVec 64) + BitVec.setWidth 64
                              (pmReadU16Bv (bs.getD (posBv.toNat + 2) 0)
                                (bs.getD (posBv.toNat + 2 + 1) 0)), ()) mL := by
                          intro hEqN
                          refine hIH _ mL (by dsimp only; rw [hnextNat]; omega)
                            ⟨rfl, by rw [hnextNat]; omega, ?_⟩
                          rw [hnextNat,
                            validateNstExtsPureAux_fuel_irrel bs
                              (bs.length - (posBv.toNat + 4 + el)) _ _ (bs.length - posBv.toNat - 1)
                              rfl (Nat.le_refl _) (by omega)]
                          exact hEqN
                        -- Step past `pm_has_prior_ext == 0` and join after `0x2a`/`0x3e` checks
                        sym =>
                          fstep; fstep; fstep; fstep
                          ftactic =>
                            refine FC.Head.wpRoInd_join_group
                              (fun (_ : Tup Val []) m_in =>
                                m_in = mL ∧
                                validateNstExtsPureAux (bs.length - posBv.toNat - 1)
                                  bs (posBv.toNat + 4 + el) = validateNstExtsPure bs) ?_ ?_
                            · rintro _ ⟨⟩ m_in ⟨rfl, hEqN⟩
                              sym => fsteps_nogrp; tactic => exact hstepNext hEqN
                            · intro Jc hJc
                              by_cases h2a : cwReadU16Nat bs posBv.toNat = 0x002a
                              · have h2aB : (cwReadU16Nat bs posBv.toNat == 0x002a) = true :=
                                  beq_iff_eq.mpr h2a
                                rw [h2aB] at hEq; simp only [↓reduceIte] at hEq
                                have het32 : BitVec.setWidth 32 etBv = 0x002a#32 := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [bv_zext_toNat (by decide : 16 ≤ 32), hetNat, h2a]; rfl
                                by_cases hel4 : el = 4
                                · rw [show (el != 4) = false by simp [hel4]] at hEq
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                                  have helBv4 : BitVec.setWidth 64
                                      (pmReadU16Bv (bs.getD (posBv.toNat + 2) 0)
                                        (bs.getD (posBv.toNat + 2 + 1) 0)) = 4#64 :=
                                    BitVec.eq_of_toNat_eq (by rw [helNat]; exact hel4)
                                  sym => fsteps_nogrp; all_goals tactic =>
                                    first
                                    | exact ⟨rfl, hEq⟩
                                    | exact absurd het32 ‹_›
                                    | exact absurd helBv4 ‹_›
                                · rw [show (el != 4) = true by simp [hel4]] at hEq
                                  simp only [↓reduceIte] at hEq
                                  have hres : validateNstExtsPure bs = -50 := hEq.symm
                                  rw [hres] at hQ
                                  have helNe4 : BitVec.setWidth 64
                                      (pmReadU16Bv (bs.getD (posBv.toNat + 2) 0)
                                        (bs.getD (posBv.toNat + 2 + 1) 0)) ≠ 4#64 := fun h =>
                                    hel4 (by dsimp only [el]; rw [← helNat, h]; rfl)
                                  sym => fsteps_nogrp; all_goals tactic =>
                                    first
                                    | exact hQ
                                    | exact absurd het32 ‹_›
                                    | exact absurd ‹_› helNe4
                              · have h2aB : (cwReadU16Nat bs posBv.toNat == 0x002a) = false :=
                                  beq_eq_false_iff_ne.mpr h2a
                                rw [h2aB] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                                have hetNe2a : BitVec.setWidth 32 etBv ≠ 0x002a#32 := fun h =>
                                  h2a (by
                                    have h1 := congrArg BitVec.toNat h
                                    rw [bv_zext_toNat (by decide : 16 ≤ 32), hetNat] at h1
                                    exact h1)
                                by_cases h3e : cwReadU16Nat bs posBv.toNat = 0x003e
                                · have h3eB : (cwReadU16Nat bs posBv.toNat == 0x003e) = true :=
                                    beq_iff_eq.mpr h3e
                                  rw [h3eB] at hEq; simp only [↓reduceIte] at hEq
                                  have het32 : BitVec.setWidth 32 etBv = 0x003e#32 := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [bv_zext_toNat (by decide : 16 ≤ 32), hetNat, h3e]; rfl
                                  by_cases helLt2 : el < 2
                                  · rw [ite_eq_left helLt2] at hEq
                                    have hres : validateNstExtsPure bs = -50 := hEq.symm
                                    rw [hres] at hQ
                                    sym => fsteps_nogrp; all_goals tactic =>
                                      first
                                      | exact hQ
                                      | exact absurd ‹_› hetNe2a
                                      | exact absurd het32 ‹_›
                                      | (exfalso; simp only [helNat] at *; omega)
                                  · rw [ite_eq_right helLt2] at hEq
                                    have hldEd0 : loadVal (roLoadMem ro.mem mL) i8
                                        (extsPtr + posBv + (4 : BitVec 64) +
                                          BitVec.signExtend 64 (0 : Val i32)) =
                                        some (bs.getD (posBv.toNat + 4) 0).toBitVec := by
                                      rw [add_sext0, BitVec.add_assoc]
                                      have ha : posBv + (4 : BitVec 64) =
                                          BitVec.ofNat 64 (posBv.toNat + 4) := by
                                        apply BitVec.eq_of_toNat_eq
                                        rw [hpos4Nat, BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by omega)]
                                      rw [ha]
                                      exact load_byte_getD_of_bytesReadable hbr (by omega) hmax
                                    let flen := (bs.getD (posBv.toNat + 4) 0).toNat
                                    have hflenZ : (BitVec.setWidth 64
                                        (bs.getD (posBv.toNat + 4) 0).toBitVec).toNat = flen := by
                                      rw [bv_zext_toNat (by decide : 8 ≤ 64)]; rfl
                                    have hflenLt : flen < 256 :=
                                      (bs.getD (posBv.toNat + 4) 0).toBitVec.isLt
                                    sym =>
                                      fsteps_nogrp
                                      all_goals (try (tactic =>
                                        first
                                        | exact absurd ‹_› hetNe2a
                                        | exact absurd het32 ‹_›
                                        | (exfalso; simp only [helNat] at *; omega)))
                                      ftactic =>
                                        refine FC.Head.head_wpRoInd_load rfl hldEd0 ?_
                                        by_cases hfBad : flen = 0 ∨ 1 + flen ≠ el
                                        · have hbfT : (flen == 0 || (1 + flen != el)) = true := by
                                            rcases hfBad with h0 | hne
                                            · simp [h0]
                                            · simp [hne]
                                          rw [hbfT] at hEq; simp only [↓reduceIte] at hEq
                                          have hres : validateNstExtsPure bs = -50 := hEq.symm
                                          rw [hres] at hQ
                                          sym => fsteps_nogrp; all_goals tactic =>
                                            first
                                            | exact hQ
                                            | (exfalso; rcases hfBad with h0 | hne <;>
                                                simp only [hflenZ, helNat, BitVec.toNat_add] at *
                                                <;> omega)
                                        · rcases not_or.mp hfBad with ⟨hfNz, hfEq⟩
                                          have hfEq' : 1 + flen = el := Classical.not_not.mp hfEq
                                          have hbfF : (flen == 0 || (1 + flen != el)) = false := by
                                            simp [hfNz, hfEq']
                                          rw [hbfF] at hEq
                                          simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                                          have hldLast : loadVal (roLoadMem ro.mem mL) i8
                                              (extsPtr + posBv + (4 : BitVec 64) +
                                                BitVec.setWidth 64
                                                  (bs.getD (posBv.toNat + 4) 0).toBitVec) =
                                              some (bs.getD (posBv.toNat + 4 + flen)
                                                0).toBitVec := by
                                            rw [BitVec.add_assoc, BitVec.add_assoc]
                                            have ha : posBv + (4 : BitVec 64) +
                                                BitVec.setWidth 64
                                                  (bs.getD (posBv.toNat + 4) 0).toBitVec =
                                                BitVec.ofNat 64 (posBv.toNat + 4 + flen) := by
                                              apply BitVec.eq_of_toNat_eq
                                              rw [BitVec.toNat_add, hpos4Nat, hflenZ,
                                                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                            rw [← BitVec.add_assoc posBv, ha]
                                            exact load_byte_getD_of_bytesReadable hbr
                                              (by omega) hmax
                                          sym =>
                                            fsteps_nogrp
                                            all_goals (try (tactic =>
                                              (exfalso;
                                                simp only [hflenZ, helNat, BitVec.toNat_add] at *;
                                                omega)))
                                            ftactic =>
                                              refine FC.Head.head_wpRoInd_load rfl hldLast ?_
                                              by_cases hlast0 :
                                                  bs.getD (posBv.toNat + 4 + flen) 0 = 0
                                              · rw [beq_iff_eq.mpr hlast0] at hEq
                                                simp only [↓reduceIte] at hEq
                                                have hres : validateNstExtsPure bs = -47 := hEq.symm
                                                rw [hres] at hQ
                                                have hb0 :
                                                    (bs.getD (posBv.toNat + 4 + flen)
                                                      0).toBitVec = 0#8 := by
                                                  rw [hlast0]; rfl
                                                sym => fsteps_nogrp; all_goals tactic =>
                                                  first
                                                  | exact hQ
                                                  | (exfalso; rw [hb0] at *; bv_omega)
                                              · rw [beq_eq_false_iff_ne.mpr hlast0] at hEq
                                                simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                                                have hbNz :
                                                    (bs.getD (posBv.toNat + 4 + flen)
                                                      0).toBitVec ≠ 0#8 :=
                                                  fun h => hlast0 (UInt8.eq_of_toBitVec_eq h)
                                                sym => fsteps_nogrp; all_goals tactic =>
                                                  first
                                                  | exact ⟨rfl, hEq⟩
                                                  | (exfalso; exact hbNz (by bv_omega))
                                · have h3eB : (cwReadU16Nat bs posBv.toNat == 0x003e) = false :=
                                    beq_eq_false_iff_ne.mpr h3e
                                  rw [h3eB] at hEq
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                                  have hetNe3e : BitVec.setWidth 32 etBv ≠ 0x003e#32 := fun h =>
                                    h3e (by
                                      have h1 := congrArg BitVec.toNat h
                                      rw [bv_zext_toNat (by decide : 16 ≤ 32), hetNat] at h1
                                      exact h1)
                                  sym => fsteps_nogrp; all_goals tactic =>
                                    first
                                    | exact ⟨rfl, hEq⟩
                                    | exact absurd ‹_› hetNe2a
                                    | exact absurd ‹_› hetNe3e
    · have hposEq : posBv.toNat = bs.length := by omega
      rw [hposEq, Nat.sub_self] at hEq
      simp only [validateNstExtsPureAux, Nat.le_refl, ↓reduceIte] at hEq
      have hres : validateNstExtsPure bs = 1 := hEq.symm
      rw [hres] at hQ
      sym => fsteps_nogrp; all_goals tactic => first | exact hQ | omega

#assert_std3 hasPriorExtAux_take
#assert_std3 hasPriorExtPure_take
#assert_std3 validateNstExtsPureAux_fuel_irrel
#assert_std3 pm_validate_nst_exts_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
