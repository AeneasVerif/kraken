/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.VarProShift.Weights`: FrameCalc V2 Proof of `bwen_shf_weights` (`<= std3`)

Verifies `bwen_shf_weights(f, mode, w4_lo, w4_hi)` with zero `maxHeartbeats` overrides and zero
`sorry`: outward-rounded interval weights `[w4_lo[t], w4_hi[t]]` enclosing `shfWeights mode f t`
for `t = 0..3` under both `LINEAR_CLAMP` and `CATMULL_LIN_EXTRAP`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Weights

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem array64_len4_split {p : BitVec 64} {ws : List (BitVec 64)} (hl : ws.length = 4) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       cell64 (p + 16#64) (ws.getD 2 0#64) ⋆ cell64 (p + 24#64) (ws.getD 3 0#64)) := by
  match ws, hl with
  | [a0, a1, a2, a3], _ =>
    simp only [array64, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, sep_emp]
    ac_rfl

private theorem array64_len4_join (p a0 a1 a2 a3 : BitVec 64) :
    (cell64 p a0 ⋆ cell64 (p + 8#64) a1 ⋆ cell64 (p + 16#64) a2 ⋆ cell64 (p + 24#64) a3) =
      array64 p [a0, a1, a2, a3] := by
  have h := array64_len4_split (p := p) (ws := [a0, a1, a2, a3]) rfl
  simpa using h.symm

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
private theorem f64ValRat_half' : f64ValRat (4602678819172646912 : BitVec 64) = (1 : Rat) / 2 :=
  f64ValRat_half
private theorem f64ValRat_one' : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
private theorem f64ValRat_two' : f64ValRat (4611686018427387904 : BitVec 64) = 2 := f64ValRat_two
private theorem f64ValRat_three' : f64ValRat (4613937818241073152 : BitVec 64) = 3 :=
  f64ValRat_three
private theorem f64ValRat_four' : f64ValRat (4616189618054758400 : BitVec 64) = 4 := f64ValRat_four
private theorem f64ValRat_five' : f64ValRat (4617315517961601024 : BitVec 64) = 5 := f64ValRat_five

private theorem f64_ge_zero_of_fcmp {x : BitVec 64} (hx : f64IsFinite x = true)
    (h : fcmpLeaf .ge .d x 0#64 = true) : 0 ≤ f64ValRat x := by
  have h1 := (fcmpLeaf_eq_rat_ge hx f64IsFinite_zero).mp h
  rwa [f64ValRat_zero] at h1

private theorem f64_lt_one_of_fcmp {x : BitVec 64} (hx : f64IsFinite x = true)
    (h : fcmpLeaf .lt .d x 0x3FF0000000000000#64 = true) : f64ValRat x < 1 := by
  have h1 := (fcmpLeaf_eq_rat_lt hx f64IsFinite_one).mp h
  rwa [f64ValRat_one] at h1

private theorem f64_eq_zero_of_fcmp {x : BitVec 64} (hx : f64IsFinite x = true)
    (h : fcmpLeaf .eq .d x 0#64 = true) : f64ValRat x = 0 := by
  have h1 := (fcmpLeaf_eq_rat_eq hx f64IsFinite_zero).mp h
  rwa [f64ValRat_zero] at h1

private theorem catmull_weights_from_chain
    {f f2Lo f2Hi f3Lo f3Hi : Rat}
    {m2Lo s0Lo t0Lo m2Hi s0Hi t0Hi : Rat}
    {m3Lo a1Lo m5Hi t1Lo m3Hi a1Hi m5Lo t1Hi : Rat}
    {m4Lo a2Lo m3cHi t2Lo m4Hi a2Hi m3cLo t2Hi t3Lo t3Hi : Rat}
    {w0Lo w0Hi w1Lo w1Hi w2Lo w2Hi w3Lo w3Hi : Rat}
    (hf0 : 0 ≤ f) (hf2Lo : f2Lo ≤ f * f) (hf2Hi : f * f ≤ f2Hi)
    (hf3Lo : f3Lo ≤ f2Lo * f) (hf3Hi : f2Hi * f ≤ f3Hi)
    (hm2Lo : m2Lo ≤ 2 * f2Lo) (hs0Lo : s0Lo ≤ m2Lo - f) (ht0Lo : t0Lo ≤ s0Lo - f3Hi)
    (hm2Hi : 2 * f2Hi ≤ m2Hi) (hs0Hi : m2Hi - f ≤ s0Hi) (ht0Hi : s0Hi - f3Lo ≤ t0Hi)
    (hm3Lo : m3Lo ≤ 3 * f3Lo) (ha1Lo : a1Lo ≤ 2 + m3Lo) (hm5Hi : 5 * f2Hi ≤ m5Hi)
    (ht1Lo : t1Lo ≤ a1Lo - m5Hi)
    (hm3Hi : 3 * f3Hi ≤ m3Hi) (ha1Hi : 2 + m3Hi ≤ a1Hi) (hm5Lo : m5Lo ≤ 5 * f2Lo)
    (ht1Hi : a1Hi - m5Lo ≤ t1Hi)
    (hm4Lo : m4Lo ≤ 4 * f2Lo) (ha2Lo : a2Lo ≤ f + m4Lo) (hm3cHi : 3 * f3Hi ≤ m3cHi)
    (ht2Lo : t2Lo ≤ a2Lo - m3cHi)
    (hm4Hi : 4 * f2Hi ≤ m4Hi) (ha2Hi : f + m4Hi ≤ a2Hi) (hm3cLo : m3cLo ≤ 3 * f3Lo)
    (ht2Hi : a2Hi - m3cLo ≤ t2Hi)
    (ht3Lo : t3Lo ≤ f3Lo - f2Hi) (ht3Hi : f3Hi - f2Lo ≤ t3Hi)
    (hw0Lo : w0Lo ≤ (1 / 2) * t0Lo) (hw0Hi : (1 / 2) * t0Hi ≤ w0Hi)
    (hw1Lo : w1Lo ≤ (1 / 2) * t1Lo) (hw1Hi : (1 / 2) * t1Hi ≤ w1Hi)
    (hw2Lo : w2Lo ≤ (1 / 2) * t2Lo) (hw2Hi : (1 / 2) * t2Hi ≤ w2Hi)
    (hw3Lo : w3Lo ≤ (1 / 2) * t3Lo) (hw3Hi : (1 / 2) * t3Hi ≤ w3Hi) :
    (w0Lo ≤ shfWeights .catmullLinExtrap f ⟨0, by omega⟩ ∧
      shfWeights .catmullLinExtrap f ⟨0, by omega⟩ ≤ w0Hi) ∧
    (w1Lo ≤ shfWeights .catmullLinExtrap f ⟨1, by omega⟩ ∧
      shfWeights .catmullLinExtrap f ⟨1, by omega⟩ ≤ w1Hi) ∧
    (w2Lo ≤ shfWeights .catmullLinExtrap f ⟨2, by omega⟩ ∧
      shfWeights .catmullLinExtrap f ⟨2, by omega⟩ ≤ w2Hi) ∧
    (w3Lo ≤ shfWeights .catmullLinExtrap f ⟨3, by omega⟩ ∧
      shfWeights .catmullLinExtrap f ⟨3, by omega⟩ ≤ w3Hi) := by
  have hf3a : f2Lo * f ≤ f * f * f := Rat.mul_le_mul_of_nonneg_right hf2Lo hf0
  have hf3b : f * f * f ≤ f2Hi * f := Rat.mul_le_mul_of_nonneg_right hf2Hi hf0
  have hf3Lo' : f3Lo ≤ f * f * f := Rat.le_trans hf3Lo hf3a
  have hf3Hi' : f * f * f ≤ f3Hi := Rat.le_trans hf3b hf3Hi
  dsimp only [shfWeights]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

public theorem bwen_shf_weights_wp {Γ : Env}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenShfWeightsSpec xs m Q X →
      Func.wp Γ bwen_shf_weights_body xs m Q X := by
  intro (fBit, modeBit, wLoPtr, wHiPtr, ()) m Q X ⟨hEarly, hMain⟩
  by_cases hbad : wLoPtr = 0#64 ∨ wHiPtr = 0#64 ∨ 1 < modeBit.toNat
  · have hQ := hEarly hbad
    unfold Func.wp bwen_shf_weights_body
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first
        | exact hQ
        | (have h1 : wLoPtr ≠ 0#64 := by assumption
           have h2 : wHiPtr ≠ 0#64 := by assumption
           have h3 : modeBit.toNat ≤ 1 := by
             have hle : ¬ ((1 : BitVec 64).toNat < modeBit.toNat) := by assumption
             omega
           rcases hbad with rfl | rfl | hgt <;> omega)
  · have hwLoNe : wLoPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hwHiNe : wHiPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hmodeLe : modeBit.toNat ≤ 1 := by
      by_cases hle : modeBit.toNat ≤ 1
      · exact hle
      · exfalso; exact hbad (Or.inr (Or.inr (by omega)))
    obtain ⟨wLo0, wHi0, R, hm, hLoL, hHiL, hPost⟩ := hMain hwLoNe hwHiNe hmodeLe
    rw [array64_len4_split hLoL, array64_len4_split hHiL] at hm
    have hRetFalse : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (m' : Mem 64),
        (cell64 wLoPtr a0 ⋆ cell64 (wLoPtr + 8#64) a1 ⋆ cell64 (wLoPtr + 16#64) a2 ⋆
          cell64 (wLoPtr + 24#64) a3 ⋆
          cell64 wHiPtr b0 ⋆ cell64 (wHiPtr + 8#64) b1 ⋆ cell64 (wHiPtr + 16#64) b2 ⋆
          cell64 (wHiPtr + 24#64) b3 ⋆ R) m' → Q (false, ()) m' := by
      intro a0 a1 a2 a3 b0 b1 b2 b3 m' hm'
      refine hPost false [a0, a1, a2, a3] [b0, b1, b2, b3] m' rfl rfl ?_
        (fun h => absurd h (by decide))
      rw [← array64_len4_join, ← array64_len4_join]
      exact sep_cast hm' (by fperm)
    unfold Func.wp bwen_shf_weights_body
    sym =>
      fsteps_nogrp
      · -- f == 0.0 fast path
        tactic =>
          have hfF : f64IsFinite fBit = true := (f64IsFinite_iff_expMask fBit).mpr (by assumption)
          have hfGe : 0 ≤ f64ValRat fBit := f64_ge_zero_of_fcmp hfF (by assumption)
          have hfLt : f64ValRat fBit < 1 := f64_lt_one_of_fcmp hfF (by assumption)
          have hf0 : f64ValRat fBit = 0 := f64_eq_zero_of_fcmp hfF (by assumption)
          refine hPost true [0#64, 0x3FF0000000000000#64, 0#64, 0#64]
            [0#64, 0x3FF0000000000000#64, 0#64, 0#64] _ rfl rfl ?_ ?_
          · rw [← array64_len4_join, ← array64_len4_join]
            exact sep_cast (by assumption) (by fperm)
          · intro _
            have hmode : ∃ mode : ShiftMode, decodeShiftMode modeBit.toNat = some mode := by
              have h01 : modeBit.toNat = 0 ∨ modeBit.toNat = 1 := by omega
              rcases h01 with h0 | h1
              · exact ⟨.linearClamp, by rw [h0]; rfl⟩
              · exact ⟨.catmullLinExtrap, by rw [h1]; rfl⟩
            obtain ⟨mode, hdecM⟩ := hmode
            obtain ⟨hz0, hz1, hz2, hz3⟩ := shfWeights_zero mode
            refine ⟨hfF, hfGe, hfLt, mode, hdecM, ?_⟩
            intro t; rw [hf0]
            match t with
            | ⟨0, _⟩ =>
              simp only [hz0, List.getD_cons_zero, f64IsFinite_zero, f64ValRat_zero,
                Rat.le_refl, and_self]
            | ⟨1, _⟩ =>
              simp only [hz1, List.getD_cons_succ, List.getD_cons_zero, f64IsFinite_one,
                f64ValRat_one, Rat.le_refl, and_self]
            | ⟨2, _⟩ =>
              simp only [hz2, List.getD_cons_succ, List.getD_cons_zero, f64IsFinite_zero,
                f64ValRat_zero, Rat.le_refl, and_self]
            | ⟨3, _⟩ =>
              simp only [hz3, List.getD_cons_succ, List.getD_cons_zero, f64IsFinite_zero,
                f64ValRat_zero, Rat.le_refl, and_self]
      · -- mode == 0 (LINEAR_CLAMP)
        fcall hSubLo; rename_i olo0 holo0
        fcall hSubHi; rename_i ohi hohi
        fsteps_nogrp
        · ftactic =>
            have hfF : f64IsFinite fBit = true :=
              (f64IsFinite_iff_expMask fBit).mpr (by assumption)
            have hfGe : 0 ≤ f64ValRat fBit := f64_ge_zero_of_fcmp hfF (by assumption)
            have hfLt : f64ValRat fBit < 1 := f64_lt_one_of_fcmp hfF (by assumption)
            have holo0F : f64IsFinite olo0 = true :=
              (f64IsFinite_iff_expMask olo0).mpr (by assumption)
            have hohiF : f64IsFinite ohi = true :=
              (f64IsFinite_iff_expMask ohi).mpr (by assumption)
            have holo0Bd : f64ValRat olo0 ≤ 1 - f64ValRat fBit := by
              have h := (holo0 holo0F).2.2; rwa [f64ValRat_one'] at h
            have hohiBd : 1 - f64ValRat fBit ≤ f64ValRat ohi := by
              have h := (hohi hohiF).2.2; rwa [f64ValRat_one'] at h
            refine wp_join_same (ts := [f64])
              (fun (olo, ()) => f64IsFinite olo = true ∧ f64ValRat olo ≤ 1 - f64ValRat fBit)
              (fun _ (olo, ()) ⟨holoF, holoBd⟩ => by
                sym =>
                  fsteps
                  tactic =>
                    have hm0 : modeBit = 0#64 := by assumption
                    refine hPost true [0#64, olo, fBit, 0#64] [0#64, ohi, fBit, 0#64] _
                      rfl rfl ?_ ?_
                    · rw [← array64_len4_join, ← array64_len4_join]
                      exact sep_cast (by assumption) (by fperm)
                    · intro _
                      refine ⟨hfF, hfGe, hfLt, .linearClamp, by rw [hm0]; rfl, ?_⟩
                      intro t
                      match t with
                      | ⟨0, _⟩ | ⟨3, _⟩ =>
                        simp [shfWeights, f64IsFinite_zero, f64ValRat_zero]
                      | ⟨1, _⟩ =>
                        simpa [shfWeights] using ⟨holoF, hohiF, holoBd, hohiBd⟩
                      | ⟨2, _⟩ =>
                        simp [shfWeights, hfF])
              (fun _ hJ => by
                sym =>
                  fsteps_nogrp
                  · tactic => exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero']; grind⟩
                  · tactic => exact ⟨holo0F, holo0Bd⟩)
        · tactic => exact hRetFalse _ _ _ _ _ _ _ _ _ (sep_cast (by assumption) (by fperm))
        · tactic => exact hRetFalse _ _ _ _ _ _ _ _ _ (sep_cast (by assumption) (by fperm))
      · -- mode == 1 (CATMULL_LIN_EXTRAP)
        fcall hMulLo; rename_i f2Lo0 hf2Lo0
        fcall hMulHi; rename_i f2Hi hf2Hi
        ftactic =>
          have hfF : f64IsFinite fBit = true :=
            (f64IsFinite_iff_expMask fBit).mpr (by assumption)
          have hfGe : 0 ≤ f64ValRat fBit := f64_ge_zero_of_fcmp hfF (by assumption)
          have hfLt : f64ValRat fBit < 1 := f64_lt_one_of_fcmp hfF (by assumption)
          have hm1 : modeBit.toNat = 1 := by
            have hne : modeBit ≠ 0#64 := by assumption
            have : modeBit.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
            omega
          refine wp_join_same (ts := [f64])
            (fun (f2Lo, ()) => f64IsFinite f2Lo = true →
              0 ≤ f64ValRat f2Lo ∧ f64ValRat f2Lo ≤ f64ValRat fBit * f64ValRat fBit)
            (fun _ (f2Lo, ()) hf2LoInv => by
              sym =>
                fsteps_nogrp
                fcall hMulLo; rename_i f3Lo0 hf3Lo0
                fcall hMulHi; rename_i f3Hi hf3Hi
                ftactic =>
                  refine wp_join_same (ts := [f64])
                    (fun (f3Lo, ()) => f64IsFinite f3Lo = true →
                      (f64IsFinite f2Lo = true → f64ValRat f3Lo ≤ f64ValRat f2Lo * f64ValRat fBit))
                    (fun _ (f3Lo, ()) hf3LoInv => by
                      sym =>
                        fsteps_nogrp
                        fcall hMulLo; rename_i m2Lo hm2Lo
                        fcall hSubLo; rename_i s0Lo hs0Lo
                        fcall hSubLo; rename_i t0Lo ht0Lo
                        fcall hMulHi; rename_i m2Hi hm2Hi
                        fcall hSubHi; rename_i s0Hi hs0Hi
                        fcall hSubHi; rename_i t0Hi ht0Hi
                        fcall hMulLo; rename_i m3Lo hm3Lo
                        fcall hAddLo; rename_i a1Lo ha1Lo
                        fcall hMulHi; rename_i m5Hi hm5Hi
                        fcall hSubLo; rename_i t1Lo ht1Lo
                        fcall hMulHi; rename_i m3Hi hm3Hi
                        fcall hAddHi; rename_i a1Hi ha1Hi
                        fcall hMulLo; rename_i m5Lo hm5Lo
                        fcall hSubHi; rename_i t1Hi ht1Hi
                        fcall hMulLo; rename_i m4Lo hm4Lo
                        fcall hAddLo; rename_i a2Lo ha2Lo
                        fcall hMulHi; rename_i m3cHi hm3cHi
                        fcall hSubLo; rename_i t2Lo ht2Lo
                        fcall hMulHi; rename_i m4Hi hm4Hi
                        fcall hAddHi; rename_i a2Hi ha2Hi
                        fcall hMulLo; rename_i m3cLo hm3cLo
                        fcall hSubHi; rename_i t2Hi ht2Hi
                        fcall hSubLo; rename_i t3Lo ht3Lo
                        fcall hSubHi; rename_i t3Hi ht3Hi
                        fsteps_nogrp; fcall hMulLo; rename_i w0Lo hw0Lo
                        fsteps_nogrp; fcall hMulHi; rename_i w0Hi hw0Hi
                        fsteps_nogrp; fcall hMulLo; rename_i w1Lo hw1Lo
                        fsteps_nogrp; fcall hMulHi; rename_i w1Hi hw1Hi
                        fsteps_nogrp; fcall hMulLo; rename_i w2Lo hw2Lo
                        fsteps_nogrp; fcall hMulHi; rename_i w2Hi hw2Hi
                        fsteps_nogrp; fcall hMulLo; rename_i w3Lo hw3Lo
                        fsteps_nogrp; fcall hMulHi; rename_i w3Hi hw3Hi
                        fsteps_nogrp
                        · tactic =>
                            have hw0LoF : f64IsFinite w0Lo = true :=
                              (f64IsFinite_iff_expMask w0Lo).mpr (by assumption)
                            have hw0HiF : f64IsFinite w0Hi = true :=
                              (f64IsFinite_iff_expMask w0Hi).mpr (by assumption)
                            have hw1LoF : f64IsFinite w1Lo = true :=
                              (f64IsFinite_iff_expMask w1Lo).mpr (by assumption)
                            have hw1HiF : f64IsFinite w1Hi = true :=
                              (f64IsFinite_iff_expMask w1Hi).mpr (by assumption)
                            have hw2LoF : f64IsFinite w2Lo = true :=
                              (f64IsFinite_iff_expMask w2Lo).mpr (by assumption)
                            have hw2HiF : f64IsFinite w2Hi = true :=
                              (f64IsFinite_iff_expMask w2Hi).mpr (by assumption)
                            have hw3LoF : f64IsFinite w3Lo = true :=
                              (f64IsFinite_iff_expMask w3Lo).mpr (by assumption)
                            have hw3HiF : f64IsFinite w3Hi = true :=
                              (f64IsFinite_iff_expMask w3Hi).mpr (by assumption)
                            obtain ⟨_, ht0LoF, hw0LoB⟩ := hw0Lo hw0LoF
                            obtain ⟨_, ht0HiF, hw0HiB⟩ := hw0Hi hw0HiF
                            obtain ⟨_, ht1LoF, hw1LoB⟩ := hw1Lo hw1LoF
                            obtain ⟨_, ht1HiF, hw1HiB⟩ := hw1Hi hw1HiF
                            obtain ⟨_, ht2LoF, hw2LoB⟩ := hw2Lo hw2LoF
                            obtain ⟨_, ht2HiF, hw2HiB⟩ := hw2Hi hw2HiF
                            obtain ⟨_, ht3LoF, hw3LoB⟩ := hw3Lo hw3LoF
                            obtain ⟨_, ht3HiF, hw3HiB⟩ := hw3Hi hw3HiF
                            obtain ⟨hf3LoF, hf2HiF, ht3LoB⟩ := ht3Lo ht3LoF
                            obtain ⟨hf3HiF, hf2LoF, ht3HiB⟩ := ht3Hi ht3HiF
                            obtain ⟨hf2Lo0, hf2LoB⟩ := hf2LoInv hf2LoF
                            have hf2HiB := (hf2Hi hf2HiF).2.2
                            have hf3LoB := hf3LoInv hf3LoF hf2LoF
                            have hf3HiB := (hf3Hi hf3HiF).2.2
                            obtain ⟨hs0LoF, _, ht0LoB⟩ := ht0Lo ht0LoF
                            obtain ⟨hm2LoF, _, hs0LoB⟩ := hs0Lo hs0LoF
                            have hm2LoB := (hm2Lo hm2LoF).2.2
                            obtain ⟨hs0HiF, _, ht0HiB⟩ := ht0Hi ht0HiF
                            obtain ⟨hm2HiF, _, hs0HiB⟩ := hs0Hi hs0HiF
                            have hm2HiB := (hm2Hi hm2HiF).2.2
                            obtain ⟨ha1LoF, hm5HiF, ht1LoB⟩ := ht1Lo ht1LoF
                            obtain ⟨_, hm3LoF, ha1LoB⟩ := ha1Lo ha1LoF
                            have hm3LoB := (hm3Lo hm3LoF).2.2
                            have hm5HiB := (hm5Hi hm5HiF).2.2
                            obtain ⟨ha1HiF, hm5LoF, ht1HiB⟩ := ht1Hi ht1HiF
                            obtain ⟨_, hm3HiF, ha1HiB⟩ := ha1Hi ha1HiF
                            have hm3HiB := (hm3Hi hm3HiF).2.2
                            have hm5LoB := (hm5Lo hm5LoF).2.2
                            obtain ⟨ha2LoF, hm3cHiF, ht2LoB⟩ := ht2Lo ht2LoF
                            obtain ⟨_, hm4LoF, ha2LoB⟩ := ha2Lo ha2LoF
                            have hm4LoB := (hm4Lo hm4LoF).2.2
                            have hm3cHiB := (hm3cHi hm3cHiF).2.2
                            obtain ⟨ha2HiF, hm3cLoF, ht2HiB⟩ := ht2Hi ht2HiF
                            obtain ⟨_, hm4HiF, ha2HiB⟩ := ha2Hi ha2HiF
                            have hm4HiB := (hm4Hi hm4HiF).2.2
                            have hm3cLoB := (hm3cLo hm3cLoF).2.2
                            rw [f64ValRat_half'] at hw0LoB hw0HiB hw1LoB hw1HiB
                            rw [f64ValRat_half'] at hw2LoB hw2HiB hw3LoB hw3HiB
                            rw [f64ValRat_two'] at hm2LoB hm2HiB ha1LoB ha1HiB
                            rw [f64ValRat_three'] at hm3LoB hm3HiB hm3cLoB hm3cHiB
                            rw [f64ValRat_four'] at hm4LoB hm4HiB
                            rw [f64ValRat_five'] at hm5LoB hm5HiB
                            obtain ⟨hc0, hc1, hc2, hc3⟩ := catmull_weights_from_chain hfGe
                              hf2LoB hf2HiB hf3LoB hf3HiB
                              hm2LoB hs0LoB ht0LoB hm2HiB hs0HiB ht0HiB
                              hm3LoB ha1LoB hm5HiB ht1LoB hm3HiB ha1HiB hm5LoB ht1HiB
                              hm4LoB ha2LoB hm3cHiB ht2LoB hm4HiB ha2HiB hm3cLoB ht2HiB
                              ht3LoB ht3HiB hw0LoB hw0HiB hw1LoB hw1HiB hw2LoB hw2HiB hw3LoB hw3HiB
                            refine hPost true [w0Lo, w1Lo, w2Lo, w3Lo] [w0Hi, w1Hi, w2Hi, w3Hi] _
                              rfl rfl ?_ ?_
                            · rw [← array64_len4_join, ← array64_len4_join]
                              exact sep_cast (by assumption) (by fperm)
                            · intro _
                              refine ⟨hfF, hfGe, hfLt, .catmullLinExtrap, by rw [hm1]; rfl, ?_⟩
                              intro t
                              match t with
                              | ⟨0, _⟩ => simpa using ⟨hw0LoF, hw0HiF, hc0.1, hc0.2⟩
                              | ⟨1, _⟩ => simpa using ⟨hw1LoF, hw1HiF, hc1.1, hc1.2⟩
                              | ⟨2, _⟩ => simpa using ⟨hw2LoF, hw2HiF, hc2.1, hc2.2⟩
                              | ⟨3, _⟩ => simpa using ⟨hw3LoF, hw3HiF, hc3.1, hc3.2⟩
                        all_goals tactic =>
                          exact hRetFalse _ _ _ _ _ _ _ _ _ (sep_cast (by assumption) (by fperm)))
                    (fun _ hJ => by
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            intro _ hf2F
                            rw [f64ValRat_zero']
                            exact Rat.mul_nonneg (hf2LoInv hf2F).1 hfGe
                        · tactic => intro hf3F _; exact (hf3Lo0 hf3F).2.2))
            (fun _ hJ => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    intro _
                    rw [f64ValRat_zero']
                    exact ⟨Rat.le_refl, Rat.mul_nonneg hfGe hfGe⟩
                · tactic =>
                    intro hf2F
                    have hge : 0 ≤ f64ValRat f2Lo0 := by
                      by_cases h0 : 0 ≤ f64ValRat f2Lo0
                      · exact h0
                      · exfalso
                        have ht := (fcmpLeaf_lt_zero_iff hf2F).mpr (by grind)
                        have hf : fcmpLeaf .lt .d f2Lo0 0#64 = false := by assumption
                        rw [hf] at ht; cases ht
                    exact ⟨hge, (hf2Lo0 hf2F).2.2⟩)
      all_goals tactic =>
        exact hRetFalse _ _ _ _ _ _ _ _ _ (sep_cast (by assumption) (by fperm))

#assert_std3 bwen_shf_weights_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Weights
