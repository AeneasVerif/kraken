/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness of `kissat_congruence_emit_xor`
(`Proofs.Congruence.kissat_congruence_emit_xor`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

public theorem kissat_congruence_emit_xor_wp (Γ : Env) :
    ∀ a m Q X, congEmitXorSpec a m Q X →
      Func.wp Γ kissat_congruence_emit_xor_body a m Q X := by
  rintro ⟨scr_ptr, g_len, x0, x1, x2, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, cur_vars, scr, R, hmax2, _hmax64, hx0, hx1, hx2, hcv2,
      hglen, _hscr_len, hxor, hseq0, hm0, hQ⟩
  let r0 := x1 &&& ~~~1#32; let r1 := x2 &&& ~~~1#32
  dsimp only [Func.wp, kissat_congruence_emit_xor_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i _ pk1 hpk1 _ _ m1 pk0 hpk0 _ hm1
        subst pk1 pk0
        refine wp_join_group (ts := [i32])
          (fun (s0, ()) ms0 => ms0 = m1 ∧ s0 = if r0 < r1 then r0 else r1) ?_ ?_
        · rintro _ ⟨s0, ⟨⟩⟩ ms0 ⟨rfl, hs0⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m2 pk2 hpk2 _ hm2
                subst pk2
                refine wp_join_group (ts := [i32])
                  (fun (s1, ()) ms1 => ms1 = m2 ∧ s1 = if r0 < r1 then r1 else r0) ?_ ?_
                · rintro _ ⟨s1, ⟨⟩⟩ ms1 ⟨hm1_eq, hs1⟩
                  subst ms1
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i _ pk3 hpk3 _ hm3
                      subst pk3
                      have hperm : List.Perm [s0, s1] [r0, r1] := by
                        subst hs0 hs1
                        split
                        · exact .refl _
                        · exact .swap _ _ _
                      obtain ⟨hlen', hpres, hpres_hi, hseq'⟩ := emit_xor_post hmax2 hcv2 hglen
                        hx0 hx1 hx2 hxor hseq0 hperm
                      exact hQ _ _ hlen' hpres hpres_hi hseq'
                        (by simpa [Nat.add_assoc] using hm3)
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : r0 < r1 := by
                          rw [BitVec.lt_def]; dsimp only [r0, r1]
                          rw [BitVec.toNat_and, BitVec.toNat_and]
                          exact ‹_›
                        exact ⟨rfl, by simp [hlt]; rfl⟩
                    · ftactic =>
                        have hnlt : ¬ r0 < r1 := by
                          rw [BitVec.lt_def]; dsimp only [r0, r1]
                          rw [BitVec.toNat_and, BitVec.toNat_and]
                          exact Nat.not_lt.mpr ‹_›
                        exact ⟨rfl, by simp [hnlt]; rfl⟩
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt : r0 < r1 := by
                  rw [BitVec.lt_def]; dsimp only [r0, r1]
                  rw [BitVec.toNat_and, BitVec.toNat_and]
                  exact ‹_›
                exact ⟨rfl, by simp [hlt]; rfl⟩
            · ftactic =>
                have hnlt : ¬ r0 < r1 := by
                  rw [BitVec.lt_def]; dsimp only [r0, r1]
                  rw [BitVec.toNat_and, BitVec.toNat_and]
                  exact Nat.not_lt.mpr ‹_›
                exact ⟨rfl, by simp [hnlt]; rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
