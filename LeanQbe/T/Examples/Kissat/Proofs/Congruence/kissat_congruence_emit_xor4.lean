/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor4
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness of `kissat_congruence_emit_xor4`
(`Proofs.Congruence.kissat_congruence_emit_xor4`)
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

public theorem kissat_congruence_emit_xor4_wp (Γ : Env) :
    ∀ a m Q X, congEmitXor4Spec a m Q X →
      Func.wp Γ kissat_congruence_emit_xor4_body a m Q X := by
  rintro ⟨scr_ptr, g_len, x0, x1, x2, x3, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, cur_vars, scr, R, hmax3, _hmax64, hx0, hx1, hx2, hx3, hcv3,
      hglen, _hscr_len, hxor, hseq0, hm0, hQ⟩
  let r0 := x1 &&& ~~~1#32; let r1 := x2 &&& ~~~1#32; let r2 := x3 &&& ~~~1#32
  dsimp only [Func.wp, kissat_congruence_emit_xor4_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := [i32, i32])
          (fun (a0, a1, ()) m1 => m0 = m1 ∧
            (a0, a1) = if r1 < r0 then (r1, r0) else (r0, r1)) ?_ ?_
        · rintro _ ⟨a0, a1, ⟨⟩⟩ m1 ⟨rfl, hp1⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := [i32, i32])
                  (fun (b1, b2, ()) m2 => m0 = m2 ∧
                    (b1, b2) = if r2 < a1 then (r2, a1) else (a1, r2)) ?_ ?_
                · rintro _ ⟨b1, b2, ⟨⟩⟩ m2 ⟨hm2, hp2⟩
                  subst m2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group (ts := [i32, i32])
                          (fun (c0, c1, ()) m3 => m0 = m3 ∧
                            (c0, c1) = if b1 < a0 then (b1, a0) else (a0, b1)) ?_ ?_
                        · rintro _ ⟨c0, c1, ⟨⟩⟩ m3 ⟨hm3, hp3⟩
                          subst m3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i _ pk4 _ _ _ _ pk3 _ _ _ _ pk2 _ _ _ _ pk1 _ _ _ m'
                                  pk0 _ _ hm'
                                subst pk4 pk3 pk2 pk1 pk0
                                have hp_all := sort3_perm r0 r1 r2
                                have hperm : List.Perm [c0, c1, b2] [r0, r1, r2] := by
                                  have h1 : c0 = (if b1 < a0 then (b1, a0) else (a0, b1)).1 :=
                                    congrArg Prod.fst hp3
                                  have h2 : c1 = (if b1 < a0 then (b1, a0) else (a0, b1)).2 :=
                                    congrArg Prod.snd hp3
                                  have h3 : b1 = (if r2 < a1 then (r2, a1) else (a1, r2)).1 :=
                                    congrArg Prod.fst hp2
                                  have h4 : b2 = (if r2 < a1 then (r2, a1) else (a1, r2)).2 :=
                                    congrArg Prod.snd hp2
                                  have h5 : a0 = (if r1 < r0 then (r1, r0) else (r0, r1)).1 :=
                                    congrArg Prod.fst hp1
                                  have h6 : a1 = (if r1 < r0 then (r1, r0) else (r0, r1)).2 :=
                                    congrArg Prod.snd hp1
                                  rw [h1, h2, h3, h4, h5, h6]; exact hp_all
                                obtain ⟨hlen', hpres, hpres_hi, hseq'⟩ := emit_xor4_post hmax3 hcv3
                                  hglen hx0 hx1 hx2 hx3 hxor hseq0 hperm
                                exact hQ _ m' hlen' hpres hpres_hi hseq'
                                  (by simpa [Nat.add_assoc] using hm')
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : b1 < a0 := by bv_alg
                                exact ⟨rfl, by simp [hlt]⟩
                            · ftactic =>
                                have hnlt : ¬ b1 < a0 := by bv_alg
                                exact ⟨rfl, by simp [hnlt]⟩
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : r2 < a1 := by
                          rw [BitVec.lt_def]; dsimp only [r2]
                          rw [BitVec.toNat_and]; exact ‹_›
                        exact ⟨rfl, by simp [hlt]; rfl⟩
                    · ftactic =>
                        have hnlt : ¬ r2 < a1 := by
                          rw [BitVec.lt_def]; dsimp only [r2]
                          rw [BitVec.toNat_and]; exact Nat.not_lt.mpr ‹_›
                        exact ⟨rfl, by simp [hnlt]; rfl⟩
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt : r1 < r0 := by
                  rw [BitVec.lt_def]; dsimp only [r0, r1]
                  rw [BitVec.toNat_and, BitVec.toNat_and]; exact ‹_›
                exact ⟨rfl, by
                  simp only [hlt, ↓reduceIte]
                  simp [r0, r1, show (~~~1#32 : BitVec 32) = 4294967294#32 from by decide]⟩
            · ftactic =>
                have hnlt : ¬ r1 < r0 := by
                  rw [BitVec.lt_def]; dsimp only [r0, r1]
                  rw [BitVec.toNat_and, BitVec.toNat_and]; exact Nat.not_lt.mpr ‹_›
                exact ⟨rfl, by
                  simp only [hnlt, ↓reduceIte]
                  simp [r0, r1, show (~~~1#32 : BitVec 32) = 4294967294#32 from by decide]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
