/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_def_kitten_backtrack_fallback`
(`Proofs.Definition.kissat_def_kitten_backtrack_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def BtKeep (kbuf kb : List (BitVec 32)) : Prop :=
  kb.length = kbuf.length ∧
  ∀ idx < kbuf.length, idx ≠ 3 → idx ≠ 4 → idx ≠ 5 → idx ≠ 6 → idx ≠ 10 →
    (idx < 32 ∨ 160 ≤ idx) → (idx < 608 ∨ 736 ≤ idx) → kb[idx]? = kbuf[idx]?

private theorem btKeep_set {kbuf kb : List (BitVec 32)} (hk : BtKeep kbuf kb)
    {i : Nat}
    (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 10 ∨ (32 ≤ i ∧ i < 160) ∨ (608 ≤ i ∧ i < 736))
    (x : BitVec 32) :
    BtKeep kbuf (kb.set i x) :=
  ⟨List.length_set.trans hk.1, fun idx hidx h3 h4 h5 h6 h10 ha hb => by
    rw [List.getElem?_set_ne (by
      rcases hi with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]
    exact hk.2 idx hidx h3 h4 h5 h6 h10 ha hb⟩

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_backtrack_fallback`. -/
public theorem kissat_def_kitten_backtrack_fallback_wp (Γ : Env) :
    ∀ a m Q X, defKittenBacktrackFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_fallback_body a m Q X := by
  rintro ⟨pk, target_lvl, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hlen, hm0, hQ⟩
  unfold k6Fixed at hlen
  unfold khLvl khProp khTrlEnd khUnass khQsearch at hQ
  unfold Func.wp kissat_def_kitten_backtrack_fallback_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ _ _ => rfl) hm0
    · ftactic =>
        simp only [Nat.reduceDiv, Nat.zero_div] at *
        have hnv : kbuf[0].toNat ≤ 64 := by bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
              (fun te => (te, ())) (fun te => te.toNat ≤ 64) ?_ ?_
            · intro _ te hte
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                    (fun bs => (bs, ())) (fun _ => True) ?_ ?_
                  · intro _ bs _
                    rw [Blocks.get_here]; dsimp only
                    let LpInv (st : BitVec 32 × BitVec 32 × List (BitVec 32)) (m : Mem 64) :
                        Prop :=
                      BtKeep kbuf st.2.2 ∧ st.1.toNat ≤ 64 ∧ (array (t := i32) pk st.2.2 ⋆ R) m
                    refine wp_while_break_state (brkTs := [i32, i32]) (lpTs := [i32, i32])
                      (fun st => (st.1, st.2.1, ())) LpInv
                      (fun st => (st.1, st.2.1, ())) (fun st => st.1.toNat) LpInv ?_ ?_ ?_
                    · rintro _ ⟨te_b, _bs_b, kbb⟩ mb ⟨hkb, hte_b, hmb⟩
                      rw [Blocks.get_here]; dsimp only
                      have hkb_l := hkb.1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state0 (α := List (BitVec 32))
                            (fun kbj mj => BtKeep kbuf kbj ∧ (array (t := i32) pk kbj ⋆ R) mj)
                            ?_ ?_
                          · intro _ kbj mj ⟨hkj, hmj⟩
                            rw [Blocks.get_here]
                            have hkj_l := hkj.1
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hQ _ _ ?_ ?_ (by assumption)
                                · omega
                                · intro idx hi h3 h4 h5 h6 h10 ha hb
                                  subst_eqs
                                  rw [List.getElem?_set_ne (by omega)]
                                  exact hkj.2 idx hi h3 h4 h5 h6 h10 ha hb
                          · intro _ hJp
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine hJp _ _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  exact btKeep_set (btKeep_set hkb (by omega) _) (by omega) _
                              · ftactic =>
                                  refine hJp _ _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  exact btKeep_set hkb (by omega) _
                    · rintro B L ⟨te_l, bs_l, kbl⟩ ml hB hL ⟨hkl, hte_l, hml⟩
                      rw [Blocks.get_here]; dsimp only at *
                      have hkl_l := hkl.1
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hB (te_l, bs_l, kbl) ml ⟨hkl, hte_l, hml⟩
                        · ftactic => exact hB (te_l, bs_l, kbl) ml ⟨hkl, hte_l, hml⟩
                        · ftactic =>
                            have hte_pos : 0 < te_l.toNat := by bv_omega
                            have hsub1 : (te_l - 1#32).toNat = te_l.toNat - 1 :=
                              m7_sub1_toNat hte_pos
                            have hsub352 : (352#32 + te_l - 1#32).toNat = 351 + te_l.toNat := by
                              bv_omega
                            have hsh0 : (kbuf[0] <<< (1 : Nat)).toNat = 2 * kbuf[0].toNat :=
                              m7_shl1_toNat (n := 65) (by omega) (by omega)
                            have hlit_eq : kbl[(352#32 + te_l - 1#32).toNat]'(by bv_omega) =
                                kbl[(2 ^ 32 - 1 % 2 ^ 32 + (352 + te_l.toNat)) % 2 ^ 32]'(by
                                  bv_omega) :=
                              m7_get_congr (by bv_omega) _ _
                            have hlit_lt : (kbl[(352#32 + te_l - 1#32).toNat]'(by bv_omega)).toNat <
                                128 := by
                              have hnot : ¬(kbuf[0] <<< (1 : Nat)).toNat ≤
                                  (kbl[(352#32 + te_l - 1#32).toNat]'(by bv_omega)).toNat := by
                                rw [hlit_eq]; assumption
                              omega
                            have hv_eq := m7_shr1_toNat
                              (kbl[(352#32 + te_l - 1#32).toNat]'(by bv_omega))
                            have hln_lt := m7_xor1_lt (n := 64)
                              (kbl[(352#32 + te_l - 1#32).toNat]'(by bv_omega)) (by omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state1 (t := i32)
                                  (α := BitVec 32 × List (BitVec 32))
                                  (fun x => x.1)
                                  (fun x mj => BtKeep kbuf x.2 ∧
                                    (array (t := i32) pk x.2 ⋆ R) mj) ?_ ?_
                                · rintro _ ⟨bs', kb'⟩ mj ⟨hk', hmj⟩
                                  rw [Blocks.get_here]; dsimp only at *
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hL (te_l - 1#32, bs', kb') mj (by bv_omega)
                                        ⟨hk', by bv_omega, hmj⟩
                                · intro _ hJs
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine hJs (_, _) _ ⟨?_, by assumption⟩
                                        subst_eqs
                                        exact btKeep_set (btKeep_set (btKeep_set
                                          (btKeep_set (btKeep_set (btKeep_set hkl
                                            (by bv_omega) _) (by bv_omega) _)
                                            (by bv_omega) _) (by bv_omega) _)
                                            (by omega) _) (by omega) _
                                    · ftactic =>
                                        refine hJs (bs_l, _) _ ⟨?_, by assumption⟩
                                        subst_eqs
                                        exact btKeep_set (btKeep_set (btKeep_set
                                          (btKeep_set (btKeep_set hkl
                                            (by bv_omega) _) (by bv_omega) _)
                                            (by bv_omega) _) (by bv_omega) _)
                                            (by omega) _
                        · ftactic => exact hB (te_l, bs_l, kbl) ml ⟨hkl, hte_l, hml⟩
                    · intro _ _ _ hL
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL (te, bs, kbuf) m0
                            ⟨⟨rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩, hte, hm0⟩
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic => trivial
                      · ftactic => trivial
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => decide
                · ftactic => bv_omega

end LeanQbe.T.Examples.Kissat.Proofs.Definition
