/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join

/-!
# WP Soundness Proof for `kissat_def_kitten_assign_fallback`
(`Proofs.Definition.kissat_def_kitten_assign_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_assign_fallback`. -/
public theorem kissat_def_kitten_assign_fallback_wp (Γ : Env) :
    ∀ a m Q X, defKittenAssignFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_fallback_body a m Q X := by
  rintro ⟨pk, lit, rsn_cid, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hlen, hm0, hQ⟩
  unfold k6Fixed at hlen
  unfold khTrlEnd khUnass at hQ
  unfold Func.wp kissat_def_kitten_assign_fallback_body
  let Keep (kb : List (BitVec 32)) : Prop :=
    kb.length = kbuf.length ∧
    ∀ idx < kbuf.length, idx ≠ 5 → idx ≠ 6 → (idx < 32 ∨ 480 ≤ idx) →
      (idx < 608 ∨ 736 ≤ idx) → kb[idx]? = kbuf[idx]?
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ => rfl) hm0
    · ftactic =>
        have hlit : lit.toNat < 128 := by bv_omega
        have hv : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := m7_shr1_toNat lit
        have hln : (lit ^^^ 1#32).toNat < 128 := m7_xor1_lt (n := 64) lit (by omega)
        have hte : kbuf[5].toNat < 64 := by simp only [Nat.reduceDiv] at *; bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state0 (α := List (BitVec 32))
              (fun kb m => Keep kb ∧ (array (t := i32) pk kb ⋆ R) m) ?_ ?_
            · intro _ kbj mj ⟨hkj, hmj⟩
              rw [Blocks.get_here]; dsimp only
              have hlj := hkj.1
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                    (fun nfl => (nfl, ())) (fun _ => True) ?_ ?_
                  · intro _ nfl _
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hQ _ _ ?_ ?_ (by assumption)
                        · omega
                        · intro idx hi h5 h6 ha hb
                          subst_eqs
                          rw [List.getElem?_set_ne (by bv_omega)]
                          exact hkj.2 idx hi h5 h6 ha hb
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic => trivial
                      · ftactic => trivial
            · intro _ hJ0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine hJ0 _ _ ⟨⟨?_, ?_⟩, by assumption⟩
                    · omega
                    · intro idx _ h5 h6 ha hb
                      subst_eqs
                      repeat rw [List.getElem?_set_ne (by bv_omega)]
                · ftactic =>
                    refine hJ0 _ _ ⟨⟨?_, ?_⟩, by assumption⟩
                    · omega
                    · intro idx _ h5 h6 ha hb
                      subst_eqs
                      repeat rw [List.getElem?_set_ne (by bv_omega)]

end LeanQbe.T.Examples.Kissat.Proofs.Definition
