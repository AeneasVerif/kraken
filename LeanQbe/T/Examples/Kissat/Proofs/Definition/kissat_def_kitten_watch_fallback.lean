/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join

/-!
# WP Soundness Proof for `kissat_def_kitten_watch_fallback`
(`Proofs.Definition.kissat_def_kitten_watch_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_watch_fallback`. -/
public theorem kissat_def_kitten_watch_fallback_wp (Γ : Env) :
    ∀ a m Q X, defKittenWatchFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_fallback_body a m Q X := by
  rintro ⟨pk, cid, l0, l1, sz, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hlen, hm0, hQ⟩
  unfold k6Fixed at hlen
  unfold Func.wp kissat_def_kitten_watch_fallback_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ => rfl) hm0
    · ftactic =>
        have hcid : cid.toNat < 256 := by bv_omega
        have hl0 : l0.toNat < 128 := by bv_omega
        have hl1 : l1.toNat < 128 := by bv_omega
        have hw0 : (cid <<< (1 : Nat)).toNat = 2 * cid.toNat := m7_shl1_toNat hcid (by omega)
        have hw1 : ((cid <<< (1 : Nat)) ||| 1#32).toNat = 2 * cid.toNat + 1 :=
          m7_shl1_or1_toNat hcid (by omega)
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun bf => (bf, ())) (fun _ => True) ?_ ?_
        · intro _ bf _
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hQ _ _ ?_ ?_ (by assumption)
              · omega
              · intro idx _ hrange
                subst_eqs
                repeat rw [List.getElem?_set_ne (by bv_omega)]
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic => trivial
            · ftactic => trivial

end LeanQbe.T.Examples.Kissat.Proofs.Definition
