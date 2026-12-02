/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_has_root_lit
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_has_root_lit`
(`Proofs.Vivify.kissat_vivify_has_root_lit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- WP soundness proof for `kissat_vivify_has_root_lit` against `vivHasL0Spec`. -/
public theorem kissat_vivify_has_root_lit_wp (Γ : Env) :
    ∀ a m Q X, vivHasL0Spec a m Q X →
      Func.wp Γ kissat_vivify_has_root_lit_body a m Q X := by
  rintro ⟨hp, cref, sz, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv, hac, hcv, hal, hlen, ha, href, hng, hsz, hm, hQ⟩
  unfold dimacsBound at hmv hac
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hwf := ha.refs_wf cref.toNat href
  have hbd_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by
    have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  simp only [ArrSet, vivHasL0Arrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc] at hm
  unfold Func.wp kissat_vivify_has_root_lit_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state_pure (ts := [i32]) (α := BitVec 32)
        (fun i => (i, ())) (fun i => sz.toNat - i.toNat) (fun i => i.toNat ≤ sz.toNat)
        (fun J hLoop => by
          sym =>
            fsteps_nogrp
            ftactic => exact Nat.zero_le _)
        (fun J i hi_le hLoop => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              have hi_lt : i.toNat < sz.toNat := by grind (instances := 0)
              have har_idx : cref.toNat + i.toNat + 3 < vs.arena.length := by omega
              have hl_mem : (vs.arena[cref.toNat + i.toNat + 3]'har_idx).toNat ∈
                  arenaClauseLits vs.arena cref.toNat := by
                rw [Dense.arenaClauseLits_mem_iff hbd_ar]
                refine ⟨i.toNat, by omega, ?_⟩
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                congr 1; grind (instances := 0)
              have hl_lt : (vs.arena[cref.toNat + i.toNat + 3]'har_idx).toNat <
                  2 * h.cur_vars.toNat := ha.lits_lt cref.toNat href hng _ hl_mem
              refine wp_join0 (fun m1 => m1 = m)
                (fun _ m1 hm1 => by
                  subst m1; rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic => grind (instances := 0)
                    · ftactic => grind (instances := 0))
                (fun _ hJs => by
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => rfl))

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
