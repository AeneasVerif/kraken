/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.RewatchHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_rewatch_arena_impl`
(`Proofs.Collect.kissat_rewatch_arena_impl`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

public theorem kissat_rewatch_arena_impl_wp (Γ : Env)
    (hRange : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec) :
    ∀ xs m Q X, rewatchArenaImplSpec xs m Q X →
      Func.wp Γ kissat_rewatch_arena_impl_body xs m Q X := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlen, hdst_eq, hdm, hnd, hsrch, hwat_d, hno_lg, hinv, hw, hno, hm, hQ⟩
  dsimp only [Func.wp, kissat_rewatch_arena_impl_body]
  sym =>
    fsteps
    ftactic =>
      refine LeanQbe.T.wp_call_of_spec _ _ ?_
      exact hRange (hp, 0#64, dst, ()) m Q X
        ⟨h, F_cur, vs, R, hb, hlen, Nat.zero_le _, fun hpos => rw_zero_mem_refs hinv hpos,
          hdst_eq, hdm, hnd, hsrch, hwat_d,
          (fun l hl pr hm_lg => by rw [hno_lg l hl] at hm_lg; cases hm_lg),
          hinv, hw, fun r hr _ => hno r hr, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
