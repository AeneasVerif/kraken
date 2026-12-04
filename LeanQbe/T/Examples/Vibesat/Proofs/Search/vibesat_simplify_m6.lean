/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_simplify
import LeanQbe.T.Examples.Vibesat.Proofs.Lib.Rename

/-!
# FrameCalc WP Soundness Proof for `vibesat_simplify_m6`
(`Vibesat.Proofs.Search.vibesat_simplify_m6`)

Reuses `Kissat.Proofs.Search.kissat_simplify_wp_framed` / `kissat_simplify_wp` directly, since
`vibesat_simplify_m6` has the identical C0 body (`0` legacy `Kissat` Proof imports, `0` hub imports,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Lib

private theorem vibesat_simplify_m6_rel :
    ∀ p, RenameCallRel "kissat_simplify" "kissat_simplify"
      (kissat_simplify_body Val Cont p)
      (vibesat_simplify_m6_body Val Cont p) := by
  intro p
  unfold kissat_simplify_body vibesat_simplify_m6_body
  repeat (first
    | exact RenameCallRel.ret _
    | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _
    | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_)
    | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_
    | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil
    | refine RenameBlocksRel.cons (fun _ => ?_) ?_)

private theorem renameEnv_self (Γ : Env) (s : Sym) : renameEnv Γ s s = Γ := by
  funext f as rs xs m Q X
  by_cases h : f = s
  · simp [renameEnv, h]
  · simp [renameEnv, h]

/-- Frame-parameterized WP soundness proof for `vibesat_simplify_m6`. -/
public theorem vibesat_simplify_m6_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hBack : Γ.Has "kissat_backtrack" (backtrackSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F))
    (hElim : Γ.Has "kissat_eliminate" (eliminateSpecWith F))
    (hCompacting : Γ.Has "kissat_compacting" (prepCompactNeededSpecWith F))
    (hCompact : Γ.Has "kissat_compact" (prepCompactSpecWith F)) :
    ∀ xs m Q X, simplifySpecWith F xs m Q X → Func.wp Γ vibesat_simplify_m6_body xs m Q X := by
  intro xs m Q X hs
  unfold Func.wp
  refine (wp_renameCall (vibesat_simplify_m6_rel xs)).1 ?_
  rw [renameEnv_self]
  exact kissat_simplify_wp_framed Γ F hBack hProbe hElim hCompacting hCompact xs m Q X hs

/-- WP soundness proof for `vibesat_simplify_m6` against `Kissat.Spec.Search.simplifySpec`. -/
public theorem vibesat_simplify_m6_wp (Γ : Env)
    (hBack : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    (hElim : Γ.Has "kissat_eliminate" eliminateSpec)
    (hCompacting : Γ.Has "kissat_compacting" compactNeededSpec)
    (hCompact : Γ.Has "kissat_compact" compactSpec) :
    ∀ xs m Q X, simplifySpec xs m Q X → Func.wp Γ vibesat_simplify_m6_body xs m Q X := by
  intro xs m Q X hs
  unfold Func.wp
  refine (wp_renameCall (vibesat_simplify_m6_rel xs)).1 ?_
  rw [renameEnv_self]
  exact kissat_simplify_wp Γ hBack hProbe hElim hCompacting hCompact xs m Q X hs

end LeanQbe.T.Examples.Vibesat.Proofs.Search
