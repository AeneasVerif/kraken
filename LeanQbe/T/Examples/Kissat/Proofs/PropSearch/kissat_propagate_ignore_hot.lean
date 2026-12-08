/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.EntryHelpers
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_propagate_ignore_hot`
(`Proofs.PropSearch.kissat_propagate_ignore_hot`)

Verifies `Src.PropSearch.kissat_propagate_ignore_hot_body` against
`Spec.PropSearch.propagateIgnoreHotSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.PropSearch

private theorem kissat_propagate_ignore_hot_body_eq (hp ignore_ref : BitVec 64) :
    @kissat_propagate_ignore_hot_body Val Cont (hp, ignore_ref, ()) =
      propEntryExpr modeIgnore true (Arg.var ignore_ref) hp := by
  c0_ast_rfl

/-- FrameCalc WP soundness proof for `kissat_propagate_ignore_hot`. -/
public theorem kissat_propagate_ignore_hot_wp (Γ : Env)
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hAddTicks : Γ.Has "kissat_add_ticks" addTicksSpec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec) :
    ∀ a m Q X, propagateIgnoreHotSpec a m Q X →
      Func.wp Γ kissat_propagate_ignore_hot_body a m Q X := by
  rintro ⟨hp, ignore_ref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hcw, hwat, hnd, hdm, hm, hQ⟩
  unfold Func.wp
  rw [kissat_propagate_ignore_hot_body_eq]
  exact propEntryExpr_wp hWm (fun _ => hAddTicks) hFlushSlow hFlushWatches hPushOvf hDeact
    hm6 hb hl hcw hwat hnd hdm (fun ht => by cases ht) rfl (Or.inl rfl) (fun _ hf => by cases hf)
    (fun hf => by cases hf) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
