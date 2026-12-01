/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.Compact
import LeanQbe.T.Examples.Kissat.Spec.Compact
import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
import LeanQbe.T.Examples.Kissat.Proof.Compact.ShimB
import LeanQbe.T.Examples.Kissat.Proof.Compact.Cert
import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
import LeanQbe.T.Examples.Kissat.Proofs.Compact
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compacting
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_flush_trail
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_mark_live
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_assign_map
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_record_extend
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_arena
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact

/-!
# Canonical `Compact-B` Certificate & Bridge Verification (`KissatCompactBSpecTest`)

Verifies:
1. Full `13`-function canonical `FrameCalc` hub `Proofs.Compact` (`specs_sigs`, `deps`,
   `Proofs.Compact.cert : SegCert compactDeps Src.Compact.fns Spec.Compact.specs`).
2. Rewired `13`-function legacy segment certificate `Proof.Compact.cert` (`0` legacy `Wp*` imports)
   and all `8` `Proof.Compact.ShimB.*_impl` bridges.
3. All `8` `Compact-B` canonical `Proofs.Compact.*_wp` theorem signatures.
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatCompactBSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. Full 13-Function Certificates & Parity -/

theorem compact_fns_length : Src.Compact.fns.length = 13 := rfl

theorem compact_specs_sigs :
    Spec.Compact.specs.map SpecEntry.sig = Src.Compact.fns.map Fn.sig :=
  Proofs.Compact.specs_sigs

theorem compact_canonical_cert :
    SegCert Proofs.Compact.compactDeps Src.Compact.fns Spec.Compact.specs :=
  Proofs.Compact.cert

theorem compact_legacy_cert :
    SegCert Proof.Compact.deps Src.Compact.fns Proof.Compact.Spec.specs :=
  Proof.Compact.cert

/-! ## 2. Canonical `Compact-B` WP Theorems (`8` Functions) -/

theorem compacting_wp_ok (Γ : Env) :
    ∀ a m Q X, compactNeededSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compacting_body a m Q X :=
  Proofs.Compact.kissat_compacting_wp Γ

theorem compact_flush_trail_wp_ok (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_trail" compactFlushSpec) :
    ∀ a m Q X, compactFlushSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_flush_trail_body a m Q X :=
  Proofs.Compact.kissat_compact_flush_trail_wp Γ hFlush

theorem compact_mark_live_wp_ok (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec) :
    ∀ a m Q X, compactMarkLiveSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_mark_live_body a m Q X :=
  Proofs.Compact.kissat_compact_mark_live_wp Γ hNext

theorem compact_assign_map_wp_ok (Γ : Env) :
    ∀ a m Q X, compactAssignMapSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_assign_map_body a m Q X :=
  Proofs.Compact.kissat_compact_assign_map_wp Γ

theorem compact_record_extend_wp_ok (Γ : Env) :
    ∀ a m Q X, compactRecordExtSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_record_extend_body a m Q X :=
  Proofs.Compact.kissat_compact_record_extend_wp Γ

theorem compact_binaries_wp_ok (Γ : Env) :
    ∀ a m Q X, compactBinsSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_binaries_body a m Q X :=
  Proofs.Compact.kissat_compact_binaries_wp Γ

theorem compact_arena_wp_ok (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" Proofs.Dense.pushWatchSpec) :
    ∀ a m Q X, compactArenaSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_arena_body a m Q X :=
  Proofs.Compact.kissat_compact_arena_wp Γ hNext hPush

theorem compact_wp_ok (Γ : Env)
    (hFl : Γ.Has "kissat_compact_flush_trail" compactFlushSpec)
    (hMk : Γ.Has "kissat_compact_mark_live" compactMarkLiveSpec)
    (hMp : Γ.Has "kissat_compact_assign_map" compactAssignMapSpec)
    (hRe : Γ.Has "kissat_compact_record_extend" compactRecordExtSpec)
    (hBn : Γ.Has "kissat_compact_binaries" compactBinsSpec)
    (hDf : Γ.Has "kissat_defrag_vectors" Proofs.Learn.defragVectorsSpec)
    (hAr : Γ.Has "kissat_compact_arena" compactArenaSpec)
    (hVr : Γ.Has "kissat_compact_variables" compactVarsSpec)
    (hQu : Γ.Has "kissat_compact_queue" compactQueueSpec)
    (hHp : Γ.Has "kissat_compact_heap" compactHeapSpec)
    (hRw : Γ.Has "kissat_rewatch_arena" Proofs.Compact.compactRewatchSpec) :
    ∀ a m Q X, compactSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_body a m Q X :=
  Proofs.Compact.kissat_compact_wp Γ hFl hMk hMp hRe hBn hDf hAr hVr hQu hHp hRw

/-! ## 3. Legacy `ShimB` Bridges (`8` Functions) -/

theorem shimB_compacting_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactNeededSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compacting_body a m Q X :=
  Proof.Compact.ShimB.kissat_compacting_impl Γ

theorem shimB_flush_trail_ok (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_trail" Proof.PropSearch.Spec.flushTrailM6Spec) :
    ∀ a m Q X, Proof.Compact.Spec.compactFlushSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_flush_trail_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_flush_trail_impl Γ hFlush

theorem shimB_mark_live_ok (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactMarkLiveSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_mark_live_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_mark_live_impl Γ hNext

theorem shimB_assign_map_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactAssignMapSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_assign_map_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_assign_map_impl Γ

theorem shimB_record_extend_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactRecordExtSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_record_extend_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_record_extend_impl Γ

theorem shimB_binaries_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactBinsSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_binaries_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_binaries_impl Γ

theorem shimB_arena_ok (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactArenaSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_arena_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_arena_impl Γ hNext hPush

theorem shimB_compact_ok (Γ : Env)
    (hFl : Γ.Has "kissat_compact_flush_trail" Proof.Compact.Spec.compactFlushSpec)
    (hMk : Γ.Has "kissat_compact_mark_live" Proof.Compact.Spec.compactMarkLiveSpec)
    (hMp : Γ.Has "kissat_compact_assign_map" Proof.Compact.Spec.compactAssignMapSpec)
    (hRe : Γ.Has "kissat_compact_record_extend" Proof.Compact.Spec.compactRecordExtSpec)
    (hBn : Γ.Has "kissat_compact_binaries" Proof.Compact.Spec.compactBinsSpec)
    (hDf : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec)
    (hAr : Γ.Has "kissat_compact_arena" Proof.Compact.Spec.compactArenaSpec)
    (hVr : Γ.Has "kissat_compact_variables" Proof.Compact.Spec.compactVarsSpec)
    (hQu : Γ.Has "kissat_compact_queue" Proof.Compact.Spec.compactHeurSpec)
    (hHp : Γ.Has "kissat_compact_heap" Proof.Compact.Spec.compactHeurSpec)
    (hRw : Γ.Has "kissat_rewatch_arena" fullRewatchArenaSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_body a m Q X :=
  Proof.Compact.ShimB.kissat_compact_impl Γ hFl hMk hMp hRe hBn hDf hAr hVr hQu hHp hRw

/-! ## 4. Single-Line `#print axioms` (`<= std3`) -/

#print axioms compact_canonical_cert
#print axioms compact_legacy_cert
#print axioms compacting_wp_ok
#print axioms compact_flush_trail_wp_ok
#print axioms compact_mark_live_wp_ok
#print axioms compact_assign_map_wp_ok
#print axioms compact_record_extend_wp_ok
#print axioms compact_binaries_wp_ok
#print axioms compact_arena_wp_ok
#print axioms compact_wp_ok
#print axioms shimB_compacting_ok
#print axioms shimB_flush_trail_ok
#print axioms shimB_mark_live_ok
#print axioms shimB_assign_map_ok
#print axioms shimB_record_extend_ok
#print axioms shimB_binaries_ok
#print axioms shimB_arena_ok
#print axioms shimB_compact_ok

end LeanQbeTest.T.KissatCompactBSpecTest
