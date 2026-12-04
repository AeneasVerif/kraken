/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_olit
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_targets
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_commit
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux_olits
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_re_strash
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_exec_hint_op_hybrid
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_run_ctx_hybrid
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_bytes_hybrid
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `ArtBridge` (`Spec.ArtBridge`)

Re-exports all `14` per-function `ArtBridge` contracts matching `Src.ArtBridge.cec_art_fns`
1-to-1 (`0` `Proofs` imports, `0` theorems, `0` `meta import`, `0` ARiSCA imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T

/-- Canonical `14`-row `SpecEntry` table matching `Src.ArtBridge.cec_art_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_art_read_pairs", [i64, i64, i32], [.bool, i32], cecArtReadPairsSpec, true⟩
  , ⟨"cec_art_map_cut", [i64, i32], [.bool, i32], cecArtMapCutSpec, true⟩
  , ⟨"cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32], cecArtBuildConeSpec, true⟩
  , ⟨"cec_art_map_olit", [i64, i64, i64, i32], [.bool], cecArtMapOlitSpec, true⟩
  , ⟨"cec_art_read_targets", [i64, i64, i64, i32], [.bool], cecArtReadTargetsSpec, true⟩
  , ⟨"cec_art_commit", [i64, i64, i64, i32], [], cecArtCommitSpec, true⟩
  , ⟨"cec_check_equiv_art_cut", [i64, i64, i32], [.bool], cecCheckEquivArtCutSpec, true⟩
  , ⟨"cec_art_read_aux", [i64, i64, i32, i32], [.bool, i32], cecArtReadAuxSpec, true⟩
  , ⟨"cec_art_read_aux_olits", [i64, i64, i64, i32, i32, i32], [.bool],
      cecArtReadAuxOlitsSpec, true⟩
  , ⟨"cec_check_equiv_art_cut_aux", [i64, i64, i32], [.bool],
      cecCheckEquivArtCutAuxSpec, true⟩
  , ⟨"cec_re_strash", [i64, i32], [.bool], cecReStrashSpec, true⟩
  , ⟨"cec_exec_hint_op_hybrid", [i64, i64], [.bool], cecExecHintOpHybridSpec, true⟩
  , ⟨"cec_run_ctx_hybrid", [i64, i64], [i64], cecRunCtxHybridSpec, true⟩
  , ⟨"cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64],
      cecCheckBytesHybridSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
