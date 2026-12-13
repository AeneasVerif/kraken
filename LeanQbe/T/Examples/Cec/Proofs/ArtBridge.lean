/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Src.ArtBridge
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_mk_and
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_exec_hint_op
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_ctx
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_run_ctx
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_read_pairs
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_map_cut
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_build_cone
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_map_olit
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_read_targets
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_commit
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_check_equiv_art_cut
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_read_aux
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_art_read_aux_olits
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_check_equiv_art_cut_aux
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_re_strash
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_exec_hint_op_hybrid
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_run_ctx_hybrid
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.cec_check_bytes_hybrid

/-!
# Segment Certificate Hub for `Cec.Src.ArtBridge` (`Proofs.ArtBridge`)

Upward-only hub establishing `specs_sigs` and `SegCert deps Src.ArtBridge.cec_art_fns
Spec.ArtBridge.specs` from the `14` per-function leaf WP proofs under `Proofs/ArtBridge/*.lean`
(`0` legacy `Proof.*` imports, `0` `Kissat.Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Arisca.Spec.Module

/-- Extern dependency specification table (`9` rows) matching `Src.ArtBridge` externs. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"cec_mk_and", [i64, i32, i32], [i32], cecMkAndSpec, true⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩
  , ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩
  , ⟨"cec_exec_hint_op", [i64], [.bool], cecExecHintOpSpec, true⟩
  , ⟨"cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64], cecInitCtxSpec, true⟩
  , ⟨"cec_run_ctx", [i64], [i64], cecRunCtxSpec, true⟩
  , ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩ ]

/-- Signature list of `Spec.ArtBridge.specs` matches `Src.ArtBridge.cec_art_fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.ArtBridge.specs.map SpecEntry.sig = Src.ArtBridge.cec_art_fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Cec.Src.ArtBridge` (`14` functions, `9` externs). -/
public theorem cert :
    SegCert deps Src.ArtBridge.cec_art_fns Spec.ArtBridge.specs := fun Γ hDeps hOwn => by
  have hHint := hDeps.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)
  have hReadCone := hDeps.has (List.mem_of_getElem? (i := 3) rfl) (by xfree)
  have hClear := hDeps.has (List.mem_of_getElem? (i := 4) rfl) (by xfree)
  have hArisca := hDeps.has (List.mem_of_getElem? (i := 8) rfl) ariscaFullSolveAndCheckAigSpec_xfree
  have hReadPairs := hOwn.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)
  have hMapCut := hOwn.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)
  have hBuildCone := hOwn.has (List.mem_of_getElem? (i := 2) rfl) (by xfree)
  have hReadTgts := hOwn.has (List.mem_of_getElem? (i := 4) rfl) (by xfree)
  have hCommit := hOwn.has (List.mem_of_getElem? (i := 5) rfl) (by xfree)
  simp only [Src.ArtBridge.cec_art_fns, Spec.ArtBridge.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, cec_art_read_pairs_wp Γ hHint⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_map_cut_wp Γ hHint hClear⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_build_cone_wp Γ hClear⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_map_olit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_read_targets_wp Γ hHint⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_commit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_check_equiv_art_cut_wp Γ hHint hReadCone hClear hReadPairs hMapCut hBuildCone
        (hOwn.has (List.mem_of_getElem? (i := 3) rfl) (by xfree)) hReadTgts hCommit hArisca⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_read_aux_wp Γ hHint⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_art_read_aux_olits_wp Γ hHint⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_check_equiv_art_cut_aux_wp Γ hHint hReadCone hClear hReadPairs hMapCut hBuildCone
        (hOwn.has (List.mem_of_getElem? (i := 7) rfl) (by xfree))
        (hOwn.has (List.mem_of_getElem? (i := 8) rfl) (by xfree)) hReadTgts hCommit hArisca⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_re_strash_wp Γ hHint (hDeps.has (List.mem_of_getElem? (i := 1) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 2) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_exec_hint_op_hybrid_wp Γ hHint
        (hOwn.has (List.mem_of_getElem? (i := 6) rfl) (by xfree))
        (hOwn.has (List.mem_of_getElem? (i := 10) rfl) (by xfree))
        (hOwn.has (List.mem_of_getElem? (i := 9) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 5) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_run_ctx_hybrid_wp Γ (hDeps.has (List.mem_of_getElem? (i := 7) rfl) (by xfree))
        (hOwn.has (List.mem_of_getElem? (i := 11) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_check_bytes_hybrid_wp Γ (hDeps.has (List.mem_of_getElem? (i := 6) rfl) (by xfree))
        (hOwn.has (List.mem_of_getElem? (i := 12) rfl) (by xfree))⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
