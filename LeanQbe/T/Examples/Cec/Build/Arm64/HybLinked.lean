/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSlices
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Cec.HybLink
public import LeanQbe.T.Examples.Cec.Build.HybHelpers
public import LeanQbe.T.Examples.Cec.Build.Arm64.Core
public import LeanQbe.T.Examples.Cec.Build.Arm64.Art
public import LeanQbe.T.Examples.Cec.Build.Arm64.HybEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Zero-Recomp Modular Linked Certificate for Hybrid `CEC + Kissat + Bitblast + ARiSCA` (Arm64)

Assembles `cecHybCert` over `HybLink.cecHybPlanLinkedMod` (`ALinked.baCert` + deduplicated
`Kissat.Build.Arm64.Full.fullCert` dropping singleton `u64_mul128` chunk `10` + `Core.cecCoreLC`
+ `Art.cecArtLC`) with zero Kissat/Bitblast/ARiSCA/`cecCore` recompilation, and links it directly
to computable `HybEmitData.{fns, hints}` (`cecHyb_emit_eq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.HybLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.Build.Arm64
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.HybLink
open LeanQbe.T.Examples.Cec.Build.HybHelpers

/-- Kissat chunks with duplicate `u64_mul128` chunk (`index = 10`) removed. -/
@[expose] noncomputable def kissatNoMul128Chunks :
    List (CompiledChunk armTarget armLegalTarget [] 0) :=
  Full.fullCert.chunks.take 10 ++ Full.fullCert.chunks.drop 11

private theorem h_kissat_chunks_fs_single :
    (Full.fullCert.chunks.take 11).all (fun c => c.fs.length == 1) = true := by
  t_kernel_rfl

private theorem h_kissat_chunks_hints_single :
    (Full.fullCert.chunks.take 11).all (fun c => c.hints.length == 1) = true := by
  t_kernel_rfl

private theorem h_kissat_noMul128_fns :
    (kissatNoMul128ModOf Full.inlMod).fns = chunksFns kissatNoMul128Chunks := by
  change Full.inlMod.fns.filter (fun fn => fn.name != "u64_mul128") =
    chunksFns (Full.fullCert.chunks.take 10 ++ Full.fullCert.chunks.drop 11)
  rw [take_drop_chunksFns_eq h_kissat_chunks_fs_single, ← Full.fullCert.fns_eq]
  exact kissat_inl_filter_u64_mul128

/-- Step-1 linked module `baHostMod.link (kissatNoMul128ModOf Full.inlMod)`. -/
@[expose] def baKMod : Module :=
  cecBaKModOf Full.inlMod

/-- Step-2 intermediate linked module `(baKMod.fns ++ cecCoreFns)` with Wasm guest extern. -/
@[expose] def baKCecCoreMod : Module :=
  { fns := baKMod.fns ++ cecCoreFns
  , externs := baKMod.externs
  , exits := [] }

/-- Full closed-host plan-inlined hybrid CEC module `HybLink.cecHybPlanLinkedMod`. -/
@[expose] def cecHybMod : Module :=
  cecHybPlanLinkedMod

/-- Concatenated 4-part chunk list for `cecHybCert` (`ALinked.baCert` + deduplicated Kissat +
`cecCoreLC` + `Art.cecArtLC`). -/
@[expose] noncomputable def cecHybChunks :
    List (CompiledChunk armTarget armLegalTarget [] 0) :=
  ((ALinked.baCert.chunks ++ kissatNoMul128Chunks) ++ Core.cecCoreLC.chunks) ++
    Art.cecArtLC.chunks

private theorem h_full_len_gt10 : 10 < Full.fullCert.chunks.length :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (by t_kernel_rfl))

private theorem h_ext_ba :
    checkChunksExt ALinked.baExt ALinked.baCert.chunks = true :=
  (checkLinkList_parts ALinked.baCert.linkCheck).1

private theorem h_ext_kissat :
    checkChunksExt (chunksNextExt ALinked.baExt ALinked.baCert.chunks) kissatNoMul128Chunks =
      true :=
  checkChunksExt_dropAt_of_chunks Full.fullCert.chunks 10 h_full_len_gt10
    (checkLinkList_parts Full.fullCert.linkCheck).1
    (List.nodup_append.mp (checkLinkList_parts Full.fullCert.linkCheck).2.2.2.1).1
    (chunksNextExt ALinked.baExt ALinked.baCert.chunks)
    (by t_kernel_rfl)

private theorem h_ext_core :
    checkChunksExt
      (chunksNextExt (chunksNextExt ALinked.baExt ALinked.baCert.chunks) kissatNoMul128Chunks)
      Core.cecCoreLC.chunks = true := by
  refine checkChunksExt_mono_of_all (checkLinkList_parts Core.cecCoreLC.linkCheck).1
    (by decide) ?_ ?_ (by t_kernel_rfl)
  · rw [← Core.cecCoreLC.fns_eq]; decide
  · rw [← Core.cecCoreLC.fns_eq]; decide

private theorem h_ext_art :
    checkChunksExt
      (chunksNextExt
        (chunksNextExt (chunksNextExt ALinked.baExt ALinked.baCert.chunks) kissatNoMul128Chunks)
        Core.cecCoreLC.chunks)
      Art.cecArtLC.chunks = true := by
  refine checkChunksExt_mono_of_all (checkLinkList_parts Art.cecArtLC.linkCheck).1
    (by decide) ?_ ?_ (by t_kernel_rfl)
  · rw [← Art.cecArtLC.fns_eq]; decide
  · rw [← Art.cecArtLC.fns_eq]; decide

private theorem h_cecHyb_chunksExt :
    checkChunksExt ALinked.baExt cecHybChunks = true := by
  dsimp only [cecHybChunks]
  rw [checkChunksExt_append, checkChunksExt_append, checkChunksExt_append,
    chunksNextExt_append, chunksNextExt_append, chunksNextExt_append]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h_ext_ba, h_ext_kissat⟩, h_ext_core⟩, h_ext_art⟩

private theorem h_cecHyb_meta :
    checkLinkMeta armLayout cecHybChunks = true := by
  t_kernel_rfl

theorem h_cecHyb_link :
    checkLinkList armLayout ALinked.baExt cecHybChunks = true :=
  checkLinkList_of_checkChunksExt h_cecHyb_chunksExt h_cecHyb_meta

/-- Zero-recomp linked cert composing `ALinked.baCert`, deduplicated `Kissat.Build.Arm64.Full`,
`Core.cecCoreLC`, and `Art.cecArtLC` (`maxBound = 34816`). -/
@[expose] noncomputable def cecHybCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      cecHybMod ALinked.baExt [] 0 34816 where
  chunks := cecHybChunks
  linkCheck := h_cecHyb_link
  fns_eq := by
    change (ALinked.baMod.fns ++ (kissatNoMul128ModOf Full.inlMod).fns) ++
        (cecCoreModule.fns ++ cecArtModule.fns) =
      chunksFns (((ALinked.baCert.chunks ++ kissatNoMul128Chunks) ++ Core.cecCoreLC.chunks) ++
        Art.cecArtLC.chunks)
    rw [← List.append_assoc, chunksFns_append, chunksFns_append, chunksFns_append,
      ALinked.baCert.fns_eq, h_kissat_noMul128_fns, Core.cecCoreLC.fns_eq, Art.cecArtLC.fns_eq]
  supportsAll := by
    change ∀ f ∈ (ALinked.baMod.fns ++ (kissatNoMul128ModOf Full.inlMod).fns) ++
        (cecCoreModule.fns ++ cecArtModule.fns),
      (f.earlyOpt).body.supportsSource armLegalTarget = true
    refine supportsAll_append_pred (supportsAll_append_pred ALinked.baCert.supportsAll ?_)
      (supportsAll_append_pred Core.cecCoreLC.supportsAll Art.cecArtLC.supportsAll)
    intro f hf
    exact Full.fullCert.supportsAll f (List.mem_filter.mp hf).1
  maxBound_le := by
    dsimp only [cecHybChunks]
    rw [chunksMaxBound_append, chunksMaxBound_append, chunksMaxBound_append]
    exact Nat.max_le.mpr
      ⟨Nat.max_le.mpr
        ⟨Nat.max_le.mpr
          ⟨Nat.le_trans ALinked.baCert.maxBound_le (by decide),
           Nat.le_trans (chunksMaxBound_dropAt_le Full.fullCert.chunks 10 Full.fullCert.maxBound_le)
            (by decide)⟩,
         Nat.le_trans Core.cecCoreLC.maxBound_le (by decide)⟩,
       Nat.le_trans Art.cecArtLC.maxBound_le (by decide)⟩

theorem cecHyb_fns_eq : HybEmitData.fns = chunksFns cecHybCert.chunks := by
  have h0 : HybEmitData.fns = cecHybMod.fns := by
    change (ALinked.baMod.fns ++ (kissatNoMul128ModOf Full.inlMod).fns) ++
        (cecCoreFns ++ cec_art_fns) =
      cecHybMod.fns
    rfl
  rw [h0]
  exact cecHybCert.fns_eq

/-- Stack bound guarantee (`≤ 34816` B) for `"cec_check_bytes_hybrid"` in `cecHybCert`. -/
theorem cecHyb_bound_le : cecHybCert.bound "cec_check_bytes_hybrid" ≤ 34816 :=
  cecHybCert.bound_le_max "cec_check_bytes_hybrid"

/-- Exact stack bound (`31120` B) for `"cec_check_bytes_hybrid"` in `cecHybCert`. -/
theorem cecHyb_bound_eq : cecHybCert.bound "cec_check_bytes_hybrid" = 31120 := by
  t_kernel_rfl

/-- Whole-module stack bound check (`≤ 34816` B across all hybrid host functions). -/
theorem cecHyb_bounds_le : cecHybCert.bounds.all (fun p => Nat.ble p.2 34816) = true := by
  t_kernel_rfl

private theorem h_kissat_noMul128_hints :
    (KEmitData.kissatHints.take 10 ++ KEmitData.kissatHints.drop 11) =
      chunksHints kissatNoMul128Chunks := by
  rw [KLinked.h_kissat_hints]
  exact (take_drop_chunksHints_eq h_kissat_chunks_hints_single).symm

private theorem h_cec_core_hints :
    LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints =
      chunksHints Core.cecCoreLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

private theorem h_cec_art_hints :
    LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art.hints =
      chunksHints Art.cecArtLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art

theorem cecHyb_hints_eq : HybEmitData.hints = chunksHints cecHybCert.chunks := by
  change ((AEmitData.hints ++
      (KEmitData.kissatHints.take 10 ++ KEmitData.kissatHints.drop 11)) ++
      LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints) ++
      LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art.hints =
    chunksHints (((ALinked.baCert.chunks ++ kissatNoMul128Chunks) ++
      Core.cecCoreLC.chunks) ++ Art.cecArtLC.chunks)
  rw [chunksHints_append, chunksHints_append, chunksHints_append,
    ALinked.ba_hints_eq, h_kissat_noMul128_hints, h_cec_core_hints, h_cec_art_hints]

/-- Kernel-proven bridge connecting computable `HybEmitData.{fns, hints}` directly to
`cecHybCert`. -/
theorem cecHyb_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes ALinked.baExt [] 0
        HybEmitData.fns HybEmitData.hints =
      Except.ok (cecHybCert.code, cecHybCert.bounds) := by
  rw [cecHyb_fns_eq, cecHyb_hints_eq]
  exact cecHybCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Cec.Build.Arm64.HybLinked
