/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S3
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S4
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S5
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S7
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 4 Directive Slices (`Amd64.SpectralCond.Cert`)

Assembles `bwenSpectralCondCert` (`40` fns: reuses `Convex.{cert00,cert01}` for the `18`
`iv64.h` functions plus `15` spectral conditioner cert shards `certSc_0..certSc_14`, grouped
into `4` balanced directive slices `dsSc_0..dsSc_3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def gSc_0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [Convex.cert00, Convex.cert01, certSc_0, certSc_1, certSc_2]

@[expose] public noncomputable def gSc_1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certSc_3, certSc_4, certSc_5, certSc_6]

@[expose] public noncomputable def gSc_2 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certSc_7, certSc_8, certSc_9, certSc_10, certSc_11, certSc_12]

@[expose] public noncomputable def gSc_3 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certSc_13, certSc_14]

@[expose] public noncomputable def scSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  gSc_0 ++ gSc_1 ++ gSc_2 ++ gSc_3

public theorem bwenSpectralCond_fns_eq :
    (Spectral.bwenSpectralCondMod.inlinePlan spectralCondInlPlan).fns =
      SegChunks.allFns scSegs := by
  rw [← bwenSpectralCondFlatMod_fns_eq]
  dsimp only [scSegs, gSc_0, gSc_1, gSc_2, gSc_3, SegChunks.allFns, bwenSpectralCondFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenSpectralCond_link :
    checkLinkList x64Layout [] (SegChunks.allChunks scSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenSpectralCondCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (Spectral.bwenSpectralCondMod.inlinePlan spectralCondInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs scSegs bwenSpectralCond_fns_eq bwenSpectralCond_link

@[expose] public noncomputable def dsSc_0 : _root_.Program :=
  chunksCode (SegChunks.allChunks gSc_0)

@[expose] public noncomputable def dsSc_1 : _root_.Program :=
  chunksCode (SegChunks.allChunks gSc_1)

@[expose] public noncomputable def dsSc_2 : _root_.Program :=
  chunksCode (SegChunks.allChunks gSc_2)

@[expose] public noncomputable def dsSc_3 : _root_.Program :=
  chunksCode (SegChunks.allChunks gSc_3)

public theorem bwenSpectralCondCode_eq_flatten :
    bwenSpectralCondCert.code = [dsSc_0, dsSc_1, dsSc_2, dsSc_3].flatten := by
  change chunksCode (SegChunks.allChunks scSegs) =
    dsSc_0 ++ (dsSc_1 ++ (dsSc_2 ++ (dsSc_3 ++ [])))
  dsimp only [scSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    dsSc_0, dsSc_1, dsSc_2, dsSc_3, List.append_nil, List.append_assoc]

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
