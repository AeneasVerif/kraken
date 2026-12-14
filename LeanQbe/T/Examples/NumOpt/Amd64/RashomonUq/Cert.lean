/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.S1
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 2 Directive Slices (`NumOpt.Amd64.RashomonUq.Cert`)

Assembles `bwenRashomonUqCert` (`24` fns: reuses `Convex.{cert00,cert01}` for the `18`
`iv64.h` functions plus `6` `RUQ1` cert shards `certRuq_0..certRuq_5`, grouped into `2`
directive slices `dsRuq_0..dsRuq_1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq

@[expose] public noncomputable def gRuq_0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [Convex.cert00, Convex.cert01, certRuq_0, certRuq_1]

@[expose] public noncomputable def gRuq_1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certRuq_2, certRuq_3, certRuq_4, certRuq_5]

@[expose] public noncomputable def ruqSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  gRuq_0 ++ gRuq_1

public theorem bwenRashomonUq_fns_eq :
    (bwenRashomonUqMod.inlinePlan ruqInlPlan).fns =
      SegChunks.allFns ruqSegs := by
  rw [← bwenRashomonUqFlatMod_fns_eq]
  dsimp only [ruqSegs, gRuq_0, gRuq_1, SegChunks.allFns, bwenRashomonUqFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenRashomonUq_link :
    checkLinkList x64Layout [] (SegChunks.allChunks ruqSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenRashomonUqCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (bwenRashomonUqMod.inlinePlan ruqInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs ruqSegs bwenRashomonUq_fns_eq bwenRashomonUq_link

@[expose] public noncomputable def dsRuq_0 : _root_.Program :=
  chunksCode (SegChunks.allChunks gRuq_0)

@[expose] public noncomputable def dsRuq_1 : _root_.Program :=
  chunksCode (SegChunks.allChunks gRuq_1)

public theorem bwenRashomonUqCode_eq_flatten :
    bwenRashomonUqCert.code = [dsRuq_0, dsRuq_1].flatten := by
  change chunksCode (SegChunks.allChunks ruqSegs) = dsRuq_0 ++ (dsRuq_1 ++ [])
  dsimp only [ruqSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    dsRuq_0, dsRuq_1, List.append_nil]

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
