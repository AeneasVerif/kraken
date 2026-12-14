/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S3
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S4
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S5
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S6
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S7
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.S8
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module EVEX-512 `LinkedCert` & 3 Directive Slices (`Amd64.L0CardCheckerAvx512.Cert`)

Assembles `bwenL0CardCheckerAvx512Cert` (`44` fns: reuses `DualShardAvx512.{cert00,cert01}` for
the `18` `iv64.h` primitives plus `14` EVEX-512 `L0C1` cert shards `certL0c1V8_0..certL0c1V8_13`,
grouped into `3` directive slices `dsL0c1V8_0..dsL0c1V8_2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def gL0c1V8_0 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [DualShardAvx512.cert00, DualShardAvx512.cert01,
   certL0c1V8_0, certL0c1V8_1, certL0c1V8_2, certL0c1V8_3]

@[expose] public noncomputable def gL0c1V8_1 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [certL0c1V8_4, certL0c1V8_5, certL0c1V8_6, certL0c1V8_7, certL0c1V8_8]

@[expose] public noncomputable def gL0c1V8_2 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [certL0c1V8_9, certL0c1V8_10, certL0c1V8_11, certL0c1V8_12, certL0c1V8_13,
   certL0c1V8_14, certL0c1V8_15]

@[expose] public noncomputable def l0c1V8Segs :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  gL0c1V8_0 ++ gL0c1V8_1 ++ gL0c1V8_2

public theorem bwenL0CardCheckerAvx512_fns_eq :
    (L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.inlinePlan l0c1Avx512InlPlan).fns =
      SegChunks.allFns l0c1V8Segs := by
  rw [← bwenL0CardCheckerAvx512FlatMod_fns_eq]
  dsimp only [l0c1V8Segs, gL0c1V8_0, gL0c1V8_1, gL0c1V8_2, SegChunks.allFns,
    bwenL0CardCheckerAvx512FlatMod, List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenL0CardCheckerAvx512_link :
    checkLinkList x64Layout [] (SegChunks.allChunks l0c1V8Segs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenL0CardCheckerAvx512Cert :
    LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      (L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.inlinePlan l0c1Avx512InlPlan)
      [] [] 0 4096 :=
  LinkedCert.ofSegs l0c1V8Segs bwenL0CardCheckerAvx512_fns_eq bwenL0CardCheckerAvx512_link

@[expose] public noncomputable def dsL0c1V8_0 : _root_.Program :=
  chunksCode (SegChunks.allChunks gL0c1V8_0)

@[expose] public noncomputable def dsL0c1V8_1 : _root_.Program :=
  chunksCode (SegChunks.allChunks gL0c1V8_1)

@[expose] public noncomputable def dsL0c1V8_2 : _root_.Program :=
  chunksCode (SegChunks.allChunks gL0c1V8_2)

public theorem bwenL0CardCheckerAvx512Code_eq_flatten :
    bwenL0CardCheckerAvx512Cert.code = [dsL0c1V8_0, dsL0c1V8_1, dsL0c1V8_2].flatten := by
  change chunksCode (SegChunks.allChunks l0c1V8Segs) =
    dsL0c1V8_0 ++ (dsL0c1V8_1 ++ (dsL0c1V8_2 ++ []))
  dsimp only [l0c1V8Segs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    dsL0c1V8_0, dsL0c1V8_1, dsL0c1V8_2, List.append_nil, List.append_assoc]

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
