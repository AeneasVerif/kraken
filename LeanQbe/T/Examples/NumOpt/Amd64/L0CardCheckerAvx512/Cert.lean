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
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module EVEX-512 `LinkedCert` (`Amd64.L0CardCheckerAvx512.Cert`)

Assembles `bwenL0CardCheckerAvx512Cert` (`59` fns: reuses `DualShardAvx512.{cert00,cert01}` for
the `18` `iv64.h` primitives plus `18` EVEX-512 `L0C1` cert shards across `S0..S3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def l0c1V8Segs :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [DualShardAvx512.cert00, DualShardAvx512.cert01,
   certL0c1V8_0, certL0c1V8_1, certL0c1V8_2, certL0c1V8_3, certL0c1V8_4, certL0c1V8_5,
   certL0c1V8_6, certL0c1V8_7, certL0c1V8_8, certL0c1V8_9, certL0c1V8_10,
   certL0c1V8_11, certL0c1V8_12, certL0c1V8_13, certL0c1V8_14, certL0c1V8_15,
   certL0c1V8_16, certL0c1V8_17]

public theorem bwenL0CardCheckerAvx512_fns_eq :
    (L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.inlinePlan l0c1Avx512InlPlan).fns =
      SegChunks.allFns l0c1V8Segs := by
  rw [← bwenL0CardCheckerAvx512FlatMod_fns_eq]
  dsimp only [l0c1V8Segs, SegChunks.allFns,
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

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
