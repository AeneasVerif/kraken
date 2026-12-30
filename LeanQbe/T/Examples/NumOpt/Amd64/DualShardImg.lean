/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.DualShard` (`44` fns, `3` exports)

Assembles `bwenDualShardCert` across `S0..S3` and emits `bwenDualShardImg` via
`x64_auto_chain_image`. Exports:
- `bwen_dual_shard_worker_bytes`
- `bwen_dual_shard_reduce_bytes`
- `bwen_dual_shard_check_single_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShard

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def dsSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03, cert04, cert05, cert06, cert07, cert08,
   cert09, cert10, cert11, cert12, cert13, cert14, cert15, cert16]

public theorem bwenDualShard_fns_eq :
    (Src.DualShard.bwenDualShardMod.inlinePlan dualShardInlPlan).fns =
      SegChunks.allFns dsSegs := by
  rw [← bwenDualShardFlatMod_fns_eq]
  dsimp only [dsSegs, SegChunks.allFns, bwenDualShardFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenDualShard_link :
    checkLinkList x64Layout [] (SegChunks.allChunks dsSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenDualShardCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (Src.DualShard.bwenDualShardMod.inlinePlan dualShardInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs dsSegs bwenDualShard_fns_eq bwenDualShard_link

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenDualShardImg :=
  LeanQbe.T.LinkedCert.code bwenDualShardCert
  exports ["bwen_dual_shard_worker_bytes", "bwen_dual_shard_reduce_bytes",
           "bwen_dual_shard_check_single_bytes"]

public theorem bwenDualShard_abiClean : abiClean bwenDualShardCert.code = true :=
  bwenDualShardImg.shards.abiClean_prog

public theorem bwenDualShard_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenDualShardImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenDualShardImg.hostOf base).prog = true := by
  intro base _
  exact bwenDualShardImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.DualShard

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg

public abbrev bwenDualShardImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShard.bwenDualShardImg

public noncomputable abbrev bwenDualShardCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShard.bwenDualShardCert

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg
