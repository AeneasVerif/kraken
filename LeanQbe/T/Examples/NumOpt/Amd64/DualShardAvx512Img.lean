/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab

/-!
# Closed EVEX-512 x86-64 `CodeImage` of `NumOpt.Src.DualShardAvx512` (`48` fns, `3` exports)

Assembles `bwenDualShardAvx512Cert` across `S0..S3` and emits `bwenDualShardAvx512Img` via
`x64_auto_chain_image`. Exports:
- `bwen_dual_shard_v8_worker_bytes`
- `bwen_dual_shard_v8_reduce_bytes`
- `bwen_dual_shard_v8_check_single_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def ds512Segs :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03, cert04, cert05, cert06, cert07, cert08,
   cert09, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17]

public theorem bwenDualShardAvx512_fns_eq :
    (Src.DualShardAvx512.bwenDualShardAvx512Mod.inlinePlan dualShardAvx512InlPlan).fns =
      SegChunks.allFns ds512Segs := by
  rw [← bwenDualShardAvx512FlatMod_fns_eq]
  dsimp only [ds512Segs, SegChunks.allFns, bwenDualShardAvx512FlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenDualShardAvx512_link :
    checkLinkList x64Layout [] (SegChunks.allChunks ds512Segs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenDualShardAvx512Cert :
    LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      (Src.DualShardAvx512.bwenDualShardAvx512Mod.inlinePlan dualShardAvx512InlPlan)
      [] [] 0 4096 :=
  LinkedCert.ofSegs ds512Segs bwenDualShardAvx512_fns_eq bwenDualShardAvx512_link

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenDualShardAvx512Img :=
  LeanQbe.T.LinkedCert.code bwenDualShardAvx512Cert
  exports ["bwen_dual_shard_v8_worker_bytes", "bwen_dual_shard_v8_reduce_bytes",
           "bwen_dual_shard_v8_check_single_bytes"]

public theorem bwenDualShardAvx512_abiClean : abiClean bwenDualShardAvx512Cert.code = true :=
  bwenDualShardAvx512Img.shards.abiClean_prog

public theorem bwenDualShardAvx512_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenDualShardAvx512Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenDualShardAvx512Img.hostOf base).prog = true := by
  intro base _
  exact bwenDualShardAvx512Img.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img

public abbrev bwenDualShardAvx512Img :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.bwenDualShardAvx512Img

public noncomputable abbrev bwenDualShardAvx512Cert :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.bwenDualShardAvx512Cert

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img
