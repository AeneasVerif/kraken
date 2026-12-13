/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Chk

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.DualShard` (`44` fns, `3` exports)

Exports:
- `bwen_dual_shard_worker_bytes`
- `bwen_dual_shard_reduce_bytes`
- `bwen_dual_shard_check_single_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShard

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenDualShardImg := bwenDualShardCert.code
  from [ds0, ds1, ds2, ds3]
  with [chk0, chk1, chk2, chk3]
  using bwenDualShardMeta
  proof bwenDualShardCode_eq_flatten

public theorem bwenDualShard_abiClean : abiClean bwenDualShardCert.code = true := by
  rw [bwenDualShardCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, Bool.and_self]

public theorem bwenDualShard_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenDualShardImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenDualShardImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenDualShardCert.code = true
  rw [bwenDualShardCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.DualShard

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg

public abbrev bwenDualShardImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShard.bwenDualShardImg

public noncomputable abbrev bwenDualShardCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShard.bwenDualShardCert

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg
