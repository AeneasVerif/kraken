/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Chk

/-!
# Closed EVEX-512 x86-64 `CodeImage` of `NumOpt.Src.DualShardAvx512` (`48` fns, `3` exports)

Exports:
- `bwen_dual_shard_v8_worker_bytes`
- `bwen_dual_shard_v8_reduce_bytes`
- `bwen_dual_shard_v8_check_single_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenDualShardAvx512Img := bwenDualShardAvx512Cert.code
  from [ds0, ds1, ds2, ds3]
  with [chk0, chk1, chk2, chk3]
  using bwenDualShardAvx512Meta
  proof bwenDualShardAvx512Code_eq_flatten

public theorem bwenDualShardAvx512_abiClean : abiClean bwenDualShardAvx512Cert.code = true := by
  rw [bwenDualShardAvx512Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, Bool.and_self]

public theorem bwenDualShardAvx512_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenDualShardAvx512Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenDualShardAvx512Img.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenDualShardAvx512Cert.code = true
  rw [bwenDualShardAvx512Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img

public abbrev bwenDualShardAvx512Img :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.bwenDualShardAvx512Img

public noncomputable abbrev bwenDualShardAvx512Cert :=
  LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.bwenDualShardAvx512Cert

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img
