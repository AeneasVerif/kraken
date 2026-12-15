/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard12
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard11
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard13: 3 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_solve_bytes` (3)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] noncomputable def shard21Args : List Nat :=
  [12337, 135, 4280, 8057, 1024]

@[expose] noncomputable def shard21Rets : List Nat := [20]

@[expose] noncomputable def shard21In : WSlab :=
shard20In

@[expose] noncomputable def shard21Out : WSlab :=
shard19Out

@[expose] noncomputable def shard21Memo : UCallMemo :=
  { fnId := 417, args := shard21Args, memIn := shard21In,
    rets := shard21Rets, memOut := shard21Out }

private theorem shard21_eval :
    interpUMemo 3 bvCdclUTbl [shard20Memo] 350 []
      (pushListRev shard21Args []) Kissat.NvCdcl.uf_417 shard21In =
      some (shard21Rets, shard21Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes` (shard 21, `3` IR steps). -/
theorem shard21_run :
    USlabRun kbRawMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      shard21Args shard21In shard21Rets shard21Out :=
  USlabRun.of_interpUMemo_singleton bvCdclUTbl_compiles (e := shard20Memo)
    rfl shard20_run (fnId := 417) (by t_kernel_rfl) (by t_kernel_rfl)
    shard21_eval

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
