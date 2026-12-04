/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard01
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard02: 14595 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_parse_dimacs_body_impl` (14592) +
`kissat_parse_dimacs_body` (3) (`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard3Args : List Nat :=
  [6584, 12472]

@[expose] def shard3Rets : List Nat := [1]

@[expose] def shard3In : WSlab := shard1In

@[expose] def shard3Out : WSlab := shard2Out

@[expose] def shard3Memo : UCallMemo :=
  { fnId := 125, args := shard3Args, memIn := shard3In,
    rets := shard3Rets, memOut := shard3Out }

private theorem shard3_eval :
    interpUMemo 3 bvCdclUTbl [shard1Memo, shard2Memo] 240 [] (pushListRev shard3Args [])
    Kissat.NvCdcl.uf_125 shard3In =
      some (shard3Rets, shard3Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_dimacs_body_impl` (shard 3, `14592` IR steps).
-/
theorem shard3_run :
    USlabRun kbRawMod "kissat_parse_dimacs_body_impl" [i64, i64] [i64]
      shard3Args shard3In shard3Rets shard3Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard1Memo, shard2Memo]) (fnId := 125) ?_ rfl rfl shard3_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hsig; exact shard1_run
  · cases hsig; exact shard2_run

@[expose] def shard4Args : List Nat :=
  [6584, 12472]

@[expose] def shard4Rets : List Nat := [1]

@[expose] def shard4In : WSlab := shard1In

@[expose] def shard4Out : WSlab := shard2Out

@[expose] def shard4Memo : UCallMemo :=
  { fnId := 126, args := shard4Args, memIn := shard4In,
    rets := shard4Rets, memOut := shard4Out }

private theorem shard4_eval :
    interpUMemo 3 bvCdclUTbl [shard3Memo] 241 [] (pushListRev shard4Args []) Kissat.NvCdcl.uf_126
    shard4In =
      some (shard4Rets, shard4Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_dimacs_body` (shard 4, `3` IR steps). -/
theorem shard4_run :
    USlabRun kbRawMod "kissat_parse_dimacs_body" [i64, i64] [i64]
      shard4Args shard4In shard4Rets shard4Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard3Memo]) (fnId := 126) ?_ rfl rfl shard4_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  cases hsig
  exact shard3_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
