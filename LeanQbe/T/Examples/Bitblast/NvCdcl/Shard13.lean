/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard02
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard09
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard12
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard13: 5302 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_solve_bytes_seeded` (5299) + `kissat_solve_bytes` (3)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard20Args : List Nat :=
  [12337, 135, 4280, 8057, 1024, 0]

@[expose] def shard20Rets : List Nat := [20]

@[expose] def shard20In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero .zero) (.node (.leaf 12472) (.leaf
  4096) (.leaf 4448) (.leaf 6448) (.leaf 4408) (.leaf 4416) (.leaf 8496) (.leaf 4544)) (.node
  (.leaf 12337) (.leaf 30064771073) (.leaf 25769803777) (.leaf 51539607554) (.leaf 2194728288506)
  (.leaf 4269197492234) (.leaf 579820584960) (.leaf 1)) (.node (.leaf 8589934592) (.leaf
  25769803780) (.leaf 98784247816) (.leaf 22) .zero .zero .zero (.leaf 17179869186)) (.node (.leaf
  21474836483) (.leaf 38654705671) (.leaf 42949672962) (.leaf 47244640259) (.leaf 64424509453)
  (.leaf 68719476740) (.leaf 73014444037) (.leaf 90194313235)) (.node (.leaf 1099511693568) (.leaf
  16777217) .zero .zero .zero .zero .zero .zero)) .zero .zero .zero .zero (.node (.node .zero
  .zero .zero .zero .zero .zero (.leaf 7) .zero) (.node .zero .zero .zero (.leaf 12884901888)
  .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero) (.node .zero (.node .zero .zero
  .zero .zero .zero .zero (.leaf 6) .zero) .zero .zero .zero .zero .zero .zero) (.node .zero .zero
  (.node .zero .zero .zero .zero .zero .zero (.leaf 42949672960) .zero) (.node .zero (.leaf
  17179869184) .zero .zero .zero .zero .zero .zero) .zero (.node .zero .zero (.leaf 9) .zero .zero
  .zero .zero .zero) (.node .zero (.leaf 11) .zero .zero .zero .zero .zero .zero) (.node .zero
  .zero .zero .zero .zero .zero .zero (.leaf 34359738368)))) (.node (.node .zero .zero .zero
  (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero .zero (.leaf 17179869186) (.leaf 1)) (.node (.leaf 8589934592) (.leaf 42949672962)
  (.leaf 68719476738) .zero .zero .zero .zero .zero) .zero .zero) .zero .zero .zero .zero .zero
  .zero .zero) (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf
  3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf
  3467831280516934944) (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf
  2321078057832165408) (.leaf 3251654099987341369) (.leaf 3605747366619848758) (.leaf
  734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf 3616707405480668426) (.leaf
  4119984638284935200) (.leaf 3677804960540601632) (.leaf 3467826899650686240) (.leaf
  3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero
  .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard20Out : WSlab := shard19Out

@[expose] def shard20Memo : UCallMemo :=
  { fnId := 419, args := shard20Args, memIn := shard20In,
    rets := shard20Rets, memOut := shard20Out }

private theorem shard20_eval :
    interpUMemo 3 bvCdclUTbl [shard4Memo, shard15Memo, shard19Memo] 329 [] (pushListRev
    shard20Args []) Kissat.NvCdcl.uf_419 shard20In =
      some (shard20Rets, shard20Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes_seeded` (shard 20, `5299` IR steps). -/
theorem shard20_run :
    USlabRun kbRawMod "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard20Args shard20In shard20Rets shard20Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard4Memo, shard15Memo, shard19Memo]) (fnId := 419) ?_ rfl rfl shard20_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard4_run
  · cases hsig; exact shard15_run
  · cases hsig; exact shard19_run

@[expose] def shard21Args : List Nat :=
  [12337, 135, 4280, 8057, 1024]

@[expose] def shard21Rets : List Nat := [20]

@[expose] def shard21In : WSlab := shard20In

@[expose] def shard21Out : WSlab := shard19Out

@[expose] def shard21Memo : UCallMemo :=
  { fnId := 420, args := shard21Args, memIn := shard21In,
    rets := shard21Rets, memOut := shard21Out }

private theorem shard21_eval :
    interpUMemo 3 bvCdclUTbl [shard20Memo] 330 [] (pushListRev shard21Args [])
    Kissat.NvCdcl.uf_420 shard21In =
      some (shard21Rets, shard21Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes` (shard 21, `3` IR steps). -/
theorem shard21_run :
    USlabRun kbRawMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      shard21Args shard21In shard21Rets shard21Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard20Memo]) (fnId := 420) ?_ rfl rfl shard21_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  cases hsig
  exact shard20_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
