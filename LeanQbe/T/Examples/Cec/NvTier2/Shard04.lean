/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard01
public import LeanQbe.T.Examples.Cec.NvTier2.Shard02
public import LeanQbe.T.Examples.Cec.NvTier2.Shard03
import LeanQbe.T.FlatLemmas

/-!
# Kissat Workspace Init Composition Shard (`kissat_init_workspace`) (`Cec.NvTier2.Shard04`)

Kernel-checked `USlabRun` for `kissat_init_workspace` (`2,949` steps, `deps = [2, 3]`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section
/-- Checkpointed shard 4: `kissat_init_workspace` (fn 110, 32526 total steps). -/
@[expose] def shard4Args : List Nat :=
  [5040, 5209, 6960, 557296, 100000000]
@[expose] def shard4Rets : List Nat := [9264]
@[expose] def shard4In : WSlab :=
  shard1Out.patchWords [(48, 0), (118, 2321641232220233840), (119, 2321359528513908786), (120,
  2321655224196729392), (121, 4044293132331846192), (122, 3975869445914112032), (123,
  2321641007785586720), (124, 4047927061211384368), (125, 3543523885981511712), (126,
  3615581480019439648), (127, 3611940915516157984), (128, 3975869454504046624), (129,
  4047927048541974560), (130, 4044293076830269472), (131, 2321359545693777952), (132,
  3467833424057535024), (133, 4047927061428319498), (134, 3759696680980197408), (135,
  3831754275018125344), (136, 3828116996215156768), (137, 2320247849394778144), (138,
  3467827926516173360), (139, 10)]
@[expose] def shard4Out : WSlab :=
  shard3Out
@[expose] def shard4Memo : UCallMemo :=
  { fnId := 110, args := shard4Args, memIn := shard4In,
    rets := shard4Rets, memOut := shard4Out }

private theorem shard4_eval :
    interpUMemo 4 cecTier2UTbl [shard2Memo, shard3Memo] 938 [] (pushListRev shard4Args [])
    Kissat.NvCdcl.uf_110 shard4In = some (shard4Rets, shard4Out) := by
  t_kernel_rfl

theorem shard4_run :
    USlabRun cecRawMod "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      shard4Args shard4In shard4Rets shard4Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard2Memo, shard3Memo]) (fnId
    := 110) ?_ rfl rfl shard4_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hsig; exact shard2_run
  · cases hsig; exact shard3_run

end

end LeanQbe.T.Examples.Cec.NvTier2
