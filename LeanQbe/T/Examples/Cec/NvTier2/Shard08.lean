/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard05
public import LeanQbe.T.Examples.Cec.NvTier2.Shard06
public import LeanQbe.T.Examples.Cec.NvTier2.Shard07
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard08: 9171 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_parse_dimacs_body_impl` (9168) +
`kissat_parse_dimacs_body` (3)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Checkpointed shard 20: `kissat_parse_dimacs_body_impl` (fn 129, 9168 steps). -/
@[expose] def shard20Args : List Nat :=
  [9264, 5209]
@[expose] def shard20Rets : List Nat := [1]
@[expose] def shard20In : WSlab :=
  shard7In.patchWords [(743, 8)]
@[expose] def shard20Out : WSlab :=
  shard19Out
@[expose] def shard20Memo : UCallMemo :=
  { fnId := 129, args := shard20Args, memIn := shard20In,
    rets := shard20Rets, memOut := shard20Out }

private theorem shard20_eval :
    interpUMemo 4 cecTier2UTbl [shard7Memo, shard8Memo, shard9Memo, shard10Memo, shard11Memo,
      shard12Memo, shard13Memo, shard14Memo, shard15Memo, shard16Memo, shard17Memo, shard18Memo,
      shard19Memo] 768 []
      (pushListRev shard20Args []) Kissat.NvCdcl.uf_129 shard20In =
      some (shard20Rets, shard20Out) := by
  t_kernel_rfl

theorem shard20_run :
    USlabRun cecRawMod "kissat_parse_dimacs_body_impl" [i64, i64] [i64]
      shard20Args shard20In shard20Rets shard20Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles
    (cache := [shard7Memo, shard8Memo, shard9Memo,
    shard10Memo, shard11Memo, shard12Memo, shard13Memo, shard14Memo, shard15Memo, shard16Memo,
    shard17Memo, shard18Memo, shard19Memo])
    (fnId := 129) ?_ (by t_kernel_rfl) rfl shard20_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hsig; exact shard7_run
  · cases hsig; exact shard8_run
  · cases hsig; exact shard9_run
  · cases hsig; exact shard10_run
  · cases hsig; exact shard11_run
  · cases hsig; exact shard12_run
  · cases hsig; exact shard13_run
  · cases hsig; exact shard14_run
  · cases hsig; exact shard15_run
  · cases hsig; exact shard16_run
  · cases hsig; exact shard17_run
  · cases hsig; exact shard18_run
  · cases hsig; exact shard19_run

/-- Checkpointed shard 21: `kissat_parse_dimacs_body` (fn 130, 3 steps). -/
@[expose] def shard21Args : List Nat :=
  [9264, 5209]
@[expose] def shard21Rets : List Nat := [1]
@[expose] def shard21In : WSlab :=
  shard20In
@[expose] def shard21Out : WSlab :=
  shard19Out
@[expose] def shard21Memo : UCallMemo :=
  { fnId := 130, args := shard21Args, memIn := shard21In,
    rets := shard21Rets, memOut := shard21Out }

private theorem shard21_eval :
    interpUMemo 4 cecTier2UTbl [shard20Memo] 769 []
      (pushListRev shard21Args []) Kissat.NvCdcl.uf_130 shard21In =
      some (shard21Rets, shard21Out) := by
  t_kernel_rfl

theorem shard21_run :
    USlabRun cecRawMod "kissat_parse_dimacs_body" [i64, i64] [i64]
      shard21Args shard21In shard21Rets shard21Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard20Memo])
    (fnId := 130) ?_ (by t_kernel_rfl) rfl shard21_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard20_run

end

end LeanQbe.T.Examples.Cec.NvTier2
