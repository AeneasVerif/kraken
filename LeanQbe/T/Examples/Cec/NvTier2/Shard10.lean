/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard01
public import LeanQbe.T.Examples.Cec.NvTier2.Shard09
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard10
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Checkpointed shard 29: `cec_cone_refute` (fn 500, 809 steps). -/
@[expose] def shard29Args : List Nat :=
  [4256, 16, 11, 6, 1]
@[expose] def shard29Rets : List Nat := [1]
@[expose] def shard29In : WSlab :=
  shard1In.patchWords
    [(95, 18446744073709551615), (96, 18446744073709551615), (97, 18446744073709551615), (98,
    18446744073709551615), (99, 18446744073709551615), (102, 0), (103, 0), (104, 0), (105, 0)]
@[expose] def shard29Out : WSlab :=
  shard28Out.patchWords
    [(95, 18446744073709551615), (96, 18446744073709551615), (97, 18446744073709551615), (98,
    18446744073709551615), (99, 18446744073709551615)]
@[expose] def shard29Memo : UCallMemo :=
  { fnId := 500, args := shard29Args, memIn := shard29In,
    rets := shard29Rets, memOut := shard29Out }

private theorem shard29_eval :
    interpUMemo 4 cecTier2UTbl [shard1Memo, shard28Memo] 944 []
      (pushListRev shard29Args []) uf_500 shard29In =
      some (shard29Rets, shard29Out) := by
  t_kernel_rfl

theorem shard29_run :
    USlabRun cecRawMod "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool]
      shard29Args shard29In shard29Rets shard29Out :=
by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles
    (cache := [shard1Memo, shard28Memo])
    (fnId := 500) ?_ (by t_kernel_rfl) rfl shard29_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · rw [show cecSigs[shard1Memo.fnId]? = some
      ("cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool]) by t_kernel_rfl] at hsig
    cases hsig; exact shard1_run
  · rw [show cecSigs[shard28Memo.fnId]? = some
      ("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]) by t_kernel_rfl] at hsig
    cases hsig; exact shard28_run

/-- Checkpointed shard 30: `cec_check_equiv_sat` (fn 501, 401 steps). -/
@[expose] def shard30Args : List Nat :=
  [4256, 8, 11, 2, 6]
@[expose] def shard30Rets : List Nat := [1]
@[expose] def shard30In : WSlab :=
  shard29In.patchWords
    [(26, 4216), (109, 0), (110, 0), (111, 0)]
@[expose] def shard30Out : WSlab :=
  shard29Out.patchWords
    [(77, 11)]
@[expose] def shard30Memo : UCallMemo :=
  { fnId := 501, args := shard30Args, memIn := shard30In,
    rets := shard30Rets, memOut := shard30Out }

private theorem shard30_eval :
    interpUMemo 4 cecTier2UTbl [shard29Memo] 948 []
      (pushListRev shard30Args []) uf_501 shard30In =
      some (shard30Rets, shard30Out) := by
  t_kernel_rfl

theorem shard30_run :
    USlabRun cecRawMod "cec_check_equiv_sat" [i64, i32, i32, i32, i32] [.bool]
      shard30Args shard30In shard30Rets shard30Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard29Memo)
    (by t_kernel_rfl) shard29_run (fnId := 501) (by t_kernel_rfl) rfl shard30_eval

/-- Checkpointed shard 31: `cec_exec_hint_op` (fn 515, 289 steps). -/
@[expose] def shard31Args : List Nat :=
  [4256]
@[expose] def shard31Rets : List Nat := [1]
@[expose] def shard31In : WSlab :=
  shard30In.patchWords
    [(26, 4192)]
@[expose] def shard31Out : WSlab :=
  shard30Out
@[expose] def shard31Memo : UCallMemo :=
  { fnId := 515, args := shard31Args, memIn := shard31In,
    rets := shard31Rets, memOut := shard31Out }

private theorem shard31_eval :
    interpUMemo 4 cecTier2UTbl [shard30Memo] 949 []
      (pushListRev shard31Args []) uf_515 shard31In =
      some (shard31Rets, shard31Out) := by
  t_kernel_rfl

theorem shard31_run :
    USlabRun cecRawMod "cec_exec_hint_op" [i64] [.bool]
      shard31Args shard31In shard31Rets shard31Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard30Memo)
    (by t_kernel_rfl) shard30_run (fnId := 515) (by t_kernel_rfl) rfl shard31_eval

/-- Checkpointed shard 32: `cec_run_ctx` (fn 518, 1362 steps). -/
@[expose] def shard32Args : List Nat :=
  [4256]
@[expose] def shard32Rets : List Nat := [20]
@[expose] def shard32In : WSlab :=
  shard30In.patchWords
    [(26, 4180), (45, 12884901891), (46, 60129542147), (62, 0), (63, 0), (64, 0), (65, 0), (66,
    0), (67, 0), (74, 18446744069414584324), (75, 18446744073709551615), (76,
    18446744073709551615), (77, 4294967295), (81, 18446744073709551615), (82,
    18446744073709551615), (83, 18446744073709551615), (85, 18446744073709551615), (87,
    18446744073709551615), (93, 18446744073709551615)]
@[expose] def shard32Out : WSlab :=
  shard30Out.patchWords
    [(26, 4252), (49, 1)]
@[expose] def shard32Memo : UCallMemo :=
  { fnId := 518, args := shard32Args, memIn := shard32In,
    rets := shard32Rets, memOut := shard32Out }

private theorem shard32_eval :
    interpUMemo 4 cecTier2UTbl [shard31Memo] 952 []
      (pushListRev shard32Args []) uf_518 shard32In =
      some (shard32Rets, shard32Out) := by
  t_kernel_rfl

theorem shard32_run :
    USlabRun cecRawMod "cec_run_ctx" [i64] [i64]
      shard32Args shard32In shard32Rets shard32Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard31Memo)
    (by t_kernel_rfl) shard31_run (fnId := 518) (by t_kernel_rfl) rfl shard32_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
