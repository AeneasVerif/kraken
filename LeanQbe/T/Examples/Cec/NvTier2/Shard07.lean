/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard03
public import LeanQbe.T.Examples.Cec.NvTier2.Shard04
public import LeanQbe.T.Examples.Cec.NvTier2.Shard05
public import LeanQbe.T.Examples.Cec.NvTier2.Shard06
public import LeanQbe.T.Examples.Cec.NvTier2.Shard02
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard07
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Checkpointed shard 20: `kissat_parse_dimacs_body_impl` (fn 129, 9168 steps). -/
@[expose] def shard20Args : List Nat :=
  [9264, 5209]
@[expose] def shard20Rets : List Nat := [1]
@[expose] def shard20In : WSlab :=
  shard3Out
@[expose] def shard20Out : WSlab :=
  shard19Out
@[expose] def shard20Memo : UCallMemo :=
  { fnId := 129, args := shard20Args, memIn := shard20In,
    rets := shard20Rets, memOut := shard20Out }

private theorem shard20_eval :
    interpUMemo 4 cecTier2UTbl [shard7Memo, shard8Memo, shard9Memo, shard10Memo, shard11Memo,
    shard12Memo, shard13Memo, shard14Memo, shard15Memo, shard16Memo, shard17Memo, shard18Memo,
    shard19Memo] 768 []
      (pushListRev shard20Args []) uf_129 shard20In =
      some (shard20Rets, shard20Out) := by
  t_kernel_rfl

theorem shard20_run :
    USlabRun cecRawMod "kissat_parse_dimacs_body_impl" [i64, i64] [i64]
      shard20Args shard20In shard20Rets shard20Out :=
by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles
    (cache := [shard7Memo, shard8Memo, shard9Memo, shard10Memo, shard11Memo, shard12Memo,
    shard13Memo, shard14Memo, shard15Memo, shard16Memo, shard17Memo, shard18Memo, shard19Memo])
    (fnId := 129) ?_ (by t_kernel_rfl) rfl shard20_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show cecSigs[shard7Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard7_run
  · rw [show cecSigs[shard8Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard8_run
  · rw [show cecSigs[shard9Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard9_run
  · rw [show cecSigs[shard10Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard10_run
  · rw [show cecSigs[shard11Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard11_run
  · rw [show cecSigs[shard12Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard12_run
  · rw [show cecSigs[shard13Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard13_run
  · rw [show cecSigs[shard14Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard14_run
  · rw [show cecSigs[shard15Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard15_run
  · rw [show cecSigs[shard16Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard16_run
  · rw [show cecSigs[shard17Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard17_run
  · rw [show cecSigs[shard18Memo.fnId]? = some
      ("kissat_parse_clause", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard18_run
  · rw [show cecSigs[shard19Memo.fnId]? = some
      ("kissat_defrag_vectors", [i64], []) by t_kernel_rfl] at hsig
    cases hsig; exact shard19_run

/-- Checkpointed shard 21: `kissat_parse_dimacs_body` (fn 130, 3 steps). -/
@[expose] def shard21Args : List Nat :=
  [9264, 5209]
@[expose] def shard21Rets : List Nat := [1]
@[expose] def shard21In : WSlab :=
  shard3Out
@[expose] def shard21Out : WSlab :=
  shard19Out
@[expose] def shard21Memo : UCallMemo :=
  { fnId := 130, args := shard21Args, memIn := shard21In,
    rets := shard21Rets, memOut := shard21Out }

private theorem shard21_eval :
    interpUMemo 4 cecTier2UTbl [shard20Memo] 769 []
      (pushListRev shard21Args []) uf_130 shard21In =
      some (shard21Rets, shard21Out) := by
  t_kernel_rfl

theorem shard21_run :
    USlabRun cecRawMod "kissat_parse_dimacs_body" [i64, i64] [i64]
      shard21Args shard21In shard21Rets shard21Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard20Memo)
    rfl shard20_run (fnId := 130) (by t_kernel_rfl) rfl shard21_eval

/-- Checkpointed shard 22: `kissat_analyze` (fn 189, 1775 steps). -/
@[expose] def shard22Args : List Nat :=
  [9264]
@[expose] def shard22Rets : List Nat := [1]
@[expose] def shard22In : WSlab :=
  shard19Out.patchWords
    [(387, 62), (653, 85), (664, 8), (665, 6), (666, 1), (667, 99999981), (668, 30), (704, 32),
    (711, 1), (712, 2), (745, 0), (790, 143835912105754369), (791, 143835907860922879), (1190,
    4294967297), (1191, 4294967297), (1192, 4294967297), (1193, 4294967297), (1296,
    9223372045444710399), (1297, 9223372051887161345), (1298, 9223372051887161345), (1299,
    9223372073361997828), (1402, 8589934592), (1403, 38654705669), (1404, 47244640263), (1405,
    64424509453), (1508, 4294967296), (1509, 17179869186), (1510, 21474836483), (1511,
    30064771078), (2463, 25769803777), (2568, 4294967295), (2569, 8589934599), (2674,
    17179869265), (2678, 17179869249), (2679, 25769803849), (2680, 57), (2684, 8589934632), (2686,
    32), (3940, 4294967297), (3941, 4294967297), (3942, 4294967297), (3943, 4294967297), (4151,
    12884901888), (4152, 21474836484), (4153, 30064771078), (4154, 8589934593), (5143,
    12884901891), (5144, 17179869184), (5146, 8589934595), (5147, 25769803781), (5152,
    8589934595), (5153, 42949672964), (5155, 12884901891), (5156, 51539607557), (29464,
    18446744069414584320), (29465, 18446744073709551615), (29466, 4294967295), (29468,
    23622320139), (29469, 18446744069414584344), (29470, 9223372049739677695), (29475,
    18446744073709551615), (29479, 18446744073709551615), (29480, 18446744073709551615), (29484,
    128849018894), (29485, 18446744073709551615), (29490, 18446744071562067976), (29491,
    18446744073709551615), (29492, 18446744073709551615), (29494, 18446744073709551615), (29495,
    18446744073709551615), (29496, 9223372071214514175), (29497, 10737418253), (29498,
    18446744069414584338), (29499, 18446744073709551615), (29500, 9223372045444710399), (29501,
    10737418251), (29502, 12884901894), (29503, 18446744069414584344), (29504, 17179869183),
    (29505, 34359738368), (29506, 12), (41626, 34359738368), (41627, 25769803788), (41628,
    51539607560)]
@[expose] def shard22Out : WSlab :=
  shard19Out.patchWords
    [(387, 62), (653, 85), (664, 1), (667, 99999981), (668, 30), (670, 1), (689, 1), (704, 32),
    (710, 1), (711, 1), (712, 2), (722, 1), (745, 7), (775, 1), (790, 511), (1084, 4917737555064),
    (1402, 8589934593), (1403, 38654705669), (1404, 47244640263), (1405, 64424509453), (1508,
    4294967296), (1509, 17179869186), (1510, 21474836483), (1511, 30064771078), (1614,
    34359738369), (2144, 18446744073709551615), (2250, 12884901887), (2463, 25769803777), (2568,
    4294967295), (2569, 8589934599), (2674, 17179869265), (2678, 17179869249), (2679,
    25769803849), (2680, 57), (2684, 8589934632), (2686, 32), (3518, 21474836487), (3519,
    17179869190), (3520, 4294967298), (3940, 4294967297), (3941, 4294967297), (3942, 4294967297),
    (3943, 4294967297), (4151, 12884901888), (4152, 21474836484), (4153, 30064771078), (4154,
    8589934593), (5143, 12884901891), (5144, 17179869184), (5146, 8589934595), (5147,
    25769803781), (5152, 8589934595), (5153, 42949672964), (5155, 12884901891), (5156,
    51539607557), (29464, 18446744069414584320), (29465, 18446744073709551615), (29466,
    4294967295), (29468, 23622320139), (29469, 18446744069414584344), (29470,
    9223372049739677695), (29475, 18446744073709551615), (29479, 18446744073709551615), (29480,
    18446744073709551615), (29484, 128849018894), (29485, 18446744073709551615), (29490,
    18446744071562067976), (29491, 18446744073709551615), (29492, 18446744073709551615), (29494,
    18446744073709551615), (29495, 18446744073709551615), (29496, 9223372071214514175), (29497,
    10737418253), (29498, 18446744069414584338), (29499, 18446744073709551615), (29500,
    9223372045444710399), (29501, 10737418251), (29502, 12884901894), (29503,
    18446744069414584344), (29504, 17179869183), (29505, 34359738368), (29506, 12), (41626,
    34359738368), (41627, 25769803788), (41628, 51539607560)]
@[expose] def shard22Memo : UCallMemo :=
  { fnId := 189, args := shard22Args, memIn := shard22In,
    rets := shard22Rets, memOut := shard22Out }

private theorem shard22_eval :
    interpUMemo 4 cecTier2UTbl [] 107 []
      (pushListRev shard22Args []) uf_189 shard22In =
      some (shard22Rets, shard22Out) := by
  t_kernel_rfl

theorem shard22_run :
    USlabRun cecRawMod "kissat_analyze" [i64] [i64]
      shard22Args shard22In shard22Rets shard22Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 189)
    (by t_kernel_rfl) rfl shard22_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
