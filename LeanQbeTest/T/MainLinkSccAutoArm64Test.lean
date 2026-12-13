/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 Vertical Slice for `MainLinkSccAuto` (`MainLinkSccAutoArm64Test`)

Strictly AArch64 isolated leaf test (`0` `public import`, `0` Amd64/`Kraken.X64` imports,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. Loads the out-of-order 6-function mini-kernel SCC (`lookup_const`, `fact_rec`, 3-fn
   `whnf ↔ infer ↔ defeq`, `check_expr`) via `cpp0_file! (wf := true, cyclic := true)`.
2. Runs `MainLinkSccAuto.autoLinkSccTables` on AAPCS64 AArch64 (`armTarget`, `armLayout`,
   `armLegalTarget`, `armLabelClean`) in a single kernel pass, automatically computing tight
   `BudgetFn` (`maxFrame = Rega.effFrame + raBytes`, conservative `minEntry`), partitioning
   singleton acyclic SCCs into `ChunkTables.acyc` and cyclic/self-recursive SCCs into
   `ChunkTables.recBudgetSCC`, and verifying `checkLinkSccListTables`.
3. Proves `AutoLinkedSccTables.partition_tight` AND end-to-end `linkChunksTables_fnSpec` linking
   (`armTarget.Defined` + `armTarget.FnSpec`) for ALL 6 functions via
   `AutoLinkedSccTables.fnSpec_host_nil`, plus strict `<= std3` axiom audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.MainLinkSccAutoArm64Test

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

-- Arch-isolation guard: zero X64 / Amd64 imports
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "MainLinkSccAutoArm64Test"

local instance : PostPairOkTables armTarget where
  label_mem _ := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_correct _ := armPostPair_lowerFn_tables_correct

/-! ## 1. Load Mini-Kernel SCC via `cpp0_file! (cyclic := true)` & Splice AArch64 Hints -/

cpp0_file! (wf := true, cyclic := true) mini_lk "LeanQbeTest/T/main_link_scc_auto_mini_lk.cpp"

private noncomputable def miniLkCleanMod : Module :=
  { fns := mini_lk_fns, externs := [], exits := [] }

private noncomputable def miniLkAutoCfg : AutoBudgetCfg :=
  { sccMaxBound := 4096 }

splice_module_hints miniLkArm64Hints armTarget.toIsa armLegalTarget mini_lk_fns

private noncomputable def arm64HintsOf : Fn → armTarget.toIsa.Hints :=
  hintsOfZipped miniLkCleanMod.fns miniLkArm64Hints (miniLkArm64Hints.headD {})

/-! ## 2. Single-Pass Automated Tarjan SCC → `ChunkTables` + Host Linking -/

private theorem arm64AutoLinked_ok :
    (autoLinkSccTables armTarget armLayout armLegalTarget [] [] 0
      arm64HintsOf miniLkAutoCfg miniLkCleanMod).isOk = true := by
  t_kernel_rfl

private noncomputable def arm64AutoLinked :
    AutoLinkedSccTables armTarget armLayout armLegalTarget [] [] 0
      arm64HintsOf miniLkAutoCfg miniLkCleanMod :=
  autoLinkSccTablesGet armTarget armLayout armLegalTarget [] [] 0
    arm64HintsOf miniLkAutoCfg miniLkCleanMod arm64AutoLinked_ok

/-- Universal partition & tight-budget certificate on AArch64: exact 4 SCCs matching
`sccOrder miniLkCleanMod.fns` (`.acyc` for `lookup_const`/`check_expr`, `.recBudgetSCC` with tight
`maxFrame = effFrame + raBytes` and `maxFrame ≤ minEntry` for `fact_rec` and
`{whnf, infer, defeq}`). -/
theorem miniLk_arm64_partition_tight :
    arm64AutoLinked.chunks.map ChunkTables.fns = sccOrder miniLkCleanMod.fns ∧
    ∀ p ∈ arm64AutoLinked.chunks.zip (sccOrder miniLkCleanMod.fns),
      ChunkMatchesAutoScc arm64HintsOf miniLkAutoCfg p.1 p.2 :=
  arm64AutoLinked.partition_tight

/-- End-to-end verified AAPCS64 AArch64 host linking for ALL 6 functions (acyclic leaf,
self-recursive singleton, 3-function `whnf ↔ infer ↔ defeq` SCC, and top entrypoint) via
`MainLinkSccAuto` (`linkChunksTables_fnSpec`). -/
theorem miniLk_arm64_all_fnSpec {f : Fn} (hf : f ∈ miniLkCleanMod.fns) :
    armTarget.Defined arm64AutoLinked.host f.name ∧
    armTarget.FnSpec arm64AutoLinked.host f.name
      (legalEnv armLegalTarget
        (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) arm64AutoLinked.chunks))
        f.name (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs))
      (arm64AutoLinked.bound f.name) 0 :=
  arm64AutoLinked.fnSpec_host_nil armLabelClean rfl mini_lk_fns_wf hf

/-! ## 3. Strict `<= std3` Axiom Audit -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``miniLk_arm64_partition_tight
  , ``miniLk_arm64_all_fnSpec
  ]

end LeanQbeTest.T.MainLinkSccAutoArm64Test
