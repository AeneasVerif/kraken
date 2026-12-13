/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 Vertical Slice for `MainLinkSccAuto` (`MainLinkSccAutoX64Test`)

Strictly x86-64 isolated leaf test (`0` `public import`, `0` Arm64/`Kraken.AArch64` imports,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. Loads the out-of-order 6-function mini-kernel SCC (`lookup_const`, `fact_rec`, 3-fn
   `whnf ↔ infer ↔ defeq`, `check_expr`) via `cpp0_file! (wf := true, cyclic := true)`.
2. Runs `MainLinkSccAuto.autoLinkSccTables` on SysV x86-64 (`x64Target`, `x64Layout`,
   `x64LegalTarget`, `x64LabelClean`) in a single kernel pass, automatically computing tight
   `BudgetFn` (`maxFrame = Rega.effFrame + 8`, conservative `minEntry`), partitioning singleton
   acyclic SCCs into `ChunkTables.acyc` and cyclic/self-recursive SCCs into
   `ChunkTables.recBudgetSCC`, and verifying `checkLinkSccListTables`.
3. Proves `AutoLinkedSccTables.partition_tight` AND end-to-end `linkChunksTables_fnSpec` linking
   (`x64Target.Defined` + `x64Target.FnSpec`) for ALL 6 functions via
   `AutoLinkedSccTables.fnSpec_host_nil`, plus strict `<= std3` axiom audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.MainLinkSccAutoX64Test

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

-- Arch-isolation guard: zero Arm64 / AArch64 imports
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "MainLinkSccAutoX64Test"

local instance : PostPairOkTables x64Target where
  label_mem _ := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_correct _ := x64_postPair_lowerFn_tables_correct

/-! ## 1. Load Mini-Kernel SCC via `cpp0_file! (cyclic := true)` & Splice x86-64 Hints -/

cpp0_file! (wf := true, cyclic := true) mini_lk "LeanQbeTest/T/main_link_scc_auto_mini_lk.cpp"

private noncomputable def miniLkCleanMod : Module :=
  { fns := mini_lk_fns, externs := [], exits := [] }

private noncomputable def miniLkAutoCfg : AutoBudgetCfg :=
  { sccMaxBound := 4096 }

splice_module_hints miniLkX64Hints x64Target.toIsa x64LegalTarget mini_lk_fns

private noncomputable def x64HintsOf : Fn → x64Target.toIsa.Hints :=
  hintsOfZipped miniLkCleanMod.fns miniLkX64Hints (miniLkX64Hints.headD {})

/-! ## 2. Single-Pass Automated Tarjan SCC → `ChunkTables` + Host Linking -/

private theorem x64AutoLinked_ok :
    (autoLinkSccTables x64Target x64Layout x64LegalTarget [] [] 0
      x64HintsOf miniLkAutoCfg miniLkCleanMod).isOk = true := by
  t_kernel_rfl

private noncomputable def x64AutoLinked :
    AutoLinkedSccTables x64Target x64Layout x64LegalTarget [] [] 0
      x64HintsOf miniLkAutoCfg miniLkCleanMod :=
  autoLinkSccTablesGet x64Target x64Layout x64LegalTarget [] [] 0
    x64HintsOf miniLkAutoCfg miniLkCleanMod x64AutoLinked_ok

/-- Universal partition & tight-budget certificate on x86-64: exact 4 SCCs matching
`sccOrder miniLkCleanMod.fns` (`.acyc` for `lookup_const`/`check_expr`, `.recBudgetSCC` with tight
`maxFrame = effFrame + 8` and `maxFrame ≤ minEntry` for `fact_rec` and `{whnf, infer, defeq}`). -/
theorem miniLk_x64_partition_tight :
    x64AutoLinked.chunks.map ChunkTables.fns = sccOrder miniLkCleanMod.fns ∧
    ∀ p ∈ x64AutoLinked.chunks.zip (sccOrder miniLkCleanMod.fns),
      ChunkMatchesAutoScc x64HintsOf miniLkAutoCfg p.1 p.2 :=
  x64AutoLinked.partition_tight

/-- End-to-end verified SysV x86-64 host linking for ALL 6 functions (acyclic leaf, self-recursive
singleton, 3-function `whnf ↔ infer ↔ defeq` SCC, and top entrypoint) via
`MainLinkSccAuto` (`linkChunksTables_fnSpec`). -/
theorem miniLk_x64_all_fnSpec {f : Fn} (hf : f ∈ miniLkCleanMod.fns) :
    x64Target.Defined x64AutoLinked.host f.name ∧
    x64Target.FnSpec x64AutoLinked.host f.name
      (legalEnv x64LegalTarget
        (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) x64AutoLinked.chunks))
        f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
      (x64AutoLinked.bound f.name) 0 :=
  x64AutoLinked.fnSpec_host_nil x64LabelClean rfl mini_lk_fns_wf hf

/-! ## 3. Strict `<= std3` Axiom Audit -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``miniLk_x64_partition_tight
  , ``miniLk_x64_all_fnSpec
  ]

end LeanQbeTest.T.MainLinkSccAutoX64Test
