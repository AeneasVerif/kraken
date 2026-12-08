module

import LeanQbe.T.LeanLCNF.Sem.E2E
import LeanQbe.T.LeanLCNF.Sem.Tactic
import LeanQbeTest.T.LcnfPerceusTest
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.CopyWiden

/-!
# FBIP `goodOset` Tier-P Symbolic Simulation Test (`LcnfE2EDemos`)

Pure symbolic-evaluation proof (`lcnf_sim`) + `perceus_sound` for the FBIP `isShared`-guarded
`oset` (`goodOsetMod`). The extracted-Lean arbitrary-host `lean_fn_compiled_*` demos moved to
`LeanQbe.T.LeanLCNF.E2EDemos` (certificates in `LeanQbe.T.{Amd64,Arm64}.LcnfC0E2ECert*`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfE2EDemos

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. `goodOset` Well-Formedness -/

theorem goodOset_wf :
    RcCheck LeanQbeTest.T.LcnfPerceusTest.goodOsetMod = true ∧
    perceusModWf LeanQbeTest.T.LcnfPerceusTest.goodOsetMod = true := by
  refine ⟨by decide, by decide⟩

/-! ## 2. Pure Symbolic Simulation on FBIP `goodOset` (`lcnf_sim` + `perceus_sound`) -/

theorem goodOset_pModuleOk_sim :
    PModuleOk LeanQbeTest.T.LcnfPerceusTest.goodOsetPEnv
      LeanQbeTest.T.LcnfPerceusTest.goodOsetMod := by
  intro d hd as Q _ _ ⟨_, x1, x2, y, has, hq⟩
  subst has
  rcases List.mem_singleton.mp hd with rfl
  lcnf_sim
  intro b
  cases b
  · lcnf_sim; exact hq
  · lcnf_sim; exact hq

/-- End-to-end `perceus_sound` proof for FBIP `isShared`-guarded `oset` (`goodOsetMod`) driven by
`lcnf_sim` in <15 lines. -/
theorem goodOset_perceus_sound :
    HModuleOk (hOfP LeanQbeTest.T.LcnfPerceusTest.goodOsetMod
        LeanQbeTest.T.LcnfPerceusTest.goodOsetPEnv)
      LeanQbeTest.T.LcnfPerceusTest.goodOsetMod :=
  perceus_sound (by decide) (by decide) goodOset_pModuleOk_sim


#assert_std3 goodOset_wf
#assert_std3 goodOset_pModuleOk_sim
#assert_std3 goodOset_perceus_sound

end LeanQbeTest.T.LcnfE2EDemos
