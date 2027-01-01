/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.LcnfC0FullCertX64
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0RecDemoProof
public import LeanQbe.T.MainCertScc
import LeanQbe.T.MainCertSccElab
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.LeanLCNF.LcnfC0RecDemo
meta import LeanQbe.T.MainHints

/-!
# SysV x86-64 `compile_linked_budget_scc!` Certificate for `RecDemo.listSum`

Structurally recursive Lean `LCNF` program certified through `compile_linked_budget_scc!`
(`maxFrame = 32`, `minEntry = 360`, depth `D = 16`, `exportBound = 872 ≤ 2048`) and
compositionally appended onto `rtC0CoreSccCertX64` (`80` pure-C0 runtime functions,
`exits = ["lcnf_panic"]`, `nX = 64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T LeanQbe.T.LeanLCNF
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-! ## 1. `compile_linked_budget_scc!` & Compositional `LinkedCertScc.append` -/

compile_linked_budget_scc! recDemoX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  recDemoBudgetMod 1 (maxBound := recDemoExportBound)
  (exportBounds := [(recDemoListSumName, recDemoExportBound)])
  (ext := rtC0CoreAllExt) (extSigs := rtC0CoreMod.fns.map Fn.sig)
  (exits := rtExitSyms) (nX := 64) (flat := true)

/-- Full `81`-function SysV x86-64 `LinkedCertScc` combining `rtC0CoreCert` (`80` fns)
and `recDemoX64ProgCert` (`1` `.recBudgetSCC` fn, `bound = 872`, `maxBound = 2048`). -/
@[expose] noncomputable def recDemoX64Cert :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      recDemoLinkedMod [] rtExitSyms 64 (Nat.max 2048 recDemoExportBound) [] :=
  rtC0CoreSccCertX64.append recDemoX64ProgCert rfl (by t_kernel_rfl) (by t_kernel_rfl)

theorem recDemoX64ProgCert_numChunks : recDemoX64ProgCert.numChunks = 1 := rfl

theorem recDemoX64Cert_listSum_bound :
    recDemoX64Cert.bound recDemoListSumName = 872 := rfl

/-! ## 2. Semantic Bridge & `x64Target.FnSpec` (`fnSpec_host_src_of_le`) -/

theorem recDemoX64_listSum_sem :
    ∀ xs m Q X, listSumSpec recDemoDepthBudget xs m Q X →
      recDemoX64Cert.sem (fun _ _ _ _ _ _ _ => False) recDemoListSumName [i64, i64] [i64]
        xs m Q X :=
  recDemoCert_listSum_sem recDemoX64Cert ⟨rtC0CoreSccCertX64.chunks, _, _, _, rfl⟩

theorem recDemoX64_listSum_fnSpec :
    x64Target.Defined recDemoX64Cert.host recDemoListSumName ∧
      x64Target.FnSpec recDemoX64Cert.host recDemoListSumName (listSumSpec recDemoDepthBudget)
        (recDemoX64Cert.bound recDemoListSumName) 64 :=
  recDemoCert_listSum_fnSpec recDemoX64Cert (by decide) (by decide) recDemoX64_listSum_sem

/-! ## 3. Closed Concrete SysV x86-64 `Eventually` Execution Witnesses -/

/-- Closed x86-64 machine execution (`Eventually (step1 recDemoX64Cert.host.exe)`) of
`RecDemo.listSum` on concrete `[10, 20, 30]` (`72` bytes @ `0x1000#64`), returning
`boxNat 60 = 121#64` in `%rax` (`XPost := False`). -/
theorem recDemoX64_listSum_10_20_30_run :
    letI : Host := recDemoX64Cert.host
    Eventually (step1 recDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = boxNat 60)
      ⟨x64Init.initState (as := [i64, i64]) (recDemoX64Cert.bound recDemoListSumName)
          recList3Bytes (0#64, 0x1000#64, ()),
        Labels.label! recDemoListSumName⟩ :=
  eventually_weaken _ _ _ _
    (fun st ⟨hpc, hrax⟩ => ⟨hpc, by simpa [x64Init, RecDemo.listSum] using hrax⟩)
    (recDemoCert_listSum_eventually recDemoX64Cert x64Init (by decide) (by decide) (by decide)
      recDemoX64_listSum_sem recList3Bytes 0#64 0x1000#64 [10, 20, 30]
      (by rw [recList3Bytes_length]; decide) (by decide) (by decide) recList3_listNatAt
      (by decide))

/-- Closed x86-64 machine execution (`Eventually (step1 recDemoX64Cert.host.exe)`) of
`RecDemo.listSum` on `[]` (`1#64`), returning `boxNat 0 = 1#64` in `%rax`. -/
theorem recDemoX64_listSum_nil_run :
    letI : Host := recDemoX64Cert.host
    Eventually (step1 recDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = boxNat 0)
      ⟨x64Init.initState (as := [i64, i64]) (recDemoX64Cert.bound recDemoListSumName)
          [] (0#64, 1#64, ()),
        Labels.label! recDemoListSumName⟩ :=
  eventually_weaken _ _ _ _
    (fun st ⟨hpc, hrax⟩ => ⟨hpc, by simpa [x64Init, RecDemo.listSum] using hrax⟩)
    (recDemoCert_listSum_eventually recDemoX64Cert x64Init (by decide) (by decide) (by decide)
      recDemoX64_listSum_sem [] 0#64 1#64 []
      (by decide) (by decide) (by decide) recListNil_listNatAt (by decide))

end LeanQbe.T.Amd64
