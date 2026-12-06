module

public import LeanQbe.T.LeanLCNF.E2EDemos
public import LeanQbe.T.Amd64.LcnfC0FullCertX64
public import LeanQbe.T.Amd64.LcnfC0RecDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0TreeDemoCertX64
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
meta import Lean
import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64
meta import LeanQbe.T.LeanLCNF.E2EDemos
meta import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
meta import Kraken.X64.Syntax
meta import LeanQbe.T.MainHints

/-!
# End-to-End SysV x86-64 `lean_fn_compiled` Certificates (`LcnfC0E2ECertX64`)

Arbitrary-host (`[hh : Host]` containing `cert.code` at `k₀`, unique labels, `lcnf_panic`
defined) x86-64 native machine-code compilation theorems instantiated from the target-parametric
proofs in `LeanQbe.T.LeanLCNF.E2EDemos` while reusing pre-verified runtime/demo certificates
with ZERO runtime recompilation and ZERO hand-written Tier-H or Tier-T WP:

1. `e2eAddNatX64_fnSpec` (`E2EAddNat.addNat`, `lean_fn_compiled_acyclic`)
2. `e2eFactAccX64_fnSpec` (`E2EFactAcc.factAcc`, `lean_fn_compiled_loop`)
3. `e2eListSumX64_fnSpec` (`RecDemo.listSum`, `lean_fn_compiled_scc` reusing `recDemoX64Cert`)
4. `e2eTreeSumX64_fnSpec` & `e2eTreeSizeX64_fnSpec` (`TreeDemo.{treeSum,treeSize}`, reusing
   `treeDemoX64Cert`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LcnfC0E2ECertX64

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem LeanQbe.T.Amd64
open LeanQbe.T.LeanLCNF.E2EDemos Kraken

/-! ## 1. `E2EAddNat.addNat` (`lean_fn_compiled_acyclic` + `linkRtC0Cert rtC0CoreCert`) -/

linked_seg_cert! e2eAddNatX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod e2eAddNatTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 1)

noncomputable def e2eAddNatX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      e2eAddNatLinkedMod [] rtExitSyms 64 2048 :=
  linkRtC0Cert rtC0CoreCert e2eAddNatX64ProgCert (by t_kernel_rfl)

theorem e2eAddNatLinkedMod_x64_legalSig :
    LegalSigAll x64LegalTarget e2eAddNatLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Arbitrary-host x86-64 machine-code theorem for extracted `E2EAddNat.addNat`. -/
theorem e2eAddNatX64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eAddNatX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g) :
    x64Target.Defined hh e2eAddNatName ∧
      x64Target.FnSpec hh e2eAddNatName
        (encSpec2 (e2eAddNatLcMod.decls[0])
          (fun a b _ _ _ => E2EAddNat.addNat a b < 2 ^ 63) E2EAddNat.addNat)
        (e2eAddNatX64Cert.bound e2eAddNatName) 64 :=
  e2eAddNat_compiled e2eAddNatX64Cert hh k₀ hc hu hexits
    e2eAddNatLinkedMod_x64_legalSig

/-! ## 2. `E2EFactAcc.factAcc` (`lean_fn_compiled_loop` + `linkRtC0Cert rtC0CoreCert`) -/

linked_seg_cert! e2eFactAccX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod e2eFactAccTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 1)

noncomputable def e2eFactAccX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      e2eFactAccLinkedMod [] rtExitSyms 64 2048 :=
  linkRtC0Cert rtC0CoreCert e2eFactAccX64ProgCert (by t_kernel_rfl)

theorem e2eFactAccLinkedMod_x64_legalSig :
    LegalSigAll x64LegalTarget e2eFactAccLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Arbitrary-host x86-64 machine-code theorem for extracted `E2EFactAcc.factAcc` (`k = 20`). -/
theorem e2eFactAccX64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eFactAccX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g) :
    x64Target.Defined hh e2eFactAccName ∧
      x64Target.FnSpec hh e2eFactAccName
        (encSpec2 (e2eFactAccLcMod.decls[0])
          (fun n acc _ _ _ =>
            n ≤ 20 ∧ n < 2 ^ 63 ∧ acc < 2 ^ 63 ∧ E2EFactAcc.factAcc n acc < 2 ^ 63)
          E2EFactAcc.factAcc)
        (e2eFactAccX64Cert.bound e2eFactAccName) 64 :=
  e2eFactAcc_compiled e2eFactAccX64Cert hh k₀ hc hu hexits
    e2eFactAccLinkedMod_x64_legalSig 20

/-! ## 3. Reusing `recDemoX64Cert` & `treeDemoX64Cert` (Zero Recompilation) -/

/-- Arbitrary-host x86-64 `lean_fn_compiled_scc` theorem for `RecDemo.listSum` reusing
`recDemoX64Cert`. -/
theorem e2eListSumX64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : recDemoX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g) :
    x64Target.Defined hh recDemoListSumName ∧
      x64Target.FnSpec hh recDemoListSumName
        (encSpec1 (recDemoLcMod.decls[0])
          (fun xs _ _ _ => xs.length < recDemoDepthBudget ∧ RecDemo.listSum xs < 2 ^ 63)
          RecDemo.listSum)
        (recDemoX64Cert.bound recDemoListSumName) 64 :=
  recDemo_listSum_compiled recDemoX64Cert hh k₀ hc hu hexits
    rtC0CoreCert rtC0CoreSccCertX64.callsCheck
    ⟨_, _, _, _, _, rfl⟩ recDemoLinkedMod_fns_wf
    (by rw [recDemoX64Cert_listSum_bound]; decide) (by decide) (by decide)

/-- Arbitrary-host x86-64 `lean_fn_compiled_scc` theorem for `TreeDemo.treeSum` reusing
`treeDemoX64Cert`. -/
theorem e2eTreeSumX64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g) :
    x64Target.Defined hh treeDemoSumName ∧
      x64Target.FnSpec hh treeDemoSumName
        (encSpec1 (treeDemoLcMod.decls[0])
          (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSum t < 2 ^ 63)
          TreeDemo.treeSum)
        (treeDemoX64Cert.bound treeDemoSumName) 64 :=
  treeDemo_treeSum_compiled treeDemoX64Cert hh k₀ hc hu hexits
    rtC0CoreCert rtC0CoreSccCertX64.callsCheck
    ⟨_, _, _, _, _, _, _, _, rfl⟩ treeDemoLinkedMod_fns_wf
    (by rw [treeDemoX64Cert_treeSum_bound]; decide) (by decide) (by decide)

/-- Arbitrary-host x86-64 `lean_fn_compiled_scc` theorem for `TreeDemo.treeSize` reusing
`treeDemoX64Cert`. -/
theorem e2eTreeSizeX64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g) :
    x64Target.Defined hh treeDemoSizeName ∧
      x64Target.FnSpec hh treeDemoSizeName
        (encSpec1 (treeDemoLcMod.decls[1])
          (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSize t < 2 ^ 63)
          TreeDemo.treeSize)
        (treeDemoX64Cert.bound treeDemoSizeName) 64 :=
  treeDemo_treeSize_compiled treeDemoX64Cert hh k₀ hc hu hexits
    rtC0CoreCert rtC0CoreSccCertX64.callsCheck
    ⟨_, _, _, _, _, rfl⟩ treeDemoLinkedMod_fns_wf
    (by rw [treeDemoX64Cert_treeSize_bound]; decide) (by decide) (by decide)

end LeanQbe.T.Amd64.LcnfC0E2ECertX64
