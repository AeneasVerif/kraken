module

public import LeanQbe.T.LeanLCNF.E2EDemos
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64
public import LeanQbe.T.Arm64.LcnfC0RecDemoCertArm64
public import LeanQbe.T.Arm64.LcnfC0TreeDemoCertArm64
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.LcnfDemoOracle
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FullCertArm64
meta import LeanQbe.T.Arm64.LcnfDemoOracle
meta import LeanQbe.T.LeanLCNF.E2EDemos
meta import LeanQbe.T.LeanLCNF.LcnfC0LinkKit

/-!
# End-to-End AAPCS64 Arm64 `lean_fn_compiled` Certificates (`LcnfC0E2ECertArm64`)

Arbitrary-host (`[hh : Host]` containing `cert.code` at `k₀`, unique labels, `lcnf_panic`
defined) AArch64 native machine-code compilation theorems instantiated from the target-parametric
proofs in `LeanQbe.T.LeanLCNF.E2EDemos` while reusing pre-verified runtime/demo certificates
with ZERO runtime recompilation and ZERO hand-written Tier-H or Tier-T WP:

1. `e2eAddNatArm64_fnSpec` (`E2EAddNat.addNat`, `lean_fn_compiled_acyclic`)
2. `e2eFactAccArm64_fnSpec` (`E2EFactAcc.factAcc`, `lean_fn_compiled_loop`)
3. `e2eListSumArm64_fnSpec` (`RecDemo.listSum`, `lean_fn_compiled_scc` reusing `recDemoArm64Cert`)
4. `e2eTreeSumArm64_fnSpec` & `e2eTreeSizeArm64_fnSpec` (`TreeDemo.{treeSum,treeSize}`, reusing
   `treeDemoArm64Cert`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LcnfC0E2ECertArm64

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem LeanQbe.T.Arm64
open LeanQbe.T.LeanLCNF.E2EDemos
open scoped LeanQbe.T

/-! ## 1. `E2EAddNat.addNat` (`lean_fn_compiled_acyclic` + `linkRtC0Cert rtC0CoreArm64Cert`) -/

linked_seg_cert! e2eAddNatArm64ProgCert armTarget armLayout armLegalTarget armLabelClean
  (lcnfProgMod e2eAddNatTfs) (hints := LcnfDemoOracle.e2eAddNatHints)
  (ext := rtC0CoreArm64AllExt) (exits := rtExitSyms)
  (nX := 64) (chunkSize := 1) (maxBound := 2048) (maxDirs := 600)

noncomputable def e2eAddNatArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      e2eAddNatLinkedMod [] rtExitSyms 64 2048 :=
  linkRtC0Cert rtC0CoreArm64Cert e2eAddNatArm64ProgCert (by t_kernel_rfl)

theorem e2eAddNatLinkedMod_arm64_legalSig :
    LegalSigAll armLegalTarget e2eAddNatLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Arbitrary-host AArch64 machine-code theorem for extracted `E2EAddNat.addNat`. -/
theorem e2eAddNatArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eAddNatArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh e2eAddNatName ∧
      armTarget.FnSpec hh e2eAddNatName
        (encSpec2 (e2eAddNatLcMod.decls[0])
          (fun a b _ _ _ => E2EAddNat.addNat a b < 2 ^ 63) E2EAddNat.addNat)
        (e2eAddNatArm64Cert.bound e2eAddNatName) 64 :=
  e2eAddNat_compiled e2eAddNatArm64Cert hh k₀ hc hu hexits
    e2eAddNatLinkedMod_arm64_legalSig

/-! ## 2. `E2EFactAcc.factAcc` (`lean_fn_compiled_loop` + `linkRtC0Cert rtC0CoreArm64Cert`) -/

linked_seg_cert! e2eFactAccArm64ProgCert armTarget armLayout armLegalTarget armLabelClean
  (lcnfProgMod e2eFactAccTfs) (hints := LcnfDemoOracle.e2eFactAccHints)
  (ext := rtC0CoreArm64AllExt) (exits := rtExitSyms)
  (nX := 64) (chunkSize := 1) (maxBound := 2048) (maxDirs := 600)

noncomputable def e2eFactAccArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      e2eFactAccLinkedMod [] rtExitSyms 64 2048 :=
  linkRtC0Cert rtC0CoreArm64Cert e2eFactAccArm64ProgCert (by t_kernel_rfl)

theorem e2eFactAccLinkedMod_arm64_legalSig :
    LegalSigAll armLegalTarget e2eFactAccLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Arbitrary-host AArch64 machine-code theorem for extracted `E2EFactAcc.factAcc` (`k = 20`). -/
theorem e2eFactAccArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eFactAccArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh e2eFactAccName ∧
      armTarget.FnSpec hh e2eFactAccName
        (encSpec2 (e2eFactAccLcMod.decls[0])
          (fun n acc _ _ _ =>
            n ≤ 20 ∧ n < 2 ^ 63 ∧ acc < 2 ^ 63 ∧ E2EFactAcc.factAcc n acc < 2 ^ 63)
          E2EFactAcc.factAcc)
        (e2eFactAccArm64Cert.bound e2eFactAccName) 64 :=
  e2eFactAcc_compiled e2eFactAccArm64Cert hh k₀ hc hu hexits
    e2eFactAccLinkedMod_arm64_legalSig 20

/-! ## 3. Reusing `recDemoArm64Cert` & `treeDemoArm64Cert` (Zero Recompilation) -/

/-- Arbitrary-host AArch64 `lean_fn_compiled_scc` theorem for `RecDemo.listSum` reusing
`recDemoArm64Cert`. -/
theorem e2eListSumArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : recDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh recDemoListSumName ∧
      armTarget.FnSpec hh recDemoListSumName
        (encSpec1 (recDemoLcMod.decls[0])
          (fun xs _ _ _ => xs.length < recDemoDepthBudget ∧ RecDemo.listSum xs < 2 ^ 63)
          RecDemo.listSum)
        (recDemoArm64Cert.bound recDemoListSumName) 64 :=
  recDemo_listSum_compiled recDemoArm64Cert hh k₀ hc hu hexits
    rtC0CoreArm64Cert rtC0CoreSccCertArm64.callsCheck
    ⟨_, _, _, _, _, rfl⟩ recDemoLinkedMod_fns_wf
    (by rw [recDemoArm64Cert_listSum_bound]; decide) (by decide) (by decide)

/-- Arbitrary-host AArch64 `lean_fn_compiled_scc` theorem for `TreeDemo.treeSum` reusing
`treeDemoArm64Cert`. -/
theorem e2eTreeSumArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh treeDemoSumName ∧
      armTarget.FnSpec hh treeDemoSumName
        (encSpec1 (treeDemoLcMod.decls[0])
          (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSum t < 2 ^ 63)
          TreeDemo.treeSum)
        (treeDemoArm64Cert.bound treeDemoSumName) 64 :=
  treeDemo_treeSum_compiled treeDemoArm64Cert hh k₀ hc hu hexits
    rtC0CoreArm64Cert rtC0CoreSccCertArm64.callsCheck
    ⟨_, _, _, _, _, _, _, _, rfl⟩ treeDemoLinkedMod_fns_wf
    (by rw [treeDemoArm64Cert_treeSum_bound]; decide) (by decide) (by decide)

/-- Arbitrary-host AArch64 `lean_fn_compiled_scc` theorem for `TreeDemo.treeSize` reusing
`treeDemoArm64Cert`. -/
theorem e2eTreeSizeArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh treeDemoSizeName ∧
      armTarget.FnSpec hh treeDemoSizeName
        (encSpec1 (treeDemoLcMod.decls[1])
          (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSize t < 2 ^ 63)
          TreeDemo.treeSize)
        (treeDemoArm64Cert.bound treeDemoSizeName) 64 :=
  treeDemo_treeSize_compiled treeDemoArm64Cert hh k₀ hc hu hexits
    rtC0CoreArm64Cert rtC0CoreSccCertArm64.callsCheck
    ⟨_, _, _, _, _, rfl⟩ treeDemoLinkedMod_fns_wf
    (by rw [treeDemoArm64Cert_treeSize_bound]; decide) (by decide) (by decide)

end LeanQbe.T.Arm64.LcnfC0E2ECertArm64
