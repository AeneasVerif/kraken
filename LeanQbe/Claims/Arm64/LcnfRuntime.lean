/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.LcnfC0RecDemoCertArm64
public import LeanQbe.T.Arm64.LcnfC0TreeDemoCertArm64
public import LeanQbe.T.Arm64.LcnfC0E2ECertArm64

/-!
# Lean LCNF Arm64 E2E & Demo Certificates (`Claims/Arm64/LcnfRuntime.lean`)

**Assurance Level:** **Assembly** (5 `e2e*` pipeline `FnSpec`s over ARBITRARY `[hh : Host]` plus
concrete `recDemoArm64Cert.host` non-vacuity run; `step1` over directives; `80`-fn runtime and
generic `lean_fn_compiled_arm64` live in `Claims/Arm64/LcnfRuntimeCore.lean`).

## Plain-English Claim
1. **5 E2E compiled Lean functions (`LeanQbe.T.Arm64.LcnfC0E2ECertArm64`)**: arbitrary-host
   `armTarget.Defined` + `FnSpec` against pure Lean functions `E2EAddNat.addNat`,
   `E2EFactAcc.factAcc`, `RecDemo.listSum`, `TreeDemo.treeSum`, and `TreeDemo.treeSize`.
2. **Concrete `Mem 64` non-vacuity**: `recDemoArm64_listSum_10_20_30_run` runs on
   `recDemoArm64Cert.host` via hand-proved `listSumSpec` (`rt = 0#64`, `0` heap allocation).

## Trusted Definitions (TCB)
* Pure Lean functions (`addNat`, `factAcc`, `listSum`, `treeSum`, `treeSize`), `encDeclSpec`,
  `PEnc`, `HInv`, `RcInv`, `ValRep`, and Kraken AArch64 semantics (`step1`, `Host.exe`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **Concrete run at `cert.host` only**: `recDemoArm64_listSum_10_20_30_run` binds
  `recDemoArm64Cert.host`; all theorems govern Kraken directives (not byte-fetching `stepB`).
* **NV gap**: the `5` `e2e*Arm64_fnSpec` pipeline theorems have `0` pipeline runs here (the run
  uses `listSumSpec` with `rt = 0#64`); `lcnf_of_lean!` is out-of-kernel, `3` float ops stay
  external, and C `lcnf_rt_init` is unverified.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.LcnfRuntime

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem LeanQbe.T.Arm64
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Containers LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.E2EDemos LeanQbe.T.Arm64.LcnfC0E2ECertArm64

public section

section KeyDefinitions
/-- Unboxed tagged-scalar Lean `Nat` representation (`2 * n + 1` in lower 64 bits). -/
public theorem boxNat_def (n : Nat) : boxNat n = BitVec.ofNat 64 (2 * n + 1) := rfl

/-- 1-arg `encSpec1`: specializes `encDeclSpec` so `Pre a` ensures encoded return `f a`. -/
public theorem encSpec1_def {α β : Type} [PEnc α] [PEnc β] (d : LcDecl)
    (Pre : α → Nat → Nat → Nat → Prop) (f : α → β) :
    encSpec1 d Pre f = encDeclSpec d (fun pvs rem wr rcr => ∃ a, pvs = [PEnc.enc a] ∧ Pre a rem wr
      rcr) (fun pvs r _ _ _ => ∀ a, pvs = [PEnc.enc a] → r = PEnc.enc (f a) ∧ True) := rfl

/-- 2-arg `encSpec2`: specializes `encDeclSpec` so `Pre a₁ a₂` ensures encoded return `f a₁ a₂`. -/
public theorem encSpec2_def {α₁ α₂ β : Type} [PEnc α₁] [PEnc α₂] [PEnc β] (d : LcDecl)
    (Pre : α₁ → α₂ → Nat → Nat → Nat → Prop) (f : α₁ → α₂ → β) :
    encSpec2 d Pre f = encDeclSpec d (fun pvs rem wr rcr => ∃ a₁ a₂,
      pvs = [PEnc.enc a₁, PEnc.enc a₂] ∧ Pre a₁ a₂ rem wr rcr) (fun pvs r _ _ _ =>
        ∀ a₁ a₂, pvs = [PEnc.enc a₁, PEnc.enc a₂] → r = PEnc.enc (f a₁ a₂) ∧ True) := rfl
end KeyDefinitions

/-- Arbitrary-host AArch64 `FnSpec` for extracted `E2EAddNat.addNat` on `hh`. -/
theorem e2eAddNatArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eAddNatArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh e2eAddNatName ∧
      armTarget.FnSpec hh e2eAddNatName (encSpec2 (e2eAddNatLcMod.decls[0])
        (fun a b _ _ _ => E2EAddNat.addNat a b < 2 ^ 63) E2EAddNat.addNat)
        (e2eAddNatArm64Cert.bound e2eAddNatName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eAddNatArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for extracted `E2EFactAcc.factAcc` (`k = 20`). -/
theorem e2eFactAccArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eFactAccArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh e2eFactAccName ∧
      armTarget.FnSpec hh e2eFactAccName (encSpec2 (e2eFactAccLcMod.decls[0])
        (fun n acc _ _ _ => n ≤ 20 ∧ n < 2 ^ 63 ∧ acc < 2 ^ 63 ∧ E2EFactAcc.factAcc n acc <
          2 ^ 63) E2EFactAcc.factAcc) (e2eFactAccArm64Cert.bound e2eFactAccName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eFactAccArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for `RecDemo.listSum` reusing `recDemoArm64Cert`. -/
theorem e2eListSumArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : recDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh recDemoListSumName ∧
      armTarget.FnSpec hh recDemoListSumName (encSpec1 (recDemoLcMod.decls[0])
        (fun xs _ _ _ => xs.length < recDemoDepthBudget ∧ RecDemo.listSum xs < 2 ^ 63)
        RecDemo.listSum) (recDemoArm64Cert.bound recDemoListSumName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eListSumArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for `TreeDemo.treeSum` reusing `treeDemoArm64Cert`. -/
theorem e2eTreeSumArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh treeDemoSumName ∧
      armTarget.FnSpec hh treeDemoSumName (encSpec1 (treeDemoLcMod.decls[0])
        (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSum t < 2 ^ 63)
        TreeDemo.treeSum) (treeDemoArm64Cert.bound treeDemoSumName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eTreeSumArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for `TreeDemo.treeSize` reusing `treeDemoArm64Cert`. -/
theorem e2eTreeSizeArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh treeDemoSizeName ∧
      armTarget.FnSpec hh treeDemoSizeName (encSpec1 (treeDemoLcMod.decls[1])
        (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSize t < 2 ^ 63)
        TreeDemo.treeSize) (treeDemoArm64Cert.bound treeDemoSizeName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eTreeSizeArm64_fnSpec k₀ hc hu hexits

/-- Concrete AArch64 execution of `RecDemo.listSum` on `[10, 20, 30]` returning `boxNat 60`. -/
theorem recDemoArm64_listSum_10_20_30_run :
    letI : Host := recDemoArm64Cert.host
    Eventually (step1 recDemoArm64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = boxNat 60)
      ⟨armInit.initState (as := [i64, i64]) (recDemoArm64Cert.bound recDemoListSumName)
          recList3Bytes (0#64, 0x1000#64, ()), Labels.label! recDemoListSumName⟩ :=
  LeanQbe.T.Arm64.recDemoArm64_listSum_10_20_30_run
end

/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.boxNat_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.boxNat_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.encSpec1_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.encSpec1_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.encSpec2_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.encSpec2_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eAddNatArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eAddNatArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eFactAccArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eFactAccArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eListSumArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eListSumArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSumArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSumArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSizeArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSizeArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.recDemoArm64_listSum_10_20_30_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.recDemoArm64_listSum_10_20_30_run
end LeanQbe.Claims.Arm64.LcnfRuntime
