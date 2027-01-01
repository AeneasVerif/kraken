module

public import LeanQbe.T.Arm64.LcnfC0FullCertArm64
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.Examples.BenchWindow
public import LeanQbe.T.LeanLCNF.LcnfC0ArrayDemoProof
public import LeanQbe.T.LeanLCNF.LcnfC0DemoCertCommon
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FullCertArm64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0ArrayDemo
meta import LeanQbe.T.MainHints

/-!
# AAPCS64 AArch64 `LinkedCert` & Execution Witnesses for `ArrayDemo` (`LcnfC0ArrayDemoCertArm64`)

Acyclically compiles `arrayDemoProgMod` (`ArrayDemo.{arrayPushSetGet, baPushSetGet, baCowSetGet}`,
`3` fns) via `linked_seg_cert! ... (hints := live)`, appends onto `rtC0CoreArm64Cert` (`80` pure-C0
runtime fns, `0` externs, `0` C runtime) via `LcnfC0LinkKit.linkRtC0Cert` (`83` fns total,
`maxBound = 2048`), bridges `arrayDemoLinkedMod_moduleOk` to `armTarget.Defined` + `FnSpec`,
and proves closed concrete AAPCS64 AArch64 `Eventually` execution witnesses (`0` `import all`):

1. `arrayDemoArm64_arrayPushSetGet_run`: `(10, 20, 42) → boxNat 62 = 125#64` in `X0` (`0` leaks).
2. `arrayDemoArm64_baPushSetGet_run`: `(4, 10, 20, 42) → 62#8` in `W0` (`0` leaks).
3. `arrayDemoArm64_baCowSetGet_shared_run`: shared `rc = 2` `ByteArray` `[10, 20]` updated with
   `42#8` → returns `62#8` in `W0` **and** preserves the original `[10, 20]` object with `rc = 1`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Arm64.Examples.BenchWindow
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Containers Runtime.Spec.Strings
open scoped LeanQbe.T

/-! ## 1. `linked_seg_cert!` & Compositional `linkRtC0Cert` -/

linked_seg_cert! arrayDemoArm64ProgCert armTarget armLayout armLegalTarget armLabelClean
  arrayDemoProgMod (hints := live) (ext := rtC0CoreArm64AllExt) (exits := rtExitSyms)
  (nX := 64) (chunkSize := 3) (maxBound := 2048) (maxDirs := 600)

/-- Full `83`-function AAPCS64 AArch64 `LinkedCert` combining `rtC0CoreArm64Cert` (`80` fns) and
`arrayDemoArm64ProgCert` (`3` R2 container client fns, `maxBound = 2048`, `0` externs). -/
@[expose] noncomputable def arrayDemoArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      arrayDemoLinkedMod [] rtExitSyms 64 (Nat.max 2048 2048) :=
  linkRtC0Cert rtC0CoreArm64Cert arrayDemoArm64ProgCert (by t_kernel_rfl)

theorem arrayDemoArm64Cert_bounds_len : arrayDemoArm64Cert.bounds.length = 83 :=
  arrayDemoArm64Cert.bounds_length.trans (by decide)

theorem arrayDemoArm64Cert_bounds_le :
    arrayDemoArm64Cert.bounds.all (fun p => Nat.ble p.2 2048) = true := by
  t_kernel_rfl

private theorem arrayDemoLinkedMod_arm_legalSig :
    LegalSigAll armLegalTarget arrayDemoLinkedMod.fns :=
  linkLcnfWithRtC0_legalSigAll armLegalTarget arrayDemoTfs (by t_kernel_rfl) (by decide)

/-! ## 2. Machine-Level `armTarget.Defined` + `armTarget.FnSpec` Bridges -/

theorem arrayDemoArm64_arrayPushSetGet_fnSpec :
    armTarget.Defined arrayDemoArm64Cert.host arrayDemoArrName ∧
      armTarget.FnSpec arrayDemoArm64Cert.host arrayDemoArrName arrayPushSetGetSpec
        (arrayDemoArm64Cert.bound arrayDemoArrName) 64 :=
  linkRtC0Cert_fnSpec_of_spec arrayDemoArm64Cert arrayDemoEnv
    arrayDemoLinkedMod_checkAcyclic arrayDemoLinkedMod_arm_legalSig arrayDemoProgMod_wp
    arrayDemo_mem_tf0 (fun _ _ _ _ _ h => arrayDemoEnv_arrayPushSetGet_noex h)
    (fun _ _ _ _ h => arrayDemoEnv_arrayPushSetGet h)

theorem arrayDemoArm64_baPushSetGet_fnSpec :
    armTarget.Defined arrayDemoArm64Cert.host arrayDemoBaName ∧
      armTarget.FnSpec arrayDemoArm64Cert.host arrayDemoBaName baPushSetGetSpec
        (arrayDemoArm64Cert.bound arrayDemoBaName) 64 :=
  linkRtC0Cert_fnSpec_of_spec arrayDemoArm64Cert arrayDemoEnv
    arrayDemoLinkedMod_checkAcyclic arrayDemoLinkedMod_arm_legalSig arrayDemoProgMod_wp
    arrayDemo_mem_tf1 (fun _ _ _ _ _ h => arrayDemoEnv_baPushSetGet_noex h)
    (fun _ _ _ _ h => arrayDemoEnv_baPushSetGet h)

theorem arrayDemoArm64_baCowSetGet_fnSpec :
    armTarget.Defined arrayDemoArm64Cert.host arrayDemoBaCowName ∧
      armTarget.FnSpec arrayDemoArm64Cert.host arrayDemoBaCowName baCowSetGetSpec
        (arrayDemoArm64Cert.bound arrayDemoBaCowName) 64 :=
  linkRtC0Cert_fnSpec_of_spec arrayDemoArm64Cert arrayDemoEnv
    arrayDemoLinkedMod_checkAcyclic arrayDemoLinkedMod_arm_legalSig arrayDemoProgMod_wp
    arrayDemo_mem_tf2 (fun _ _ _ _ _ h => arrayDemoEnv_baCowSetGet_noex h)
    (fun _ _ _ _ h => arrayDemoEnv_baCowSetGet h)

/-! ## 3. Concrete `Eventually` Runs (`BenchWindow` + `ArrayDemoProof`) -/

private theorem arm_retsIn_i8 {v : BitVec 8} {s : MachineData}
    (h : armTarget.RetsIn (bs := [i8]) (v, ()) s) :
    (s.regs.getXReg .X0).toBitVec.setWidth 8 = v := by
  obtain ⟨locs, hlocs, hrel⟩ := h
  change some (AbiReg.gpr (.reg .X0), ()) = some locs at hlocs
  injection hlocs with hlocs; subst hlocs
  cases hrel with
  | cons h1 _ =>
    have h64 : (s.regs.getXReg .X0).toBitVec = v.setWidth 64 := by simpa [get_reg] using h1.2
    rw [h64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)), Nat.mod_eq_of_lt v.isLt]

private theorem arm_exit_of_initExit {b : Nat} {m : Mem 64}
    (h : (arm64BenchAbiWindow 2048 65536).initExitFrame b m) :
    armTarget.Exit 0x1000#64 b m := by
  dsimp only [Target.Exit, armTarget, armFrameTarget, armFramePreds, armFrame, get]
  simp only [Nat.add_zero]
  exact h

/-- Closed AArch64 machine execution of `ArrayDemo.arrayPushSetGet (10, 20, 42)` on `arrayRtBytes`
(`0x1000#64`), returning `boxNat 62 = 125#64` in `X0` and preserving `rtC0Inv` (`0` leaks). -/
theorem arrayDemoArm64_arrayPushSetGet_run :
    letI : Host := arrayDemoArm64Cert.host
    Eventually (step1 arrayDemoArm64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = boxNat 62 ∧
        (st.data.dmem =⋆
          (fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m') ⋆
          armTarget.Exit 0x1000#64 (arrayDemoArm64Cert.bound arrayDemoArrName) ⋆ emp))
      ⟨armInitState (as := [i64, i64, i64, i64])
          (arrayDemoArm64Cert.bound arrayDemoArrName) arrayRtBytes
          (arrayRtBase, boxNat 10, boxNat 20, boxNat 42, ()),
        Labels.label! arrayDemoArrName⟩ :=
  eventually_weaken _ _ _ _
    (fun _ h => ⟨h.1, h.2.1, sep_mono_mid (fun _ hx => arm_exit_of_initExit hx) h.2.2⟩)
    (arrayDemo_arrayPushSetGet_run_of_abi (arm64BenchAbiWindow 2048 65536)
      arrayDemoArm64Cert arrayDemoArm64_arrayPushSetGet_fnSpec.2 (by decide) (by decide)
      (by decide))

/-- Closed AArch64 machine execution of `ArrayDemo.baPushSetGet (4, 10, 20, 42)` on `arrayRtBytes`
(`0x1000#64`), returning `62#8` in `W0` and preserving `rtC0Inv` (`0` leaks). -/
theorem arrayDemoArm64_baPushSetGet_run :
    letI : Host := arrayDemoArm64Cert.host
    Eventually (step1 arrayDemoArm64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec.setWidth 8 = 62#8 ∧
        (st.data.dmem =⋆
          (fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m') ⋆
          armTarget.Exit 0x1000#64 (arrayDemoArm64Cert.bound arrayDemoBaName) ⋆ emp))
      ⟨armInitState (as := [i64, i64, i8, i8, i8])
          (arrayDemoArm64Cert.bound arrayDemoBaName) arrayRtBytes
          (arrayRtBase, boxNat 4, 10#8, 20#8, 42#8, ()),
        Labels.label! arrayDemoBaName⟩ :=
  eventually_weaken _ _ _ _
    (fun _ h => ⟨h.1, h.2.1, sep_mono_mid (fun _ hx => arm_exit_of_initExit hx) h.2.2⟩)
    (arrayDemo_baPushSetGet_run_of_abi (arm64BenchAbiWindow 2048 65536)
      arrayDemoArm64Cert arrayDemoArm64_baPushSetGet_fnSpec.2 (by decide) (by decide)
      (by decide) (fun _ _ h => arm_retsIn_i8 h))

/-- Closed AArch64 machine execution of `ArrayDemo.baCowSetGet` on a **shared (`rc = 2`)**
`ByteArray` `[10, 20]` with `v = 42#8` (`arrayCowBytes` @ `0x1000#64`): returns `62#8` in `W0`
**and** preserves the untouched original `[10, 20]` object (`sharedBaObjAfter`, `rc = 1`). -/
theorem arrayDemoArm64_baCowSetGet_shared_run :
    letI : Host := arrayDemoArm64Cert.host
    Eventually (step1 arrayDemoArm64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec.setWidth 8 = 62#8 ∧
        (st.data.dmem =⋆
          (fun m' => ∃ st' : RtC0State,
            (rtC0Inv arrayRtBase st' ⋆ lcnfObjMem sharedBaObjAfter) m') ⋆
          armTarget.Exit 0x1000#64 (arrayDemoArm64Cert.bound arrayDemoBaCowName) ⋆ emp))
      ⟨armInitState (as := [i64, i64, i8])
          (arrayDemoArm64Cert.bound arrayDemoBaCowName) arrayCowBytes
          (arrayRtBase, sharedBaAddr, 42#8, ()),
        Labels.label! arrayDemoBaCowName⟩ :=
  eventually_weaken _ _ _ _
    (fun _ h => ⟨h.1, h.2.1, sep_mono_mid (fun _ hx => arm_exit_of_initExit hx) h.2.2⟩)
    (arrayDemo_baCowSetGet_shared_run_of_abi (arm64BenchAbiWindow 2048 65536)
      arrayDemoArm64Cert arrayDemoArm64_baCowSetGet_fnSpec.2 (by decide) (by decide)
      (by decide) (fun _ _ h => arm_retsIn_i8 h))

end LeanQbe.T.Arm64
