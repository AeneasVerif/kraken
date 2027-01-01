/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.LcnfC0FullCertX64
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.BenchWindow
public import LeanQbe.T.LeanLCNF.LcnfC0ArrayDemoProof
public import LeanQbe.T.LeanLCNF.LcnfC0DemoCertCommon
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0ArrayDemo
meta import LeanQbe.T.MainHints

/-!
# SysV x86-64 `LinkedCert` & Execution Witnesses for `ArrayDemo` (`LcnfC0ArrayDemoCertX64`)

Acyclically compiles `arrayDemoProgMod` (`ArrayDemo.{arrayPushSetGet, baPushSetGet, baCowSetGet}`,
`3` fns) via `linked_seg_cert! ... (hints := live)`, appends onto `rtC0CoreCert` (`80` pure-C0
runtime fns, `0` externs, `0` C runtime) via `LcnfC0LinkKit.linkRtC0Cert` (`83` fns total,
`maxBound = 2048`), bridges `arrayDemoLinkedMod_moduleOk` to `x64Target.Defined` + `FnSpec`,
and proves closed concrete SysV x86-64 `Eventually` execution witnesses (`0` `import all`):

1. `arrayDemoX64_arrayPushSetGet_run`: `(10, 20, 42) → boxNat 62 = 125#64` in `%rax` (`0` leaks).
2. `arrayDemoX64_baPushSetGet_run`: `(4, 10, 20, 42) → 62#8` in `%al` (`0` leaks).
3. `arrayDemoX64_baCowSetGet_shared_run`: shared `rc = 2` `ByteArray` `[10, 20]` updated with
   `42#8` → returns `62#8` in `%al` **and** preserves the original `[10, 20]` object with `rc = 1`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Amd64.Examples.BenchWindow
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Containers Runtime.Spec.Strings
open scoped LeanQbe.T

/-! ## 1. `linked_seg_cert!` & Compositional `linkRtC0Cert` -/

linked_seg_cert! arrayDemoX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  arrayDemoProgMod (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (chunkSize := 3) (maxBound := 2048) (maxDirs := 600)

/-- Full `83`-function SysV x86-64 `LinkedCert` combining `rtC0CoreCert` (`80` fns) and
`arrayDemoX64ProgCert` (`3` R2 container client fns, `maxBound = 2048`, `0` externs). -/
@[expose] noncomputable def arrayDemoX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      arrayDemoLinkedMod [] rtExitSyms 64 (Nat.max 2048 2048) :=
  linkRtC0Cert rtC0CoreCert arrayDemoX64ProgCert (by t_kernel_rfl)

theorem arrayDemoX64Cert_bounds_len : arrayDemoX64Cert.bounds.length = 83 :=
  arrayDemoX64Cert.bounds_length.trans (by decide)

theorem arrayDemoX64Cert_bounds_le :
    arrayDemoX64Cert.bounds.all (fun p => Nat.ble p.2 2048) = true := by
  t_kernel_rfl

private theorem arrayDemoLinkedMod_x64_legalSig :
    LegalSigAll x64LegalTarget arrayDemoLinkedMod.fns :=
  linkLcnfWithRtC0_legalSigAll x64LegalTarget arrayDemoTfs (by t_kernel_rfl) (by decide)

/-! ## 2. Machine-Level `x64Target.Defined` + `x64Target.FnSpec` Bridges -/

theorem arrayDemoX64_arrayPushSetGet_fnSpec :
    x64Target.Defined arrayDemoX64Cert.host arrayDemoArrName ∧
      x64Target.FnSpec arrayDemoX64Cert.host arrayDemoArrName arrayPushSetGetSpec
        (arrayDemoX64Cert.bound arrayDemoArrName) 64 :=
  linkRtC0Cert_fnSpec_of_spec arrayDemoX64Cert arrayDemoEnv
    arrayDemoLinkedMod_checkAcyclic arrayDemoLinkedMod_x64_legalSig arrayDemoProgMod_wp
    arrayDemo_mem_tf0 (fun _ _ _ _ _ h => arrayDemoEnv_arrayPushSetGet_noex h)
    (fun _ _ _ _ h => arrayDemoEnv_arrayPushSetGet h)

theorem arrayDemoX64_baPushSetGet_fnSpec :
    x64Target.Defined arrayDemoX64Cert.host arrayDemoBaName ∧
      x64Target.FnSpec arrayDemoX64Cert.host arrayDemoBaName baPushSetGetSpec
        (arrayDemoX64Cert.bound arrayDemoBaName) 64 :=
  linkRtC0Cert_fnSpec_of_spec arrayDemoX64Cert arrayDemoEnv
    arrayDemoLinkedMod_checkAcyclic arrayDemoLinkedMod_x64_legalSig arrayDemoProgMod_wp
    arrayDemo_mem_tf1 (fun _ _ _ _ _ h => arrayDemoEnv_baPushSetGet_noex h)
    (fun _ _ _ _ h => arrayDemoEnv_baPushSetGet h)

theorem arrayDemoX64_baCowSetGet_fnSpec :
    x64Target.Defined arrayDemoX64Cert.host arrayDemoBaCowName ∧
      x64Target.FnSpec arrayDemoX64Cert.host arrayDemoBaCowName baCowSetGetSpec
        (arrayDemoX64Cert.bound arrayDemoBaCowName) 64 :=
  linkRtC0Cert_fnSpec_of_spec arrayDemoX64Cert arrayDemoEnv
    arrayDemoLinkedMod_checkAcyclic arrayDemoLinkedMod_x64_legalSig arrayDemoProgMod_wp
    arrayDemo_mem_tf2 (fun _ _ _ _ _ h => arrayDemoEnv_baCowSetGet_noex h)
    (fun _ _ _ _ h => arrayDemoEnv_baCowSetGet h)

/-! ## 3. Concrete `Eventually` Runs (`BenchWindow` + `ArrayDemoProof`) -/

private theorem x64_retsIn_i8 {v : BitVec 8} {s : MachineData}
    (h : x64Target.RetsIn (bs := [i8]) (v, ()) s) :
    (s.regs.get64 .rax).setWidth 8 = v := by
  obtain ⟨locs, hlocs, hrel⟩ := h
  change some (AbiReg.gpr .rax, ()) = some locs at hlocs
  injection hlocs with hlocs; subst hlocs
  cases hrel with
  | cons h1 _ =>
    have h64 : s.regs.get64 .rax = v.setWidth 64 := h1.2
    rw [h64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)), Nat.mod_eq_of_lt v.isLt]

/-- Closed SysV x86-64 execution of `ArrayDemo.arrayPushSetGet (10, 20, 42)` on `arrayRtBytes`
(`0x1000#64`), returning `boxNat 62 = 125#64` in `%rax` and preserving `rtC0Inv` (`0` leaks). -/
theorem arrayDemoX64_arrayPushSetGet_run :
    letI : Host := arrayDemoX64Cert.host
    Eventually (step1 arrayDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = boxNat 62 ∧
        (st.data.dmem =⋆
          (fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m') ⋆
          x64Target.Exit 0x0ff8#64 (arrayDemoX64Cert.bound arrayDemoArrName) ⋆ emp))
      ⟨x64InitState (as := [i64, i64, i64, i64])
          (arrayDemoX64Cert.bound arrayDemoArrName) arrayRtBytes
          (arrayRtBase, boxNat 10, boxNat 20, boxNat 42, ()),
        Labels.label! arrayDemoArrName⟩ :=
  arrayDemo_arrayPushSetGet_run_of_abi (x64BenchAbiWindow 2048 65536)
    arrayDemoX64Cert arrayDemoX64_arrayPushSetGet_fnSpec.2 (by decide) (by decide) (by decide)

/-- Closed SysV x86-64 execution of `ArrayDemo.baPushSetGet (4, 10, 20, 42)` on `arrayRtBytes`
(`0x1000#64`), returning `62#8` in `%al` and preserving `rtC0Inv` (`0` leaks). -/
theorem arrayDemoX64_baPushSetGet_run :
    letI : Host := arrayDemoX64Cert.host
    Eventually (step1 arrayDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.get64 .rax).setWidth 8 = 62#8 ∧
        (st.data.dmem =⋆
          (fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m') ⋆
          x64Target.Exit 0x0ff8#64 (arrayDemoX64Cert.bound arrayDemoBaName) ⋆ emp))
      ⟨x64InitState (as := [i64, i64, i8, i8, i8])
          (arrayDemoX64Cert.bound arrayDemoBaName) arrayRtBytes
          (arrayRtBase, boxNat 4, 10#8, 20#8, 42#8, ()),
        Labels.label! arrayDemoBaName⟩ :=
  arrayDemo_baPushSetGet_run_of_abi (x64BenchAbiWindow 2048 65536)
    arrayDemoX64Cert arrayDemoX64_baPushSetGet_fnSpec.2 (by decide) (by decide) (by decide)
    (fun _ _ h => x64_retsIn_i8 h)

/-- Closed SysV x86-64 execution of `ArrayDemo.baCowSetGet` on a **shared (`rc = 2`)**
`ByteArray` `[10, 20]` with `v = 42#8` (`arrayCowBytes` @ `0x1000#64`): returns `62#8` in `%al`
**and** preserves the untouched original `[10, 20]` object (`sharedBaObjAfter`, `rc = 1`). -/
theorem arrayDemoX64_baCowSetGet_shared_run :
    letI : Host := arrayDemoX64Cert.host
    Eventually (step1 arrayDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.get64 .rax).setWidth 8 = 62#8 ∧
        (st.data.dmem =⋆
          (fun m' => ∃ st' : RtC0State,
            (rtC0Inv arrayRtBase st' ⋆ lcnfObjMem sharedBaObjAfter) m') ⋆
          x64Target.Exit 0x0ff8#64 (arrayDemoX64Cert.bound arrayDemoBaCowName) ⋆ emp))
      ⟨x64InitState (as := [i64, i64, i8])
          (arrayDemoX64Cert.bound arrayDemoBaCowName) arrayCowBytes
          (arrayRtBase, sharedBaAddr, 42#8, ()),
        Labels.label! arrayDemoBaCowName⟩ :=
  arrayDemo_baCowSetGet_shared_run_of_abi (x64BenchAbiWindow 2048 65536)
    arrayDemoX64Cert arrayDemoX64_baCowSetGet_fnSpec.2 (by decide) (by decide) (by decide)
    (fun _ _ h => x64_retsIn_i8 h)

end LeanQbe.T.Amd64
