module

public import LeanQbe.T.LeanLCNF.LcnfC0LoopDemo
public import LeanQbe.T.LeanLCNF.LcnfC0LoopDemoProof
public import LeanQbe.T.LeanLCNF.LcnfC0DemoCertCommon
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.Examples.BenchWindow
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FullCertArm64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0LoopDemo
meta import LeanQbe.T.MainHints

/-!
# AAPCS64 AArch64 Closed Linked Certificate for `FactLoop` (`LcnfC0LoopDemoCertArm64`)

Links `factLoopProgMod` (`FactLoop.factAcc`, `FactLoop.factStr`) onto the verified 80-function
pure-C0 runtime certificate `rtC0CoreArm64Cert`, producing closed `factLoopArm64Cert`,
`Defined`/`FnSpec` bridges for `factLoopEnv`, and a closed `Eventually` machine-execution witness
computing `25!` and formatting `"15511210043330985984000000"`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Arm64.Examples.BenchWindow
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Strings Runtime.Proofs.Lib
open scoped LeanQbe.T

linked_seg_cert! factLoopArm64ProgCert armTarget armLayout armLegalTarget armLabelClean
  (lcnfProgMod factLoopTfs) (hints := live) (ext := rtC0CoreArm64AllExt) (exits := rtExitSyms)
  (nX := 64) (chunkSize := 1) (maxBound := 2048) (maxDirs := 600)

/-- Closed 82-function AAPCS64 AArch64 linked certificate (`rtC0CoreMod ++ factLoopProgMod`). -/
noncomputable def factLoopArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      factLoopLinkedMod [] rtExitSyms 64 2048 :=
  linkRtC0Cert rtC0CoreArm64Cert factLoopArm64ProgCert (by t_kernel_rfl)

theorem factLoopArm64Cert_maxBound :
    factLoopArm64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ≤ 2048 :=
  factLoopArm64Cert.bound_le_max _

theorem factLoopArm64Cert_factAcc_bound :
    factLoopArm64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factAcc" ≤ 2048 :=
  factLoopArm64Cert.bound_le_max _

theorem factLoopLinkedMod_arm64_legalSig :
    LegalSigAll armLegalTarget factLoopLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

theorem factLoopArm64_factStr_fnSpec :
    armTarget.Defined factLoopArm64Cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ∧
      armTarget.FnSpec factLoopArm64Cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
        (factLoopEnv "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" [i64, i64] [i64])
        (factLoopArm64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr") 64 :=
  factLoopArm64Cert.fnSpec_host_of_legalSigAll factLoopEnv factLoopLinkedMod_acyclic
    factLoopLinkedMod_fns_wf factLoopLinkedMod_arm64_legalSig
    (fun fn hfn _ _ _ _ hp => factLoopLinkedMod_wp fn hfn hp)
    factLoop_factStr_linked_mem
    (factLoopEnv_noex _ factLoop_factStr_prog_mem)

/-- Zero-padding byte gap `[0x1000, 0x100000)` separating initial stack from `loopRtMem`. -/
@[expose] def loopArm64PadLen : Nat := 1044480

/-- Initial AArch64 memory containing the stack frame, padding gap, and `loopRtMem`. -/
@[expose] def loopArm64Dmem (b : Nat) : Mem 64 :=
  (stackZeros b ++ (List.replicate loopArm64PadLen 0 ++ loopRtBytes)).At
    (0x1000#64 - BitVec.ofNat 64 b)

/-- Closed AAPCS64 AArch64 concrete execution of `FactLoop.factStr (boxNat 25)` returning the
`"25!"` string `"15511210043330985984000000"` (`fact25Bytes`). -/
theorem factLoopArm64_fact25_run :
    let b := factLoopArm64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
    let args : Tup Val [i64, i64] := (loopRtBase, boxNat 25, ())
    let s0 : MachineData := { armInitState b [] args with dmem := loopArm64Dmem b }
    letI : Host := factLoopArm64Cert.host
    Eventually (step1 factLoopArm64Cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (s : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj)
          (scrLimbs' : List (BitVec 64)) (m' : Mem 64),
          st.data.regs.X0.toBitVec = s ∧
          s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
          st'.PreservesMeta loopRtState ∧ st'.rem ≤ loopRtState.rem ∧
          StrCanon (mkStrObj s 1#32 27 fact25Bytes 26) ∧
          (rtC0Inv loopRtBase st' ⋆
            lcnfObjMem (mkStrObj s 1#32 27 fact25Bytes 26) ⋆
            lcnfHeap objs' ⋆
            cell64 (loopRtBase + 33672#64) loopScr ⋆
            cell64 (loopRtBase + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 loopScr scrLimbs') m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x1000#64 - BitVec.ofNat 64 b) b ⋆
            region 0x1000#64 loopArm64PadLen))
      ⟨s0, Labels.label! "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"⟩ :=
  factLoop_fact25_run_of_abi (arm64BenchAbiWindow 2048 1080536)
    factLoopArm64Cert factLoopArm64_factStr_fnSpec.2 factLoopArm64Cert_maxBound
    (by rw [loopRtBytes_len]; decide)

end LeanQbe.T.Arm64
