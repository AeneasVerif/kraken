/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0LoopDemo
public import LeanQbe.T.LeanLCNF.LcnfC0LoopDemoProof
public import LeanQbe.T.LeanLCNF.LcnfC0DemoCertCommon
public import LeanQbe.T.Amd64.LcnfC0FullCertX64
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.BenchWindow
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0LoopDemo
meta import LeanQbe.T.MainHints

/-!
# SysV x86-64 Closed Linked Certificate for `FactLoop` (`LcnfC0LoopDemoCertX64`)

Links `factLoopProgMod` (`FactLoop.factAcc`, `FactLoop.factStr`) onto `rtC0CoreCert` via
`linked_seg_cert! ... (hints := live)`, exporting `factLoopX64Cert`, `factLoopX64_factStr_fnSpec`,
and the concrete `fact25` execution witness via `factLoop_fact25_run_of_abi`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Amd64.Examples.BenchWindow
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Strings Runtime.Proofs.Lib
open scoped LeanQbe.T

linked_seg_cert! factLoopX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod factLoopTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (chunkSize := 1) (maxBound := 2048) (maxDirs := 600)

/-- Closed 82-function SysV x86-64 linked certificate (`rtC0CoreMod ++ factLoopProgMod`). -/
noncomputable def factLoopX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      factLoopLinkedMod [] rtExitSyms 64 2048 :=
  linkRtC0Cert rtC0CoreCert factLoopX64ProgCert (by t_kernel_rfl)

theorem factLoopX64Cert_maxBound :
    factLoopX64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ≤ 2048 :=
  factLoopX64Cert.bound_le_max _

theorem factLoopX64Cert_factAcc_bound :
    factLoopX64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factAcc" ≤ 2048 :=
  factLoopX64Cert.bound_le_max _

theorem factLoopLinkedMod_x64_legalSig :
    LegalSigAll x64LegalTarget factLoopLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

theorem factLoopX64_factStr_fnSpec :
    x64Target.Defined factLoopX64Cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ∧
      x64Target.FnSpec factLoopX64Cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
        (factLoopEnv "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" [i64, i64] [i64])
        (factLoopX64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr") 64 :=
  factLoopX64Cert.fnSpec_host_of_legalSigAll factLoopEnv factLoopLinkedMod_acyclic
    factLoopLinkedMod_fns_wf factLoopLinkedMod_x64_legalSig
    (fun fn hfn _ _ _ _ hp => factLoopLinkedMod_wp fn hfn hp)
    factLoop_factStr_linked_mem
    (factLoopEnv_noex _ factLoop_factStr_prog_mem)

/-- Zero-padding byte gap `[0x1000, 0x100000)` separating initial stack from `loopRtMem`. -/
@[expose] def loopX64PadLen : Nat := 1044480

/-- Initial x86-64 memory containing the stack frame, padding gap, and `loopRtMem`. -/
@[expose] def loopX64Dmem (b : Nat) : Mem 64 :=
  (stackZeros b ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt ++
    (List.replicate loopX64PadLen 0 ++ loopRtBytes)).At (0x0ff8#64 - BitVec.ofNat 64 b)

/-- Closed SysV x86-64 concrete execution of `FactLoop.factStr (boxNat 25)` returning the `"25!"`
string `"15511210043330985984000000"` (`fact25Bytes`). -/
theorem factLoopX64_fact25_run :
    let b := factLoopX64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
    let args : Tup Val [i64, i64] := (loopRtBase, boxNat 25, ())
    let s0 : MachineData := { x64InitState b [] args with dmem := loopX64Dmem b }
    letI : Host := factLoopX64Cert.host
    Eventually (step1 factLoopX64Cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (s : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj)
          (scrLimbs' : List (BitVec 64)) (m' : Mem 64),
          st.data.regs.get64 .rax = s ∧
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
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆
            region 0x1000#64 loopX64PadLen))
      ⟨s0, Labels.label! "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"⟩ :=
  factLoop_fact25_run_of_abi (x64BenchAbiWindow 2048 1080536)
    factLoopX64Cert factLoopX64_factStr_fnSpec.2 factLoopX64Cert_maxBound
    (by rw [loopRtBytes_len]; decide)

end LeanQbe.T.Amd64
