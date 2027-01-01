/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Amd64.Witness
public import LeanQbe.T.Amd64.Examples.BenchWindow
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed x86-64 ELF-Object & Machine Certificate for `aig_check_witness`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AigerWitnessCert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.WitnessLinkedBridge
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Amd64.Witness
open LeanQbe.T.Examples.Cec.Witness.Build.CertCommon

public section

/-- All `23` functions in `aigWitnessModule` satisfy `x64LegalTarget`. -/
theorem wit_x64_legalSigAll : LegalSigAll x64LegalTarget aigWitnessModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"aig_check_witness"` fits cleanly inside `4096 B`. -/
theorem wit_x64_bound_le : witCert.bound "aig_check_witness" ≤ 4096 :=
  wit_bound_le

/-- Concrete entry stack frame size emitted for x86-64 `"aig_check_witness"`. -/
theorem wit_x64_bound_eq : witCert.bound "aig_check_witness" = 192 :=
  wit_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem wit_x64_bounds_le : (witCert.bounds.all fun p => p.2.ble 4096) = true :=
  wit_bounds_le

/-- Standalone `compileModule` emission identity reproducing `witCert.code`. -/
theorem wit_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        aigWitnessModule.fns LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Witness.hints =
      Except.ok (witCert.code, witCert.bounds) :=
  wit_emit_eq

/-- Closed-object x86-64 ELF lowering soundness for `witCert.code`. -/
theorem wit_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals witCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc,
      assembleX64With rc witCert.code none = .ok (Asm.CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := Asm.CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc witCert.code baseAddr
      let exe := layout.apply witCert.code
      (∃ hsmall : exe.sizeBefore witCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host witCert.code layout hsmall)) ∧
      Asm.CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        witCert.code layout blob :=
  lowerDirectives_closed_sound globals witCert.code true lm h hno baseAddr

/-- Host-parametric `x64Target.Defined ∧ x64Target.FnSpec` for `"aig_check_witness"`. -/
theorem wit_x64_fnSpec [hh : Host] (k₀ : Nat) (hc : witCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "aig_check_witness" ∧
      x64Target.FnSpec hh "aig_check_witness"
        (aigWitnessEnv "aig_check_witness" [i64] [i64])
        (witCert.bound "aig_check_witness") 0 :=
  wit_fnSpec_of_target x64ArchTarget4K witCert hh k₀ hc hu

/-- Arbitrary-host machine soundness of `"aig_check_witness"` (`10#64 → BadReachableAt`). -/
theorem wit_x64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr : BitVec 64)
    (d : WitDescState) (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (haig : aigBs.length = d.aig_len.toNat) (hwit : witBs.length = d.wit_len.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (witFootprint descPtr d aigBs witBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
          (witCert.bound "aig_check_witness") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = wcSat64 ∨ st.data.regs.get64 .rax = wcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (witFootprint descPtr d aigBs witBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
              (witCert.bound "aig_check_witness" + 8) ⋆ R) st.data.dmem) ∧
        (st.data.regs.get64 .rax = wcSat64 →
          ∃ g w t,
            parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧ WitnessHits g w t ∧ g.BadReachableAt w.prop t))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "aig_check_witness")) :=
  wit_sound_of_target x64ArchTarget4K witCert hh k₀ hc hu s ra descPtr d aigBs witBs workBs R
    h0 hsp hnonzero haig hwit hwork hm

/-- `NV-1` non-vacuity: running `witCert.host` on `toggleValidNvCase` returns `10#64`
(`wcSat64`) and certifies `toggleAig19.BadReachableAt 0 1`. -/
theorem wit_x64_nv_valid_run :
    Eventually (x64Target.mach.step witCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = wcSat64 ∧
        parseAiger19 toggleAigBs = some toggleAig19 ∧
        parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
          some toggleWitValid ∧
        WitnessHits toggleAig19 toggleWitValid 1 ∧ toggleAig19.BadReachableAt 0 1)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleValidNvCase.slabBytes (wcNvDescPtr, ()))
        (x64Target.mach.labelAddr witCert.host "aig_check_witness")) :=
  wit_nv_valid_run_of_target x64ArchTarget4K witCert
    (show witCert.bound "aig_check_witness" ≤ x64ArchTarget4K.abi.maxStack from wit_bound_le)

/-- `NV-1` non-vacuity: running `witCert.host` on `toggleRejectNvCase` returns `0#64`
(`wcReject64`). -/
theorem wit_x64_nv_reject_run :
    Eventually (x64Target.mach.step witCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = wcReject64)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleRejectNvCase.slabBytes (wcNvDescPtr, ()))
        (x64Target.mach.labelAddr witCert.host "aig_check_witness")) :=
  wit_nv_reject_run_of_target x64ArchTarget4K witCert
    (show witCert.bound "aig_check_witness" ≤ x64ArchTarget4K.abi.maxStack from wit_bound_le)

end

end LeanQbe.T.Amd64.AigerWitnessCert
