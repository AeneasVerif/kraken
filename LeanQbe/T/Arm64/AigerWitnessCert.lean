/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Arm64.Witness
public import LeanQbe.T.Arm64.Examples.BenchWindow
public import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed AArch64 ELF-Object & Machine Certificate for `aig_check_witness`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AigerWitnessCert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.WitnessLinkedBridge
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64.Witness
open LeanQbe.T.Examples.Cec.Witness.Build.CertCommon

public section

/-- All `23` functions in `aigWitnessModule` satisfy `armLegalTarget`. -/
theorem wit_arm64_legalSigAll : LegalSigAll armLegalTarget aigWitnessModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"aig_check_witness"` fits cleanly inside `4096 B`. -/
theorem wit_arm64_bound_le : witCert.bound "aig_check_witness" ≤ 4096 :=
  wit_bound_le

/-- Stack bound on `"aig_check_witness"` fits within `armInit`'s default `2048 B` slab. -/
theorem wit_arm64_bound_le_2048 : witCert.bound "aig_check_witness" ≤ 2048 :=
  wit_bound_le_2048

/-- Concrete entry stack frame size emitted for AArch64 `"aig_check_witness"`. -/
theorem wit_arm64_bound_eq : witCert.bound "aig_check_witness" = 192 :=
  wit_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem wit_arm64_bounds_le : (witCert.bounds.all fun p => p.2.ble 4096) = true :=
  wit_bounds_le

/-- Standalone `compileModule` emission identity reproducing `witCert.code`. -/
theorem wit_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        aigWitnessModule.fns LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness.hints =
      Except.ok (witCert.code, witCert.bounds) :=
  wit_emit_eq

/-- Closed-object AArch64 ELF lowering soundness for `witCert.code`. -/
theorem wit_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals witCert.code false true = Except.ok lm)
    (hno : lm.relocs = []) :
    ∃ choices,
      assembleArm64 witCert.code choices = Except.ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (List.map Prod.fst lm.blob.labels).Nodup ∧
      DirsBytesSound choices lm.blob.bytes (AsmV2.lookupLabel lm.blob.labels)
        (AsmV2.lookupPoolAddr lm.blob) witCert.code 0 ∧
      ∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s] :=
  lowerDirectives_closed_sound globals witCert.code false true lm h hno

/-- Host-parametric `armTarget.Defined ∧ armTarget.FnSpec` for `"aig_check_witness"`. -/
theorem wit_arm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "aig_check_witness" ∧
      armTarget.FnSpec hh "aig_check_witness"
        (aigWitnessEnv "aig_check_witness" [i64] [i64])
        (witCert.bound "aig_check_witness") 0 :=
  wit_fnSpec_of_target arm64ArchTarget witCert hh k₀ hc hu

/-- Arbitrary-host machine soundness of `"aig_check_witness"` (`10#64 → BadReachableAt`). -/
theorem wit_arm64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr : BitVec 64)
    (d : WitDescState) (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (haig : aigBs.length = d.aig_len.toNat) (hwit : witBs.length = d.wit_len.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (witFootprint descPtr d aigBs witBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
        (witCert.bound "aig_check_witness") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = wcSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = wcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (witFootprint descPtr d aigBs witBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
              (witCert.bound "aig_check_witness") ⋆ R) st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = wcSat64 →
          ∃ g w t,
            parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧ WitnessHits g w t ∧ g.BadReachableAt w.prop t))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "aig_check_witness")) :=
  wit_sound_of_target arm64ArchTarget witCert hh k₀ hc hu s ra descPtr d aigBs witBs workBs R
    h0 hsp hnonzero haig hwit hwork hm

/-- `NV-1` non-vacuity: running `witCert.host` on `toggleValidNvCase` returns `10#64`
(`wcSat64`) and certifies `toggleAig19.BadReachableAt 0 1`. -/
theorem wit_arm64_nv_valid_run :
    Eventually (armTarget.mach.step witCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = wcSat64 ∧
        parseAiger19 toggleAigBs = some toggleAig19 ∧
        parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
          some toggleWitValid ∧
        WitnessHits toggleAig19 toggleWitValid 1 ∧ toggleAig19.BadReachableAt 0 1)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleValidNvCase.slabBytes (wcNvDescPtr, ()))
        (armTarget.mach.labelAddr witCert.host "aig_check_witness")) :=
  wit_nv_valid_run_of_target arm64ArchTarget witCert
    (show witCert.bound "aig_check_witness" ≤ arm64ArchTarget.abi.maxStack from wit_bound_le_2048)

/-- `NV-1` non-vacuity: running `witCert.host` on `toggleRejectNvCase` returns `0#64`
(`wcReject64`). -/
theorem wit_arm64_nv_reject_run :
    Eventually (armTarget.mach.step witCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = wcReject64)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleRejectNvCase.slabBytes (wcNvDescPtr, ()))
        (armTarget.mach.labelAddr witCert.host "aig_check_witness")) :=
  wit_nv_reject_run_of_target arm64ArchTarget witCert
    (show witCert.bound "aig_check_witness" ≤ arm64ArchTarget.abi.maxStack from wit_bound_le_2048)

end

end LeanQbe.T.Arm64.AigerWitnessCert
