/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData
public import LeanQbe.T.Arm64.Examples.BenchWindow
public import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed AArch64 ELF-Object & Machine Certificate for `cec_check_aiger_pair`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.CecFrontDoorCert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
open LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon

public section

/-- All functions in the linked front-door module satisfy `armLegalTarget`. -/
theorem cecFd_arm64_legalSigAll : LegalSigAll armLegalTarget cecFdMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"cec_check_aiger_pair"` fits cleanly inside `4096 B`. -/
theorem cecFd_arm64_bound_le : cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  cecFd_bound_le

/-- Stack bound on `"cec_check_aiger_pair"` fits within `armInit`'s default `2048 B` slab. -/
theorem cecFd_arm64_bound_le_2048 : cecFdCert.bound "cec_check_aiger_pair" ≤ 2048 :=
  cecFd_bound_le_2048

/-- Concrete entry stack frame size emitted for AArch64 `"cec_check_aiger_pair"`. -/
theorem cecFd_arm64_bound_eq : cecFdCert.bound "cec_check_aiger_pair" = 2016 :=
  cecFd_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem cecFd_arm64_bounds_le : (cecFdCert.bounds.all fun p => p.2.ble 4096) = true :=
  cecFd_bounds_le

/-- Standalone `compileModule` emission identity reproducing `cecFdCert.code`. -/
theorem cecFd_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
      LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData.fns
      LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData.hints =
      Except.ok (cecFdCert.code, cecFdCert.bounds) :=
  cecFd_emit_eq

/-- Closed-object AArch64 ELF lowering soundness for `cecFdCert.code`. -/
theorem cecFd_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals cecFdCert.code false true = Except.ok lm)
    (hno : lm.relocs = []) :
    ∃ choices,
      assembleArm64 cecFdCert.code choices = Except.ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (List.map Prod.fst lm.blob.labels).Nodup ∧
      DirsBytesSound choices lm.blob.bytes (AsmV2.lookupLabel lm.blob.labels)
        (AsmV2.lookupPoolAddr lm.blob) cecFdCert.code 0 ∧
      ∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s] :=
  lowerDirectives_closed_sound globals cecFdCert.code false true lm h hno

/-- Host-parametric `armTarget.Defined ∧ armTarget.FnSpec` for `"cec_check_aiger_pair"`. -/
theorem cecFd_arm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_aiger_pair" ∧
      armTarget.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (cecFdCert.bound "cec_check_aiger_pair") 0 :=
  cecFd_fnSpec_of_target arm64ArchTarget cecFdCert hh k₀ hc hu

/-- Full three-way host-parametric machine soundness of `"cec_check_aiger_pair"`. -/
theorem cecFd_arm64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
        (cecFdCert.bound "cec_check_aiger_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
              (cecFdCert.bound "cec_check_aiger_pair") ⋆ R) st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ g0 g1 rm p,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_sound_of_target arm64ArchTarget cecFdCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Sequential/combinational `ACCEPT` (`X0 = 20#64 → TraceEquiv`) host specialization. -/
theorem cecFd_arm64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
        (cecFdCert.bound "cec_check_aiger_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_accept_sound_of_target arm64ArchTarget cecFdCert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- Combinational `ACCEPT` (`X0 = 20#64 → ∀ iv, g0.evalComb iv = g1.evalComb iv`) theorem. -/
theorem cecFd_arm64_comb_sound [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : d.rmap_len = 0#64) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
        (cecFdCert.bound "cec_check_aiger_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ g0 g1,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 → ∀ iv, g0.evalComb iv = g1.evalComb iv)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_comb_sound_of_target arm64ArchTarget cecFdCert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Counterexample (`X0 = 10#64 → MiterNonEquiv p.toMiter`) host soundness theorem. -/
theorem cecFd_arm64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
        (cecFdCert.bound "cec_check_aiger_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ g0 g1 rm p,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_cex_sound_of_target arm64ArchTarget cecFdCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen
    d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- `NV-1` non-vacuity: running `cecFdCert.host` on `combNvCase` terminates with `X0 = 20#64`
(`fdAccept64`) and `MiterEquiv`. -/
theorem cecFd_arm64_nv_comb_run :
    Eventually (armTarget.mach.step cecFdCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ g0 g1 rm p,
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (cecFdCert.bound "cec_check_aiger_pair") combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr cecFdCert.host "cec_check_aiger_pair")) :=
  cecFd_nv_comb_run_of_target arm64ArchTarget cecFdCert
    (show cecFdCert.bound "cec_check_aiger_pair" ≤ arm64ArchTarget.abi.maxStack from
      cecFd_bound_le_2048)

/-- `NV-1` non-vacuity: running `cecFdCert.host` on `neNvCase` terminates with `X0 = 10#64`
(`fdSat64`) and `MiterNonEquiv`. -/
theorem cecFd_arm64_nv_cex_run :
    Eventually (armTarget.mach.step cecFdCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∧
        ∃ g0 g1 rm p,
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (cecFdCert.bound "cec_check_aiger_pair") neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr cecFdCert.host "cec_check_aiger_pair")) :=
  cecFd_nv_cex_run_of_target arm64ArchTarget cecFdCert
    (show cecFdCert.bound "cec_check_aiger_pair" ≤ arm64ArchTarget.abi.maxStack from
      cecFd_bound_le_2048)

/-- `NV-1` non-vacuity: running `cecFdCert.host` on `seqNvCase` terminates with `X0 = 20#64`
(`fdAccept64`) and sequential `TraceEquiv`. -/
theorem cecFd_arm64_nv_seq_run :
    Eventually (armTarget.mach.step cecFdCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧ parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (cecFdCert.bound "cec_check_aiger_pair") seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr cecFdCert.host "cec_check_aiger_pair")) :=
  cecFd_nv_seq_run_of_target arm64ArchTarget cecFdCert
    (show cecFdCert.bound "cec_check_aiger_pair" ≤ arm64ArchTarget.abi.maxStack from
      cecFd_bound_le_2048)

end

end LeanQbe.T.Arm64.CecFrontDoorCert
