/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData
public import LeanQbe.T.Amd64.Examples.BenchWindow
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed x86-64 ELF-Object & Machine Certificate for `cec_check_aiger_pair`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.CecFrontDoorCert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked
open LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon

public section

/-- All functions in the linked front-door module satisfy `x64LegalTarget`. -/
theorem cecFd_x64_legalSigAll : LegalSigAll x64LegalTarget cecFdMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"cec_check_aiger_pair"` fits cleanly inside `4096 B` (`100`x headroom). -/
theorem cecFd_x64_bound_le : cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  cecFd_bound_le

/-- Concrete entry stack frame size emitted for x86-64 `"cec_check_aiger_pair"`. -/
theorem cecFd_x64_bound_eq : cecFdCert.bound "cec_check_aiger_pair" = 2120 :=
  cecFd_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem cecFd_x64_bounds_le : (cecFdCert.bounds.all fun p => p.2.ble 4096) = true :=
  cecFd_bounds_le

/-- Standalone `compileModule` emission identity reproducing `cecFdCert.code`. -/
theorem cecFd_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
      LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData.fns
      LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData.hints =
      Except.ok (cecFdCert.code, cecFdCert.bounds) :=
  cecFd_emit_eq

/-- Closed-object x86-64 ELF lowering soundness for `cecFdCert.code`. -/
theorem cecFd_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals cecFdCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc,
      assembleX64With rc cecFdCert.code none = .ok (Asm.CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := Asm.CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc cecFdCert.code baseAddr
      let exe := layout.apply cecFdCert.code
      (∃ hsmall : exe.sizeBefore cecFdCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host cecFdCert.code layout hsmall)) ∧
      Asm.CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        cecFdCert.code layout blob :=
  lowerDirectives_closed_sound globals cecFdCert.code true lm h hno baseAddr

/-- Host-parametric `x64Target.Defined ∧ x64Target.FnSpec` for `"cec_check_aiger_pair"`. -/
theorem cecFd_x64_fnSpec [hh : Host] (k₀ : Nat) (hc : cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_aiger_pair" ∧
      x64Target.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (cecFdCert.bound "cec_check_aiger_pair") 0 :=
  cecFd_fnSpec_of_target x64ArchTarget4K cecFdCert hh k₀ hc hu

/-- Full three-way host-parametric machine soundness of `"cec_check_aiger_pair"`. -/
theorem cecFd_x64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
          (cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 ∨ st.data.regs.get64 .rax = fdSat64 ∨
          st.data.regs.get64 .rax = fdReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
              (cecFdCert.bound "cec_check_aiger_pair" + 8) ⋆ R) st.data.dmem) ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ g0 g1 rm p,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_sound_of_target x64ArchTarget4K cecFdCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Sequential/combinational `ACCEPT` (`rax = 20#64 → TraceEquiv`) host specialization. -/
theorem cecFd_x64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
          (cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_accept_sound_of_target x64ArchTarget4K cecFdCert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- Combinational `ACCEPT` (`rax = 20#64 → ∀ iv, g0.evalComb iv = g1.evalComb iv`) theorem. -/
theorem cecFd_x64_comb_sound [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : d.rmap_len = 0#64) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
          (cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ g0 g1,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 → ∀ iv, g0.evalComb iv = g1.evalComb iv)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_comb_sound_of_target x64ArchTarget4K cecFdCert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Counterexample (`rax = 10#64 → MiterNonEquiv p.toMiter`) host soundness theorem. -/
theorem cecFd_x64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : cecFdCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFdCert.bound "cec_check_aiger_pair"))
          (cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ g0 g1 rm p,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cecFd_cex_sound_of_target x64ArchTarget4K cecFdCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen
    d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- `NV-1` non-vacuity: running `cecFdCert.host` on `combNvCase` terminates with `rax = 20#64`
(`fdAccept64`) and `MiterEquiv`. -/
theorem cecFd_x64_nv_comb_run :
    Eventually (x64Target.mach.step cecFdCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ g0 g1 rm p,
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (cecFdCert.bound "cec_check_aiger_pair") combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr cecFdCert.host "cec_check_aiger_pair")) :=
  cecFd_nv_comb_run_of_target x64ArchTarget4K cecFdCert
    (show cecFdCert.bound "cec_check_aiger_pair" ≤ x64ArchTarget4K.abi.maxStack from cecFd_bound_le)

/-- `NV-1` non-vacuity: running `cecFdCert.host` on `neNvCase` terminates with `rax = 10#64`
(`fdSat64`) and `MiterNonEquiv`. -/
theorem cecFd_x64_nv_cex_run :
    Eventually (x64Target.mach.step cecFdCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = fdSat64 ∧
        ∃ g0 g1 rm p,
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (cecFdCert.bound "cec_check_aiger_pair") neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr cecFdCert.host "cec_check_aiger_pair")) :=
  cecFd_nv_cex_run_of_target x64ArchTarget4K cecFdCert
    (show cecFdCert.bound "cec_check_aiger_pair" ≤ x64ArchTarget4K.abi.maxStack from cecFd_bound_le)

/-- `NV-1` non-vacuity: running `cecFdCert.host` on `seqNvCase` terminates with `rax = 20#64`
(`fdAccept64`) and sequential `TraceEquiv`. -/
theorem cecFd_x64_nv_seq_run :
    Eventually (x64Target.mach.step cecFdCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧ parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (cecFdCert.bound "cec_check_aiger_pair") seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr cecFdCert.host "cec_check_aiger_pair")) :=
  cecFd_nv_seq_run_of_target x64ArchTarget4K cecFdCert
    (show cecFdCert.bound "cec_check_aiger_pair" ≤ x64ArchTarget4K.abi.maxStack from cecFd_bound_le)

end

end LeanQbe.T.Amd64.CecFrontDoorCert
