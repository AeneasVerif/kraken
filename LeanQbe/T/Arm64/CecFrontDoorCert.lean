/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData
public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas

/-!
# Certified AAPCS64 Arm64 Front-Door Linked Theorem Surface (`Arm64.CecFrontDoorCert`)

Specializes `FrontDoorLinkedBridge` to `armTarget` + zero-recomp `FrontDoorLinked.cecFdCert`
(`543` fns, `maxBound = 4096`, stack bound `"cec_check_aiger_pair" = 1872` B `≤ 2048` B),
together with:
- `cecFd_arm64_emit_eq`: kernel `compileModule` equality for computable
  `FrontDoorEmitData.{fns, hints}`.
- `cecFd_arm64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) `.text` byte
  provenance via `AsmV2.lowerDirectives_closed_sound`.
- `cecFd_arm64_sound_of_host` / `accept_sound` / `cex_sound`: arbitrary-host `Eventually`
  theorems.
- `cecFd_arm64_nv_{comb,cex,seq}_run`: closed `armInit` machine-code witnesses (`20#64` / `10#64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecFrontDoorCert

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

/-- All `543` function signatures in `FrontDoorLinked.cecFdMod` satisfy `armLegalTarget`. -/
theorem cecFd_arm64_legalSigAll : LegalSigAll armLegalTarget FrontDoorLinked.cecFdMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_arm64_bound_le : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  FrontDoorLinked.cecFd_bound_le

/-- Tight stack bound guarantee (`≤ 2048` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_arm64_bound_le_2048 :
    FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" ≤ 2048 :=
  FrontDoorLinked.cecFd_bound_le_2048

/-- Exact stack bound (`1872` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_arm64_bound_eq : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" = 1872 :=
  FrontDoorLinked.cecFd_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `543` functions). -/
theorem cecFd_arm64_bounds_le :
    FrontDoorLinked.cecFdCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  FrontDoorLinked.cecFd_bounds_le

/-- Kernel-proven emission equality tying `FrontDoorEmitData.{fns, hints}` to
`FrontDoorLinked.cecFdCert`. -/
theorem cecFd_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FrontDoorEmitData.fns FrontDoorEmitData.hints =
      Except.ok (FrontDoorLinked.cecFdCert.code, FrontDoorLinked.cecFdCert.bounds) :=
  FrontDoorLinked.cecFd_emit_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of
`FrontDoorLinked.cecFdCert.code` on AAPCS64 Arm64. -/
theorem cecFd_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals FrontDoorLinked.cecFdCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 FrontDoorLinked.cecFdCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (AsmV2.lookupLabel lm.blob.labels) (AsmV2.lookupPoolAddr lm.blob)
        FrontDoorLinked.cecFdCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  lowerDirectives_closed_sound globals FrontDoorLinked.cecFdCert.code false true lm h hno

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_aiger_pair"` from `cecFdCert`. -/
theorem cecFd_arm64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_aiger_pair" ∧
      armTarget.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") 0 :=
  cec_fd_fnSpec_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert hh k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 machine soundness for `cec_check_aiger_pair`:
`20#64 → TraceEquiv` under `rm.toRegCorr`, `10#64 → MiterNonEquiv`, `0#64` reject. -/
theorem cecFd_arm64_sound_of_host
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (st.data.dmem =⋆
            fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_sound_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- AAPCS64 Arm64 accept soundness (`X0 = 20#64` → sequential `TraceEquiv`). -/
theorem cecFd_arm64_accept_sound
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_accept_sound_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Combinational (`L = 0`, empty RMAP) AAPCS64 Arm64 accept soundness (`X0 = 20#64` →
`g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv, g0.evalComb iv = g1.evalComb iv`). -/
theorem cecFd_arm64_comb_sound
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ g0 g1 : AigerSeq,
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 →
              ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_comb_sound_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs hintsBs workBs R
    hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen hmem

/-- AAPCS64 Arm64 counterexample soundness (`X0 = 10#64` → `MiterNonEquiv`). -/
theorem cecFd_arm64_cex_sound
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_cex_sound_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Closed `armInit` machine-code non-vacuity witness: combinational `L = 0` accept (`20#64`)
on `FrontDoorLinked.cecFdCert.host`. -/
theorem cecFd_arm64_nv_comb_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair")
          combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  cec_fd_nv_comb_run_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert
    cecFd_arm64_bound_le_2048

/-- Closed `armInit` machine-code non-vacuity witness: combinational `L = 0` CEX (`10#64`)
on `FrontDoorLinked.cecFdCert.host`. -/
theorem cecFd_arm64_nv_cex_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair")
          neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  cec_fd_nv_cex_run_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert
    cecFd_arm64_bound_le_2048

/-- Closed `armInit` machine-code non-vacuity witness: sequential `L = 1` accept (`20#64`)
with explicit `RMAP1` on `FrontDoorLinked.cecFdCert.host`. -/
theorem cecFd_arm64_nv_seq_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧
          parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
            TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair")
          seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  cec_fd_nv_seq_run_of_linked_cert arm64BenchAbi FrontDoorLinked.cecFdCert
    cecFd_arm64_bound_le_2048

end LeanQbe.T.Arm64.CecFrontDoorCert
