/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19Linked
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19EmitData
public import LeanQbe.T.Arm64.Examples.BenchWindow
public import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed AArch64 ELF & Machine Certificate for `cec_check_aiger19_pair`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.CecFrontDoor19Cert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19Linked
open LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon

public section

/-- All `584` functions in `cecFd19Mod` satisfy `armLegalTarget`. -/
theorem cecFd19_arm64_legalSigAll : LegalSigAll armLegalTarget cecFd19Mod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"cec_check_aiger19_pair"` fits cleanly inside `4096 B`. -/
theorem cecFd19_arm64_bound_le : cecFd19Cert.bound "cec_check_aiger19_pair" ≤ 4096 :=
  cecFd19_bound_le

/-- Stack bound on `"cec_check_aiger19_pair"` fits within `armInit`'s `2048 B` slab. -/
theorem cecFd19_arm64_bound_le_2048 : cecFd19Cert.bound "cec_check_aiger19_pair" ≤ 2048 :=
  cecFd19_bound_le_2048

/-- Concrete entry stack frame size emitted for AArch64 `"cec_check_aiger19_pair"`. -/
theorem cecFd19_arm64_bound_eq : cecFd19Cert.bound "cec_check_aiger19_pair" = 2016 :=
  cecFd19_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem cecFd19_arm64_bounds_le : (cecFd19Cert.bounds.all fun p => p.2.ble 4096) = true :=
  cecFd19_bounds_le

/-- Standalone `compileModule` emission identity reproducing `cecFd19Cert.code`. -/
theorem cecFd19_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
      LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19EmitData.fns
      LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19EmitData.hints =
      Except.ok (cecFd19Cert.code, cecFd19Cert.bounds) :=
  cecFd19_emit_eq

/-- Closed-object AArch64 ELF lowering soundness for `cecFd19Cert.code`. -/
theorem cecFd19_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals cecFd19Cert.code false true = Except.ok lm)
    (hno : lm.relocs = []) :
    ∃ choices,
      assembleArm64 cecFd19Cert.code choices = Except.ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (List.map Prod.fst lm.blob.labels).Nodup ∧
      DirsBytesSound choices lm.blob.bytes (AsmV2.lookupLabel lm.blob.labels)
        (AsmV2.lookupPoolAddr lm.blob) cecFd19Cert.code 0 ∧
      ∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s] :=
  lowerDirectives_closed_sound globals cecFd19Cert.code false true lm h hno

/-- Host-parametric `armTarget.Defined ∧ armTarget.FnSpec` for `"cec_check_aiger19_pair"`. -/
theorem cecFd19_arm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_aiger19_pair" ∧
      armTarget.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (cecFd19Cert.bound "cec_check_aiger19_pair") 0 :=
  cecFd19_fnSpec_of_target arm64ArchTarget cecFd19Cert hh k₀ hc hu

/-- Full three-way host-parametric machine soundness of `"cec_check_aiger19_pair"`. -/
theorem cecFd19_arm64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
        (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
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
          (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region
              (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
              (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_sound_of_target arm64ArchTarget cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- Sequential/combinational `ACCEPT` (`X0 = 20#64 → TraceEquiv + ResetCompat`) specialization. -/
theorem cecFd19_arm64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
        (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_accept_sound_of_target arm64ArchTarget cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- Combinational `ACCEPT` (`X0 = 20#64 → ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv`). -/
theorem cecFd19_arm64_comb_sound [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
        (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ h0 h1,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            (h0.base.L = 0 ∧ h1.base.L = 0 → ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_comb_sound_of_target arm64ArchTarget cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Counterexample (`X0 = 10#64 → MiterNonEquiv p.toMiter`) host soundness theorem. -/
theorem cecFd19_arm64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
        (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_cex_sound_of_target arm64ArchTarget cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- `NV-1` non-vacuity: running `cecFd19Cert.host` on `hdr9NvCase` returns `20#64`. -/
theorem cecFd19_arm64_nv_hdr9_run :
    Eventually (armTarget.mach.step cecFd19Cert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ h0 h1 rm p,
          parseAiger19 hdr9GoldBs = some h0 ∧ parseAiger19 hdr9ImplBs = some h1 ∧
          h0.nFields = 9 ∧ h1.nFields = 9 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (cecFd19Cert.bound "cec_check_aiger19_pair") hdr9NvCase.slabBytes
          (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr cecFd19Cert.host "cec_check_aiger19_pair")) :=
  cecFd19_nv_hdr9_run_of_target arm64ArchTarget cecFd19Cert
    (show cecFd19Cert.bound "cec_check_aiger19_pair" ≤ arm64ArchTarget.abi.maxStack from
      cecFd19_bound_le_2048)

/-- `NV-1` non-vacuity: running `cecFd19Cert.host` on `bjfNvCase` returns `20#64` + `TraceEquiv`.
-/
theorem cecFd19_arm64_nv_bjf_run :
    Eventually (armTarget.mach.step cecFd19Cert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
          parseAiger19 bjfGoldBs = some h0 ∧ parseAiger19 bjfImplBs = some h1 ∧
          h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
            (h1.base.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (cecFd19Cert.bound "cec_check_aiger19_pair") bjfNvCase.slabBytes
          (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr cecFd19Cert.host "cec_check_aiger19_pair")) :=
  cecFd19_nv_bjf_run_of_target arm64ArchTarget cecFd19Cert
    (show cecFd19Cert.bound "cec_check_aiger19_pair" ≤ arm64ArchTarget.abi.maxStack from
      cecFd19_bound_le_2048)

/-- `NV-1` non-vacuity: running `cecFd19Cert.host` on `rstNvCase` rejects (`0#64`). -/
theorem cecFd19_arm64_nv_rst_run :
    Eventually (armTarget.mach.step cecFd19Cert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdReject64 ∧
        ∃ h0 h1 rm,
          parseAiger19 rstGoldBs = some h0 ∧ parseAiger19 rstImplBs = some h1 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ¬ ResetCompat h0.base h1.base rm)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (cecFd19Cert.bound "cec_check_aiger19_pair") rstNvCase.slabBytes
          (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr cecFd19Cert.host "cec_check_aiger19_pair")) :=
  cecFd19_nv_rst_run_of_target arm64ArchTarget cecFd19Cert
    (show cecFd19Cert.bound "cec_check_aiger19_pair" ≤ arm64ArchTarget.abi.maxStack from
      cecFd19_bound_le_2048)

end

end LeanQbe.T.Arm64.CecFrontDoor19Cert
