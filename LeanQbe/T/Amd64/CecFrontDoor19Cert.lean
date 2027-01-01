/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19Linked
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19EmitData
public import LeanQbe.T.Amd64.Examples.BenchWindow
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed x86-64 ELF & Machine Certificate for `cec_check_aiger19_pair`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.CecFrontDoor19Cert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19Linked
open LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon

public section

/-- All `584` functions in `cecFd19Mod` satisfy `x64LegalTarget`. -/
theorem cecFd19_x64_legalSigAll : LegalSigAll x64LegalTarget cecFd19Mod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"cec_check_aiger19_pair"` fits cleanly inside `4096 B`. -/
theorem cecFd19_x64_bound_le : cecFd19Cert.bound "cec_check_aiger19_pair" ≤ 4096 :=
  cecFd19_bound_le

/-- Concrete entry stack frame size emitted for x86-64 `"cec_check_aiger19_pair"`. -/
theorem cecFd19_x64_bound_eq : cecFd19Cert.bound "cec_check_aiger19_pair" = 2120 :=
  cecFd19_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem cecFd19_x64_bounds_le : (cecFd19Cert.bounds.all fun p => p.2.ble 4096) = true :=
  cecFd19_bounds_le

/-- Standalone `compileModule` emission identity reproducing `cecFd19Cert.code`. -/
theorem cecFd19_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
      LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19EmitData.fns
      LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19EmitData.hints =
      Except.ok (cecFd19Cert.code, cecFd19Cert.bounds) :=
  cecFd19_emit_eq

/-- Closed-object x86-64 ELF lowering soundness for `cecFd19Cert.code`. -/
theorem cecFd19_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals cecFd19Cert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc,
      assembleX64With rc cecFd19Cert.code none = .ok (Asm.CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := Asm.CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc cecFd19Cert.code baseAddr
      let exe := layout.apply cecFd19Cert.code
      (∃ hsmall : exe.sizeBefore cecFd19Cert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host cecFd19Cert.code layout hsmall)) ∧
      Asm.CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        cecFd19Cert.code layout blob :=
  lowerDirectives_closed_sound globals cecFd19Cert.code true lm h hno baseAddr

/-- Host-parametric `x64Target.Defined ∧ x64Target.FnSpec` for `"cec_check_aiger19_pair"`. -/
theorem cecFd19_x64_fnSpec [hh : Host] (k₀ : Nat) (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_aiger19_pair" ∧
      x64Target.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (cecFd19Cert.bound "cec_check_aiger19_pair") 0 :=
  cecFd19_fnSpec_of_target x64ArchTarget4K cecFd19Cert hh k₀ hc hu

/-- Full three-way host-parametric machine soundness of `"cec_check_aiger19_pair"`. -/
theorem cecFd19_x64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
          (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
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
          (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region
              (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
              (cecFd19Cert.bound "cec_check_aiger19_pair" + 8) ⋆ R) st.data.dmem) ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_sound_of_target x64ArchTarget4K cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- Sequential/combinational `ACCEPT` (`rax = 20#64 → TraceEquiv + ResetCompat`) specialization. -/
theorem cecFd19_x64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
          (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_accept_sound_of_target x64ArchTarget4K cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- Combinational `ACCEPT` (`rax = 20#64 → ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv`). -/
theorem cecFd19_x64_comb_sound [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : d.rmap_len = 0#64) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
          (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ h0 h1,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            (h0.base.L = 0 ∧ h1.base.L = 0 → ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_comb_sound_of_target x64ArchTarget4K cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Counterexample (`rax = 10#64 → MiterNonEquiv p.toMiter`) host soundness theorem. -/
theorem cecFd19_x64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : cecFd19Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecFd19Cert.bound "cec_check_aiger19_pair"))
          (cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  cecFd19_cex_sound_of_target x64ArchTarget4K cecFd19Cert hh k₀ hc hu s ra descPtr hintsPtr
    hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints
    hwork hm

/-- `NV-1` non-vacuity: running `cecFd19Cert.host` on `hdr9NvCase` returns `20#64`. -/
theorem cecFd19_x64_nv_hdr9_run :
    Eventually (x64Target.mach.step cecFd19Cert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ h0 h1 rm p,
          parseAiger19 hdr9GoldBs = some h0 ∧ parseAiger19 hdr9ImplBs = some h1 ∧
          h0.nFields = 9 ∧ h1.nFields = 9 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (cecFd19Cert.bound "cec_check_aiger19_pair") hdr9NvCase.slabBytes
          (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr cecFd19Cert.host "cec_check_aiger19_pair")) :=
  cecFd19_nv_hdr9_run_of_target x64ArchTarget4K cecFd19Cert
    (show cecFd19Cert.bound "cec_check_aiger19_pair" ≤ x64ArchTarget4K.abi.maxStack from
      cecFd19_bound_le)

/-- `NV-1` non-vacuity: running `cecFd19Cert.host` on `bjfNvCase` returns `20#64` + `TraceEquiv`.
-/
theorem cecFd19_x64_nv_bjf_run :
    Eventually (x64Target.mach.step cecFd19Cert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdAccept64 ∧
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
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (cecFd19Cert.bound "cec_check_aiger19_pair") bjfNvCase.slabBytes
          (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr cecFd19Cert.host "cec_check_aiger19_pair")) :=
  cecFd19_nv_bjf_run_of_target x64ArchTarget4K cecFd19Cert
    (show cecFd19Cert.bound "cec_check_aiger19_pair" ≤ x64ArchTarget4K.abi.maxStack from
      cecFd19_bound_le)

/-- `NV-1` non-vacuity: running `cecFd19Cert.host` on `rstNvCase` rejects (`0#64`). -/
theorem cecFd19_x64_nv_rst_run :
    Eventually (x64Target.mach.step cecFd19Cert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdReject64 ∧
        ∃ h0 h1 rm,
          parseAiger19 rstGoldBs = some h0 ∧ parseAiger19 rstImplBs = some h1 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ¬ ResetCompat h0.base h1.base rm)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (cecFd19Cert.bound "cec_check_aiger19_pair") rstNvCase.slabBytes
          (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr cecFd19Cert.host "cec_check_aiger19_pair")) :=
  cecFd19_nv_rst_run_of_target x64ArchTarget4K cecFd19Cert
    (show cecFd19Cert.bound "cec_check_aiger19_pair" ≤ x64ArchTarget4K.abi.maxStack from
      cecFd19_bound_le)

end

end LeanQbe.T.Amd64.CecFrontDoor19Cert
