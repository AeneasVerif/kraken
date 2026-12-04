/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge

/-!
# Arch-Free `CecFrontDoor` Certificate & Non-Vacuity Combinators

Shared (`0` ISA imports) wrappers over `ArchClaimTarget` and `FrontDoorLinkedBridge` for
`LeanQbe/T/{Amd64,Arm64}/CecFrontDoorCert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

public section

/-- `compileModule` emission identity for any `cecFrontDoorLinkedMod` `LinkedCert` via
`ArchClaimBundle.emit_eq_of_linkedCert`. -/
theorem cecFd_emit_eq_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes [] [] 0
        cecFrontDoorLinkedMod.fns (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  emit_eq_of_linkedCert cert

/-- Arch-parametric `cec_check_aiger_pair` `Defined` + `FnSpec` over `ArchClaimTarget`. -/
theorem cecFd_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "cec_check_aiger_pair" ∧
      τ.abi.T.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (cert.bound "cec_check_aiger_pair") 0 :=
  letI := τ.postPairOk
  cec_fd_fnSpec_of_linked_cert τ.abi cert hh k₀ hc hu

/-- Arch-parametric three-way soundness of `cec_check_aiger_pair` over `ArchClaimTarget`. -/
theorem cecFd_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrmLen : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = fdReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            τ.abi.exitFrame s (cert.bound "cec_check_aiger_pair") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st))) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 →
          ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 →
          ∃ g0 g1 rm p,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

/-- Arch-parametric sequential/comb `ACCEPT` (`20#64 → TraceEquiv`) soundness over
`ArchClaimTarget`. -/
theorem cecFd_accept_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrmLen : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 →
          ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_accept_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

/-- Arch-parametric combinational `ACCEPT` (`20#64 → g0.evalComb = g1.evalComb`) soundness over
`ArchClaimTarget`. -/
theorem cecFd_comb_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : d.rmap_len = 0#64) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 →
          ∃ g0 g1,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 → ∀ iv, g0.evalComb iv = g1.evalComb iv)))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_comb_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Arch-parametric `SAT` / non-equivalence (`10#64 → MiterNonEquiv`) soundness over
`ArchClaimTarget`. -/
theorem cecFd_cex_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
    (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 →
          ∃ g0 g1 rm p,
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_cex_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Arch-parametric `NV-1` combinational accept run (`20#64`) over `ArchClaimTarget`. -/
theorem cecFd_nv_comb_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger_pair" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∧
        ∃ g0 g1 rm p,
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "cec_check_aiger_pair") combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_nv_comb_run_of_linked_cert τ.abi cert hbound

/-- Arch-parametric `NV-1` CEX run (`10#64`) over `ArchClaimTarget`. -/
theorem cecFd_nv_cex_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger_pair" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 ∧
        ∃ g0 g1 rm p,
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "cec_check_aiger_pair") neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_nv_cex_run_of_linked_cert τ.abi cert hbound

/-- Arch-parametric `NV-1` sequential PDR accept run (`20#64` + `TraceEquiv`) over
`ArchClaimTarget`. -/
theorem cecFd_nv_seq_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger_pair" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∧
        ∃ g0 g1 rm p, ∃ (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧
          parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ hIn hOut, TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "cec_check_aiger_pair") seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "cec_check_aiger_pair")) :=
  letI := τ.postPairOk
  cec_fd_nv_seq_run_of_linked_cert τ.abi cert hbound

end

end LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon
