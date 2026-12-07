/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge

/-!
# Arch-Free `CecFrontDoor19` Certificate & Non-Vacuity Combinators

Shared (`0` ISA imports) wrappers over `ArchClaimTarget` and `FrontDoor19LinkedBridge` for
`LeanQbe/T/{Amd64,Arm64}/CecFrontDoor19Cert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

public section

/-- `compileModule` emission identity for any `cecFd19LinkedMod` `LinkedCert`. -/
theorem cecFd19_emit_eq_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes [] [] 0
        cecFd19LinkedMod.fns (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  emit_eq_of_linkedCert cert

/-- Arch-parametric `cec_check_aiger19_pair` `Defined` + `FnSpec` over `ArchClaimTarget`. -/
theorem cecFd19_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "cec_check_aiger19_pair" ∧
      τ.abi.T.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (cert.bound "cec_check_aiger19_pair") 0 :=
  letI := τ.postPairOk
  cec_fd19_fnSpec_of_linked_cert τ.abi cert hh k₀ hc hu

/-- Arch-parametric three-way soundness of `cec_check_aiger19_pair` over `ArchClaimTarget`. -/
theorem cecFd19_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = fdReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            τ.abi.exitFrame s (cert.bound "cec_check_aiger19_pair") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st))) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

/-- Arch-parametric sequential/comb AIGER 1.9 `ACCEPT` soundness over `ArchClaimTarget`. -/
theorem cecFd19_accept_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_accept_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

/-- Arch-parametric combinational AIGER 1.9 `ACCEPT` soundness over `ArchClaimTarget`. -/
theorem cecFd19_comb_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 →
          ∃ h0 h1,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            (h0.base.L = 0 ∧ h1.base.L = 0 →
              ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv)))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_comb_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Arch-parametric AIGER 1.9 `SAT` / non-equivalence soundness over `ArchClaimTarget`. -/
theorem cecFd19_cex_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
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
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_cex_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

/-- Arch-parametric `NV-1` `9`-field accept run (`20#64`) over `ArchClaimTarget`. -/
theorem cecFd19_nv_hdr9_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger19_pair" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∧
        ∃ h0 h1 rm p,
          parseAiger19 hdr9GoldBs = some h0 ∧ parseAiger19 hdr9ImplBs = some h1 ∧
          h0.nFields = 9 ∧ h1.nFields = 9 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧
          buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterEquiv p.toMiter)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "cec_check_aiger19_pair") hdr9NvCase.slabBytes
          (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_nv_hdr9_run_of_linked_cert τ.abi cert hbound

/-- Arch-parametric `NV-1` `B/J/F ≠ 0` seq accept run (`20#64` + `TraceEquiv`). -/
theorem cecFd19_nv_bjf_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger19_pair" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∧
        ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
          parseAiger19 bjfGoldBs = some h0 ∧ parseAiger19 bjfImplBs = some h1 ∧
          h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧
          buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
            (h1.base.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "cec_check_aiger19_pair") bjfNvCase.slabBytes
          (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_nv_bjf_run_of_linked_cert τ.abi cert hbound

/-- Arch-parametric `NV-1` latch-reset mismatch reject run (`0#64`) over `ArchClaimTarget`. -/
theorem cecFd19_nv_rst_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger19_pair" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdReject64 ∧
        ∃ h0 h1 rm,
          parseAiger19 rstGoldBs = some h0 ∧ parseAiger19 rstImplBs = some h1 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ¬ ResetCompat h0.base h1.base rm)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "cec_check_aiger19_pair") rstNvCase.slabBytes
          (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) :=
  letI := τ.postPairOk
  cec_fd19_nv_rst_run_of_linked_cert τ.abi cert hbound

end

end LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon
