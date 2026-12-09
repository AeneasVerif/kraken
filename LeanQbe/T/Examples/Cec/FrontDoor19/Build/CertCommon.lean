/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
public import LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge

/-!
# Arch-Free `CecFrontDoor19` Certificate & Non-Vacuity Combinators

Shared (`0` ISA imports) wrappers over `ArchClaimTarget`, `FrontDoor.SharedSpine`, and
`FrontDoor19LinkedBridge` for `LeanQbe/T/{Amd64,Arm64}/CecFrontDoor19Cert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

public section

theorem cecFd19_emit_eq_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes [] [] 0
        cecFd19LinkedMod.fns (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  emit_eq_of_linkedCert cert

theorem cecFd19_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "cec_check_aiger19_pair" ∧
      τ.abi.T.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (cert.bound "cec_check_aiger19_pair") 0 :=
  letI := τ.postPairOk
  cec_fd19_fnSpec_of_linked_cert τ.abi cert hh k₀ hc hu

theorem cecFd19_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrmLen : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger19_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs workBs R) :
    TargetPairSoundStmt τ cert "cec_check_aiger19_pair" hh s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs R
      (Fd19AcceptTrace aig0Bs aig1Bs rmapBs)
      (Fd19MiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv) :=
  letI := τ.postPairOk
  cec_fd19_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

theorem cecFd19_accept_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrmLen : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger19_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs workBs R) :
    TargetPairOutcomeStmt τ cert "cec_check_aiger19_pair" hh s ra fdAccept64
      (Fd19AcceptTrace aig0Bs aig1Bs rmapBs) :=
  letI := τ.postPairOk
  cec_fd19_accept_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

theorem cecFd19_comb_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : d.rmap_len = 0#64) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger19_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs [] hintsBs workBs R) :
    TargetPairOutcomeStmt τ cert "cec_check_aiger19_pair" hh s ra fdAccept64
      (Fd19CombAccept aig0Bs aig1Bs) :=
  letI := τ.postPairOk
  cec_fd19_comb_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

theorem cecFd19_cex_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger19_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs workBs R) :
    TargetPairOutcomeStmt τ cert "cec_check_aiger19_pair" hh s ra fdSat64
      (Fd19MiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv) :=
  letI := τ.postPairOk
  cec_fd19_cex_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

theorem cecFd19_nv_hdr9_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger19_pair" ≤ τ.abi.maxStack) :
    TargetPairNvRunStmt τ cert "cec_check_aiger19_pair" hdr9NvCase fdAccept64
      (∃ h0 h1 rm p,
        parseAiger19 hdr9GoldBs = some h0 ∧ parseAiger19 hdr9ImplBs = some h1 ∧
        h0.nFields = 9 ∧ h1.nFields = 9 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
        parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
        ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
        MiterEquiv p.toMiter) :=
  letI := τ.postPairOk
  cec_fd19_nv_hdr9_run_of_linked_cert τ.abi cert hbound

theorem cecFd19_nv_bjf_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger19_pair" ≤ τ.abi.maxStack) :
    TargetPairNvRunStmt τ cert "cec_check_aiger19_pair" bjfNvCase fdAccept64
      (∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
        parseAiger19 bjfGoldBs = some h0 ∧ parseAiger19 bjfImplBs = some h1 ∧
        h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
        h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
        parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
        ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
        h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
        ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
          (h1.base.toSeqCircuit rm.piConsts) hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) :=
  letI := τ.postPairOk
  cec_fd19_nv_bjf_run_of_linked_cert τ.abi cert hbound

theorem cecFd19_nv_rst_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger19_pair" ≤ τ.abi.maxStack) :
    TargetPairNvRunStmt τ cert "cec_check_aiger19_pair" rstNvCase fdReject64
      (∃ h0 h1 rm,
        parseAiger19 rstGoldBs = some h0 ∧ parseAiger19 rstImplBs = some h1 ∧
        parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
        ¬ ResetCompat h0.base h1.base rm) :=
  letI := τ.postPairOk
  cec_fd19_nv_rst_run_of_linked_cert τ.abi cert hbound

end

end LeanQbe.T.Examples.Cec.FrontDoor19.Build.CertCommon
