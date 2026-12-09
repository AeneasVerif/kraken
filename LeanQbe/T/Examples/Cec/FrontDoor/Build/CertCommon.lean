/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
public import LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge

/-!
# Arch-Free `CecFrontDoor` Certificate & Non-Vacuity Combinators

Shared (`0` ISA imports) wrappers over `ArchClaimTarget`, `FrontDoor.SharedSpine`, and
`FrontDoorLinkedBridge` for `LeanQbe/T/{Amd64,Arm64}/CecFrontDoorCert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

public section

theorem cecFd_emit_eq_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes [] [] 0
        cecFrontDoorLinkedMod.fns (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  emit_eq_of_linkedCert cert

theorem cecFd_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "cec_check_aiger_pair" ∧
      τ.abi.T.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (cert.bound "cec_check_aiger_pair") 0 :=
  letI := τ.postPairOk
  cec_fd_fnSpec_of_linked_cert τ.abi cert hh k₀ hc hu

theorem cecFd_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrmLen : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs workBs R) :
    TargetPairSoundStmt τ cert "cec_check_aiger_pair" hh s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs R
      (FdAcceptTrace aig0Bs aig1Bs rmapBs) (FdMiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv) :=
  letI := τ.postPairOk
  cec_fd_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

theorem cecFd_accept_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrmLen : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs workBs R) :
    TargetPairOutcomeStmt τ cert "cec_check_aiger_pair" hh s ra fdAccept64
      (FdAcceptTrace aig0Bs aig1Bs rmapBs) :=
  letI := τ.postPairOk
  cec_fd_accept_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrmLen hhints hwork hm

theorem cecFd_comb_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : d.rmap_len = 0#64) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs [] hintsBs workBs R) :
    TargetPairOutcomeStmt τ cert "cec_check_aiger_pair" hh s ra fdAccept64
      (FdCombAccept aig0Bs aig1Bs) :=
  letI := τ.postPairOk
  cec_fd_comb_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

theorem cecFd_cex_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (ha0 : aig0Bs.length = d.aig0_len.toNat) (ha1 : aig1Bs.length = d.aig1_len.toNat)
    (hrm : rmapBs.length = d.rmap_len.toNat) (hhints : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : TargetPairEntryMem τ cert "cec_check_aiger_pair" s ra descPtr hintsPtr d
      aig0Bs aig1Bs rmapBs hintsBs workBs R) :
    TargetPairOutcomeStmt τ cert "cec_check_aiger_pair" hh s ra fdSat64
      (FdMiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv) :=
  letI := τ.postPairOk
  cec_fd_cex_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R h0 h1 h2 hsp hnonzero ha0 ha1 hrm hhints hwork hm

theorem cecFd_nv_comb_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger_pair" ≤ τ.abi.maxStack) :
    TargetPairNvRunStmt τ cert "cec_check_aiger_pair" combNvCase fdAccept64
      (FdMiterRel combGoldBs combImplBs [] MiterEquiv) :=
  letI := τ.postPairOk
  cec_fd_nv_comb_run_of_linked_cert τ.abi cert hbound

theorem cecFd_nv_cex_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger_pair" ≤ τ.abi.maxStack) :
    TargetPairNvRunStmt τ cert "cec_check_aiger_pair" neNvCase fdSat64
      (FdMiterRel combGoldBs neImplBs [] MiterNonEquiv) :=
  letI := τ.postPairOk
  cec_fd_nv_cex_run_of_linked_cert τ.abi cert hbound

theorem cecFd_nv_seq_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "cec_check_aiger_pair" ≤ τ.abi.maxStack) :
    TargetPairNvRunStmt τ cert "cec_check_aiger_pair" seqNvCase fdAccept64
      (FdAcceptTrace seqGoldBs seqImplBs seqRmapBs) :=
  letI := τ.postPairOk
  cec_fd_nv_seq_run_of_linked_cert τ.abi cert hbound

end

end LeanQbe.T.Examples.Cec.FrontDoor.Build.CertCommon
