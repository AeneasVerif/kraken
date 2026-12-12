/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ExampleCertCommonKit
public import LeanQbe.T.Examples.Cec.WitnessLinkedBridge

/-!
# Arch-Free `AigerWitness` Certificate & Non-Vacuity Combinators

Shared (`0` ISA imports) wrappers over `ArchClaimTarget` and `WitnessLinkedBridge` for
`LeanQbe/T/{Amd64,Arm64}/AigerWitnessCert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Build.CertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.ExampleCertCommonKit
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.WitnessLinkedBridge
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

/-- `compileModule` emission identity for any `aigWitnessModule` `LinkedCert`. -/
public theorem wit_emit_eq_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigWitnessModule [] [] 0 maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes [] [] 0
        aigWitnessModule.fns (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  target_emit_eq τ cert

/-- Arch-parametric `aig_check_witness` `Defined` + `FnSpec` over `ArchClaimTarget`. -/
public theorem wit_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigWitnessModule [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "aig_check_witness" ∧
      τ.abi.T.FnSpec hh "aig_check_witness"
        (aigWitnessEnv "aig_check_witness" [i64] [i64])
        (cert.bound "aig_check_witness") 0 :=
  letI := τ.postPairOk
  wit_fnSpec_of_linked_cert τ.abi cert hh k₀ hc hu

/-- Arch-parametric soundness of `aig_check_witness` over `ArchClaimTarget`. -/
public theorem wit_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigWitnessModule [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr : BitVec 64)
    (d : WitDescState) (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (haig : aigBs.length = d.aig_len.toNat) (hwit : witBs.length = d.wit_len.toNat)
    (hwork : workBs.length = d.work_cap.toNat)
    (hm : (witFootprint descPtr d aigBs witBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "aig_check_witness") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = wcSat64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = wcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (witFootprint descPtr d aigBs witBs workBs' ⋆
            τ.abi.exitFrame s (cert.bound "aig_check_witness") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st))) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = wcSat64 →
          ∃ g w t,
            parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧
            WitnessHits g w t ∧
            g.BadReachableAt w.prop t))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "aig_check_witness")) :=
  letI := τ.postPairOk
  wit_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr d aigBs witBs workBs R
    h0 hsp hnonzero haig hwit hwork hm

/-- Arch-parametric `NV-1` valid witness run (`10#64` + `BadReachableAt`). -/
public theorem wit_nv_valid_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigWitnessModule [] [] 0 maxB)
    (hbound : cert.bound "aig_check_witness" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = wcSat64 ∧
        parseAiger19 toggleAigBs = some toggleAig19 ∧
        parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
          some toggleWitValid ∧
        WitnessHits toggleAig19 toggleWitValid 1 ∧
        toggleAig19.BadReachableAt 0 1)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64])
          (cert.bound "aig_check_witness") toggleValidNvCase.slabBytes (wcNvDescPtr, ()))
        (τ.abi.T.mach.labelAddr cert.host "aig_check_witness")) :=
  letI := τ.postPairOk
  wit_nv_valid_run_of_linked_cert τ.abi cert hbound

/-- Arch-parametric `NV-1` rejecting witness run (`0#64`). -/
public theorem wit_nv_reject_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigWitnessModule [] [] 0 maxB)
    (hbound : cert.bound "aig_check_witness" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = wcReject64)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64])
          (cert.bound "aig_check_witness") toggleRejectNvCase.slabBytes (wcNvDescPtr, ()))
        (τ.abi.T.mach.labelAddr cert.host "aig_check_witness")) :=
  letI := τ.postPairOk
  wit_nv_reject_run_of_linked_cert τ.abi cert hbound

end LeanQbe.T.Examples.Cec.Witness.Build.CertCommon
