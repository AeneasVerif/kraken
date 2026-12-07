/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Cec.LinkedPlanBridge
public import LeanQbe.T.Examples.Cec.KittenPlanBridge
public import LeanQbe.T.Examples.Cec.NvTier2.FullNvTier2

/-!
# Arch-Free `Cec` Certificate & Non-Vacuity Combinators (`Cec.Build.Common.CecCertCommon`)

Shared (`0` ISA imports) wrappers over `ArchClaimBundle`, `LinkedPlanBridge`, `KittenPlanBridge`,
and `NvTier2.FullNvTier2` for `T/{Amd64,Arm64}/{CecCert,CecCertKitten,CecNvTier2}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.KittenPlanBridge
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.NvTier2

public section

/-- `compileModule` emission identity for any `cecPlanLinkedMod` `LinkedCert` via
`ArchClaimBundle.emit_eq_of_linkedCert`. -/
theorem cec_emit_eq_of_cert {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl cecPlanLinkedMod [] [] 0 maxB)
    {fns : List Fn} {hints : List T.Hints}
    (hfns : fns = cecPlanLinkedMod.fns)
    (hhints : hints = chunksHints cert.chunks) :
    compileModule T.toIsa lt T.frame.raBytes [] [] 0 fns hints =
      Except.ok (cert.code, cert.bounds) := by
  subst hfns hhints
  exact emit_eq_of_linkedCert cert

/-- Arch-parametric `cec_check_bytes` `Defined` + `FnSpec` over `ArchClaimTarget`. -/
theorem cec_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "cec_check_bytes" ∧
      τ.abi.T.FnSpec hh "cec_check_bytes" cecCheckBytesSpec (cert.bound "cec_check_bytes") 0 :=
  letI := τ.postPairOk
  cec_check_bytes_fnSpec_of_bench_cert τ.abi cert hleg hh k₀ hc hu

/-- Arch-parametric host soundness of `cec_check_bytes` over `ArchClaimTarget`. -/
theorem cec_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : τ.abi.argAt 0 s = probPtr) (h1 : τ.abi.argAt 1 s = probLen)
    (h2 : τ.abi.argAt 2 s = hintsPtr) (h3 : τ.abi.argAt 3 s = hintsLen)
    (h4 : τ.abi.argAt 4 s = workPtr) (h5 : τ.abi.argAt 5 s = workCap)
    (hsp : τ.abi.stackPre s ra)
    (hs : (Eq m ⋆ τ.abi.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R)
      (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (τ.abi.retGpr (τ.abi.T.mach.data st) = cecAccept64 ∨
            τ.abi.retGpr (τ.abi.T.mach.data st) = cecSat64 ∨
            τ.abi.retGpr (τ.abi.T.mach.data st) = cecReject64) ∧
          (τ.abi.retGpr (τ.abi.T.mach.data st) = cecAccept64 →
            ∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (τ.abi.retGpr (τ.abi.T.mach.data st) = cecSat64 →
            ∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm)
            m' ∧
          (Eq m' ⋆ τ.abi.exitFrame s (cert.bound "cec_check_bytes") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st)))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_bytes")) :=
  letI := τ.postPairOk
  cec_check_bytes_sound_of_plan_cert τ.abi cert hleg hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 hsp hs

/-- Arch-parametric `20#64 → MiterEquiv` specialization over `ArchClaimTarget`. -/
theorem cec_accept_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : τ.abi.argAt 0 s = probPtr) (h1 : τ.abi.argAt 1 s = probLen)
    (h2 : τ.abi.argAt 2 s = hintsPtr) (h3 : τ.abi.argAt 3 s = hintsLen)
    (h4 : τ.abi.argAt 4 s = workPtr) (h5 : τ.abi.argAt 5 s = workCap)
    (hsp : τ.abi.stackPre s ra)
    (hs : (Eq m ⋆ τ.abi.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R)
      (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = cecAccept64 →
          ∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm)
            m' ∧
          (Eq m' ⋆ τ.abi.exitFrame s (cert.bound "cec_check_bytes") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st)))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_bytes")) :=
  letI := τ.postPairOk
  cec_check_bytes_accept_sound_of_plan_cert τ.abi cert hleg hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 hsp hs

/-- Arch-parametric `10#64 → MiterNonEquiv` specialization over `ArchClaimTarget`. -/
theorem cec_cex_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : τ.abi.argAt 0 s = probPtr) (h1 : τ.abi.argAt 1 s = probLen)
    (h2 : τ.abi.argAt 2 s = hintsPtr) (h3 : τ.abi.argAt 3 s = hintsLen)
    (h4 : τ.abi.argAt 4 s = workPtr) (h5 : τ.abi.argAt 5 s = workCap)
    (hsp : τ.abi.stackPre s ra)
    (hs : (Eq m ⋆ τ.abi.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R)
      (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = cecSat64 →
          ∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm)
            m' ∧
          (Eq m' ⋆ τ.abi.exitFrame s (cert.bound "cec_check_bytes") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st)))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "cec_check_bytes")) :=
  letI := τ.postPairOk
  cec_check_bytes_cex_sound_of_plan_cert τ.abi cert hleg hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 hsp hs

/-- Arch-parametric `NV-1` accept run (`20#64`) over `ArchClaimTarget`. -/
theorem cec_nv_accept_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hbound : cert.bound "cec_check_bytes" ≤ τ.abi.maxStack) :
    have args := (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = cecAccept64 ∧
        ∃ p, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cert.bound "cec_check_bytes") nvSlabBytes args)
        (τ.abi.T.mach.labelAddr cert.host "cec_check_bytes")) :=
  letI := τ.postPairOk
  cec_check_bytes_nv_accept_run_of_plan_cert τ.abi cert hleg hbound

/-- Arch-parametric `NV-1` CEX run (`10#64`) over `ArchClaimTarget`. -/
theorem cec_nv_cex_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hbound : cert.bound "cec_check_bytes" ≤ τ.abi.maxStack) :
    have args := (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = cecSat64 ∧
        ∃ p, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cert.bound "cec_check_bytes") nvCexSlabBytes args)
        (τ.abi.T.mach.labelAddr cert.host "cec_check_bytes")) :=
  letI := τ.postPairOk
  cec_check_bytes_nv_cex_run_of_plan_cert τ.abi cert hleg hbound

/-- Arch-parametric `NV-1` Tier-1 Kitten run (`20#64` + `nvKittenEvidence` + exit frame)
over `ArchClaimTarget`. -/
theorem cec_nv_kitten_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt cecPlanLinkedMod.fns)
    (hbound : cert.bound "cec_check_bytes" ≤ τ.abi.maxStack)
    (hmem : nvKSlabBytes.length ≤ τ.abi.maxMem) :
    have args := (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = cecAccept64 ∧
        (∃ p, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m', nvKittenEvidence m' ∧
          (Eq m' ⋆ τ.abi.initExitFrame (cert.bound "cec_check_bytes") ⋆ emp)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st)))
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cert.bound "cec_check_bytes") nvKSlabBytes args)
        (τ.abi.T.mach.labelAddr cert.host "cec_check_bytes")) :=
  letI := τ.postPairOk
  cec_check_bytes_nv_kitten_run_of_plan_cert τ.abi cert hleg hbound hmem

/-- Arch-parametric `NV-1` Tier-2 Kissat fallback run (`xor6`, `20#64` + `cecTier2PostMem` +
`T.Exit`) routed directly through `ArchClaimBundle.nv_run_of_moduleOk`. -/
theorem cec_nv_tier2_run_of_cert {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxB maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl cecPlanLinkedMod [] [] 0 maxB)
    (I : TargetInit T maxStack maxMem)
    (hleg : LegalSigAll lt cecPlanLinkedMod.fns)
    (hbound : cert.bound "cec_check_bytes" ≤ maxStack)
    (hbs : cecTier2SlabBytes.length ≤ maxMem)
    (hargs : (T.assignArgs [i64, i64, i64, i64, i64, i64]).isSome = true) :
    Eventually (T.mach.step cert.host)
      (fun st =>
        T.mach.pc st = I.ra0 ∧
        T.mach.getGpr (T.mach.data st) I.ret0 = 20#64 ∧
        (∃ p, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m', cecTier2PostMem m' ∧
          (Eq m' ⋆ T.Exit I.sp0 (cert.bound "cec_check_bytes") ⋆ emp)
            (T.mach.mem (T.mach.data st)))
      (T.mach.mkState
        (I.initState (cert.bound "cec_check_bytes") cecTier2SlabBytes cecTier2Args)
        (T.mach.labelAddr cert.host "cec_check_bytes")) := by
  have hmodOk : ModuleOk (cecTier2PlanEnv fullPlan) cecPlanLinkedMod :=
    cecPlanMod_moduleOk_uSlabRunEnv cecLinked_uninl_moduleOk fullPlan
  have hmemFn : cecTier2CheckBytesFn ∈ cecPlanLinkedMod.fns :=
    List.mem_append_right _ cecTier2CheckBytesFn_mem_cecCore
  have hmono : ∀ args m Q X X',
      cecTier2PlanEnv fullPlan cecTier2CheckBytesFn.name
        cecTier2CheckBytesFn.as cecTier2CheckBytesFn.rs args m Q X →
      cecTier2PlanEnv fullPlan cecTier2CheckBytesFn.name
        cecTier2CheckBytesFn.as cecTier2CheckBytesFn.rs args m Q X' :=
    fun _ _ _ _ _ h => cecTier2PlanEnv_noExit fullPlan _ _ _ _ _ _ _ _ h
  have hparse : ∃ p, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter :=
    ⟨cecTier2Prob, cecTier2ProbBs_parse, cecTier2Prob_miterEquiv⟩
  refine nv_run_of_moduleOk cert I hmodOk hleg hmemFn hmono
    cecTier2SlabBytes cecTier2Args hbound hbs hargs
    (cecTier2PlanEnv_witness fullPlan) (fun st h => ?_)
  rcases h with ⟨hpc, rets, m', ⟨rfl, hpostM⟩, hrets, _, hm⟩ | ⟨_, _, _, _, hX, _, _⟩
  · exact ⟨hpc, I.retsIn_singleton 20#64 (T.mach.data st) hrets, hparse, m', hpostM, hm⟩
  · exact False.elim hX

end

end LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
