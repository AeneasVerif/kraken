/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ExampleCertCommonKit
public import LeanQbe.T.Examples.Cec.BmcLinkedBridge

/-!
# Arch-Free `AigerBmc` Certificate & Non-Vacuity Combinators

Shared (`0` ISA imports) wrappers over `ArchClaimTarget` and `BmcLinkedBridge` for
`LeanQbe/T/{Amd64,Arm64}/AigerBmcCert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Bmc.Build.CertCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.ExampleCertCommonKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.BmcLinkedBridge
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

/-- `compileModule` emission identity for any `aigBmcLinkedMod` `LinkedCert`. -/
public theorem bmc_emit_eq_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigBmcLinkedMod [] [] 0 maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes [] [] 0
        aigBmcLinkedMod.fns (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  target_emit_eq τ cert

/-- Arch-parametric `aig_bmc` `Defined` + `FnSpec` over `ArchClaimTarget`. -/
public theorem bmc_fnSpec_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh) :
    τ.abi.T.Defined hh "aig_bmc" ∧
      τ.abi.T.FnSpec hh "aig_bmc"
        (aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64])
        (cert.bound "aig_bmc") 0 :=
  letI := τ.postPairOk
  bmc_fnSpec_of_linked_cert τ.abi cert hh k₀ hc hu

/-- Arch-parametric three-way soundness of `aig_bmc` over `ArchClaimTarget`. -/
public theorem bmc_sound_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "aig_bmc") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = bmcAccept64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = bmcSat64 ∨
          τ.abi.retGpr (τ.abi.T.mach.data st) = bmcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆
            τ.abi.exitFrame s (cert.bound "aig_bmc") ⋆ R)
            (τ.abi.T.mach.mem (τ.abi.T.mach.data st))) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧ g.SafeUpTo d.prop.toNat d.k.toNat) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = bmcSat64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "aig_bmc")) :=
  letI := τ.postPairOk
  bmc_sound_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aigBs hintsBs workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Arch-parametric `k`-induction base soundness of `aig_bmc` over `ArchClaimTarget`. -/
public theorem bmc_safe_kIndBase_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hh : τ.abi.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (τ.abi.T.mach.prog hh) k₀)
    (hu : τ.abi.T.LabelsUnique hh)
    (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : τ.abi.argAt 0 s = descPtr) (h1 : τ.abi.argAt 1 s = hintsPtr)
    (h2 : τ.abi.argAt 2 s = hintsLen) (hsp : τ.abi.stackPre s ra) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      τ.abi.entryFrame s ra (cert.bound "aig_bmc") ⋆ R) (τ.abi.T.mach.mem s)) :
    Eventually (τ.abi.T.mach.step hh)
      (fun st =>
        τ.abi.T.mach.pc st = ra ∧
        τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
        τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
        (τ.abi.retGpr (τ.abi.T.mach.data st) = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
              (d.k.toNat + 1)))
      (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh "aig_bmc")) :=
  letI := τ.postPairOk
  bmc_safe_kIndBase_of_linked_cert τ.abi cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
    aigBs hintsBs workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Arch-parametric `NV-1` safe counter run (`20#64` at `k = 2`). -/
public theorem bmc_nv_safe_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "aig_bmc" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = bmcAccept64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧
        bmcNvG.SafeUpTo 0 2)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "aig_bmc") bmcNvSafeCase.slabBytes
          (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "aig_bmc")) :=
  letI := τ.postPairOk
  bmc_nv_safe_run_of_linked_cert τ.abi cert hbound

/-- Arch-parametric `NV-1` CEX counter run (`10#64` at `k = 3`). -/
public theorem bmc_nv_cex_run_of_target (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hbound : cert.bound "aig_bmc" ≤ τ.abi.maxStack) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = bmcSat64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧
        ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64])
          (cert.bound "aig_bmc") bmcNvCexCase.slabBytes
          (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ()))
        (τ.abi.T.mach.labelAddr cert.host "aig_bmc")) :=
  letI := τ.postPairOk
  bmc_nv_cex_run_of_linked_cert τ.abi cert hbound

end LeanQbe.T.Examples.Cec.Bmc.Build.CertCommon
