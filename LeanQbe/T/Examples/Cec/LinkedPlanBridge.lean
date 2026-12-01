/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Proofs.FullNv
import LeanQbe.T.Examples.Cec.NvSlabWp

/-!
# Arch-Free Plan-Linked Certificate Bridge for CEC v2 (`Cec.LinkedPlanBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports) bridge lifting any
zero-recompilation `LinkedCert` for `Cec.KissatLink.cecPlanLinkedMod` (`519` fns, `0` externs,
`0` exits, `0` `ModuleOk` hypotheses!) into:
1. Arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` (`cecCheckBytesSpec`), via
   `cec_check_bytes_fnSpec_of_plan_cert_gen`, `cec_check_bytes_fnSpec_of_plan_cert`
   (`ArchKissatAbi`), and `cec_check_bytes_fnSpec_of_bench_cert` (`BenchAbi`).
2. Arbitrary-host `Eventually` soundness (`cec_check_bytes_sound_of_plan_cert`,
   `cec_check_bytes_accept_sound_of_plan_cert`, `cec_check_bytes_cex_sound_of_plan_cert`):
   `retGpr = 20#64 → MiterEquiv`, `retGpr = 10#64 → MiterNonEquiv`, callee-saved/SP/frame
   preservation for arbitrary untrusted `hintsBs`.
3. Kernel-verified concrete machine-code non-vacuity (`cec_check_bytes_nv_accept_of_host`,
   `cec_check_bytes_nv_cex_of_host`, `cec_check_bytes_nv_accept_run_of_plan_cert`,
   `cec_check_bytes_nv_cex_run_of_plan_cert`) on `nvMem` (`ret = 20#64`) and `nvCexMem`
   (`ret = 10#64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.LinkedPlanBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.NvSlabWp
open Kraken

/-! ## 1. `ModuleOk` Projections & Arbitrary-Host `FnSpec` -/

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem moduleOk_wp {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).2.2

private theorem cec_check_bytes_rawFnSpec_gen {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll lt cecPlanLinkedMod.fns)
    (hh : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh) :
    T.Defined hh "cec_check_bytes" ∧
      T.FnSpec hh "cec_check_bytes"
        (cecPlanLinkedEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64])
        (cert.bound "cec_check_bytes") 0 :=
  cert.fnSpec_noExit_of_legalSigAll hh cecPlanLinkedEnv k₀ hc hu
    (moduleOk_checkAcyclic cecPlanLinked_moduleOk)
    (moduleOk_wf cecPlanLinked_moduleOk)
    hleg
    (moduleOk_wp cecPlanLinked_moduleOk)
    (cecCheckBytesFn_mem_linked _)
    (fun _ _ _ _ _ h => cecLinkedEnvOf_noExit _ _ _ _ _ _ _ _ _ h)

/-- Target-generic arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` (`cecCheckBytesSpec`)
discharging `cecPlanLinked_moduleOk` with `0` `ModuleOk` hypotheses. -/
theorem cec_check_bytes_fnSpec_of_plan_cert_gen {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll lt cecPlanLinkedMod.fns)
    (hh : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh) :
    T.Defined hh "cec_check_bytes" ∧
      T.FnSpec hh "cec_check_bytes" cecCheckBytesSpec (cert.bound "cec_check_bytes") 0 :=
  have hraw := cec_check_bytes_rawFnSpec_gen cert hleg hh k₀ hc hu
  ⟨hraw.1, Target.FnSpec.of_spec T hraw.2
    (fun _ _ _ _ hs => cecLinkedEnvOf_cecCheckBytesSpec _ hs)⟩

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` over `ArchKissatAbi`. -/
theorem cec_check_bytes_fnSpec_of_plan_cert (A : ArchKissatAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "cec_check_bytes" ∧
      A.T.FnSpec hh "cec_check_bytes" cecCheckBytesSpec (cert.bound "cec_check_bytes") 0 :=
  cec_check_bytes_fnSpec_of_plan_cert_gen cert hleg hh k₀ hc hu

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` over `BenchAbi`. -/
theorem cec_check_bytes_fnSpec_of_bench_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "cec_check_bytes" ∧
      A.T.FnSpec hh "cec_check_bytes" cecCheckBytesSpec (cert.bound "cec_check_bytes") 0 :=
  cec_check_bytes_fnSpec_of_plan_cert_gen cert hleg hh k₀ hc hu

/-! ## 2. Arbitrary-Host `Eventually` Accept & Counterexample Soundness (`BenchAbi`) -/

/-- Arbitrary-host `BenchAbi` `Eventually` soundness for `"cec_check_bytes"` covering both
`retGpr = 20#64 → MiterEquiv` and `retGpr = 10#64 → MiterNonEquiv`, return-code domain
`{20#64, 10#64, 0#64}`, callee-saved/SP restoration, and disjoint 3-buffer frame preservation. -/
theorem cec_check_bytes_sound_of_plan_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = workPtr) (ha5 : A.argAt 5 s = workCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 ∨
            A.retGpr (A.T.mach.data st) = cecSat64 ∨
            A.retGpr (A.T.mach.data st) = cecReject64) ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (A.retGpr (A.T.mach.data st) = cecSat64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (cert.bound "cec_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes")) := by
  have hfn := (cec_check_bytes_fnSpec_of_bench_cert A cert hleg hh k₀ hc hu).2
  have hspec :
      cecCheckBytesSpec (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m
        (fun (res, ()) m' =>
          ∃ workBs' : List UInt8,
            workBs'.length = workCap.toNat ∧
            (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
            (res = cecAccept64 →
              ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
            (res = cecSat64 →
              ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
            (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
              bytesMem workPtr workBs' ⋆ Rm) m')
        (fun _ _ _ _ => False) :=
    ⟨probBs, hintsBs, workBs, Rm, hplen, hhlen, hwlen, hm,
      fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_6 ha0 ha1 ha2 ha3 ha4 ha5) hsp hmem)
  rintro st ⟨hpc, hcs, hspR, m', ⟨workBs', hwl, hdom, h20, h10, hbm'⟩, hmem'⟩
  exact ⟨hpc, hcs, hspR, workBs', m', hwl, hdom, h20, h10, hbm', hmem'⟩

/-- Arbitrary-host `BenchAbi` `Eventually` accept-soundness (`retGpr = 20#64 → MiterEquiv`)
with callee-saved/SP/frame preservation. -/
theorem cec_check_bytes_accept_sound_of_plan_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = workPtr) (ha5 : A.argAt 5 s = workCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = cecAccept64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (cert.bound "cec_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes")) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hspR, workBs', m', hwl, _, h20, _, hbm', hm'⟩ =>
      ⟨hpc, hcs, hspR, h20, workBs', m', hwl, hbm', hm'⟩)
    (cec_check_bytes_sound_of_plan_cert A cert hleg hh k₀ hc hu
      probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
      hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem)

/-- Arbitrary-host `BenchAbi` `Eventually` counterexample-soundness projection
(`retGpr = 10#64 → MiterNonEquiv`) with callee-saved/SP/frame preservation. -/
theorem cec_check_bytes_cex_sound_of_plan_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = workPtr) (ha5 : A.argAt 5 s = workCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = cecSat64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (cert.bound "cec_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes")) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hspR, workBs', m', hwl, _, _, h10, hbm', hm'⟩ =>
      ⟨hpc, hcs, hspR, h10, workBs', m', hwl, hbm', hm'⟩)
    (cec_check_bytes_sound_of_plan_cert A cert hleg hh k₀ hc hu
      probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
      hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem)

/-! ## 3. Concrete Machine-Code Non-Vacuity Witnesses (Arbitrary-Host & Closed `A.init`) -/

private theorem cec_check_bytes_nvFnSpec_gen {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll lt cecPlanLinkedMod.fns)
    (hh : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh) :
    T.FnSpec hh "cec_check_bytes"
      (nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64])
      (cert.bound "cec_check_bytes") 0 :=
  (cert.fnSpec_noExit_of_legalSigAll hh nvPlanEnv k₀ hc hu
    (moduleOk_checkAcyclic cecPlanLinked_moduleOk)
    (moduleOk_wf cecPlanLinked_moduleOk)
    hleg nvPlanEnv_wp (cecCheckBytesFn_mem_linked _) nvPlanEnv_noExit).2

/-- Arbitrary-host concrete accepting (`retGpr = 20#64`) machine-code non-vacuity witness on
`nvMem` (`nvProbBs`, empty hints, `640` B workspace). -/
theorem cec_check_bytes_nv_accept_of_host (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (ha0 : A.argAt 0 s = nvProbPtr) (ha1 : A.argAt 1 s = nvProbLen)
    (ha2 : A.argAt 2 s = nvHintsPtr) (ha3 : A.argAt 3 s = nvHintsLen)
    (ha4 : A.argAt 4 s = nvWorkPtr) (ha5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq nvMem ⋆ A.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = cecAccept64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes")) := by
  have hfn := cec_check_bytes_nvFnSpec_gen cert hleg hh k₀ hc hu
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn nvPlanEnv_accept_witness s ra R
      (A.argsIn_6 ha0 ha1 ha2 ha3 ha4 ha5) hsp hmem)
  rintro st ⟨hpc, hcs, hspR, _, hret, _⟩
  exact ⟨hpc, hcs, hspR, congrArg Prod.fst hret, cec_nv_parse_equiv⟩

/-- Arbitrary-host concrete counterexample (`retGpr = 10#64`) machine-code non-vacuity witness on
`nvCexMem` (`nvBadProbBs`, `nvCexHintsBs`, `640` B workspace). -/
theorem cec_check_bytes_nv_cex_of_host (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (ha0 : A.argAt 0 s = nvProbPtr) (ha1 : A.argAt 1 s = nvProbLen)
    (ha2 : A.argAt 2 s = nvHintsPtr) (ha3 : A.argAt 3 s = nvCexHintsLen)
    (ha4 : A.argAt 4 s = nvWorkPtr) (ha5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq nvCexMem ⋆ A.entryFrame s ra (cert.bound "cec_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = cecSat64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes")) := by
  have hfn := cec_check_bytes_nvFnSpec_gen cert hleg hh k₀ hc hu
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn nvPlanEnv_cex_witness s ra R
      (A.argsIn_6 ha0 ha1 ha2 ha3 ha4 ha5) hsp hmem)
  rintro st ⟨hpc, hcs, hspR, _, hret, _⟩
  exact ⟨hpc, hcs, hspR, congrArg Prod.fst hret, cec_nv_parse_nonequiv⟩

/-- Closed `A.init` machine execution non-vacuity witness returning `20#64` for `nvProbBs` on
`cert.host` (requiring only `cert.bound "cec_check_bytes" ≤ A.maxStack`). -/
theorem cec_check_bytes_nv_accept_run_of_plan_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hb : cert.bound "cec_check_bytes" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = cecAccept64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64, i64]) (cert.bound "cec_check_bytes")
          nvSlabBytes (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()))
        (A.T.mach.labelAddr cert.host "cec_check_bytes")) := by
  have hfn :=
    cec_check_bytes_nvFnSpec_gen cert hleg cert.host 0 cert.code_infix_host cert.labelsUnique
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
  have hlen : nvSlabBytes.length ≤ A.maxMem := by
    have hl : nvSlabBytes.length = 668 := by
      rw [nvSlabBytes, List.length_append, nvWorkBs, List.length_replicate]; rfl
    have hge := A.maxMem_ge
    omega
  have hargs : (A.T.toIsa.assignArgs [i64, i64, i64, i64, i64, i64]).isSome = true :=
    A.assignArgs_i64 6 (by decide)
  have hmem := A.init.mem_entry (cert.bound "cec_check_bytes") nvSlabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "cec_check_bytes") nvSlabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args nvMem (fun rets _ => rets = (cecAccept64, ())) (fun _ _ _ _ => False)
      nvPlanEnv_accept_witness
      (A.init.initState (cert.bound "cec_check_bytes") nvSlabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, rets, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, cec_nv_parse_equiv⟩
  · exact hx.elim

/-- Closed `A.init` machine execution non-vacuity witness returning `10#64` for `nvBadProbBs` +
`nvCexHintsBs` on `cert.host` (requiring only `cert.bound "cec_check_bytes" ≤ A.maxStack`). -/
theorem cec_check_bytes_nv_cex_run_of_plan_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hb : cert.bound "cec_check_bytes" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = cecSat64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64, i64]) (cert.bound "cec_check_bytes")
          nvCexSlabBytes
          (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()))
        (A.T.mach.labelAddr cert.host "cec_check_bytes")) := by
  have hfn :=
    cec_check_bytes_nvFnSpec_gen cert hleg cert.host 0 cert.code_infix_host cert.labelsUnique
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
  have hlen : nvCexSlabBytes.length ≤ A.maxMem := by
    have hl : nvCexSlabBytes.length = 692 := by
      rw [nvCexSlabBytes, List.length_append, List.length_append, nvWorkBs, List.length_replicate]
      rfl
    have hge := A.maxMem_ge
    omega
  have hargs : (A.T.toIsa.assignArgs [i64, i64, i64, i64, i64, i64]).isSome = true :=
    A.assignArgs_i64 6 (by decide)
  have hmem := A.init.mem_entry (cert.bound "cec_check_bytes") nvCexSlabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "cec_check_bytes") nvCexSlabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args nvCexMem (fun rets _ => rets = (cecSat64, ())) (fun _ _ _ _ => False)
      nvPlanEnv_cex_witness
      (A.init.initState (cert.bound "cec_check_bytes") nvCexSlabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, rets, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, cec_nv_parse_nonequiv⟩
  · exact hx.elim

end LeanQbe.T.Examples.Cec.LinkedPlanBridge
