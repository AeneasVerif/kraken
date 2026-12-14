/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
public import LeanQbe.T.InlinePlanLemmas
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
import LeanQbe.T.InlineLemmas
import LeanQbe.T.AbiLemmas

/-!
# Plan-Inlined Cross-Module Fidelity Bridge (`Bitblast.FidelityPlanBridge`)

Generalizes `Bitblast.FidelityBridgeLemmas` from `P.mod.fns` / `P.mod.optInlinePolicy` to
arbitrary plan-inlined `(P.mod.inlinePlan plan).fns ++ bitblastModule.fns`, matching the zero-recomp
linked cert `(Full.fullCert.append coreLC).append kEntryLC` over `Kissat.Build.Inl.Full.fullPlan`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.FidelityPlanBridge

open Std Std.Internal.Sat Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Kissat.Spec
open Kraken

/-- Plan-inlined linked module `(P.mod.inlinePlan plan).fns ++ bitblastModule.fns`. -/
@[expose] def bitblastPlanLinkedModOfPkg (P : KissatUnsatPkg) (plan : InlPlan) : Module :=
  { fns := (P.mod.inlinePlan plan).fns ++ bitblastModule.fns, externs := [], exits := [] }

theorem bvSolveBytesFn_mem_planLinked (P : KissatUnsatPkg) (plan : InlPlan) :
    bvSolveBytesFn ∈ (bitblastPlanLinkedModOfPkg P plan).fns :=
  List.mem_append_right _ (by
    change bvSolveBytesFn ∈ bitblastModule.fns
    simp [bitblastModule, bitblastFns, Driver.fns, Driver.driver_fns,
      bvSolveBytesFn, Driver.bv_solve_bytes])

private theorem bitblastPlanLinkedEnv_moduleOk_priv (P : KissatUnsatPkg) (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name) :
    ModuleOk (bitblastLinkedEnvOfPkg P) (bitblastPlanLinkedModOfPkg P plan) := by
  refine moduleOk_link_bitblast P (P.mod.inlinePlan plan) hEntry
    (by simp [Module.inlinePlan, hExt]) (by simp [Module.inlinePlan, hEx]) ?_
    (Module.inlinePlan_ok plan P.moduleOk) hDisj
  have hs := Module.inlinePlan_sigs P.mod plan
  simp only [Module.sigs, Module.inlinePlan, hExt, List.map_nil, List.append_nil] at hs
  exact hs

/-- Soundness of the plan-inlined combined module in `bitblastLinkedEnvOfPkg P`. -/
theorem bitblastPlanLinkedEnv_moduleOk (P : KissatUnsatPkg) (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name) :
    ModuleOk (bitblastLinkedEnvOfPkg P) (bitblastPlanLinkedModOfPkg P plan) :=
  bitblastPlanLinkedEnv_moduleOk_priv P plan hEntry hExt hEx hDisj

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

private theorem bv_solve_bytes_rawFnSpec_of_plan_cert
    (A : ArchKissatAbi) [PostPairOk A.T] (P : KissatUnsatPkg)
    (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name)
    {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (bitblastPlanLinkedModOfPkg P plan) [] [] 0 maxB)
    (hleg : LegalSigAll A.lt (bitblastPlanLinkedModOfPkg P plan).fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "bv_solve_bytes" ∧
      A.T.FnSpec hh "bv_solve_bytes"
        (bitblastLinkedEnvOfPkg P "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (cert.bound "bv_solve_bytes") 0 := by
  have hM := bitblastPlanLinkedEnv_moduleOk_priv P plan hEntry hExt hEx hDisj
  exact cert.fnSpec_noExit_of_legalSigAll hh (bitblastLinkedEnvOfPkg P) k₀ hc hu
    (moduleOk_checkAcyclic hM) (moduleOk_wf hM) hleg (moduleOk_wp hM)
    (bvSolveBytesFn_mem_planLinked P plan)
    (fun _ _ _ _ _ h => bitblastLinkedEnv_noExit P _ _ _ _ _ _ _ _ h)

/-- Arbitrary-host `Defined` + `FnSpec` for `"bv_solve_bytes"` from a plan-linked `LinkedCert`. -/
theorem bv_solve_bytes_fnSpec_of_plan_cert (A : ArchKissatAbi) [PostPairOk A.T] (P : KissatUnsatPkg)
    (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name)
    {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (bitblastPlanLinkedModOfPkg P plan) [] [] 0 maxB)
    (hleg : LegalSigAll A.lt (bitblastPlanLinkedModOfPkg P plan).fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "bv_solve_bytes" ∧
      A.T.FnSpec hh "bv_solve_bytes" bvSolveBytesSpec (cert.bound "bv_solve_bytes") 0 :=
  have hraw := bv_solve_bytes_rawFnSpec_of_plan_cert A P plan hEntry hExt hEx hDisj
    cert hleg hh k₀ hc hu
  ⟨hraw.1, Target.FnSpec.of_spec A.T hraw.2
    (fun _ _ _ _ hs => bitblastLinked_bvSolveBytesSpec P hs)⟩

/-- Arbitrary-host UNSAT soundness for `"bv_solve_bytes"` from a plan-linked `LinkedCert`. -/
theorem bv_solve_bytes_unsat_of_plan_cert (A : ArchKissatAbi) [PostPairOk A.T] (P : KissatUnsatPkg)
    (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name)
    {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (bitblastPlanLinkedModOfPkg P plan) [] [] 0 maxB)
    (hleg : LegalSigAll A.lt (bitblastPlanLinkedModOfPkg P plan).fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hargs : A.args5Ok s progPtr progLen workPtr workCap fuel)
    (hsp : A.stackPre s ra)
    (hmem : (Eq m ⋆ A.entryFrame s ra (cert.bound "bv_solve_bytes") ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (A.retGpr (A.T.mach.data st) = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            A.retGpr (A.T.mach.data st) = 20#64) ∧
          (Eq m' ⋆ A.exitFrame s (cert.bound "bv_solve_bytes") ⋆ R)
            (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes")) :=
  have hraw := bv_solve_bytes_rawFnSpec_of_plan_cert A P plan hEntry hExt hEx hDisj
    cert hleg hh k₀ hc hu
  bv_solve_bytes_unsat_of_fnspec A P hh hraw.2 progPtr progLen workPtr workCap fuel
    progBytes m Rm R s ra hplen hm hargs hsp hmem

/-- Closed `A.init` machine execution non-vacuity witness returning `20#64` for `nvProgBytes`. -/
theorem bv_solve_bytes_nv_run_of_plan_cert (A : ArchKissatAbi) [PostPairOk A.T] (P : KissatUnsatPkg)
    (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name)
    {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (bitblastPlanLinkedModOfPkg P plan) [] [] 0 maxB)
    (hleg : LegalSigAll A.lt (bitblastPlanLinkedModOfPkg P plan).fns)
    (hmaxB : maxB ≤ A.maxStack := by omega) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64]) (cert.bound "bv_solve_bytes")
          nvSlabBytes (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ()))
        (A.T.mach.labelAddr cert.host "bv_solve_bytes")) := by
  have hfn := bv_solve_bytes_fnSpec_of_plan_cert A P plan hEntry hExt hEx hDisj cert hleg
    cert.host 0 cert.code_infix_host cert.labelsUnique
  have ⟨locs, hlocs, _⟩ := A.argsIn_of_args5 (A.init_args5 0 [] 0#64 0#64 0#64 0#64 0#64)
  have hassign : (A.T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨locs, hlocs⟩
  refine cert.run_fnSpec A.init hfn.2 nvSlabBytes
    (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())
    (Nat.le_trans nvSlabBytes_le_8192 A.maxMem_ge) hassign
    (nvSlab_bvSolveBytesSpec
      (fun rs _ => rs = (20#64, ()) ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (fun _ _ _ _ => False)
      fun _ _ hu => ⟨rfl, hu⟩)
    ?_ hmaxB
  rintro st (⟨hpc, _, _, ⟨rfl, hu⟩, hrets, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, hu⟩
  · exact hx.elim

end LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
