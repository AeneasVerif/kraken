/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
public import LeanQbe.T.Examples.Bitblast.NvCdcl.FullNvCdcl

/-!
# Arch-Free `BitblastKb` Non-Vacuity Witnesses (`Bitblast.Build.Common.KbNvCommon`)

Shared dual-arch (`0` ISA imports) wrappers over `ArchClaimBundle.nv_run_of_moduleOk` and
`FullNvKb` for `T/{Amd64,Arm64}/BitblastKbNv{,Cdcl}.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.NvKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.NvCdcl

public section

/-- Arch-free `kbCert` non-vacuity runner on `nvAbsorp` (`bv1Absorp`, 188 B, `20#64`) via
`FullNvKb.bv_solve_bytes_nv_absorp_run_of_plan_cert`. -/
theorem kb_nv_absorp_run_of_cert (τ : ArchClaimTarget) {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl
      (kbPlanLinkedMod kissatUnsatPkg) [] [] 0 maxB)
    (hleg : LegalSigAll τ.abi.lt (kbPlanLinkedMod kissatUnsatPkg).fns)
    (hbound : cert.bound "bv_solve_bytes" ≤ τ.abi.maxStack)
    (hmem : nvAbsorpSlabBytes.length ≤ τ.abi.maxMem) :
    have args :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st =>
        τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = 20#64 ∧
        ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
          BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (τ.abi.T.mach.mkState
        (τ.abi.init.initState (as := [i64, i64, i64, i64, i64])
          (cert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (τ.abi.T.mach.labelAddr cert.host "bv_solve_bytes")) :=
  letI := τ.postPairOk
  bv_solve_bytes_nv_absorp_run_of_plan_cert τ.abi kissatUnsatPkg rfl rfl cert hleg hbound hmem

/-- Arch-free `kbCert` non-vacuity runner on `nvCdcl` (`bv2XorTwice`, 184 B, `20#64` + CDCL
telemetry) routed through `ArchClaimBundle.nv_run_of_moduleOk`. -/
theorem kb_nv_cdcl_run_of_cert {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxB maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl (kbPlanLinkedMod kissatUnsatPkg) [] [] 0 maxB)
    (I : TargetInit T maxStack maxMem)
    (hleg : LegalSigAll lt (kbPlanLinkedMod kissatUnsatPkg).fns)
    (hbound : cert.bound "bv_solve_bytes" ≤ maxStack)
    (hbs : bvCdclSlabBytes.length ≤ maxMem)
    (hargs : (T.assignArgs [i64, i64, i64, i64, i64]).isSome = true) :
    Eventually (T.mach.step cert.host)
      (fun st =>
        T.mach.pc st = I.ra0 ∧
        T.mach.getGpr (T.mach.data st) I.ret0 = 20#64 ∧
        (bvCdclPostMem ⋆ T.Exit I.sp0 (cert.bound "bv_solve_bytes") ⋆ emp)
          (T.mach.mem (T.mach.data st)))
      (T.mach.mkState
        (I.initState (cert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (T.mach.labelAddr cert.host "bv_solve_bytes")) := by
  let mod : Module := kbPlanLinkedMod kissatUnsatPkg
  let Γ : Env := Env.linkUnion (kissatModule.inlinePlan fullPlan) (uSlabRunEnv kbRawMod)
    bitblastModule (uSlabRunEnv kbRawMod)
  have hmodOk : ModuleOk Γ mod := kbPlanMod_moduleOk_uSlabRunEnv full_moduleOk fullPlan
  have hmemFn : bvCdclSolveBytesFn ∈ mod.fns :=
    List.mem_append_right _ bvCdclSolveBytesFn_mem_bb
  have hsig :
      ("bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ bitblastModule.fns.map Fn.sig :=
    List.mem_map.mpr ⟨bvCdclSolveBytesFn, bvCdclSolveBytesFn_mem_bb, rfl⟩
  have hmono : ∀ args m Q X X',
      Γ bvCdclSolveBytesFn.name bvCdclSolveBytesFn.as bvCdclSolveBytesFn.rs args m Q X →
      Γ bvCdclSolveBytesFn.name bvCdclSolveBytesFn.as bvCdclSolveBytesFn.rs args m Q X' :=
    fun args m Q X X' h =>
      Env.linkUnion_noExit (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)
        (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)
        bvCdclSolveBytesFn.name bvCdclSolveBytesFn.as bvCdclSolveBytesFn.rs args m Q X X' h
  have hs : Γ bvCdclSolveBytesFn.name bvCdclSolveBytesFn.as bvCdclSolveBytesFn.rs
      bvCdclArgs (bvCdclSlabBytes.At 4096#64)
      (fun rets m' => rets = (20#64, ()) ∧ bvCdclPostMem m') (fun _ _ _ _ => False) :=
    Env.linkUnion_inr hsig bvCdcl_uSlabRunEnv_witness
  refine nv_run_of_moduleOk cert I hmodOk hleg hmemFn hmono
    bvCdclSlabBytes bvCdclArgs hbound hbs hargs hs (fun st h => ?_)
  rcases h with ⟨hpc, rets, m', ⟨rfl, hpostM⟩, hrets, _, hm⟩ | ⟨_, _, _, _, hX, _, _⟩
  · exact ⟨hpc, I.retsIn_singleton 20#64 (T.mach.data st) hrets,
      sep_mono (fun _ => sep_mono fun _ hm' => hm' ▸ hpostM) hm⟩
  · exact False.elim hX

end

end LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon
