/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
import LeanQbe.T.Examples.NvBridgeKit
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free Plan-Linked Tier-1 Kitten Witness Bridge (`Cec.KittenPlanBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) bridge
lifting any zero-recompilation `LinkedCert` for `Cec.KissatLink.cecPlanLinkedMod` (`556` fns, `0`
externs, `0` exits, `0` `ModuleOk` hypotheses) into an unconditional closed machine-code Tier-1
Kitten run `cec_check_bytes_nv_kitten_run_of_plan_cert` on `nvKSlabBytes` (`532,524` B = `520 KiB`
workspace + `nvKProbBs` 2-PI / 2-gate equivalent miter):
- Kernel-reduced (`t_kernel_rfl`) via `NvKit.InterpPin.runCall` over `inlKittenOnlyTbl` (using the
  `5` pre-reified `Kissat.Build.Inl.{Dimacs,Parse,Internal,Tiers,Kitten}` segments and explicitly
  omitting `kissat_solve_bytes` and `cec_cone_refute_kissat`).
- Delivers `retGpr = 20#64`, `MiterEquiv p.toMiter`, and post-state `nvKittenEvidence m'` inside
  the machine's returned heap (`Eq m' ⋆ A.initExitFrame ...`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.KittenPlanBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.NvBridgeKit
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.KissatLink

private noncomputable def inlKittenOnlyTbl : List TFlatFn :=
  reifyFns
    (cecCoreModule.fns.filter (fun fn => fn.name != "cec_cone_refute_kissat") ++
     bbCoreFns.filter (fun fn => fn.name ∈ cecKittenKeepNames)) ++
  (Inl.Dimacs.inl.flatFns ++ Inl.Parse.inl.flatFns ++ Inl.Internal.inl.flatFns ++
    Inl.Tiers.inl.flatFns ++ Inl.Kitten.inl.flatFns).filter
    (fun fn => fn.name ∈ cecKittenKeepNames)

private theorem fn_mem_allFns_of_seg : ∀ (segs : List InlSeg) {seg : InlSeg} {fn : Fn},
    seg ∈ segs → fn ∈ seg.fns → fn ∈ InlSeg.allFns segs
  | [], _, _, hseg, _ => nomatch hseg
  | s :: rest, seg, fn, hseg, hfn => by
    dsimp only [InlSeg.allFns]
    rcases List.mem_cons.mp hseg with rfl | hrest
    · exact List.mem_append_left _ hfn
    · exact List.mem_append_right _ (fn_mem_allFns_of_seg rest hrest hfn)

private theorem seg_flat_mem_planLinked {seg : InlSeg} (hseg : seg ∈ allSegs)
    {e : TFlatFn} (he : e ∈ seg.flatFns) :
    e.toFn ∈ cecPlanLinkedMod.fns := by
  have hfn : e.toFn ∈ seg.fns := by
    rw [seg.fns_flat_eq]
    exact List.mem_map_of_mem he
  have hinl :
      e.toFn ∈ (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns := by
    rw [inlFns_eq, inlFns]
    exact fn_mem_allFns_of_seg allSegs hseg hfn
  exact List.mem_append_left _ (List.mem_append_left _ hinl)

private theorem inlKittenOnlyTbl_in_planLinked :
    ∀ e ∈ inlKittenOnlyTbl, e.toFn ∈ cecPlanLinkedMod.fns := by
  intro e he
  dsimp only [inlKittenOnlyTbl] at he
  rcases List.mem_append.mp he with hRe | hSeg
  · refine reifyFns_in cecPlanLinked_moduleOk ?_ e hRe
    intro fn hfn
    rcases List.mem_append.mp hfn with hC | hB
    · exact List.mem_append_right _ (List.mem_filter.mp hC).1
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mp hB).1)
  · have hmem := (List.mem_filter.mp hSeg).1
    rcases List.mem_append.mp hmem with h1 | hK
    · rcases List.mem_append.mp h1 with h2 | hT
      · rcases List.mem_append.mp h2 with h3 | hI
        · rcases List.mem_append.mp h3 with hD | hP
          · exact seg_flat_mem_planLinked (seg := Inl.Dimacs.inl.seg) (by simp [allSegs]) hD
          · exact seg_flat_mem_planLinked (seg := Inl.Parse.inl.seg) (by simp [allSegs]) hP
        · exact seg_flat_mem_planLinked (seg := Inl.Internal.inl.seg) (by simp [allSegs]) hI
      · exact seg_flat_mem_planLinked (seg := Inl.Tiers.inl.seg) (by simp [allSegs]) hT
    · exact seg_flat_mem_planLinked (seg := Inl.Kitten.inl.seg) (by simp [allSegs]) hK

private noncomputable def runInlSlabKitten : Option (Tup Val [i64] × SlabMem) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
  runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
    inlKittenOnlyTbl 2500 "cec_check_bytes" args nvKSlab

private noncomputable def checkInlKittenRun : Bool :=
  match runInlSlabKitten with
  | some ((r, ()), s') =>
    r == cecAccept64 &&
    s'.loadBytes (nvKWorkPtr + 224#64) 4 == some [1, 0, 0, 0] &&
    s'.loadBytes (nvKWorkPtr + 232#64) 4 == some [1, 0, 0, 0] &&
    s'.loadBytes 415232#64 8 == some [4, 0, 0, 0, 10, 0, 0, 0] &&
    s'.loadBytes 415256#64 4 == some [1, 0, 0, 0] &&
    s'.loadBytes 415276#64 4 == some [12, 0, 0, 0] &&
    s'.loadBytes 415304#64 4 == some [20, 0, 0, 0]
  | none => false

private theorem checkInlKittenRun_eq : checkInlKittenRun = true := by
  t_kernel_rfl

private theorem nvKittenSlab_witness :
    slabEnv inlKittenOnlyTbl "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr,
      nvKWorkCap, ()) nvKMem
      (fun rets m' => rets = (cecAccept64, ()) ∧ nvKittenEvidence m')
      (fun _ _ _ _ => False) := by
  have hchk := checkInlKittenRun_eq
  dsimp only [checkInlKittenRun, runInlSlabKitten] at hchk
  cases hs : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      inlKittenOnlyTbl 2500 "cec_check_bytes"
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ()) nvKSlab with
  | none => rw [hs] at hchk; cases hchk
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hr, hkok⟩, hout⟩, hnvc⟩, hinc⟩, htik⟩, hsts⟩
    subst hr
    exact slabEnv_of_runCall_q nvKSlab_rel hs
      (fun rets m' => rets = (cecAccept64, ()) ∧ nvKittenEvidence m')
      (fun _ hm' => ⟨rfl, nvKittenEvidence_of_slab hm' hkok hout hnvc hinc htik hsts⟩)
      (fun _ _ _ _ => False)

/-- Closed `A.init` machine execution non-vacuity witness returning `20#64` for `nvKProbBs`
(`FullNvCec` 2-PI / 2-gate miter, `520 KiB` workspace, Tier-1 Kitten without Kissat) on
`cert.host`, proving both `MiterEquiv` and post-state `nvKittenEvidence` in machine memory. -/
theorem cec_check_bytes_nv_kitten_run_of_plan_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecPlanLinkedMod [] [] 0 maxB)
    (hleg : LegalSigAll A.lt cecPlanLinkedMod.fns)
    (hb : cert.bound "cec_check_bytes" ≤ A.maxStack)
    (hlen : nvKSlabBytes.length ≤ A.maxMem) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = cecAccept64 ∧
        (∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, nvKittenEvidence m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.initExitFrame (cert.bound "cec_check_bytes") ⋆ emp))
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64, i64]) (cert.bound "cec_check_bytes")
          nvKSlabBytes
          (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ()))
        (A.T.mach.labelAddr cert.host "cec_check_bytes")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvLinkedCert_run_post_of_legalSigAll A cecPlanLinked_moduleOk inlKittenOnlyTbl_in_planLinked
      cert hleg (cecCheckBytesFn_mem_linked _) rfl rfl rfl
      (fun xs m Q X X' h => cecLinkedEnvOf_noExit _ _ _ _ xs m Q X X' h)
      (A.assignArgs_i64 6 (by decide)) hb nvKSlabBytes hlen
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
      nvKMem rfl cecAccept64 nvKittenEvidence nvKittenSlab_witness)
  rintro st ⟨hpc, hret, m', hev, hm'⟩
  exact ⟨hpc, hret, cec_nv_kitten_parse_equiv, m', hev, hm'⟩

end LeanQbe.T.Examples.Cec.KittenPlanBridge
