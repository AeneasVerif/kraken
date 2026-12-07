/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Seq.AigerBmc
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0StepRules

/-!
# Closed Linked AIGER 1.9 `k`-Step BMC + CEC + Bitblast + Kissat Composition (`Bmc/Link.lean`)

Links `aigBmcModule` (`24` fns, sole extern `cec_check_bytes`) onto the closed
`cecPlanLinkedMod` (`556` fns) via `ModuleOk.link` with zero re-proving of function WPs and zero
new SAT proofs:
- `aigBmcLinkedMod`: closed `580`-fn `Module` (`externs := []`, `exits := []`).
- `aigBmcLinked_moduleOk`: closed `ModuleOk aigBmcLinkedEnv aigBmcLinkedMod`.
- `aig_bmc_linked_sound`: `20 ⇒ SafeUpTo prop k`, `10 ⇒ ∃ t ≤ k, BadReachableAt prop t`.
- `aig_bmc_safe_kIndBase`: the `20` verdict as the `k`-induction base condition `KIndBase`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Link

open LeanQbe.T
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Full (cecCheckBytesFn)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

/-! ## 1. Closed `580`-Fn Linked Module & Environment -/

/-- Closed `580`-fn plan-inlined CEC + Bitblast + Kissat + AIGER 1.9 BMC `Module`. -/
@[expose] public def aigBmcLinkedMod : Module :=
  cecPlanLinkedMod.link aigBmcModule

/-- Closed linked environment for `aigBmcLinkedMod`. -/
@[expose] public def aigBmcLinkedEnv : Env :=
  Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv aigBmcModule aigBmcEnv

/-- `aigBmcLinkedMod` contains exactly `580` functions (`556` base + `24` BMC). -/
public theorem aigBmcLinkedMod_fns_length : aigBmcLinkedMod.fns.length = 580 := by
  have hInlLen : (kissatModule.inlinePlan fullPlan).fns.length = kissatModule.fns.length := by
    have hs := congrArg List.length (Module.inlinePlan_sigs kissatModule fullPlan)
    simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil,
      List.length_map] at hs
    exact hs
  have hK : kissatModule.fns.length = 454 := by t_kernel_rfl
  have hB : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.length = 63 := rfl
  have hC : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.length = 39 := rfl
  have hF : aigBmcModule.fns.length = 24 := rfl
  simp only [aigBmcLinkedMod, cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf,
    Module.link, List.length_append, hInlLen, hK, hB, hC, hF]

/-- `aigBmcLinkedMod` is closed (`externs = []`). -/
public theorem aigBmcLinkedMod_noExterns : aigBmcLinkedMod.externs = [] := rfl

/-- `aigBmcLinkedMod` has no exit calls (`exits = []`). -/
public theorem aigBmcLinkedMod_noExits : aigBmcLinkedMod.exits = [] := rfl

/-! ## 2. Name Disjointness & Extern Refinement -/

private theorem ofTable_elim_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨_, hs⟩ | ⟨hne, _⟩
      · exact hs
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · have hne : a.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      rcases h with ⟨hnm, _⟩ | ⟨_, htail⟩
      · exact absurd hnm.1 hne
      · exact ih hmem hnd.2 htail

private theorem bmc_planLinked_disjoint_bool :
    (aigBmcModule.fns.map Fn.name).all
      (fun s => !cecPlanLinkedMod.names.elem s) = true := by
  t_kernel_rfl

private theorem bmc_planLinked_disjoint :
    ∀ s ∈ aigBmcModule.fns.map Fn.name, s ∉ cecPlanLinkedMod.names := by
  intro s hs hmem
  have hall := List.all_eq_true.mp bmc_planLinked_disjoint_bool s hs
  have hel : cecPlanLinkedMod.names.elem s = true := List.elem_eq_true_of_mem hmem
  rw [hel] at hall
  cases hall

private theorem bmc_extern_sub :
    ∀ s ∈ aigBmcModule.externs.map Extern.sig, s ∈ cecPlanLinkedMod.sigs := by
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  have hmem := cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
  change cecCheckBytesFn.sig ∈ cecPlanLinkedMod.sigs
  exact List.mem_append_left _ (List.mem_map_of_mem hmem)

private theorem bmc_extern_ref :
    ∀ e ∈ aigBmcModule.externs, ∀ xs m Q X,
      aigBmcEnv e.name e.as e.rs xs m Q X →
      cecPlanLinkedEnv e.name e.as e.rs xs m Q X := by
  intro e he xs m Q X h
  rcases List.mem_singleton.mp he with rfl
  change aigBmcEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at h
  change cecPlanLinkedEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X
  let row : SpecEntry :=
    ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩
  have heff := ofTable_elim_nodup (e := row)
    (List.mem_of_getElem? (i := 24) (by rfl)) aigBmcSpecs_nodup h
  dsimp only [row, SpecEntry.eff] at heff
  have hspec : cecCheckBytesSpec xs m Q X := heff
  exact cecLinkedEnvOf_cecCheckBytesSpec (kissatModule.inlinePlan fullPlan) hspec

/-! ## 3. Closed `ModuleOk` & Top-Level `Func.wp` Soundness -/

/-- Closed `ModuleOk` certificate for `aigBmcLinkedMod` (`580` fns, `0` externs, `0` exits). -/
public theorem aigBmcLinked_moduleOk : ModuleOk aigBmcLinkedEnv aigBmcLinkedMod :=
  ModuleOk.link cecPlanLinked_moduleOk aigBmc_moduleOk rfl rfl
    bmc_planLinked_disjoint bmc_extern_sub bmc_extern_ref

/-- `aigBmcFn` lies in `aigBmcLinkedMod.fns`. -/
public theorem aigBmcLinkedMod_fn_mem : aigBmcFn ∈ aigBmcLinkedMod.fns :=
  List.mem_append_right _ aigBmcFn_mem

/-- Every function of `aigBmcLinkedMod` is well-formed (`Fn.Wf`). -/
public theorem aigBmcLinkedMod_wf : ∀ f ∈ aigBmcLinkedMod.fns, Fn.Wf f :=
  fun _ hf => aigBmcLinked_moduleOk.wf_mem hf

/-- Closed top-level WP soundness for `aig_bmc` under
`Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv` (`0` externs, `0` exits, `XPost := False`):
returns `20 | 10 | 0`, preserves descriptor/AIGER/hints memory, `20#64 ⇒ SafeUpTo prop k`,
`10#64 ⇒ ∃ t ≤ k, BadReachableAt prop t`. -/
public theorem aig_bmc_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = bmcAccept64 ∨ res = bmcSat64 ∨ res = bmcReject64) ∧
          (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            g.SafeUpTo d.prop.toNat d.k.toNat) ∧
          (res = bmcSat64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (fun _ _ _ _ => False) := by
  have hMod := aigBmcLinked_moduleOk.ofModule
  have hmem := aigBmcLinkedMod_fn_mem
  have hsig : aigBmcFn.sig ∈ aigBmcLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hTop : aigBmcEnv "aig_bmc" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = bmcAccept64 ∨ res = bmcSat64 ∨ res = bmcReject64) ∧
          (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            g.SafeUpTo d.prop.toNat d.k.toNat) ∧
          (res = bmcSat64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (fun _ _ _ _ => False) := by
    refine Env.ofTable_of_mem (List.mem_of_getElem? (i := 23) (by rfl)) aigBmcSpecs_nodup ?_
    refine ⟨d, aigBs, hintsBs, workBs, R, hDescNz, hA, hH, hC, hm, ?_⟩
    intro res workBs' m' hLen hRes hAcc hSat hm'
    refine ⟨workBs', hLen, hRes, hm', fun hEq => ?_, fun hEq => ?_⟩
    · obtain ⟨g, p, hP, hProb, hMeq⟩ := hAcc hEq
      exact ⟨g, hP, (bmcProb_equiv_iff (parseAiger19_wf hP) hProb).mp hMeq⟩
    · obtain ⟨g, p, hP, hProb, hMne⟩ := hSat hEq
      exact ⟨g, hP, bmcProb_nonequiv (parseAiger19_wf hP) hProb hMne⟩
  have hTopSig : aigBmcFn.sig ∈ aigBmcModule.fns.map Fn.sig :=
    List.mem_map_of_mem aigBmcFn_mem
  exact hMod.wp_mem hmem ⟨hsig, Env.linkUnion_inr hTopSig hTop⟩

/-- `20#64` verdict of `aig_bmc` as the `(k+1)`-step `k`-induction base condition `KIndBase` of
the safety monitor against the constant-`false` circuit (composes with `kInduction_with_inv`). -/
public theorem aig_bmc_safe_kIndBase
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) _ =>
        res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
          KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
            (d.k.toNat + 1))
      (fun _ _ _ _ => False) := by
  refine wp_mono (fun (res, ()) m' h => ?_) (fun _ _ _ _ h => h)
    (aig_bmc_body Val Cont (descPtr, hintsPtr, hintsLen, ())) m
    (aig_bmc_linked_sound descPtr hintsPtr hintsLen d aigBs hintsBs workBs R m
      hDescNz hA hH hC hm)
  obtain ⟨_, _, _, _, hAcc, _⟩ := h
  intro hEq
  obtain ⟨g, hP, hSafe⟩ := hAcc hEq
  exact ⟨g, hP, (safeUpTo_iff_kIndBase g d.prop.toNat d.k.toNat).mp hSafe⟩

end LeanQbe.T.Examples.Cec.Bmc.Link
