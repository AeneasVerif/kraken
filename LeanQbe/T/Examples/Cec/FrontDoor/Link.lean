/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
import LeanQbe.T.Examples.Cec.PlanLinkHelpers
import LeanQbe.T.FlatLemmas

/-!
# Closed Linked Front-Door + CEC + Bitblast + Kissat Composition (`Cec/FrontDoor/Link.lean`)

Links `cecFrontDoorPairModule` (`20` fns, sole extern `cec_check_bytes`) onto closed
`cecPlanLinkedMod` (`520` base fns) via `ModuleOk.link` and `FrontDoor.SharedSpine` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Link

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.PlanLinkHelpers
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine

@[expose] public def cecFrontDoorLinkedMod : Module :=
  cecPlanLinkedMod.link cecFrontDoorPairModule

@[expose] public def cecFrontDoorLinkedEnv : Env :=
  Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv cecFrontDoorPairModule fdPairEnv

public theorem cecFrontDoorLinkedMod_fns_length :
    cecFrontDoorLinkedMod.fns.length = 540 := by
  have hF : cecFrontDoorPairModule.fns.length = 20 := rfl
  simp only [cecFrontDoorLinkedMod, Module.link, List.length_append,
    cecPlanLinkedMod_fns_length, hF]

public theorem cecFrontDoorLinkedMod_noExterns : cecFrontDoorLinkedMod.externs = [] := rfl
public theorem cecFrontDoorLinkedMod_noExits : cecFrontDoorLinkedMod.exits = [] := rfl

private theorem fd_planLinked_disjoint_bool :
    (cecFrontDoorPairModule.fns.map Fn.name).all
      (fun s => !cecPlanLinkedMod.names.elem s) = true := by
  t_kernel_rfl

public theorem cecFrontDoorLinked_moduleOk :
    ModuleOk cecFrontDoorLinkedEnv cecFrontDoorLinkedMod :=
  cecPlanLinked_link_cecCheckBytes_ok cecFrontDoorPair_moduleOk rfl rfl
    fd_planLinked_disjoint_bool fdPairSpecs_nodup (List.mem_of_getElem? (i := 20) rfl)

public theorem cecFrontDoorLinkedEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecFrontDoorLinkedEnv f as bs xs m Q X →
      cecFrontDoorLinkedEnv f as bs xs m Q X' :=
  cecPlanLinked_link_noExit (hNoExit := rfl)

public theorem cecFrontDoorLinkedMod_wf :
    ∀ f ∈ cecFrontDoorLinkedMod.fns, Fn.Wf f :=
  fun _ hf => cecFrontDoorLinked_moduleOk.wf_mem hf

public theorem cecFrontDoorLinkedMod_fn_mem :
    cecCheckAigerPairFn ∈ cecFrontDoorLinkedMod.fns :=
  fd_linked_pairFn_mem cecFrontDoorPairModule_fns_split

/-- Closed top-level WP soundness for `cec_check_aiger_pair` under
`Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv`. -/
public theorem cec_check_aiger_pair_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs R
        (FdAcceptTrace aig0Bs aig1Bs rmapBs) (FdMiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      fdNoXPost :=
  fd_linked_wp_of_row cecFrontDoorLinked_moduleOk fdPairSpecs_nodup
    cecFrontDoorPairModule_fns_split 19 rfl
    (fd_pair_spec_strengthen descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm fd_acceptTrace_of_miterEquiv)

/-- Combinational (`L = 0`, empty RMAP) closed IR WP soundness for `cec_check_aiger_pair`. -/
public theorem cec_check_aiger_pair_comb_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fdCombPairPost descPtr hintsPtr d aig0Bs aig1Bs hintsBs R (FdCombAccept aig0Bs aig1Bs))
      fdNoXPost :=
  fd_comb_pair_wp descPtr hintsPtr hintsLen d aig0Bs aig1Bs hintsBs R m hRmZero
    (fun hRmLen => cec_check_aiger_pair_linked_sound descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R m hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm)
    fd_combAccept_of_acceptTrace

end LeanQbe.T.Examples.Cec.FrontDoor.Link
