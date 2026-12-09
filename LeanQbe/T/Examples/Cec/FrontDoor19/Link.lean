/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
import LeanQbe.T.Examples.Cec.PlanLinkHelpers
import LeanQbe.T.FlatLemmas

/-!
# Closed Linked AIGER 1.9 Front-Door + CEC + Bitblast + Kissat Composition (`FrontDoor19/Link.lean`)

Links `cecFd19PairModule` (`28` fns, sole extern `cec_check_bytes`) onto closed
`cecPlanLinkedMod` (`520` base fns) via `ModuleOk.link` and `FrontDoor.SharedSpine` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Link

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.PlanLinkHelpers
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full

@[expose] public def cecFd19LinkedMod : Module :=
  cecPlanLinkedMod.link cecFd19PairModule

@[expose] public def cecFd19LinkedEnv : Env :=
  Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv cecFd19PairModule fd19PairEnv

public theorem cecFd19LinkedMod_fns_length :
    cecFd19LinkedMod.fns.length = 548 := by
  have hF : cecFd19PairModule.fns.length = 28 := rfl
  simp only [cecFd19LinkedMod, Module.link, List.length_append,
    cecPlanLinkedMod_fns_length, hF]

public theorem cecFd19LinkedMod_noExterns : cecFd19LinkedMod.externs = [] := rfl
public theorem cecFd19LinkedMod_noExits : cecFd19LinkedMod.exits = [] := rfl

private theorem fd19_planLinked_disjoint_bool :
    (cecFd19PairModule.fns.map Fn.name).all
      (fun s => !cecPlanLinkedMod.names.elem s) = true := by
  t_kernel_rfl

public theorem cecFd19Linked_moduleOk :
    ModuleOk cecFd19LinkedEnv cecFd19LinkedMod :=
  cecPlanLinked_link_cecCheckBytes_ok cecFd19Pair_moduleOk rfl rfl
    fd19_planLinked_disjoint_bool fd19PairSpecs_nodup (List.mem_of_getElem? (i := 28) rfl)

public theorem cecFd19LinkedEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecFd19LinkedEnv f as bs xs m Q X →
      cecFd19LinkedEnv f as bs xs m Q X' :=
  cecPlanLinked_link_noExit (hNoExit := rfl)

public theorem cecFd19LinkedMod_wf :
    ∀ f ∈ cecFd19LinkedMod.fns, Fn.Wf f :=
  fun _ hf => cecFd19Linked_moduleOk.wf_mem hf

public theorem cecFd19LinkedMod_fn_mem :
    cecCheckAiger19PairFn ∈ cecFd19LinkedMod.fns :=
  fd_linked_pairFn_mem cecFd19PairModule_fns_split

/-- Closed top-level WP soundness for `cec_check_aiger19_pair` under
`Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv`. -/
public theorem cec_check_aiger19_pair_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs R
        (Fd19AcceptTrace aig0Bs aig1Bs rmapBs)
        (Fd19MiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      fdNoXPost :=
  fd_linked_wp_of_row cecFd19Linked_moduleOk fd19PairSpecs_nodup
    cecFd19PairModule_fns_split 27 rfl
    (fd_pair_spec_strengthen descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm fd19_acceptTrace_of_miterEquiv)

/-- Combinational (`L = 0`, empty RMAP) closed IR WP soundness for `cec_check_aiger19_pair`. -/
public theorem cec_check_aiger19_pair_comb_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fdCombPairPost descPtr hintsPtr d aig0Bs aig1Bs hintsBs R (Fd19CombAccept aig0Bs aig1Bs))
      fdNoXPost :=
  fd_comb_pair_wp descPtr hintsPtr hintsLen d aig0Bs aig1Bs hintsBs R m hRmZero
    (fun hRmLen => cec_check_aiger19_pair_linked_sound descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R m hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm)
    fd19_combAccept_of_acceptTrace

end LeanQbe.T.Examples.Cec.FrontDoor19.Link
