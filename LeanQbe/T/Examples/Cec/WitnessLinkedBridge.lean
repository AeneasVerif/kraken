/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Full
public import LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
import LeanQbe.T.Examples.NvBridgeKit
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free HWMCC Safety-Witness Checker Certificate Bridge (`Cec.WitnessLinkedBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0`
`Spill`/`Live` imports, `<= std3`) bridge lifting any closed `LinkedCert` for
`Cec.Witness.Src.Module.aigWitnessModule` (`23` fns, `0` externs, `0` exits) into:
1. `wit_fnSpec_of_linked_cert`: target `Defined` + `FnSpec` for `"aig_check_witness"`.
2. `wit_sound_of_linked_cert`: `BenchAbi` `Eventually` machine soundness (`10#64` ⇒ valid
   `parseAiger19`, `parseWitness19`, `WitnessHits g w t`, `g.BadReachableAt w.prop t`).
3. `wit_nv_{valid,reject}_run_of_linked_cert`: closed `TargetInit` non-vacuous execution witnesses
   for valid UNSAFE witness (`10#64` + `toggleAig19.BadReachableAt 0 1`) and 1-frame reject
   witness (`0#64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.WitnessLinkedBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.NvBridgeKit
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Witness.Src.Check
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

/-! ## 1. Separation Footprint & Module `ModuleOk` Helpers -/

/-- Contiguous separation-logic heap footprint required by `aig_check_witness`. -/
@[expose] def witFootprint (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) : Mem 64 → Prop :=
  witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
    bytesMem d.work_ptr workBs

private theorem aigWitnessSpecs_nodup : (aigWitnessSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem aigWitnessEnv_noExit :
    ∀ f as bs xs m Q X X',
      aigWitnessEnv f as bs xs m Q X → aigWitnessEnv f as bs xs m Q X' :=
  Env.ofTable_noExit (fun e he =>
    List.all_eq_true.mp (by decide : aigWitnessSpecs.all (fun x => x.noExit) = true) e he)

private theorem witEnv_spec_intro
    (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hAigLen : aigBs.length = d.aig_len.toNat)
    (hWitLen : witBs.length = d.wit_len.toNat)
    (hWorkLen : workBs.length = d.work_cap.toNat)
    (hm : (witFootprint descPtr d aigBs witBs workBs ⋆ R) m) :
    aigWitnessEnv "aig_check_witness" [i64] [i64] (descPtr, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = wcSat64 ∨ res = wcReject64) ∧
          (witFootprint descPtr d aigBs witBs workBs' ⋆ R) m' ∧
          (res = wcSat64 →
            ∃ (g : Aiger19) (w : Witness19) (t : Nat),
              parseAiger19 aigBs = some g ∧
              parseWitness19 witBs g.base.I g.base.L = some w ∧
              t + 1 ≤ w.frames.size ∧
              WitnessHits g w t ∧
              g.BadReachableAt w.prop t))
      (fun _ _ _ _ => False) := by
  refine Env.ofTable_of_mem (List.mem_of_getElem? (i := 22) (by rfl)) aigWitnessSpecs_nodup ?_
  dsimp only [SpecEntry.eff, aigCheckWitnessSpec, witFootprint] at hm ⊢
  exact ⟨d, aigBs, witBs, workBs, R, hDescNz, hAigLen, hWitLen, hWorkLen, hm,
    fun res workBs' m' hLen hRes hm' hSat => ⟨workBs', hLen, hRes, hm', hSat⟩⟩

/-! ## 2. Arch-Free `BenchAbi` Soundness Lifts -/

/-- Lift any closed `LinkedCert` for `aigWitnessModule` on host `hh` into `Defined` + `FnSpec`
for `"aig_check_witness"`. -/
theorem wit_fnSpec_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigWitnessModule [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "aig_check_witness" ∧
      A.T.FnSpec hh "aig_check_witness"
        (aigWitnessEnv "aig_check_witness" [i64] [i64])
        (cert.bound "aig_check_witness") 0 :=
  cert.fnSpec_noExit_id hh aigWitnessEnv k₀ hc hu
    (moduleOk_checkAcyclic aigWitness_moduleOk)
    (moduleOk_wf aigWitness_moduleOk)
    (moduleOk_wp aigWitness_moduleOk)
    aigWitnessModule_fn_mem
    A.legalSig_i64
    A.legalSig_i64
    (fun args m Q X X' h => aigWitnessEnv_noExit _ _ _ args m Q X X' h)

/-- General machine soundness for `aig_check_witness` over `BenchAbi`: returns `10 | 0`,
preserves the descriptor/AIGER/witness footprint alongside the mutable work arena, and proves
`10#64 → ∃ g w t, parseAiger19 ... ∧ parseWitness19 ... ∧ WitnessHits ∧ BadReachableAt`. -/
theorem wit_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigWitnessModule [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hAigLen : aigBs.length = d.aig_len.toNat)
    (hWitLen : witBs.length = d.wit_len.toNat)
    (hWorkLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      witFootprint descPtr d aigBs witBs workBs ⋆
      A.entryFrame s ra (cert.bound "aig_check_witness") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = wcSat64 ∨ A.retGpr (A.T.mach.data st) = wcReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            witFootprint descPtr d aigBs witBs workBs' ⋆
            A.exitFrame s (cert.bound "aig_check_witness") ⋆ R)) ∧
        (A.retGpr (A.T.mach.data st) = wcSat64 →
          ∃ (g : Aiger19) (w : Witness19) (t : Nat),
            parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧
            WitnessHits g w t ∧
            g.BadReachableAt w.prop t))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "aig_check_witness")) := by
  have hfn := (wit_fnSpec_of_linked_cert A cert hh k₀ hc hu).2
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hmEmp : (witFootprint descPtr d aigBs witBs workBs ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hspec := witEnv_spec_intro descPtr d aigBs witBs workBs emp m
    hDescNz hAigLen hWitLen hWorkLen hmEmp
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_1 harg0) hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨workBs', hwLen, hres, hm', hsat⟩, hmSt⟩
  rw [sep_emp] at hm'
  exact ⟨hpc, hcs, hsp', hres,
    ⟨workBs', hwLen, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmSt⟩, hsat⟩

/-! ## 3. Closed Machine-Code Non-Vacuity Witnesses (`valid` / `reject`) -/

private theorem nvWitCase_run_witness (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigWitnessModule [] [] 0 maxB)
    (hb : cert.bound "aig_check_witness" ≤ A.maxStack)
    (c : WcNvCase) (retVal : BitVec 64)
    (hrunEq : (runCall (as := [i64]) (bs := [i64]) nvWitnessTbl 200000
      "aig_check_witness" (wcNvDescPtr, ()) c.slab).map Prod.fst = some (retVal, ())) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState
        (A.init.initState (as := [i64]) (cert.bound "aig_check_witness")
          c.slabBytes (wcNvDescPtr, ()))
        (A.T.mach.labelAddr cert.host "aig_check_witness")) :=
  nvLinkedCert_run_ret64 A aigWitness_moduleOk nvWitnessTbl_in_mod cert
    aigWitnessModule_fn_mem rfl rfl rfl A.legalSig_i64
    (fun xs m Q X X' h => aigWitnessEnv_noExit _ _ _ xs m Q X X' h)
    (A.assignArgs_i64 1 (by decide)) hb c.slabBytes
    (by rw [c.slabBytes_len]; exact Nat.le_trans (by decide) A.maxMem_ge)
    (wcNvDescPtr, ()) c.mem c.slab rfl c.slab_rel 200000 retVal hrunEq

/-- Closed machine execution non-vacuity witness: 1-latch toggle valid witness (`ret = 10#64`)
paired with `aig_witness_nv0_toggle_hits`. -/
theorem wit_nv_valid_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigWitnessModule [] [] 0 maxB)
    (hb : cert.bound "aig_check_witness" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = wcSat64 ∧
        parseAiger19 toggleAigBs = some toggleAig19 ∧
        parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
          some toggleWitValid ∧
        WitnessHits toggleAig19 toggleWitValid 1 ∧
        toggleAig19.BadReachableAt 0 1)
      (A.T.mach.mkState
        (A.init.initState (as := [i64]) (cert.bound "aig_check_witness")
          toggleValidNvCase.slabBytes (wcNvDescPtr, ()))
        (A.T.mach.labelAddr cert.host "aig_check_witness")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvWitCase_run_witness A cert hb toggleValidNvCase wcSat64 toggleValidNvCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, aig_witness_nv0_toggle_hits⟩

/-- Closed machine execution non-vacuity witness: 1-latch toggle 1-frame reject (`ret = 0#64`). -/
theorem wit_nv_reject_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigWitnessModule [] [] 0 maxB)
    (hb : cert.bound "aig_check_witness" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = wcReject64)
      (A.T.mach.mkState
        (A.init.initState (as := [i64]) (cert.bound "aig_check_witness")
          toggleRejectNvCase.slabBytes (wcNvDescPtr, ()))
        (A.T.mach.labelAddr cert.host "aig_check_witness")) :=
  nvWitCase_run_witness A cert hb toggleRejectNvCase wcReject64 toggleRejectNvCase_run

end LeanQbe.T.Examples.Cec.WitnessLinkedBridge
