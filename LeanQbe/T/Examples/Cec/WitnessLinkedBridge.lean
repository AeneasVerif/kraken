/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Full
public import LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg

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

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true :=
  LeanQbe.T.Examples.Kissat.Spec.moduleCheckAcyclic_of_moduleOk hM

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem aigWitness_wp :
    ∀ f ∈ aigWitnessModule.fns, ∀ xs m Q X,
      aigWitnessEnv f.name f.as f.rs xs m Q X → Func.wp aigWitnessEnv f.body xs m Q X :=
  fun f hf => by
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
    exact (aigWitness_moduleOk.fnsOk pre f post hsp).2.2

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
    aigWitness_wp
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

private noncomputable def nvWitPlanEnv : Env :=
  fun f as bs xs m Q X =>
    aigWitnessEnv f as bs xs m Q X ∨ slabEnv nvWitnessTbl f as bs xs m Q X

private theorem nvWitPlanEnv_wp :
    ∀ f ∈ aigWitnessModule.fns, ∀ xs m Q X,
      nvWitPlanEnv f.name f.as f.rs xs m Q X → Func.wp nvWitPlanEnv f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      (aigWitness_wp f hf xs m Q X hOrig)
  · exact slabEnv_wp_of_mem (List.nodup_append.mp aigWitness_moduleOk.nodup).1
      nvWitnessTbl_in_mod (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

private theorem nvWitPlanEnv_noExit :
    ∀ f as bs xs m Q X X',
      nvWitPlanEnv f as bs xs m Q X → nvWitPlanEnv f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (aigWitnessEnv_noExit f as bs xs m Q X X' h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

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
        (A.T.mach.labelAddr cert.host "aig_check_witness")) := by
  have hfn :=
    (cert.fnSpec_noExit_id cert.host nvWitPlanEnv 0
      cert.code_infix_host cert.labelsUnique
      (moduleOk_checkAcyclic aigWitness_moduleOk)
      (moduleOk_wf aigWitness_moduleOk)
      nvWitPlanEnv_wp
      aigWitnessModule_fn_mem
      A.legalSig_i64
      A.legalSig_i64
      (fun xs m Q X X' h => nvWitPlanEnv_noExit _ _ _ xs m Q X X' h)).2
  let args : Tup Val [i64] := (wcNvDescPtr, ())
  have hargs : (A.T.toIsa.assignArgs [i64]).isSome = true :=
    A.assignArgs_i64 1 (by decide)
  have hlen : c.slabBytes.length ≤ A.maxMem := by
    rw [c.slabBytes_len]
    exact Nat.le_trans (by decide) A.maxMem_ge
  have hwit : nvWitPlanEnv "aig_check_witness" [i64] [i64]
      args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) := by
    cases hrc : runCall (as := [i64]) (bs := [i64]) nvWitnessTbl 200000
        "aig_check_witness" args c.slab with
    | none => rw [hrc] at hrunEq; cases hrunEq
    | some p =>
      rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
      rw [hrc] at hrunEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at hrunEq
      exact Or.inr (slabEnv_of_runCall_q c.slab_rel hrc
        (fun rets _ => rets = (retVal, ())) (fun _ _ => congrArg (·, ()) hrunEq)
        (fun _ _ _ _ => False))
  have hmem := A.init.mem_entry (cert.bound "aig_check_witness") c.slabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "aig_check_witness") c.slabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) hwit
      (A.init.initState (cert.bound "aig_check_witness") c.slabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
  · exact hx.elim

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
