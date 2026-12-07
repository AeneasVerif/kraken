/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.Bmc.Link
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg

/-!
# Arch-Free AIGER 1.9 BMC Linked Certificate Bridge (`Cec.BmcLinkedBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0`
`Spill`/`Live` imports, `<= std3`) bridge lifting any zero-recompilation `LinkedCert` for
`Cec.Bmc.Link.aigBmcLinkedMod` (`580` fns, `0` externs, `0` exits) into:
1. `bmc_fnSpec_of_linked_cert`: target `Defined` + `FnSpec` for `"aig_bmc"`.
2. `bmc_sound_of_linked_cert` & `bmc_safe_sound_of_linked_cert`: `BenchAbi` `Eventually`
   machine soundness (`20#64 ⇒ SafeUpTo prop k` / `KIndBase`, `10#64 ⇒ ∃ t ≤ k, BadReachableAt`).
3. `bmc_nv_{safe,cex}_run_of_linked_cert`: closed `TargetInit` non-vacuous execution witnesses on
   the 2-bit counter fixture (`k = 2 ⇒ 20#64 ∧ SafeUpTo 0 2`, `k = 3 ⇒ 10#64 ∧ BadReachableAt`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.BmcLinkedBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

/-! ## 1. Separation Footprint & Linked Module `ModuleOk` Helpers -/

/-- Contiguous separation-logic heap footprint required by `aig_bmc`. -/
@[expose] def bmcFootprint (descPtr hintsPtr : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) : Mem 64 → Prop :=
  bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
    bytesMem d.work_ptr workBs

private theorem aigBmcSpecs_noExit_bool :
    aigBmcSpecs.all (fun e => e.noExit) = true := by
  decide

private theorem aigBmcLinkedEnv_noExit :
    ∀ f as bs xs m Q X X',
      aigBmcLinkedEnv f as bs xs m Q X → aigBmcLinkedEnv f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      cecLinkedEnvOf_noExit (kissatModule.inlinePlan fullPlan) f as bs xs m Q X X')
    (fun f as bs xs m Q X X' _ =>
      Env.ofTable_noExit (fun e he => List.all_eq_true.mp aigBmcSpecs_noExit_bool e he)
        f as bs xs m Q X X')

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true :=
  LeanQbe.T.Examples.Kissat.Spec.moduleCheckAcyclic_of_moduleOk hM

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem aigBmcLinked_wp :
    ∀ f ∈ aigBmcLinkedMod.fns, ∀ xs m Q X,
      aigBmcLinkedEnv f.name f.as f.rs xs m Q X →
      Func.wp aigBmcLinkedEnv f.body xs m Q X := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (aigBmcLinked_moduleOk.fnsOk pre f post hsp).2.2

private theorem bmcEnv_spec_intro
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆ R) m) :
    aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = bmcAccept64 ∨ res = bmcSat64 ∨ res = bmcReject64) ∧
          (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆ R) m' ∧
          (res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            g.SafeUpTo d.prop.toNat d.k.toNat) ∧
          (res = bmcSat64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (fun _ _ _ _ => False) := by
  have hBmcSig : aigBmcFn.sig ∈ aigBmcModule.fns.map Fn.sig :=
    List.mem_map_of_mem aigBmcFn_mem
  refine Env.linkUnion_inr hBmcSig ?_
  refine Env.ofTable_of_mem (List.mem_of_getElem? (i := 23) (by rfl)) aigBmcSpecs_nodup ?_
  dsimp only [SpecEntry.eff, aigBmcSpec, bmcFootprint] at hm ⊢
  refine ⟨d, aigBs, hintsBs, workBs, R, hDescNz, hA, hH, hC, hm, ?_⟩
  intro res workBs' m' hLen hRes hAcc hSat hm'
  refine ⟨workBs', hLen, hRes, hm', fun hEq => ?_, fun hEq => ?_⟩
  · obtain ⟨g, p, hP, hProb, hMeq⟩ := hAcc hEq
    exact ⟨g, hP, (bmcProb_equiv_iff (parseAiger19_wf hP) hProb).mp hMeq⟩
  · obtain ⟨g, p, hP, hProb, hMne⟩ := hSat hEq
    exact ⟨g, hP, bmcProb_nonequiv (parseAiger19_wf hP) hProb hMne⟩

/-! ## 2. Arch-Free `BenchAbi` Soundness Lifts -/

/-- Lift any closed `LinkedCert` for `aigBmcLinkedMod` on host `hh` into `Defined` + `FnSpec`
for `"aig_bmc"`. -/
theorem bmc_fnSpec_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "aig_bmc" ∧
      A.T.FnSpec hh "aig_bmc"
        (aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64])
        (cert.bound "aig_bmc") 0 :=
  cert.fnSpec_noExit_id hh aigBmcLinkedEnv k₀ hc hu
    (moduleOk_checkAcyclic aigBmcLinked_moduleOk)
    (moduleOk_wf aigBmcLinked_moduleOk)
    aigBmcLinked_wp
    aigBmcLinkedMod_fn_mem
    (legalSig_three_i64 A.legalSig_i64)
    A.legalSig_i64
    (fun args m Q X X' h => aigBmcLinkedEnv_noExit _ _ _ args m Q X X' h)

/-- General machine soundness for `aig_bmc` over `BenchAbi`: returns `20 | 10 | 0`,
preserves the footprint alongside the mutable work arena, proves `20#64 ⇒ SafeUpTo prop k`,
and proves `10#64 ⇒ ∃ t ≤ k, BadReachableAt prop t`. -/
theorem bmc_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr)
    (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "aig_bmc") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = bmcAccept64 ∨
          A.retGpr (A.T.mach.data st) = bmcSat64 ∨
          A.retGpr (A.T.mach.data st) = bmcReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆
            A.exitFrame s (cert.bound "aig_bmc") ⋆ R)) ∧
        (A.retGpr (A.T.mach.data st) = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            g.SafeUpTo d.prop.toNat d.k.toNat) ∧
        (A.retGpr (A.T.mach.data st) = bmcSat64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "aig_bmc")) := by
  have hfn := (bmc_fnSpec_of_linked_cert A cert hh k₀ hc hu).2
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hmEmp : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hspec := bmcEnv_spec_intro descPtr hintsPtr hintsLen d aigBs hintsBs workBs emp m
    hDescNz hA hH hC hmEmp
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_3 harg0 harg1 harg2) hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨workBs', hwLen, hres, hm', hacc, hsat⟩, hmSt⟩
  rw [sep_emp] at hm'
  exact ⟨hpc, hcs, hsp', hres,
    ⟨workBs', hwLen, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmSt⟩, hacc, hsat⟩

/-- Machine `k`-induction base corollary (`ret = 20#64 ⇒ KIndBase`). -/
theorem bmc_safe_kIndBase_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr)
    (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "aig_bmc") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
              (d.k.toNat + 1)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "aig_bmc")) := by
  refine eventually_weaken _ _ _ _ ?_
    (bmc_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aigBs hintsBs workBs R harg0 harg1 harg2 hsp hDescNz hA hH hC hmem)
  rintro st ⟨hpc, hcs, hsp', _, _, hacc, _⟩
  refine ⟨hpc, hcs, hsp', fun hEq => ?_⟩
  obtain ⟨g, hP, hSafe⟩ := hacc hEq
  exact ⟨g, hP, (safeUpTo_iff_kIndBase g d.prop.toNat d.k.toNat).mp hSafe⟩

/-! ## 3. Closed Machine-Code Non-Vacuity Witnesses (`k = 2` safe / `k = 3` CEX) -/

private noncomputable def nvBmcPlanEnv : Env :=
  fun f as bs xs m Q X =>
    aigBmcLinkedEnv f as bs xs m Q X ∨ slabEnv nvBmcTbl f as bs xs m Q X

private theorem nvBmcPlanEnv_wp :
    ∀ f ∈ aigBmcLinkedMod.fns, ∀ xs m Q X,
      nvBmcPlanEnv f.name f.as f.rs xs m Q X → Func.wp nvBmcPlanEnv f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      (aigBmcLinked_wp f hf xs m Q X hOrig)
  · exact slabEnv_wp_of_mem (List.nodup_append.mp aigBmcLinked_moduleOk.nodup).1
      nvBmcTbl_in_linked (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

private theorem nvBmcPlanEnv_noExit :
    ∀ f as bs xs m Q X X',
      nvBmcPlanEnv f as bs xs m Q X → nvBmcPlanEnv f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (aigBmcLinkedEnv_noExit f as bs xs m Q X X' h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

private theorem nvBmcCase_run_witness (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hb : cert.bound "aig_bmc" ≤ A.maxStack)
    (c : BmcNvCase) (retVal : BitVec 64)
    (hrunEq : (runCall (as := [i64, i64, i64]) (bs := [i64]) nvBmcTbl 200000
      "aig_bmc" (bmcNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
      c.slab).map Prod.fst = some (retVal, ())) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "aig_bmc")
          c.slabBytes (bmcNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "aig_bmc")) := by
  have hfn :=
    (cert.fnSpec_noExit_id cert.host nvBmcPlanEnv 0
      cert.code_infix_host cert.labelsUnique
      (moduleOk_checkAcyclic aigBmcLinked_moduleOk)
      (moduleOk_wf aigBmcLinked_moduleOk)
      nvBmcPlanEnv_wp
      aigBmcLinkedMod_fn_mem
      (legalSig_three_i64 A.legalSig_i64)
      A.legalSig_i64
      (fun xs m Q X X' h => nvBmcPlanEnv_noExit _ _ _ xs m Q X X' h)).2
  let args : Tup Val [i64, i64, i64] :=
    (bmcNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
  have hargs : (A.T.toIsa.assignArgs [i64, i64, i64]).isSome = true :=
    A.assignArgs_i64 3 (by decide)
  have hlen : c.slabBytes.length ≤ A.maxMem := by
    rw [c.slabBytes_len]
    exact Nat.le_trans (by decide) A.maxMem_ge
  have hwit : nvBmcPlanEnv "aig_bmc" [i64, i64, i64] [i64]
      args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) := by
    cases hrc : runCall (as := [i64, i64, i64]) (bs := [i64]) nvBmcTbl 200000
        "aig_bmc" args c.slab with
    | none => rw [hrc] at hrunEq; cases hrunEq
    | some p =>
      rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
      rw [hrc] at hrunEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at hrunEq
      exact Or.inr (slabEnv_of_runCall_q c.slab_rel hrc
        (fun rets _ => rets = (retVal, ())) (fun _ _ => congrArg (·, ()) hrunEq)
        (fun _ _ _ _ => False))
  have hmem := A.init.mem_entry (cert.bound "aig_bmc") c.slabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "aig_bmc") c.slabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) hwit
      (A.init.initState (cert.bound "aig_bmc") c.slabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
  · exact hx.elim

/-- Closed machine execution non-vacuity witness: 2-bit counter safe at `k = 2` (`ret = 20#64`)
paired with `bmcNvG.SafeUpTo 0 2`. -/
theorem bmc_nv_safe_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hb : cert.bound "aig_bmc" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = bmcAccept64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧
        bmcNvG.SafeUpTo 0 2)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "aig_bmc")
          bmcNvSafeCase.slabBytes
          (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "aig_bmc")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvBmcCase_run_witness A cert hb bmcNvSafeCase bmcAccept64 bmcNvSafeCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, aig_bmc_nv_parse, aig_bmc_nv_safe_spec⟩

/-- Closed machine execution non-vacuity witness: 2-bit counter CEX at `k = 3` (`ret = 10#64`)
paired with `∃ t ≤ 3, bmcNvG.BadReachableAt 0 t`. -/
theorem bmc_nv_cex_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl aigBmcLinkedMod [] [] 0 maxB)
    (hb : cert.bound "aig_bmc" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = bmcSat64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧
        ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "aig_bmc")
          bmcNvCexCase.slabBytes
          (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "aig_bmc")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvBmcCase_run_witness A cert hb bmcNvCexCase bmcSat64 bmcNvCexCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, aig_bmc_nv_parse, aig_bmc_nv_cex_spec⟩

end LeanQbe.T.Examples.Cec.BmcLinkedBridge
