/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.MainCertInlineProof

/-!
# Shared Arch-Free Non-Vacuity & `ModuleOk` Bridge Kit (`Examples.NvBridgeKit`)

Arch-free (`0` ISA imports, `0` `meta` imports, `<= std3`) helpers shared across `Cec` and
`Bitblast` `*LinkedBridge` / `*PlanBridge` / `FullNv*` modules:
1. `nvPlanEnv` / `nvPlanEnv_wp` / `nvPlanEnv_noExit_entry`: disjoins a closed `ModuleOk`
   specification environment `Γ` with `NvKit.slabEnv tbl`.
2. `nvLinkedCert_run_ret64`: lifts any `NvKit.runCall` `.map Prod.fst = some (retVal, ())`
   witness on a closed `LinkedCert` (`fnSpec_noExit_id`) into `Eventually (A.T.mach.step cert.host)`
   returning `retVal`.
3. `nvLinkedCert_run_post_of_legalSigAll`: `LegalSigAll` variant lifting an arbitrary `slabEnv`
   postcondition `(fun rets m' => rets = (retVal, ()) ∧ Post m')` onto `cert.host` (covering
   both `Bitblast.Proofs.FullNvKb` and `Cec.KittenPlanBridge`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.NvBridgeKit

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit

/-- Acyclicity projection from `ModuleOk`. -/
theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true :=
  (moduleOk_parts hM).1

/-- Well-formedness projection from `ModuleOk`. -/
theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf :=
  (moduleOk_parts hM).2.1

/-- WP projection from `ModuleOk`. -/
theorem moduleOk_wp {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X :=
  (moduleOk_parts hM).2.2

/-- Union of a module's specification environment `Γ` with a concrete `NvKit.slabEnv tbl`. -/
noncomputable def nvPlanEnv (Γ : Env) (tbl : List TFlatFn) : Env :=
  fun f as bs xs m Q X => Γ f as bs xs m Q X ∨ slabEnv tbl f as bs xs m Q X

/-- Every function in `M` satisfies `Func.wp (nvPlanEnv Γ tbl)` whenever `ModuleOk Γ M` and
every entry of `tbl` belongs to `M.fns`. -/
theorem nvPlanEnv_wp {Γ : Env} {M : Module} {tbl : List TFlatFn}
    (hM : ModuleOk Γ M) (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns) :
    ∀ f ∈ M.fns, ∀ xs m Q X,
      nvPlanEnv Γ tbl f.name f.as f.rs xs m Q X → Func.wp (nvPlanEnv Γ tbl) f.body xs m Q X := by
  have hwp := (moduleOk_parts hM).2.2
  have hnd := (List.nodup_append.mp hM.nodup).1
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp f hf xs m Q X hOrig)
  · exact slabEnv_wp_of_mem hnd htbl (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

/-- `nvPlanEnv Γ tbl` is exit-insensitive at `(f, as, bs)` whenever `Γ` is. -/
theorem nvPlanEnv_noExit_entry {Γ : Env} {tbl : List TFlatFn} {f : Sym} {as bs : List Ty}
    (hnoex : ∀ xs m Q X X', Γ f as bs xs m Q X → Γ f as bs xs m Q X') :
    ∀ xs m Q X X', nvPlanEnv Γ tbl f as bs xs m Q X → nvPlanEnv Γ tbl f as bs xs m Q X' := by
  intro xs m Q X X' h
  rcases h with h1 | ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
  · exact Or.inl (hnoex xs m Q X X' h1)
  · exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

/-- Closed `A.init` machine execution non-vacuity witness for any `i64`-returning entry `fn ∈ M.fns`
with `cert : LinkedCert ... M [] [] 0 maxB` (`fnSpec_noExit_id` path) returning `retVal`. -/
theorem nvLinkedCert_run_ret64 (A : BenchAbi) [PostPairOk A.T]
    {Γ : Env} {M : Module} {tbl : List TFlatFn} {maxB : Nat}
    (hM : ModuleOk Γ M) (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns)
    (cert : LinkedCert A.T A.L A.lt A.hcl M [] [] 0 maxB)
    {fn : Fn} (hfnMem : fn ∈ M.fns)
    {nm : Sym} {as : List Ty} (hnm : fn.name = nm) (hasEq : fn.as = as) (hrsEq : fn.rs = [i64])
    (hlegAs : A.lt.legalSig as = as)
    (hnoex : ∀ xs m Q X X', Γ nm as [i64] xs m Q X → Γ nm as [i64] xs m Q X')
    (hassign : (A.T.toIsa.assignArgs as).isSome = true)
    (hb : cert.bound nm ≤ A.maxStack)
    (slabBytes : List UInt8) (hlen : slabBytes.length ≤ A.maxMem)
    (args : Tup Val as) (m0 : Mem 64) (slab0 : SlabMem)
    (hm0 : m0 = slabBytes.At 0x1000#64 := by rfl)
    (hrel : slab0.Rel m0) (fuel : Nat) (retVal : BitVec 64)
    (hrunEq : (runCall (as := as) (bs := [i64]) tbl fuel nm args slab0).map Prod.fst =
      some (retVal, ())) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState
        (A.init.initState (as := as) (cert.bound nm) slabBytes args)
        (A.T.mach.labelAddr cert.host nm)) := by
  cases fn with
  | mk fname fas frs fbody =>
    dsimp only at hnm hasEq hrsEq
    subst hnm hasEq hrsEq
    have ⟨hacyc, hwf, _⟩ := moduleOk_parts hM
    have hfn :=
      (cert.fnSpec_noExit_id cert.host (nvPlanEnv Γ tbl) 0
        cert.code_infix_host cert.labelsUnique hacyc hwf
        (nvPlanEnv_wp hM htbl) hfnMem hlegAs A.legalSig_i64
        (nvPlanEnv_noExit_entry hnoex)).2
    have hwit : nvPlanEnv Γ tbl fname fas [i64]
        args m0 (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) := by
      cases hrc : runCall (as := fas) (bs := [i64]) tbl fuel fname args slab0 with
      | none => rw [hrc] at hrunEq; cases hrunEq
      | some p =>
        rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
        rw [hrc] at hrunEq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at hrunEq
        exact Or.inr (slabEnv_of_runCall_q hrel hrc
          (fun rets _ => rets = (retVal, ())) (fun _ _ => congrArg (·, ()) hrunEq)
          (fun _ _ _ _ => False))
    have hmem := A.init.mem_entry (cert.bound fname) slabBytes args hb hlen
    rw [← A.init.get_sp (cert.bound fname) slabBytes args, ← hm0] at hmem
    refine eventually_weaken _ _ _ _ ?_
      (hfn args m0 (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) hwit
        (A.init.initState (cert.bound fname) slabBytes args)
        A.init.ra0 emp
        (A.init.argsIn _ _ _ hassign)
        (A.init.raReg _ _ _)
        (by rw [A.init.get_sp]; exact A.init.spEntry)
        hmem)
    rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
    · subst hret
      exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
    · exact hx.elim

/-- Closed `A.init` machine execution non-vacuity witness using `LegalSigAll` and preserving a
post-heap predicate `PostMem : Mem 64 → Prop` alongside `retGpr = retVal`. -/
theorem nvLinkedCert_run_post_of_legalSigAll (A : BenchAbi) [PostPairOk A.T]
    {Γ : Env} {M : Module} {tbl : List TFlatFn} {maxB : Nat}
    (hM : ModuleOk Γ M) (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns)
    (cert : LinkedCert A.T A.L A.lt A.hcl M [] [] 0 maxB)
    (hleg : LegalSigAll A.lt M.fns)
    {fn : Fn} (hfnMem : fn ∈ M.fns)
    {nm : Sym} {as : List Ty} (hnm : fn.name = nm) (hasEq : fn.as = as) (hrsEq : fn.rs = [i64])
    (hnoex : ∀ xs m Q X X', Γ nm as [i64] xs m Q X → Γ nm as [i64] xs m Q X')
    (hassign : (A.T.toIsa.assignArgs as).isSome = true)
    (hb : cert.bound nm ≤ A.maxStack)
    (slabBytes : List UInt8) (hlen : slabBytes.length ≤ A.maxMem)
    (args : Tup Val as) (m0 : Mem 64)
    (hm0 : m0 = slabBytes.At 0x1000#64 := by rfl)
    (retVal : BitVec 64) (PostMem : Mem 64 → Prop)
    (hwit : slabEnv tbl nm as [i64] args m0
      (fun rets m' => rets = (retVal, ()) ∧ PostMem m') (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = retVal ∧
        ∃ m' : Mem 64, PostMem m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.initExitFrame (cert.bound nm) ⋆ emp))
      (A.T.mach.mkState
        (A.init.initState (as := as) (cert.bound nm) slabBytes args)
        (A.T.mach.labelAddr cert.host nm)) := by
  cases fn with
  | mk fname fas frs fbody =>
    dsimp only at hnm hasEq hrsEq
    subst hnm hasEq hrsEq
    have ⟨hacyc, hwf, _⟩ := moduleOk_parts hM
    have hfn :=
      (cert.fnSpec_noExit_of_legalSigAll cert.host (nvPlanEnv Γ tbl) 0
        cert.code_infix_host cert.labelsUnique hacyc hwf hleg
        (nvPlanEnv_wp hM htbl) hfnMem (nvPlanEnv_noExit_entry hnoex)).2
    have hmem := A.init.mem_entry (cert.bound fname) slabBytes args hb hlen
    rw [← A.init.get_sp (cert.bound fname) slabBytes args, ← hm0] at hmem
    refine eventually_weaken _ _ _ _ ?_
      (hfn args m0
        (fun rets m' => rets = (retVal, ()) ∧ PostMem m')
        (fun _ _ _ _ => False) (Or.inr hwit)
        (A.init.initState (cert.bound fname) slabBytes args)
        A.init.ra0 emp
        (A.init.argsIn _ _ _ hassign)
        (A.init.raReg _ _ _)
        (by rw [A.init.get_sp]; exact A.init.spEntry)
        hmem)
    rintro st (⟨hpc, _, m', ⟨hret, hp⟩, hrets, _, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
    · subst hret
      rw [A.init.get_sp] at hm'
      exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, m', hp,
        sep_mono_mid (fun _ h => A.initExitFrame_of_exit h) hm'⟩
    · exact hx.elim

end LeanQbe.T.Examples.NvBridgeKit
