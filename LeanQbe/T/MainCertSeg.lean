/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertInlineProof
public import LeanQbe.T.InlinePlanLemmas

/-!
# Subsystem-Aligned Compilation Certificate Assembler & `inlinePlan` Bridges (`MainCertSeg`)

Re-exports the lightweight `MainCertSegApi` (`SegChunks`, `CheckedSegGroup`,
`LinkedCert.{ofSegs, ofCheckedSegGroups}`) alongside end-to-end source-level soundness and
`TargetInit` `Eventually` lifts over `Module.inlinePlan` (with zero public dependency on
`MainCertFlat` / `MainFlat` / `OptFlat*`):

* `LinkedCert.fnSpec_*_inlinePlan` and `LinkedCert.eventually_*_inlinePlan`: end-to-end
  source-level soundness and `TargetInit` `Eventually` lifts over `Module.inlinePlan`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace LinkedCert

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module} {plan : InlPlan}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

section WithPostPair

variable [PostPairOk T]

/-- Lift a `LinkedCert` over `mod.inlinePlan plan` and source `ModuleOk Γ mod` to
`T.Defined ∧ T.FnSpec` over any host `h` containing `cert.code` at `k₀`. -/
theorem fnSpec_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) ext₀ exits nX maxBound)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ mod)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec h p.1.1 (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g) {f : Fn} (hf : f ∈ mod.fns) :
    InlOutSpec T h lt mod Γ f.name f (cert.bound f.name) nX := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  exact cert.compiled.fnSpec_inlinePlan mod plan cert.fns_eq h Γ k₀ hc hu
    hacyc hwf cert.supportsAll hwp hext hext_uniq hexits hf

/-- Self-contained `Defined` + `FnSpec` on `cert.host` (`ext₀ = []`) for `inlinePlan`. -/
theorem fnSpec_host_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] exits nX maxBound)
    (Γ : Env) (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns) :
    InlOutSpec T cert.host lt mod Γ f.name f (cert.bound f.name) nX :=
  cert.fnSpec_inlinePlan cert.host Γ 0 cert.code_infix_host cert.labelsUnique hM
    (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ hg => cert.defined_exit_host hg) hf

/-- Source-level `Defined` + `FnSpec` on `cert.host` (`ext₀ = []`) when `lt.legalSig` fixes
`(f.as, f.rs)` and `Γ` ignores exits. -/
theorem fnSpec_host_src_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] exits nX maxBound)
    (Γ : Env) (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (hnoex : InlNoExit Γ f) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX := by
  obtain ⟨hdef, hspec⟩ := cert.fnSpec_host_inlinePlan Γ hM hf
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec⟩

/-- `LegalSigAll` specialization of `fnSpec_host_src_inlinePlan`. -/
theorem fnSpec_host_of_legalSigAll_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] exits nX maxBound)
    (Γ : Env) (hM : ModuleOk Γ mod) (hleg : LegalSigAll lt mod.fns)
    {f : Fn} (hf : f ∈ mod.fns) (hnoex : InlNoExit Γ f) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  have ⟨has, hrs⟩ := hleg f hf
  cert.fnSpec_host_src_inlinePlan Γ hM hf has hrs hnoex

/-- Arbitrary-host `FnSpec` over `mod.inlinePlan plan` (`ext₀ = []`, `exits = []`). -/
theorem fnSpec_noExit_id_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] [] nX maxBound)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (hnoex : InlNoExit Γ f) :
    T.Defined h f.name ∧ T.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  exact cert.compiled.fnSpec_noExit_id_inlinePlan mod plan cert.fns_eq h Γ k₀ hc hu
    hacyc hwf cert.supportsAll hwp hf has hrs hnoex

/-- `LegalSigAll` specialization of `fnSpec_noExit_id_inlinePlan`. -/
theorem fnSpec_noExit_of_legalSigAll_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] [] nX maxBound)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ mod) (hleg : LegalSigAll lt mod.fns) {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : InlNoExit Γ f) :
    T.Defined h f.name ∧ T.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  have ⟨has, hrs⟩ := hleg f hf
  cert.fnSpec_noExit_id_inlinePlan h Γ k₀ hc hu hM hf has hrs hnoex

section ConcreteInit

variable {maxStack maxMem : Nat}

/-- Non-exiting `i64`-returning `Eventually` theorem on `cert.host` for `mod.inlinePlan plan`. -/
theorem eventually_ret1_sep_i64_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] exits nX maxBound)
    (I : TargetInit T maxStack maxMem) (Γ : Env) (hM : ModuleOk Γ mod)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64])
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (hnoex : InlNoExit Γ f)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : Val i64) (P : Mem 64 → Prop)
    (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs f.as).isSome = true)
    {Q : Post [i64]}
    (hspec : Γ f.name f.as [i64] args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    InlRet1SepEv cert I f bsMem args v P := by
  have hfn := (cert.fnSpec_host_src_inlinePlan Γ hM hf has hrs hnoex).2
  rw [hret] at hfn
  exact cert.run_ret1_sep_i64 I hfn bsMem args v P hbs hargs hspec hQ hbound

/-- Non-exiting `i64`-returning `Eventually` theorem projecting `I.ra0` and `I.ret0`. -/
theorem eventually_ret1_i64_inlinePlan
    (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] exits nX maxBound)
    (I : TargetInit T maxStack maxMem) (Γ : Env) (hM : ModuleOk Γ mod)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64])
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (hnoex : InlNoExit Γ f)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : Val i64) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs f.as).isSome = true) {Q : Post [i64]}
    (hspec : Γ f.name f.as [i64] args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()))
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (cert.bound f.name) bsMem args)
        (T.mach.labelAddr cert.host f.name)) :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩)
    (cert.eventually_ret1_sep_i64_inlinePlan I Γ hM hf hret has hrs hnoex
      bsMem args v (fun _ => True) hbs hargs hspec
      (fun rets m' hm' => ⟨hQ rets m' hm', trivial⟩) hbound)

end ConcreteInit

end WithPostPair

end LinkedCert

end LeanQbe.T
