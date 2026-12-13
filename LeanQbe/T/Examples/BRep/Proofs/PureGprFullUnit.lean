/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PureGprFull
public import LeanQbe.T.Examples.BRep.Spec.UvArrange
public import LeanQbe.T.Examples.BRep.Spec.ShellExport
public import LeanQbe.T.Examples.BRep.Proofs.CertStage1Unit
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeWp
import LeanQbe.T.Examples.BRep.Proofs.ShellExportWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for the 43-Function Pure-GPR B-Rep Kernel
  (`BRep/Proofs/PureGprFullUnit.lean`)

Composes `CertStage1` (`32` fns) + `UvArrange` (`8` fns) + `ShellExport` (`3` fns) into one
unconditionally closed **43-function** `ModuleOk brepPureGprFullEnv brepPureGprFullMod` and
`brepPureGprFullUnit : QbeUnit` (`0` externs, `0` exits, `<= std3`, `0 sorry`) covering Stages
1, 2a, 2b, and 3!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.CertStage1
open LeanQbe.T.Examples.BRep.Src.UvArrange
open LeanQbe.T.Examples.BRep.Src.ShellExport
open LeanQbe.T.Examples.BRep.Src.PureGprFull
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepPureGprFullSpecs : List SpecEntry :=
  brepCertStage1Specs ++
  brepUvArrangeSpecs ++
  brepShellExportSpecs

@[expose] public def brepPureGprFullEnv : Env :=
  Env.ofTable brepPureGprFullSpecs

private theorem allFns_append_pg {P : Fn → Prop} :
    ∀ {xs ys : List Fn}, AllFns P xs → AllFns P ys → AllFns P (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, allFns_append_pg hxs hy⟩

private theorem tableImpl_append_pg {Γ : Env} :
    ∀ {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry},
      fs1.length = ss1.length →
      TableImpl Γ fs1 ss1 → TableImpl Γ fs2 ss2 → TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2)
  | [], _, [], _, _, _, h2 => h2
  | _ :: _, _, _ :: _, _, hlen, ⟨h1, h1s⟩, h2 =>
      ⟨h1, tableImpl_append_pg (Nat.succ.inj hlen) h1s h2⟩
  | [], _, _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _ => by simp at hlen

private theorem sat_of_sub_pg {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat s2) (hSub : ∀ e, e ∈ s1 → e ∈ s2) : Γ.Sat s1 :=
  fun e he => h e (hSub e he)

public theorem brepPureGprFullMod_checkAcyclic : brepPureGprFullMod.checkAcyclic = true := by
  decide +kernel

public theorem brepPureGprFull_allFns_wf : AllFns Fn.Wf brepPureGprFullMod.fns :=
  allFns_append_pg
    (allFns_append_pg brepCertStage1_allFns_wf brepUvArrange_allFns_wf)
    brepShellExport_allFns_wf

public theorem brepPureGprFullSpecs_sigs :
    brepPureGprFullSpecs.map SpecEntry.sig = brepPureGprFullMod.fns.map Fn.sig := by
  rfl

public theorem brepPureGprFullSegCert :
    SegCert [] brepPureGprFull_fns brepPureGprFullSpecs := by
  intro Γ _ hAll
  have hSatS1 : Γ.Sat brepCertStage1Specs := sat_of_sub_pg hAll fun e he => by
    simp only [brepPureGprFullSpecs, List.mem_append]; exact Or.inl (Or.inl he)
  have hSatTier0 : Γ.Sat brepTier0Specs := sat_of_sub_pg hSatS1 fun e he => by
    simp only [brepCertStage1Specs, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl he)))
  have hSatUv : Γ.Sat brepUvArrangeSpecs := sat_of_sub_pg hAll fun e he => by
    simp only [brepPureGprFullSpecs, List.mem_append]; exact Or.inl (Or.inr he)
  have hSatExp : Γ.Sat brepShellExportSpecs := sat_of_sub_pg hAll fun e he => by
    simp only [brepPureGprFullSpecs, List.mem_append]; exact Or.inr he
  exact tableImpl_append_pg (by rfl)
    (tableImpl_append_pg (by rfl)
      (brepCertStage1SegCert Γ (Env.Sat.nil Γ) hSatS1)
      (brepUvArrangeSegCert Γ (Env.Sat.nil Γ) hSatUv))
    (brepShellExportSegCert Γ hSatTier0 hSatExp)

/-- Unconditional closed **43-function** `ModuleOk` across Stages 1 + 2a + 2b + 3
(`<= std3`, `0 sorry`). -/
public theorem brepPureGprFullMod_ok :
    ModuleOk brepPureGprFullEnv brepPureGprFullMod :=
  ModuleOk.ofCanonicalSigs brepPureGprFullMod_checkAcyclic brepPureGprFull_allFns_wf
    brepPureGprFullSpecs_sigs fun Γ hSat => brepPureGprFullSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed **43-function** pure-GPR `QbeUnit` ready for Strategy-A dual-arch
`Realization byteSem`! -/
@[expose] public def brepPureGprFullUnit : QbeUnit :=
  ⟨brepPureGprFullMod, brepPureGprFullEnv, brepPureGprFullMod_ok⟩

#assert_std3 brepPureGprFullMod_checkAcyclic
#assert_std3 brepPureGprFull_allFns_wf
#assert_std3 brepPureGprFullSpecs_sigs
#assert_std3 brepPureGprFullSegCert
#assert_std3 brepPureGprFullMod_ok
#assert_std3 brepPureGprFullUnit

end LeanQbe.T.Examples.BRep.Proofs
