/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_ttsim
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dzero
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dlit
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dmul
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_daxpy
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dcanon
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_install_rule
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_mask6
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_do_gate
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_do_cone
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_setup_dynamic
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_aig
import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_check_main
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_bytes

/-!
# Segment Certificate Hub for `Arisca.Src.Driver` (`Arisca.Proofs.Driver`)

Upward-only hub establishing `specs_sigs` and
`SegCert deps Src.Driver.fns Spec.Driver.specs` from the `14` per-function leaf WP
proofs under `Proofs/Driver/*.lean` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca

/-- Imported specification dependencies required by `Src.Driver.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Poly.specs

/-- Signature list of `Spec.Driver.specs` matches `Src.Driver.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Driver.specs.map SpecEntry.sig = Src.Driver.fns.map Fn.sig := rfl

private theorem has_at {Γ : T.Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {e : SpecEntry} (he : ts[i]? = some e) (hx : e.spec.XFree := by xfree) :
    Γ.Has e.name e.spec :=
  T.Env.Sat.has h (List.mem_of_getElem? he) hx

/-- Canonical segment certificate for `Arisca.Src.Driver` (`14` functions,
`deps = Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Poly.specs`). -/
public theorem cert :
    SegCert deps Src.Driver.fns Spec.Driver.specs := by
  intro Γ hDeps hSat
  have hHdr : Γ.Sat Spec.Header.specs := hDeps.left.left
  have hPrs : Γ.Sat Spec.Parse.specs := hDeps.left.right
  have hPly : Γ.Sat Spec.Poly.specs := hDeps.right
  have hNW := has_at hHdr 1 rfl
  have hAlloc := has_at hHdr 2 rfl
  have hCadd := has_at hHdr 5 rfl
  have hCneg := has_at hHdr 7 rfl
  have hCfrom := has_at hHdr 8 rfl
  have hParseAig := has_at hPrs 3 rfl
  have hParseArt := has_at hPrs 4 rfl
  have hMcmpComb := has_at hPly 0 rfl
  have hMcmpSlice : Γ.Has "ar_mcmp" arMcmpSliceSpec :=
    fun ⟨_, _, ⟨⟩⟩ _ _ _ h => hMcmpComb _ _ _ _ (Or.inr h)
  have hMvanish := has_at hPly 4 rfl
  have hApply := has_at hPly 10 rfl
  have hBuildSp0 := has_at hPly 12 rfl
  have hLoad := has_at hPly 13 rfl
  have hStore := has_at hPly 14 rfl
  have hBuildR := has_at hPly 15 rfl
  have hTtsim := has_at hSat 0 rfl
  have hDzero := has_at hSat 1 rfl
  have hDlit := has_at hSat 2 rfl
  have hDmul := has_at hSat 3 rfl
  have hDaxpy := has_at hSat 4 rfl
  have hDcanon := has_at hSat 5 rfl
  have hInstall := has_at hSat 6 rfl
  have hMask6 := has_at hSat 7 rfl
  have hGate := has_at hSat 8 rfl
  have hCone := has_at hSat 9 rfl
  have hSetupDyn := has_at hSat 10 rfl
  have hCheckAig := has_at hSat 11 rfl
  have hMain := has_at hSat 12 rfl
  simp only [TableImpl, Src.Driver.fns, Src.Driver.arisca_driver_fns, Spec.Driver.specs]
  exact
    ⟨ SpecEntry.Impl.of (ar_ttsim_wp Γ)
    , SpecEntry.Impl.of (ar_dzero_wp Γ)
    , SpecEntry.Impl.of (ar_dlit_wp Γ hDzero)
    , SpecEntry.Impl.of (ar_dmul_wp Γ hDzero)
    , SpecEntry.Impl.of (ar_daxpy_wp Γ)
    , SpecEntry.Impl.of (ar_dcanon_wp Γ hCfrom hCadd hMcmpSlice)
    , SpecEntry.Impl.of (ar_install_rule_wp Γ hMvanish)
    , SpecEntry.Impl.of (ar_mask6_wp Γ)
    , SpecEntry.Impl.of (ar_do_gate_wp Γ hNW hMask6 hTtsim hDzero hDlit hDmul hDaxpy hDcanon
        hCadd hInstall)
    , SpecEntry.Impl.of (ar_do_cone_wp Γ hNW hLoad hApply hStore)
    , SpecEntry.Impl.of (ar_setup_dynamic_wp Γ hAlloc)
    , SpecEntry.Impl.of (arisca_check_aig_wp Γ hParseArt hSetupDyn hGate hCone hBuildSp0 hNW
        hBuildR hApply hCneg)
    , SpecEntry.Impl.of (ar_check_main_wp Γ hParseAig hCheckAig)
    , SpecEntry.Impl.of (arisca_check_bytes_wp Γ hMain)
    , trivial
    ⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
