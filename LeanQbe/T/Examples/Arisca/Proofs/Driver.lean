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

/-- Canonical segment certificate for `Arisca.Src.Driver` (`14` functions,
`deps = Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Poly.specs`). -/
public theorem cert :
    SegCert deps Src.Driver.fns Spec.Driver.specs := by
  intro Γ hDeps hSat
  have hHdr : Γ.Sat Spec.Header.specs := hDeps.left.left
  have hPrs : Γ.Sat Spec.Parse.specs := hDeps.left.right
  have hPly : Γ.Sat Spec.Poly.specs := hDeps.right
  have hNW := Spec.Header.has_ar_next_word hHdr
  have hAlloc := Spec.Header.has_ar_aalloc hHdr
  have hCadd := Spec.Header.has_ar_cadd hHdr
  have hCneg := Spec.Header.has_ar_cneg hHdr
  have hCfrom := Spec.Header.has_ar_cfrom_small hHdr
  have hParseAig := Spec.Parse.has_ar_parse_aig hPrs
  have hParseArt := Spec.Parse.has_ar_parse_art_header_and_tables hPrs
  have hMcmpComb := Spec.Poly.has_ar_mcmp hPly
  have hMcmpSlice : Γ.Has "ar_mcmp" arMcmpSliceSpec :=
    fun ⟨_, _, ⟨⟩⟩ _ _ _ h => hMcmpComb _ _ _ _ (Or.inr h)
  have hMvanish := Spec.Poly.has_ar_mvanish hPly
  have hApply := Spec.Poly.has_ar_apply hPly
  have hBuildSp0 := Spec.Poly.has_ar_build_sp0 hPly
  have hLoad := Spec.Poly.has_ar_load_rule hPly
  have hStore := Spec.Poly.has_ar_store_rule hPly
  have hBuildR := Spec.Poly.has_ar_build_R hPly
  have hTtsim := Spec.Driver.has_ar_ttsim hSat
  have hDzero := Spec.Driver.has_ar_dzero hSat
  have hDlit := Spec.Driver.has_ar_dlit hSat
  have hDmul := Spec.Driver.has_ar_dmul hSat
  have hDaxpy := Spec.Driver.has_ar_daxpy hSat
  have hDcanon := Spec.Driver.has_ar_dcanon hSat
  have hInstall := Spec.Driver.has_ar_install_rule hSat
  have hMask6 := Spec.Driver.has_ar_mask6 hSat
  have hGate := Spec.Driver.has_ar_do_gate hSat
  have hCone := Spec.Driver.has_ar_do_cone hSat
  have hSetupDyn := Spec.Driver.has_ar_setup_dynamic hSat
  have hCheckAig := Spec.Driver.has_arisca_check_aig hSat
  have hMain := Spec.Driver.has_ar_check_main hSat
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
