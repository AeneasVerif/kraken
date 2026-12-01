/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Wf
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_parse_dimacs_header
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_parse_dimacs_body
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_read_add_lits
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rat_exhaustive
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rat_check
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rup_check
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_check_prf
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lrat_check_bytes

/-!
# Segment Certificate Hub for `LratBytes` (`LratBytes.Proofs.Prog`)

Upward-only hub establishing `specs_sigs`, `SegCert [] lratBytesFns Spec.Prog.specs`, and
`lratBytes_moduleOk : ModuleOk (Env.ofTable Spec.Prog.specs) lratBytesModule` from the `8`
per-function leaf WP proofs under `Proofs/Prog/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.LratBytes.Spec.Prog

/-- Signature list of `Spec.Prog.specs` matches `lratBytesFns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Prog.specs.map SpecEntry.sig = lratBytesFns.map Fn.sig := rfl

/-- Canonical segment certificate for `LratBytes` (`8` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) lratBytesFns Spec.Prog.specs := fun Γ _ hSat => by
  have hHdr := Spec.Prog.has_lb_parse_dimacs_header hSat
  have hBody := Spec.Prog.has_lb_parse_dimacs_body hSat
  have hRead := Spec.Prog.has_lb_read_add_lits hSat
  have hRatExh := Spec.Prog.has_lb_rat_exhaustive hSat
  have hRatChk := Spec.Prog.has_lb_rat_check hSat
  have hRup := Spec.Prog.has_lb_rup_check hSat
  have hChk := Spec.Prog.has_lb_check_prf hSat
  simp only [TableImpl, lratBytesFns, Spec.Prog.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lb_parse_dimacs_header_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lb_parse_dimacs_body_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lb_read_add_lits_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lb_rat_exhaustive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lb_rat_check_wp Γ hRatExh⟩,
    ⟨⟨rfl, rfl, rfl⟩, lb_rup_check_wp Γ hRatExh hRatChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lb_check_prf_wp Γ hRead hRup⟩,
    ⟨⟨rfl, rfl, rfl⟩, lrat_check_bytes_wp Γ hHdr hBody hChk⟩, trivial⟩

/-- Canonical closed `ModuleOk` for `lratBytesModule` under `Env.ofTable Spec.Prog.specs`. -/
public theorem lratBytes_moduleOk :
    ModuleOk (Env.ofTable Spec.Prog.specs) lratBytesModule :=
  ModuleOk.ofCanonicalSigs lratBytesModule_checkAcyclic lratBytesFns_allWf specs_sigs
    (fun Γ hSat => cert Γ (Env.Sat.nil Γ) hSat)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
