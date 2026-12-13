/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_parse_dimacs_body
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_read_add_lits
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rat_check
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rup_check
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_check_prf
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lrat_check_bytes

/-!
# Segment Certificate Hub for `LratBytes` (`LratBytes.Proofs.Prog`)

Upward-only hub establishing `Spec.Prog.{specs_nodup,specs_noExit,specs_xfree}`, `specs_sigs`,
`SegCert [] lratBytesFns Spec.Prog.specs`, and
`lratBytes_moduleOk : ModuleOk (Env.ofTable Spec.Prog.specs) lratBytesModule`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes.Spec.Prog

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · unfold lbParseDimacsHeaderSpec; xfree
  · unfold lbParseDimacsBodySpec; xfree
  · unfold lbReadAddLitsSpec; xfree
  · unfold lbRatExhaustiveSpec; xfree
  · unfold lbRatCheckSpec; xfree
  · unfold lbRupCheckSpec; xfree
  · unfold lbCheckPrfSpec; xfree
  · unfold lratCheckBytesExactSpec; xfree

public theorem own_has {Γ : Env} (hOwn : Γ.Sat specs) (i : Nat)
    {e : SpecEntry} (he : specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

public theorem has_lb_parse_dimacs_header {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec :=
  own_has h 0 rfl

public theorem has_lrat_check_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec :=
  own_has h 7 rfl

end LeanQbe.T.Examples.LratBytes.Spec.Prog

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
  have hHdr := own_has hSat 0 rfl
  have hBody := own_has hSat 1 rfl
  have hRead := own_has hSat 2 rfl
  have hRatExh := own_has hSat 3 rfl
  have hRatChk := own_has hSat 4 rfl
  have hRup := own_has hSat 5 rfl
  have hChk := own_has hSat 6 rfl
  simp only [TableImpl, lratBytesFns, Spec.Prog.specs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lb_parse_dimacs_header_wp Γ⟩,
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
