/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.c0_xor_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_raw
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_solve_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_solve_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_xor_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_xor_nat
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `FfiPilot` (`Runtime.Spec.FfiPilot`)

Re-exports all `6` per-function `FfiPilot` contracts and defines `specs` (`noExit = true`,
`XFree`), `specs_nodup`, `specs_xfree`, `mem_*`, and name-keyed `has_*` over `Γ.Sat specs`
(via `Env.Sat.has`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Canonical `6`-row `SpecEntry` table (`noExit = true`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"c0_xor_bytes", [i64, i64, i64, i64, i64, i64], [i64], c0XorBytesSpec, true⟩
  , ⟨"lcnf_c0_kissat_raw", [i64, i64, i64, i64, i64], [i64], pilotKissatRawSpec, true⟩
  , ⟨"lcnf_c0_kissat_solve_ba", [i64, i64, i64, i64], [i64], pilotKissatSolveBASpec, true⟩
  , ⟨"lcnf_c0_kissat_solve_nat", [i64, i64, i64, i64], [i64], pilotKissatSolveNatSpec, true⟩
  , ⟨"lcnf_c0_xor_ba", [i64, i64, i8], [i64], pilotXorBASpec, true⟩
  , ⟨"lcnf_c0_xor_nat", [i64, i64, i8], [i64], pilotXorNatSpec, true⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0XorBytesSpec_xfree
  · exact pilotKissatRawSpec_xfree
  · exact pilotKissatSolveBASpec_xfree
  · exact pilotKissatSolveNatSpec_xfree
  · exact pilotXorBASpec_xfree
  · exact pilotXorNatSpec_xfree

public theorem mem_c0_xor_bytes :
    ⟨"c0_xor_bytes", [i64, i64, i64, i64, i64, i64], [i64], c0XorBytesSpec, true⟩ ∈ specs :=
  by simp [specs]

public theorem has_c0_xor_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_xor_bytes" c0XorBytesSpec :=
  Env.Sat.has h mem_c0_xor_bytes c0XorBytesSpec_xfree

public theorem mem_lcnf_c0_kissat_raw :
    ⟨"lcnf_c0_kissat_raw", [i64, i64, i64, i64, i64], [i64], pilotKissatRawSpec, true⟩ ∈ specs :=
  by simp [specs]

public theorem has_lcnf_c0_kissat_raw {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_c0_kissat_raw" pilotKissatRawSpec :=
  Env.Sat.has h mem_lcnf_c0_kissat_raw pilotKissatRawSpec_xfree

public theorem mem_lcnf_c0_kissat_solve_ba :
    ⟨"lcnf_c0_kissat_solve_ba", [i64, i64, i64, i64], [i64], pilotKissatSolveBASpec, true⟩
      ∈ specs :=
  by simp [specs]

public theorem has_lcnf_c0_kissat_solve_ba {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_c0_kissat_solve_ba" pilotKissatSolveBASpec :=
  Env.Sat.has h mem_lcnf_c0_kissat_solve_ba pilotKissatSolveBASpec_xfree

public theorem mem_lcnf_c0_kissat_solve_nat :
    ⟨"lcnf_c0_kissat_solve_nat", [i64, i64, i64, i64], [i64], pilotKissatSolveNatSpec, true⟩
      ∈ specs :=
  by simp [specs]

public theorem has_lcnf_c0_kissat_solve_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_c0_kissat_solve_nat" pilotKissatSolveNatSpec :=
  Env.Sat.has h mem_lcnf_c0_kissat_solve_nat pilotKissatSolveNatSpec_xfree

public theorem mem_lcnf_c0_xor_ba :
    ⟨"lcnf_c0_xor_ba", [i64, i64, i8], [i64], pilotXorBASpec, true⟩ ∈ specs :=
  by simp [specs]

public theorem has_lcnf_c0_xor_ba {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_c0_xor_ba" pilotXorBASpec :=
  Env.Sat.has h mem_lcnf_c0_xor_ba pilotXorBASpec_xfree

public theorem mem_lcnf_c0_xor_nat :
    ⟨"lcnf_c0_xor_nat", [i64, i64, i8], [i64], pilotXorNatSpec, true⟩ ∈ specs :=
  by simp [specs]

public theorem has_lcnf_c0_xor_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_c0_xor_nat" pilotXorNatSpec :=
  Env.Sat.has h mem_lcnf_c0_xor_nat pilotXorNatSpec_xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
