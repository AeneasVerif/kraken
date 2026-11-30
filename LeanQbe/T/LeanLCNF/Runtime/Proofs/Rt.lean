/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_free_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_dec_ref_cold
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_mark_persistent
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_clo_under

/-!
# Segment Certificate Hub for `Rt` (`Runtime.Proofs.Rt`)

Upward-only hub assembling `specs_sigs` and `SegCert [] rtR0Mod.fns Runtime.Spec.Rt.specs`
from the `5` per-function leaf WP proofs under `Runtime/Proofs/Rt/<c_fn>.lean` (`0` `public
section`, `0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF

/-- Signature list of `Runtime.Spec.Rt.specs` matches `rtR0Mod.fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.Rt.specs.map SpecEntry.sig = rtR0Mod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `rtR0Mod` (`5` functions, `deps = []`). -/
public theorem cert :
    SegCert [] rtR0Mod.fns Runtime.Spec.Rt.specs := by
  intro Γ _hDeps hOwn
  have hAlloc := Runtime.Spec.Rt.has_lcnf_alloc_basic hOwn
  have hFree := Runtime.Spec.Rt.has_lcnf_free_obj hOwn
  simp only [TableImpl, rtR0Mod, rtR0_fns, Runtime.Spec.Rt.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_alloc_rem_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_free_obj_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_dec_ref_cold_wp Γ hFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_mark_persistent_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_clo_under_wp Γ hAlloc hFree⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
