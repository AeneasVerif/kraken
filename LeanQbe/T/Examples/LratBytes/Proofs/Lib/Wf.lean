/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Well-Formedness & Acyclicity Proofs for `lratBytesModule` (`LratBytes.Proofs.Lib.Wf`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open LeanQbe.T

public theorem lbParseDimacsHeader_wf : Func.Wf lbParseDimacsHeader := by t_wf_reify
public theorem lbParseDimacsBody_wf : Func.Wf lbParseDimacsBody := by t_wf_reify
public theorem lbReadAddLits_wf : Func.Wf lbReadAddLits := by t_wf_reify
public theorem lbRatExhaustive_wf : Func.Wf lbRatExhaustive := by t_wf_reify
public theorem lbRatCheck_wf : Func.Wf lbRatCheck := by t_wf_reify
public theorem lbRupCheck_wf : Func.Wf lbRupCheck := by t_wf_reify
public theorem lbCheckPrf_wf : Func.Wf lbCheckPrf := by t_wf_reify
public theorem lratCheckBytes_wf : Func.Wf lratCheckBytes := by t_wf_reify

public theorem lratBytesFns_wf : ∀ f ∈ lratBytesFns, Fn.Wf f := by
  intro f hf
  simp only [lratBytesFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lbParseDimacsHeader_wf
  · exact lbParseDimacsBody_wf
  · exact lbReadAddLits_wf
  · exact lbRatExhaustive_wf
  · exact lbRatCheck_wf
  · exact lbRupCheck_wf
  · exact lbCheckPrf_wf
  · exact lratCheckBytes_wf

public theorem lratBytesFns_allWf : AllFns Fn.Wf lratBytesFns :=
  ⟨lbParseDimacsHeader_wf, lbParseDimacsBody_wf, lbReadAddLits_wf, lbRatExhaustive_wf,
    lbRatCheck_wf, lbRupCheck_wf, lbCheckPrf_wf, lratCheckBytes_wf, trivial⟩

public theorem lratBytesModule_namesNodup : lratBytesModule.namesNodup := by
  simp only [Module.namesNodup, Module.names, lratBytesModule, lratBytesFns]
  decide

public theorem lratBytesModule_checkAcyclic : lratBytesModule.checkAcyclic = true := by rfl

end LeanQbe.T.Examples.LratBytes
