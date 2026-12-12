/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbeTest.T.SegCertToy.Build.Inl.S1
public import LeanQbeTest.T.SegCertToy.Build.Inl.S2

/-! # Shared Arch-Free Fixtures & Code-Parity Predicate (`SegCertStagedDualCommon`) -/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.SegCertStagedDualCommon

open LeanQbe.T

noncomputable abbrev mix2FlatFn : TFlatFn := LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.flat.f1
noncomputable def mix2Fns : List Fn := [mix2FlatFn.toFn]
noncomputable abbrev s1InlFns : List Fn := LeanQbeTest.T.SegCertToy.Build.Inl.S1.inl.fns
noncomputable abbrev s2InlFns : List Fn := LeanQbeTest.T.SegCertToy.Build.Inl.S2.inl.fns

abbrev LinkedChunksCodeEq {T : Target} (L : TargetLayout T) (C : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (ext : List (SigEntry × Nat)) (c1 c2 : List (CompiledChunk T lt exits nX))
    (h1 : checkLinkList L ext c1 = true := by rfl)
    (h2 : checkLinkList L ext c2 = true := by rfl) : Prop :=
  (linkCompiledList L C ext c1 h1).code = (linkCompiledList L C ext c2 h2).code

end LeanQbeTest.T.SegCertStagedDualCommon
end
