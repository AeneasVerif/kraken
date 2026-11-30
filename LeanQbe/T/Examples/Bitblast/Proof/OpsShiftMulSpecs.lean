/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulSpecs

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsShiftMulSpecs`)

Re-exports `Spec.OpsShiftMul.*` contracts and `Proofs.Lib.OpsShiftMulSpecs` tables/lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

namespace BVHdrState
export LeanQbe.T.Examples.Bitblast.Spec.BVHdrState (OpsFrame)
end BVHdrState

namespace BVWorkspaceOk
export LeanQbe.T.Examples.Bitblast.Spec.BVWorkspaceOk (of_opsFrame)
end BVWorkspaceOk

export LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul (sliceOkBool SliceLitsWf bvShiftSem
  smBvSliceOkSpec bvBlastBinOpSpecBody smBvBlastAddSpec bvCopyLitsSpec bvLitsPureOpBody
  bvBlastReplicateSpec bvBlastRotlSpec bvBlastRotrSpec bvBlastAshrcSpec bvBlastReverseSpec
  bvBlastShiftVarSpec bvBlastShlSpec bvBlastUshrSpec bvBlastAshrSpec bvBlastMulSpec
  bvBlastClzSpec smBvSliceOkSpec_xfree smBvBlastAddSpec_xfree bvCopyLitsSpec_xfree
  bvBlastReplicateSpec_xfree bvBlastRotlSpec_xfree bvBlastRotrSpec_xfree bvBlastAshrcSpec_xfree
  bvBlastReverseSpec_xfree bvBlastShiftVarSpec_xfree bvBlastShlSpec_xfree bvBlastUshrSpec_xfree
  bvBlastAshrSpec_xfree bvBlastMulSpec_xfree bvBlastClzSpec_xfree)

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (opsShiftMulFnSpecTable opsShiftMulExternSpecTable
  opsShiftMulSpecTable opsShiftMulEnv opsShiftMulSpecTable_nodup opsShiftMulFnSpecTable_sigs
  opsShiftMulSpecTable_noExit opsShiftMulEnv_sat)

end LeanQbe.T.Examples.Bitblast.Proof
