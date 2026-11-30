/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Proof.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_mask6
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dzero
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dlit
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_daxpy
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dmul
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dcanon

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver0Base`)

Re-exports `Spec.Driver` contracts and the first `5` `Proofs.Driver` WP soundness theorems.
-/

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Driver (
  denseMono denseTerm64 denseEval64 gsyMOff denseEvalNOut TtMemoOk
  arTtsimSpec arDzeroSpec arDlitSpec arDmulSpec arDaxpySpec arDcanonSpec arMask6Spec
)

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  arMcmpSliceSpec d_getD_eq_getElem d_getD_set_eq getD_set_ne bv32_sub1_toNat bv32_mul5_toNat
  bv32_mul5_r_toNat bv64_sw_toNat set_eq_of_eq getElem_eq_getD bv32_ushr1 bv32_and1_ne
  bv64_not_and_testBit bv64_and_testBit ar_mask6_wp ar_dzero_wp ar_dlit_wp ar_daxpy_wp ar_dmul_wp
)

end LeanQbe.T.Examples.Arisca.Proof

end
