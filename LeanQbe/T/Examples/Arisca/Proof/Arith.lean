/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_rd32
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Proofs.Header.u64_mul128
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cmul
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_csub
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cneg
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cfrom_small
public import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cpow2

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Arith`

Re-exports `Arisca.Spec.Header`, `Arisca.Proofs.Lib.Arith`, and all `10` per-function
WP theorems from `Arisca.Proofs.Header.*`. Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Header
  (u32LE wordAt maskVal64 MasksOk coeff128 arRd32Spec arNextWordSpec arAallocSpec u64Mul128Spec
   arCmulSpec arCaddSpec arCsubSpec arCnegSpec arCfromSmallSpec arCpow2Spec)

export LeanQbe.T.Examples.Arisca.Proofs.Lib
  (coeff128_mask coeff128_eq_of_mod128 coeff128_zero coeff128_one)

namespace MasksOk
export LeanQbe.T.Examples.Arisca.Spec.Header.MasksOk (of_set_masks)
end MasksOk

export LeanQbe.T.Examples.Arisca.Proofs.Header
  (ar_rd32_wp ar_next_word_wp ar_aalloc_wp u64_mul128_wp ar_cmul_wp ar_cadd_wp ar_csub_wp
   ar_cneg_wp ar_cfrom_small_wp ar_cpow2_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
