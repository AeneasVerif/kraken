/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver2Loop
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2MainBase

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver2MainBase`)
-/

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  u8PadTail arrayPad_u8_unfold arena_unpack_apply arena_unpack_buildR coeff128_one_and_mask
  flip_curRRep main_apply_step s1'_ar_eq d_LenOk_buildR cmArena_apply_rs_repack
  cmArena_apply_r2_repack cmArena_apply_r1_repack cmArena_buildR_repack main_fail_collapse
  d_LenOk_flip main_rulesRep_step
)

namespace CmDynArrs
export LeanQbe.T.Examples.Arisca.Proofs.Driver.CmDynArrs (
  len_ix len_ix2 len_rm len_rl len_rh len_rm2 len_rl2 len_rh2 len_rpool
)
end CmDynArrs

end LeanQbe.T.Examples.Arisca.Proof

end