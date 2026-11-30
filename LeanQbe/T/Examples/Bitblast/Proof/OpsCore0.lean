/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsCoreHelpers
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_get_lsb_d
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_not
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_extract
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_append

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsCore0`)

Re-exports all `5` pure-slice `OpsCore` WP proofs from `Proofs.OpsCore.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.OpsCore (bv_slice_ok_wp bv_blast_get_lsb_d_wp
  bv_blast_not_wp bv_blast_extract_wp bv_blast_append_wp)

end LeanQbe.T.Examples.Bitblast.Proof
