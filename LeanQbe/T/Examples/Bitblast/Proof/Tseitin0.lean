/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_coi_mark
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_dec
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_clause_end

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Tseitin0`)

Re-exports `7` `Tseitin` WP proofs from `Proofs.Tseitin.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.Tseitin (bv_coi_mark_wp bv_dec_len_wp bv_lit_bytes_wp
  bv_write_dec_wp bv_write_lit_wp bv_write_dimacs_hdr_wp bv_write_clause_end_wp)

end LeanQbe.T.Examples.Bitblast.Proof
