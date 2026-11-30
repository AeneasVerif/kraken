/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Examples.Arisca.Proof.Arena
public import LeanQbe.T.Examples.Arisca.Proof.Arith
public import LeanQbe.T.Examples.Arisca.Proof.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_pnum
public import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_pch
public import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_pvarint

/-!
# Legacy Compatibility Shell for `Arisca.Proof.ParseBase`

Re-exports `Arisca.Spec.Parse`, `Arisca.Proofs.Parse.Basic`, and the `3` scanner WP proofs
(`ar_pnum_wp`, `ar_pch_wp`, `ar_pvarint_wp`) from `Arisca.Proofs.Parse.*`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Parse
  (tablesEndTop TablesGeom arPnumSpec arPchSpec arPvarintSpec arParseAigSpec
   arParseArtHeaderAndTablesSpec)

export LeanQbe.T.Examples.Arisca.Proofs.Parse
  (drop_toNatBytes_cons poutsGo_succ pandsGo_succ getD_reverse_append getD_set_nat
   c0_load_bytes_bv64 c0_load_bytes_ofNat c0_load_bytes_zero addr_add_ofNat addr_add_toNat
   aigArraysPre_collapse tables_collapse region_merge_offset sep_mono_r sep_swap2r sep_pull3r
   sep_pull4r tables_collapse_avail ar_aalloc_seq_step aig_pop_alloc art_tables_pop_alloc
   ar_pch_wp ar_pnum_wp ar_pvarint_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
