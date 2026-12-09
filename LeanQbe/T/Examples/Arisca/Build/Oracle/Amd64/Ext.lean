/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main

/-!
# Precomputed Callee Stack-Bound Oracle (`LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Ext`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Ext

open LeanQbe.T

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 800),
   (("ar_check_main", [i64, i64, i64, i64, i64], [.bool]), 784),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 752),
   (("ar_setup_dynamic", [i64], [.bool]), 64),
   (("ar_do_cone", [i64], [.bool]), 704),
   (("ar_do_gate", [i64], [.bool]), 344),
   (("ar_mask6", [i32], [i64]), 0),
   (("ar_install_rule", [i64, i32, i32], [.bool]), 112),
   (("ar_dcanon", [i64, i64], [i32]), 96),
   (("ar_daxpy", [i64, i64, i64], []), 0),
   (("ar_dmul", [i64, i64, i64], []), 32),
   (("ar_dlit", [i64, i32, i32], []), 32),
   (("ar_dzero", [i64], []), 0),
   (("ar_ttsim", [i64, i32, i32, i64], [.bool, i64]), 184),
   (("ar_build_R", [i64, i32], [.bool]), 160),
   (("ar_store_rule", [i64, i32], [.bool]), 72),
   (("ar_load_rule", [i64, i32], [.bool]), 144),
   (("ar_build_sp0", [i64], [.bool]), 512),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool]), 112),
   (("ar_apply", [i64, i32], [.bool]), 656),
   (("ar_merge_products", [i64, i32], []), 432),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_sort_combine", [i64], [i32]), 144),
   (("ar_compact", [i64], []), 40),
   (("ar_munion", [i64, i64, i32, i64], [i64]), 96),
   (("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_msig", [i64], [i64]), 48),
   (("ar_sigbit", [i32], [i64]), 0),
   (("ar_mhas_from", [i64, i32, i32], [.bool]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_parse_art_header_and_tables", [i64, i64, i64], [.bool]), 112),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("ar_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("ar_pch", [i64, i64, i64, .bits 8], [.bool, i64]), 0),
   (("ar_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_csub", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cmul", [i64, i64, i64, i64, i64], [i64, i64]), 48),
   (("u64_mul128", [i64, i64], [i64, i64]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_rd32", [i64], [i32]), 0)]
/-- Pre-verified callee accumulator `(sig, stackBound)` covering `ariscaModule.fns.take k`. -/
@[expose] def extBefore (k : Nat) : List (SigEntry × Nat) :=
  allExt.drop (45 - k)

end LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Ext
