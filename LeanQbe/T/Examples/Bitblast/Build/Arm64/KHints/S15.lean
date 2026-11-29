/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S15` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_core_s0 :
    [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_read_u32,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_count_atoms,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_validate_node,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_validate,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_hash_pair,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_init,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_mk_and,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_not,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_or,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_xor,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_beq] =
      chunksHints LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S0.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

private theorem h_core_s1 :
    [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_ite,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lits_mark,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lits_release,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lits_alloc,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_coi_mark,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_dec_len,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lit_bytes,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_dec,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_lit,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_dimacs_hdr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_clause_end] =
      chunksHints LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S1.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

private theorem h_core_s2 :
    [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_dimacs_write,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_slice_ok,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_extract,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_append,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_not,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_bin_bitwise,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_and,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_or,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_xor,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_full_adder_carry,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_add] =
      chunksHints LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S2.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

private theorem h_core_s3 :
    [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_eq,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ult,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_get_lsb_d,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_copy_lits,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_replicate,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_rotl,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_rotr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ashrc,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_reverse,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_shift_var,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_shl] =
      chunksHints LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S3.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

private theorem h_core_s4 :
    [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ushr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ashr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_mul,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_clz,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ite_into,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ite_slice,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_sub_with_borrow,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_udiv_umod,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_udiv,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_umod,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_add_into] =
      chunksHints LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S4.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

private theorem h_core_s5 :
    [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_cpop_layer,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_cpop,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_ops_core,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_ops_shift_mul,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_ops_div_cpop,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_node,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_program,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_init_workspace] =
      chunksHints LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S5.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

theorem core_hints_eq :
    LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints =
      chunksHints (SegChunks.allChunks LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.allSegs) := by
  change
      [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_read_u32,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_count_atoms,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_validate_node,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_validate,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_hash_pair,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_init,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_mk_and,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_not,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_or,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_xor,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_beq] ++
      ([LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_aig_ite,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lits_mark,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lits_release,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lits_alloc,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_coi_mark,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_dec_len,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_lit_bytes,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_dec,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_lit,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_dimacs_hdr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_write_clause_end] ++
      ([LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_dimacs_write,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_slice_ok,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_extract,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_append,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_not,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_bin_bitwise,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_and,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_or,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_xor,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_full_adder_carry,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_add] ++
      ([LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_eq,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ult,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_get_lsb_d,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_copy_lits,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_replicate,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_rotl,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_rotr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ashrc,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_reverse,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_shift_var,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_shl] ++
      ([LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ushr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ashr,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_mul,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_clz,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ite_into,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_ite_slice,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_sub_with_borrow,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_udiv_umod,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_udiv,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_umod,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_add_into] ++
      [LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_cpop_layer,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_blast_cpop,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_ops_core,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_ops_shift_mul,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_ops_div_cpop,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_node,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_eval_program,
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hint_bv_init_workspace])))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_core_s0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_core_s1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_core_s2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_core_s3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_core_s4
  exact hints_singleton_eq (T := armTarget) h_core_s5

theorem kEntry_hints_eq :
    LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints =
      chunksHints (SegChunks.allChunks [LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry.cert]) := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15
