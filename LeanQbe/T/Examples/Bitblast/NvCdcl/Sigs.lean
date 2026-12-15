/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.SigsCommon
public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
public import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.FlatLemmas

/-!
# Signatures, Prefix Membership & Kissat Leaf Lifting for `kbRawMod` (`Bitblast.NvCdcl.Sigs`)

Defines `kbRawMod := { fns := kissatModule.fns ++ bitblastModule.fns, externs := [], exits := [] }`,
`kbSigs := kissatSigs ++ bitblastSigs` (`482` entries), and proves `utblOkAt_lift_kissat` so all
certified Kissat `UTbl` leaves in `Kissat.NvCdcl.UTblLeaf1..6` lift to `kbRawMod` in O(1) without
re-certifying (`<= std3`, `0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.NvCdcl
open LeanQbe.T.Examples.Bitblast
open LeanQbe.T.Examples.Bitblast.Src.Full

@[expose] public noncomputable def kbRawMod : Module :=
  { fns := kissatModule.fns ++ bitblastModule.fns, externs := [], exits := [] }

/-- Literal `64`-entry signature table matching `Bitblast.Src.Full.bitblastModule.fns` 1-to-1. -/
@[expose] public noncomputable def bitblastSigs : List SigEntry :=
  [("bv_read_u32", [i64, i64], [i32]), ("bv_count_atoms", [i64, i32], [i64]), ("bv_validate_node",
  [i64, i64, i32, i32, i32], [.bool]), ("bv_validate", [i64, i64], [.bool]), ("bv_hash_pair", [i32,
  i32], [i32]), ("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), ("bv_mk_and", [i64, i32, i32],
  [i32]), ("bv_aig_not", [i32], [i32]), ("bv_aig_or", [i64, i32, i32], [i32]), ("bv_aig_xor", [i64,
  i32, i32], [i32]), ("bv_aig_beq", [i64, i32, i32], [i32]), ("bv_aig_ite", [i64, i32, i32, i32],
  [i32]), ("bv_lits_mark", [i64], [i32]), ("bv_lits_release", [i64, i32], []), ("bv_lits_alloc",
  [i64, i32], [i32]), ("bv_coi_mark", [i64, i32], []), ("bv_dec_len", [i32], [i64]),
  ("bv_lit_bytes", [i32], [i64]), ("bv_write_dec", [i64, i32], [i64]), ("bv_write_lit", [i64, i32],
  [i64]), ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), ("bv_write_clause_end", [i64], [i64]),
  ("bv_dimacs_write", [i64, i32], [.bool]), ("bv_slice_ok", [i64, i32, i32], [.bool]),
  ("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_append", [i64, i32, i32, i32,
  i32], [i32]), ("bv_blast_not", [i64, i32, i32], [i32]), ("bv_blast_bin_bitwise", [i64, i32, i32,
  i32, i32], [i32]), ("bv_blast_and", [i64, i32, i32, i32], [i32]), ("bv_blast_or", [i64, i32, i32,
  i32], [i32]), ("bv_blast_xor", [i64, i32, i32, i32], [i32]), ("bv_full_adder_carry", [i64, i32,
  i32, i32], [i32]), ("bv_blast_add", [i64, i32, i32, i32], [i32]), ("bv_blast_eq", [i64, i32, i32,
  i32], [i32]), ("bv_blast_ult", [i64, i32, i32, i32], [i32]), ("bv_blast_get_lsb_d", [i64, i32,
  i32, i32], [i32]), ("bv_copy_lits", [i64, i32, i32, i32], []), ("bv_blast_replicate", [i64, i32,
  i32, i32], [i32]), ("bv_blast_rotl", [i64, i32, i32, i32], [i32]), ("bv_blast_rotr", [i64, i32,
  i32, i32], [i32]), ("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), ("bv_blast_reverse", [i64,
  i32, i32], [i32]), ("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]),
  ("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_ushr", [i64, i32, i32, i32, i32],
  [i32]), ("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_mul", [i64, i32, i32,
  i32], [i32]), ("bv_blast_clz", [i64, i32, i32], [i32]), ("bv_blast_ite_into", [i64, i32, i32,
  i32, i32, i32], [.bool]), ("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]),
  ("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_udiv_umod", [i64, i32,
  i32, i32, i32], [i32]), ("bv_blast_udiv", [i64, i32, i32, i32], [i32]), ("bv_blast_umod", [i64,
  i32, i32, i32], [i32]), ("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]),
  ("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), ("bv_blast_cpop", [i64, i32, i32],
  [i32]), ("bv_eval_ops_core", [i64, i32], [.bool]), ("bv_eval_ops_shift_mul", [i64, i32],
  [.bool]), ("bv_eval_ops_div_cpop", [i64, i32], [.bool]), ("bv_eval_node", [i64, i32], [.bool]),
  ("bv_eval_program", [i64], [.bool]), ("bv_init_workspace", [i64, i64, i64, i64], [.bool]),
  ("bv_solve_bytes", [i64, i64, i64, i64, i64], [i64])]

/-- Combined `482`-entry signature table matching `kbRawMod.fns` 1-to-1. -/
@[expose] public noncomputable def kbSigs : List SigEntry := kissatSigs ++ bitblastSigs

private abbrev bpfx_0 := Src.Validate.fns
private abbrev bpfx_1 := bpfx_0 ++ Src.Aig.fns
private abbrev bpfx_2 := bpfx_1 ++ Src.Tseitin.fns
private abbrev bpfx_3 := bpfx_2 ++ Src.OpsCore.fns
private abbrev bpfx_4 := bpfx_3 ++ Src.OpsShiftMul.fns
private abbrev bpfx_5 := bpfx_4 ++ Src.OpsDivCpop.fns
private abbrev bpfx_6 := bpfx_5 ++ Src.Driver.fns

private theorem bbFns_self : ∀ f ∈ bpfx_6, f ∈ bitblastModule.fns :=
  fun _ hf => hf

public theorem mem_of_Driver : ∀ f ∈ Src.Driver.fns, f ∈ bitblastModule.fns :=
  NvKit.sub_r bbFns_self
private theorem bprefix_5 : ∀ f ∈ bpfx_5, f ∈ bitblastModule.fns := NvKit.sub_l bbFns_self
private theorem mem_of_OpsDivCpop : ∀ f ∈ Src.OpsDivCpop.fns, f ∈ bitblastModule.fns :=
  NvKit.sub_r bprefix_5
private theorem bprefix_4 : ∀ f ∈ bpfx_4, f ∈ bitblastModule.fns := NvKit.sub_l bprefix_5
public theorem mem_of_OpsShiftMul : ∀ f ∈ Src.OpsShiftMul.fns, f ∈ bitblastModule.fns :=
  NvKit.sub_r bprefix_4
private theorem bprefix_3 : ∀ f ∈ bpfx_3, f ∈ bitblastModule.fns := NvKit.sub_l bprefix_4
public theorem mem_of_OpsCore : ∀ f ∈ Src.OpsCore.fns, f ∈ bitblastModule.fns :=
  NvKit.sub_r bprefix_3
private theorem bprefix_2 : ∀ f ∈ bpfx_2, f ∈ bitblastModule.fns := NvKit.sub_l bprefix_3
public theorem mem_of_Tseitin : ∀ f ∈ Src.Tseitin.fns, f ∈ bitblastModule.fns :=
  NvKit.sub_r bprefix_2
private theorem bprefix_1 : ∀ f ∈ bpfx_1, f ∈ bitblastModule.fns := NvKit.sub_l bprefix_2
public theorem mem_of_Aig : ∀ f ∈ Src.Aig.fns, f ∈ bitblastModule.fns := NvKit.sub_r bprefix_1
public theorem mem_of_Validate : ∀ f ∈ Src.Validate.fns, f ∈ bitblastModule.fns :=
  NvKit.sub_l bprefix_1

/-- Lift any certified Kissat `UTblOkAt` leaf into `kbRawMod` (`kbSigs = kissatSigs ++
bitblastSigs`) in O(1) without re-running `compileU`. -/
public theorem utblOkAt_lift_kissat {fnId : Nat} {uf : UFlat}
    (hok : UTblOkAt kissatModule kissatSigs 0 fnId (.leaf uf)) :
    UTblOkAt kbRawMod kbSigs 0 fnId (.leaf uf) :=
  utblOkAt_lift_left (fun _ h => List.mem_append_left bitblastModule.fns h) hok

/-- Certify one Bitblast `UTblOkAt` leaf for `kbRawMod` from `xs[localIdx]? = some fn` and a
kernel `compileU` check. -/
public theorem utbl_leaf_of_bb_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ bitblastModule.fns)
    (hget : xs[localIdx]? = some fn)
    (hsig : kbSigs[fnId]? = some fn.sig)
    (hcomp : compileU kbSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt kbRawMod kbSigs 0 fnId (.leaf uf) :=
  utbl_leaf_of_sub (fun _ h => List.mem_append_right kissatModule.fns h)
    bitblastModule_wf hsub hget hsig hcomp

/-- Every Bitblast function name is disjoint from `kissatModule.fns`. -/
public theorem bb_names_disj_kissat :
    ∀ s ∈ bitblastModule.fns.map Fn.name, s ∉ kissatModule.fns.map Fn.name :=
  fn_names_disj_of_all (by t_kernel_rfl)

/-- Canonical `Fn` entry for `"bv_solve_bytes"` in `Bitblast.Src.Full.bitblastModule`. -/
@[expose] public noncomputable def bvCdclSolveBytesFn : Fn :=
  ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], Src.Driver.bv_solve_bytes_body⟩

public theorem bvCdclSolveBytesFn_mem_bb : bvCdclSolveBytesFn ∈ bitblastModule.fns :=
  mem_of_Driver bvCdclSolveBytesFn
    (List.mem_of_getElem? (rfl : Src.Driver.fns[6]? = some bvCdclSolveBytesFn))

public theorem bvCdclSolveBytesFn_mem_kbRaw : bvCdclSolveBytesFn ∈ kbRawMod.fns :=
  List.mem_append_right kissatModule.fns bvCdclSolveBytesFn_mem_bb

end LeanQbe.T.Examples.Bitblast.NvCdcl
