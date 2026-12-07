/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.SigsCommon
public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.FlatLemmas

/-!
# Signatures, Membership & O(1) Kissat Leaf Lift for `cecRawMod` (`Cec.NvTier2.Sigs`)

Defines `cecRawMod := (kissatModule.link bbCoreModule).link cecCoreModule` (`520` fns,
defeq to `Cec.KissatLink.cecLinkedMod`), `cecSigs := (kissatSigs ++ bbCoreSigs) ++
cecCoreSigs`, and proves `utblOkAt_lift_kissat` / `utbl_leaf_of_kissat_src` so all Kissat,
Bitblast Core, and CEC Core leaves certify directly in `Cec.NvTier2.UTblLeaf{KB,C1,C2}`
(`0` `Proof*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.NvCdcl
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Src
open LeanQbe.T.Examples.Cec.Src.Module

public section

/-- Un-inlined closed linked `Kissat + Bitblast Core + CEC Core` module (`520` fns,
defeq to `Cec.KissatLink.cecLinkedMod`). -/
@[expose] def cecRawMod : Module :=
  (kissatModule.link bbCoreModule).link cecCoreModule

/-- Literal `63`-entry signature table matching `Bitblast.Src.Split.bbCoreFns` 1-to-1. -/
@[expose] def bbCoreSigs : List SigEntry :=
  [("bv_read_u32", [i64, i64], [i32]), ("bv_count_atoms", [i64, i32], [i64]),
  ("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), ("bv_validate", [i64, i64],
  [.bool]), ("bv_hash_pair", [i32, i32], [i32]), ("bv_aig_init", [i64, i64, i32, i64, i32, i32],
  []), ("bv_mk_and", [i64, i32, i32], [i32]), ("bv_aig_not", [i32], [i32]), ("bv_aig_or", [i64,
  i32, i32], [i32]), ("bv_aig_xor", [i64, i32, i32], [i32]), ("bv_aig_beq", [i64, i32, i32],
  [i32]), ("bv_aig_ite", [i64, i32, i32, i32], [i32]), ("bv_lits_mark", [i64], [i32]),
  ("bv_lits_release", [i64, i32], []), ("bv_lits_alloc", [i64, i32], [i32]), ("bv_coi_mark",
  [i64, i32], []), ("bv_dec_len", [i32], [i64]), ("bv_lit_bytes", [i32], [i64]),
  ("bv_write_dec", [i64, i32], [i64]), ("bv_write_lit", [i64, i32], [i64]),
  ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), ("bv_write_clause_end", [i64], [i64]),
  ("bv_dimacs_write", [i64, i32], [.bool]), ("bv_slice_ok", [i64, i32, i32], [.bool]),
  ("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_append", [i64, i32, i32,
  i32, i32], [i32]), ("bv_blast_not", [i64, i32, i32], [i32]), ("bv_blast_bin_bitwise", [i64,
  i32, i32, i32, i32], [i32]), ("bv_blast_and", [i64, i32, i32, i32], [i32]), ("bv_blast_or",
  [i64, i32, i32, i32], [i32]), ("bv_blast_xor", [i64, i32, i32, i32], [i32]),
  ("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), ("bv_blast_add", [i64, i32, i32, i32],
  [i32]), ("bv_blast_eq", [i64, i32, i32, i32], [i32]), ("bv_blast_ult", [i64, i32, i32, i32],
  [i32]), ("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), ("bv_copy_lits", [i64, i32, i32,
  i32], []), ("bv_blast_replicate", [i64, i32, i32, i32], [i32]), ("bv_blast_rotl", [i64, i32,
  i32, i32], [i32]), ("bv_blast_rotr", [i64, i32, i32, i32], [i32]), ("bv_blast_ashrc", [i64,
  i32, i32, i32], [i32]), ("bv_blast_reverse", [i64, i32, i32], [i32]), ("bv_blast_shift_var",
  [i64, i32, i32, i32, i32, i32], [i32]), ("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]),
  ("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_ashr", [i64, i32, i32, i32,
  i32], [i32]), ("bv_blast_mul", [i64, i32, i32, i32], [i32]), ("bv_blast_clz", [i64, i32, i32],
  [i32]), ("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), ("bv_blast_ite_slice",
  [i64, i32, i32, i32, i32], [i32]), ("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32],
  [i32]), ("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_udiv", [i64, i32,
  i32, i32], [i32]), ("bv_blast_umod", [i64, i32, i32, i32], [i32]), ("bv_blast_add_into", [i64,
  i32, i32, i32, i32], [.bool]), ("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]),
  ("bv_blast_cpop", [i64, i32, i32], [i32]), ("bv_eval_ops_core", [i64, i32], [.bool]),
  ("bv_eval_ops_shift_mul", [i64, i32], [.bool]), ("bv_eval_ops_div_cpop", [i64, i32], [.bool]),
  ("bv_eval_node", [i64, i32], [.bool]), ("bv_eval_program", [i64], [.bool]),
  ("bv_init_workspace", [i64, i64, i64, i64], [.bool])]

/-- Literal `39`-entry signature table matching `Cec.Src.Module.cecCoreFns` 1-to-1. -/
@[expose] def cecCoreSigs : List SigEntry :=
  [("cec_rd32", [i64], [i32]), ("cec_rd32_at", [i64, i64], [.bool, i32]), ("cec_next_u32",
  [i64], [.bool, i32]), ("cec_hint_u32", [i64], [.bool, i32]), ("cec_subst_lit", [i64, i32],
  [i32]), ("cec_read_cone", [i64, i32], [.bool]), ("cec_mk_and", [i64, i32, i32], [i32]),
  ("cec_aig_xor", [i64, i32, i32], [i32]), ("cec_aig_or", [i64, i32, i32], [i32]),
  ("cec_strash_step", [i64, i32], [.bool]), ("cec_map_local", [i64, i32, i32], [i32, i32]),
  ("cec_clear_local", [i64, i32], []), ("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool,
  i32]), ("cec_init_kitten", [i64], [.bool]), ("cec_fill_gate_lits", [i64, i64, i32, i64], []),
  ("cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool]), ("cec_cone_dimacs_bytes",
  [i64, i32, i32, i32, i32], [i64]), ("cec_write_cone_dimacs", [i64, i32, i32, i32, i32],
  [i64]), ("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), ("cec_cone_refute",
  [i64, i32, i32, i32, i64], [.bool]), ("cec_check_equiv_sat", [i64, i32, i32, i32, i32],
  [.bool]), ("cec_fold_miter_xor", [i64], [i32]), ("cec_check_output_sat", [i64, i32], [.bool]),
  ("cec_sim_cut_word", [i32, i32], [i64]), ("cec_sim_map_cut_cone", [i64, i32, i32], [.bool,
  i32]), ("cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool]), ("cec_check_equiv_sim",
  [i64, i32, i32, i32, i32, i32], [.bool]), ("cec_compute_layout", [i64], [.bool]),
  ("cec_init_tables", [i64], []), ("cec_parse_gates", [i64], [.bool]), ("cec_parse_outs", [i64],
  [.bool]), ("cec_parse_problem", [i64], [.bool]), ("cec_eval_orig_cex", [i64, i32, i64],
  [.bool]), ("cec_check_cex_pi", [i64, i32], [.bool]), ("cec_exec_hint_op", [i64], [.bool]),
  ("cec_check_empty_hints", [i64], [.bool]), ("cec_init_ctx", [i64, i64, i64, i64, i64, i64],
  [i64]), ("cec_run_ctx", [i64], [i64]), ("cec_check_bytes", [i64, i64, i64, i64, i64, i64],
  [i64])]

/-- Combined `520`-entry signature table matching `cecRawMod.fns` 1-to-1. -/
@[expose] def cecSigs : List SigEntry := (kissatSigs ++ bbCoreSigs) ++ cecCoreSigs

private theorem bb_prefix3_in_bbCore :
    ∀ f ∈ (Bitblast.Src.Validate.fns ++ Bitblast.Src.Aig.fns) ++ Bitblast.Src.Tseitin.fns,
      f ∈ bbCoreFns := by
  intro f hf
  rw [bbCoreFns_eq_take]
  change f ∈ (((Bitblast.Src.Validate.fns ++ Bitblast.Src.Aig.fns) ++
    Bitblast.Src.Tseitin.fns) ++ (Bitblast.Src.OpsCore.fns ++
    Bitblast.Src.OpsShiftMul.fns ++ Bitblast.Src.OpsDivCpop.fns ++
    Bitblast.Src.Driver.fns)).take 63
  have hle : ((Bitblast.Src.Validate.fns ++ Bitblast.Src.Aig.fns) ++
      Bitblast.Src.Tseitin.fns).length ≤ 63 := by decide
  exact mem_take_append_left hle hf

theorem mem_bbCore_of_Tseitin : ∀ f ∈ Bitblast.Src.Tseitin.fns, f ∈ bbCoreFns :=
  NvKit.sub_r bb_prefix3_in_bbCore

theorem mem_bbCore_of_Aig : ∀ f ∈ Bitblast.Src.Aig.fns, f ∈ bbCoreFns :=
  NvKit.sub_r (NvKit.sub_l bb_prefix3_in_bbCore)

private theorem cec_self :
    ∀ f ∈ (((Header.cec_hdr_fns ++ AigStrash.cec_strash_fns) ++ ConeSat.cec_cone_fns) ++
      ConeSim.cec_sim_fns) ++ Driver.cec_driver_fns, f ∈ cecCoreFns :=
  fun _ hf => hf

theorem mem_cec_of_Driver : ∀ f ∈ Driver.cec_driver_fns, f ∈ cecCoreFns :=
  NvKit.sub_r cec_self
private theorem cec_p3 : ∀ f ∈ ((Header.cec_hdr_fns ++ AigStrash.cec_strash_fns) ++
    ConeSat.cec_cone_fns) ++ ConeSim.cec_sim_fns, f ∈ cecCoreFns := NvKit.sub_l cec_self
private theorem cec_p2 : ∀ f ∈ (Header.cec_hdr_fns ++ AigStrash.cec_strash_fns) ++
    ConeSat.cec_cone_fns, f ∈ cecCoreFns := NvKit.sub_l cec_p3
theorem mem_cec_of_ConeSat : ∀ f ∈ ConeSat.cec_cone_fns, f ∈ cecCoreFns := NvKit.sub_r cec_p2
private theorem cec_p1 : ∀ f ∈ Header.cec_hdr_fns ++ AigStrash.cec_strash_fns,
    f ∈ cecCoreFns := NvKit.sub_l cec_p2
theorem mem_cec_of_AigStrash : ∀ f ∈ AigStrash.cec_strash_fns, f ∈ cecCoreFns :=
  NvKit.sub_r cec_p1
theorem mem_cec_of_Header : ∀ f ∈ Header.cec_hdr_fns, f ∈ cecCoreFns :=
  NvKit.sub_l cec_p1

/-- Lift any certified Kissat `UTblOkAt` leaf into `cecRawMod` / `cecSigs` in O(1)
without re-running `compileU`. -/
theorem utblOkAt_lift_kissat {fnId : Nat} {uf : UFlat}
    (hok : UTblOkAt kissatModule kissatSigs 0 fnId (.leaf uf)) :
    UTblOkAt cecRawMod cecSigs 0 fnId (.leaf uf) := by
  rw [cecSigs, List.append_assoc]
  exact utblOkAt_lift_left
    (fun _ h => List.mem_append_left cecCoreFns (List.mem_append_left bbCoreFns h)) hok

/-- Certify one new Kissat leaf against `kissatSigs` and lift in O(1) to `cecRawMod`. -/
theorem utbl_leaf_of_kissat_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ kissatModule.fns) (hget : xs[localIdx]? = some fn)
    (hsig : kissatSigs[fnId]? = some fn.sig)
    (hcomp : compileU kissatSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt cecRawMod cecSigs 0 fnId (.leaf uf) :=
  utblOkAt_lift_kissat (utbl_leaf_of_src hsub hget hsig hcomp)

/-- Certify one Bitblast Core leaf for `cecRawMod`. -/
theorem utbl_leaf_of_bb_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ bbCoreFns) (hget : xs[localIdx]? = some fn)
    (hsig : cecSigs[fnId]? = some fn.sig)
    (hcomp : compileU cecSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt cecRawMod cecSigs 0 fnId (.leaf uf) :=
  utbl_leaf_of_sub
    (fun _ h => List.mem_append_left cecCoreFns (List.mem_append_right kissatModule.fns h))
    bbCoreModule_wf hsub hget hsig hcomp

/-- Certify one CEC Core leaf for `cecRawMod`. -/
theorem utbl_leaf_of_cec_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ cecCoreFns) (hget : xs[localIdx]? = some fn)
    (hsig : cecSigs[fnId]? = some fn.sig)
    (hcomp : compileU cecSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt cecRawMod cecSigs 0 fnId (.leaf uf) :=
  utbl_leaf_of_sub (fun _ h => List.mem_append_right (kissatModule.fns ++ bbCoreFns) h)
    cecCoreFns_wf hsub hget hsig hcomp

theorem bbCore_names_disj_kissat :
    ∀ s ∈ bbCoreFns.map Fn.name, s ∉ kissatModule.fns.map Fn.name :=
  fn_names_disj_of_all (by t_kernel_rfl)

theorem cecCore_names_disj_kissat :
    ∀ s ∈ cecCoreFns.map Fn.name, s ∉ kissatModule.fns.map Fn.name :=
  fn_names_disj_of_all (by t_kernel_rfl)

theorem cecCore_names_disj_bbCore :
    ∀ s ∈ cecCoreFns.map Fn.name, s ∉ bbCoreFns.map Fn.name :=
  fn_names_disj_of_all (by t_kernel_rfl)

/-- Canonical `Fn` entry for `"cec_check_bytes"` in `Cec.Src.Module.cecCoreModule`. -/
@[expose] def cecTier2CheckBytesFn : Fn :=
  ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    Driver.cec_check_bytes_body⟩

theorem cecTier2CheckBytesFn_mem_cecCore : cecTier2CheckBytesFn ∈ cecCoreFns :=
  mem_cec_of_Driver cecTier2CheckBytesFn
    (List.mem_of_getElem? (rfl : Driver.cec_driver_fns[11]? = some cecTier2CheckBytesFn))

theorem cecTier2CheckBytesFn_mem_cecRaw : cecTier2CheckBytesFn ∈ cecRawMod.fns :=
  List.mem_append_right _ cecTier2CheckBytesFn_mem_cecCore

end

end LeanQbe.T.Examples.Cec.NvTier2
