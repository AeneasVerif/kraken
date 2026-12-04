/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.FlatLemmas

/-!
# Signatures, Membership & O(1) Kissat Leaf Lift for `cecRawMod` (`Cec.NvTier2.Sigs`)

Defines `cecRawMod := (kissatModule.link bbCoreModule).link cecCoreModule` (`523` fns,
defeq to `Cec.KissatLink.cecLinkedMod`), `cecSigs := (kissatSigs ++ bbCoreSigs) ++
cecCoreSigs`, and proves `utblOkAt_lift_kissat` so all 63 reused Kissat leaves from
`Kissat.NvCdcl.UTblLeaf1..6` lift in O(1) without re-certifying (`0` `Proof*` imports,
`<= std3`).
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

/-- Un-inlined closed linked `Kissat + Bitblast Core + CEC Core` module (`523` fns,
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

/-- Combined `523`-entry signature table matching `cecRawMod.fns` 1-to-1. -/
@[expose] def cecSigs : List SigEntry := (kissatSigs ++ bbCoreSigs) ++ cecCoreSigs

private theorem sub_l {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ a, x ∈ c := fun x hx => h x (List.mem_append_left b hx)

private theorem sub_r {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ b, x ∈ c := fun x hx => h x (List.mem_append_right a hx)

private theorem mem_take_append_left {α : Type _} {a b : List α} {n : Nat}
    (hlen : a.length ≤ n) {x : α} (hx : x ∈ a) : x ∈ (a ++ b).take n := by
  rw [List.take_append, List.take_of_length_le hlen]
  exact List.mem_append_left _ hx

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
  sub_r bb_prefix3_in_bbCore

theorem mem_bbCore_of_Aig : ∀ f ∈ Bitblast.Src.Aig.fns, f ∈ bbCoreFns :=
  sub_r (sub_l bb_prefix3_in_bbCore)

private theorem cec_self :
    ∀ f ∈ (((Header.cec_hdr_fns ++ AigStrash.cec_strash_fns) ++ ConeSat.cec_cone_fns) ++
      ConeSim.cec_sim_fns) ++ Driver.cec_driver_fns, f ∈ cecCoreFns :=
  fun _ hf => hf

theorem mem_cec_of_Driver : ∀ f ∈ Driver.cec_driver_fns, f ∈ cecCoreFns :=
  sub_r cec_self
private theorem cec_p3 : ∀ f ∈ ((Header.cec_hdr_fns ++ AigStrash.cec_strash_fns) ++
    ConeSat.cec_cone_fns) ++ ConeSim.cec_sim_fns, f ∈ cecCoreFns := sub_l cec_self
private theorem cec_p2 : ∀ f ∈ (Header.cec_hdr_fns ++ AigStrash.cec_strash_fns) ++
    ConeSat.cec_cone_fns, f ∈ cecCoreFns := sub_l cec_p3
theorem mem_cec_of_ConeSat : ∀ f ∈ ConeSat.cec_cone_fns, f ∈ cecCoreFns := sub_r cec_p2
private theorem cec_p1 : ∀ f ∈ Header.cec_hdr_fns ++ AigStrash.cec_strash_fns,
    f ∈ cecCoreFns := sub_l cec_p2
theorem mem_cec_of_AigStrash : ∀ f ∈ AigStrash.cec_strash_fns, f ∈ cecCoreFns :=
  sub_r cec_p1
theorem mem_cec_of_Header : ∀ f ∈ Header.cec_hdr_fns, f ∈ cecCoreFns :=
  sub_l cec_p1

/-- `findSigIdx` is preserved when appending additional signatures on the right. -/
theorem findSigIdx_append_left {target : SigEntry} {sigs2 : List SigEntry} :
    ∀ {sigs1 : List SigEntry} {idx res : Nat},
      findSigIdx target sigs1 idx = some res →
      findSigIdx target (sigs1 ++ sigs2) idx = some res
  | [], _, _, h => by cases h
  | s :: ss, idx, res, h => by
    dsimp only [List.cons_append, findSigIdx] at h ⊢
    cases hb : SigEntry.beq s target
    · rw [hb] at h; exact findSigIdx_append_left h
    · rw [hb] at h; exact h

mutual
/-- `compileU` is preserved when appending additional signatures on the right. -/
theorem compileU_sigs_append {sigs1 sigs2 : List SigEntry} :
    ∀ {Δ : List (List Ty)} {Γ : List Ty} {rs : List Ty} {tf : TFlat rs} {uf : UFlat},
      compileU sigs1 Δ Γ tf = some uf →
      compileU (sigs1 ++ sigs2) Δ Γ tf = some uf
  | _, _, _, .let_ op k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hop : compileOp _ op with
    | none => rw [hop] at h; cases h
    | some mk =>
      rw [hop] at h; dsimp only at h ⊢
      cases hk : compileU sigs1 _ _ k with
      | none => rw [hk] at h; cases h
      | some uk =>
        rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .load t a k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hsc : scalarMemCode t with
    | none => rw [hsc] at h; cases h
    | some nb =>
      cases ha : compileUArg _ i64 a with
      | none => rw [hsc, ha] at h; cases h
      | some ua =>
        rw [hsc, ha] at h; dsimp only at h ⊢
        cases hk : compileU sigs1 _ _ k with
        | none => rw [hk] at h; cases h
        | some uk =>
          rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .store v a k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hsc : scalarMemCode _ with
    | none => rw [hsc] at h; cases h
    | some nb =>
      cases hv : compileUArg _ _ v with
      | none => rw [hsc, hv] at h; cases h
      | some uv =>
        cases ha : compileUArg _ i64 a with
        | none => rw [hsc, hv, ha] at h; cases h
        | some ua =>
          rw [hsc, hv, ha] at h; dsimp only at h ⊢
          cases hk : compileU sigs1 _ _ k with
          | none => rw [hk] at h; cases h
          | some uk =>
            rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .call f bs args k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hidx : findSigIdx (f, _, bs) sigs1 0 with
    | none => rw [hidx] at h; cases h
    | some fnId =>
      cases ha : compileUArgs _ args with
      | none => rw [hidx, ha] at h; cases h
      | some uargs =>
        rw [hidx, ha] at h; rw [findSigIdx_append_left hidx]; dsimp only at h ⊢
        cases hk : compileU sigs1 _ _ k with
        | none => rw [hk] at h; cases h
        | some uk =>
          rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .jnz c t e, _, h => by
    dsimp only [compileU] at h ⊢
    cases hc : compileUArg _ .bool c with
    | none => rw [hc] at h; cases h
    | some uc =>
      cases ht : compileU sigs1 _ _ t with
      | none => rw [hc, ht] at h; cases h
      | some ut =>
        cases he : compileU sigs1 _ _ e with
        | none => rw [hc, ht, he] at h; cases h
        | some ue =>
          rw [hc, ht, he] at h
          rw [compileU_sigs_append ht, compileU_sigs_append he]
          exact h
  | _, _, _, .jump j args, _, h => h
  | _, _, _, .ret vs, _, h => h
  | _, _, _, .exit _ _, _, h => by cases h
  | _, _, _, .hlt, _, h => h
  | _, _, _, .group bodies k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hb : compileUBlocks sigs1 _ _ bodies [] with
    | none => rw [hb] at h; cases h
    | some ubs =>
      cases hk : compileU sigs1 _ _ k with
      | none => rw [hb, hk] at h; cases h
      | some uk =>
        rw [hb, hk] at h
        rw [compileUBlocks_sigs_append hb, compileU_sigs_append hk]
        exact h

theorem compileUBlocks_sigs_append {sigs1 sigs2 : List SigEntry} :
    ∀ {Δ : List (List Ty)} {Γ : List Ty} {rs : List Ty} {sig : List (List Ty)}
      {bodies : TBlocks rs sig} {acc ubs : List UFlat},
      compileUBlocks sigs1 Δ Γ bodies acc = some ubs →
      compileUBlocks (sigs1 ++ sigs2) Δ Γ bodies acc = some ubs
  | _, _, _, [], .nil, _, _, h => h
  | _, _, _, _ :: _, .cons b bs, acc, _, h => by
    change (match compileU sigs1 _ _ b with
      | some ub => compileUBlocks sigs1 _ _ bs (ub :: acc)
      | none => none) = some _ at h
    change (match compileU (sigs1 ++ sigs2) _ _ b with
      | some ub => compileUBlocks (sigs1 ++ sigs2) _ _ bs (ub :: acc)
      | none => none) = some _
    cases hb : compileU sigs1 _ _ b with
    | none => rw [hb] at h; cases h
    | some ub =>
      rw [hb] at h; rw [compileU_sigs_append hb]
      exact compileUBlocks_sigs_append h
end

/-- Lift any certified Kissat `UTblOkAt` leaf into `cecRawMod` / `cecSigs` in O(1)
without re-running `compileU`. -/
theorem utblOkAt_lift_kissat {fnId : Nat} {uf : UFlat}
    (hok : UTblOkAt kissatModule kissatSigs 0 fnId (.leaf uf)) :
    UTblOkAt cecRawMod cecSigs 0 fnId (.leaf uf) := by
  cases hok with
  | @leaf _ _ fn hmem hsig hwf hcomp =>
    have hlt : fnId < kissatSigs.length := by
      cases Nat.lt_or_ge fnId kissatSigs.length with
      | inl h => exact h
      | inr hge => rw [List.getElem?_eq_none hge] at hsig; cases hsig
    have hsig' : cecSigs[fnId]? = some fn.sig := by
      dsimp only [cecSigs]
      rw [List.append_assoc, List.getElem?_append_left hlt]
      exact hsig
    have hcomp' : compileU cecSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf := by
      dsimp only [cecSigs]
      rw [List.append_assoc]
      exact compileU_sigs_append hcomp
    exact .leaf (List.mem_append_left cecCoreFns (List.mem_append_left bbCoreFns hmem))
      hsig' hwf hcomp'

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
  have hmemB : fn ∈ bbCoreFns := hsub fn (List.mem_of_getElem? hget)
  .leaf (List.mem_append_left cecCoreFns (List.mem_append_right kissatModule.fns hmemB))
    hsig (bbCoreModule_wf fn hmemB) hcomp

/-- Certify one CEC Core leaf for `cecRawMod`. -/
theorem utbl_leaf_of_cec_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ cecCoreFns) (hget : xs[localIdx]? = some fn)
    (hsig : cecSigs[fnId]? = some fn.sig)
    (hcomp : compileU cecSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt cecRawMod cecSigs 0 fnId (.leaf uf) :=
  have hmemC : fn ∈ cecCoreFns := hsub fn (List.mem_of_getElem? hget)
  .leaf (List.mem_append_right (kissatModule.fns ++ bbCoreFns) hmemC)
    hsig (cecCoreFns_wf fn hmemC) hcomp

private theorem hDisjBBKissatBool :
    (bbCoreFns.map Fn.name).all
      (fun s => !(kissatModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

private theorem hDisjCecKissatBool :
    (cecCoreFns.map Fn.name).all
      (fun s => !(kissatModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

private theorem hDisjCecBBBool :
    (cecCoreFns.map Fn.name).all
      (fun s => !(bbCoreFns.map Fn.name).contains s) = true := by
  t_kernel_rfl

theorem bbCore_names_disj_kissat :
    ∀ s ∈ bbCoreFns.map Fn.name, s ∉ kissatModule.fns.map Fn.name := by
  intro s hs hk
  have h1 := List.all_eq_true.mp hDisjBBKissatBool s hs
  rw [List.contains_iff_mem.mpr hk] at h1; cases h1

theorem cecCore_names_disj_kissat :
    ∀ s ∈ cecCoreFns.map Fn.name, s ∉ kissatModule.fns.map Fn.name := by
  intro s hs hk
  have h1 := List.all_eq_true.mp hDisjCecKissatBool s hs
  rw [List.contains_iff_mem.mpr hk] at h1; cases h1

theorem cecCore_names_disj_bbCore :
    ∀ s ∈ cecCoreFns.map Fn.name, s ∉ bbCoreFns.map Fn.name := by
  intro s hs hb
  have h1 := List.all_eq_true.mp hDisjCecBBBool s hs
  rw [List.contains_iff_mem.mpr hb] at h1; cases h1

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
