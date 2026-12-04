/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
public import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.FlatLemmas

/-!
# Signatures, Prefix Membership & Kissat Leaf Lifting for `kbRawMod` (`Bitblast.NvCdcl.Sigs`)

Defines `kbRawMod := { fns := kissatModule.fns ++ bitblastModule.fns, externs := [], exits := [] }`,
`kbSigs := kissatSigs ++ bitblastSigs` (`485` entries), and proves `utblOkAt_lift_kissat` so all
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

public section

/-- Un-inlined linked `Kissat + Bitblast` module (`421 + 64 = 485` fns, `0` externs, `0` exits). -/
@[expose] def kbRawMod : Module :=
  { fns := kissatModule.fns ++ bitblastModule.fns, externs := [], exits := [] }

/-- Literal `64`-entry signature table matching `Bitblast.Src.Full.bitblastModule.fns` 1-to-1. -/
@[expose] def bitblastSigs : List SigEntry :=
  [("bv_read_u32", [i64, i64], [i32]), ("bv_count_atoms", [i64, i32], [i64]), ("bv_validate_node",
  [i64, i64, i32, i32, i32], [.bool]), ("bv_validate", [i64, i64], [.bool]), ("bv_hash_pair",
  [i32, i32], [i32]), ("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), ("bv_mk_and", [i64,
  i32, i32], [i32]), ("bv_aig_not", [i32], [i32]), ("bv_aig_or", [i64, i32, i32], [i32]),
  ("bv_aig_xor", [i64, i32, i32], [i32]), ("bv_aig_beq", [i64, i32, i32], [i32]), ("bv_aig_ite",
  [i64, i32, i32, i32], [i32]), ("bv_lits_mark", [i64], [i32]), ("bv_lits_release", [i64, i32],
  []), ("bv_lits_alloc", [i64, i32], [i32]), ("bv_coi_mark", [i64, i32], []), ("bv_dec_len",
  [i32], [i64]), ("bv_lit_bytes", [i32], [i64]), ("bv_write_dec", [i64, i32], [i64]),
  ("bv_write_lit", [i64, i32], [i64]), ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]),
  ("bv_write_clause_end", [i64], [i64]), ("bv_dimacs_write", [i64, i32], [.bool]), ("bv_slice_ok",
  [i64, i32, i32], [.bool]), ("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]),
  ("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_not", [i64, i32, i32], [i32]),
  ("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_and", [i64, i32, i32,
  i32], [i32]), ("bv_blast_or", [i64, i32, i32, i32], [i32]), ("bv_blast_xor", [i64, i32, i32,
  i32], [i32]), ("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), ("bv_blast_add", [i64, i32,
  i32, i32], [i32]), ("bv_blast_eq", [i64, i32, i32, i32], [i32]), ("bv_blast_ult", [i64, i32,
  i32, i32], [i32]), ("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), ("bv_copy_lits", [i64,
  i32, i32, i32], []), ("bv_blast_replicate", [i64, i32, i32, i32], [i32]), ("bv_blast_rotl",
  [i64, i32, i32, i32], [i32]), ("bv_blast_rotr", [i64, i32, i32, i32], [i32]), ("bv_blast_ashrc",
  [i64, i32, i32, i32], [i32]), ("bv_blast_reverse", [i64, i32, i32], [i32]),
  ("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), ("bv_blast_shl", [i64, i32, i32,
  i32, i32], [i32]), ("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_ashr", [i64,
  i32, i32, i32, i32], [i32]), ("bv_blast_mul", [i64, i32, i32, i32], [i32]), ("bv_blast_clz",
  [i64, i32, i32], [i32]), ("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]),
  ("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]), ("bv_blast_sub_with_borrow", [i64,
  i32, i32, i32, i32], [i32]), ("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]),
  ("bv_blast_udiv", [i64, i32, i32, i32], [i32]), ("bv_blast_umod", [i64, i32, i32, i32], [i32]),
  ("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), ("bv_blast_cpop_layer", [i64, i32,
  i32, i32, i32], [.bool]), ("bv_blast_cpop", [i64, i32, i32], [i32]), ("bv_eval_ops_core", [i64,
  i32], [.bool]), ("bv_eval_ops_shift_mul", [i64, i32], [.bool]), ("bv_eval_ops_div_cpop", [i64,
  i32], [.bool]), ("bv_eval_node", [i64, i32], [.bool]), ("bv_eval_program", [i64], [.bool]),
  ("bv_init_workspace", [i64, i64, i64, i64], [.bool]), ("bv_solve_bytes", [i64, i64, i64, i64,
  i64], [i64])]

/-- Combined `485`-entry signature table matching `kbRawMod.fns` 1-to-1. -/
@[expose] def kbSigs : List SigEntry := kissatSigs ++ bitblastSigs

private theorem sub_l {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ a, x ∈ c := fun x hx => h x (List.mem_append_left b hx)

private theorem sub_r {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ b, x ∈ c := fun x hx => h x (List.mem_append_right a hx)

private abbrev bpfx_0 := Src.Validate.fns
private abbrev bpfx_1 := bpfx_0 ++ Src.Aig.fns
private abbrev bpfx_2 := bpfx_1 ++ Src.Tseitin.fns
private abbrev bpfx_3 := bpfx_2 ++ Src.OpsCore.fns
private abbrev bpfx_4 := bpfx_3 ++ Src.OpsShiftMul.fns
private abbrev bpfx_5 := bpfx_4 ++ Src.OpsDivCpop.fns
private abbrev bpfx_6 := bpfx_5 ++ Src.Driver.fns

private theorem bbFns_self : ∀ f ∈ bpfx_6, f ∈ bitblastModule.fns :=
  fun _ hf => hf

theorem mem_of_Driver : ∀ f ∈ Src.Driver.fns, f ∈ bitblastModule.fns := sub_r bbFns_self
private theorem bprefix_5 : ∀ f ∈ bpfx_5, f ∈ bitblastModule.fns := sub_l bbFns_self
theorem mem_of_OpsDivCpop : ∀ f ∈ Src.OpsDivCpop.fns, f ∈ bitblastModule.fns := sub_r bprefix_5
private theorem bprefix_4 : ∀ f ∈ bpfx_4, f ∈ bitblastModule.fns := sub_l bprefix_5
theorem mem_of_OpsShiftMul : ∀ f ∈ Src.OpsShiftMul.fns, f ∈ bitblastModule.fns := sub_r bprefix_4
private theorem bprefix_3 : ∀ f ∈ bpfx_3, f ∈ bitblastModule.fns := sub_l bprefix_4
theorem mem_of_OpsCore : ∀ f ∈ Src.OpsCore.fns, f ∈ bitblastModule.fns := sub_r bprefix_3
private theorem bprefix_2 : ∀ f ∈ bpfx_2, f ∈ bitblastModule.fns := sub_l bprefix_3
theorem mem_of_Tseitin : ∀ f ∈ Src.Tseitin.fns, f ∈ bitblastModule.fns := sub_r bprefix_2
private theorem bprefix_1 : ∀ f ∈ bpfx_1, f ∈ bitblastModule.fns := sub_l bprefix_2
theorem mem_of_Aig : ∀ f ∈ Src.Aig.fns, f ∈ bitblastModule.fns := sub_r bprefix_1
theorem mem_of_Validate : ∀ f ∈ Src.Validate.fns, f ∈ bitblastModule.fns := sub_l bprefix_1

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

/-- Lift any certified Kissat `UTblOkAt` leaf into `kbRawMod` (`kbSigs = kissatSigs ++
bitblastSigs`) in O(1) without re-running `compileU`. -/
theorem utblOkAt_lift_kissat {fnId : Nat} {uf : UFlat}
    (hok : UTblOkAt kissatModule kissatSigs 0 fnId (.leaf uf)) :
    UTblOkAt kbRawMod kbSigs 0 fnId (.leaf uf) := by
  cases hok with
  | @leaf _ _ fn hmem hsig hwf hcomp =>
    have hlt : fnId < kissatSigs.length := by
      cases Nat.lt_or_ge fnId kissatSigs.length with
      | inl h => exact h
      | inr hge => rw [List.getElem?_eq_none hge] at hsig; cases hsig
    have hsig' : kbSigs[fnId]? = some fn.sig := by
      dsimp only [kbSigs]
      rw [List.getElem?_append_left hlt]
      exact hsig
    exact .leaf (List.mem_append_left bitblastModule.fns hmem) hsig' hwf
      (compileU_sigs_append hcomp)

/-- Certify one Bitblast `UTblOkAt` leaf for `kbRawMod` from `xs[localIdx]? = some fn` and a
kernel `compileU` check. -/
theorem utbl_leaf_of_bb_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ bitblastModule.fns)
    (hget : xs[localIdx]? = some fn)
    (hsig : kbSigs[fnId]? = some fn.sig)
    (hcomp : compileU kbSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt kbRawMod kbSigs 0 fnId (.leaf uf) :=
  have hmemBB : fn ∈ bitblastModule.fns := hsub fn (List.mem_of_getElem? hget)
  .leaf (List.mem_append_right kissatModule.fns hmemBB) hsig (bitblastModule_wf fn hmemBB) hcomp

private theorem hDisjBBKissatBool :
    (bitblastModule.fns.map Fn.name).all
      (fun s => !(kissatModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

/-- Every Bitblast function name is disjoint from `kissatModule.fns`. -/
theorem bb_names_disj_kissat :
    ∀ s ∈ bitblastModule.fns.map Fn.name, s ∉ kissatModule.fns.map Fn.name := by
  intro s hs hk
  have h1 := List.all_eq_true.mp hDisjBBKissatBool s hs
  rw [List.contains_iff_mem.mpr hk] at h1
  cases h1

/-- Canonical `Fn` entry for `"bv_solve_bytes"` in `Bitblast.Src.Full.bitblastModule`. -/
@[expose] def bvCdclSolveBytesFn : Fn :=
  ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], Src.Driver.bv_solve_bytes_body⟩

theorem bvCdclSolveBytesFn_mem_bb : bvCdclSolveBytesFn ∈ bitblastModule.fns :=
  mem_of_Driver bvCdclSolveBytesFn
    (List.mem_of_getElem? (rfl : Src.Driver.fns[6]? = some bvCdclSolveBytesFn))

theorem bvCdclSolveBytesFn_mem_kbRaw : bvCdclSolveBytesFn ∈ kbRawMod.fns :=
  List.mem_append_right kissatModule.fns bvCdclSolveBytesFn_mem_bb

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
