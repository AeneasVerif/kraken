/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
public import LeanQbe.T.Examples.Arisca.WasmFull.Link
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Wasm.HostGuestLink

/-!
# Target-Generic Guest Link & Concrete Non-Vacuity (`Bitblast.Proofs.AriscaFull`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`, `0` `sorry`,
`0` `public section`, `0` legacy `Proof.*` imports) end-to-end verification for `baHostMod`:
1. `baHostMod_ok : ModuleOk baFullEnv baHostMod` composing `hostAriscaFullMod_ok` (`47` fns) +
   `Bitblast` core `SegCert`s (`Validate`, `Aig`, `Tseitin`, `OpsCore`, `OpsShiftMul`, `OpsDivCpop`,
   `Driver.fns.take 6`, `63` fns) + `Proofs.ArtSolver.cert` (`4` fns) + `wasmSolveAigSpec` extern.
2. Target-generic `T.FnSpec` guest link (`linked_certScc_bv_arisca_fnSpec`) and machine-level
   `Eventually` UNSAT extractor (`linked_bv_arisca_unsat_of_fnSpec`) mirroring
   `Arisca.WasmFull.Link`.
3. Concrete `Mem 64` non-vacuity witness for `bv_solve_bytes_arisca` on valid miter
   `!(0#1 = 0#1)` (`bv_solve_bytes_arisca_nv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc LeanQbe.T.ProofUtil
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

/-! ## 1. Canonical `baFullSpecTable`, `baFullEnv`, and `baHostMod_ok` -/

/-- Defined specification rows matching `Split.bbCoreFns` (`63` fns). -/
@[expose] public def baCoreDefinedSpecs : List SpecEntry :=
  Bitblast.Spec.Validate.specs ++ Bitblast.Spec.Aig.specs ++ Bitblast.Spec.Tseitin.specs ++
  Bitblast.Spec.OpsCore.specs ++ Bitblast.Spec.OpsShiftMul.specs ++
  Bitblast.Spec.OpsDivCpop.specs ++ (Bitblast.Spec.Driver.specs.take 6)

/-- Complete `115`-row specification table for `baHostMod` (`114` defined + `1` Wasm extern). -/
@[expose] public def baFullSpecTable : List SpecEntry :=
  (fullSpecTable.take 47) ++ baCoreDefinedSpecs ++ Bitblast.Spec.ArtSolver.specs ++
  [fullSpecTable[47]'(by decide)]

/-- Closed canonical `Env` for `baHostMod`. -/
@[expose] public def baFullEnv : Env := Env.ofTable baFullSpecTable

public theorem baFullSpecTable_length : baFullSpecTable.length = 115 := rfl

public theorem baFullSpecTable_nodup : (baFullSpecTable.map SpecEntry.name).Nodup := by
  show ([ "ar_rd32", "ar_next_word", "ar_aalloc", "u64_mul128", "ar_cmul", "ar_cadd", "ar_csub",
    "ar_cneg", "ar_cfrom_small", "ar_cpow2", "ar_pnum", "ar_pch", "ar_pvarint", "ar_parse_aig",
    "ar_parse_art_header_and_tables", "ar_mcmp", "ar_mhas_from", "ar_sigbit", "ar_msig",
    "ar_mvanish", "ar_munion", "ar_compact", "ar_sort_combine", "ar_gallop", "ar_merge_products",
    "ar_apply", "ar_add_q", "ar_build_sp0", "ar_load_rule", "ar_store_rule", "ar_build_R",
    "ar_ttsim", "ar_dzero", "ar_dlit", "ar_dmul", "ar_daxpy", "ar_dcanon", "ar_install_rule",
    "ar_mask6", "ar_do_gate", "ar_do_cone", "ar_setup_dynamic", "arisca_check_aig",
    "ar_check_main", "arisca_check_bytes", "arisca_full_solve_and_check_aig",
    "arisca_full_solve_and_check_bytes",
    "bv_read_u32", "bv_count_atoms", "bv_validate_node", "bv_validate",
    "bv_hash_pair", "bv_aig_init", "bv_mk_and", "bv_aig_not", "bv_aig_or", "bv_aig_xor",
    "bv_aig_beq", "bv_aig_ite", "bv_lits_mark", "bv_lits_release", "bv_lits_alloc",
    "bv_coi_mark", "bv_dec_len", "bv_lit_bytes", "bv_write_dec", "bv_write_lit",
    "bv_write_dimacs_hdr", "bv_write_clause_end", "bv_dimacs_write",
    "bv_slice_ok", "bv_blast_extract", "bv_blast_append", "bv_blast_not",
    "bv_blast_bin_bitwise", "bv_blast_and", "bv_blast_or", "bv_blast_xor",
    "bv_full_adder_carry", "bv_blast_add", "bv_blast_eq", "bv_blast_ult", "bv_blast_get_lsb_d",
    "bv_copy_lits", "bv_blast_replicate", "bv_blast_rotl", "bv_blast_rotr",
    "bv_blast_ashrc", "bv_blast_reverse", "bv_blast_shift_var", "bv_blast_shl",
    "bv_blast_ushr", "bv_blast_ashr", "bv_blast_mul", "bv_blast_clz",
    "bv_blast_ite_into", "bv_blast_ite_slice", "bv_blast_sub_with_borrow",
    "bv_blast_udiv_umod", "bv_blast_udiv", "bv_blast_umod", "bv_blast_add_into",
    "bv_blast_cpop_layer", "bv_blast_cpop",
    "bv_eval_ops_core", "bv_eval_ops_shift_mul", "bv_eval_ops_div_cpop",
    "bv_eval_node", "bv_eval_program", "bv_init_workspace",
    "bv_check_miter_root", "bv_eval_miter_with_retry", "bv_fill_miter_olit",
    "bv_solve_bytes_arisca", "arisca_wasm_solve_aig" ] : List String).Nodup
  decide

public theorem baFullSpecTable_noExit : ∀ e ∈ baFullSpecTable, e.noExit = true := by
  intro e he
  simp only [baFullSpecTable, baCoreDefinedSpecs] at he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact fullSpecTable_noExit e (List.mem_of_mem_take h1a)
      · rcases List.mem_append.mp h1b with ha | hb
        · rcases List.mem_append.mp ha with ha1 | ha2
          · rcases List.mem_append.mp ha1 with ha11 | ha12
            · rcases List.mem_append.mp ha11 with ha111 | ha112
              · rcases List.mem_append.mp ha111 with ha1111 | ha1112
                · rcases List.mem_append.mp ha1111 with hval | haig
                  · exact List.all_eq_true.mp Bitblast.Spec.Validate.specs_noExit e hval
                  · exact List.all_eq_true.mp Bitblast.Spec.Aig.specs_noExit e haig
                · exact List.all_eq_true.mp Bitblast.Spec.Tseitin.specs_noExit e ha1112
              · exact List.all_eq_true.mp Bitblast.Spec.OpsCore.specs_noExit e ha112
            · exact List.all_eq_true.mp Bitblast.Spec.OpsShiftMul.specs_noExit e ha12
          · exact List.all_eq_true.mp Bitblast.Spec.OpsDivCpop.specs_noExit e ha2
        · exact List.all_eq_true.mp Bitblast.Spec.Driver.specs_noExit e (List.mem_of_mem_take hb)
    · exact List.all_eq_true.mp Bitblast.Spec.ArtSolver.specs_noExit e h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact fullSpecTable_noExit _ (List.getElem_mem _)

public theorem baFullEnv_noExit :
    ∀ f as bs xs m Q X X', baFullEnv f as bs xs m Q X → baFullEnv f as bs xs m Q X' :=
  Env.ofTable_noExit baFullSpecTable_noExit

public theorem baFullEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : baFullSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → baFullEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) baFullSpecTable_nodup (hno xs m Q X h)

private theorem env_ofTable_sub {t1 t2 : List SpecEntry}
    (hsub : ∀ e ∈ t1, e ∈ t2) (hnd2 : (t2.map SpecEntry.name).Nodup) :
    (Env.ofTable t1).le (Env.ofTable t2) := by
  intro f as bs xs m Q X h
  induction t1 with
  | nil => exact h.elim
  | cons e es ih =>
    rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, hrest⟩
    · exact Env.ofTable_of_mem (hsub e List.mem_cons_self) hnd2 heff
    · exact ih (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hrest

private theorem env_ofTable_not_mem {tbl : List SpecEntry} {f : Sym}
    (hf : f ∉ tbl.map SpecEntry.name) {as bs xs m Q X} :
    Env.ofTable tbl f as bs xs m Q X → False := by
  induction tbl with
  | nil => exact False.elim
  | cons x xs' ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    intro h
    rcases h with ⟨h', _⟩ | ⟨_, hrest⟩
    · exact absurd h'.1.symm hf.1
    · exact ih hf.2 hrest

private theorem env_ofTable_inv {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl e.name as bs xs m Q X) :
    ∃ (ha : e.as = as) (hb : e.rs = bs), e.cast ha hb xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons x xs' ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨⟨_, ha, hb⟩, hc⟩ | ⟨_, hrest⟩
      · exact ⟨ha, hb, hc⟩
      · exact False.elim (env_ofTable_not_mem hnd.1 hrest)
    · rcases h with ⟨⟨hn, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd (hn ▸ List.mem_map_of_mem hmem) hnd.1
      · exact ih hmem hnd.2 hrest

private theorem fullSpecTable_mem_ba (e : SpecEntry) (he : e ∈ fullSpecTable) :
    e ∈ baFullSpecTable := by
  have hlen : fullSpecTable.length = 48 := by decide
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  by_cases hlt : i < 47
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
  · have hi47 : i = 47 := by omega
    subst hi47
    exact List.mem_append_right _ List.mem_cons_self

private theorem fullEnv_le_baFullEnv : fullEnv.le baFullEnv :=
  env_ofTable_sub fullSpecTable_mem_ba baFullSpecTable_nodup

mutual
private theorem expr_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed₁ exits → e.callsOk allowed₂ exits
  | .let_ _ k, h => expr_callsOk_mono hsub (k (Tup.units _)) h
  | .load _ _ k, h => expr_callsOk_mono hsub (k ()) h
  | .store _ _ k, h => expr_callsOk_mono hsub k h
  | .call _ _ k, h => ⟨hsub _ h.1, expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩
  | .jnz _ t e, h => ⟨expr_callsOk_mono hsub t h.1, expr_callsOk_mono hsub e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bodies k, h =>
      ⟨blocks_callsOk_mono hsub (bodies (Tup.units _)) h.1,
       expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩

private theorem blocks_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed₁ exits → bs.callsOk allowed₂ exits
  | _, .nil, _ => trivial
  | _, .cons b bs, h =>
      ⟨expr_callsOk_mono hsub (b (Tup.units _)) h.1, blocks_callsOk_mono hsub bs h.2⟩
end

private theorem fn_callsOk_of_checkAcyclic {M : Module} (hacyc : M.checkAcyclic = true)
    {f : Fn} (hf : f ∈ M.fns) : f.callsOk M.sigs M.exits := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  have hpre := Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig) [] M.fns
    pre f post hacyc.2 hsplit
  simp only [List.nil_append] at hpre
  refine expr_callsOk_mono (fun s hs => ?_) _ hpre
  rw [Module.sigs]
  rcases List.mem_append.mp hs with h1 | h2
  · exact List.mem_append_left _
      (by rw [hsplit, List.map_append]; exact List.mem_append_left _ h1)
  · exact List.mem_append_right _ h2

private theorem tableImpl_hostAriscaFullMod_aux :
    ∀ (pre fs : List Fn) (rows : List SpecEntry),
      hostAriscaFullMod.fns = pre ++ fs →
      rows.map SpecEntry.sig = fs.map Fn.sig →
      (∀ e ∈ rows, e ∈ fullSpecTable) →
      TableImpl baFullEnv fs rows
  | _, [], [], _, _, _ => trivial
  | _, [], _ :: _, _, hsig, _ => by simp at hsig
  | _, _ :: _, [], _, hsig, _ => by simp at hsig
  | pre, f :: fs, r :: rows, hsplit, hsig, hmem => by
    simp only [List.map_cons, List.cons.injEq] at hsig
    obtain ⟨hs0, hsrest⟩ := hsig
    rcases r with ⟨rname, ras, rrs, rspec, rno⟩
    rcases f with ⟨fname, fas, frs, fbody⟩
    simp only [SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hs0
    rcases hs0 with ⟨rfl, rfl, rfl⟩
    have hr_in : SpecEntry.mk rname ras rrs rspec rno ∈ fullSpecTable :=
      hmem _ List.mem_cons_self
    have hfn := hostAriscaFullMod_ok.fnsOk pre ⟨rname, ras, rrs, fbody⟩ fs hsplit
    refine ⟨⟨⟨rfl, rfl, rfl⟩, fun xs m Q X hsp => ?_⟩,
      tableImpl_hostAriscaFullMod_aux (pre ++ [⟨rname, ras, rrs, fbody⟩]) fs rows
        (by rw [hsplit, List.append_assoc]; rfl) hsrest
        (fun e he => hmem e (List.mem_cons_of_mem _ he))⟩
    have hfull : fullEnv rname ras rrs xs m Q X :=
      Env.ofTable_of_mem hr_in fullSpecTable_nodup hsp
    have hwp_full := hfn.2.2 xs m Q X hfull
    exact wp_env_agree_of_callsOk
      (hfn.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units ras))
      hfn.2.1 (fun g as bs _ xs' m' P' E' hg => fullEnv_le_baFullEnv g as bs xs' m' P' E' hg)
      m hwp_full

private theorem tableImpl_hostAriscaFullMod :
    TableImpl baFullEnv hostAriscaFullMod.fns (fullSpecTable.take 47) :=
  tableImpl_hostAriscaFullMod_aux [] hostAriscaFullMod.fns (fullSpecTable.take 47) rfl
    (by decide) (fun e he => List.mem_of_mem_take he)

private theorem smBvBlastAddSpec_refines_opsCore
    {xs : Tup Val [i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : smBvBlastAddSpec xs m Q X) : bvBlastAddSpec xs m Q X := by
  rcases xs with ⟨hPtr, aOff, bOff, w, ⟨⟩⟩
  rcases h with ⟨hdr, g, aw, ht, lp, R, haig, hlp_eq, hreq, hwf, hm, hQ⟩
  obtain ⟨hoom0, _, hsA, hsB⟩ := hreq rfl
  obtain ⟨hwfA, hwfB⟩ := hwf hoom0 rfl hsA hsB
  refine ⟨hdr, g, aw, ht, lp, R, haig, Nat.le_of_eq hlp_eq.symm, fun _ _ _ =>
    ⟨fun j hj => by rw [haig.aig_len_eq]; exact hwfA j hj,
     fun j hj => by rw [haig.aig_len_eq]; exact hwfB j hj⟩, hm, ?_⟩
  intro ret hdr' g' aw' ht' lp' m' hfr hext _ haig' hlp' hpres hlits_le _ hlcap' _ _ hok_r hoom_r
    hm'
  refine hQ ret hdr' g' aw' ht' lp' m' hfr hext haig' hlp' hlits_le hlcap' hpres
    (fun hbad => by
      rcases hbad with h1 | h2 | h3 | h4
      · exact absurd hoom0 h1
      · cases h2
      · rw [hsA] at h3; cases h3
      · rw [hsB] at h4; cases h4)
    hoom_r
    (fun hz => by
      obtain ⟨h0, h1, h2, _, hret, hlen, hwf', hsd⟩ := hok_r hz
      exact ⟨h0, rfl, h1, h2, hret, hlen,
        fun j hj => by rw [← haig'.aig_len_eq]; exact hwf' j hj, hsd⟩)
    hm'

private theorem ba_sliceBoundsOk_sum {hdr : BVHdrState} {off w : BitVec 32}
    (h : sliceBoundsOk hdr off w = true) :
    hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧ (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      off.toNat + w.toNat ≤ hdr.lits_len.toNat := by
  simp only [sliceBoundsOk, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, by omega⟩

private theorem ba_sliceBoundsOk_of_parts {hdr : BVHdrState} {off w : BitVec 32}
    (h1 : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat) (h2 : 0 < w.toNat → hdr.lits_ptr ≠ 0#64)
    (h3 : off.toNat + w.toNat ≤ hdr.lits_len.toNat) : sliceBoundsOk hdr off w = true := by
  simp only [sliceBoundsOk, decide_eq_true_eq]
  exact ⟨h1, h2, by omega, by omega⟩

private theorem dcBvBlastEqSpec_refines_opsCore
    {xs : Tup Val [i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : Bitblast.Spec.OpsDivCpop.bvBlastEqSpec xs m Q X) : bvBlastEqSpec xs m Q X := by
  rcases xs with ⟨hPtr, aOff, bOff, w, ⟨⟩⟩
  rcases h with ⟨hdr, g, aw, ht, lp, R, haig, hcap_le, hlen_cap, hwf, hm, hQ⟩
  refine ⟨hdr, g, aw, ht, lp, R, haig, Nat.le_trans hlen_cap hcap_le,
    fun h0 hsA hsB => by
      obtain ⟨hlc, hptr, ha_s⟩ := ba_sliceBoundsOk_sum hsA
      obtain ⟨_, _, hb_s⟩ := ba_sliceBoundsOk_sum hsB
      obtain ⟨hwfA, hwfB⟩ := hwf h0 hlc hptr ha_s hb_s
      exact ⟨hwfA.2, hwfB.2⟩, hm, ?_⟩
  intro ret hdr' g' aw' ht' m' hfr hext hsz haig' hoom_pr hbound hok_r hoom_r hm'
  refine hQ ret hdr' g' aw' ht' m' hfr hext hsz haig' hoom_pr
    (fun h0 hlc hptr ha_s hb_s hc hg =>
      hbound h0 (ba_sliceBoundsOk_of_parts hlc hptr ha_s)
        (ba_sliceBoundsOk_of_parts hlc hptr hb_s) hc hg)
    hoom_r
    (fun hz => by
      obtain ⟨h0, hsA, hsB, hret_lt, hev⟩ := hok_r hz
      obtain ⟨hlc, hptr, ha_s⟩ := ba_sliceBoundsOk_sum hsA
      obtain ⟨_, _, hb_s⟩ := ba_sliceBoundsOk_sum hsB
      refine ⟨h0, hlc, hptr, ha_s, hb_s, hret_lt, fun ρ => ?_⟩
      rw [hev ρ]
      by_cases hall : ∀ j < w.toNat,
          g.evalLit ρ (UInt32.ofBitVec (lp.getD (aOff.toNat + j) 0#32)) =
            g.evalLit ρ (UInt32.ofBitVec (lp.getD (bOff.toNat + j) 0#32))
      · have hveq : Bitblast.Spec.OpsDivCpop.sliceVal g ρ lp aOff.toNat w.toNat =
            Bitblast.Spec.OpsDivCpop.sliceVal g ρ lp bOff.toNat w.toNat := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [Bitblast.Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj,
            Bitblast.Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj]
          exact hall j hj
        rw [decide_eq_true hall, decide_eq_true hveq]
      · have hvne : Bitblast.Spec.OpsDivCpop.sliceVal g ρ lp aOff.toNat w.toNat ≠
            Bitblast.Spec.OpsDivCpop.sliceVal g ρ lp bOff.toNat w.toNat :=
          fun heq => hall fun j hj => by
            have := congrArg (fun v => v.getLsbD j) heq
            rwa [Bitblast.Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj,
              Bitblast.Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj] at this
        rw [decide_eq_false hall, decide_eq_false hvne])
    hm'

private theorem baFullEnv_sat_tbl {tbl : List SpecEntry}
    (hsub : ∀ e ∈ tbl, e ∈ baFullSpecTable) : baFullEnv.Sat tbl :=
  Env.Sat.ofTable baFullSpecTable_nodup hsub

private theorem tableImpl_append_trailing {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ =>
    ⟨h, tableImpl_append_trailing (Nat.succ.inj hl) t⟩

private theorem baFullEnv_sat_opsShiftMul_deps :
    baFullEnv.Sat Proofs.OpsShiftMul.deps := by
  intro e he
  simp only [Proofs.OpsShiftMul.deps, Proofs.Lib.opsShiftMulExternSpecTable, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact baFullEnv_row_at 53 _
  · exact baFullEnv_row_at 55 _
  · exact baFullEnv_row_at 58 _
  · exact baFullEnv_row_at 59 _
  · exact baFullEnv_row_at 60 _
  · exact baFullEnv_row_at 61 _
  · exact baFullEnv_row_at 70 _
  · intro xs m Q X h
    dsimp only [SpecEntry.eff] at h
    exact baFullEnv_row_at 79 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs)
      xs m Q X (smBvBlastAddSpec_refines_opsCore h)

private theorem baFullEnv_sat_opsDivCpop_deps :
    baFullEnv.Sat Proofs.OpsDivCpop.deps := by
  intro e he
  simp only [Proofs.OpsDivCpop.deps, Proofs.Lib.OpsDivCpop.opsDivCpopDeps, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact baFullEnv_row_at 53 _
  · exact baFullEnv_row_at 54 _
  · exact baFullEnv_row_at 55 _
  · exact baFullEnv_row_at 56 _
  · exact baFullEnv_row_at 58 _
  · exact baFullEnv_row_at 59 _
  · exact baFullEnv_row_at 60 _
  · exact baFullEnv_row_at 61 _
  · intro xs m Q X h
    dsimp only [SpecEntry.eff] at h
    exact baFullEnv_row_at 70 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · intro xs m Q X h
    dsimp only [SpecEntry.eff] at h
    exact baFullEnv_row_at 80 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs)
      xs m Q X (dcBvBlastEqSpec_refines_opsCore h)

private theorem baFullEnv_row_old {overNames : List Sym} {Γnew : Env}
    (i : Nat) (e : SpecEntry)
    (hi : baFullSpecTable[i]? = some e := by rfl)
    (hout : e.name ∉ overNames := by decide) :
    (Env.override overNames Γnew baFullEnv).Has e.name e.eff :=
  Env.Has.override_old (Γ := baFullEnv)
    (fun _ _ _ _ hs => Env.ofTable_of_mem (List.mem_of_getElem? hi) baFullSpecTable_nodup hs)
    hout

private theorem tableImpl_driver6 :
    TableImpl baFullEnv (Src.Driver.fns.take 6) (Bitblast.Spec.Driver.specs.take 6) := by
  let kissatRow : SpecEntry :=
    ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], kissatSolveBytesUnsatSpec, true⟩
  let solveRow : SpecEntry :=
    ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], bvSolveBytesSpec, true⟩
  let overTbl : List SpecEntry := [kissatRow, solveRow]
  let overNames : List Sym := ["kissat_solve_bytes", "bv_solve_bytes"]
  let Γk : Env := Env.override overNames (Env.ofTable overTbl) baFullEnv
  have hOverNd : (overTbl.map SpecEntry.name).Nodup := by decide
  have hSatK : Γk.Sat Proofs.Driver.deps := by
    intro e he
    simp only [Proofs.Driver.deps, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact baFullEnv_row_old 47 _
    · exact baFullEnv_row_old 48 _
    · exact baFullEnv_row_old 50 _
    · exact baFullEnv_row_old 52 _
    · exact baFullEnv_row_old 53 _
    · exact baFullEnv_row_old 54 _
    · exact baFullEnv_row_old 55 _
    · exact baFullEnv_row_old 56 _
    · exact baFullEnv_row_old 57 _
    · exact baFullEnv_row_old 58 _
    · exact baFullEnv_row_old 61 _
    · exact baFullEnv_row_old 62 _
    · exact baFullEnv_row_old 69 _
    · exact baFullEnv_row_old 71 _
    · exact baFullEnv_row_old 72 _
    · exact baFullEnv_row_old 73 _
    · exact baFullEnv_row_old 75 _
    · exact baFullEnv_row_old 76 _
    · exact baFullEnv_row_old 77 _
    · exact baFullEnv_row_old 79 _
    · exact baFullEnv_row_old 80 _
    · exact baFullEnv_row_old 81 _
    · exact baFullEnv_row_old 82 _
    · exact baFullEnv_row_old 84 _
    · exact baFullEnv_row_old 85 _
    · exact baFullEnv_row_old 86 _
    · exact baFullEnv_row_old 87 _
    · exact baFullEnv_row_old 88 _
    · exact baFullEnv_row_old 90 _
    · exact baFullEnv_row_old 91 _
    · exact baFullEnv_row_old 92 _
    · exact baFullEnv_row_old 93 _
    · exact baFullEnv_row_old 94 _
    · exact baFullEnv_row_old 99 _
    · exact baFullEnv_row_old 100 _
    · exact baFullEnv_row_old 103 _
    · intro xs m Q X hs
      exact (Env.override_pos List.mem_cons_self).mpr
        (Env.ofTable_of_mem List.mem_cons_self hOverNd hs)
  have hOwnK : Γk.Sat Bitblast.Spec.Driver.specs := by
    intro e he
    simp only [Bitblast.Spec.Driver.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact baFullEnv_row_old 104 _
    · exact baFullEnv_row_old 105 _
    · exact baFullEnv_row_old 106 _
    · exact baFullEnv_row_old 107 _
    · exact baFullEnv_row_old 108 _
    · exact baFullEnv_row_old 109 _
    · intro xs m Q X hs
      exact (Env.override_pos (List.mem_cons_of_mem _ List.mem_cons_self)).mpr
        (Env.ofTable_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hOverNd hs)
  have hSeg := Proofs.Driver.cert Γk hSatK hOwnK
  have hDrop : ∀ {f : Fn} {e : SpecEntry}, f ∈ Split.bbCoreFns → f.Wf →
      SpecEntry.Impl Γk f e → SpecEntry.Impl baFullEnv f e := by
    intro f e hf hwf ⟨hsig, hwp⟩
    refine ⟨hsig, fun xs m Q X hs => ?_⟩
    have hcalls := fn_callsOk_of_checkAcyclic Split.bbCoreModule_checkAcyclic hf
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as))
      hcalls (fun g as bs hg xs' m' P' E' hΓ => ?_) m (hwp xs m Q X hs)
    have hg_not_over : g ∉ overNames := by
      intro hmem
      have hname_in : g ∈ Split.bbCoreFns.map Fn.name := by
        rw [Module.sigs, Split.bbCoreModule] at hg
        simp only [List.map_nil, List.append_nil, List.mem_map] at hg
        obtain ⟨fn', hfn', heq⟩ := hg
        exact List.mem_map.mpr ⟨fn', hfn', congrArg Prod.fst heq⟩
      simp only [overNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact absurd hname_in (by decide)
      · exact absurd hname_in (by decide)
    exact (Env.override_neg hg_not_over).mp hΓ
  have hbb_mem : ∀ f ∈ Src.Driver.fns.take 6, f ∈ Split.bbCoreFns := fun f hf => by
    have hCoreEq : Split.bbCoreFns = Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
        OpsShiftMul.fns ++ OpsDivCpop.fns ++ Src.Driver.fns.take 6 := by rfl
    rw [hCoreEq]
    exact List.mem_append_right _ hf
  have hwf6 : ∀ f ∈ Src.Driver.fns.take 6, f.Wf := fun f hf =>
    Split.bbCoreModule_wf f (hbb_mem f hf)
  simp only [Src.Driver.fns, Src.Driver.driver_fns, Bitblast.Spec.Driver.specs, List.take]
    at hSeg ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _⟩ := hSeg
  refine ⟨hDrop (hbb_mem _ (by simp [Src.Driver.fns, Src.Driver.driver_fns]))
      (hwf6 _ (by simp [Src.Driver.fns, Src.Driver.driver_fns])) h0,
    hDrop (hbb_mem _ (by simp [Src.Driver.fns, Src.Driver.driver_fns]))
      (hwf6 _ (by simp [Src.Driver.fns, Src.Driver.driver_fns])) h1,
    hDrop (hbb_mem _ (by simp [Src.Driver.fns, Src.Driver.driver_fns]))
      (hwf6 _ (by simp [Src.Driver.fns, Src.Driver.driver_fns])) h2,
    hDrop (hbb_mem _ (by simp [Src.Driver.fns, Src.Driver.driver_fns]))
      (hwf6 _ (by simp [Src.Driver.fns, Src.Driver.driver_fns])) h3,
    hDrop (hbb_mem _ (by simp [Src.Driver.fns, Src.Driver.driver_fns]))
      (hwf6 _ (by simp [Src.Driver.fns, Src.Driver.driver_fns])) h4,
    hDrop (hbb_mem _ (by simp [Src.Driver.fns, Src.Driver.driver_fns]))
      (hwf6 _ (by simp [Src.Driver.fns, Src.Driver.driver_fns])) h5, trivial⟩

private theorem baFullEnv_sat_artSolver_deps :
    baFullEnv.Sat Proofs.ArtSolver.deps := by
  intro e he
  simp only [Proofs.ArtSolver.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact baFullEnv_row_at 47 _
  · exact baFullEnv_row_at 50 _
  · exact baFullEnv_row_at 109 _
  · exact baFullEnv_row_at 108 _
  · exact baFullEnv_row_at 45 _

private theorem tableImpl_artSolver :
    TableImpl baFullEnv artSolverFns
      (Bitblast.Spec.ArtSolver.specs ++ [fullSpecTable[47]'(by decide)]) := by
  have hSat : baFullEnv.Sat Bitblast.Spec.ArtSolver.specs := baFullEnv_sat_tbl fun e he => by
    simp only [Bitblast.Spec.ArtSolver.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact List.mem_of_getElem? (i := 110) rfl
    · exact List.mem_of_getElem? (i := 111) rfl
    · exact List.mem_of_getElem? (i := 112) rfl
    · exact List.mem_of_getElem? (i := 113) rfl
  exact tableImpl_append_trailing (by rfl)
    (Proofs.ArtSolver.cert baFullEnv baFullEnv_sat_artSolver_deps hSat)

private theorem baHostMod_tableImpl :
    TableImpl baFullEnv baHostMod.fns baFullSpecTable := by
  have hVal : TableImpl baFullEnv Src.Validate.fns Bitblast.Spec.Validate.specs :=
    Proofs.Validate.cert baFullEnv (Env.Sat.nil _) (baFullEnv_sat_tbl fun e he => by
      simp only [Bitblast.Spec.Validate.specs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact List.mem_of_getElem? (i := 47) rfl
      · exact List.mem_of_getElem? (i := 48) rfl
      · exact List.mem_of_getElem? (i := 49) rfl
      · exact List.mem_of_getElem? (i := 50) rfl)
  have hAig : TableImpl baFullEnv Src.Aig.fns Bitblast.Spec.Aig.specs :=
    Proofs.Aig.cert baFullEnv (Env.Sat.nil _) (baFullEnv_sat_tbl fun e he => by
      simp only [Bitblast.Spec.Aig.specs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_of_getElem? (i := 51) rfl
      · exact List.mem_of_getElem? (i := 52) rfl
      · exact List.mem_of_getElem? (i := 53) rfl
      · exact List.mem_of_getElem? (i := 54) rfl
      · exact List.mem_of_getElem? (i := 55) rfl
      · exact List.mem_of_getElem? (i := 56) rfl
      · exact List.mem_of_getElem? (i := 57) rfl
      · exact List.mem_of_getElem? (i := 58) rfl
      · exact List.mem_of_getElem? (i := 59) rfl
      · exact List.mem_of_getElem? (i := 60) rfl
      · exact List.mem_of_getElem? (i := 61) rfl)
  have hTseitin : TableImpl baFullEnv Src.Tseitin.fns Bitblast.Spec.Tseitin.specs :=
    Proofs.Tseitin.cert baFullEnv (Env.Sat.nil _) (baFullEnv_sat_tbl fun e he => by
      simp only [Bitblast.Spec.Tseitin.specs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_of_getElem? (i := 62) rfl
      · exact List.mem_of_getElem? (i := 63) rfl
      · exact List.mem_of_getElem? (i := 64) rfl
      · exact List.mem_of_getElem? (i := 65) rfl
      · exact List.mem_of_getElem? (i := 66) rfl
      · exact List.mem_of_getElem? (i := 67) rfl
      · exact List.mem_of_getElem? (i := 68) rfl
      · exact List.mem_of_getElem? (i := 69) rfl)
  have hOpsCoreDeps : baFullEnv.Sat Proofs.OpsCore.deps := baFullEnv_sat_tbl fun e he => by
    simp only [Proofs.OpsCore.deps, Proofs.OpsCore.opsCoreAigExternSpecs, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_of_getElem? (i := 53) rfl
    · exact List.mem_of_getElem? (i := 54) rfl
    · exact List.mem_of_getElem? (i := 55) rfl
    · exact List.mem_of_getElem? (i := 56) rfl
    · exact List.mem_of_getElem? (i := 57) rfl
    · exact List.mem_of_getElem? (i := 61) rfl
  have hOpsCore : TableImpl baFullEnv Src.OpsCore.fns Bitblast.Spec.OpsCore.specs :=
    Proofs.OpsCore.cert baFullEnv hOpsCoreDeps (baFullEnv_sat_tbl fun e he => by
      simp only [Bitblast.Spec.OpsCore.specs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_of_getElem? (i := 70) rfl
      · exact List.mem_of_getElem? (i := 71) rfl
      · exact List.mem_of_getElem? (i := 72) rfl
      · exact List.mem_of_getElem? (i := 73) rfl
      · exact List.mem_of_getElem? (i := 74) rfl
      · exact List.mem_of_getElem? (i := 75) rfl
      · exact List.mem_of_getElem? (i := 76) rfl
      · exact List.mem_of_getElem? (i := 77) rfl
      · exact List.mem_of_getElem? (i := 78) rfl
      · exact List.mem_of_getElem? (i := 79) rfl
      · exact List.mem_of_getElem? (i := 80) rfl
      · exact List.mem_of_getElem? (i := 81) rfl
      · exact List.mem_of_getElem? (i := 82) rfl)
  have hOpsShiftMul : TableImpl baFullEnv Src.OpsShiftMul.fns Bitblast.Spec.OpsShiftMul.specs :=
    Proofs.OpsShiftMul.cert baFullEnv baFullEnv_sat_opsShiftMul_deps
      (baFullEnv_sat_tbl fun e he => by
        simp only [Bitblast.Spec.OpsShiftMul.specs, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_of_getElem? (i := 83) rfl
        · exact List.mem_of_getElem? (i := 84) rfl
        · exact List.mem_of_getElem? (i := 85) rfl
        · exact List.mem_of_getElem? (i := 86) rfl
        · exact List.mem_of_getElem? (i := 87) rfl
        · exact List.mem_of_getElem? (i := 88) rfl
        · exact List.mem_of_getElem? (i := 89) rfl
        · exact List.mem_of_getElem? (i := 90) rfl
        · exact List.mem_of_getElem? (i := 91) rfl
        · exact List.mem_of_getElem? (i := 92) rfl
        · exact List.mem_of_getElem? (i := 93) rfl
        · exact List.mem_of_getElem? (i := 94) rfl)
  have hOpsDivCpop : TableImpl baFullEnv Src.OpsDivCpop.fns Bitblast.Spec.OpsDivCpop.specs :=
    Proofs.OpsDivCpop.cert baFullEnv baFullEnv_sat_opsDivCpop_deps
      (baFullEnv_sat_tbl fun e he => by
        simp only [Bitblast.Spec.OpsDivCpop.specs, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_of_getElem? (i := 95) rfl
        · exact List.mem_of_getElem? (i := 96) rfl
        · exact List.mem_of_getElem? (i := 97) rfl
        · exact List.mem_of_getElem? (i := 98) rfl
        · exact List.mem_of_getElem? (i := 99) rfl
        · exact List.mem_of_getElem? (i := 100) rfl
        · exact List.mem_of_getElem? (i := 101) rfl
        · exact List.mem_of_getElem? (i := 102) rfl
        · exact List.mem_of_getElem? (i := 103) rfl)
  have h01 := TableImpl.append_sigs hVal Proofs.Validate.specs_sigs hAig
  have h02 := TableImpl.append_sigs h01
    (by simp [Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs]) hTseitin
  have h03 := TableImpl.append_sigs h02 (by
    simp [Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs, Proofs.Tseitin.specs_sigs]) hOpsCore
  have h04 := TableImpl.append_sigs h03 (by
    simp [Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs, Proofs.Tseitin.specs_sigs,
      Proofs.OpsCore.specs_sigs]) hOpsShiftMul
  have h05 := TableImpl.append_sigs h04 (by
    simp [Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs, Proofs.Tseitin.specs_sigs,
      Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs]) hOpsDivCpop
  have hCore : TableImpl baFullEnv Split.bbCoreFns baCoreDefinedSpecs := by
    have hCoreFns : Split.bbCoreFns = Src.Validate.fns ++ Src.Aig.fns ++ Src.Tseitin.fns ++
        Src.OpsCore.fns ++ Src.OpsShiftMul.fns ++ Src.OpsDivCpop.fns ++
        Src.Driver.fns.take 6 := rfl
    rw [hCoreFns]
    exact TableImpl.append_sigs h05 (by
      simp [Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs, Proofs.Tseitin.specs_sigs,
        Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs, Proofs.OpsDivCpop.specs_sigs])
      tableImpl_driver6
  have h06 := TableImpl.append_sigs tableImpl_hostAriscaFullMod (by decide) hCore
  have hCoreSigs : baCoreDefinedSpecs.map SpecEntry.sig = Split.bbCoreFns.map Fn.sig := by
    have hCoreFns : Split.bbCoreFns = Src.Validate.fns ++ Src.Aig.fns ++ Src.Tseitin.fns ++
        Src.OpsCore.fns ++ Src.OpsShiftMul.fns ++ Src.OpsDivCpop.fns ++
        Src.Driver.fns.take 6 := rfl
    rw [hCoreFns]
    simp only [baCoreDefinedSpecs, List.map_append, Proofs.Validate.specs_sigs,
      Proofs.Aig.specs_sigs, Proofs.Tseitin.specs_sigs, Proofs.OpsCore.specs_sigs,
      Proofs.OpsShiftMul.specs_sigs, Proofs.OpsDivCpop.specs_sigs]
    congr 1
  have h07 := TableImpl.append_sigs h06 (by
    rw [List.map_append, List.map_append, hCoreSigs, (by decide :
      (fullSpecTable.take 47).map SpecEntry.sig = hostAriscaFullMod.fns.map Fn.sig)])
    tableImpl_artSolver
  simpa only [baHostMod, baHostFns, baFullSpecTable, List.append_assoc] using h07

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ fs : List Fn, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: fs, h => ⟨h f List.mem_cons_self, allFns_of_forall fs fun g hg => h g (.tail _ hg)⟩

/-- Closed `ModuleOk` for unified host module `baHostMod` (`114` defined fns + `wasmGuestExtern`)
against `baFullEnv` (`<= std3`, `0` `sorry`). -/
public theorem baHostMod_ok : ModuleOk baFullEnv baHostMod :=
  Env.ofTable_moduleOk baHostMod_checkAcyclic (allFns_of_forall baHostMod.fns baHostMod_wf)
    baHostMod_tableImpl

/-! ## 2. Target-Generic Guest Link & Machine-Level UNSAT Extractor (`0` ISA imports) -/

private def isBasicTy : Ty → Bool
  | .bool => true
  | .bits 8 => true
  | .bits 32 => true
  | .bits 64 => true
  | _ => false

private theorem baHostMod_basicTys :
    baHostMod.fns.all (fun f => f.as.all isBasicTy && f.rs.all isBasicTy) = true := by
  decide

private theorem legalSig_eq_of_all_basic {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∀ ts : List Ty, ts.all isBasicTy = true → lt.legalSig ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨ht, hts⟩
    have ih := legalSig_eq_of_all_basic h8 h32 h64 ts hts
    cases t with
    | bool => dsimp only [LegalTarget.legalSig, LegalTarget.legalTys]; rw [ih]; rfl
    | bits n =>
      have hn : n = 8 ∨ n = 32 ∨ n = 64 := by
        dsimp only [isBasicTy] at ht; split at ht <;> simp_all
      rcases hn with rfl | rfl | rfl
      · dsimp only [LegalTarget.legalSig]; rw [h8, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h32, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h64, ih]; rfl
    | float _ => simp [isBasicTy] at ht
    | pair _ _ => simp [isBasicTy] at ht

private theorem baHostMod_legalSigAll {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    LegalSigAll lt baHostMod.fns := by
  intro f hf
  have hall := (List.all_eq_true.mp baHostMod_basicTys) f hf
  simp only [Bool.and_eq_true] at hall
  exact ⟨legalSig_eq_of_all_basic h8 h32 h64 f.as hall.1,
    legalSig_eq_of_all_basic h8 h32 h64 f.rs hall.2⟩

private theorem wasm_tup2_ndrec {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).1 = v0) ∧
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

private theorem wasm_post_cast {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {ft : WFuncTy} (hft : ft = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel ft.results R ys m' → (hb ▸ Q) ys m' := by
  subst hft
  intro ys hwp
  exact hpost ys m' hwp

private theorem wasmSolveAigSpec_to_sandbox {wm : WModule} {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    (hsp : wasmSolveAigSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnv wm xs.2.1.toNat "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
  rcases xs with ⟨vmCtx, fuel, aigOff, artOff, maxArt, u⟩
  cases u
  rcases hsp with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hasEq : wasmAbiParams ((wm.types[wf.typeIdx]?).getD {}) = [i64, i64, i32, i32, i32] := by
    dsimp only [wasmAbiParams]; rw [hft]; rfl
  have hrsEq : wasmAbiResults ((wm.types[wf.typeIdx]?).getD {}) = [i32, i64, i32] := by
    dsimp only [wasmAbiResults]; rw [hft]; rfl
  have hcast := wasm_tup2_ndrec (as := [i32, i32, i32])
    (bs := ((wm.types[wf.typeIdx]?).getD {}).params.map WValTy.toTy)
    hasEq.symm vmCtx fuel (aigOff, artOff, maxArt, ())
  refine ⟨wf, hwf, hasEq.symm, hrsEq.symm, hname.symm,
    le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, hmem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, hmem] at hwp
    exact wasm_post_cast hft hrsEq.symm hpost ys hwp

private theorem env_cast_sig {Γ : LeanQbe.T.Env} {nm : Sym} {as as' bs bs' : List Ty}
    (ha : as' = as) (hb : bs' = bs) {xs : Tup Val as'} {m : Mem 64} {Q : Post bs'} {X : XPost}
    (h : Γ nm as' bs' xs m Q X) : Γ nm as bs (ha ▸ xs) m (hb ▸ Q) X := by
  subst ha; subst hb; exact h

private theorem wasmSolveAig_fnSpec_to_baLegalEnv {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {guestBound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0) :
    ∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
      T.FnSpec h p.1.1
        (legalEnv lt (Env.ofModule baHostMod baFullEnv) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [wasmGuestExtern, Extern.sig]
  refine Target.FnSpec.of_spec T hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨_, hfull⟩⟩
  have h114 : baFullSpecTable[114]? = some (fullSpecTable[47]'(by decide)) := rfl
  obtain ⟨ha_eq, hb_eq, hcast⟩ :=
    env_ofTable_inv (List.mem_of_getElem? h114) baFullSpecTable_nodup hfull
  dsimp only [SpecEntry.cast] at hcast
  have ha_eq' : [i64, i64, i32, i32, i32] = as₀ := ha_eq
  have hb_eq' : [i32, i64, i32] = bs₀ := hb_eq
  subst ha_eq'; subst hb_eq'
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hc_in := encodeTup_eq_cast_of_legalSig_eq hasL xs₀
  rw [hc_in, cast_cast, cast_eq] at hxs₀
  subst hxs₀
  rcases hcast with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hwp => ?_⟩
  have hq := hQ₀ (cast (congrArg (Tup Val) hbsL.symm) ys) m' ⟨ys, ?_, hpost ys m' hwp⟩
  · simpa only [cast_cast, cast_eq] using hq
  · have hc_out := encodeTup_eq_cast_of_legalSig_eq hbsL ys
    rw [hc_out]

private theorem baFullEnv_entry_bvSolveBytesArisca_fnSpec
    {T : Target} {lt : LegalTarget} {h : T.mach.Host} {bound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hf : T.FnSpec h "bv_solve_bytes_arisca"
      (legalEnv lt (Env.ofModule baHostMod baFullEnv) "bv_solve_bytes_arisca"
        (lt.legalSig [i64, i64, i64, i64, i64, i64]) (lt.legalSig [i64])) bound 0) :
    T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec bound 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] := legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hmem : ("bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      baHostMod.sigs := by
    rw [Module.sigs]
    have hsig : ("bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64]) =
        bvSolveBytesAriscaFn.sig := by
      simp [Fn.sig, bvSolveBytesAriscaFn_name, bvSolveBytesAriscaFn_as, bvSolveBytesAriscaFn_rs]
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem bvSolveBytesAriscaFn_mem)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hasL hbsL hmem
    (fun args m Q X X' hp => baFullEnv_noExit _ _ _ args m Q X X' hp) hf
  exact Target.FnSpec.of_spec T hsrc (baFullEnv_row_at 113 _)

private theorem baHostMod_wpAll :
    ∀ f ∈ baHostMod.fns, ∀ xs m Q X,
      baFullEnv f.name f.as f.rs xs m Q X → Func.wp baFullEnv f.body xs m Q X := by
  intro f hf xs m Q X hsp
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  exact (baHostMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X hsp

/-- **Target-generic `LinkedCertScc` guest composition theorem for `bv_solve_bytes_arisca`:**
Composes ANY `decodeNormalizeAndLowerWasm`-accepted `.wasm` guest (compiled as an `.acyc`
`LinkedCertScc` in any topological order `topoMod` exporting `"arisca_wasm_solve_aig"`) with a
`LinkedCert` for `baHostMod` sharing a machine-code host `h` (`IsInfixAt` + `LabelsUnique`),
yielding `T.Defined h "bv_solve_bytes_arisca"` and
`T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec` (`0` ISA imports, `<= std3`). -/
public theorem linked_certScc_bv_arisca_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baHostMod [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "bv_solve_bytes_arisca" ∧
    T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
      (hostCert.bound "bv_solve_bytes_arisca") 0 := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  have hmemScc : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hmemTopo
  have hex : ∃ c ∈ guestCert.chunks, lowerFn wm wf ∈ c.fns := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        lowerFn wm wf ∈ sccChunksFns cs → ∃ c ∈ cs, lowerFn wm wf ∈ c.fns := by
      intro cs hcs
      induction cs with
      | nil => simp [sccChunksFns] at hcs
      | cons c rest ih =>
        dsimp only [sccChunksFns] at hcs
        rcases List.mem_append.mp hcs with h1 | h2
        · exact ⟨c, List.mem_cons_self, h1⟩
        · obtain ⟨c', hc', hf'⟩ := ih h2
          exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
    exact aux guestCert.chunks hmemScc
  obtain ⟨cEntry, hcEntry, hfEntry⟩ := hex
  have hbeq : guestCert.bound "arisca_wasm_solve_aig" = cEntry.bound "arisca_wasm_solve_aig" := by
    have hnmMem : "arisca_wasm_solve_aig" ∈ cEntry.fns.map Fn.name := by
      rw [← hname]; exact List.mem_map_of_mem hfEntry
    exact guestCert.bound_eq_chunk hcEntry hnmMem
  rw [hbeq] at hbound
  obtain ⟨hval, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsubW : ∀ f ∈ sccChunksFns guestCert.chunks, f ∈ (lowerModule wm).fns := fun f hf =>
    hqm ▸ hsub f (guestCert.fns_eq ▸ hf)
  have hwfQ : ∀ f ∈ sccChunksFns guestCert.chunks, f.Wf := fun f hf =>
    lowerModule_wf wm f (hsubW f hf)
  have hsuppQ : ∀ f ∈ sccChunksFns guestCert.chunks,
      (f.earlyOpt).body.supportsSource lt = true := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        (∀ c ∈ cs, ∃ cc, c = .acyc cc) →
        ∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true := by
      intro cs hcs f hf
      induction cs with
      | nil => simp [sccChunksFns] at hf
      | cons c rest ih =>
        obtain ⟨cc, rfl⟩ := hcs c List.mem_cons_self
        dsimp only [sccChunksFns, Chunk.fns] at hf
        rcases List.mem_append.mp hf with h1 | h2
        · exact cc.compiled.supportsSource f h1
        · exact ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) h2
    exact aux guestCert.chunks hacyc
  have hnd' :
      ((sccChunksFns guestCert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup :=
    by simpa only [List.map_nil, List.append_nil] using hnd
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False) guestCert.chunks
    k_g hc_g hu hp.1 guestCert.callsCheck hnd' hwfQ hsuppQ
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) cEntry hcEntry (lowerFn wm wf) hfEntry
  have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hle_sem := wasmSandboxEnv_le_semChunks hval haux guestCert.chunks []
    (fun _ _ _ _ _ _ _ => False) hacyc guestCert.callsCheck hsubW
    (fun _ _ _ _ _ _ _ _ h0 => nomatch h0.1)
  have hguestRaw : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec
      (cEntry.bound "arisca_wasm_solve_aig") 0 := by
    have hspG := hres.2
    have hnmG : (lowerFn wm wf).name = "arisca_wasm_solve_aig" := hname
    rw [hnmG, hftEq.1, hftEq.2, hasL, hbsL] at hspG
    refine Target.FnSpec.of_spec T hspG ?_
    rintro xs m Q X hsp
    have hsb := wasmSolveAigSpec_to_sandbox hwf hname hmem hft
      (by rcases hsp with ⟨mb, ml, mc, R, hi, hp'⟩; exact ⟨mb, ml, mc, R, hi, hp'⟩)
    have hsigMem : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        (sccChunksFns guestCert.chunks).map Fn.sig ++ [] := by
      rw [List.append_nil]
      have hsigEq : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) =
          (lowerFn wm wf).sig := by simp [Fn.sig, hnmG, hftEq.1, hftEq.2]
      rw [hsigEq]
      exact List.mem_map_of_mem hmemScc
    have hsem := hle_sem xs.2.1.toNat _ _ _ xs m Q (fun _ _ _ _ => False) ⟨hsigMem, hsb⟩
    refine ⟨[i64, i64, i32, i32, i32], [i32, i64, i32], hasL, hbsL, xs, Q,
      (fun _ _ _ _ => False), ?_, ?_, ?_, ?_⟩
    · have hc := encodeTup_eq_cast_of_legalSig_eq hasL xs
      rw [hc, cast_cast, cast_eq]
    · rintro ys m' ⟨xs', hxs', hq⟩
      have hc := encodeTup_eq_cast_of_legalSig_eq hbsL xs'
      rw [hc] at hxs'
      subst hxs'
      simpa only [cast_cast, cast_eq] using hq
    · rintro _ _ _ _ ⟨_, _, _, _, hx⟩
      exact False.elim hx
    · refine ⟨hnmG.symm, hftEq.1.symm, hftEq.2.symm, ?_⟩
      exact env_cast_sig hftEq.1.symm hftEq.2.symm (by rw [hnmG]; exact hsem)
  have hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0 :=
    Target.FnSpec.mono_stack T hguestRaw hbound hbound64
  have hextU :
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
        ∀ q ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 ∉ baHostMod.fns.map Fn.name) := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq _; simp at hp hq; subst hp; subst hq; rfl
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only [wasmGuestExtern, Extern.sig]; decide
  have hextH := wasmSolveAig_fnSpec_to_baLegalEnv h8 h32 h64 hguest
  have hBv := hostCert.fnSpec h baFullEnv k_h hc_h hu baHostMod_checkAcyclic
    baHostMod_wf baHostMod_wpAll hextH hextU (fun _ hx => nomatch hx) bvSolveBytesAriscaFn_mem
  rw [bvSolveBytesAriscaFn_name, bvSolveBytesAriscaFn_as, bvSolveBytesAriscaFn_rs] at hBv
  exact ⟨hBv.1, baFullEnv_entry_bvSolveBytesArisca_fnSpec h8 h32 h64 hBv.2⟩

/-- **Target-generic `validateModule` + `Fn.renorm`-materialized `LinkedCertScc` guest composition
theorem for `bv_solve_bytes_arisca`:** composes ANY `validateModule`-checked, `Fn.renorm`-lowered
Wasm32 guest `LinkedCertScc` exporting `"arisca_wasm_solve_aig"` with `baHostMod` on any shared
machine-code host `h` (`0` `decodeNormalizeAndLowerWasm` and `0` `ModuleOk` hypotheses). -/
public theorem linked_certScc_bv_arisca_fnSpec_of_validate_renorm
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baHostMod [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "bv_solve_bytes_arisca" ∧
    T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
      (hostCert.bound "bv_solve_bytes_arisca") 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hrow : ∀ xs m Q X,
      baFullEnv "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      Wasm.HostGuestLink.wasmI32x3GuestSpec xs m Q X := by
    intro xs m Q X hfull
    have h114 : baFullSpecTable[114]? = some (fullSpecTable[47]'(by decide)) := rfl
    obtain ⟨ha_eq, hb_eq, hcast⟩ :=
      env_ofTable_inv (List.mem_of_getElem? h114) baFullSpecTable_nodup hfull
    cases ha_eq; cases hb_eq
    rcases hcast with ⟨mb, ml, mc, R, hi, hp⟩
    exact ⟨mb, ml, mc, R, hi, hp⟩
  have hres := Wasm.HostGuestLink.linked_certScc_host_fnSpec_of_validate_renorm
    baHostMod baFullEnv "arisca_wasm_solve_aig" baHostMod_ok rfl baFullEnv_noExit hrow
    bvSolveBytesAriscaFn_mem bvSolveBytesAriscaSpec (baFullEnv_row_at 113 _)
    hasL hbsL hval haux hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound hbound64
    hostCert h k_g k_h hc_g hc_h hu h8 h32 h64
  exact hres

/-- **Machine-level single-call `Eventually` UNSAT soundness extractor** from any `T.FnSpec` for
`"bv_solve_bytes_arisca"` (`6` args): invoking `bv_solve_bytes_arisca` on `h` preserves host
`WasmMemInv` + `(bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R)` regardless of
Wasm outcome, and `ret = 20#64 → ∀ prog, BVProg.parse progBytes = some prog → prog.Unsat`. -/
public theorem linked_bv_arisca_unsat_of_fnSpec {T : Target} {h : T.mach.Host} {bound : Nat}
    (hBv : T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec bound 0)
    (progPtr progLen vmCtx fuel workPtr workCap : BitVec 64)
    (progBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop)
    {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hwmem : WasmMemInv true vmCtx memBase memLen memCap
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (progPtr, progLen, vmCtx, fuel, workPtr, workCap, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra bound ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) bound ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes_arisca")) := by
  let Q : Post [i64] := fun ⟨ret, ()⟩ m' =>
    (ret = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
    (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
      WasmMemInv true vmCtx memBase memLen' memCap
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m')
  have hspec : bvSolveBytesAriscaSpec
      (progPtr, progLen, vmCtx, fuel, workPtr, workCap, ()) m Q (fun _ _ _ _ => False) :=
    ⟨progBytes, memBase, memLen, memCap, R, hplen, hwmem,
      fun ret m' h20 hwmem' => ⟨h20, hwmem'⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (hBv _ _ _ _ hspec s ra Rext hargs hra hspE hmemS)
  rintro st (⟨hpc, ⟨ret, _⟩, m', hQ, hrets, hrest, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, ret, m', hQ.1, hQ.2, hrets, hrest, hm'⟩
  · exact False.elim hx

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witness -/

/-- Concrete `BVP1` miter bytecode encoding `BNot (Eq (BVConst 1 0) (BVConst 1 0))`
(`24` words = `96` bytes). -/
@[expose] public def nvMiterProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE
    [0x31505642, 1, 0, 3, 1, 2, 0, 0,
     0,
     1, 1, 0, 0, 0,
     22, 1, 0, 0, 0,
     26, 1, 1, 0, 0]

@[expose] public def nvVmCtx : BitVec 64 := 0x100000#64
@[expose] public def nvProgPtr : BitVec 64 := 0x100018#64
@[expose] public def nvProgLen : BitVec 64 := 96#64
@[expose] public def nvWorkPtr : BitVec 64 := 0x100078#64
@[expose] public def nvWorkCap : BitVec 64 := 0x1000#64
@[expose] public def nvFuel : BitVec 64 := 1#64
@[expose] public def nvMemBase : BitVec 64 := 0x200000#64
@[expose] public def nvMemLen : BitVec 64 := 0#64
@[expose] public def nvMemCap : BitVec 64 := 0#64

/-- Concrete `Mem 64` slab holding `vmCtx` (`24` bytes), `nvMiterProgBytes` (`96` bytes), and
`0x1000` scratch bytes contiguously from `0x100000#64`. -/
@[expose] public def nvMem : Mem 64 :=
  (bytesN 8 [nvMemBase, nvMemLen, nvMemCap] ++
    nvMiterProgBytes ++ List.replicate 0x1000 (0 : UInt8)).At nvVmCtx

/-- Restricted environment visible to `bv_solve_bytes_arisca` (`113` prior internal fns +
`wasmGuestExtern`). -/
@[expose] public def baSolvedEnv : Env :=
  Env.restrict baFullEnv ((baHostMod.fns.take 113).map Fn.sig ++ baHostMod.externs.map Extern.sig)

private theorem baHostMod_fns_split :
    baHostMod.fns = baHostMod.fns.take 113 ++ [bvSolveBytesAriscaFn] := by
  have h : baHostMod.fns = (baHostMod.fns.take 113).concat bvSolveBytesAriscaFn := by
    have ht : baHostMod.fns.take 114 = baHostMod.fns := List.take_of_length_le (by decide)
    rw [← ht, List.take_add_one, bvSolveBytesAriscaFn_at_113]; rfl
  simpa [List.concat_eq_append] using h

public theorem nvMiterProgBytes_valid : ValidBVP1 nvMiterProgBytes :=
  { len_ge := by decide
    len_mod4 := by decide
    magic_eq := by decide
    ver_eq := by decide
    nodes_pos := by decide
    root_lt := by decide
    total_len := by decide
    atoms_ok := by decide
    nodes_ok := by
      intro i hi
      have h3 : u32At nvMiterProgBytes 3 = 3 := by decide
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;> decide
    root_bool := by decide }

public theorem nvMiterProgBytes_miterRootOk : MiterRootOk nvMiterProgBytes := by
  unfold MiterRootOk
  decide

public theorem nvMiterProgBytes_unsat :
    ∀ prog : BVLogicalExpr, BVProg.parse nvMiterProgBytes = some prog → prog.Unsat := by
  intro prog hp
  have hp' : BVProg.parse nvMiterProgBytes =
      some (.not (.literal (.bin (BVExpr.const 0#1) .eq (BVExpr.const 0#1)))) := rfl
  rw [hp'] at hp
  injection hp with hp_eq
  subst hp_eq
  intro σ
  simp [BVLogicalExpr.eval, BVPred.eval, BVExpr.eval]

public theorem nvMem_ok :
    WasmMemInv true nvVmCtx nvMemBase nvMemLen nvMemCap
      (bytes nvProgPtr nvMiterProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆
        (emp : Mem 64 → Prop)) nvMem := by
  refine ⟨by decide, ?_⟩
  let b0 := Int.toBytes 8 nvMemBase.toNat
  let b1 := Int.toBytes 8 nvMemLen.toNat
  let b2 := Int.toBytes 8 nvMemCap.toNat
  have hctx_eq : bytesN 8 [nvMemBase, nvMemLen, nvMemCap] = b0 ++ b1 ++ b2 := by
    simp [b0, b1, b2, bytesN, List.flatMap_cons, List.append_assoc]
  have hb0 : b0.length = 8 := Int.toBytes_length 8 _
  have hb1 : b1.length = 8 := Int.toBytes_length 8 _
  have hb2 : b2.length = 8 := Int.toBytes_length 8 _
  have hctx_len : (b0 ++ b1 ++ b2).length = 24 := by
    rw [List.length_append, List.length_append, hb0, hb1, hb2]
  have hp_len : nvMiterProgBytes.length = 96 := rfl
  have hw_len : (List.replicate 0x1000 (0 : UInt8)).length = 0x1000 := List.length_replicate
  have h12 : (b0 ++ b1 ++ b2 ++ nvMiterProgBytes).length = 120 := by
    rw [List.length_append, hctx_len, hp_len]
  have hsep1 := Mem.At_append_sep (b0 ++ b1 ++ b2 ++ nvMiterProgBytes)
    (List.replicate 0x1000 (0 : UInt8)) nvVmCtx (by rw [h12, hw_len]; decide)
  have hsep2 := Mem.At_append_sep (b0 ++ b1 ++ b2) nvMiterProgBytes
    nvVmCtx (by rw [hctx_len, hp_len]; decide)
  have hsep3 := Mem.At_append_sep (b0 ++ b1) b2 nvVmCtx
    (by rw [List.length_append, hb0, hb1, hb2]; decide)
  have hsep4 := Mem.At_append_sep b0 b1 nvVmCtx (by rw [hb0, hb1]; decide)
  have hm0 : (Eq ((b0 ++ b1 ++ b2 ++ nvMiterProgBytes ++
      List.replicate 0x1000 (0 : UInt8)).At nvVmCtx)) nvMem := by
    dsimp only [nvMem]; rw [hctx_eq]
  rw [hsep1, hsep2, hsep3, hsep4, h12, hctx_len, List.length_append, hb0, hb1] at hm0
  have hc0 : Eq (b0.At nvVmCtx) = cell64 nvVmCtx nvMemBase := by
    simp only [cell64_eq_cell, cell, show (Ty.bits 64).bytes = 8 from rfl, b0]; rfl
  have hc1 : Eq (b1.At (nvVmCtx + BitVec.ofNat 64 8)) = cell64 (nvVmCtx + 8#64) nvMemLen := by
    simp only [cell64_eq_cell, cell, show (Ty.bits 64).bytes = 8 from rfl, b1]; rfl
  have hc2 : Eq (b2.At (nvVmCtx + BitVec.ofNat 64 (8 + 8))) =
      cell64 (nvVmCtx + 16#64) nvMemCap := by
    simp only [cell64_eq_cell, cell, show (Ty.bits 64).bytes = 8 from rfl, b2]; rfl
  have hadr1 : nvVmCtx + BitVec.ofNat 64 120 = nvWorkPtr := rfl
  have hadr2 : nvVmCtx + BitVec.ofNat 64 24 = nvProgPtr := rfl
  rw [hc0, hc1, hc2, hadr1, hadr2] at hm0
  have hreg_z : region nvMemBase nvMemCap.toNat = (emp : Mem 64 → Prop) := by
    show region nvMemBase 0 = emp; exact region_zero
  rw [hreg_z]
  have hwork : ∀ f, Eq ((List.replicate 0x1000 (0 : UInt8)).At nvWorkPtr) f →
      region nvWorkPtr nvWorkCap.toNat f := fun f hf =>
    ⟨List.replicate 0x1000 (0 : UInt8), hw_len, hf.symm⟩
  have hm1 := sep_mono_r hwork hm0
  simpa only [sep_emp] using sep_ac hm1

/-- Concrete `Mem 64` non-vacuity witness for `bv_solve_bytes_arisca` on valid UNSAT miter
`nvMiterProgBytes` (`<= std3`, `0` `sorry`). -/
public theorem bv_solve_bytes_arisca_nv :
    Func.wp baSolvedEnv bv_solve_bytes_arisca_body
      (nvProgPtr, nvProgLen, nvVmCtx, nvFuel, nvWorkPtr, nvWorkCap, ⟨⟩) nvMem
      (fun r m' =>
        (r.1 = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse nvMiterProgBytes = some prog →
          prog.Unsat) ∧
        (∃ memLen', nvMemLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
            (bytes nvProgPtr nvMiterProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆
              (emp : Mem 64 → Prop)) m'))
      (fun _ _ _ _ => False) := by
  exact baHostMod_ok.wp_restrict (fn := bvSolveBytesAriscaFn) baHostMod_fns_split
    (baFullEnv_row_at 113
      ⟨"bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64],
        bvSolveBytesAriscaSpec, true⟩
      rfl (fun _ _ _ _ h => h)
      (nvProgPtr, nvProgLen, nvVmCtx, nvFuel, nvWorkPtr, nvWorkCap, ⟨⟩) nvMem _
      (fun _ _ _ _ => False)
      ⟨nvMiterProgBytes, nvMemBase, nvMemLen, nvMemCap, emp, by decide, nvMem_ok,
        fun ret m' h20 hwmem' => ⟨h20, hwmem'⟩⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
