/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_match_large
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.BvaHelpers
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_match_large`
(`Proofs.Factor.kissat_factor_match_large`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

private theorem ml_garb_zero {w : BitVec 32} (h : (w &&& 0x02480000#32) = 0#32) :
    (w &&& 0x00080000#32) = 0#32 := by
  have hm : (0x00080000#32 : BitVec 32) = 0x02480000#32 &&& 0x00080000#32 := by decide
  rw [hm, ← BitVec.and_assoc, h, BitVec.zero_and]

private theorem ml_bvaq_zero {w : BitVec 32} (h : (w &&& 0x02480000#32) = 0#32) :
    (w &&& 0x02000000#32) = 0#32 := by
  have hm : (0x02000000#32 : BitVec 32) = 0x02480000#32 &&& 0x02000000#32 := by decide
  rw [hm, ← BitVec.and_assoc, h, BitVec.zero_and]

private theorem ml_nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ {a b : List α}, a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, b, hnd, hsub => by
    have hx : x ∈ b := hsub x (List.mem_cons_self ..)
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hne : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ y ∈ xs, y ∈ b.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun heq => hne (by subst heq; exact hy))).mpr
        (hsub y (List.mem_cons_of_mem _ hy))
    have ih := ml_nodup_subset_length_le hxs_nd hsub'
    have hlen := List.length_erase_of_mem hx
    have hlen_c : (x :: xs).length = xs.length + 1 := rfl
    have hb_pos : 0 < b.length := List.length_pos_of_mem hx
    omega

private theorem ml_perm_of_nodup_subset_len {α : Type} [DecidableEq α] {a b : List α}
    (ha : a.Nodup) (hb : b.Nodup) (hsub : ∀ x ∈ a, x ∈ b) (hlen : a.length = b.length) :
    b.Perm a := by
  refine (List.perm_ext_iff_of_nodup hb ha).mpr fun x => ⟨fun hxb => ?_, hsub x⟩
  by_cases hxa : x ∈ a
  · exact hxa
  · exfalso
    have hsub' : ∀ y ∈ a, y ∈ b.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun heq => hxa (by subst heq; exact hy))).mpr (hsub y hy)
    have hle := ml_nodup_subset_length_le ha hsub'
    have her := List.length_erase_of_mem hxb
    have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
    omega

private theorem ml_zext_and2_zero :
    ∀ (b : BitVec 8), b &&& 2#8 = 0#8 → BitVec.setWidth 32 b &&& 2#32 = 0#32 := by
  decide

private theorem ml_lits_length {ar : List (BitVec 32)} {r : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    (arenaClauseLits ar r).length = arenaClauseSize ar r := by
  unfold arenaClauseLits
  simp only [List.length_map, List.length_take, List.length_drop]
  omega

private theorem ml_lits_getElem {ar : List (BitVec 32)} {r k : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) (hk : k < arenaClauseSize ar r) :
    (arenaClauseLits ar r)[k]'(by rw [ml_lits_length hbd]; exact hk) =
      (ar[r + 3 + k]'(by omega)).toNat := by
  unfold arenaClauseLits
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop]

private theorem ml_lits_take_succ {ar : List (BitVec 32)} {r k : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) (hk : k < arenaClauseSize ar r) :
    (arenaClauseLits ar r).take (k + 1) =
      (arenaClauseLits ar r).take k ++ [(ar[r + 3 + k]'(by omega)).toNat] := by
  have hlen : (arenaClauseLits ar r).length = arenaClauseSize ar r := ml_lits_length hbd
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
    ml_lits_getElem hbd hk]

/-- FrameCalc WP soundness proof for `kissat_factor_match_large`. -/
public theorem kissat_factor_match_large_wp (Γ : Env) :
    ∀ a m Q X, factorMatchLargeSpec a m Q X →
      Func.wp Γ kissat_factor_match_large_body a m Q X := by
  rintro ⟨hp, cur_cr, next_lit, d_ref, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, res, R, hmx, hcv, hac, hal, hlen, har_inv, hnod, hcur_ref, hcur_ng, hd_ref,
     hres_nd, hres_lt, hcur_sz, hlm_sub, hm, hQ⟩
  unfold dimacsBound at hmx hac
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hcur_wf := har_inv.refs_wf cur_cr.toNat hcur_ref
  have hd_wf := har_inv.refs_wf d_ref.toNat hd_ref
  have hm0 : (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆
      array (t := i32) h.arena vs.arena ⋆ R) m := by
    simpa only [factorMatchLargeArrs, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp,
      sep_assoc] using hm
  clear hm
  unfold Func.wp kissat_factor_match_large_body
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic => intro h; cases h
    · ftactic =>
        have hsz_eq : vs.arena[d_ref.toNat + 2]'(by omega) =
            vs.arena[cur_cr.toNat + 2]'(by omega) := by assumption
        have h0248 : (vs.arena[d_ref.toNat]'(by omega) &&& 0x02480000#32) = 0#32 := by
          assumption
        let sz_bv := vs.arena[cur_cr.toNat + 2]'(by omega)
        have hd_sz_eq : arenaClauseSize vs.arena d_ref.toNat = sz_bv.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hsz_eq]
        have hcur_sz_eq : arenaClauseSize vs.arena cur_cr.toNat = sz_bv.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hd_ng : arenaClauseGarb vs.arena d_ref.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp [ml_garb_zero h0248]
        have hd_nbvaq : (vs.arena[d_ref.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact ml_bvaq_zero h0248
        have hd_bd : d_ref.toNat + 3 + arenaClauseSize vs.arena d_ref.toNat ≤ vs.arena.length := by
          have := hd_wf.2.2.1; have := hd_wf.2.2.2.1; omega
        have hd_bd_sz : d_ref.toNat + 3 + sz_bv.toNat ≤ vs.arena.length := by
          rw [← hd_sz_eq]; exact hd_bd
        have hd_lits_len : (arenaClauseLits vs.arena d_ref.toNat).length = sz_bv.toNat := by
          rw [ml_lits_length hd_bd, hd_sz_eq]
        have hd_nd : (arenaClauseLits vs.arena d_ref.toNat).Nodup :=
          List.Pairwise.of_map (· / 2)
            (fun _ _ hne heq => hne (congrArg (· / 2) heq))
            (hnod d_ref.toNat hd_ref hd_ng)
        let Inv : BitVec 32 × Bool → Mem 64 → Prop := fun (j, seen) m1 =>
          m1 = m ∧ j.toNat ≤ sz_bv.toNat ∧
          (seen = true → next_lit.toNat ∈ (arenaClauseLits vs.arena d_ref.toNat).take j.toNat) ∧
          (∀ k < j.toNat,
            let dl := (vs.arena[d_ref.toNat + 3 + k]?.getD 0#32).toNat
            (vs.lit_mark[dl]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (seen = true ∧ dl = next_lit.toNat))
        refine wp_while_state (ts := [i32, .bool]) (α := BitVec 32 × Bool)
          (fun (j, seen) => (j, seen, ()))
          (fun (j, _) => sz_bv.toNat - j.toNat) Inv ?_ ?_
        · intro _ hL
          sym =>
            fsteps
            ftactic =>
              exact hL (0#32, false) m
                ⟨rfl, Nat.zero_le _, (fun h => by cases h), fun _ hk => by simp at hk⟩
        · intro _ ⟨j, seen⟩ m1 ⟨hm1, hj_le, hseen, hcov⟩ ih
          rcases hm1 with rfl
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hj_lt : j.toNat < sz_bv.toNat := by assumption
                have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                let dl := vs.arena[d_ref.toNat + 3 + j.toNat]'(by omega)
                have hdl_mem : dl.toNat ∈ arenaClauseLits vs.arena d_ref.toNat := by
                  rw [← ml_lits_getElem hd_bd (hd_sz_eq ▸ hj_lt)]
                  exact List.getElem_mem _
                have hdl_lt : dl.toNat < 2 * h.cur_vars.toNat :=
                  har_inv.lits_lt d_ref.toNat hd_ref hd_ng _ hdl_mem
                have hdl_get : vs.arena[d_ref.toNat + 3 + j.toNat]?.getD 0#32 = dl := by
                  dsimp [dl]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                have htk := ml_lits_take_succ hd_bd (hd_sz_eq ▸ hj_lt)
                have hdl_eq : BitVec.ofNat 32 dl.toNat = dl := by
                  rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq dl
                sym =>
                  fsteps
                  · ftactic => intro h; cases h
                  · ftactic =>
                      have heq_lit : dl = next_lit := by
                        have hc_lit :
                            vs.arena[d_ref.toNat + j.toNat + 3]'(by omega) = next_lit := by
                          assumption
                        have heq_idx : d_ref.toNat + 3 + j.toNat = d_ref.toNat + j.toNat + 3 := by
                          omega
                        simpa [dl, heq_idx] using hc_lit
                      have hsf : seen = false := by
                        cases seen
                        · rfl
                        · exfalso; contradiction
                      sym =>
                        fsteps
                        ftactic =>
                          refine ih (j + 1#32, true) m1 (by dsimp only; rw [hj1]; omega)
                            ⟨rfl, by rw [hj1]; omega, (fun _ => ?_), fun k hk => ?_⟩
                          · rw [hj1, htk, List.mem_append, List.mem_singleton]
                            exact Or.inr (congrArg BitVec.toNat heq_lit.symm)
                          · rw [hj1] at hk
                            by_cases hkj : k < j.toNat
                            · rcases hcov k hkj with hlm | ⟨hs, _⟩
                              · exact Or.inl hlm
                              · rw [hs] at hsf; cases hsf
                            · have hkeq : k = j.toNat := by omega
                              subst hkeq
                              dsimp only
                              rw [hdl_get]
                              exact Or.inr ⟨rfl, congrArg BitVec.toNat heq_lit⟩
                  · ftactic => intro h; cases h
                  · ftactic =>
                      have hne' : (vs.lit_mark[dl.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                        intro h0
                        have h0' : BitVec.setWidth 32 (vs.lit_mark[dl.toNat]'(by omega)) &&&
                            2#32 = 0#32 := ml_zext_and2_zero _ h0
                        have hidx_eq : d_ref.toNat + 3 + j.toNat =
                            d_ref.toNat + j.toNat + 3 := by omega
                        simp only [dl, hidx_eq] at h0'
                        exact absurd h0' (by assumption)
                      sym =>
                        fsteps
                        ftactic =>
                          refine ih (j + 1#32, seen) m1 (by dsimp only; rw [hj1]; omega)
                            ⟨rfl, by rw [hj1]; omega, (fun hs => ?_), fun k hk => ?_⟩
                          · rw [hj1, htk, List.mem_append]; exact Or.inl (hseen hs)
                          · rw [hj1] at hk
                            by_cases hkj : k < j.toNat
                            · exact hcov k hkj
                            · have hkeq : k = j.toNat := by omega
                              subst hkeq
                              dsimp only
                              rw [hdl_get]
                              exact Or.inl hne'
            · ftactic =>
                have hj_eq : j.toNat = sz_bv.toNat := by
                  dsimp only [sz_bv] at hj_le ⊢
                  omega
                intro hs
                have hmem : next_lit.toNat ∈ arenaClauseLits vs.arena d_ref.toNat := by
                  have h1 := hseen hs
                  rw [hj_eq, ← hd_lits_len, List.take_length] at h1
                  exact h1
                let d_lits := arenaClauseLits vs.arena d_ref.toNat
                let filt := d_lits.filter (· != next_lit.toNat)
                have hfilt_nd : filt.Nodup := hd_nd.filter _
                have hfilt_sub : ∀ x ∈ filt, x ∈ res := by
                  intro x hx
                  rw [List.mem_filter] at hx
                  obtain ⟨hxd, hxne⟩ := hx
                  have hxne' : x ≠ next_lit.toNat := by simpa using hxne
                  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxd
                  rw [hd_lits_len] at hk
                  have hke := ml_lits_getElem hd_bd (hd_sz_eq ▸ hk)
                  have hx_eq : x = (vs.arena[d_ref.toNat + 3 + k]'(by omega)).toNat := by
                    rw [← hkx]; exact hke
                  have hk_cov : k < j.toNat := by omega
                  have hdl_eq : (vs.arena[d_ref.toNat + 3 + k]?.getD 0#32).toNat = x := by
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                    exact hx_eq.symm
                  have hcov_k := hcov k hk_cov
                  dsimp only at hcov_k
                  rw [hdl_eq] at hcov_k
                  rcases hcov_k with hlm | ⟨_, heq_n⟩
                  · have hlt_x : x < 2 * h.cur_vars.toNat :=
                      har_inv.lits_lt d_ref.toNat hd_ref hd_ng x hxd
                    exact hlm_sub x hlt_x hlm
                  · exact absurd heq_n hxne'
                have hperm_d : d_lits.Perm (next_lit.toNat :: filt) := by
                  refine (List.perm_ext_iff_of_nodup hd_nd
                    (List.nodup_cons.mpr ⟨by simp [filt], hfilt_nd⟩)).mpr fun x => ?_
                  simp only [filt, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
                  by_cases hxn : x = next_lit.toNat
                  · subst hxn; exact ⟨fun _ => Or.inl rfl, fun _ => hmem⟩
                  · exact ⟨fun h => Or.inr ⟨h, hxn⟩,
                      fun h => h.elim (fun he => absurd he hxn) And.left⟩
                have hfilt_len : filt.length = res.length := by
                  have hplen := hperm_d.length_eq
                  dsimp only [d_lits] at hplen
                  rw [List.length_cons, hd_lits_len, ← hcur_sz_eq, hcur_sz] at hplen
                  omega
                have hres_perm_filt : res.Perm filt :=
                  ml_perm_of_nodup_subset_len hfilt_nd hres_nd hfilt_sub hfilt_len
                have hd_perm_res : d_lits.Perm (next_lit.toNat :: res) :=
                  hperm_d.trans (List.Perm.cons _ hres_perm_filt.symm)
                refine ⟨hd_ng, hd_nbvaq, hd_sz_eq.trans hcur_sz_eq.symm, hmem, hd_perm_res,
                  hres_perm_filt, entailsClause_of_perm hd_perm_res
                    (har_inv.entails d_ref.toNat hd_ref hd_ng)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
