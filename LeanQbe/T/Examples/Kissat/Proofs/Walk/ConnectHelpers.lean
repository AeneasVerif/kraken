/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_connect_occurrences
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# Occurrence-Connection Helpers (`Proofs.Walk.ConnectHelpers`)

Shared memory predicates, BitVec/Nat arithmetic lemmas, and Loop 1 proof for
`kissat_walk_connect_occurrences`. `framecalc.check = true`, `0` `public section`,
`0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Walk
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-- Unfolded separation predicate for `walkConnectArrs` (`7` arrays). -/
public abbrev ConnectMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (ws tmk trc scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.arena vs.arena ⋆
    array (t := i8) h.walk_vals vs.walk_vals ⋆
    array (t := i32) h.wsort ws ⋆
    array (t := i32) h.tarjan_mark tmk ⋆
    array (t := i32) h.tarjan_reach trc ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

public theorem connect_5ncl_lt {ncl scap : Nat} (hsc : scap < 2 ^ 28)
    (hc : ¬ scap < (2200 + 5 * ncl) % 2 ^ 64) (hn : ncl ≤ scap) :
    2200 + 5 * ncl ≤ scap := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc; omega

public theorem connect_rem_eq {scap : Nat} {ncl : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap) :
    (BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)).toNat =
      scap - (2200 + 5 * ncl.toNat) := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

public theorem connect_occ_idx {ncl x : BitVec 64} (hn : 2200 + 5 * ncl.toNat + x.toNat < 2 ^ 64) :
    ((2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl) + x).toNat =
      2200 + 5 * ncl.toNat + x.toNat := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

public theorem connect_lim_avail {scap : Nat} {ncl : BitVec 64} {off : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hoff : off.toNat ≤ scap - (2200 + 5 * ncl.toNat)) :
    off.toNat +
      ((BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)) - off).toNat ≤
        scap - (2200 + 5 * ncl.toNat) := by
  have hrem := connect_rem_eq hsc h5
  bv_omega

public theorem connect_lim_trc {scap : Nat} {ncl off : BitVec 64} {cnt : BitVec 32}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hoff : off.toNat ≤ scap - (2200 + 5 * ncl.toNat))
    (hnt : ¬ ((BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)) -
      off).toNat < (cnt.setWidth 64).toNat) :
    off.toNat + (cnt.setWidth 64).toNat ≤ scap - (2200 + 5 * ncl.toNat) := by
  have hrem := connect_rem_eq hsc h5
  bv_omega

public theorem connect_sat_ge {ncl cb : BitVec 64} {scap : Nat} (hsc : scap < 2 ^ 28)
    (h5 : 2200 + 5 * ncl.toNat ≤ scap) (hcb : cb.toNat < ncl.toNat) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat))) + cb) * 4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

private theorem connect_base_ge {k : Nat} (hk1 : 2200 ≤ k) (hk2 : k < 2 ^ 30) :
    2200 ≤ ((BitVec.ofNat 64 k) * 4#64).toNat / 4 := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]
  exact hk1

public theorem connect_upos_ge {ncl cb : BitVec 64} {scap : Nat} (hsc : scap < 2 ^ 28)
    (h5 : 2200 + 5 * ncl.toNat ≤ scap) (hcb : cb.toNat < ncl.toNat) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat)) + ncl) + cb) * 4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)) = BitVec.ofNat 64 (2 * ncl.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.pow_one, Nat.mul_comm])
  have heq : (2200#64 + (ncl <<< (1 : Nat)) + ncl) + cb =
      BitVec.ofNat 64 (2200 + 3 * ncl.toNat + cb.toNat) := by
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [heq]; exact connect_base_ge (by omega) (by omega)

public theorem connect_unsat_ge {ncl ulen : BitVec 64} {scap : Nat} (hsc : scap < 2 ^ 28)
    (h5 : 2200 + 5 * ncl.toNat ≤ scap) (hu : ulen.toNat < ncl.toNat) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl) + ulen) * 4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)) = BitVec.ofNat 64 (2 * ncl.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.pow_one, Nat.mul_comm])
  have heq : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl) + ulen =
      BitVec.ofNat 64 (2200 + 4 * ncl.toNat + ulen.toNat) := by
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [heq]; exact connect_base_ge (by omega) (by omega)

c0_subexpr_slice! connectLoop1Sub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group] cut [raw rest at [body 0, to_jnz, jnzF]]
c0_subexpr! connectLoop1BinSub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group]
c0_subexpr! connectLoop1LargeSub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]
c0_subexpr! connectLoop1JSub from connectLoop1LargeSub at
  [entry, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

/-- Inner `while (j < csz)` loop body in Loop 1 of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop1JExpr (two_v vals wvals arena trc : Val i64)
    (w0 csz : Val i32) (Js_out : Cont [i32]) : Expr Val Cont [i64] :=
  connectLoop1JSub two_v vals wvals arena trc w0 csz (Js_out, ())

/-- Soundness of inner `while (j < csz)` loop in Loop 1 of `kissat_walk_connect_occurrences`. -/
public theorem connect_loop1_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {w0 csz : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64}
    {Js_out : Cont [i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (htrc_len : trc.length = vs.tarjan_reach.length)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hwend : (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ h.arena_len.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hm : ConnectMem h hp vs R ws tmk trc scr m)
    (hJs_out : ∀ sc' trc' m', trc'.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R ws tmk trc' scr m' → Js_out (sc', ()) m') :
    wp Γ Q X (connectLoop1JExpr (h.cur_vars <<< 1) h.values h.walk_vals h.arena h.tarjan_reach
      w0 csz Js_out) m := by
  refine wp_loop_inv
    (Inv := fun (_sc, j, ()) mJ =>
      ∃ trcJ, trcJ.length = vs.tarjan_reach.length ∧ j.toNat ≤ csz.toNat ∧
        ConnectMem h hp vs R ws tmk trcJ scr mJ)
    (μ := fun (_, j, ()) _ => csz.toNat - j.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨trc, htrc_len, Nat.zero_le _, hm⟩)
    (fun _ ⟨sc, j, ⟨⟩⟩ mJ ⟨trcJ, htrcJ, hj_le, hmJ⟩ ihJ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_lt : j.toNat < csz.toNat := by assumption
            have hjw := j.isLt; have hw0 := w0.isLt; have hcw := csz.isLt
            have hw0_64 : (w0.setWidth 64).toNat = w0.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hcsz_64 : (csz.setWidth 64).toNat = csz.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hsum_le : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hw0_64, hcsz_64] at hwend
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hwend
              exact hwend
            have hjj : (j.setWidth 64).toNat = j.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hadd3 :
                (w0.setWidth 64 + 3#64 + j.setWidth 64).toNat = w0.toNat + 3 + j.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hw0_64, hjj]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have har_j : ((w0.setWidth 64 + 3#64 + j.setWidth 64) * 4#64).toNat / 4 <
                vs.arena.length := by
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hadd3, Nat.mod_eq_of_lt (by omega)]; omega
            refine wp_join_group
              (fun (sc', ()) m1 =>
                ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
                  ConnectMem h hp vs R ws tmk trc1 scr m1)
              (fun _ ⟨sc', ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjw := j.isLt
                      bv_omega
                  · ftactic =>
                      have hjw := j.isLt
                      exact ⟨trc1, htrc1, by bv_omega, hm1⟩)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m_st trc1 _ htrc1l hm1s
                      refine wp_join_group
                        (fun (sc', ()) m1 => m1 = m_st)
                        (fun _ ⟨sc', ⟨⟩⟩ m1 hm1 => by
                          rw [hm1]
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨trc1, htrc1l.trans htrcJ, by framecalc using hm1s⟩)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact rfl
                            · ftactic => exact rfl)
                  · ftactic => exact ⟨trcJ, htrcJ, hmJ⟩
                  · ftactic => exact ⟨trcJ, htrcJ, hmJ⟩)
        · ftactic => exact hJs_out sc trcJ mJ htrcJ hmJ)

/-- Binary-clause watch branch in Loop 1 of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop1BinExpr (two_v vals wvals trc : Val i64)
    (p_l0 ld_11 : Val i32) (Js_sc : Cont [i32]) : Expr Val Cont [i64] :=
  connectLoop1BinSub two_v vals wvals trc ld_11 (Js_sc, ()) p_l0

/-- Large-clause arena scan branch in Loop 1 of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop1LargeExpr (two_v alen vals wvals arena trc : Val i64)
    (ld_10 : Val i32) (Js_sc : Cont [i32]) : Expr Val Cont [i64] :=
  connectLoop1LargeSub alen two_v vals wvals arena trc ld_10 (Js_sc, ())

/-- Soundness of binary-clause watch branch in Loop 1. -/
public theorem connect_loop1_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {p_l0 ld_11 : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {trcL scrL : List (BitVec 32)} {mL : Mem 64} {Js_sc : Cont [i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrcL : trcL.length = vs.tarjan_reach.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hmL : ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (hJs_sc : ∀ sc' trc' m', trc'.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc' scrL m' → Js_sc (sc', ()) m') :
    wp Γ Q X (connectLoop1BinExpr (h.cur_vars <<< 1) h.values h.walk_vals h.tarjan_reach
      p_l0 ld_11 Js_sc) mL := by
  refine wp_join_group
        (fun (_s0, ()) m1 =>
          ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
            ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
        (fun _ ⟨s0, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group
                (fun (_s1, ()) m2 =>
                  ∃ trc2, trc2.length = vs.tarjan_reach.length ∧
                    ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc2 scrL m2)
                (fun _ ⟨s1, ⟨⟩⟩ m2 ⟨trc2, htrc2, hm2⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hJs_sc s1 trc2 m2 htrc2 hm2)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m_st trc2 _ htrc2l hm2s
                        refine wp_join_group
                          (fun (_sw, ()) m2 => m2 = m_st)
                          (fun _ ⟨sw, ⟨⟩⟩ m2 hm2 => by
                            rw [hm2]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨trc2, htrc2l.trans htrc1, by framecalc using hm2s⟩)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact rfl
                              · ftactic => exact rfl)
                    · ftactic => exact ⟨trc1, htrc1, hm1⟩
                    · ftactic => exact ⟨trc1, htrc1, hm1⟩))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m_st trc1 _ htrc1l hm1s
                refine wp_join_group
                  (fun (_sw, ()) m1 => m1 = m_st)
                  (fun _ ⟨sw, ⟨⟩⟩ m1 hm1 => by
                    rw [hm1]
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨trc1, htrc1l.trans htrcL, by framecalc using hm1s⟩)
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact rfl
                      · ftactic => exact rfl)
            · ftactic => exact ⟨trcL, htrcL, hmL⟩
            · ftactic => exact ⟨trcL, htrcL, hmL⟩)

/-- Soundness of large-clause arena scan branch in Loop 1. -/
public theorem connect_loop1_large_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {ld_10 : Val i32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {trcL scrL : List (BitVec 32)} {mL : Mem 64} {Js_sc : Cont [i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrcL : trcL.length = vs.tarjan_reach.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hmL : ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (hJs_sc : ∀ sc' trc' m', trc'.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc' scrL m' → Js_sc (sc', ()) m') :
    wp Γ Q X (connectLoop1LargeExpr (h.cur_vars <<< 1) h.arena_len h.values h.walk_vals
      h.arena h.tarjan_reach ld_10 Js_sc) mL := by
  refine wp_join_group
    (fun (_sa, ()) m1 =>
      ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
        ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
    (fun _ ⟨sa, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
      sym =>
        fsteps_nogrp
        ftactic => exact hJs_sc sa trc1 m1 htrc1 hm1)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hw0 := ld_10.isLt
            have hc1 : (ld_10.toNat + 3) % 2 ^ 64 ≤ h.arena_len.toNat := by assumption
            rw [Nat.mod_eq_of_lt (by omega)] at hc1
            have har_csz : ((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4 < vs.arena.length := by
              bv_omega
            refine wp_join_group
              (fun (_sj, ()) m1 =>
                ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
                  ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
              (fun _ ⟨sj, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨trc1, htrc1, hm1⟩)
              (fun _ hJs_j => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let csz := vs.arena[(ld_10.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]
                      have hc0 : (ld_10.toNat + BitVec.toNat (3#64) + csz.toNat) % 2 ^ 64 ≤
                          h.arena_len.toNat := by assumption
                      have hcsz_eq : vs.arena[((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4] =
                          csz := by dsimp only [csz]; congr 1
                      have hcw := csz.isLt
                      have hwend : (ld_10.setWidth 64 + 3#64 +
                          vs.arena[((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4].setWidth 64
                            ).toNat ≤ h.arena_len.toNat := by
                        rw [hcsz_eq]; bv_omega
                      exact connect_loop1_j_wp hcv_le hal_lt hvals_len hwv_len har_len hal_le
                        htrcL htrc_cap hwend h2cv hmL fun sc' trc' m' ht' hm' =>
                          hJs_j (sc', ()) m' ⟨trc', ht', hm'⟩
                  · ftactic => exact ⟨trcL, htrcL, hmL⟩
                  · ftactic => exact ⟨trcL, htrcL, hmL⟩)
        · ftactic => exact ⟨trcL, htrcL, hmL⟩)

/-- C0 AST of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop1Expr
    (ncl two_v alen sat_base upos_base unsat_base vals wvals arena scr trc : Val i64)
    (rest : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  connectLoop1Sub ncl alen two_v sat_base upos_base unsat_base vals wvals arena scr trc rest

/-- Soundness of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public theorem connect_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {rest : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hncl_le : ncl.toNat ≤ h.scratch_cap.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hm : ConnectMem h hp vs R vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf m)
    (hrest : ∀ ulen cb trc1 scr1 m1,
      trc1.length = vs.tarjan_reach.length → scr1.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr1 → ulen.toNat ≤ ncl.toNat →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr1 m1 →
      wp Γ Q X (rest (ulen, cb, ())) m1) :
    wp Γ Q X (connectLoop1Expr ncl (h.cur_vars <<< 1) h.arena_len
      (2200#64 + (ncl <<< 1)) (2200#64 + (ncl <<< 1) + ncl)
      (2200#64 + (ncl <<< 1) + ncl + ncl)
      h.values h.walk_vals h.arena h.scratch_buf h.tarjan_reach rest) m := by
  have hsh_ncl : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_loop_inv
    (Inv := fun (ulen, cb, ()) mL =>
      ∃ trcL scrL, trcL.length = vs.tarjan_reach.length ∧ scrL.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scrL ∧
        ulen.toNat ≤ ncl.toNat ∧ cb.toNat ≤ ncl.toNat ∧
        ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (μ := fun (_, cb, ()) _ => ncl.toNat - cb.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs.tarjan_reach, vs.scratch_buf, rfl, rfl, walkScrPrefixPres_refl _,
            Nat.zero_le _, Nat.zero_le _, hm⟩)
    (fun _ ⟨ulen, cb, ⟨⟩⟩ mL ⟨trcL, scrL, htrcL, hscrL, hpreL, hulen_le, hcb_le, hmL⟩ ihL => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcb_lt : cb.toNat < ncl.toNat := by assumption
            have hsh_cb : (cb <<< (1 : Nat)).toNat = 2 * cb.toNat := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            have hcb1 : (cb + 1 : BitVec 64).toNat = cb.toNat + 1 := by bv_omega
            refine wp_join_group
              (fun (_sc, ()) m1 =>
                ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
                  ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
              (fun _ ⟨sc, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_sat pk0 hpk0 hpk0l hmsat
                    have hpre_sat : WalkScrPrefixPres vs.scratch_buf pk0 := by
                      rw [hpk0]
                      exact walkScrPrefixPres_trans hpreL (connect_sat_ge hsc h5ncl hcb_lt |>
                        walkScrPrefixPres_set_ge)
                    refine wp_join_group
                      (fun (ulen', ()) m2 =>
                        ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                          WalkScrPrefixPres vs.scratch_buf scr2 ∧ ulen'.toNat ≤ ncl.toNat ∧
                          ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr2 m2)
                      (fun _ ⟨ulen', ⟨⟩⟩ m2 ⟨scr2, hscr2, hpre2, hu2, hm2⟩ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨trc1, scr2, htrc1, hscr2, hpre2, hu2, by omega, hm2⟩)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join0
                              (fun m2 =>
                                ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                  WalkScrPrefixPres vs.scratch_buf scr2 ∧
                                  ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr2 m2)
                              (fun _ m2 ⟨scr2, hscr2, hpre2, hm2⟩ => by
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _ pk hpk hpkl hmpk
                                    refine ⟨pk, by omega, ?_, hulen_le, by framecalc using hmpk⟩
                                    rw [hpk]
                                    exact walkScrPrefixPres_trans hpre2
                                      (walkScrPrefixPres_set_ge (connect_upos_ge hsc h5ncl hcb_lt)))
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hult : ulen.toNat < ncl.toNat := by assumption
                                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 hpk2l hm2
                                      refine ⟨pk2, by omega, ?_, by bv_omega,
                                        by framecalc using hm2⟩
                                      rw [hpk2, hpk1]
                                      exact walkScrPrefixPres_trans hpre_sat
                                        (walkScrPrefixPres_trans
                                          (walkScrPrefixPres_set_ge
                                            (connect_upos_ge hsc h5ncl hcb_lt))
                                          (walkScrPrefixPres_set_ge
                                            (connect_unsat_ge hsc h5ncl hult)))
                                  · ftactic =>
                                      exact ⟨pk0, by omega, hpre_sat, by framecalc using hmsat⟩
                                  · ftactic =>
                                      exact ⟨pk0, by omega, hpre_sat, by framecalc using hmsat⟩)))
              (fun _ hJs_sc => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact connect_loop1_bin_wp hcv_le hvals_len hwv_len htrc_len htrcL h2cv hmL
                        fun sc' trc' m' ht' hm' => hJs_sc (sc', ()) m' ⟨trc', ht', hm'⟩
                  · ftactic =>
                      exact connect_loop1_large_wp hcv_le hal_lt hvals_len hwv_len har_len hal_le
                        htrc_len htrcL h2cv hmL
                        fun sc' trc' m' ht' hm' => hJs_sc (sc', ()) m' ⟨trc', ht', hm'⟩)
        · ftactic => exact hrest ulen cb trcL scrL mL htrcL hscrL hpreL hulen_le hmL)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
