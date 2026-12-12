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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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

public theorem connect_lim_avail {scap : Nat} {ncl : BitVec 64} {off : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hoff : off.toNat ≤ scap - (2200 + 5 * ncl.toNat)) :
    off.toNat +
      ((BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)) - off).toNat ≤
        scap - (2200 + 5 * ncl.toNat) := by
  have hrem := connect_rem_eq hsc h5
  bv_omega

c0_subexpr_slice! connectLoop1Sub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group] cut [raw rest at [body 0, to_jnz, jnzF]]
private c0_subexpr! connectLoop1BinSub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group]
private c0_subexpr! connectLoop1LargeSub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]
private c0_subexpr! connectLoop1JSub from connectLoop1LargeSub at
  [entry, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

private noncomputable abbrev connectLoop1JExpr (two_v vals wvals arena trc : Val i64)
    (w0 csz : Val i32) (Js_out : Cont [i32]) : Expr Val Cont [i64] :=
  connectLoop1JSub two_v vals wvals arena trc w0 csz (Js_out, ())

private def L1TrcMem (p_vals p_arena p_wvals p_trc : BitVec 64)
    (vals wvals : List (BitVec 8)) (arena trc : List (BitVec 32))
    (R1 : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array (t := i8) p_vals vals ⋆ array (t := i32) p_arena arena ⋆
    array (t := i8) p_wvals wvals ⋆ array (t := i32) p_trc trc ⋆ R1) m

private theorem connect_loop1_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {two_v p_vals p_wvals p_arena p_trc : BitVec 64} {w0 csz : BitVec 32}
    {cv mx alen acap trc_len0 : Nat}
    {vals wvals : List (BitVec 8)} {arena trc : List (BitVec 32)}
    {R1 : Mem 64 → Prop} {m : Mem 64} {Js_out : Cont [i32]}
    (hcv_le : cv ≤ mx)
    (hal_lt : alen < 2 ^ 29)
    (hvals_len : vals.length = 2 * mx)
    (hwv_len : wvals.length = 2 * mx)
    (har_len : arena.length = acap)
    (hal_le : alen ≤ acap)
    (htrc_len : trc.length = trc_len0)
    (htrc_cap : trc_len0 = 2 * mx)
    (hwend : (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ alen)
    (h2cv : two_v.toNat = 2 * cv)
    (hm : L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc R1 m)
    (hJs_out : ∀ sc' trc' m', trc'.length = trc_len0 →
      L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc' R1 m' → Js_out (sc', ()) m') :
    wp Γ Q X (connectLoop1JExpr two_v p_vals p_wvals p_arena p_trc w0 csz Js_out) m := by
  refine wp_loop_inv
    (Inv := fun (_sc, j, ()) mJ =>
      ∃ trcJ, trcJ.length = trc_len0 ∧ j.toNat ≤ csz.toNat ∧
        L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trcJ R1 mJ)
    (μ := fun (_, j, ()) _ => csz.toNat - j.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨trc, htrc_len, Nat.zero_le _, hm⟩)
    (fun _ ⟨sc, j, ⟨⟩⟩ mJ ⟨trcJ, htrcJ, hj_le, hmJ⟩ _ihJ => by
      clear hm
      unfold L1TrcMem at hmJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_lt : j.toNat < csz.toNat := by assumption
            have hjw := j.isLt; have hw0 := w0.isLt; have hcw := csz.isLt
            have hw0_64 : (w0.setWidth 64).toNat = w0.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hcsz_64 : (csz.setWidth 64).toNat = csz.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hsum_le : w0.toNat + 3 + csz.toNat ≤ alen := by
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
                arena.length := by
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hadd3, Nat.mod_eq_of_lt (by omega)]; omega
            refine wp_join_group
              (fun (sc', ()) m1 =>
                ∃ trc1, trc1.length = trc_len0 ∧
                  L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc1 R1 m1)
              (fun _ ⟨sc', ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                clear hmJ
                sym =>
                  fsteps_nogrp
                  · ftactic => bv_omega
                  · ftactic => exact ⟨trc1, htrc1, by bv_omega, hm1⟩)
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
                            ftactic =>
                              exact ⟨trc1, htrc1l.trans htrcJ,
                                by unfold L1TrcMem; exact by framecalc using hm1s⟩)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact rfl
                            · ftactic => exact rfl)
                  · ftactic => exact ⟨trcJ, htrcJ, hmJ⟩
                  · ftactic => exact ⟨trcJ, htrcJ, hmJ⟩)
        · ftactic => exact hJs_out sc trcJ mJ htrcJ hmJ)

private noncomputable abbrev connectLoop1BinExpr (two_v vals wvals trc : Val i64)
    (p_l0 ld_11 : Val i32) (Js_sc : Cont [i32]) : Expr Val Cont [i64] :=
  connectLoop1BinSub two_v vals wvals trc ld_11 (Js_sc, ()) p_l0

private noncomputable abbrev connectLoop1LargeExpr (two_v alen vals wvals arena trc : Val i64)
    (ld_10 : Val i32) (Js_sc : Cont [i32]) : Expr Val Cont [i64] :=
  connectLoop1LargeSub alen two_v vals wvals arena trc ld_10 (Js_sc, ())

private def L1BinMem (p_vals p_wvals p_trc : BitVec 64)
    (vals wvals : List (BitVec 8)) (trc : List (BitVec 32))
    (Rb : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array (t := i8) p_vals vals ⋆ array (t := i8) p_wvals wvals ⋆
    array (t := i32) p_trc trc ⋆ Rb) m

private theorem connect_loop1_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {two_v p_vals p_wvals p_trc : BitVec 64} {p_l0 ld_11 : BitVec 32}
    {cv mx trc_len0 : Nat} {vals wvals : List (BitVec 8)} {trcL : List (BitVec 32)}
    {Rb : Mem 64 → Prop} {mL : Mem 64} {Js_sc : Cont [i32]}
    (hcv_le : cv ≤ mx)
    (hvals_len : vals.length = 2 * mx)
    (hwv_len : wvals.length = 2 * mx)
    (htrc_cap : trc_len0 = 2 * mx)
    (htrcL : trcL.length = trc_len0)
    (h2cv : two_v.toNat = 2 * cv)
    (hmL : L1BinMem p_vals p_wvals p_trc vals wvals trcL Rb mL)
    (hJs_sc : ∀ sc' trc' m', trc'.length = trc_len0 →
      L1BinMem p_vals p_wvals p_trc vals wvals trc' Rb m' → Js_sc (sc', ()) m') :
    wp Γ Q X (connectLoop1BinExpr two_v p_vals p_wvals p_trc p_l0 ld_11 Js_sc) mL := by
  refine wp_join_group
    (fun (_s0, ()) m1 =>
      ∃ trc1, trc1.length = trc_len0 ∧ L1BinMem p_vals p_wvals p_trc vals wvals trc1 Rb m1)
    (fun _ ⟨s0, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
      clear hmL
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group
            (fun (_s1, ()) m2 =>
              ∃ trc2, trc2.length = trc_len0 ∧
                L1BinMem p_vals p_wvals p_trc vals wvals trc2 Rb m2)
            (fun _ ⟨s1, ⟨⟩⟩ m2 ⟨trc2, htrc2, hm2⟩ => by
              clear hm1
              sym =>
                fsteps_nogrp
                ftactic => exact hJs_sc s1 trc2 m2 htrc2 hm2)
            (fun _ _ => by
              unfold L1BinMem at hm1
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
                            exact ⟨trc2, htrc2l.trans htrc1,
                              by unfold L1BinMem; exact by framecalc using hm2s⟩)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact rfl
                          · ftactic => exact rfl)
                · ftactic => exact ⟨trc1, htrc1, hm1⟩
                · ftactic => exact ⟨trc1, htrc1, hm1⟩))
    (fun _ _ => by
      unfold L1BinMem at hmL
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
                  ftactic =>
                    exact ⟨trc1, htrc1l.trans htrcL,
                      by unfold L1BinMem; exact by framecalc using hm1s⟩)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic => exact rfl
                  · ftactic => exact rfl)
        · ftactic => exact ⟨trcL, htrcL, hmL⟩
        · ftactic => exact ⟨trcL, htrcL, hmL⟩)

private theorem connect_loop1_large_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {two_v alen_bv p_vals p_wvals p_arena p_trc : BitVec 64} {ld_10 : Val i32}
    {cv mx acap trc_len0 : Nat}
    {vals wvals : List (BitVec 8)} {arena trcL : List (BitVec 32)}
    {R1 : Mem 64 → Prop} {mL : Mem 64} {Js_sc : Cont [i32]}
    (hcv_le : cv ≤ mx)
    (hal_lt : alen_bv.toNat < 2 ^ 29)
    (hvals_len : vals.length = 2 * mx)
    (hwv_len : wvals.length = 2 * mx)
    (har_len : arena.length = acap)
    (hal_le : alen_bv.toNat ≤ acap)
    (htrc_cap : trc_len0 = 2 * mx)
    (htrcL : trcL.length = trc_len0)
    (h2cv : two_v.toNat = 2 * cv)
    (hmL : L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trcL R1 mL)
    (hJs_sc : ∀ sc' trc' m', trc'.length = trc_len0 →
      L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc' R1 m' → Js_sc (sc', ()) m') :
    wp Γ Q X (connectLoop1LargeExpr two_v alen_bv p_vals p_wvals p_arena p_trc ld_10 Js_sc) mL := by
  refine wp_join_group
    (fun (_sa, ()) m1 =>
      ∃ trc1, trc1.length = trc_len0 ∧
        L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc1 R1 m1)
    (fun _ ⟨sa, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
      clear hmL
      sym =>
        fsteps_nogrp
        ftactic => exact hJs_sc sa trc1 m1 htrc1 hm1)
    (fun _ _ => by
      have hmL_u := hmL; unfold L1TrcMem at hmL_u
      sym =>
        fsteps_nogrp
        · ftactic =>
            clear hmL_u
            have hw0 := ld_10.isLt
            have hc1 : (ld_10.toNat + 3) % 2 ^ 64 ≤ alen_bv.toNat := by assumption
            rw [Nat.mod_eq_of_lt (by omega)] at hc1
            have har_csz : ((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4 < arena.length := by
              bv_omega
            refine wp_join_group
              (fun (_sj, ()) m1 =>
                ∃ trc1, trc1.length = trc_len0 ∧
                  L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc1 R1 m1)
              (fun _ ⟨sj, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                clear hmL
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨trc1, htrc1, hm1⟩)
              (fun _ hJs_j => by
                have hmL_u2 := hmL; unfold L1TrcMem at hmL_u2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      clear hmL_u2
                      have hc0 : (ld_10.toNat + BitVec.toNat (3#64) +
                          arena[ld_10.toNat + 2].toNat) % 2 ^ 64 ≤ alen_bv.toNat := by assumption
                      have hcw := arena[ld_10.toNat + 2].isLt
                      have hwend : (ld_10.setWidth 64 + 3#64 +
                          arena[ld_10.toNat + 2].setWidth 64).toNat ≤ alen_bv.toNat := by
                        change _ ≤ _ at hc0; bv_omega
                      exact connect_loop1_j_wp hcv_le hal_lt hvals_len hwv_len har_len hal_le
                        htrcL htrc_cap hwend h2cv hmL fun sc' trc' m' ht' hm' =>
                          hJs_j (sc', ()) m' ⟨trc', ht', hm'⟩
                  · ftactic => clear hmL_u2; exact ⟨trcL, htrcL, hmL⟩
                  · ftactic => clear hmL_u2; exact ⟨trcL, htrcL, hmL⟩)
        · ftactic => clear hmL_u; exact ⟨trcL, htrcL, hmL⟩)

/-- C0 AST of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop1Expr
    (ncl two_v alen sat_base upos_base unsat_base vals wvals arena scr trc : Val i64)
    (rest : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  connectLoop1Sub ncl alen two_v sat_base upos_base unsat_base vals wvals arena scr trc rest

private def L1FullMem (p_vals p_arena p_wvals p_trc p_scr : BitVec 64)
    (vals wvals : List (BitVec 8)) (arena trc scr : List (BitVec 32))
    (R0 : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array (t := i8) p_vals vals ⋆ array (t := i32) p_arena arena ⋆
    array (t := i8) p_wvals wvals ⋆ array (t := i32) p_trc trc ⋆
    array (t := i32) p_scr scr ⋆ R0) m

private theorem l1Full_to_scr {p_vals p_arena p_wvals p_trc p_scr : BitVec 64}
    {vals wvals : List (BitVec 8)} {arena trc scr : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc scr R0 m) :
    (array (t := i32) p_scr scr ⋆
      (array (t := i8) p_vals vals ⋆ array (t := i32) p_arena arena ⋆
        array (t := i8) p_wvals wvals ⋆ array (t := i32) p_trc trc ⋆ R0)) m := by
  unfold L1FullMem at hm; exact by framecalc using hm

private theorem l1Full_of_scr {p_vals p_arena p_wvals p_trc p_scr : BitVec 64}
    {vals wvals : List (BitVec 8)} {arena trc scr : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) p_scr scr ⋆
      (array (t := i8) p_vals vals ⋆ array (t := i32) p_arena arena ⋆
        array (t := i8) p_wvals wvals ⋆ array (t := i32) p_trc trc ⋆ R0)) m) :
    L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc scr R0 m := by
  unfold L1FullMem; exact by framecalc using hm

private theorem l1Full_to_bin {p_vals p_arena p_wvals p_trc p_scr : BitVec 64}
    {vals wvals : List (BitVec 8)} {arena trc scr : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc scr R0 m) :
    L1BinMem p_vals p_wvals p_trc vals wvals trc
      (array (t := i32) p_arena arena ⋆ array (t := i32) p_scr scr ⋆ R0) m := by
  unfold L1FullMem at hm; unfold L1BinMem; exact by framecalc using hm

private theorem l1Full_of_bin {p_vals p_arena p_wvals p_trc p_scr : BitVec 64}
    {vals wvals : List (BitVec 8)} {arena trc scr : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : L1BinMem p_vals p_wvals p_trc vals wvals trc
      (array (t := i32) p_arena arena ⋆ array (t := i32) p_scr scr ⋆ R0) m) :
    L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc scr R0 m := by
  unfold L1BinMem at hm; unfold L1FullMem; exact by framecalc using hm

private theorem l1Full_to_trc {p_vals p_arena p_wvals p_trc p_scr : BitVec 64}
    {vals wvals : List (BitVec 8)} {arena trc scr : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc scr R0 m) :
    L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc
      (array (t := i32) p_scr scr ⋆ R0) m := by
  unfold L1FullMem at hm; unfold L1TrcMem; exact by framecalc using hm

private theorem l1Full_of_trc {p_vals p_arena p_wvals p_trc p_scr : BitVec 64}
    {vals wvals : List (BitVec 8)} {arena trc scr : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : L1TrcMem p_vals p_arena p_wvals p_trc vals wvals arena trc
      (array (t := i32) p_scr scr ⋆ R0) m) :
    L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc scr R0 m := by
  unfold L1TrcMem at hm; unfold L1FullMem; exact by framecalc using hm

private theorem connect_loop1_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ncl two_v alen_bv p_vals p_wvals p_arena p_scr p_trc : BitVec 64}
    {cv mx acap scap : Nat}
    {vals wvals : List (BitVec 8)} {arena trc0 scr0 : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    {rest : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hsc : scap < 2 ^ 28)
    (hal_lt : alen_bv.toNat < 2 ^ 29)
    (hcv_le : cv ≤ mx)
    (hal_le : alen_bv.toNat ≤ acap)
    (hncl_le : ncl.toNat ≤ scap)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ scap)
    (hvals_len : vals.length = 2 * mx)
    (har_len : arena.length = acap)
    (hwv_len : wvals.length = 2 * mx)
    (htrc_len : trc0.length = 2 * mx)
    (hscr_len : scr0.length = scap)
    (h2cv : two_v.toNat = 2 * cv)
    (hm : L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc0 scr0 R0 m)
    (hrest : ∀ ulen cb trc1 scr1 m1,
      trc1.length = trc0.length → scr1.length = scr0.length →
      WalkScrPrefixPres scr0 scr1 → ulen.toNat ≤ ncl.toNat →
      L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc1 scr1 R0 m1 →
      wp Γ Q X (rest (ulen, cb, ())) m1) :
    wp Γ Q X (connectLoop1Expr ncl two_v alen_bv
      (2200#64 + (ncl <<< 1)) (2200#64 + (ncl <<< 1) + ncl)
      (2200#64 + (ncl <<< 1) + ncl + ncl)
      p_vals p_wvals p_arena p_scr p_trc rest) m := by
  have hsh_ncl : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_loop_inv
    (Inv := fun (ulen, cb, ()) mL =>
      ∃ trcL scrL, trcL.length = trc0.length ∧ scrL.length = scr0.length ∧
        WalkScrPrefixPres scr0 scrL ∧
        ulen.toNat ≤ ncl.toNat ∧ cb.toNat ≤ ncl.toNat ∧
        L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trcL scrL R0 mL)
    (μ := fun (_, cb, ()) _ => ncl.toNat - cb.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨trc0, scr0, rfl, rfl, walkScrPrefixPres_refl _,
            Nat.zero_le _, Nat.zero_le _, hm⟩)
    (fun _ ⟨ulen, cb, ⟨⟩⟩ mL ⟨trcL, scrL, htrcL, hscrL, hpreL, hulen_le, hcb_le, hmL⟩ _ihL => by
      clear hm
      have hmL_scr := l1Full_to_scr hmL
      sym =>
        fsteps_nogrp
        · ftactic =>
            clear hmL_scr
            have hcb_lt : cb.toNat < ncl.toNat := by assumption
            have hsh_cb : (cb <<< (1 : Nat)).toNat = 2 * cb.toNat := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            have hcb1 : (cb + 1 : BitVec 64).toNat = cb.toNat + 1 := by bv_omega
            refine wp_join_group
              (fun (_sc, ()) m1 =>
                ∃ trc1, trc1.length = trc0.length ∧
                  L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena trc1 scrL R0 m1)
              (fun _ ⟨sc, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                clear hmL
                have hm1_scr := l1Full_to_scr hm1
                clear hm1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_sat pk0 hpk0 hpk0l hmsat
                    have hpre_sat : WalkScrPrefixPres scr0 pk0 := by
                      rw [hpk0]
                      exact walkScrPrefixPres_trans hpreL (walkScrPrefixPres_set_ge (by omega))
                    refine wp_join_group
                      (fun (ulen', ()) m2 =>
                        ∃ scr2, scr2.length = scr0.length ∧
                          WalkScrPrefixPres scr0 scr2 ∧ ulen'.toNat ≤ ncl.toNat ∧
                          L1FullMem p_vals p_arena p_wvals p_trc p_scr vals wvals arena
                            trc1 scr2 R0 m2)
                      (fun _ ⟨ulen', ⟨⟩⟩ m2 ⟨scr2, hscr2, hpre2, hu2, hm2⟩ => by
                        clear hmsat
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
                                ∃ scr2, scr2.length = scr0.length ∧
                                  WalkScrPrefixPres scr0 scr2 ∧
                                  (array (t := i32) p_scr scr2 ⋆
                                    (array (t := i8) p_vals vals ⋆
                                      array (t := i32) p_arena arena ⋆
                                      array (t := i8) p_wvals wvals ⋆
                                      array (t := i32) p_trc trc1 ⋆ R0)) m2)
                              (fun _ m2 ⟨scr2, hscr2, hpre2, hm2⟩ => by
                                clear hmsat
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _ pk hpk hpkl hmpk
                                    refine ⟨pk, by omega, ?_, hulen_le,
                                      l1Full_of_scr (by framecalc using hmpk)⟩
                                    rw [hpk]
                                    exact walkScrPrefixPres_trans hpre2
                                      (walkScrPrefixPres_set_ge (by omega)))
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hult : ulen.toNat < ncl.toNat := by assumption
                                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 hpk2l hm2
                                      refine ⟨pk2, by omega, ?_, by bv_omega,
                                        l1Full_of_scr (by framecalc using hm2)⟩
                                      rw [hpk2, hpk1]
                                      exact walkScrPrefixPres_trans hpre_sat
                                        (walkScrPrefixPres_trans
                                          (walkScrPrefixPres_set_ge (by omega))
                                          (walkScrPrefixPres_set_ge (by omega)))
                                  · ftactic =>
                                      exact ⟨pk0, by omega, hpre_sat,
                                        by framecalc using hmsat⟩
                                  · ftactic =>
                                      exact ⟨pk0, by omega, hpre_sat,
                                        by framecalc using hmsat⟩)))
              (fun _ hJs_sc => by
                have hmL_scr2 := l1Full_to_scr hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      clear hmL_scr2
                      exact connect_loop1_bin_wp hcv_le hvals_len hwv_len htrc_len htrcL h2cv
                        (l1Full_to_bin hmL) fun sc' trc' m' ht' hm' =>
                          hJs_sc (sc', ()) m' ⟨trc', ht', l1Full_of_bin hm'⟩
                  · ftactic =>
                      clear hmL_scr2
                      exact connect_loop1_large_wp hcv_le hal_lt hvals_len hwv_len har_len hal_le
                        htrc_len htrcL h2cv (l1Full_to_trc hmL)
                        fun sc' trc' m' ht' hm' =>
                          hJs_sc (sc', ()) m' ⟨trc', ht', l1Full_of_trc hm'⟩)
        · ftactic =>
            clear hmL_scr
            exact hrest ulen cb trcL scrL mL htrcL hscrL hpreL hulen_le hmL)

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
  refine connect_loop1_core_wp
    (R0 := Eq (h.At hp) ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆ R)
    hsc hal_lt hcv_le hal_le hncl_le h5ncl hvals_len har_len hwv_len htrc_len hscr_len h2cv ?_ ?_
  · unfold ConnectMem at hm; unfold L1FullMem; exact by framecalc using hm
  · intro ulen cb trc1 scr1 m1 htrc1 hscr1 hpre1 hulen hm1
    refine hrest ulen cb trc1 scr1 m1 htrc1 hscr1 hpre1 hulen ?_
    unfold L1FullMem at hm1; unfold ConnectMem; exact by framecalc using hm1

end LeanQbe.T.Examples.Kissat.Proofs.Walk
