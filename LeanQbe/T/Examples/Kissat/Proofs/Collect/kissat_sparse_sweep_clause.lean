/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sparse_sweep_clause`
(`Proofs.Collect.kissat_sparse_sweep_clause`)

Verifies `Src.Collect.kissat_sparse_sweep_clause_body` against
`Spec.Collect.sparseSweepClauseSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private abbrev ScPost (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (hp src dst : BitVec 64) (old_sz : BitVec 32) (at_root : Bool)
    (Q : Post [i64]) : Prop :=
  ∀ (r unass' unfl' te' wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
    let h' := collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom'
    DenseHdrBounds h' →
    ArrLensOk h' collectSweepClauseArrs vs' →
    (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
    (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs'.arena[i]? = vs.arena[i]?) →
    (at_root = false →
      r = old_sz.setWidth 64 ∧ h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
      ∀ j < old_sz.toNat, vs'.arena[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]?) →
    (at_root = true →
      Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs' ∧
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
      h.trail_end.toNat ≤ te'.toNat ∧
      (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
      (r = 0xFFFFFFFE#64 → F0.Unsat) ∧
      (r = 0xFFFFFFFD#64 → oom' = 1#64) ∧
      (r ≠ 0xFFFFFFFD#64 → oom' = h.oom) ∧
      (r = 1#64 → h.trail_end.toNat < te'.toNat) ∧
      (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
        (∀ j < r.toNat,
          (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
          (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)))) →
    (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
    Q (r, ()) m'

private theorem sc_at_root_false_wp (Γ : Env) (hp src dst : BitVec 64) (old_sz : BitVec 32)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (h : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz false Q) :
    Func.wp Γ kissat_sparse_sweep_clause_body (hp, src, dst, old_sz, false, ()) m Q X := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hac_lt : h.arena_cap.toNat < 2 ^ 29 := by have := hb.arena_cap_lt; omega
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  let sweepNonArena : List ArrayFieldTag := collectSweepClauseArrs.filter (· ≠ .arena)
  let CopyInv : Nat → Mem 64 → Prop := fun i mL =>
    i ≤ old_sz.toNat ∧
    ∃ arL : List (BitVec 32), arL.length = h.arena_cap.toNat ∧
      (∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + i ≤ k → arL[k]? = vs.arena[k]?) ∧
      (∀ j < i, arL[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆
        (ArrSet h sweepNonArena vs ⋆ R)) mL
  have hm_carve : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (ArrSet h sweepNonArena vs ⋆ R)) m := by
    rw [ArrSet.extract_filter (a := .arena) (by decide) collectSweepClauseArrs_nodup] at hm
    simp only [arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get] at hm
    framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i32) (fun i => BitVec.ofNat 32 i)
        (fun i => old_sz.toNat - i) CopyInv ?_ ?_
      · intro J hJ
        sym =>
          fsteps
          ftactic =>
            exact ⟨Nat.zero_le _, vs.arena, har_len, fun _ _ => rfl,
              fun _ hj => absurd hj (Nat.not_lt_zero _), hm_carve⟩
      · intro J i mL ⟨hi_le, arL, harL, hout, hcp, hmL⟩ hJ
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i < old_sz.toNat := by grind
              have hi32 : i < 2 ^ 32 := Nat.lt_trans hi_lt old_sz.isLt
              have hbv_i : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt hi32
              change old_sz.toNat - ((BitVec.ofNat 32 i).toNat + (1 : BitVec 32).toNat) <
                old_sz.toNat - i
              rw [hbv_i]
              have hbv_1 : (1 : BitVec 32).toNat = 1 := rfl
              rw [hbv_1]
              omega
          · ftactic =>
              have hi_lt : i < old_sz.toNat := by grind
              have hi32 : i < 2 ^ 32 := Nat.lt_trans hi_lt old_sz.isLt
              have hs_ag : arL[src.toNat + 3 + i]? = vs.arena[src.toNat + 3 + i]? :=
                hout (src.toNat + 3 + i) (Or.inr (by omega))
              have hs_orig_lt : src.toNat + 3 + i < vs.arena.length := by omega
              have hd_lt : dst.toNat + 3 + i < arL.length := by omega
              have hs_eq : arL[src.toNat + 3 + i]'(by omega) =
                  vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                rw [List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem hs_orig_lt] at hs_ag
                exact Option.some.inj hs_ag
              have hinc : ((BitVec.ofNat 32 i) + 1#32).toNat = i + 1 := by bv_omega
              have hs_idx :
                  ((src + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 i)) * 4).toNat / 4 =
                    src.toNat + 3 + i := by bv_omega
              have hd_idx :
                  ((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 i)) * 4).toNat / 4 =
                    dst.toNat + 3 + i := by bv_omega
              let ar' := arL.set (dst.toNat + 3 + i)
                (vs.arena[src.toNat + 3 + i]'hs_orig_lt)
              have har'_eq :
                  arL.set
                    (((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 i)) * 4).toNat / 4)
                    (arL[((src + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 i)) *
                      4).toNat / 4]'(by rw [hs_idx]; omega)) = ar' := by
                dsimp only [ar']
                rw [hd_idx]
                congr 1
                simp only [hs_idx]
                exact hs_eq
              have hstep_i : (BitVec.ofNat 32 i).toNat + (1 : BitVec 32).toNat = i + 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32]; rfl
              rw [hstep_i]
              refine ⟨by omega, ar', by rw [List.length_set, harL],
                fun k hk => ?_, fun j hj => ?_, ?_⟩
              · by_cases hke : k = dst.toNat + 3 + i
                · subst hke; omega
                · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hke)]
                  exact hout k (by omega)
              · by_cases hji : j = i
                · subst hji; dsimp only [ar']
                  rw [List.getElem?_set_self hd_lt, List.getElem?_eq_getElem hs_orig_lt]
                · dsimp only [ar']; rw [List.getElem?_set_ne (by omega)]
                  exact hcp j (by omega)
              · rw [← har'_eq]
                framecalc
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by grind
              subst hi_eq
              have hmL_pack :
                  (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL := by
                have hrest_eq : ArrSet h sweepNonArena vs =
                    ArrSet h sweepNonArena (vs.set .arena arL) :=
                  ArrSet.congr_vals fun a ha => by
                    have hne : a ≠ .arena := by
                      simpa only [sweepNonArena, List.mem_filter, decide_eq_true_eq] using
                        (List.mem_filter.mp ha).2
                    exact (ArrVals.get_set_ne vs hne arL).symm
                rw [ArrSet.extract_filter (a := .arena) (by decide) collectSweepClauseArrs_nodup]
                simp only [arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get]
                change (Eq (h.At hp) ⋆
                  (array (t := i32) h.arena arL ⋆ ArrSet h sweepNonArena (vs.set .arena arL)) ⋆
                  R) mL
                rw [← hrest_eq]
                framecalc using hmL
              sym =>
                fsteps
                ftactic =>
                  refine hQ (old_sz.setWidth 64) h.unassigned h.unflushed h.trail_end h.wlen
                    h.wusable h.num_binary h.oom (vs.set .arena arL) mL ?_ ?_ ?_ hout ?_ ?_ ?_
                  · rw [collectSweepClauseHdr_self]; exact hb
                  · rw [collectSweepClauseHdr_self]
                    exact arrLensOk_sweep_set_arena hlen harL
                  · intro a ha
                    have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
                    exact ArrVals.get_set_ne vs hne arL
                  · intro _; exact ⟨rfl, collectSweepClauseHdr_self h,
                      fun a ha => ArrVals.get_set_ne vs ha arL,
                      fun j hj => by change arL[dst.toNat + 3 + j]? = _; exact hcp j hj⟩
                  · intro ht; exact Bool.noConfusion ht
                  · rw [collectSweepClauseHdr_self]; exact hmL_pack

private theorem sc_q_sat_early {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hbin0 : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    {new_sz : Nat} (hnz : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q (0xFFFFFFFF#64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hw_ar := level0WitnessInv_with_ar_watch hw_dst (h' := h) (vs' := vs.set .arena arL)
    (by omega) (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin0
  refine hQ 0xFFFFFFFF#64 h.unassigned h.unflushed h.trail_end h.wlen h.wusable h.num_binary h.oom
    (vs.set .arena arL) mL ?_ ?_ ?_ ?_ (fun hf => Bool.noConfusion hf) ?_ ?_
  · rw [collectSweepClauseHdr_self]; exact hb
  · rw [collectSweepClauseHdr_self]; exact arrLensOk_sweep_set_arena hlen harL
  · intro a ha; have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact ArrVals.get_set_ne vs hne arL
  · intro k hk; exact hout k (hk.elim Or.inl fun h1 => Or.inr (by omega))
  · intro _; rw [collectSweepClauseHdr_self]
    exact ⟨hw_ar, hbin0, Nat.le_refl _, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      fun h0 => absurd h0 (by decide), fun h0 => absurd h0 (by decide), fun _ => rfl,
      fun h0 => absurd h0 (by decide),
      fun ⟨_, hle⟩ => by
        change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
        rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega⟩
  · rw [collectSweepClauseHdr_self]; exact hmL

private theorem sc_q_unsat {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hbin0 : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    {new_sz : Nat} (hnz : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    (hunsat : F0.Unsat) {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q (0xFFFFFFFE#64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hw_ar := level0WitnessInv_with_ar_watch hw_dst (h' := h) (vs' := vs.set .arena arL)
    (by omega) (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin0
  refine hQ 0xFFFFFFFE#64 h.unassigned h.unflushed h.trail_end h.wlen h.wusable h.num_binary h.oom
    (vs.set .arena arL) mL ?_ ?_ ?_ ?_ (fun hf => Bool.noConfusion hf) ?_ ?_
  · rw [collectSweepClauseHdr_self]; exact hb
  · rw [collectSweepClauseHdr_self]; exact arrLensOk_sweep_set_arena hlen harL
  · intro a ha; have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact ArrVals.get_set_ne vs hne arL
  · intro k hk; exact hout k (hk.elim Or.inl fun h1 => Or.inr (by omega))
  · intro _; rw [collectSweepClauseHdr_self]
    exact ⟨hw_ar, hbin0, Nat.le_refl _, Or.inl rfl, fun _ => hunsat,
      fun h0 => absurd h0 (by decide), fun _ => rfl, fun h0 => absurd h0 (by decide),
      fun ⟨_, hle⟩ => by
        change (0xFFFFFFFE#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
        rw [show (0xFFFFFFFE#64 : BitVec 64).toNat = 4294967294 from rfl] at hle; omega⟩
  · rw [collectSweepClauseHdr_self]; exact hmL

private theorem sc_q_keep {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hbin0 : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (horig : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    {new_sz : Nat} (hnz3 : 3 ≤ new_sz) (hnz_le : new_sz ≤ old_sz.toNat)
    {arL : List (BitVec 32)} (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    (hlits : ∀ j < new_sz, (arL[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub : List.Sublist (((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8))
    {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q ((BitVec.ofNat 32 new_sz).setWidth 64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hnz32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_le old_sz.isLt
  have hsw : ((BitVec.ofNat 32 new_sz).setWidth 64).toNat = new_sz := by
    rw [Dense.bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]
  have hw_ar := level0WitnessInv_with_ar_watch hw_dst (h' := h) (vs' := vs.set .arena arL)
    (by omega) (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin0
  have hent := sc_entails_of_filter hw_dst horig hdrop
  refine hQ ((BitVec.ofNat 32 new_sz).setWidth 64) h.unassigned h.unflushed h.trail_end h.wlen
    h.wusable h.num_binary h.oom (vs.set .arena arL) mL ?_ ?_ ?_ ?_
    (fun hf => Bool.noConfusion hf) ?_ ?_
  · rw [collectSweepClauseHdr_self]; exact hb
  · rw [collectSweepClauseHdr_self]; exact arrLensOk_sweep_set_arena hlen harL
  · intro a ha; have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact ArrVals.get_set_ne vs hne arL
  · intro k hk; exact hout k (hk.elim Or.inl fun h1 => Or.inr (by omega))
  · intro _; rw [collectSweepClauseHdr_self]
    refine ⟨hw_ar, hbin0, Nat.le_refl _,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hsw]; exact hnz3, by rw [hsw]; exact hnz_le⟩))),
      fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                   change new_sz = 4294967294 at ht; omega,
      fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                   change new_sz = 4294967293 at ht; omega,
      fun _ => rfl,
      fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                   change new_sz = 1 at ht; omega,
      fun _ => ?_⟩
    rw [hsw]
    exact ⟨hlits, hsub, hent⟩
  · rw [collectSweepClauseHdr_self]; exact hmL

private theorem sc_q_bin_oom {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    (hnz2 : 2 ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 2 ≤ k → arL[k]? = vs.arena[k]?)
    {wlen' wu' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hwb : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hlen' : ArrLensOk (pushWatchHdr h wlen' wu') collectSweepClauseArrs
      ((((vs.set .arena arL).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hbin' : BinOnlyWatchesInv F_cur h.cur_vars.toNat wlen'.toNat wvec' wstk')
    {mL : Mem 64}
    (hmL : (Eq (((pushWatchHdr h wlen' wu').set_oom 1#64).At hp) ⋆
      ArrSet ((pushWatchHdr h wlen' wu').set_oom 1#64) collectSweepClauseArrs
        ((((vs.set .arena arL).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
      R) mL) :
    Q (0xFFFFFFFD#64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  let h' := collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu' h.num_binary 1#64
  let vs' := (((vs.set .arena arL).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hh'_eq : (pushWatchHdr h wlen' wu').set_oom 1#64 = h' :=
    collectSweepClauseHdr_set_oom h wlen' wu' 1#64
  have hc_pw : (pushWatchHdr h wlen' wu').CfgEq h' := by cases h; rfl
  have hb' : DenseHdrBounds h' := denseHdrBounds_with_watch hb hwb.wlen_le
  have hlen'' : ArrLensOk h' collectSweepClauseArrs vs' := col_arrLensOk_congr_hdr hc_pw hlen'
  have hw' := level0WitnessInv_with_ar_watch hw_dst (h' := h') (vs' := vs')
    (by omega) (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin'
  refine hQ 0xFFFFFFFD#64 h.unassigned h.unflushed h.trail_end wlen' wu' h.num_binary 1#64
    vs' mL hb' hlen'' ?_ ?_ (fun hf => Bool.noConfusion hf) ?_ ?_
  · intro a ha
    have h1 : a ≠ .wsort := fun e => ha (by rw [e]; decide)
    have h2 : a ≠ .watch_stk := fun e => ha (by rw [e]; decide)
    have h3 : a ≠ .watch_vec := fun e => ha (by rw [e]; decide)
    have h4 : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact (ArrVals.get_set_ne _ h1 _).trans ((ArrVals.get_set_ne _ h2 _).trans
      ((ArrVals.get_set_ne _ h3 _).trans (ArrVals.get_set_ne _ h4 _)))
  · intro k hk; exact hout k (hk.elim Or.inl fun h1 => Or.inr (by omega))
  · intro _; exact ⟨hw', hbin', Nat.le_refl _, Or.inr (Or.inl rfl),
      fun h0 => absurd h0 (by decide), fun _ => rfl, fun h0 => absurd h0 (by decide),
      fun h0 => absurd h0 (by decide),
      fun ⟨_, hle⟩ => by
        change (0xFFFFFFFD#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
        rw [show (0xFFFFFFFD#64 : BitVec 64).toNat = 4294967293 from rfl] at hle; omega⟩
  · change (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) mL
    rw [← hh'_eq]; exact hmL

private theorem sc_q_bin_ok {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    (hnz2 : 2 ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 2 ≤ k → arL[k]? = vs.arena[k]?)
    {wlen' wu' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hwb : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hlen' : ArrLensOk (pushWatchHdr h wlen' wu') collectSweepClauseArrs
      ((((vs.set .arena arL).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hbin' : BinOnlyWatchesInv F_cur h.cur_vars.toNat wlen'.toNat wvec' wstk')
    {mL : Mem 64}
    (hmL : (Eq (((pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)).At hp) ⋆
      ArrSet ((pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64))
        collectSweepClauseArrs
        ((((vs.set .arena arL).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
      R) mL) :
    Q (0xFFFFFFFF#64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  let h' := collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu'
    (h.num_binary + 1#64) h.oom
  let vs' := (((vs.set .arena arL).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hh'_eq : (pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64) = h' :=
    collectSweepClauseHdr_inc_nb h wlen' wu' (h.num_binary + 1#64)
  have hc_pw : (pushWatchHdr h wlen' wu').CfgEq h' := by cases h; rfl
  have hb' : DenseHdrBounds h' := denseHdrBounds_with_watch hb hwb.wlen_le
  have hlen'' : ArrLensOk h' collectSweepClauseArrs vs' := col_arrLensOk_congr_hdr hc_pw hlen'
  have hw' := level0WitnessInv_with_ar_watch hw_dst (h' := h') (vs' := vs')
    (by omega) (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin'
  refine hQ 0xFFFFFFFF#64 h.unassigned h.unflushed h.trail_end wlen' wu' (h.num_binary + 1#64) h.oom
    vs' mL hb' hlen'' ?_ ?_ (fun hf => Bool.noConfusion hf) ?_ ?_
  · intro a ha
    have h1 : a ≠ .wsort := fun e => ha (by rw [e]; decide)
    have h2 : a ≠ .watch_stk := fun e => ha (by rw [e]; decide)
    have h3 : a ≠ .watch_vec := fun e => ha (by rw [e]; decide)
    have h4 : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact (ArrVals.get_set_ne _ h1 _).trans ((ArrVals.get_set_ne _ h2 _).trans
      ((ArrVals.get_set_ne _ h3 _).trans (ArrVals.get_set_ne _ h4 _)))
  · intro k hk; exact hout k (hk.elim Or.inl fun h1 => Or.inr (by omega))
  · intro _; exact ⟨hw', hbin', Nat.le_refl _, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      fun h0 => absurd h0 (by decide), fun h0 => absurd h0 (by decide), fun _ => rfl,
      fun h0 => absurd h0 (by decide),
      fun ⟨_, hle⟩ => by
        change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
        rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega⟩
  · change (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) mL
    rw [← hh'_eq]; exact hmL

private theorem sc_q_assign0 {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcl0 : h.cur_level = 0#64)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hbin0 : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    (hnz1 : 1 ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 1 ≤ k → arL[k]? = vs.arena[k]?)
    {ulit : BitVec 32} (hulit_lt : ulit.toNat < 2 * h.cur_vars.toNat)
    (hval0 : vs.values[ulit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ulit.toNat]))
    {m' : Mem 64}
    (hm' :
      let vs_ar := vs.set .arena arL
      let v := ulit.toNat / 2
      let h' := assignHdrSet h ulit vs_ar.flags 0#32
      let vals' := (vs_ar.values.set ulit.toNat 1#8).set (ulit.toNat ^^^ 1) 0xFF#8
      let ph' :=
        if h.probing = 0#64 then
          vs_ar.phases.set v (if (ulit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
        else vs_ar.phases
      let fl' := vs_ar.flags.set v (vs_ar.flags[v]?.getD 0#32 &&& ~~~1#32)
      let lvl' := vs_ar.level.set v 0#32
      let rsns' := vs_ar.reason.set v 0xFFFFFFFF#32
      let tpos' := vs_ar.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
      let trl' := vs_ar.trail.set h.trail_end.toNat ulit
      let vs' := ((((((vs_ar.set .values vals').set .phases ph').set .flags fl').set .level
        lvl').set .reason rsns').set .trail trl').set .trail_pos tpos'
      (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m') :
    Q (1#64, ()) m' := by
  have hmv_lt := hb.max_vars_lt; have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hcv_le := hb.cur_vars_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hph_len : vs.phases.length = h.max_vars.toNat := hlen .phases (by decide)
  let vs_ar := vs.set .arena arL
  have hw_ar := level0WitnessInv_with_ar_watch hw_dst (h' := h) (vs' := vs_ar)
    (by omega) (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin0
  have hb_dst : DenseHdrBounds (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) :=
    { hb with
      arena_len_le := (by
        show (BitVec.ofNat 64 dst.toNat).toNat ≤ h.arena_cap.toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) }
  have hlen_ar : ArrLensOk (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) densePropArrs vs_ar :=
    arrLensOk_sweep_to_denseProp (arrLensOk_sweep_set_arena hlen harL)
  let v := ulit.toNat / 2
  let ph' :=
    if h.probing = 0#64 then
      vs_ar.phases.set v (if (ulit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
    else vs_ar.phases
  let fl' := vs_ar.flags.set v (vs_ar.flags[v]?.getD 0#32 &&& ~~~1#32)
  have hfl'_len : fl'.length = h.max_vars.toNat := by
    dsimp [fl', vs_ar]; rw [List.length_set]; exact hfl_len
  have hph'_len : ph'.length = h.max_vars.toNat := by
    dsimp only [ph', vs_ar]
    split
    · change (vs.phases.set v _).length = h.max_vars.toNat
      rw [List.length_set, hph_len]
    · exact hph_len
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned
      (h := h.set_arena_len (BitVec.ofNat 64 dst.toNat)) (vs := vs_ar) hw_ar hulit_lt hval0
  have hte64_lt : h.trail_end.toNat + 1 < 2 ^ 64 := by
    unfold dimacsBound at hmv_lt; omega
  have hte_inc : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hte64_lt]
  have hass := level0WitnessInv_assignLvl0 hb_dst hlen_ar hw_ar hulit_lt hval0 hent
    hfl'_len hph'_len (assignHdrSet h ulit vs_ar.flags 0#32).unassigned (h.unflushed + 1#64)
  let h' := assignHdrSet h ulit vs_ar.flags 0#32
  have hh'_eq : h' = collectSweepClauseHdr h (assignHdrSet h ulit vs.flags 0#32).unassigned
      (h.unflushed + 1#64) (h.trail_end + 1#64) h.wlen h.wusable h.num_binary h.oom :=
    collectSweepClauseHdr_assign0 h ulit vs.flags
  have hdst_ass : ((((h.set_arena_len (BitVec.ofNat 64 dst.toNat)).set_trail_end
      ((h.set_arena_len (BitVec.ofNat 64 dst.toNat)).trail_end + 1#64)).set_unassigned
      h'.unassigned).set_unflushed (h.unflushed + 1#64)) =
      h'.set_arena_len (BitVec.ofNat 64 dst.toNat) := by
    dsimp only [h']
    cases h
    simp only [assignHdrSet, FullHdr.set_arena_len, FullHdr.set_trail_end,
      FullHdr.set_unassigned, FullHdr.set_unflushed, ↓reduceIte]
  let vals' := (vs_ar.values.set ulit.toNat 1#8).set (ulit.toNat ^^^ 1) 0xFF#8
  let lvl' := vs_ar.level.set v 0#32
  let rsns' := vs_ar.reason.set v 0xFFFFFFFF#32
  let tpos' := vs_ar.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
  let trl' := vs_ar.trail.set h.trail_end.toNat ulit
  let vs' := ((((((vs_ar.set .values vals').set .phases ph').set .flags fl').set .level
    lvl').set .reason rsns').set .trail trl').set .trail_pos tpos'
  have hvs'_eq :
      ({ vs_ar with
        values := vals'
        flags := fl'
        level := lvl'
        reason := rsns'
        trail := trl'
        trail_pos := tpos'
        phases := ph' } : ArrVals) = vs' := by
    cases vs; rfl
  have hw' : Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs' := by
    rw [← hdst_ass, ← hvs'_eq]; exact hass.2.2
  have hb' : DenseHdrBounds h' := by
    have hb0 := hass.1; rw [hdst_ass] at hb0
    exact { hb0 with arena_len_le := hb.arena_len_le }
  have hlen'' : ArrLensOk h' collectSweepClauseArrs vs' :=
    arrLensOk_sweep_of_assign0 (arrLensOk_sweep_set_arena hlen harL) hfl'_len hph'_len rfl
  have hbin' : BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat
      vs'.watch_vec vs'.watch_stk := hbin0
  have hma : vs'.arena = arL := rfl
  refine hQ 1#64 (assignHdrSet h ulit vs.flags 0#32).unassigned (h.unflushed + 1#64)
    (h.trail_end + 1#64) h.wlen h.wusable h.num_binary h.oom vs' m'
    (by rw [← hh'_eq]; exact hb') (by rw [← hh'_eq]; exact hlen'') ?_ ?_
    (fun hf => Bool.noConfusion hf) ?_ (by rw [← hh'_eq]; exact hm')
  · intro a ha
    have h1 : a ≠ .trail_pos := fun e => ha (by rw [e]; decide)
    have h2 : a ≠ .trail := fun e => ha (by rw [e]; decide)
    have h3 : a ≠ .reason := fun e => ha (by rw [e]; decide)
    have h4 : a ≠ .level := fun e => ha (by rw [e]; decide)
    have h5 : a ≠ .flags := fun e => ha (by rw [e]; decide)
    have h6 : a ≠ .phases := fun e => ha (by rw [e]; decide)
    have h7 : a ≠ .values := fun e => ha (by rw [e]; decide)
    have h8 : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact (ArrVals.get_set_ne _ h1 _).trans ((ArrVals.get_set_ne _ h2 _).trans
      ((ArrVals.get_set_ne _ h3 _).trans ((ArrVals.get_set_ne _ h4 _).trans
      ((ArrVals.get_set_ne _ h5 _).trans ((ArrVals.get_set_ne _ h6 _).trans
      ((ArrVals.get_set_ne _ h7 _).trans (ArrVals.get_set_ne _ h8 _)))))))
  · intro k hk; rw [hma]; exact hout k (hk.elim Or.inl fun h1 => Or.inr (by omega))
  · intro _; rw [← hh'_eq]
    refine ⟨hw', hbin', by show h.trail_end.toNat ≤ (h.trail_end + 1#64).toNat; omega,
      Or.inr (Or.inr (Or.inl rfl)), fun h0 => absurd h0 (by decide),
      fun h0 => absurd h0 (by decide), fun _ => rfl, fun _ => by omega,
      fun ⟨_, hle⟩ => by
        change (1#64 : BitVec 64).toNat ≤ _ at hle; contradiction⟩

private theorem sc_pop_watch_restore_bin {F_cur : List (List Nat)} {cv wl0 wl2 : Nat}
    {wvec0 wstk0 wvec1 wstk1 wvec2 wstk2 wvec3 wstk3 : List (BitVec 32)} {l0 l1 : Nat}
    (hb0 : BinOnlyWatchesInv F_cur cv wl0 wvec0 wstk0)
    (hb2 : BinOnlyWatchesInv F_cur cv wl2 wvec2 wstk2)
    (hlay3 : WatchStackLayout cv wl2 wvec3 wstk3) (hl0 : l0 < 2 * cv)
    (hs1 : watchSize wvec1 l0 = watchSize wvec0 l0 + 1)
    (hp1 : ∀ k < watchSize wvec0 l0,
      wstk1[watchOff wvec1 l0 + k]? = wstk0[watchOff wvec0 l0 + k]?)
    (hoth2 : ∀ l < 2 * cv, l ≠ l1 →
      watchSize wvec2 l = watchSize wvec1 l ∧
      ∀ k < watchSize wvec1 l, wstk2[watchOff wvec2 l + k]? = wstk1[watchOff wvec1 l + k]?)
    (hf2 : l1 < 2 * cv →
      watchSize wvec2 l1 = watchSize wvec1 l1 ∧
      ∀ k < watchSize wvec1 l1, wstk2[watchOff wvec2 l1 + k]? = wstk1[watchOff wvec1 l1 + k]?)
    (hl1 : l1 < 2 * cv)
    (hoth3 : ∀ l < 2 * cv, l ≠ l0 →
      watchOff wvec3 l = watchOff wvec2 l ∧ watchSize wvec3 l = watchSize wvec2 l ∧
      ∀ k < watchSize wvec2 l, wstk3[watchOff wvec3 l + k]? = wstk2[watchOff wvec2 l + k]?)
    (hsz3 : watchSize wvec3 l0 = watchSize wvec2 l0 - 1)
    (hpre3 : ∀ k < watchSize wvec2 l0 - 1,
      wstk3[watchOff wvec3 l0 + k]? = wstk2[watchOff wvec2 l0 + k]?) :
    BinOnlyWatchesInv F_cur cv wl2 wvec3 wstk3 := by
  have h2_0 : watchSize wvec2 l0 = watchSize wvec1 l0 ∧
      ∀ k < watchSize wvec1 l0, wstk2[watchOff wvec2 l0 + k]? = wstk1[watchOff wvec1 l0 + k]? := by
    by_cases he : l0 = l1
    · rw [he] at hl0 ⊢; exact hf2 hl1
    · exact hoth2 l0 hl0 he
  refine binOnlyWatchesInv_pop_bin hb0 hb2 hlay3 hl0 ⟨by omega, fun k hk => ?_⟩
    (fun l hl hne => let ⟨_, hs, hp⟩ := hoth3 l hl hne; ⟨hs, hp⟩)
  exact ((hpre3 k (by omega)).trans (h2_0.2 k (by omega))).trans (hp1 k hk)

private theorem sc_bv32_shr1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by grind

private abbrev scBinBranchAst (hp : BitVec 64) (l0 l1 : BitVec 32) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
    (Arg.var hp, Arg.var l0, Arg.var (l1 &&& 2147483647#32 ||| 2147483648#32, ()).fst,
      Arg.imm 0, Arg.imm 1, PUnit.unit)
    fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
        (Arg.var hp, Arg.var l1, Arg.var (l0 &&& 2147483647#32 ||| 2147483648#32, ()).fst,
          Arg.imm 0, Arg.imm 1, PUnit.unit)
        fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
            fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.imm 1, PUnit.unit) }
                fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                  fun p_1 => Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst)
                    (Expr.ret (Arg.imm 4294967295, PUnit.unit)))
          (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_pop_watch"
            (Arg.var hp, Arg.var l0, Arg.imm 1, PUnit.unit) fun _ =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 760, PUnit.unit) }
              fun p => Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                (Expr.ret (Arg.imm 4294967293, PUnit.unit))))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 760, PUnit.unit) }
        fun p => Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
          (Expr.ret (Arg.imm 4294967293, PUnit.unit)))

private theorem sc_bin_branch_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32) (mL : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hbin0 : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q)
    (hnz2 : 2 ≤ old_sz.toNat) (arL : List (BitVec 32)) (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 2 ≤ k → arL[k]? = vs.arena[k]?)
    (l0 l1 : BitVec 32) (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hent01 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hmL_pack : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    wp Γ Q X (scBinBranchAst hp l0 l1) mL := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmv_lt : h.max_vars.toNat < 2 ^ 29 := by have := hb.max_vars_lt; omega
  have hcv_le := hb.cur_vars_le
  have hb0_p := sc_bv32_bin_watch_props (l := l1) (by omega)
  have hb1_p := sc_bv32_bin_watch_props (l := l0) (by omega)
  let vs0 := vs.set .arena arL
  dsimp only [scBinBranchAst]
  sym =>
    fcall (pushWatchSweepSpec_of_spec hPush)
    · ftactic =>
        rename_i ok1 wvec1 wstk1 wsort1 wlen1 wu1 m1 hwb1 hlen1 hlay1 hoth1 hok1t hok1f
        let h1 := pushWatchHdr h wlen1 wu1
        let vs1 := ((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
        have hbin1 := binOnlyWatchesInv_push_bin hbin0 hlay1 hl0_lt hl1_lt (by omega)
          hent01 hoth1 (fun h => let ⟨_, _, h1, h2, h3, _⟩ := hok1t h; ⟨hl0_lt, h1, h2, h3⟩)
          (fun h hl => (hok1f h).1 hl)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hok1_t : ok1 = true := by assumption
              sym =>
                fcall (pushWatchSweepSpec_of_spec hPush)
                · ftactic =>
                    rename_i ok2 wvec2 wstk2 wsort2 wlen2 wu2 m2 hwb2 hlen2 hlay2 hoth2
                      hok2t hok2f
                    let h2 := pushWatchHdr h1 wlen2 wu2
                    let vs2 := ((vs1.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
                    have hbin2 := binOnlyWatchesInv_push_bin hbin1 hlay2 hl1_lt hl0_lt
                      (by omega) (sc_entails_swap2 hent01) hoth2
                      (fun h => let ⟨_, _, h1, h2, h3, _⟩ := hok2t h; ⟨hl1_lt, h1, h2, h3⟩)
                      (fun h hl => (hok2f h).1 hl)
                    have hw12_len : pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2 =
                        pushWatchHdr h wlen2 wu2 := by cases h; rfl
                    have hvs12 :
                        ((((((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort
                          wsort1).set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2) =
                        (((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2) := by
                      cases vs; rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          sym =>
                            fsteps
                            ftactic =>
                              rw [hw12_len, hvs12] at hlen2
                              exact sc_q_bin_ok hb hlen hds hsro hw_dst hQ hnz2 harL hout
                                (hw12_len ▸ hwb2) hlen2 hbin2
                                (by rw [← hw12_len, ← hvs12]; framecalc)
                      · ftactic =>
                          have hok2_f : ok2 = false := by assumption
                          have hsz_l0 : 1 ≤ watchSize wvec2 l0.toNat := by
                            obtain ⟨_, _, hs1, _, _⟩ := hok1t hok1_t
                            have hs2 : watchSize wvec2 l0.toNat = watchSize wvec1 l0.toNat := by
                              by_cases h01 : l0.toNat = l1.toNat
                              · rw [h01] at hl0_lt ⊢; exact ((hok2f hok2_f).1 hl0_lt).1
                              · exact (hoth2 l0.toNat hl0_lt h01).1
                            rw [hs2, hs1]; omega
                          sym =>
                            fcall (popWatchSweepSpec_of_spec hPop)
                            · ftactic =>
                                rename_i wvec3 wstk3 wu3 m3 hlen3 hlay3 hoth3 _ hsz3 hpre3
                                have h2_3 :
                                    ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable
                                      wu3) = pushWatchHdr h wlen2 wu3 := by cases h; rfl
                                have hvs23 :
                                    ((((((((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set
                                      .wsort wsort1).set .watch_vec wvec2).set .watch_stk
                                      wstk2).set .wsort wsort2).set .watch_vec wvec3).set
                                      .watch_stk wstk3) =
                                    (((vs0.set .watch_vec wvec3).set .watch_stk wstk3).set
                                      .wsort wsort2) := by cases vs; rfl
                                have hbin3 := sc_pop_watch_restore_bin hbin0 hbin2 hlay3 hl0_lt
                                  (hok1t hok1_t).2.2.1 (hok1t hok1_t).2.2.2.1 hoth2
                                  (hok2f hok2_f).1 hl1_lt hoth3 hsz3 hpre3
                                have hwb3 : WatchHdrBounds (pushWatchHdr h wlen2 wu3) :=
                                  ⟨hwb2.max_vars_lt, hwb2.wcap_lt, hwb2.cur_vars_le, hwb2.wlen_le⟩
                                sym =>
                                  fsteps
                                  ftactic =>
                                    rw [h2_3, hvs23] at hlen3
                                    exact sc_q_bin_oom hb hlen hds hsro hw_dst hQ hnz2 harL hout
                                      hwb3 hlen3 hbin3 (by rw [← h2_3, ← hvs23]; framecalc)
                            · ftactic => exact hlay2
                            · ftactic => exact hl0_lt
                            · ftactic => exact hsz_l0
                · ftactic => exact hlay1
          · ftactic =>
              sym =>
                fsteps
                ftactic =>
                  exact sc_q_bin_oom hb hlen hds hsro hw_dst hQ hnz2 harL hout hwb1 hlen1 hbin1
                    (by framecalc)
    · ftactic => exact denseHdrBounds_to_watch hb
    · ftactic => exact arrLensOk_sweep_set_arena hlen harL
    · ftactic => exact hbin0.layout

private theorem sc_at_root_true_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (h : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcl0 : h.cur_level = 0#64)
    (hlits0 : ∀ j < old_sz.toNat,
      (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hw_dst : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs)
    (hbin0 : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (horig : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hm : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz true Q) :
    Func.wp Γ kissat_sparse_sweep_clause_body (hp, src, dst, old_sz, true, ()) m Q X := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmv_lt : h.max_vars.toNat < 2 ^ 29 := by have := hb.max_vars_lt; omega
  have hac_lt : h.arena_cap.toNat < 2 ^ 29 := by have := hb.arena_cap_lt; omega
  have hwc_lt : h.wcap.toNat < 2 ^ 29 := by have := hb.wcap_lt; omega
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hlv_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hva_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  let sweepRoot4 : List ArrayFieldTag := [.arena, .flags, .level, .values]
  let sweepRootRest : List ArrayFieldTag := collectSweepClauseArrs.filter (· ∉ sweepRoot4)
  have hsub4 : sweepRoot4 ⊆ collectSweepClauseArrs := by decide
  have hnd4 : sweepRoot4.Nodup := by decide
  let pack4 : ∀ (arL : List (BitVec 32)) (mX : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i8) h.values vs.values ⋆
        (ArrSet h sweepRootRest vs ⋆ R)) mX →
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mX := by
    intro arL mX hmX
    have hrest_eq : ArrSet h sweepRootRest vs =
        ArrSet h sweepRootRest (vs.set .arena arL) :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .arena := by
          have hmem : a ∉ sweepRoot4 := by
            simpa only [sweepRootRest, List.mem_filter, decide_eq_true_eq] using
              (List.mem_filter.mp ha).2
          exact fun e => hmem (e ▸ by decide)
        exact (ArrVals.get_set_ne vs hne arL).symm
    rw [ArrSet.carve sweepRoot4 hsub4 collectSweepClauseArrs_nodup hnd4, ← hrest_eq]
    simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hmX
  have hm_carve : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i8) h.values vs.values ⋆ (ArrSet h sweepRootRest vs ⋆ R)) m := by
    rw [ArrSet.carve sweepRoot4 hsub4 collectSweepClauseArrs_nodup hnd4] at hm
    simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get] at hm
    framecalc using hm
  clear hm
  let SweepInv : (Nat × Nat) → Mem 64 → Prop := fun (new_sz, i) mL =>
    new_sz ≤ i ∧ i ≤ old_sz.toNat ∧
    ∃ arL : List (BitVec 32), arL.length = h.arena_cap.toNat ∧
      (∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?) ∧
      (∀ j < new_sz, (arL[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      List.Sublist (((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat)
        (((vs.arena.drop (src.toNat + 3)).take i).map BitVec.toNat) ∧
      (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take i).map BitVec.toNat,
        l ∈ ((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat ∨
          (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i8) h.values vs.values ⋆
        (ArrSet h sweepRootRest vs ⋆ R)) mL
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i32, i32])
        (fun (new_sz, i) => (BitVec.ofNat 32 new_sz, BitVec.ofNat 32 i, ()))
        (fun (_, i) => old_sz.toNat - i) SweepInv ?_ ?_
      · intro J hJ
        sym =>
          fsteps
          ftactic =>
            exact hJ (0, 0) m ⟨Nat.zero_le _, Nat.zero_le _, vs.arena, har_len, fun _ _ => rfl,
              fun _ hj => absurd hj (Nat.not_lt_zero _), List.nil_sublist _,
              fun _ h => by simp at h, hm_carve⟩
      · intro J ⟨new_sz, i⟩ mL ⟨hnz_i, hi_le, arL, harL, hout, hlits, hsub, hdrop, hmL⟩ hJ
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i < old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              have hi32 : i < 2 ^ 32 := Nat.lt_trans hi_lt old_sz.isLt
              have hnz32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i hi32
              have hs_ag : arL[src.toNat + 3 + i]? = vs.arena[src.toNat + 3 + i]? :=
                hout (src.toNat + 3 + i) (Or.inr (by omega))
              have hs_orig_lt : src.toNat + 3 + i < vs.arena.length := by omega
              have hs_eq : arL[src.toNat + 3 + i]'(by omega) =
                  vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                rw [List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem hs_orig_lt] at hs_ag
                exact Option.some.inj hs_ag
              have hlit_lt := hlits0 i hi_lt
              rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some] at hlit_lt
              have hv_lt : (arL[src.toNat + 3 + i]'(by omega) >>> 1#32).toNat <
                  h.cur_vars.toNat := by
                rw [hs_eq, sc_bv32_shr1]; omega
              refine wp_join0 (fun m1 => m1 = mL) ?_ ?_
              · intro Js m1 hm1; subst m1
                rw [Blocks.get_here]; dsimp only
                refine wp_join_state1 (t := i32) (fun nsz => BitVec.ofNat 32 nsz)
                  (fun nsz m2 => SweepInv (nsz, i + 1) m2) ?_ ?_
                · intro Js1 nsz m2 hInv2
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps
                    ftactic =>
                      have hbi : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by bv_omega
                      rw [hbi]
                      exact hJ (nsz, i + 1) m2
                        (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i)) hInv2
                · intro Js1 hJs1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join0 (fun m2 => m2 = mL) ?_ ?_
                      · intro Js2 m2 hm2; subst m2
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps
                          ftactic =>
                            let lit := vs.arena[src.toNat + 3 + i]'hs_orig_lt
                            have hlit_eq : vs.arena[src.toNat + 3 + i]? = some lit :=
                              List.getElem?_eq_getElem hs_orig_lt
                            have hstep := sc_step_keep (src := src.toNat) (dst := dst.toNat)
                              (old_sz := old_sz.toNat) (new_sz := new_sz) (i := i)
                              hsro har_len hal_le hds hi_lt hnz_i harL hout hlits hsub hdrop
                              hlit_eq hlit_lt
                            let ar' := arL.set (dst.toNat + 3 + new_sz) lit
                            have h_idx :
                                ((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) *
                                  4).toNat / 4 = dst.toNat + 3 + new_sz := by bv_omega
                            have har'_eq :
                                arL.set
                                  (((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) *
                                    4).toNat / 4)
                                  (arL[src.toNat + i + 3]'(by omega)) = ar' := by
                              dsimp only [ar', lit]; rw [h_idx]; congr 1
                              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
                            have h_nsz : (BitVec.ofNat 32 new_sz).toNat +
                                BitVec.toNat (1 : BitVec 32) = new_sz + 1 := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]; rfl
                            rw [h_nsz]
                            refine ⟨by omega, by omega, ar', hstep.1,
                              hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2, ?_⟩
                            rw [← har'_eq]; framecalc
                      · intro Js2 hJs2
                        have hlvl_lt :
                            (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat <
                              vs.level.length := by
                          rw [hlv_len]
                          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                            Nat.lt_of_lt_of_le hv_lt hcv_le
                        have hval_lt :
                            (arL[src.toNat + i + 3]'(by omega)).toNat < vs.values.length := by
                          rw [hva_len]
                          have hl_eq : arL[src.toNat + i + 3]'(by omega) =
                              vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
                          rw [hl_eq]; omega
                        have hs_lit_eq : (arL[src.toNat + i + 3]'(by omega)).toNat =
                            (vs.arena[src.toNat + 3 + i]'hs_orig_lt).toNat := by
                          congr 1
                          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
                        have hdom := hw_dst.vals_domain (arL[src.toNat + i + 3]'(by omega)).toNat
                          (by rw [hs_lit_eq]; exact hlit_lt)
                        rw [List.getElem?_eq_getElem hval_lt, Option.getD_some] at hdom
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact sc_q_sat_early hb hlen hds hsro hw_dst hbin0 hQ
                                (by omega) harL hout (pack4 arL mL hmL)
                          · ftactic =>
                              have hbv_gt : BitVec.slt 0#32
                                  (BitVec.signExtend 32
                                    (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'
                                      hval_lt)) ≠ true := by
                                have hc_f : BitVec.slt 0#32
                                    (BitVec.signExtend 32
                                      vs.values[arL[src.toNat + i + 3].toNat]) = false := by
                                  assumption
                                have hc_f' : BitVec.slt 0#32
                                    (BitVec.signExtend 32
                                      (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'
                                        hval_lt)) = false := by
                                  simpa only using hc_f
                                exact fun ht => Bool.false_ne_true (hc_f'.symm.trans ht)
                              have hbv_ne : BitVec.signExtend 32
                                  (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt) ≠
                                  0#32 := by
                                have hc_ne : ¬ BitVec.signExtend 32
                                    (vs.values[arL[src.toNat + i + 3].toNat]) = 0#32 := by
                                  assumption
                                exact fun he => hc_ne (by simpa only using he)
                              have hval_ff :
                                  vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt =
                                    0xFF#8 := by
                                rcases hdom with h0 | h1 | hff
                                · exact absurd (h0 ▸ rfl) hbv_ne
                                · exact absurd (h1 ▸ rfl) hbv_gt
                                · exact hff
                              have hval_ff' :
                                  vs.values[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat]?.getD
                                    0#8 = 0xFF#8 := by
                                rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some,
                                  ← hs_lit_eq, List.getElem?_eq_getElem hval_lt, Option.getD_some]
                                exact hval_ff
                              have hlit_lt' :
                                  (vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat <
                                    2 * h.cur_vars.toNat := by
                                rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some]
                                exact hlit_lt
                              have hstep := sc_step_drop hsro har_len hal_le hi_lt hsub hdrop
                                hlit_lt' hval_ff'
                              exact ⟨by omega, by omega, arL, harL, hout, hlits, hstep.1,
                                hstep.2, hmL⟩
                          · ftactic => rfl
                          · ftactic => rfl
              · intro Js hJs
                have hfl_lt :
                    (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat < vs.flags.length := by
                  rw [hfl_len]
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    Nat.lt_of_lt_of_le hv_lt hcv_le
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact sc_q_sat_early hb hlen hds hsro hw_dst hbin0 hQ (by omega) harL hout
                        (pack4 arL mL hmL)
                  · ftactic => rfl
                  · ftactic => rfl
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz0 : new_sz = 0 := by
                have he : BitVec.ofNat 32 new_sz = 0#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                simpa [Nat.mod_eq_of_lt h32] using congrArg BitVec.toNat he
              have hdrop0 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map
                  BitVec.toNat,
                  l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8 := fun l hl => by
                rcases hdrop l hl with hin | hfl
                · simp [hnz0] at hin
                · exact hfl
              exact sc_q_unsat hb hlen hds hsro hw_dst hbin0 hQ hnz_i harL hout
                (sc_unsat_of_filter_nil hw_dst horig hdrop0) (pack4 arL mL hmL)
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz1 : new_sz = 1 := by
                have he : BitVec.ofNat 32 new_sz = 1#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                simpa [Nat.mod_eq_of_lt h32] using congrArg BitVec.toNat he
              subst hnz1
              have har_bd : dst.toNat + 3 < arL.length := by omega
              let ulit := arL[dst.toNat + 3]'har_bd
              have hulit_lt : ulit.toNat < 2 * h.cur_vars.toNat := by
                have := hlits 0 (by omega)
                rwa [List.getElem?_eq_getElem har_bd, Option.getD_some] at this
              have hval_bd : ulit.toNat < vs.values.length := by rw [hva_len]; omega
              have hdom := hw_dst.vals_domain ulit.toNat hulit_lt
              rw [List.getElem?_eq_getElem hval_bd, Option.getD_some] at hdom
              have htake1 :
                  ((arL.drop (dst.toNat + 3)).take 1).map BitVec.toNat = [ulit.toNat] := by
                rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem har_bd,
                  Option.toList_some, List.map_singleton]
              have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [ulit.toNat]) := by
                rw [← htake1]; exact sc_entails_of_filter hw_dst horig hdrop
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbv_lt : BitVec.slt (BitVec.signExtend 32 (vs.values[ulit.toNat]'hval_bd))
                        0#32 = true := by assumption
                    have hff : vs.values[ulit.toNat]?.getD 0#8 = 0xFF#8 := by
                      rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
                      exact (sc_bv8_dom_lt0 hdom).mp hbv_lt
                    exact sc_q_unsat hb hlen hds hsro hw_dst hbin0 hQ (by omega) harL hout
                      (sc_unsat_of_unit_false hw_dst hulit_lt hent_u hff) (pack4 arL mL hmL)
                · ftactic =>
                    have heq0 : BitVec.signExtend 32 (vs.values[ulit.toNat]'hval_bd) = 0#32 := by
                      assumption
                    have hval0 : vs.values[ulit.toNat]?.getD 0#8 = 0#8 := by
                      rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
                      exact (sc_bv8_dom_eq0 hdom).mp heq0
                    have hmL_pack := pack4 arL mL hmL
                    sym =>
                      fcall (assignAtLevelSweepSpec_of_spec hAssign)
                      · ftactic =>
                          have hte_lt : h.trail_end.toNat < h.cur_vars.toNat := by
                            have hw_ar := level0WitnessInv_with_ar_watch hw_dst (h' := h)
                              (vs' := vs.set .arena arL) (by omega) (by omega) har_len harL
                              (fun k hk => hout k (Or.inl (by omega)))
                              rfl rfl rfl rfl rfl rfl rfl rfl rfl hbin0
                            exact level0WitnessInv_trail_end_lt_of_unassigned
                              (h := h.set_arena_len (BitVec.ofNat 64 dst.toNat))
                              (vs := vs.set .arena arL) hw_ar hulit_lt hval0
                          have hcond : ¬ (h.cur_vars.toNat ≤ arL[dst.toNat + 3].toNat / 2 ∨
                              h.max_vars.toNat ≤ h.trail_end.toNat ∨
                              (vs.set .arena arL).values[arL[dst.toNat + 3].toNat]?.getD 0#8 ≠
                                0#8) := by
                            rintro (h1 | h2 | h3)
                            · exact absurd h1 (by change ¬ h.cur_vars.toNat ≤ ulit.toNat / 2; omega)
                            · omega
                            · exact h3
                                (by change vs.values[ulit.toNat]?.getD 0#8 = 0#8; exact hval0)
                          rw [ite_eq_right (fun hp => absurd hp hcond)]
                          intro m' hm'
                          sym =>
                            fsteps
                            ftactic =>
                              exact sc_q_assign0 hb hlen hds hsro hcl0 hw_dst hbin0 hQ (by omega)
                                harL hout hulit_lt hval0 hent_u hm'
                      · ftactic => exact arrLensOk_sweep_set_arena hlen harL
                · ftactic =>
                    exact sc_q_sat_early hb hlen hds hsro hw_dst hbin0 hQ (by omega) harL hout
                      (pack4 arL mL hmL)
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hlt : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz2 : new_sz = 2 := by
                have he : BitVec.ofNat 32 new_sz = 2#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                simpa [Nat.mod_eq_of_lt h32] using congrArg BitVec.toNat he
              subst hnz2
              have har_bd0 : dst.toNat + 3 < arL.length := by omega
              have har_bd1 : dst.toNat + 4 < arL.length := by omega
              let l0 := arL[dst.toNat + 3]'har_bd0
              let l1 := arL[dst.toNat + 4]'har_bd1
              have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := by
                have := hlits 0 (by omega)
                rwa [List.getElem?_eq_getElem har_bd0, Option.getD_some] at this
              have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := by
                have := hlits 1 (by omega)
                simpa [List.getElem?_eq_getElem har_bd1, Option.getD_some] using this
              have htake2 : ((arL.drop (dst.toNat + 3)).take 2).map BitVec.toNat =
                  [l0.toNat, l1.toNat] := by
                rw [sc_drop_take_add_one arL (off := dst.toNat + 3) (n := 1) (by omega),
                  List.take_one, List.head?_drop, List.getElem?_eq_getElem har_bd0,
                  Option.toList_some, List.map_append, List.map_singleton, List.map_singleton]
                rfl
              have hent01 :
                  (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) := by
                rw [← htake2]; exact sc_entails_of_filter hw_dst horig hdrop
              exact sc_bin_branch_wp Γ hPush hPop hp src dst old_sz mL Q X h F0 F_cur vs R hb hlen
                hds hsro hw_dst hbin0 hQ (by omega) arL harL hout l0 l1 hl0_lt hl1_lt hent01
                (pack4 arL mL hmL)
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hlt : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz3 : 3 ≤ new_sz := by
                have h0 : BitVec.ofNat 32 new_sz ≠ 0#32 := by assumption
                have h1 : BitVec.ofNat 32 new_sz ≠ 1#32 := by assumption
                have h2 : BitVec.ofNat 32 new_sz ≠ 2#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                have hn0 : new_sz ≠ 0 := fun e => h0 (by subst e; rfl)
                have hn1 : new_sz ≠ 1 := fun e => h1 (by subst e; rfl)
                have hn2 : new_sz ≠ 2 := fun e => h2 (by subst e; rfl)
                omega
              exact sc_q_keep hb hlen hds hsro hw_dst hbin0 horig hQ hnz3 hnz_i harL hout
                hlits hsub hdrop (pack4 arL mL hmL)

public theorem kissat_sparse_sweep_clause_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec) :
    ∀ xs m Q X, sparseSweepClauseSpec xs m Q X →
      Func.wp Γ kissat_sparse_sweep_clause_body xs m Q X := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hds, hsz3, hsro, hat, hlits0, hroot, hm, hQ⟩
  by_cases har_t : at_root = true
  · subst har_t
    obtain ⟨hw_dst, hbin0, horig⟩ := hroot rfl
    have hcl0 : h.cur_level = 0#64 := decide_eq_true_eq.mp hat.symm
    exact sc_at_root_true_wp Γ hAssign hPush hPop hp src dst old_sz m Q X h F0 F_cur vs R
      hb hlen hds hsz3 hsro hcl0 hlits0 hw_dst hbin0 horig hm hQ
  · have hat_f : at_root = false := Bool.eq_false_iff.mpr har_t
    subst hat_f
    exact sc_at_root_false_wp Γ hp src dst old_sz m Q X h F0 F_cur vs R hb hlen hds hsro hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Collect
