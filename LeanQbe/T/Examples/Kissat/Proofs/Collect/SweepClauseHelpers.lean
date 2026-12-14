/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClausePhases
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Helpers for `kissat_sparse_sweep_clause` (`Proofs.Collect.SweepClauseHelpers`)

Small-footprint header, `ArrLensOk`, `Level0WitnessInv`, `BinOnlyWatchesInv`, `CompactRangeOk`,
and arena-scan helpers for `Proofs.Collect` (`0` `Src.*`, `0` `Proof.*`, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap
open Classical LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Arena-Scan Helpers -/

public theorem arenaClauseRefs_mono_prefix {F_cur : List (List Nat)} {cv alen1 alen2 : Nat}
    {ar : List (BitVec 32)} (hle : alen1 ≤ alen2) (ha1 : ArenaClausesInv F_cur cv alen1 ar) :
    ∀ r ∈ arenaClauseRefs ar alen1,
      r ∈ arenaClauseRefs ar alen2 ∧
      arenaClauseGarb ar r = arenaClauseGarb ar r ∧
      arenaClauseLits ar r = arenaClauseLits ar r := by
  have go : ∀ fuel pos,
      (∀ q ∈ arenaScanRefs ar alen1 pos fuel,
        arenaNextOff ar alen2 q = arenaNextOff ar alen1 q) →
      ∀ r ∈ arenaScanRefs ar alen1 pos fuel,
        r ∈ arenaScanRefs ar alen2 pos (fuel + (alen2 - alen1)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ r hr; simp [arenaScanRefs] at hr
    | succ f ih =>
      intro pos hnx r hr
      unfold arenaScanRefs at hr
      split at hr
      · rename_i hp1
        have hp2 : pos + 3 ≤ alen2 := by omega
        have hnxt := hnx pos (by simp [arenaScanRefs, hp1])
        have hstep : f + 1 + (alen2 - alen1) = (f + (alen2 - alen1)) + 1 := by omega
        rw [hstep]; unfold arenaScanRefs
        simp only [hp2, ↓reduceIte, hnxt, List.mem_cons]
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact Or.inl rfl
        · right
          exact ih (arenaNextOff ar alen1 pos)
            (fun q hq => hnx q (by simp [arenaScanRefs, hp1, hq])) r hrest
      · simp at hr
  intro r hr
  have hnext := arenaNextOff_extend ha1 hle (fun _ _ => rfl)
  have hr2 := go alen1 0 hnext r hr
  rw [arenaScanRefs_fuel_ge (ar := ar) (alen := alen2) (f1 := alen1 + (alen2 - alen1))
    (f2 := alen2) (by omega) (by omega)] at hr2
  exact ⟨hr2, rfl, rfl⟩

public theorem arenaClauseRefs_append {F_cur : List (List Nat)} {cv dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv dst ar) (hge3 : 3 ≤ new_sz)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] := by
  have hnxt_hold := arenaNextOff_extend ha (alen2 := dst + 3 + new_sz) (by omega) hhold
  have htail : ∀ k, 2 ≤ k → arenaScanRefs ar' (dst + 3 + new_sz) dst k = [dst] := by
    rintro (_ | _ | k) hk
    · omega
    · omega
    · have hnxt_d : arenaNextOff ar' (dst + 3 + new_sz) dst = dst + 3 + new_sz := by
        unfold arenaNextOff
        simp [show ¬ (dst + 3 > dst + 3 + new_sz) by omega, hsz, hnoshrk]
      rw [arenaScanRefs.eq_2]; simp only [show dst + 3 ≤ dst + 3 + new_sz by omega,
        ↓reduceIte, hnxt_d]
      rw [arenaScanRefs.eq_2]; simp [show ¬ (dst + 3 + new_sz + 3 ≤ dst + 3 + new_sz) by omega]
  have go : ∀ fuel pos, dst - pos ≤ fuel →
      (pos = dst ∨ (pos + 3 ≤ dst ∧ pos ∈ arenaClauseRefs ar dst)) →
      arenaScanRefs ar' (dst + 3 + new_sz) pos (fuel + (3 + new_sz)) =
        arenaScanRefs ar dst pos fuel ++ [dst] := by
    intro fuel; induction fuel with
    | zero =>
      intro pos _ hpos; rcases hpos with rfl | ⟨_, _⟩
      · exact htail _ (by omega)
      · omega
    | succ f ih =>
      intro pos _ hpos; rcases hpos with rfl | ⟨hp3, hmem⟩
      · rw [arenaScanRefs.eq_2]; simp only [show ¬ (pos + 3 ≤ pos) by omega, ↓reduceIte,
          List.nil_append]
        exact htail _ (by omega)
      · have hloc := hnxt_hold pos hmem
        have hb := (arenaNextOff_bounds (ar := ar) (alen := dst) hp3).1
        rw [show f + 1 + (3 + new_sz) = (f + (3 + new_sz)) + 1 by omega, arenaScanRefs.eq_2,
          arenaScanRefs.eq_2 (fuel := f)]
        simp only [show pos + 3 ≤ dst + 3 + new_sz by omega, hp3, ↓reduceIte, hloc,
          List.cons_append]
        congr 1; refine ih (arenaNextOff ar dst pos) (by omega) ?_
        exact (arenaClauseRefs_next_mem ha hmem).elim Or.inl fun hm =>
          Or.inr ⟨(ha.refs_wf _ hm).1, hm⟩
  rcases ha.len_ok with rfl | h3
  · simpa [arenaClauseRefs, arenaScanRefs] using go 0 0 (Nat.le_refl _) (Or.inl rfl)
  · unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := ar') (alen := dst + 3 + new_sz) (pos := 0)
      (f1 := dst + 3 + new_sz) (f2 := dst + (3 + new_sz)) (by omega) (by omega)]
    exact go dst 0 (Nat.le_refl _) (Or.inr ⟨h3, arenaClauseRefs_zero_mem ha (by omega)⟩)

private theorem scanRefs_split_at {ar : List (BitVec 32)} {alen fp : Nat} (hfp : fp ≤ alen) :
    ∀ fuel pos, fp - pos ≤ fuel →
      (pos = fp ∨ (pos + 3 ≤ fp ∧
        (∀ r ∈ arenaScanRefs ar fp pos fuel,
          arenaNextOff ar alen r = arenaNextOff ar fp r ∧
          (arenaNextOff ar fp r = fp ∨ arenaNextOff ar fp r + 3 ≤ fp)))) →
      arenaScanRefs ar alen pos (fuel + (alen - fp)) =
        arenaScanRefs ar fp pos fuel ++ arenaScanRefs ar alen fp (alen - fp) := by
  intro fuel; induction fuel with
  | zero =>
    intro pos _ hpos; rcases hpos with rfl | ⟨_, _⟩
    · simp [arenaScanRefs]
    · omega
  | succ f ih =>
    intro pos hf hpos; rcases hpos with rfl | ⟨hle, hstep⟩
    · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
        rw [arenaScanRefs.eq_2]; simp [show ¬ (pos + 3 ≤ pos) by omega]
      rw [h0, List.nil_append]
      exact (arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
        (f1 := alen - pos) (f2 := f + 1 + (alen - pos)) (Nat.le_refl _) (by omega)).symm
    · have hp_al : pos + 3 ≤ alen := by omega
      have hmem : pos ∈ arenaScanRefs ar fp pos (f + 1) := by
        rw [arenaScanRefs.eq_2]; simp [hle]
      have hloc := hstep pos hmem
      have hb := arenaNextOff_bounds (ar := ar) (alen := fp) (cref := pos) hle
      have hL : arenaScanRefs ar alen pos (f + 1 + (alen - fp)) =
          pos :: arenaScanRefs ar alen (arenaNextOff ar fp pos) (f + (alen - fp)) := by
        rw [show f + 1 + (alen - fp) = (f + (alen - fp)) + 1 by omega, arenaScanRefs.eq_2]
        simp [hp_al, hloc.1]
      have hR : arenaScanRefs ar fp pos (f + 1) =
          pos :: arenaScanRefs ar fp (arenaNextOff ar fp pos) f := by
        rw [arenaScanRefs.eq_2]; simp [hle]
      rw [hL, hR, List.cons_append]; congr 1
      refine ih (arenaNextOff ar fp pos) (by omega) ?_
      rcases hloc.2 with heq | h3
      · exact Or.inl heq
      · exact Or.inr ⟨h3, fun r hr => hstep r (by rw [hR, List.mem_cons]; exact Or.inr hr)⟩

public theorem moveRangeChain_partition_refs {F_cur : List (List Nat)} {cv fr dst rw : Nat}
    {ar : List (BitVec 32)} (ha_fr : ArenaClausesInv F_cur cv fr ar)
    (hmv : MoveRangeChain ar fr dst rw) :
    ∀ r ∈ arenaClauseRefs ar dst,
      (r < fr ∧ r ∈ arenaClauseRefs ar fr) ∨ (fr ≤ r ∧ RefInChain ar fr dst r) := by
  have hfr_le : fr ≤ dst := (moveRangeChain_le hmv).1
  have hsplit : arenaClauseRefs ar dst =
      arenaClauseRefs ar fr ++ arenaScanRefs ar dst fr (dst - fr) := by
    unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := ar) (alen := dst) (pos := 0) (f1 := dst)
      (f2 := fr + (dst - fr)) (Nat.le_refl _) (by omega)]
    exact scanRefs_split_at hfr_le fr 0 (Nat.le_refl fr)
      (match ha_fr.len_ok with
      | Or.inl h0 => Or.inl h0.symm
      | Or.inr h3 => Or.inr ⟨h3, fun q hq => by
        have hwf := ha_fr.refs_wf q hq
        have hnx := arenaNextOff_extend ha_fr hfr_le (fun _ _ => rfl) q hq
        exact ⟨hnx, hwf.2.2.2.2⟩⟩)
  intro r hr; rw [hsplit, List.mem_append] at hr
  rcases hr with hr1 | hr2
  · exact Or.inl ⟨by have := (ha_fr.refs_wf r hr1).1; omega, hr1⟩
  · have hch := moveRangeChain_scanRefs hmv (dst - fr) (Nat.le_refl _) r hr2
    exact Or.inr ⟨(refInChain_bounds hch).1, hch⟩

/-! ## 2. `CompactRangeOk` & `CompactPrefixOk` Helpers -/

/-- Compacted arena range invariant at length `dst`: valid clauses on `[0 ..< dst)` and
no shrunk/garbage blocks on `[start ..< dst)`. -/
public structure CompactRangeOk (F_cur : List (List Nat)) (cv start dst : Nat)
    (ar : List (BitVec 32)) : Prop where
  arena : ArenaClausesInv F_cur cv dst ar
  no_shrk_garb : ∀ r ∈ arenaClauseRefs ar dst, start ≤ r →
    (arenaHdr ar r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar r = false
  nodup : ArenaVarsNodup dst ar
  srch_ok : Arena.arenaLargeSrchOk (arenaClauseRefs ar dst) ar

public theorem compactRange_zero {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : CompactRangeOk F_cur cv 0 0 ar :=
  ⟨arenaClausesInv_zero, fun _ hr _ => (by cases hr),
    fun _ hr => (by cases hr), fun _ hr => (by cases hr)⟩

public theorem compactRange_of_prefix_agree {F_cur : List (List Nat)} {cv start dst : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactRangeOk F_cur cv start dst ar)
    (har : dst ≤ ar.length) (har' : dst ≤ ar'.length) (hpre : ∀ i < dst, ar'[i]? = ar[i]?) :
    CompactRangeOk F_cur cv start dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hnxt : ∀ r ∈ arenaClauseRefs ar dst, arenaNextOff ar' dst r = arenaNextOff ar dst r :=
    fun r hr => by
      have hwf := hcmp.arena.refs_wf r hr
      exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k _ hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  have hrefs : arenaClauseRefs ar' dst = arenaClauseRefs ar dst := arenaClauseRefs_congr hnxt
  have ha' := arenaClausesInv_of_prefix_agree hcmp.arena har har' hpre
  have hcl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaHdr ar' r = arenaHdr ar r ∧ arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have h0 := hpre r (by omega)
    have h2 := hpre (r + 2) (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by unfold arenaClauseSize; rw [h2]
    refine ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseGarb arenaHdr; rw [h0],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hsz ⊢; rw [hsz]; omega) hsz
        fun j hj => hpre (r + 3 + j) (by omega)⟩
  refine ⟨⟨ha', fun r hr hrs => ?_, fun r hr hng => ?_, fun r hr hng => ?_⟩, hrefs,
    fun r hr => (hcl r hr).2⟩
  · rw [hrefs] at hr; rw [(hcl r hr).1, (hcl r hr).2.1]; exact hcmp.no_shrk_garb r hr hrs
  · rw [hrefs] at hr; rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]; exact hcmp.nodup r hr hng
  · rw [hrefs] at hr
    have hwf := hcmp.arena.refs_wf r hr
    have hgb0 : arenaClauseGarb ar r = false := (hcl r hr).2.1.symm.trans hng
    have hs := hcmp.srch_ok r hr hgb0
    simpa [hpre r (by omega), hpre (r + 1) (by omega), hpre (r + 2) (by omega)] using hs

public theorem compactRange_refs_lt {F_cur : List (List Nat)} {cv start p alen : Nat}
    {ar : List (BitVec 32)} (hcmp : CompactRangeOk F_cur cv start p ar) (hle : p ≤ alen) :
    ∀ r ∈ arenaClauseRefs ar alen, r < p → r ∈ arenaClauseRefs ar p := by
  intro r hr hrlt
  have hp3 : 3 ≤ p := hcmp.arena.len_ok.elim (fun h0 => by omega) id
  have hsp := scanRefs_split_at (ar := ar) hle p 0 (Nat.le_refl p)
    (Or.inr ⟨hp3, fun q hq =>
      ⟨arenaNextOff_extend hcmp.arena hle (fun _ _ => rfl) q hq,
       (hcmp.arena.refs_wf q hq).2.2.2.2⟩⟩)
  unfold arenaClauseRefs at hr ⊢
  rw [arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := 0) (f1 := alen)
    (f2 := p + (alen - p)) (Nat.le_refl _) (by omega), hsp, List.mem_append] at hr
  exact hr.elim id fun hr_tail => False.elim (by
    have := (arenaScanRefs_mem_bounds hr_tail).1; omega)

public theorem compactRange_append_block {F_cur : List (List Nat)} {cv start dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactRangeOk F_cur cv start dst ar) (hst_d : start ≤ dst)
    (hge3 : 3 ≤ new_sz) (hlen : dst ≤ ar.length) (hlen' : dst + 3 + new_sz ≤ ar'.length)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz)
    (hlits_lt : ∀ j < new_sz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat)))
    (hnodup_new : ((((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hsrch_new : 2 ≤ (ar'[dst + 1]?.getD 0#32).toNat ∧
      (ar'[dst + 1]?.getD 0#32).toNat < new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] ∧
    CompactRangeOk F_cur cv start (dst + 3 + new_sz) ar' ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  have hnxt_hold := arenaNextOff_extend hcmp.arena (alen2 := dst + 3 + new_sz) (by omega) hhold
  have hrefs := arenaClauseRefs_append hcmp.arena hge3 hhold hnoshrk hsz
  have hold_cl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have hszr : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hhold (r + 2) (by omega)]
    refine ⟨hszr, by unfold arenaClauseGarb arenaHdr; rw [hhold r (by omega)],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hszr ⊢; rw [hszr]; omega) hszr
        fun j hj => hhold (r + 3 + j) (by omega)⟩
  have hno_new : ∀ r ∈ arenaClauseRefs ar' (dst + 3 + new_sz), start ≤ r →
      (arenaHdr ar' r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar' r = false := by
    intro r hr hrs; rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have h0 := hhold r (by have := (hcmp.arena.refs_wf r hr).1; omega)
      have ho := hcmp.no_shrk_garb r hr hrs
      exact ⟨by unfold arenaHdr; rw [h0]; exact ho.1,
        by unfold arenaClauseGarb arenaHdr; rw [h0]; exact ho.2⟩
    · exact ⟨hnoshrk, by unfold arenaClauseGarb arenaHdr; simp [hnogarb]⟩
  have hnew_lits_eq : arenaClauseLits ar' dst =
      ((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat := by
    unfold arenaClauseLits; rw [show arenaClauseSize ar' dst = new_sz from hsz]
  have ha' : ArenaClausesInv F_cur cv (dst + 3 + new_sz) ar' := by
    refine ⟨Or.inr (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · have hwf := hcmp.arena.refs_wf r hr
        rw [hnxt_hold r hr, (hold_cl r hr).1]
        exact ⟨by omega, hwf.2.1, hwf.2.2.1, by omega,
          Or.inr (by rcases hwf.2.2.2.2 with he | h3 <;> omega)⟩
      · subst r
        have hnxt_d : arenaNextOff ar' (dst + 3 + new_sz) dst = dst + 3 + new_sz := by
          unfold arenaNextOff
          simp [show ¬ (dst + 3 > dst + 3 + new_sz) by omega, hsz, hnoshrk]
        rw [hnxt_d, show arenaClauseSize ar' dst = new_sz from hsz]
        exact ⟨by omega, hge3, by omega, by omega, Or.inl rfl⟩
    · intro r hr hsh; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · have hwf := hcmp.arena.refs_wf r hr
        have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [← hhold r (by omega)]
        obtain ⟨t, ht1, ht2, hst⟩ := hcmp.arena.shrk_term r hr hsh0
        exact ⟨t, by rw [(hold_cl r hr).1]; exact ht1, by omega, by rwa [hhold t ht2]⟩
      · subst r; exact absurd hnoshrk hsh
    · intro r hr hng l hl; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2] at hl
        exact hcmp.arena.lits_lt r hr hng l hl
      · subst r; rw [hnew_lits_eq] at hl
        have hbd : dst + 3 + arenaClauseSize ar' dst ≤ ar'.length := by
          rw [show arenaClauseSize ar' dst = new_sz from hsz]; exact hlen'
        rw [← hnew_lits_eq, arenaClauseLits_mem_iff hbd] at hl
        obtain ⟨j, hj, rfl⟩ := hl
        rw [show arenaClauseSize ar' dst = new_sz from hsz] at hj; exact hlits_lt j hj
    · intro r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hcmp.arena.entails r hr hng
      · subst r; rw [hnew_lits_eq]; exact hent
  refine ⟨hrefs, ⟨ha', hno_new, fun r hr hng => ?_, fun r hr hng => ?_⟩, hold_cl⟩
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hcmp.nodup r hr hng
    · rw [hnew_lits_eq]; exact hnodup_new
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have hwf := hcmp.arena.refs_wf r hr
      have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false :=
        (hold_cl r hr).2.1.symm.trans hng
      have hs := hcmp.srch_ok r hr hng0
      simpa [hhold r (by omega), hhold (r + 1) (by omega), hhold (r + 2) (by omega)] using hs
    · exact ⟨hsrch_new.1, by simpa [hsz] using hsrch_new.2⟩

public theorem compactRange_set_hdr_at_ref {F_cur : List (List Nat)} {cv start cp dst : Nat}
    {ar : List (BitVec 32)} {newHdr : BitVec 32} (hcmp : CompactRangeOk F_cur cv start dst ar)
    (hst_cp : start ≤ cp) (hdst_le : dst ≤ ar.length) (hcp_mem : cp ∈ arenaClauseRefs ar dst)
    (hsh : (newHdr &&& 0x00800000#32) = 0#32)
    (hgb : (newHdr &&& 0x00080000#32) = 0#32) :
    let ar' := ar.set cp newHdr
    CompactRangeOk F_cur cv start dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  intro ar'
  have hwf_cp := hcmp.arena.refs_wf cp hcp_mem
  have hcp_lt : cp < ar.length := by omega
  have hsh0_cp : (ar[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 :=
    (hcmp.no_shrk_garb cp hcp_mem hst_cp).1
  have hnxt : ∀ r ∈ arenaClauseRefs ar dst, arenaNextOff ar' dst r = arenaNextOff ar dst r :=
    fun r hr => by
      by_cases hrc : r = cp
      · subst r
        have h0 : (ar'[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
          simp [ar', List.getElem?_set_self hcp_lt, hsh]
        have h2 : ar'[cp + 2]? = ar[cp + 2]? := List.getElem?_set_ne (by omega)
        unfold arenaNextOff
        simp [show ¬ (cp + 3 > dst) by omega, h2,
          show ¬ (cp + 3 + (ar[cp + 2]?.getD 0#32).toNat > dst) by
            unfold arenaClauseSize at hwf_cp; omega, h0, hsh0_cp]
      · have hwf := hcmp.arena.refs_wf r hr
        rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt
          exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
            (List.getElem?_set_ne (by omega)) (fun _ _ _ => List.getElem?_set_ne (by omega))
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have hnx_cp : arenaNextOff ar dst cp = cp + 3 + (ar[cp + 2]?.getD 0#32).toNat := by
            unfold arenaNextOff
            simp [show ¬ (cp + 3 > dst) by omega,
              show ¬ (cp + 3 + (ar[cp + 2]?.getD 0#32).toNat > dst) by
                unfold arenaClauseSize at hwf_cp; omega, hsh0_cp]
          rw [hnx_cp] at this
          exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
            (List.getElem?_set_ne (by omega)) (fun _ _ _ => List.getElem?_set_ne (by omega))
  have hrefs : arenaClauseRefs ar' dst = arenaClauseRefs ar dst := arenaClauseRefs_congr hnxt
  have hcl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have hdisj_off : ∀ off, (off = r + 2 ∨ ∃ j < arenaClauseSize ar r, off = r + 3 + j) →
        off ≠ cp := by
      intro off hoff _
      by_cases hrc : r = cp
      · subst r; rcases hoff with rfl | ⟨_, _, rfl⟩ <;> omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt
          unfold arenaClauseSize at hwf hoff; rcases hoff with rfl | ⟨_, _, rfl⟩ <;> omega
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have h3_cp := (arenaNextOff_bounds (ar := ar) (alen := dst) (cref := cp) hwf_cp.1).1
          rcases hoff with rfl | ⟨_, _, rfl⟩ <;> omega
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [List.getElem?_set_ne (Ne.symm (hdisj_off (r + 2) (Or.inl rfl)))]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by rw [hsz]; unfold arenaClauseSize at hwf ⊢; simp [ar']; omega) hsz
        fun j hj => List.getElem?_set_ne (Ne.symm (hdisj_off (r + 3 + j) (Or.inr ⟨j, hj, rfl⟩)))
    by_cases hrc : r = cp
    · subst r
      have hgb0 := (hcmp.no_shrk_garb cp hcp_mem hst_cp).2
      have hgb0' : (ar[cp]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
        unfold arenaClauseGarb arenaHdr at hgb0; simpa [bne_iff_ne] using hgb0
      exact ⟨hsz, by unfold arenaClauseGarb arenaHdr; simp [ar', List.getElem?_set_self hcp_lt,
        hgb, hgb0'], hlits⟩
    · have h0 : arenaHdr ar' r = arenaHdr ar r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      exact ⟨hsz, by unfold arenaClauseGarb; rw [h0], hlits⟩
  refine ⟨⟨⟨hcmp.arena.len_ok, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun r hr hng => ?_⟩, hrefs, hcl⟩
  · intro r hr; rw [hrefs] at hr; have hwf := hcmp.arena.refs_wf r hr
    rw [hnxt r hr, (hcl r hr).1]; exact hwf
  · intro r hr hsh'; rw [hrefs] at hr
    by_cases hrc : r = cp
    · subst r; unfold arenaHdr at hsh'
      rw [List.getElem?_set_self hcp_lt, Option.getD_some] at hsh'; exact absurd hsh hsh'
    · have h0 : arenaHdr ar r = arenaHdr ar' r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      obtain ⟨t, ht1, ht2, hst⟩ := hcmp.arena.shrk_term r hr (h0 ▸ hsh')
      have hne_t : cp ≠ t := fun heq => by
        subst heq; rw [hst] at hsh0_cp; simp at hsh0_cp
      exact ⟨t, by rw [(hcl r hr).1]; exact ht1, ht2, by rwa [List.getElem?_set_ne hne_t]⟩
  · intro r hr hng l hl; rw [hrefs] at hr
    rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2] at hl
    exact hcmp.arena.lits_lt r hr hng l hl
  · intro r hr hng; rw [hrefs] at hr
    rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]; exact hcmp.arena.entails r hr hng
  · intro r hr hrs; rw [hrefs] at hr
    by_cases hrc : r = cp
    · subst r; exact ⟨by unfold arenaHdr; simp [ar', List.getElem?_set_self hcp_lt, hsh],
        by unfold arenaClauseGarb arenaHdr; simp [ar', List.getElem?_set_self hcp_lt, hgb]⟩
    · have h0 : arenaHdr ar' r = arenaHdr ar r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      have ho := hcmp.no_shrk_garb r hr hrs
      exact ⟨by rw [h0]; exact ho.1, by unfold arenaClauseGarb; rw [h0]; exact ho.2⟩
  · intro r hr hng; rw [hrefs] at hr; rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]
    exact hcmp.nodup r hr hng
  · rw [hrefs] at hr
    have hwf := hcmp.arena.refs_wf r hr
    have h1 : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne (by
      intro heq; by_cases hrc : r = cp; · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt; omega
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have := (arenaNextOff_bounds (ar := ar) (alen := dst) (cref := cp) hwf_cp.1).1; omega)
    have h2 : (ar'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := (hcl r hr).1
    simpa [h1, h2] using hcmp.srch_ok r hr ((hcl r hr).2.1.symm.trans hng)

public theorem compactRange_extend_move_chain {F_cur : List (List Nat)}
    {cv start fr dst rw : Nat} {arE arM : List (BitVec 32)}
    (hcmpE : CompactRangeOk F_cur cv start dst arE)
    (hcmpM_fr : CompactRangeOk F_cur cv start fr arM)
    (hst_fr : start ≤ fr) (harE_len : dst ≤ arE.length) (harM_len : dst ≤ arM.length)
    (hmv : MoveRangeChain arM fr dst rw)
    (hmap : ∀ r, RefInChain arM fr dst r →
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseGarb arE src = false ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = arE[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (arE[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (arE[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = arE[src + 3 + j]?) :
    CompactRangeOk F_cur cv start dst arM ∧
    (∀ r, RefInChain arM fr dst r →
      r ∈ arenaClauseRefs arM dst ∧ arenaClauseGarb arM r = false ∧
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseLits arM r = arenaClauseLits arE src) := by
  induction hmv with
  | empty =>
    exact ⟨hcmpM_fr, fun _ hr => by exfalso; have := refInChain_bounds hr; omega⟩
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    have hfl_bits := bv32_mask_00880000_props _ hfl
    obtain ⟨src, hsrc_mem, hsrc_ng, hsrch_p1, hsz_src, hlits_src⟩ :=
      hmap p (.head h3 hfl hsz hfit)
    have hbdE := hcmpE.arena.refs_wf src hsrc_mem
    have hlits_eq : arenaClauseLits arM p = arenaClauseLits arE src := by
      unfold arenaClauseLits
      rw [show arenaClauseSize arM p = (arM[p + 2]?.getD 0#32).toNat from rfl,
        show arenaClauseSize arE src = (arE[src + 2]?.getD 0#32).toNat from rfl, hsz_src]
      congr 1; apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega),
          Nat.min_eq_left (by unfold arenaClauseSize at hbdE; omega)]
      · intro j hj1 _; have hj : j < (arE[src + 2]?.getD 0#32).toNat := by
          simp only [List.length_take, List.length_drop] at hj1
          exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop]
        have h1 := hlits_src j hj
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by unfold arenaClauseSize at hbdE; omega)] at h1
        exact Option.some.inj h1
    have hdrop_eq : ((arM.drop (p + 3)).take (arM[p + 2]?.getD 0#32).toNat).map BitVec.toNat =
        arenaClauseLits arE src := by rw [← hlits_eq]; rfl
    have hsrch_new : 2 ≤ (arM[p + 1]?.getD 0#32).toNat ∧
        (arM[p + 1]?.getD 0#32).toNat < (arM[p + 2]?.getD 0#32).toNat := by
      rcases hsrch_p1 with h2 | heq
      · simp only [h2, Option.getD_some]
        rw [show (2#32 : BitVec 32).toNat = 2 from rfl]; exact ⟨Nat.le_refl 2, by omega⟩
      · have hsE := hcmpE.srch_ok src hsrc_mem hsrc_ng
        rw [heq]; exact ⟨hsE.1, by simpa [hsz_src] using hsE.2⟩
    have hcmpM_nxt := compactRange_append_block hcmpM_fr hst_fr hsz (by omega) (by omega)
      (fun _ _ => rfl) hfl_bits.1 hfl_bits.2 rfl
      (fun j hj => by
        rw [hlits_src j (by omega)]
        apply hcmpE.arena.lits_lt src hsrc_mem hsrc_ng
        unfold arenaClauseLits
        have hleE : src + 3 + (arE[src + 2]?.getD 0#32).toNat ≤ arE.length := by
          unfold arenaClauseSize at hbdE; omega
        have hltE : src + 3 + j < arE.length := by omega
        rw [List.mem_map]
        refine ⟨arE[src + 3 + j]'hltE, ?_, by rw [List.getElem?_eq_getElem hltE, Option.getD_some]⟩
        unfold arenaClauseSize
        rw [List.mem_take_iff_getElem]
        exact ⟨j, by simp only [List.length_drop]; omega, by simp⟩)
      (by rw [hdrop_eq]; exact hcmpE.arena.entails src hsrc_mem hsrc_ng)
      (by rw [hdrop_eq]; exact hcmpE.nodup src hsrc_mem hsrc_ng) hsrch_new
    obtain ⟨hcmp_hi, hch_hi⟩ := ih hcmpE hcmpM_nxt.2.1 (by omega) harE_len harM_len
      (fun r hr => hmap r (.tail h3 hfl hsz hfit hr))
    refine ⟨hcmp_hi, fun r hr => ?_⟩
    cases hr with
    | head =>
      have hp_mem : p ∈ arenaClauseRefs arM hi :=
        (arenaClauseRefs_mono_prefix hfit hcmpM_nxt.2.1.arena p
          (by rw [hcmpM_nxt.1, List.mem_append, List.mem_singleton]; exact Or.inr rfl)).1
      exact ⟨hp_mem, by unfold arenaClauseGarb arenaHdr; simp [hfl_bits.2],
        src, hsrc_mem, hlits_eq⟩
    | tail _ _ _ _ hr' => exact hch_hi r hr'

/-- Compacted arena prefix invariant at length `dst`. -/
public structure CompactPrefixOk (F_cur : List (List Nat)) (cv dst : Nat)
    (ar : List (BitVec 32)) : Prop where
  arena : ArenaClausesInv F_cur cv dst ar
  no_shrk_garb : ∀ r ∈ arenaClauseRefs ar dst,
    (arenaHdr ar r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar r = false
  nodup : ArenaVarsNodup dst ar
  srch_ok : Arena.arenaLargeSrchOk (arenaClauseRefs ar dst) ar

private theorem CompactPrefixOk.toRange0 {F_cur : List (List Nat)} {cv dst : Nat}
    {ar : List (BitVec 32)} (h : CompactPrefixOk F_cur cv dst ar) :
    CompactRangeOk F_cur cv 0 dst ar :=
  ⟨h.arena, fun r hr _ => h.no_shrk_garb r hr, h.nodup, h.srch_ok⟩

private theorem CompactRangeOk.toPrefix {F_cur : List (List Nat)} {cv dst : Nat}
    {ar : List (BitVec 32)} (h : CompactRangeOk F_cur cv 0 dst ar) :
    CompactPrefixOk F_cur cv dst ar :=
  ⟨h.arena, fun r hr => h.no_shrk_garb r hr (Nat.zero_le r), h.nodup, h.srch_ok⟩

public theorem compactPrefix_zero {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : CompactPrefixOk F_cur cv 0 ar :=
  compactRange_zero.toPrefix

public theorem compactPrefix_of_prefix_agree {F_cur : List (List Nat)} {cv dst : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactPrefixOk F_cur cv dst ar)
    (har : dst ≤ ar.length) (har' : dst ≤ ar'.length) (hpre : ∀ i < dst, ar'[i]? = ar[i]?) :
    CompactPrefixOk F_cur cv dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r :=
  let ⟨hc, hr, hcl⟩ := compactRange_of_prefix_agree hcmp.toRange0 har har' hpre
  ⟨hc.toPrefix, hr, hcl⟩

public theorem compactPrefix_refs_lt {F_cur : List (List Nat)} {cv p alen : Nat}
    {ar : List (BitVec 32)} (hcmp : CompactPrefixOk F_cur cv p ar) (hle : p ≤ alen) :
    ∀ r ∈ arenaClauseRefs ar alen, r < p → r ∈ arenaClauseRefs ar p :=
  compactRange_refs_lt hcmp.toRange0 hle

public theorem compactPrefix_append_block {F_cur : List (List Nat)} {cv dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactPrefixOk F_cur cv dst ar) (hge3 : 3 ≤ new_sz)
    (hlen : dst ≤ ar.length) (hlen' : dst + 3 + new_sz ≤ ar'.length)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz)
    (hlits_lt : ∀ j < new_sz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat)))
    (hnodup_new : ((((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hsrch_new : 2 ≤ (ar'[dst + 1]?.getD 0#32).toNat ∧
      (ar'[dst + 1]?.getD 0#32).toNat < new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] ∧
    CompactPrefixOk F_cur cv (dst + 3 + new_sz) ar' ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) :=
  let ⟨hr, hc, hcl⟩ := compactRange_append_block hcmp.toRange0 (Nat.zero_le _) hge3 hlen hlen'
    hhold hnoshrk hnogarb hsz hlits_lt hent hnodup_new hsrch_new
  ⟨hr, hc.toPrefix, hcl⟩

public theorem compactPrefix_set_hdr_at_ref {F_cur : List (List Nat)} {cv cp dst : Nat}
    {ar : List (BitVec 32)} {newHdr : BitVec 32} (hcmp : CompactPrefixOk F_cur cv dst ar)
    (hdst_le : dst ≤ ar.length) (hcp_mem : cp ∈ arenaClauseRefs ar dst)
    (hsh : (newHdr &&& 0x00800000#32) = 0#32)
    (hgb : (newHdr &&& 0x00080000#32) = 0#32) :
    let ar' := ar.set cp newHdr
    CompactPrefixOk F_cur cv dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = false ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) :=
  let ⟨hc, hr, hcl⟩ := compactRange_set_hdr_at_ref hcmp.toRange0 (Nat.zero_le _)
    hdst_le hcp_mem hsh hgb
  ⟨hc.toPrefix, hr, fun r hrm =>
    ⟨(hcl r hrm).1, (hcl r hrm).2.1.trans (hcmp.no_shrk_garb r hrm).2, (hcl r hrm).2.2⟩⟩

public theorem compactPrefix_extend_move_chain {F_cur : List (List Nat)}
    {cv fr dst rw : Nat} {arE arM : List (BitVec 32)}
    (hcmpE : CompactPrefixOk F_cur cv dst arE)
    (hcmpM_fr : CompactPrefixOk F_cur cv fr arM)
    (harE_len : dst ≤ arE.length) (harM_len : dst ≤ arM.length)
    (hmv : MoveRangeChain arM fr dst rw)
    (hmap : ∀ r, RefInChain arM fr dst r →
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseGarb arE src = false ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = arE[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (arE[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (arE[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = arE[src + 3 + j]?) :
    CompactPrefixOk F_cur cv dst arM ∧
    (∀ r, RefInChain arM fr dst r →
      r ∈ arenaClauseRefs arM dst ∧ arenaClauseGarb arM r = false ∧
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseLits arM r = arenaClauseLits arE src) :=
  let ⟨hc, hch⟩ := compactRange_extend_move_chain hcmpE.toRange0 hcmpM_fr.toRange0
    (Nat.zero_le _) harE_len harM_len hmv hmap
  ⟨hc.toPrefix, hch⟩

public theorem watchSliceLtOk_of_wlp_lt {keep dst : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk dst F_cur cv al ar wstk lit p rem)
    (hwlp : ∀ pr ∈ Arena.arenaWatchLargePairs wstk p rem, pr.2.toNat < keep) :
    WatchSliceLtOk keep F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    rw [fb_wlp_step, hp, Option.getD_some, ite_eq_right hf] at hwlp
    exact .bin hp hf hne hlt hent (ih hwlp)
  | @large p rem w0 cref hp hp1 hnb hlt8 _ href _ ih =>
    rw [show rem + 2 = (rem + 1) + 1 by omega, fb_wlp_step,
      hp, hp1, Option.getD_some, Option.getD_some, ite_eq_left hnb] at hwlp
    exact .large hp hp1 hnb hlt8 (hwlp _ (List.mem_cons_self ..)) href
      (ih fun pr hpr => hwlp pr (List.mem_cons_of_mem _ hpr))

public theorem watchSliceLtOk_mono_keep {k1 k2 : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hk : k1 ≤ k2) (h : WatchSliceLtOk k1 F_cur cv al ar wstk lit p rem) :
    WatchSliceLtOk k2 F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large hp hp1 hnb hlt8 hlt1 href _ ih =>
    exact .large hp hp1 hnb hlt8 (Nat.lt_of_lt_of_le hlt1 hk) href ih

public theorem watchSliceLtOk_to_dense {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk 0 F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt' hent _ ih => exact .bin hp hf hne hlt' hent ih
  | large _ _ _ _ hlt' => exact absurd hlt' (Nat.not_lt_zero _)

public theorem watchSliceLtOk_of_binOnly {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceLtOk 0 F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih

public theorem modeWatchesInv_of_watchSliceLtOk {keep dst : Nat} {F_cur : List (List Nat)}
    {cv al wl : Nat} {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hdk : 0 < keep → dm = 0#64)
    (hlt : ∀ l < 2 * cv, WatchSliceLtOk keep F_cur cv al ar wstk l (watchOff wvec l)
      (watchSize wvec l))
    (hlay : WatchStackLayout cv wl wvec wstk)
    (hkeep : ∀ r ∈ arenaClauseRefs ar al, r < keep → r ∈ arenaClauseRefs ar dst) :
    ModeWatchesInv F_cur cv dst wl dm ar wvec wstk := by
  unfold ModeWatchesInv; split
  · exact ⟨hlay, fun l hl =>
      watchSliceLtOk_to_watch (watchSliceLtOk_relocate hkeep (fun _ _ => rfl) (hlt l hl))⟩
  · rename_i hne
    have hkz : keep = 0 := Classical.byContradiction fun hp => hne (hdk (Nat.pos_of_ne_zero hp))
    subst hkz
    exact ⟨hlay, fun l hl =>
      watchSliceLtOk_to_dense (watchSliceLtOk_relocate hkeep (fun _ _ => rfl) (hlt l hl))⟩

public theorem sc_wlp_lt_of_watchSliceLtOk {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    ∀ pr ∈ Arena.arenaWatchLargePairs wstk p rem, pr.2.toNat < keep := by
  induction h with
  | empty => intro _ hm; cases hm
  | @bin p rem w0 hp hb _ _ _ _ ih =>
    rw [fb_wlp_step, hp, Option.getD_some, ite_eq_right hb]
    exact ih
  | @large p rem w0 cr hp hp1 hnb _ hk _ _ ih =>
    rw [show rem + 2 = (rem + 1) + 1 by omega, fb_wlp_step,
      hp, hp1, Option.getD_some, Option.getD_some, ite_eq_left hnb]
    intro pr hpr
    rcases List.mem_cons.mp hpr with rfl | hmem
    · exact hk
    · exact ih pr hmem

public theorem sc_watchLargePairsOk_mono {refs refs' : List Nat}
    {ar ar' wvec wstk : List (BitVec 32)} {oom oom' : BitVec 64} {cv : Nat}
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk refs ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hrefs : ∀ l < 2 * cv, ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l)
        (watchSize wvec l),
      pr.2.toNat ∈ refs' ∧
      (oom' = 0#64 →
        (ar'[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) =
          (ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) ∧
        oom = 0#64 ∧
        (((ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
          ar'[pr.2.toNat + 3]? = ar[pr.2.toNat + 3]? ∧
          ar'[pr.2.toNat + 4]? = ar[pr.2.toNat + 4]?))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk refs' ar' oom' cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro l hl
  refine ⟨(hwok l hl).1, fun pr hp => ?_⟩
  obtain ⟨h1, _, hmatch⟩ := (hwok l hl).2 pr hp
  obtain ⟨hr', ho⟩ := hrefs l hl pr hp
  refine ⟨h1, hr', fun ho' hng' => ?_⟩
  obtain ⟨hg, ho0, h34⟩ := ho ho'
  have hng : ((ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    simpa [hg] using hng'
  obtain ⟨h3, h4⟩ := h34 hng
  simpa [h3, h4] using hmatch ho0 hng

public theorem sc_watchLargePairsOk_of_prefix {F_cur : List (List Nat)}
    {cv start p p' : Nat} {oom : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hcmp : CompactRangeOk F_cur cv start p ar)
    (hp : p ≤ p') (har : p ≤ ar.length) (har' : p ≤ ar'.length)
    (hpre : ∀ i < p, ar'[i]? = ar[i]?)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar' p') ar' oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  obtain ⟨hcmp_eq, hrefs_eq, _⟩ := compactRange_of_prefix_agree hcmp har har' hpre
  refine sc_watchLargePairsOk_mono hwok fun l hl pr hpr => ?_
  have hr_p := ((hwok l hl).2 pr hpr).2.1
  have hwf0 := (hcmp.arena.refs_wf pr.2.toNat hr_p).1
  have hr_sz := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.1
  have hwf1 := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.2.1
  have hwf2 := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.2.2.1
  unfold arenaClauseSize at hwf1 hr_sz
  have hr_p' : pr.2.toNat ∈ arenaClauseRefs ar' p' :=
    (arenaClauseRefs_mono_prefix hp hcmp_eq.arena pr.2.toNat (hrefs_eq ▸ hr_p)).1
  refine ⟨hr_p', fun ho => ⟨by rw [hpre _ (by omega)], ho, fun hng => ?_⟩⟩
  have _ := hcmp.srch_ok pr.2.toNat hr_p hng
  exact ⟨hpre _ (by omega), hpre _ (by omega)⟩

public theorem sc_watchLargePairsOk_nil_of_lt0 {F_cur : List (List Nat)}
    {cv al : Nat} {refs : List Nat} {oom : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hlt : ∀ l < 2 * cv, WatchSliceLtOk 0 F_cur cv al ar wstk l
      (watchOff wvec l) (watchSize wvec l)) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk refs ar' oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := fun l hl => by
  rw [fb_wlp_nil_of_zero (hlt l hl)]
  exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩

public theorem sc_watchLargePairsOk_mono_refs {F_cur : List (List Nat)}
    {cv start p p' : Nat} {oom : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hcmp : CompactRangeOk F_cur cv start p ar) (hp : p ≤ p')
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p') ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) :=
  sc_watchLargePairsOk_mono hwok fun l hl pr hpr =>
    ⟨(arenaClauseRefs_mono_prefix hp hcmp.arena pr.2.toNat ((hwok l hl).2 pr hpr).2.1).1,
      fun ho => ⟨rfl, ho, fun _ => ⟨rfl, rfl⟩⟩⟩

/-! ## 3. `SweepReasonMapInv` Helpers -/

/-- Non-root reason-remapping invariant across arena compaction and binary-reason folding. -/
public structure SweepReasonMapInv (F_cur : List (List Nat)) (cv te0 src dst : Nat)
    (trl0 rsns0 ar0 rsnsL arL lvl0 : List (BitVec 32)) (vals0 : List (BitVec 8)) : Prop where
  map : ∀ idx < te0,
    let p := (trl0[idx]?.getD 0#32).toNat
    let v := p / 2
    let r0 := rsns0[v]?.getD 0xFFFFFFFF#32
    let rL := rsnsL[v]?.getD 0xFFFFFFFF#32
    if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then rL = r0
    else if r0.toNat < src then
      if (rL &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rL &&& 0x7FFFFFFF#32).toNat
        rL ≠ 0xFFFFFFFF#32 ∧ ot < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((lvl0[ot / 2]?.getD 0#32).toNat = 0 ∧ vals0[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (trl0[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (lvl0[ot / 2]?.getD 0#32).toNat ≤ (lvl0[p / 2]?.getD 0#32).toNat)
      else
        rL.toNat < dst ∧ rL.toNat < 0x80000000 ∧ rL ≠ 0xFFFFFFFF#32 ∧
        (rL &&& 0x80000000#32) = 0#32 ∧
        rL.toNat ∈ arenaClauseRefs arL dst ∧
        arenaClauseGarb arL rL.toNat = false ∧
        (∀ q ∈ arenaClauseLits arL rL.toNat, q ∈ arenaClauseLits ar0 r0.toNat) ∧
        p ∈ arenaClauseLits arL rL.toNat
    else rL = r0
  ff_pres : ∀ v < cv,
    rsns0[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
    rsnsL[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32

public theorem SweepReasonMapInv.init {F_cur : List (List Nat)} {cv te0 : Nat}
    {trl0 rsns0 ar0 lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} :
    SweepReasonMapInv F_cur cv te0 0 0 trl0 rsns0 ar0 rsns0 ar0 lvl0 vals0 :=
  ⟨fun _ _ => by
    dsimp only; split
    · rfl
    · rw [ite_eq_right (Nat.not_lt_zero _)],
   fun _ _ h => h⟩

public theorem SweepReasonMapInv.congr_rsns_arena {F_cur : List (List Nat)} {cv te0 src dst : Nat}
    {trl0 rsns0 ar0 rsns1 ar1 rsns2 ar2 lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    (har : ar2 = ar1) (hrs : rsns2 = rsns1)
    (h : SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns1 ar1 lvl0 vals0) :
    SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns2 ar2 lvl0 vals0 := by
  subst har; subst hrs; exact h

public theorem SweepReasonMapInv.congr_prefix {F_cur : List (List Nat)} {cv te0 src dst : Nat}
    {trl0 rsns0 ar0 rsns1 ar1 ar2 lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    (hrefs : arenaClauseRefs ar2 dst = arenaClauseRefs ar1 dst)
    (hcl : ∀ r ∈ arenaClauseRefs ar1 dst,
      arenaClauseGarb ar2 r = arenaClauseGarb ar1 r ∧
      arenaClauseLits ar2 r = arenaClauseLits ar1 r)
    (h : SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns1 ar1 lvl0 vals0) :
    SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns1 ar2 lvl0 vals0 := by
  refine ⟨fun idx hidx => ?_, h.ff_pres⟩
  have h1 := h.map idx hidx; dsimp only at h1 ⊢
  by_cases hc1 : rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h1 ⊢; exact h1
  · rw [ite_eq_right hc1] at h1 ⊢
    by_cases hlt : (rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
    · rw [ite_eq_left hlt] at h1 ⊢
      by_cases hbin :
          (rsns1[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at h1 ⊢; exact h1
      · rw [ite_eq_right hbin] at h1 ⊢
        obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := h1
        exact ⟨ha, hb, hc, hd, hrefs ▸ he, (hcl _ he).1.trans hf,
          fun q hq => hg q ((hcl _ he).2 ▸ hq), (hcl _ he).2 ▸ hh⟩
    · rw [ite_eq_right hlt] at h1 ⊢; exact h1

/-- Valid irredundant prefix chain `[lo, hi)` inside `ar[0 ..< alen)` tracking total
garbage words `gw` (`0x00400000 = PH_RED`, `0x00080000 = PH_GARB`). -/
public inductive PreIrredChain (ar : List (BitVec 32)) (alen : Nat) :
    Nat → Nat → Nat → Prop where
  | empty {p} : PreIrredChain ar alen p p 0
  | step {p hi gw} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00400000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p < arenaNextOff ar alen p → arenaNextOff ar alen p ≤ hi →
      PreIrredChain ar alen (arenaNextOff ar alen p) hi gw →
      PreIrredChain ar alen p hi
        ((if (ar[p]?.getD 0#32 &&& 0x00080000#32) ≠ 0#32 then
          3 + (ar[p + 2]?.getD 0#32).toNat else 0) + gw)

public theorem PreIrredChain.le {ar : List (BitVec 32)} {alen lo hi gw : Nat}
    (h : PreIrredChain ar alen lo hi gw) : lo ≤ hi := by
  induction h with
  | empty => exact Nat.le_refl _
  | step _ _ _ _ _ _ ih => omega

public theorem PreIrredChain.three_le {ar : List (BitVec 32)} {alen lo hi gw : Nat}
    (h : PreIrredChain ar alen lo hi gw) (hlt : lo < hi) : lo + 3 ≤ hi := by
  cases h with | empty => omega | step h3 => exact h3

private theorem pre_arenaSkipShrk_lt_witness (ar : List (BitVec 32)) (alen p fuel : Nat)
    (hp : p ≤ alen) (hf : alen - p ≤ fuel) (hlt : arenaSkipShrk ar alen p fuel < alen) :
    ∃ t, p ≤ t ∧ t + 1 = arenaSkipShrk ar alen p fuel ∧
      ar[t]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
  induction fuel generalizing p with
  | zero =>
    have hpe : p = alen := by omega
    subst hpe; simp [arenaSkipShrk] at hlt
  | succ f ih =>
    unfold arenaSkipShrk at hlt ⊢
    by_cases hp_lt : p < alen
    · rw [ite_eq_left hp_lt] at hlt ⊢
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne] at hlt ⊢
        obtain ⟨t, ht1, ht2, hst⟩ := ih (p + 1) (by omega) (by omega) hlt
        exact ⟨t, by omega, ht2, hst⟩
      · rw [ite_eq_right hne]
        exact ⟨p, Nat.le_refl _, rfl, Classical.byContradiction fun h => hne h⟩
    · rw [ite_eq_right hp_lt] at hlt; omega

private theorem pre_arenaSkipShrk_prefix_eq (ar : List (BitVec 32)) (alen1 alen2 p fuel1 fuel2 :
    Nat)
    (hle : alen1 ≤ alen2) (hres : arenaSkipShrk ar alen2 p fuel2 ≤ alen1)
    (hf1 : alen1 - p ≤ fuel1) (hf2 : alen2 - p ≤ fuel2)
    (hp : p ≤ alen1) (h2 : arenaSkipShrk ar alen2 p fuel2 < alen2) :
    arenaSkipShrk ar alen1 p fuel1 = arenaSkipShrk ar alen2 p fuel2 := by
  induction fuel2 generalizing p fuel1 with
  | zero =>
    have hpe : p = alen2 := by omega
    subst hpe; simp [arenaSkipShrk] at h2
  | succ f2 ih =>
    have hp2 : p < alen2 := Classical.byContradiction fun hge => by
      unfold arenaSkipShrk at h2; rw [ite_eq_right hge] at h2; omega
    cases fuel1 with
    | zero =>
      have hp1 : p = alen1 := by omega
      subst hp1; unfold arenaSkipShrk at hres; rw [ite_eq_left hp2] at hres
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne] at hres
        have := (arenaSkipShrk_bounds (ar := ar) (alen := alen2) (p := p + 1) (fuel := f2)
          (by omega)).1; omega
      · rw [ite_eq_right hne] at hres; omega
    | succ f1 =>
      by_cases hp1 : p < alen1
      · unfold arenaSkipShrk at h2 hres ⊢
        rw [ite_eq_left hp1]; rw [ite_eq_left hp2] at h2 hres ⊢
        by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
        · rw [ite_eq_left hne]; rw [ite_eq_left hne] at h2 hres ⊢
          exact ih (p + 1) f1 hres (by omega) (by omega) (by omega) h2
        · rw [ite_eq_right hne, ite_eq_right hne]
      · have hp_eq : p = alen1 := by omega
        subst hp_eq; unfold arenaSkipShrk at hres; rw [ite_eq_left hp2] at hres
        by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
        · rw [ite_eq_left hne] at hres
          have := (arenaSkipShrk_bounds (ar := ar) (alen := alen2) (p := p + 1) (fuel := f2)
          (by omega)).1; omega
        · rw [ite_eq_right hne] at hres; omega

public theorem pre_arenaNextOff_lt_props {ar : List (BitVec 32)} {p hi alen : Nat}
    (hp3 : p + 3 ≤ hi) (hle : hi ≤ alen) (hlt : arenaNextOff ar alen p < alen) :
    p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ arenaNextOff ar alen p ∧
    ((ar[p]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 →
      ∃ t, p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ t ∧
        t + 1 = arenaNextOff ar alen p ∧ ar[t]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    (arenaNextOff ar alen p ≤ hi → arenaNextOff ar hi p = arenaNextOff ar alen p) := by
  have hp3a : ¬ (p + 3 > alen) := by omega
  unfold arenaNextOff at hlt ⊢
  rw [ite_eq_right hp3a] at hlt ⊢
  by_cases hgt : p + 3 + (ar[p + 2]?.getD 0#32).toNat > alen
  · rw [ite_eq_left hgt] at hlt; omega
  · rw [ite_eq_right hgt] at hlt ⊢
    by_cases hsh : (ar[p]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh] at hlt ⊢
      have hge := (arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := p + 3 + (ar[p + 2]?.getD 0#32).toNat)
        (fuel := alen - (p + 3 + (ar[p + 2]?.getD 0#32).toNat)) (by omega)).1
      refine ⟨hge, fun _ => pre_arenaSkipShrk_lt_witness _ _ _ _ (by omega) (Nat.le_refl _) hlt,
        fun hres => ?_⟩
      have hfit : ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > hi) := by omega
      rw [ite_eq_right (show ¬ (p + 3 > hi) by omega), ite_eq_right hfit, ite_eq_left hsh]
      exact pre_arenaSkipShrk_prefix_eq ar hi alen (p + 3 + (ar[p + 2]?.getD 0#32).toNat)
        (hi - (p + 3 + (ar[p + 2]?.getD 0#32).toNat))
        (alen - (p + 3 + (ar[p + 2]?.getD 0#32).toNat)) hle hres (Nat.le_refl _) (Nat.le_refl _)
        (by omega) hlt
    · rw [ite_eq_right hsh] at hlt ⊢
      refine ⟨Nat.le_refl _, fun hc => absurd hc hsh, fun hres => ?_⟩
      have hfit : ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > hi) := by omega
      rw [ite_eq_right (show ¬ (p + 3 > hi) by omega), ite_eq_right hfit, ite_eq_right hsh]

public theorem PreIrredChain.gw_le {ar : List (BitVec 32)} {alen lo hi gw : Nat}
    (h : PreIrredChain ar alen lo hi gw) (hhi : hi < alen) : gw ≤ hi - lo := by
  induction h with
  | empty => exact Nat.zero_le _
  | @step p hi gw hp3 _ _ _ _ _ ih =>
    have hprops := pre_arenaNextOff_lt_props (ar := ar) hp3 (Nat.le_of_lt hhi) (by omega)
    have hih := ih hhi
    split <;> omega

public theorem PreIrredChain.snoc_gw {ar : List (BitVec 32)} {alen lo p np gw gw' : Nat}
    (h : PreIrredChain ar alen lo p gw) (hp3 : p + 3 ≤ np)
    (hfl : (ar[p]?.getD 0#32 &&& 0x00400000#32) = 0#32)
    (hsz : 3 ≤ (ar[p + 2]?.getD 0#32).toNat)
    (hp_np : p < np) (hnp_eq : arenaNextOff ar alen p = np)
    (hgw : gw + (if (ar[p]?.getD 0#32 &&& 0x00080000#32) ≠ 0#32 then
      3 + (ar[p + 2]?.getD 0#32).toNat else 0) = gw') :
    PreIrredChain ar alen lo np gw' := by
  subst hgw
  induction h with
  | empty =>
    rw [Nat.zero_add]
    exact .step hp3 hfl hsz (by rwa [hnp_eq]) (by rw [hnp_eq]; exact Nat.le_refl _)
      (by rw [hnp_eq]; exact .empty)
  | @step a hi gwa ha3 hafl hasz ha_np hafit _ ih =>
    have hhi : hi ≤ np := by omega
    rw [Nat.add_assoc]
    exact .step (Nat.le_trans ha3 hhi) hafl hasz ha_np (Nat.le_trans hafit hhi)
      (ih hp3 hfl hsz hp_np hnp_eq)

public theorem preIrredChain_mem_next {F_cur : List (List Nat)} {cv alen p fp gw : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hc : PreIrredChain ar alen p fp gw) (hfp : fp < alen) (hp : p ∈ arenaClauseRefs ar alen) :
    fp ∈ arenaClauseRefs ar alen ∧
    (∀ fuel, fp - p ≤ fuel → ∀ r ∈ arenaScanRefs ar fp p fuel,
      r ∈ arenaClauseRefs ar alen ∧ r < fp ∧
      (ar[r]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
      3 ≤ (ar[r + 2]?.getD 0#32).toNat ∧
      arenaNextOff ar alen r = arenaNextOff ar fp r ∧
      r < arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ fp) ∧
    (∀ r ∈ arenaClauseRefs ar alen, p ≤ r → r < fp → r ∈ arenaScanRefs ar fp p (fp - p)) := by
  induction hc with
  | @empty p =>
    refine ⟨hp, fun fuel _ r hr => ?_, fun _ _ _ _ => by omega⟩
    cases fuel with
    | zero => simp [arenaScanRefs] at hr
    | succ f => unfold arenaScanRefs at hr; simp [show ¬ (p + 3 ≤ p) by omega] at hr
  | @step p fp gw hp3 hfl hsz hp_np hnp_hi htl ih =>
    let nxt := arenaNextOff ar alen p
    have hprops := pre_arenaNextOff_lt_props (ar := ar) hp3 (Nat.le_of_lt hfp) (by omega)
    have hnxt_fp : arenaNextOff ar fp p = nxt := hprops.2.2 hnp_hi
    have hnxt_mem : nxt ∈ arenaClauseRefs ar alen :=
      (arenaClauseRefs_next_mem ha hp).resolve_left (by have := htl.le; omega)
    obtain ⟨hfp_mem, ih_fwd, ih_bwd⟩ := ih hfp hnxt_mem
    refine ⟨hfp_mem, fun fuel hf r hr => ?_, fun r hr hpr hrlt => ?_⟩
    · cases fuel with
      | zero => omega
      | succ f =>
        unfold arenaScanRefs at hr
        simp only [hp3, ↓reduceIte, hnxt_fp, List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact ⟨hp, by omega, hfl, hsz, hnxt_fp.symm, hp_np, hnp_hi⟩
        · exact ih_fwd f (by omega) r hrest
    · rcases Nat.eq_or_lt_of_le hpr with rfl | hlt
      · rw [show fp - p = (fp - p - 1) + 1 by omega]; unfold arenaScanRefs; simp [hp3]
      · have hdisj := arenaScanRefs_disjoint hp hr hlt
        rw [show fp - p = (fp - p - 1) + 1 by omega]; unfold arenaScanRefs
        simp only [hp3, ↓reduceIte, hnxt_fp, List.mem_cons]
        right
        rw [← arenaScanRefs_fuel_ge (ar := ar) (alen := fp) (pos := nxt)
          (f1 := fp - nxt) (f2 := fp - p - 1) (Nat.le_refl _) (by omega)]
        exact ih_bwd r hr hdisj hrlt

public theorem preIrredChain_mem_refs {ar : List (BitVec 32)} {alen fp : Nat}
    (hfp : fp < alen) :
    ∀ {p mid gw1 gw2 : Nat}, PreIrredChain ar alen p mid gw1 →
      PreIrredChain ar alen mid fp gw2 → mid < fp →
      ∀ f, fp - p ≤ f → mid ∈ arenaScanRefs ar fp p f := by
  intro p mid gw1 gw2 hc1 hc2 hlt
  induction hc1 with
  | empty =>
    intro f _
    cases hc2 with
    | empty => omega
    | @step _ _ _ hp3 _ _ _ _ _ =>
      rw [show f = (f - 1) + 1 by omega, arenaScanRefs.eq_2]; simp [hp3]
  | @step p _ _ _ _ _ _ _ htl ih =>
    intro f hf
    have hmf := hc2.le; have htl_le := htl.le
    have hprops := pre_arenaNextOff_lt_props (ar := ar) (p := p) (hi := fp) (alen := alen)
      (by omega) (Nat.le_of_lt hfp) (by omega)
    rw [show f = (f - 1) + 1 by omega, arenaScanRefs.eq_2,
      ite_eq_left (by omega : p + 3 ≤ fp), List.mem_cons]
    right; rw [hprops.2.2 (by omega)]
    exact ih hc2 hlt (f - 1) (by omega)

private theorem pre_skipShrk_congr_sent {ar' ar : List (BitVec 32)} {alen q fuel : Nat}
    (hal_len : alen ≤ ar.length) (hq : q ≤ alen)
    (hsent : ∀ t < alen, ar[t]? = some 0xFFFFFFFF#32 → ar'[t]? = some 0xFFFFFFFF#32)
    (hnsent : ∀ k, q ≤ k → k < arenaSkipShrk ar alen q fuel →
      ar[k]? ≠ some 0xFFFFFFFF#32 → ar'[k]? = ar[k]?) :
    arenaSkipShrk ar' alen q fuel = arenaSkipShrk ar alen q fuel := by
  induction fuel generalizing q with
  | zero => rfl
  | succ f ih =>
    unfold arenaSkipShrk
    by_cases hlt : q < alen
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      by_cases hff : ar[q]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · have hne_s : ar[q]? ≠ some 0xFFFFFFFF#32 := fun hs => hff (by simp [hs])
        have hlt_sk : q < arenaSkipShrk ar alen q (f + 1) := by
          unfold arenaSkipShrk; rw [ite_eq_left hlt, ite_eq_left hff]
          have := (arenaSkipShrk_bounds (ar := ar) (alen := alen) (p := q + 1) (fuel := f)
            (by omega)).1; omega
        have heq_q := hnsent q (Nat.le_refl _) hlt_sk hne_s
        have hff' : ar'[q]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by rwa [heq_q]
        rw [ite_eq_left hff, ite_eq_left hff']
        refine ih (by omega) fun k hk1 hk2 hns => hnsent k (by omega) ?_ hns
        unfold arenaSkipShrk; rw [ite_eq_left hlt, ite_eq_left hff]; exact hk2
      · have heq_q : ar[q]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
          Classical.byContradiction hff
        have hq_len : q < ar.length := Nat.lt_of_lt_of_le hlt hal_len
        have hsome : ar[q]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem hq_len, Option.getD_some] at heq_q
          rw [List.getElem?_eq_getElem hq_len, heq_q]
        have h1 : ar'[q]? = some 0xFFFFFFFF#32 := hsent q hlt hsome
        rw [ite_eq_right (by simp [h1]), ite_eq_right hff]
    · rw [ite_eq_right hlt, ite_eq_right hlt]

public theorem pre_irred_prefix_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} {fp gw : Nat}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hfp_pos : 0 < fp) (hfp_lt : fp < h.arena_len.toNat)
    (hc0 : PreIrredChain vs.arena h.arena_len.toNat 0 fp gw) (har' : ar'.length = h.arena_cap.toNat)
    (htail : ∀ i, fp ≤ i → i < h.arena_len.toNat → ar'[i]? = vs.arena[i]?)
    (hmatch : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < fp →
      ar'[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → ar'[j]? = vs.arena[j]?)
    (hsent : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      ar'[t]? = some 0xFFFFFFFF#32) :
    let vs' := vs.set .arena ar'
    fp ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
    gw ≤ fp ∧
    CompactRangeOk F_cur h.cur_vars.toNat fp fp ar' ∧
    SweepReasonMapInv F_cur h.cur_vars.toNat h.trail_end.toNat fp fp
      vs.trail vs.reason ar' vs.reason ar' vs.level vs.values ∧
    CoreWitnessInv F0 F_cur h vs' ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    (0 < h.cur_level.toNat → CollectReasonsMarked h vs →
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        0 < (vs.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
        fp ≤ rsn.toNat → (arenaHdr ar' rsn.toNat &&& 0x00200000#32) ≠ 0#32) ∧
    (DenseWatchLargeOk h vs → DenseWatchLargeOk h vs') := by
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have h0_mem : 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
    arenaClauseRefs_zero_mem hw.arena (by omega)
  obtain ⟨hfp_mem, hfwd0, hbwd0⟩ := preIrredChain_mem_next hw.arena hc0 hfp_lt h0_mem
  have hlen_fp : 0 + 3 ≤ fp := by
    cases hc0 with | empty => omega | step hp3 => exact hp3
  have hstep_fp : ∀ r ∈ arenaScanRefs vs.arena fp 0 fp,
      arenaNextOff vs.arena h.arena_len.toNat r = arenaNextOff vs.arena fp r ∧
      (arenaNextOff vs.arena fp r = fp ∨ arenaNextOff vs.arena fp r + 3 ≤ fp) := by
    intro r hr; obtain ⟨hr_mem, _, _, _, hna, _, hnp_fp⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    refine ⟨hna, ?_⟩
    rw [← hna]
    by_cases he : arenaNextOff vs.arena h.arena_len.toNat r = fp
    · exact Or.inl he
    · right
      have hnxt_mem : arenaNextOff vs.arena h.arena_len.toNat r ∈
          arenaClauseRefs vs.arena h.arena_len.toNat :=
        (arenaClauseRefs_next_mem hw.arena hr_mem).resolve_left (by omega)
      have hnxt_in := hbwd0 _ hnxt_mem (Nat.zero_le _) (by omega)
      have _ := hfwd0 fp (Nat.le_refl fp) _ hnxt_in
      have hwf_nxt := hw.arena.refs_wf _ hnxt_mem
      have _ := hwf_nxt.2.1; have _ := hwf_nxt.2.2.1; omega
  have hfp_props : ∀ {r}, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat → r < fp →
      r + 3 ≤ fp ∧ arenaNextOff vs.arena h.arena_len.toNat r ≤ fp ∧
      r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ≤ arenaNextOff vs.arena h.arena_len.toNat r ∧
      ((arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 →
        ∃ t, r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ≤ t ∧
          t + 1 = arenaNextOff vs.arena h.arena_len.toNat r ∧
          vs.arena[t]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) := by
    intro r hr hrlt
    have hwf := hw.arena.refs_wf r hr
    have hnp_fp := (hfwd0 fp (Nat.le_refl fp) r (hbwd0 r hr (Nat.zero_le _) hrlt)).2.2.2.2.2.2
    have hr3_fp : r + 3 ≤ fp := by
      have hfit := hwf.2.2.1; unfold arenaClauseSize at hfit; have _ := hwf.2.1; omega
    have hp := pre_arenaNextOff_lt_props (ar := vs.arena) (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by omega)
    exact ⟨hr3_fp, hnp_fp, hp.1, hp.2.1⟩
  have hsrch_fp : ∀ {r}, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat → r < fp →
      ar'[r + 1]? = vs.arena[r + 1]? ∧ ar'[r + 2]? = vs.arena[r + 2]? := by
    intro r hr hrlt
    have hm_j := (hmatch r hr hrlt).2
    have hfit := (hfp_props hr hrlt).2.2.1
    have hsz := (hw.arena.refs_wf r hr).2.1; unfold arenaClauseSize at hsz
    exact ⟨hm_j (r + 1) (by omega) (by omega), hm_j (r + 2) (by omega) (by omega)⟩
  have hnx_fp_eq : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < fp →
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr hrlt
    have hwf := hw.arena.refs_wf r hr
    obtain ⟨hm_r, hm_j⟩ := hmatch r hr hrlt
    have hr0_sh : (ar'[r]?.getD 0#32 &&& 0x00800000#32) =
        (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) := by
      rw [hm_r, Option.getD_some, (bv32_bit21_clear_pres _).2.1]
    have hsz_e : (ar'[r + 2]?.getD 0#32).toNat = (vs.arena[r + 2]?.getD 0#32).toNat := by
      rw [(hsrch_fp hr hrlt).2]
    have hp3_al : ¬ (r + 3 > h.arena_len.toNat) := by have := hwf.1; omega
    have hgt_al : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
      have := hwf.2.2.1; have := hwf.2.2.2.1; unfold arenaClauseSize at *; omega
    have hgt_e : ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
      rwa [hsz_e]
    unfold arenaNextOff
    rw [ite_eq_right hp3_al, ite_eq_right hp3_al, ite_eq_right hgt_e, ite_eq_right hgt_al,
      hr0_sh, hsz_e]
    by_cases hsh : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh, ite_eq_left hsh]
      have hnp_e : arenaNextOff vs.arena h.arena_len.toNat r =
          arenaSkipShrk vs.arena h.arena_len.toNat
            (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
            (h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)) := by
        unfold arenaNextOff; rw [ite_eq_right hp3_al, ite_eq_right hgt_al, ite_eq_left hsh]
      exact pre_skipShrk_congr_sent (by rw [har_len]; exact hb.arena_len_le) (by
        unfold arenaClauseSize at hwf; omega) hsent fun k _ hk2 _ =>
        hm_j k (by omega) (by rw [hnp_e]; exact hk2)
    · rw [ite_eq_right hsh, ite_eq_right hsh]
  have hnx_fp_trunc : ∀ {r}, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat → r < fp →
      arenaNextOff ar' fp r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr hrlt
    have hnx' := hnx_fp_eq r hr hrlt
    obtain ⟨hr3_fp, hnp_fp, _, _⟩ := hfp_props hr hrlt
    have hp' := pre_arenaNextOff_lt_props (ar := ar') (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by rw [hnx']; omega)
    rw [hp'.2.2 (by rw [hnx']; exact hnp_fp), hnx']
  have hrefs_fp_eq : arenaClauseRefs ar' fp = arenaClauseRefs vs.arena fp := by
    refine arenaClauseRefs_congr fun r hr => ?_
    obtain ⟨hr_k, hrlt, _, _, hna, _, _⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    rw [hnx_fp_trunc hr_k hrlt, hna]
  have hmeta_fp : ∀ r ∈ arenaClauseRefs ar' fp,
      r ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ r < fp ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
    intro r hr; rw [hrefs_fp_eq] at hr
    obtain ⟨hr_k, hr_lt, _⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    obtain ⟨hm_r, hm_j⟩ := hmatch r hr_k hr_lt
    have hwf := hw.arena.refs_wf r hr_k
    have hfit := (hfp_props hr_k hr_lt).2.2.1
    have hsz_eq : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize; rw [(hsrch_fp hr_k hr_lt).2]
    have hgarb' : arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
      unfold arenaClauseGarb arenaHdr; rw [hm_r, Option.getD_some, (bv32_bit21_clear_pres _).1]
    have hbd_k : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
      unfold arenaClauseSize at hwf ⊢; have := hb.arena_len_le; rw [har_len]; omega
    have hbd_k' : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq, har', ← har_len]; exact hbd_k
    refine ⟨hr_k, hr_lt, hsz_eq, hgarb',
      arenaClauseLits_eq_of_hold hbd_k hbd_k' hsz_eq fun j hj => hm_j (r + 3 + j) (by omega) ?_⟩
    unfold arenaClauseSize at hj; omega
  have hshrk_fp : ∀ {r}, r ∈ arenaClauseRefs ar' fp → (arenaHdr ar' r &&& 0x00800000#32) ≠ 0#32 →
      ∃ t, r + 3 + arenaClauseSize ar' r ≤ t ∧ t < fp ∧ ar'[t]? = some 0xFFFFFFFF#32 := by
    intro r hr hsh
    have hm := hmeta_fp r hr
    have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
      unfold arenaHdr at hsh ⊢
      rwa [(hmatch r hm.1 hm.2.1).1, Option.getD_some, (bv32_bit21_clear_pres _).2.1] at hsh
    have hnp_fp := (hfp_props hm.1 hm.2.1).2.1
    obtain ⟨t, ht1, ht2, hst⟩ := (hfp_props hm.1 hm.2.1).2.2.2 hsh0
    have hvs_len_t : t < vs.arena.length := by rw [har_len]; have := hb.arena_len_le; omega
    have hsome : vs.arena[t]? = some 0xFFFFFFFF#32 := by
      rw [List.getElem?_eq_getElem hvs_len_t, Option.getD_some] at hst
      rw [List.getElem?_eq_getElem hvs_len_t, hst]
    exact ⟨t, by rw [hm.2.2.1]; exact ht1, by omega, hsent t (by omega) hsome⟩
  have hstep_fp' : ∀ r ∈ arenaScanRefs ar' fp 0 fp,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff ar' fp r ∧
      (arenaNextOff ar' fp r = fp ∨ arenaNextOff ar' fp r + 3 ≤ fp) := by
    intro r hr
    have hr_v : r ∈ arenaClauseRefs vs.arena fp := hrefs_fp_eq ▸ hr
    obtain ⟨hr_k, hrlt, _, _, hna, _, _⟩ := hfwd0 fp (Nat.le_refl fp) r hr_v
    have htr := hnx_fp_trunc hr_k hrlt
    exact ⟨(hnx_fp_eq r hr_k hrlt).trans htr.symm, by rw [htr, hna]; exact (hstep_fp r hr_v).2⟩
  have hsplit_k : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena fp ++
        arenaScanRefs vs.arena h.arena_len.toNat fp (h.arena_len.toNat - fp) := by
    unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := vs.arena) (alen := h.arena_len.toNat) (pos := 0)
      (f1 := h.arena_len.toNat) (f2 := fp + (h.arena_len.toNat - fp)) (Nat.le_refl _) (by omega)]
    exact scanRefs_split_at (Nat.le_of_lt hfp_lt) fp 0 (Nat.le_refl fp) (Or.inr ⟨hlen_fp, hstep_fp⟩)
  have hsplit_k' : arenaClauseRefs ar' h.arena_len.toNat =
      arenaClauseRefs ar' fp ++
        arenaScanRefs ar' h.arena_len.toNat fp (h.arena_len.toNat - fp) := by
    unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := ar') (alen := h.arena_len.toNat) (pos := 0)
      (f1 := h.arena_len.toNat) (f2 := fp + (h.arena_len.toNat - fp)) (Nat.le_refl _) (by omega)]
    exact scanRefs_split_at (Nat.le_of_lt hfp_lt) fp 0 (Nat.le_refl fp)
      (Or.inr ⟨hlen_fp, hstep_fp'⟩)
  have htail_scan : arenaScanRefs ar' h.arena_len.toNat fp (h.arena_len.toNat - fp) =
      arenaScanRefs vs.arena h.arena_len.toNat fp (h.arena_len.toNat - fp) :=
    arenaScanRefs_congr fun r hr => by
      have hbd := arenaScanRefs_mem_bounds hr
      have hnb := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) hbd.2
      exact arenaNextOff_congr_block (htail r hbd.1 (by omega))
        (htail (r + 2) (by omega) (by omega)) (fun i _ _ => htail i (by omega) (by omega))
  have hrefs_k_eq : arenaClauseRefs ar' h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [hsplit_k', hsplit_k, hrefs_fp_eq, htail_scan]
  have hfp_k' : fp ∈ arenaClauseRefs ar' h.arena_len.toNat := hrefs_k_eq ▸ hfp_mem
  have hcl_k : ∀ r ∈ arenaClauseRefs ar' h.arena_len.toNat,
      (¬ r < fp → ar'[r]? = vs.arena[r]?) ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := fun r hr => by
    have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
    by_cases hlt : r < fp
    · have hrf : r ∈ arenaClauseRefs ar' fp := by
        rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
      have hm := hmeta_fp r hrf
      exact ⟨fun h => absurd hlt h, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    · obtain ⟨_, _, hwf1, hwf2, _⟩ := hw.arena.refs_wf r hrk
      have hsz_e : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
        unfold arenaClauseSize; rw [htail (r + 2) (by omega) (by omega)]
      have hgb_e : arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
        unfold arenaClauseGarb arenaHdr; rw [htail r (by omega) (by omega)]
      have hbd1 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
        rw [hsz_e, har']; unfold arenaClauseSize at hwf1 ⊢; have := hb.arena_len_le; omega
      have hbd2 : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
        rw [har_len]; unfold arenaClauseSize at hwf1 ⊢; have := hb.arena_len_le; omega
      exact ⟨fun _ => htail r (by omega) (by omega), hsz_e, hgb_e,
        arenaClauseLits_eq_of_hold hbd2 hbd1 hsz_e fun j hj => by
          unfold arenaClauseSize at hwf1 hj; exact htail (r + 3 + j) (by omega) (by omega)⟩
  have hcmp' : CompactRangeOk F_cur h.cur_vars.toNat fp fp ar' := by
    refine ⟨⟨Or.inr hlen_fp, ?_, fun _ hr hsh => hshrk_fp hr hsh, ?_, ?_⟩, fun _ hr _ => ?_,
        fun r hr hng => ?_, fun r hr hng => ?_⟩
    · intro r hr; have hm := hmeta_fp r hr; have hwf := hw.arena.refs_wf r hm.1
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := hrefs_fp_eq ▸ hr
      obtain ⟨hr3_fp, hnp_fp, hfit0, _⟩ := hfp_props hm.1 hm.2.1
      rw [hnx_fp_trunc hm.1 hm.2.1]
      have hn_s := (hstep_fp r hr0).2
      rw [← (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.2.2.1] at hn_s
      exact ⟨hr3_fp, by rw [hm.2.2.1]; exact hwf.2.1,
        by rw [hm.2.2.1]; exact hfit0, hnp_fp, hn_s⟩
    · intro r hr hng l hl; have hm := hmeta_fp r hr
      rw [hm.2.2.2.1] at hng; rw [hm.2.2.2.2] at hl; exact hw.arena.lits_lt r hm.1 hng l hl
    · intro r hr hng; have hm := hmeta_fp r hr
      rw [hm.2.2.2.1] at hng; rw [hm.2.2.2.2]; exact hw.arena.entails r hm.1 hng
    · have := hmeta_fp _ hr; omega
    · have hm := hmeta_fp r hr; rw [hm.2.2.2.1] at hng; rw [hm.2.2.2.2]; exact hnd r hm.1 hng
    · have hm := hmeta_fp r hr
      have hgb0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false :=
        hm.2.2.2.1.symm.trans hng
      obtain ⟨h1', h2'⟩ := hsrch_fp hm.1 hm.2.1
      simpa [h1', h2'] using hw.srch_ok r hm.1 hgb0
  have hrm' : SweepReasonMapInv F_cur h.cur_vars.toNat h.trail_end.toNat fp fp
      vs.trail vs.reason ar' vs.reason ar' vs.level vs.values := by
    refine ⟨fun idx hidx => ?_, fun _ _ h => h⟩
    dsimp only; split
    · rfl
    · rename_i hc1; split
      · rename_i hlt
        have hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
        have hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) = 0#32 := Classical.byContradiction fun h => hc1 (Or.inr h)
        have hri := hw.reason_inv idx hidx hne; rw [ite_eq_right (fun h => h hlg)] at hri
        have hrf : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
            arenaClauseRefs ar' fp := by
          rw [hrefs_fp_eq]; exact hbwd0 _ hri.1 (Nat.zero_le _) hlt
        have hm := hmeta_fp _ hrf
        have hlt8 := (bv32_lt_highbit_iff _).mpr hlg
        rw [ite_eq_right (fun h => h hlg)]
        exact ⟨hm.2.1, hlt8, hne, hlg, hrf, hm.2.2.2.1.trans hri.2.1, fun _ h => h,
          by simpa [hm.2.2.2.2] using hw.reason_lit_mem idx hidx hne hlg⟩
      · rfl
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' := by
    refine ⟨hw.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      have hwf := hw.arena.refs_wf r hrk
      have hnx_e : arenaNextOff ar' h.arena_len.toNat r =
          arenaNextOff vs.arena h.arena_len.toNat r := by
        by_cases hlt : r < fp
        · exact hnx_fp_eq r hrk hlt
        · exact arenaNextOff_congr_block (htail r (by omega) (by omega))
            (htail (r + 2) (by omega) (by omega)) (fun i _ _ => htail i (by omega) (by omega))
      rw [hnx_e, (hcl_k r hr).2.1]; exact hwf
    · intro r hr hsh
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      by_cases hlt : r < fp
      · obtain ⟨t, ht1, ht2, hst⟩ := hshrk_fp (hrefs_fp_eq ▸ hbwd0 r hrk (Nat.zero_le _) hlt) hsh
        exact ⟨t, ht1, by omega, hst⟩
      · have hh0 := (hcl_k r hr).1 hlt
        have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [← hh0]
        obtain ⟨t, ht1, ht2, hst⟩ := hw.arena.shrk_term r hrk hsh0
        exact ⟨t, by rw [(hcl_k r hr).2.1]; exact ht1, ht2, by rw [htail t (by omega) ht2, hst]⟩
    · intro r hr hng l hl
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2] at hl
      exact hw.arena.lits_lt r hrk hng l hl
    · intro r hr hng
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2]
      exact hw.arena.entails r hrk hng
  have hwat' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar' vs.watch_vec vs.watch_stk :=
    modeWatchesInv_with_refs hw.watches (fun r hr => hrefs_k_eq ▸ hr)
  have hvs'_ar : (vs.set .arena ar').arena = ar' := rfl
  have hvs'_rsn : (vs.set .arena ar').reason = vs.reason := rfl
  have hvs'_trl : (vs.set .arena ar').trail = vs.trail := rfl
  have hvs'_wv : (vs.set .arena ar').watch_vec = vs.watch_vec := rfl
  have hvs'_ws : (vs.set .arena ar').watch_stk = vs.watch_stk := rfl
  have hw' : CoreWitnessInv F0 F_cur h (vs.set .arena ar') :=
    { hw with
      arena := by rw [hvs'_ar]; exact ha'
      srch_ok := fun r hr hng => by
        rw [hvs'_ar] at hr hng ⊢
        have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
        have hwf := hw.arena.refs_wf r hrk
        have hgb0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false :=
          (hcl_k r hr).2.2.1.symm.trans hng
        have hs0 := hw.srch_ok r hrk hgb0
        by_cases hlt : r < fp
        · obtain ⟨h1', h2'⟩ := hsrch_fp hrk hlt; simpa [h1', h2'] using hs0
        · simpa [htail (r + 1) (by omega) (by omega), htail (r + 2) (by omega) (by omega)] using hs0
      watches := by rw [hvs'_ar, hvs'_wv, hvs'_ws]; exact hwat'
      reason_inv := fun idx hidx hne => by
        rw [hvs'_trl, hvs'_rsn] at hne ⊢
        have hri := hw.reason_inv idx hidx hne
        by_cases hb0 : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hb0] at hri ⊢; exact hri
        · rw [ite_eq_right hb0] at hri ⊢
          have hr1' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
              arenaClauseRefs ar' h.arena_len.toNat := by rw [hrefs_k_eq]; exact hri.1
          rw [hvs'_ar]
          exact ⟨hr1', (hcl_k _ hr1').2.2.1.trans hri.2.1,
            fun q hq => hri.2.2 q ((hcl_k _ hr1').2.2.2 ▸ hq)⟩
      reason_lit_mem := fun idx hidx hne hlg => by
        change ((vs.trail[idx]?.getD 0#32).toNat) ∈ arenaClauseLits ar'
          ((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
        have hri := hw.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
        have hr1' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
            arenaClauseRefs ar' h.arena_len.toNat := by rw [hrefs_k_eq]; exact hri.1
        rw [(hcl_k _ hr1').2.2.2]; exact hw.reason_lit_mem idx hidx hne hlg }
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := fun r hr hng => by
    have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
    rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2]; exact hnd r hrk hng
  refine ⟨hfp_k', hc0.gw_le hfp_lt, hcmp', hrm', hw', hnd',
      fun _ hrmk idx hidx hlv hlg hge => ?_, ?_⟩
  · have hmk := hrmk idx hidx hlv hlg
    have hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        0xFFFFFFFF#32 := fun hff => by rw [hff] at hlg; simp at hlg
    have hri := hw.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    have hlt : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
        h.arena_len.toNat := by have := (hw.arena.refs_wf _ hri.1).1; omega
    have hr_eq := htail _ hge hlt
    change (arenaHdr ar' _ &&& 0x00200000#32) ≠ 0#32
    unfold arenaHdr at hmk ⊢; rwa [hr_eq]
  · intro hdwl0 hdm0
    rw [hvs'_ar, hvs'_wv, hvs'_ws]
    refine sc_watchLargePairsOk_mono (hdwl0 hdm0) fun l hl pr hpr => ?_
    have hrk := ((hdwl0 hdm0 l hl).2 pr hpr).2.1
    have hwf := hw.arena.refs_wf _ hrk
    unfold arenaClauseSize at hwf
    have hrk' : pr.2.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat := hrefs_k_eq ▸ hrk
    refine ⟨hrk', fun ho => ⟨?_, ho, fun _ => ?_⟩⟩
    · by_cases hlt : pr.2.toNat < fp
      · rw [(hmatch _ hrk hlt).1, Option.getD_some, (bv32_bit21_clear_pres _).1]
      · rw [htail _ (by omega) (by omega)]
    · by_cases hlt : pr.2.toNat < fp
      · have hm_j := (hmatch _ hrk hlt).2
        have _ := (hfp_props hrk hlt).2.2.1
        exact ⟨hm_j _ (by omega) (by omega), hm_j _ (by omega) (by omega)⟩
      · exact ⟨htail _ (by omega) (by omega), htail _ (by omega) (by omega)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
