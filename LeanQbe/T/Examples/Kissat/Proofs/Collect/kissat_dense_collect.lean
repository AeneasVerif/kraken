/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_dense_collect` (`Proofs.Collect.kissat_dense_collect`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem denseHdr_self (h : FullHdr) :
    { h with
      arena_len := h.arena_len, arena_garbage := h.arena_garbage,
      first_reducible := h.first_reducible, num_irred := h.num_irred,
      num_redundant := h.num_redundant } = h := by
  cases h; rfl

private def DcHdrBox (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop := Eq (h.At hp)

private theorem dcHdrBox_eq (hp : BitVec 64) (h : FullHdr) : DcHdrBox hp h = Eq (h.At hp) := rfl

private def DenseHdrBox (hp : BitVec 64) (h : FullHdr)
    (alen' garb' fred' ni' nr' : BitVec 64) : Mem 64 → Prop :=
  Eq ({ h with
    arena_len := alen', arena_garbage := garb', first_reducible := fred',
    num_irred := ni', num_redundant := nr' }.At hp)

private theorem denseHdrBox_eq (hp : BitVec 64) (h : FullHdr)
    (alen' garb' fred' ni' nr' : BitVec 64) :
    DenseHdrBox hp h alen' garb' fred' ni' nr' =
      Eq ({ h with
        arena_len := alen', arena_garbage := garb', first_reducible := fred',
        num_irred := ni', num_redundant := nr' }.At hp) := rfl

private abbrev DenseMem (hp : BitVec 64) (h : FullHdr)
    (alen' garb' fred' ni' nr' : BitVec 64)
    (ar ll : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  DenseHdrBox hp h alen' garb' fred' ni' nr' ⋆
  array (t := i32) h.arena ar ⋆ array (t := i32) h.last_learned ll ⋆ R

fc_unfold DenseMem

private structure DenseCompPrefix (P : Prop) (F_cur : List (List Nat)) (cv dst : Nat)
    (ar : List (BitVec 32)) : Prop where
  arena : ArenaClausesInv F_cur cv dst ar
  no_shrk_garb : ∀ r ∈ arenaClauseRefs ar dst,
    arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32
  nodup : ArenaVarsNodup dst ar
  srch : P → Arena.arenaLargeSrchOk (arenaClauseRefs ar dst) ar

private theorem dc_arenaClausesInv_zero {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : ArenaClausesInv F_cur cv 0 ar := by
  have hrefs : arenaClauseRefs ar 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
  exact ⟨Or.inl rfl, fun r hr => by simp [hrefs] at hr, fun r hr => by simp [hrefs] at hr,
    fun r hr => by simp [hrefs] at hr, fun r hr => by simp [hrefs] at hr⟩

private theorem dc_arenaScanRefs_fuel_ge {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {f1 f2 pos : Nat}, alen - pos ≤ f1 → f1 ≤ f2 →
      arenaScanRefs ar alen pos f1 = arenaScanRefs ar alen pos f2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, pos, h1, _ => by
    have hge : alen ≤ pos := by omega
    unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ alen) by omega]
  | _ + 1, 0, _, _, _ => by omega
  | f1 + 1, f2 + 1, pos, _, _ => by
    unfold arenaScanRefs
    split
    · rename_i hp
      have hb := (arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hp).1
      congr 1; exact dc_arenaScanRefs_fuel_ge (by omega) (by omega)
    · rfl

private theorem dc_arenaSkipShrk_extend {ar ar' : List (BitVec 32)} {alen1 alen2 t : Nat}
    (hle : alen1 ≤ alen2) (ht : t < alen1) (hsent : ar[t]? = some 0xFFFFFFFF#32)
    (hpre : ∀ i < alen1, ar'[i]? = ar[i]?) :
    ∀ {f1 f2 p : Nat}, p ≤ t → t - p < f1 → t - p < f2 →
      arenaSkipShrk ar' alen2 p f2 = arenaSkipShrk ar alen1 p f1
  | 0, _, _, _, hf1, _ => by omega
  | _, 0, _, _, _, hf2 => by omega
  | f1 + 1, f2 + 1, p, hpt, hf1, hf2 => by
    have hp1 : p < alen1 := by omega
    have hp2 : p < alen2 := by omega
    have hpe : ar'[p]? = ar[p]? := hpre p hp1
    unfold arenaSkipShrk
    simp only [hp1, hp2, ↓reduceIte, hpe]
    split
    · rename_i hne
      have hpne : p ≠ t := fun he => by subst he; simp [hsent] at hne
      exact dc_arenaSkipShrk_extend hle ht hsent hpre (by omega) (by omega) (by omega)
    · rfl

private theorem dc_arenaNextOff_extend {F_cur : List (List Nat)} {cv alen1 alen2 : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen1 ar) (hle : alen1 ≤ alen2)
    (hpre : ∀ i < alen1, ar'[i]? = ar[i]?) :
    ∀ r ∈ arenaClauseRefs ar alen1, arenaNextOff ar' alen2 r = arenaNextOff ar alen1 r := by
  intro r hr
  have hwf := ha.refs_wf r hr
  have hr3 : ¬ (r + 3 > alen1) := by omega
  have hr3' : ¬ (r + 3 > alen2) := by omega
  have hsz_e : ar'[r + 2]? = ar[r + 2]? := hpre (r + 2) (by omega)
  have hsz_eq : (ar'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by rw [hsz_e]
  have hfit1 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen1) := by
    unfold arenaClauseSize at hwf; omega
  have hfit2' : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen2) := by omega
  unfold arenaNextOff
  rw [ite_eq_right (fun h => absurd h hr3), ite_eq_right (fun h => absurd h hr3'),
    hsz_eq, ite_eq_right (fun h => absurd h hfit1), ite_eq_right (fun h => absurd h hfit2'),
    hpre r (by omega)]
  by_cases hsh : (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
  · simp [hsh]
  · simp only [hsh, ↓reduceIte, ne_eq, not_false_eq_true]
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh
    unfold arenaClauseSize at ht1
    exact dc_arenaSkipShrk_extend hle ht2 hsent hpre ht1 (by omega) (by omega)

private theorem dc_arenaClauseRefs_append {F_cur : List (List Nat)} {cv dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv dst ar) (hge3 : 3 ≤ new_sz)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] := by
  have hnxt_hold := dc_arenaNextOff_extend ha (alen2 := dst + 3 + new_sz) (by omega) hhold
  have go : ∀ fuel pos, dst - pos ≤ fuel →
      (pos = dst ∨ (pos + 3 ≤ dst ∧ pos ∈ arenaClauseRefs ar dst)) →
      arenaScanRefs ar' (dst + 3 + new_sz) pos (fuel + (3 + new_sz)) =
        arenaScanRefs ar dst pos fuel ++ [dst] := by
    intro fuel
    induction fuel with
    | zero =>
      intro pos hf hpos
      have hpd : pos = dst := by rcases hpos with rfl | ⟨_, _⟩; rfl; omega
      rcases hpd with rfl
      have h0 : arenaScanRefs ar pos pos 0 = [] := rfl
      rw [h0, List.nil_append]
      have hnxt_d : arenaNextOff ar' (pos + 3 + new_sz) pos = pos + 3 + new_sz := by
        unfold arenaNextOff
        simp [show ¬ (pos + 3 > pos + 3 + new_sz) by omega, hsz, hnoshrk]
      rw [show 3 + new_sz = (2 + new_sz) + 1 by omega]; unfold arenaScanRefs
      simp only [show pos + 3 ≤ pos + 3 + new_sz by omega, ↓reduceIte, hnxt_d]
      cases hrem : 2 + new_sz with
      | zero => omega
      | succ k => unfold arenaScanRefs; simp
    | succ f ih =>
      intro pos hf hpos
      rcases hpos with rfl | ⟨hp3, hmem⟩
      · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
          unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ pos) by omega]
        rw [h0, List.nil_append]
        have hnxt_d : arenaNextOff ar' (pos + 3 + new_sz) pos = pos + 3 + new_sz := by
          unfold arenaNextOff
          simp [show ¬ (pos + 3 > pos + 3 + new_sz) by omega, hsz, hnoshrk]
        rw [show f + 1 + (3 + new_sz) = (f + (3 + new_sz)) + 1 by omega]; unfold arenaScanRefs
        simp only [show pos + 3 ≤ pos + 3 + new_sz by omega, ↓reduceIte, hnxt_d]
        have hnot : ¬ (pos + 3 + new_sz + 3 ≤ pos + 3 + new_sz) := by omega
        cases hrem : f + (3 + new_sz) with
        | zero => omega
        | succ k => unfold arenaScanRefs; simp [hnot]
      · have hloc := hnxt_hold pos hmem
        have hwf := ha.refs_wf pos hmem
        have hb := (arenaNextOff_bounds (ar := ar) (alen := dst) hp3).1
        have hL : arenaScanRefs ar' (dst + 3 + new_sz) pos (f + 1 + (3 + new_sz)) =
            pos :: arenaScanRefs ar' (dst + 3 + new_sz) (arenaNextOff ar dst pos)
              (f + (3 + new_sz)) := by
          rw [show f + 1 + (3 + new_sz) = (f + (3 + new_sz)) + 1 by omega, arenaScanRefs.eq_2]
          simp only [show pos + 3 ≤ dst + 3 + new_sz by omega, ↓reduceIte, hloc]
        have hR : arenaScanRefs ar dst pos (f + 1) =
            pos :: arenaScanRefs ar dst (arenaNextOff ar dst pos) f := by
          rw [arenaScanRefs.eq_2]; simp only [hp3, ↓reduceIte]
        rw [hL, hR, List.cons_append]
        congr 1
        refine ih (arenaNextOff ar dst pos) (by omega) ?_
        rcases arenaClauseRefs_next_mem ha hmem with he | hm
        · exact Or.inl he
        · exact Or.inr ⟨(ha.refs_wf _ hm).1, hm⟩
  rcases ha.len_ok with h0 | h3
  · rcases h0 with rfl
    have hgo := go 0 0 (Nat.le_refl _) (Or.inl rfl)
    simpa [arenaClauseRefs, arenaScanRefs] using hgo
  · have h0_mem : 0 ∈ arenaClauseRefs ar dst := arenaClauseRefs_zero_mem ha (by omega)
    have hgo := go dst 0 (Nat.le_refl _) (Or.inr ⟨by omega, h0_mem⟩)
    unfold arenaClauseRefs
    rwa [dc_arenaScanRefs_fuel_ge (ar := ar') (alen := dst + 3 + new_sz) (pos := 0)
      (f1 := dst + 3 + new_sz) (f2 := dst + (3 + new_sz)) (by omega) (by omega)]

private theorem dc_lastLearnedWf_of_all_sentinel {alen : Nat} {ar ll : List (BitVec 32)}
    (h : ∀ j < 16, ll[j]? = some 0xFFFFFFFF#32) : LastLearnedWf alen ar ll :=
  fun i hi => Or.inl (by rw [h i (by omega), Option.getD_some])

private theorem denseCompPrefix_zero {P : Prop} {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : DenseCompPrefix P F_cur cv 0 ar :=
  have hrefs : arenaClauseRefs ar 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
  ⟨dc_arenaClausesInv_zero, fun _ hr => by simp [hrefs] at hr,
    fun _ hr => by simp [hrefs] at hr, fun _ _ hr => by simp [hrefs] at hr⟩

private theorem bv32_clear_shrk_bits (hdr : BitVec 32) :
    ((hdr &&& ~~~0x00800000#32) &&& 0x00800000#32) = 0#32 ∧
    ((hdr &&& ~~~0x00800000#32) &&& 0x00080000#32) = (hdr &&& 0x00080000#32) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_assoc, show (~~~0x00800000#32 &&& 0x00800000#32 : BitVec 32) = 0#32 from rfl,
      BitVec.and_zero]
  · rw [BitVec.and_assoc,
      show (~~~0x00800000#32 &&& 0x00080000#32 : BitVec 32) = 0x00080000#32 from rfl]

private theorem denseCompPrefix_append {P : Prop} {F_cur : List (List Nat)} {cv dst sz : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : DenseCompPrefix P F_cur cv dst ar) (hsz3 : 3 ≤ sz)
    (hlen : dst ≤ ar.length) (hlen' : dst + 3 + sz ≤ ar'.length)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = sz)
    (hlits_lt : ∀ j < sz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((ar'.drop (dst + 3)).take sz).map BitVec.toNat)))
    (hnodup_new : ((((ar'.drop (dst + 3)).take sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hsrch_new : P → 2 ≤ (ar'[dst + 1]?.getD 0#32).toNat ∧
      (ar'[dst + 1]?.getD 0#32).toNat < sz) :
    DenseCompPrefix P F_cur cv (dst + 3 + sz) ar' := by
  have hnxt_hold := dc_arenaNextOff_extend hcmp.arena (alen2 := dst + 3 + sz) (by omega) hhold
  have hrefs := dc_arenaClauseRefs_append hcmp.arena hsz3 hhold hnoshrk hsz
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
  have hno_new : ∀ r ∈ arenaClauseRefs ar' (dst + 3 + sz),
      arenaClauseGarb ar' r = false ∧ (arenaHdr ar' r &&& 0x00800000#32) = 0#32 := by
    intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have h0 := hhold r (by have := (hcmp.arena.refs_wf r hr).1; omega)
      have ho := hcmp.no_shrk_garb r hr
      exact ⟨by unfold arenaClauseGarb arenaHdr; rw [h0]; exact ho.1,
        by unfold arenaHdr; rw [h0]; exact ho.2⟩
    · exact ⟨by unfold arenaClauseGarb arenaHdr; simp [hnogarb], hnoshrk⟩
  have hnew_lits_eq : arenaClauseLits ar' dst =
      ((ar'.drop (dst + 3)).take sz).map BitVec.toNat := by
    unfold arenaClauseLits; rw [show arenaClauseSize ar' dst = sz from hsz]
  have ha' : ArenaClausesInv F_cur cv (dst + 3 + sz) ar' := by
    refine ⟨Or.inr (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · have hwf := hcmp.arena.refs_wf r hr
        rw [hnxt_hold r hr, (hold_cl r hr).1]
        exact ⟨by omega, hwf.2.1, hwf.2.2.1, by omega,
          Or.inr (by rcases hwf.2.2.2.2 with he | h3 <;> omega)⟩
      · subst r
        have hnxt_d : arenaNextOff ar' (dst + 3 + sz) dst = dst + 3 + sz := by
          unfold arenaNextOff
          simp [show ¬ (dst + 3 > dst + 3 + sz) by omega, hsz, hnoshrk]
        rw [hnxt_d, show arenaClauseSize ar' dst = sz from hsz]
        exact ⟨by omega, hsz3, by omega, by omega, Or.inl rfl⟩
    · intro r hr hsh; exact absurd (hno_new r hr).2 hsh
    · intro r hr hng l hl; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2] at hl
        exact hcmp.arena.lits_lt r hr hng l hl
      · subst r
        rw [hnew_lits_eq] at hl
        have hbd : dst + 3 + arenaClauseSize ar' dst ≤ ar'.length := by
          rw [show arenaClauseSize ar' dst = sz from hsz]; exact hlen'
        rw [← hnew_lits_eq, arenaClauseLits_mem_iff hbd] at hl
        obtain ⟨j, hj, rfl⟩ := hl
        rw [show arenaClauseSize ar' dst = sz from hsz] at hj
        exact hlits_lt j hj
    · intro r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hcmp.arena.entails r hr hng
      · subst r; rw [hnew_lits_eq]; exact hent
  refine ⟨ha', hno_new, fun r hr _ => ?_, fun hP r hr hng => ?_⟩
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | heq
    · rw [(hold_cl r hr).2.2]; exact hcmp.nodup r hr (hcmp.no_shrk_garb r hr).1
    · subst r; rw [hnew_lits_eq]; exact hnodup_new
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | heq
    · have hwf := hcmp.arena.refs_wf r hr
      rw [hhold r (by omega)] at hng
      rw [hhold (r + 1) (by omega), hhold (r + 2) (by omega)]
      exact hcmp.srch hP r hr hng
    · subst r; rw [hsz]; exact hsrch_new hP

private theorem denseCompPrefix_copy_step {P : Prop} {F_cur : List (List Nat)}
    {cv dst src sz : Nat}
    {ar0 ar ar1 : List (BitVec 32)} {alen cap : Nat} {nhdr szw : BitVec 32}
    (ha0 : ArenaClausesInv F_cur cv alen ar0) (hnd0 : ArenaVarsNodup alen ar0)
    (hsrc_mem : src ∈ arenaClauseRefs ar0 alen) (hgarb0 : arenaClauseGarb ar0 src = false)
    (hsrch0 : P → Arena.arenaLargeSrchOk (arenaClauseRefs ar0 alen) ar0)
    (hcmp : DenseCompPrefix P F_cur cv dst ar) (hsz3 : 3 ≤ sz)
    (hsz_vs : sz = arenaClauseSize ar0 src)
    (hds : dst ≤ src) (hal : alen ≤ cap) (har_len : ar.length = cap) (har1_len : ar1.length = cap)
    (har0_len : ar0.length = cap)
    (hpre1 : ∀ i < dst, ar1[i]? = ar[i]?) (h01 : ar1[dst]? = some nhdr)
    (h11 : ar1[dst + 1]? = ar0[src + 1]?)
    (hshrk0 : (nhdr &&& 0x00800000#32) = 0#32) (hng0 : (nhdr &&& 0x00080000#32) = 0#32)
    (h21 : ar1[dst + 2]? = some szw) (hszw_eq : szw.toNat = sz)
    (hlits1 : ∀ j < sz, ar1[dst + 3 + j]? = ar0[src + 3 + j]?) :
    DenseCompPrefix P F_cur cv (dst + 3 + sz) ar1 := by
  have hwf0 := ha0.refs_wf src hsrc_mem
  have hsz_vs' : arenaClauseSize ar0 src = sz := hsz_vs.symm
  have hbd_dst : dst + 3 + sz ≤ ar1.length := by
    unfold arenaClauseSize at hwf0 hsz_vs'; omega
  have hleq : ((ar1.drop (dst + 3)).take sz).map BitVec.toNat = arenaClauseLits ar0 src := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop, arenaClauseLits]
      rw [← hsz_vs]; unfold arenaClauseSize at hwf0 hsz_vs'; omega
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, arenaClauseLits]
      have hj_sz : j < sz := by
        simp only [List.length_map, List.length_take, List.length_drop] at hj1
        exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      have hja := hlits1 j hj_sz
      have hjvs : src + 3 + j < ar0.length := by unfold arenaClauseSize at hwf0 hsz_vs'; omega
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hjvs] at hja
      exact congrArg BitVec.toNat (Option.some.inj hja)
  refine denseCompPrefix_append hcmp hsz3 (by omega) hbd_dst hpre1
    (by rw [h01, Option.getD_some]; exact hshrk0) (by rw [h01, Option.getD_some]; exact hng0)
    (by rw [h21, Option.getD_some]; exact hszw_eq) ?_
    (by rw [hleq]; exact ha0.entails src hsrc_mem hgarb0)
    (by rw [hleq]; exact hnd0 src hsrc_mem hgarb0)
    (fun hP => by rw [h11, hsz_vs]; exact hsrch0 hP src hsrc_mem hgarb0)
  intro j hj
  rw [hlits1 j hj]
  have h1 : ar0[src + 3 + j]?.getD 0#32 = ar0[src + 3 + j]'(by
      unfold arenaClauseSize at hwf0 hsz_vs'; omega) := by
    rw [List.getElem?_eq_getElem (by unfold arenaClauseSize at hwf0 hsz_vs'; omega),
      Option.getD_some]
  have hlmem : (ar0[src + 3 + j]?.getD 0#32).toNat ∈ arenaClauseLits ar0 src := by
    unfold arenaClauseLits; rw [List.mem_map]
    refine ⟨ar0[src + 3 + j]'(by unfold arenaClauseSize at hwf0 hsz_vs'; omega), ?_, ?_⟩
    · rw [List.mem_take_iff_getElem]
      refine ⟨j, ?_, ?_⟩
      · simp only [List.length_drop]; unfold arenaClauseSize at hwf0 hsz_vs'; omega
      · simp
    · simp [h1]
  exact ha0.lits_lt src hsrc_mem hgarb0 _ hlmem

private theorem dc_finish {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {dst fred ni nr : Nat} {ar llL : List (BitVec 32)}
    {mL : Mem 64} {Q : Tup Val [] → Mem 64 → Prop}
    (hac_b : h.arena_cap.toNat < 2 ^ 30) (hdst_le : dst ≤ h.arena_cap.toNat)
    (har_len : ar.length = h.arena_cap.toNat) (hllL_len : llL.length = 16)
    (hcmp : DenseCompPrefix
      (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
      F_cur h.cur_vars.toNat dst ar)
    (hfr_ok : FirstReducibleOk dst (BitVec.ofNat 64 fred) ar)
    (hdone : ∀ i < 16, llL[i]? = some 0xFFFFFFFF#32)
    (hmL : DenseMem hp h (BitVec.ofNat 64 dst) 0#64 (BitVec.ofNat 64 fred)
      (BitVec.ofNat 64 ni) (BitVec.ofNat 64 nr) ar llL R mL)
    (hQ : ∀ (alen' fred' ni' nr' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
      let h' := ((((h.set_arena_len alen').set_arena_garbage 0#64).set_first_reducible
        fred').set_num_irred ni').set_num_redundant nr'
      let vs' := (vs.set .arena ar').set .last_learned ll'
      alen'.toNat ≤ h.arena_cap.toNat → ArrLensOk h' collectDenseArrs vs' →
      ArenaClausesInv F_cur h.cur_vars.toNat alen'.toNat ar' →
      ArenaVarsNodup alen'.toNat ar' → LastLearnedWf alen'.toNat ar' ll' →
      FirstReducibleOk alen'.toNat fred' ar' →
      (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen'.toNat) ar') →
      (∀ r ∈ arenaClauseRefs ar' alen'.toNat,
        arenaClauseGarb ar' r = false ∧ (arenaHdr ar' r &&& 0x00800000#32) = 0#32) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectDenseArrs vs' ⋆ R) m' → Q () m') :
    Q () mL := by
  have hdst_b : dst < 2 ^ 64 := by omega
  have hal' : (BitVec.ofNat 64 dst).toNat = dst := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_b]
  have hlen' :
      ArrLensOk (((((h.set_arena_len (BitVec.ofNat 64 dst)).set_arena_garbage
      0#64).set_first_reducible (BitVec.ofNat 64 fred)).set_num_irred
      (BitVec.ofNat 64 ni)).set_num_redundant (BitVec.ofNat 64 nr))
      collectDenseArrs ((vs.set .arena ar).set .last_learned llL) := by
    intro a ha
    have hc : h.CfgEq
        (((((h.set_arena_len (BitVec.ofNat 64 dst)).set_arena_garbage
        0#64).set_first_reducible (BitVec.ofNat 64 fred)).set_num_irred
        (BitVec.ofNat 64 ni)).set_num_redundant (BitVec.ofNat 64 nr)) := rfl
    rw [expectedArrLen_congr_hdr hc]
    simp only [collectDenseArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact har_len
    · exact hllL_len
  have hmL' :
      (Eq ((((((h.set_arena_len (BitVec.ofNat 64 dst)).set_arena_garbage
      0#64).set_first_reducible (BitVec.ofNat 64 fred)).set_num_irred
      (BitVec.ofNat 64 ni)).set_num_redundant (BitVec.ofNat 64 nr)).At hp) ⋆
      ArrSet (((((h.set_arena_len (BitVec.ofNat 64 dst)).set_arena_garbage
        0#64).set_first_reducible (BitVec.ofNat 64 fred)).set_num_irred
        (BitVec.ofNat 64 ni)).set_num_redundant (BitVec.ofNat 64 nr))
        collectDenseArrs ((vs.set .arena ar).set .last_learned llL) ⋆ R) mL := by
    simp only [collectDenseArrs, ArrSet.cons, ArrSet.nil, arrset_simp]
    dsimp only [DenseMem, FullHdr.set_arena_len, FullHdr.set_arena_garbage,
      FullHdr.set_first_reducible, FullHdr.set_num_irred, FullHdr.set_num_redundant] at hmL ⊢
    rw [denseHdrBox_eq] at hmL; fperm hmL
  exact hQ (BitVec.ofNat 64 dst) (BitVec.ofNat 64 fred)
    (BitVec.ofNat 64 ni) (BitVec.ofNat 64 nr) ar llL mL
    (by rw [hal']; exact hdst_le) hlen'
    (by rw [hal']; exact hcmp.arena) (by rw [hal']; exact hcmp.nodup)
    (dc_lastLearnedWf_of_all_sentinel hdone)
    (by rw [hal']; exact hfr_ok)
    (fun hP => by rw [hal']; exact hcmp.srch hP)
    (by rw [hal']; exact hcmp.no_shrk_garb) hmL'

private c0_subexpr! dcLoopSub from kissat_dense_collect_body at [to_group, entry]
private c0_subexpr! dcCopySub from dcLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzF, to_call, callSkip,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, entry]

private theorem dc_copy_wp {Γ : Env} {Q : Post []} {X : XPost}
    {arPtr : BitVec 64} {alen acap src dst : Nat}
    {ar ar0 : List (BitVec 32)} {szw nhdr w1 : BitVec 32}
    {Rf : Mem 64 → Prop} {mL : Mem 64} {Jcp : Cont []}
    (hac_b : acap < 2 ^ 30) (hal : alen ≤ acap)
    (hds : dst ≤ src) (har_len : ar.length = acap)
    (hsz3 : 3 ≤ szw.toNat) (hsz_al : src + 3 + szw.toNat ≤ alen)
    (hw1 : w1 = ar[src + 1]'(by omega))
    (hszw : ar[src + 2]' (by omega) = szw)
    (hsuf : ∀ i, src ≤ i → i < alen → ar[i]? = ar0[i]?)
    (hmL : (array (t := i32) arPtr ar ⋆ Rf) mL)
    (hJcp : ∀ m1, (∃ ar1 : List (BitVec 32),
      ar1.length = acap ∧
      (∀ i < dst, ar1[i]? = ar[i]?) ∧
      (∀ i, dst + 3 + szw.toNat ≤ i → i < alen → ar1[i]? = ar[i]?) ∧
      ar1[dst]? = some nhdr ∧
      ar1[dst + 1]? = ar0[src + 1]? ∧
      ar1[dst + 2]? = some szw ∧
      (∀ j < szw.toNat, ar1[dst + 3 + j]? = ar0[src + 3 + j]?) ∧
      (array (t := i32) arPtr ar1 ⋆ Rf) m1) → Jcp () m1) :
    wp Γ Q X (dcCopySub arPtr (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)
      szw nhdr w1 (Jcp, ())) mL := by
  unfold dcCopySub
  let sz := szw.toNat
  have hsz_b : sz < 2 ^ 32 := szw.isLt
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hds_lt : dst < src := by first | omega | bv_alg
        refine wp_while_state1 (t := i32)
          (α := Nat × List (BitVec 32))
          (fun st => BitVec.ofNat 32 st.1) (fun st => sz - st.1)
          (fun (k, arK) mK =>
            k ≤ sz ∧ arK.length = acap ∧
            (∀ i < dst, arK[i]? = ar[i]?) ∧
            (∀ i, dst + 3 + k ≤ i → i < alen → arK[i]? = ar[i]?) ∧
            (∀ i, src + 3 + k ≤ i → i < alen → arK[i]? = ar0[i]?) ∧
            arK[dst]? = some nhdr ∧
            arK[dst + 1]? = ar0[src + 1]? ∧
            arK[dst + 2]? = some szw ∧
            (∀ j < k, arK[dst + 3 + j]? = ar0[src + 3 + j]?) ∧
            (array (t := i32) arPtr arK ⋆ Rf) mK)
          ?_ ?_
        · intro Jk hJk
          sym =>
            fsteps
            ftactic =>
              let arStart := ((ar.set dst nhdr).set (dst + 1) w1).set (dst + 2) szw
              refine hJk (0, arStart) _
                ⟨Nat.zero_le _, by simp [arStart, har_len], ?_, ?_, ?_, ?_, ?_, ?_,
                  fun _ hj => by omega, ?_⟩
              · intro i hi; dsimp only [arStart]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega)]
              · intro i hi1 hi2; dsimp only [arStart]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega)]
              · intro i hi1 hi2; dsimp only [arStart]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega)]
                exact hsuf i (by omega) hi2
              · dsimp only [arStart]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_self (by simp [har_len]; omega)]
              · dsimp only [arStart]
                rw [List.getElem?_set_ne (by omega),
                  List.getElem?_set_self (by simp [har_len]; omega), hw1,
                  ← List.getElem?_eq_getElem]
                exact hsuf (src + 1) (by omega) (by omega)
              · dsimp only [arStart]
                rw [List.getElem?_set_self (by simp [har_len]; omega)]
              · dsimp only [arStart]; rename_i hm_s; (iterate 3 fold_pk at hm_s)
                fperm hm_s
        · intro Jk ⟨k, arK⟩ mK
            ⟨hk_le, harK_len, hpreK, houtK, hsufK, h0K, h1K, h2K, hlitsK, hmK⟩ ihk
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk_lt : k < sz := by first | omega | bv_alg
                have hsrc_lt' : src + 3 + k < arK.length := by omega
                have hdst_lt' : dst + 3 + k < arK.length := by omega
                have hl_eq : arK[src + 3 + k]? = ar0[src + 3 + k]? :=
                  hsufK _ (by omega) (by omega)
                sym =>
                  fsteps
                  ftactic =>
                    rw [show BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) from
                      (BitVec.ofNat_add _ _).symm]
                    refine ihk (k + 1, arK.set (dst + 3 + k) (arK[src + 3 + k]'hsrc_lt')) _
                      (by omega) ⟨by omega, by simp [harK_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro i hi; rw [List.getElem?_set_ne (by omega)]; exact hpreK i hi
                    · intro i hi1 hi2
                      rw [List.getElem?_set_ne (by omega)]; exact houtK i (by omega) hi2
                    · intro i hi1 hi2
                      rw [List.getElem?_set_ne (by omega)]; exact hsufK i (by omega) hi2
                    · rw [List.getElem?_set_ne (by omega)]; exact h0K
                    · rw [List.getElem?_set_ne (by omega)]; exact h1K
                    · rw [List.getElem?_set_ne (by omega)]; exact h2K
                    · intro j hj
                      by_cases hjk : j = k
                      · subst hjk
                        rw [List.getElem?_set_self hdst_lt', List.getElem?_eq_getElem hsrc_lt'] at *
                        exact hl_eq
                      · rw [List.getElem?_set_ne (by omega)]; exact hlitsK j (by omega)
                    · rename_i hm_s; fold_pk at hm_s
                      simp only [Nat.add_right_comm _ k 3] at hm_s; fperm hm_s
            · ftactic =>
                have hk_ge : sz ≤ k := by first | omega | bv_alg
                have hksz : k = sz := by omega
                subst hksz
                sym =>
                  fsteps
                  ftactic =>
                    exact ⟨arK, harK_len, hpreK, houtK, h0K, h1K, h2K, hlitsK, hmK⟩
    · ftactic =>
        have hds_eq : dst = src := by first | omega | bv_alg
        sym =>
          fsteps
          ftactic =>
            exact ⟨ar.set dst nhdr, by simp [har_len],
              fun i hi => List.getElem?_set_ne (by omega),
              fun i hi1 hi2 => List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by omega),
              by rw [List.getElem?_set_ne (by omega), hds_eq]
                 exact hsuf _ (by omega) (by omega),
              by rw [List.getElem?_set_ne (by omega), hds_eq, ← hszw]
                 exact List.getElem?_eq_getElem (by omega),
              fun j hj => by
                rw [List.getElem?_set_ne (by omega), hds_eq]
                exact hsuf _ (by omega) (by omega),
              by rename_i hm_s; fold_pk at hm_s; fperm hm_s⟩

public theorem kissat_dense_collect_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ xs m Q X, denseCollectSpec xs m Q X →
      Func.wp Γ kissat_dense_collect_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vs, R, hmv, hac, hcv, hal, hlen, ha0, hnd0, hm0, hQ⟩
  change BitVec 64 at hp
  let P0 := Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  dsimp only [Func.wp, kissat_dense_collect_body]
  have har0_len : vs.arena.length = h.arena_cap.toNat :=
    hlen .arena (by decide)
  have hll0_len : vs.last_learned.length = 16 :=
    hlen .last_learned (by decide)
  have hac_b : h.arena_cap.toNat < 2 ^ 30 := by unfold dimacsBound at hac; omega
  have hmv_b : h.max_vars.toNat < 2 ^ 30 := by unfold dimacsBound at hmv; omega
  have hm0_d : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.last_learned vs.last_learned ⋆ R) m0 := by
    simp only [collectDenseArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hm0; fperm hm0
  clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64, i64, i64, i64, i64])
        (α := Nat × Nat × Nat × Nat × Nat × List (BitVec 32))
        (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1,
          BitVec.ofNat 64 st.2.2.1, BitVec.ofNat 64 st.2.2.2.1,
          BitVec.ofNat 64 st.2.2.2.2.1, ()))
        (fun (_src, dst, fred, ni, nr, ar) mE =>
          dst ≤ h.arena_cap.toNat ∧ ar.length = h.arena_cap.toNat ∧
          fred < 2 ^ 64 ∧ FirstReducibleOk dst (BitVec.ofNat 64 fred) ar ∧
          ni < 2 ^ 64 ∧ nr < 2 ^ 64 ∧
          DenseCompPrefix P0 F_cur h.cur_vars.toNat dst ar ∧
          (DcHdrBox hp h ⋆ array (t := i32) h.arena ar ⋆
            array (t := i32) h.last_learned vs.last_learned ⋆ R) mE) ?_ ?_
      · intro _ ⟨_src, dst, fred, ni, nr, ar⟩ mE
          ⟨hdst_le, har_len, _hfr_b, hfr_ok, _hni_b, _hnr_b, hcmp, hmE⟩
        rw [dcHdrBox_eq] at hmE
        dsimp only; rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
              (fun st => BitVec.ofNat 64 st.1) (fun st => 16 - st.1)
              (fun (li, llL) mL =>
                li ≤ 16 ∧ llL.length = 16 ∧ (∀ i < li, llL[i]? = some 0xFFFFFFFF#32) ∧
                DenseMem hp h (BitVec.ofNat 64 dst) 0#64 (BitVec.ofNat 64 fred)
                  (BitVec.ofNat 64 ni) (BitVec.ofNat 64 nr) ar llL R mL) ?_ ?_
            · intro Jll hJll
              sym =>
                fsteps
                ftactic =>
                  refine hJll (0, vs.last_learned) _
                    ⟨Nat.zero_le _, hll0_len, fun _ hi => by omega, ?_⟩
                  rename_i hm_s; rw [denseHdrBox_eq]
                  dsimp only [FullHdr.set_arena_len, FullHdr.set_arena_garbage,
                    FullHdr.set_first_reducible, FullHdr.set_num_irred,
                    FullHdr.set_num_redundant] at hm_s ⊢
                  fperm hm_s
            · intro Jll ⟨li, llL⟩ mL ⟨hli_le, hllL_len, hdone, hmL⟩ ihL
              dsimp only; rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hli_lt : li < 16 := by first | omega | bv_alg
                    sym =>
                      fsteps
                      ftactic =>
                        rw [show BitVec.ofNat 64 li + 1 = BitVec.ofNat 64 (li + 1) from
                          (BitVec.ofNat_add _ _).symm]
                        refine ihL (li + 1, llL.set li 0xFFFFFFFF#32) _ (by omega)
                          ⟨by omega, by simp [hllL_len], fun i hi => ?_, ?_⟩
                        · by_cases heq : i = li
                          · subst heq; exact List.getElem?_set_self (by omega)
                          · rw [List.getElem?_set_ne (by omega)]; exact hdone i (by omega)
                        · rename_i hm_s; fold_pk at hm_s; fperm hm_s
                · ftactic =>
                    have hli_eq : li = 16 := by first | omega | bv_alg
                    subst hli_eq
                    sym =>
                      fsteps
                      ftactic =>
                        exact dc_finish hac_b hdst_le har_len hllL_len hcmp hfr_ok hdone hmL hQ
      · intro Jexit hJexit
        refine wp_while_state (ts := [i64, i64, i64, i64, i64])
          (α := Nat × Nat × Nat × Nat × Nat × List (BitVec 32))
          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1,
            BitVec.ofNat 64 st.2.2.1, BitVec.ofNat 64 st.2.2.2.1,
            BitVec.ofNat 64 st.2.2.2.2.1, ()))
          (fun st => h.arena_len.toNat - st.1)
          (fun (src, dst, fred, ni, nr, ar) mL =>
            src ≤ h.arena_len.toNat ∧ dst ≤ src ∧
            (src = h.arena_len.toNat ∨ src ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
            ar.length = h.arena_cap.toNat ∧
            (∀ i, src ≤ i → i < h.arena_len.toNat → ar[i]? = vs.arena[i]?) ∧
            fred < 2 ^ 64 ∧ FirstReducibleOk dst (BitVec.ofNat 64 fred) ar ∧
            ni ≤ src ∧ nr ≤ src ∧
            DenseCompPrefix P0 F_cur h.cur_vars.toNat dst ar ∧
            (DcHdrBox hp h ⋆ array (t := i32) h.arena ar ⋆
              array (t := i32) h.last_learned vs.last_learned ⋆ R) mL) ?_ ?_
        · intro J0 hJ0
          rw [← dcHdrBox_eq] at hm0_d
          sym =>
            fsteps
            ftactic =>
              refine hJ0 (0, 0, 0xFFFFFFFF, 0, 0, vs.arena) m0
                ⟨Nat.zero_le _, Nat.zero_le _, ?_, har0_len, fun _ _ _ => rfl, by decide,
                  Or.inl rfl, Nat.zero_le _, Nat.zero_le _, denseCompPrefix_zero, hm0_d⟩
              rcases ha0.len_ok with h0 | h3
              · exact Or.inl h0.symm
              · exact Or.inr (arenaClauseRefs_zero_mem ha0 (by omega))
        · intro J0 ⟨src, dst, fred, ni, nr, ar⟩ mL
            ⟨hsrc_le, hds, hsrc_pos, har_len, hsuf, hfr_b, hfr_ok, hni_b, hnr_b, hcmp, hmL⟩ ih
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                exfalso
                have hsrc_lt : src < h.arena_len.toNat := by first | omega | bv_alg
                have hsrc_mem : src ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                  rcases hsrc_pos with rfl | hm; omega; exact hm
                have hwf0 := ha0.refs_wf src hsrc_mem
                have hgt : h.arena_len.toNat < src + 3 := by first | omega | bv_alg
                omega
            · ftactic =>
                have hsrc_lt : src < h.arena_len.toNat := by first | omega | bv_alg
                have hsrc_mem : src ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                  rcases hsrc_pos with rfl | hm; omega; exact hm
                have hwf0 := ha0.refs_wf src hsrc_mem
                have hsrc3 : src + 3 ≤ h.arena_len.toNat := hwf0.1
                have hdr_eq : ar[src]? = vs.arena[src]? := hsuf src (by omega) (by omega)
                have sz_eq : ar[src + 2]? = vs.arena[src + 2]? :=
                  hsuf (src + 2) (by omega) (by omega)
                have har_src : src < ar.length := by omega
                have har_src2 : src + 2 < ar.length := by omega
                have hnext_eq : arenaNextOff ar h.arena_len.toNat src =
                    arenaNextOff vs.arena h.arena_len.toNat src :=
                  arenaNextOff_congr_block hdr_eq sz_eq fun k hk1 hk2 =>
                    hsuf k (by unfold arenaClauseSize at hwf0; omega) (by omega)
                have hnext_pos := arenaClauseRefs_next_mem ha0 hsrc_mem
                have hmL_carve : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                    (array (t := i32) h.last_learned vs.last_learned ⋆ R)) mL := by
                  rw [← dcHdrBox_eq]; fperm hmL
                have hok_ar : ArenaOk h ar :=
                  { len_le := hal, cap := har_len, cap_lt := by omega }
                have htr : (BitVec.setWidth 32 (BitVec.ofNat 64 src), ()).fst =
                    BitVec.ofNat 32 src := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : src < 2 ^ 64)]
                rw [htr]
                refine LeanQbe.T.wp_call_of_spec _ _
                  (hNext (hp, BitVec.ofNat 32 src, ()) mL _ X
                    ⟨h, ar, array (t := i32) h.last_learned vs.last_learned ⋆ R, hok_ar,
                      hmL_carve, ?_⟩)
                · clear hmL_carve
                  dsimp only
                  have hsrc_to32 : (BitVec.ofNat 32 src).toNat = src :=
                    bv32_ofNat_toNat (by omega)
                  rw [hsrc_to32, hnext_eq]
                  let nsrc := arenaNextOff vs.arena h.arena_len.toNat src
                  have hnsrc_b : nsrc < 2 ^ 32 := by omega
                  have hnsrc_ext : BitVec.setWidth 64 (BitVec.ofNat 32 nsrc) =
                      BitVec.ofNat 64 nsrc := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnsrc_b,
                      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)]
                  have hnsrc_dec : h.arena_len.toNat - nsrc < h.arena_len.toNat - src := by
                    have := hwf0.2.2.1; unfold arenaClauseSize at this; omega
                  have hsz_nat : (ar[src + 2]?.getD 0#32).toNat =
                      arenaClauseSize vs.arena src := by
                    unfold arenaClauseSize; rw [sz_eq]
                  have hsz3 : 3 ≤ (ar[src + 2]?.getD 0#32).toNat := by
                    rw [hsz_nat]; exact hwf0.2.1
                  have hsz_lt_al : src + 3 + (ar[src + 2]?.getD 0#32).toNat ≤
                      h.arena_len.toNat := by
                    rw [hsz_nat]; have := hwf0.2.2.1; have := hwf0.2.2.2.1; omega
                  have hsz_b : (ar[src + 2]?.getD 0#32).toNat < 2 ^ 32 := by omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [hnsrc_ext]
                        have hle_nsrc : dst ≤ nsrc := by
                          have := hwf0.2.2.1; unfold arenaClauseSize at this; omega
                        refine ih (nsrc, dst, fred, ni, nr, ar) mL hnsrc_dec
                          ⟨hwf0.2.2.2.1, hle_nsrc, hnext_pos, har_len,
                            fun i hi1 hi2 => hsuf i (by omega) hi2,
                            hfr_b, hfr_ok, by omega, by omega, hcmp, hmL⟩
                    · ftactic =>
                        exfalso
                        have hsz2 : (ar[src + 2]'har_src2).toNat ≤ 1 := by first | omega | bv_alg
                        have h3' : 3 ≤ (ar[src + 2]'har_src2).toNat := by
                          simpa [List.getElem?_eq_getElem har_src2] using hsz3
                        omega
                    · ftactic =>
                        exfalso
                        have hgt : h.arena_len.toNat <
                            src + 3 + (ar[src + 2]'har_src2).toNat := by first | omega | bv_alg
                        have hle' : src + 3 + (ar[src + 2]'har_src2).toNat ≤
                            h.arena_len.toNat := by
                          simpa [List.getElem?_eq_getElem har_src2] using hsz_lt_al
                        omega
                    · ftactic =>
                        have hgarb_eq :
                            (ar[src]'har_src &&& 0x00080000#32) = 0#32 := by
                          first | assumption | bv_alg
                        have hgarb0 : arenaClauseGarb vs.arena src = false := by
                          unfold arenaClauseGarb arenaHdr
                          rw [← hdr_eq]
                          simpa [List.getElem?_eq_getElem har_src] using hgarb_eq
                        let hdr := ar[src]'har_src
                        let szw := ar[src + 2]'har_src2
                        let sz := szw.toNat
                        let nhdr := hdr &&& ~~~0x00800000#32
                        have hbits := bv32_clear_shrk_bits hdr
                        have hng_nh : (nhdr &&& 0x00080000#32) = 0#32 := by rw [hbits.2, hgarb_eq]
                        have hnsrc_ge_sz : src + 3 + sz ≤ nsrc := by
                          have h1 := hwf0.2.2.1
                          have h2 : sz = arenaClauseSize vs.arena src := by
                            simpa [sz, szw, List.getElem?_eq_getElem har_src2] using hsz_nat
                          omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join0 (fun m1 => ∃ ar1 : List (BitVec 32),
                              ar1.length = h.arena_cap.toNat ∧
                              (∀ i < dst, ar1[i]? = ar[i]?) ∧
                              (∀ i, dst + 3 + sz ≤ i → i < h.arena_len.toNat →
                                ar1[i]? = ar[i]?) ∧
                              ar1[dst]? = some nhdr ∧
                              ar1[dst + 1]? = vs.arena[src + 1]? ∧
                              ar1[dst + 2]? = some szw ∧
                              (∀ j < sz, ar1[dst + 3 + j]? = vs.arena[src + 3 + j]?) ∧
                              (DcHdrBox hp h ⋆ array (t := i32) h.arena ar1 ⋆
                                array (t := i32) h.last_learned vs.last_learned ⋆ R) m1) ?_ ?_
                            · intro _ m1 ⟨ar1, har1_len, hpre1, hout1, h01, h11, h21, hlits1, hm1⟩
                              rw [Blocks.get_here]; dsimp only
                              have hsz_eq_nat : sz = (ar[src + 2]?.getD 0#32).toNat := by
                                simp [sz, szw, List.getElem?_eq_getElem har_src2]
                              have hsz_vs : sz = arenaClauseSize vs.arena src :=
                                hsz_eq_nat.trans hsz_nat
                              have hcmp1 :
                                  DenseCompPrefix P0 F_cur h.cur_vars.toNat (dst + 3 + sz) ar1 :=
                                denseCompPrefix_copy_step ha0 hnd0 hsrc_mem hgarb0 id hcmp
                                  (hsz_eq_nat ▸ hsz3) hsz_vs hds hal har_len har1_len har0_len
                                  hpre1 h01 h11 hbits.1 hng_nh h21 rfl hlits1
                              have hrefs1 : arenaClauseRefs ar1 (dst + 3 + sz) =
                                  arenaClauseRefs ar dst ++ [dst] :=
                                dc_arenaClauseRefs_append hcmp.arena (hsz_eq_nat ▸ hsz3) hpre1
                                  (by rw [h01, Option.getD_some]; exact hbits.1)
                                  (by rw [h21, Option.getD_some])
                              have hfr_keep : FirstReducibleOk (dst + 3 + sz)
                                  (BitVec.ofNat 64 fred) ar1 :=
                                hfr_ok.imp id (fun hm => by
                                  rw [hrefs1]; exact List.mem_append_left _ hm)
                              refine wp_join_state (ts := [i64, i64, i64])
                                (α := Nat × Nat × Nat)
                                (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1,
                                  BitVec.ofNat 64 st.2.2, ()))
                                (fun (fred', ni', nr') m2 =>
                                  fred' < 2 ^ 64 ∧
                                  FirstReducibleOk (dst + 3 + sz) (BitVec.ofNat 64 fred') ar1 ∧
                                  ni' ≤ nsrc ∧ nr' ≤ nsrc ∧
                                  (DcHdrBox hp h ⋆ array (t := i32) h.arena ar1 ⋆
                                    array (t := i32) h.last_learned vs.last_learned ⋆ R) m2) ?_ ?_
                              · intro _ ⟨fred', ni', nr'⟩ m2 ⟨hfr', hfr_ok', hni', hnr', hm2⟩
                                dsimp only; rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps
                                  ftactic =>
                                    have hdst_nxt :
                                        BitVec.ofNat 64 dst + 3 + BitVec.setWidth 64 szw =
                                          BitVec.ofNat 64 (dst + 3 + sz) := by
                                      have hszw64 :
                                          BitVec.setWidth 64 szw = BitVec.ofNat 64 sz := by
                                        apply BitVec.eq_of_toNat_eq
                                        rw [BitVec.toNat_setWidth,
                                          Nat.mod_eq_of_lt (by have := szw.isLt; omega),
                                          BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by have := szw.isLt; omega)]
                                      rw [hszw64]
                                      change BitVec.ofNat 64 dst + BitVec.ofNat 64 3 +
                                          BitVec.ofNat 64 sz = BitVec.ofNat 64 (dst + 3 + sz)
                                      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
                                    rw [hnsrc_ext, hdst_nxt]
                                    exact ih (nsrc, dst + 3 + sz, fred', ni', nr', ar1) m2
                                      hnsrc_dec
                                      ⟨hwf0.2.2.2.1, by omega, hnext_pos, har1_len, fun i hi1 hi2 =>
                                        (hout1 i (by omega) hi2).trans (hsuf i (by omega) hi2),
                                        hfr', hfr_ok', hni', hnr', hcmp1, hm2⟩
                              · intro Jr hJr
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine wp_join_state (ts := [i64]) (α := Nat)
                                        (fun s => (BitVec.ofNat 64 s, ()))
                                        (fun fred' m2 =>
                                          fred' < 2 ^ 64 ∧
                                          FirstReducibleOk (dst + 3 + sz)
                                            (BitVec.ofNat 64 fred') ar1 ∧
                                          m2 = m1) ?_ ?_
                                      · intro _ fred' m2 ⟨hfr', hfr_ok', hm2_eq⟩
                                        subst m2
                                        dsimp only; rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            rw [show BitVec.ofNat 64 nr + 1 =
                                                BitVec.ofNat 64 (nr + 1) from
                                              (BitVec.ofNat_add _ _).symm]
                                            exact hJr (fred', ni, nr + 1) m1
                                              ⟨hfr', hfr_ok', by omega, by omega, hm1⟩
                                      · intro Jfr hJfr
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine ⟨by omega, Or.inr ?_, rfl⟩
                                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                                hrefs1]
                                              exact List.mem_append_right _
                                                (List.mem_singleton_self _)
                                          · ftactic => exact ⟨hfr_b, hfr_keep, rfl⟩
                                  · ftactic =>
                                      rw [show BitVec.ofNat 64 ni + 1 =
                                          BitVec.ofNat 64 (ni + 1) from
                                        (BitVec.ofNat_add _ _).symm]
                                      exact hJr (fred, ni + 1, nr) m1
                                        ⟨hfr_b, hfr_keep, by omega, by omega, hm1⟩
                            · intro Jcp hJcp
                              exact dc_copy_wp hac_b hal hds har_len
                                (by simpa [szw, List.getElem?_eq_getElem har_src2] using hsz3)
                                (by simpa [szw, List.getElem?_eq_getElem har_src2] using hsz_lt_al)
                                rfl rfl hsuf
                                (Rf := DcHdrBox hp h ⋆
                                  array (t := i32) h.last_learned vs.last_learned ⋆ R)
                                (by fperm hmL)
                                fun m1 ⟨ar1, h1, h2, h3, h4, h5, h6, h7, hm1⟩ =>
                                  hJcp m1 ⟨ar1, h1, h2, h3, h4, h5, h6, h7,
                                    by fperm hm1⟩
            · ftactic =>
                have hsrc_ge : h.arena_len.toNat ≤ src := by first | omega | bv_alg
                have hsrc_eq : src = h.arena_len.toNat := by omega
                subst hsrc_eq
                exact hJexit (h.arena_len.toNat, dst, fred, ni, nr, ar) mL
                  ⟨by omega, har_len, hfr_b, hfr_ok, by omega, by omega, hcmp, hmL⟩
