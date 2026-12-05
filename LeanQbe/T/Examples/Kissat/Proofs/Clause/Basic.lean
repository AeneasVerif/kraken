/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind

/-!
# Shared Pure, Arena, Watch & Trail Helpers for `Proofs.Clause` (`Proofs.Clause.Basic`)

Provides:
1. BitVec, literal-mask, and `arenaHdrWord` bitfield helpers.
2. `ArrSet` nodup and callee-carving lemmas for `newClauseArrs`, `addBinArrs`, `assignUnitArrs`.
3. `arenaNextOff` / `arenaScanRefs` / `ArenaClausesInv` / `ArenaVarsNodup` rollback & append lemmas.
4. `WatchSliceOk` / `WatchesInv` / `WatchBinExtendOk` binary and large watch-push / pop lemmas.
5. `ClauseTrailOk` and CNF entailment / refutation lemmas (`assignLvl0`, `set_inconsistent`,
   `CoreWitnessInv.toClauseTrailOk`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause

/-! ## 1. Pure BitVec, Literal & Flag Helpers -/

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 :=
  litVar_litNeg l

public theorem nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l :=
  litNeg_litNeg l

public theorem bv32_setWidth64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  grind

public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  grind

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  grind

public theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  grind

public theorem bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  grind

public theorem bv32_lshr_1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  grind

public theorem bv32_shr1_lt {lit : BitVec 32} {nv : Nat} (h : lit.toNat < 2 * nv) :
    (lit >>> 1#32).toNat < nv := by
  grind

public theorem bv64_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat :=
  bv64_shl1_bv_toNat h

public theorem bv8_sext32_sgt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((0#32 : BitVec 32).slt (b.signExtend 32) = true) ↔ b = 1#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_slt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = true) ↔ b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_dom_zero_of_not_pos_neg {b : BitVec 8}
    (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (h1 : ¬ (0#32 : BitVec 32).slt (b.signExtend 32) = true)
    (h2 : ¬ (b.signExtend 32).slt 0#32 = true) : b = 0#8 := by
  rcases hb with rfl | rfl | rfl <;> grind

public theorem bv32_lit_lo31_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  grind

public theorem bv32_tag_bin_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31 - 1) :
    let w := (l &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
      (w &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  intro w
  have hl' : l.toNat < 2 ^ 31 := by omega
  have hlo : (w &&& 0x7FFFFFFF#32) = l := by dsimp only [w]; c0_bv_bit_grind
  have hhi : (w &&& 0x80000000#32) = 0x80000000#32 := by dsimp only [w]; c0_bv_bit_grind
  refine ⟨fun he => ?_, by rw [hhi]; decide, by rw [hlo]⟩
  have := congrArg (· &&& 0x7FFFFFFF#32) he; rw [hlo] at this; grind

public theorem arenaHdrWord_bits (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00800000#32) = 0#32 ∧
    (arenaHdrWord glue red &&& 0x00080000#32) = 0#32 := by
  unfold arenaHdrWord
  have hle : (if glue > 0x7FFFF#32 then 0x7FFFF#32 else glue).toNat ≤ 0x7FFFF := by grind
  cases red <;> exact ⟨by c0_bv_bit_grind, by c0_bv_bit_grind⟩

/-! ## 2. Footprint Tag Lists, `ArrSet` Carving & `ArrLensOk` Helpers -/

@[expose] public def watchSortArrs : List ArrayFieldTag := [.watch_vec, .watch_stk, .wsort]
@[expose] public def popWatchArrs : List ArrayFieldTag := [.watch_vec, .watch_stk]
@[expose] public def hasBinArrs : List ArrayFieldTag := [.watch_vec, .watch_stk]
@[expose] public def markLitArrs : List ArrayFieldTag := [.flags, .glue_used]
@[expose] public def assignLvlArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]
@[expose] public def backtrackArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]

public theorem newClauseArrs_nodup : newClauseArrs.Nodup := by decide
public theorem addBinArrs_nodup : addBinArrs.Nodup := by decide
public theorem addBinRawArrs_nodup : addBinRawArrs.Nodup := by decide
public theorem assignUnitArrs_nodup : assignUnitArrs.Nodup := by decide
public theorem watchSortArrs_nodup : watchSortArrs.Nodup := by decide
public theorem popWatchArrs_nodup : popWatchArrs.Nodup := by decide
public theorem hasBinArrs_nodup : hasBinArrs.Nodup := by decide
public theorem markLitArrs_nodup : markLitArrs.Nodup := by decide
public theorem assignLvlArrs_nodup : assignLvlArrs.Nodup := by decide
public theorem backtrackArrs_nodup : backtrackArrs.Nodup := by decide

public theorem watchSortArrs_sub_newClause : watchSortArrs ⊆ newClauseArrs := by decide
public theorem popWatchArrs_sub_newClause : popWatchArrs ⊆ newClauseArrs := by decide
public theorem markLitArrs_sub_newClause : markLitArrs ⊆ newClauseArrs := by decide
public theorem watchSortArrs_sub_addBin : watchSortArrs ⊆ addBinArrs := by decide
public theorem hasBinArrs_sub_addBin : hasBinArrs ⊆ addBinArrs := by decide
public theorem markLitArrs_sub_addBin : markLitArrs ⊆ addBinArrs := by decide
public theorem assignLvlArrs_sub_addBin : assignLvlArrs ⊆ addBinArrs := by decide
public theorem watchSortArrs_sub_addBinRaw : watchSortArrs ⊆ addBinRawArrs := by decide
public theorem markLitArrs_sub_addBinRaw : markLitArrs ⊆ addBinRawArrs := by decide
public theorem assignLvlArrs_sub_assignUnit : assignLvlArrs ⊆ assignUnitArrs := by decide
public theorem backtrackArrs_sub_assignUnit : backtrackArrs ⊆ assignUnitArrs := by decide

public theorem arrSet_carve_newClause_alloc (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .tmp_lits, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.arena]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.arena]) =
      [.flags, .watch_vec, .watch_stk, .wsort, .tmp_lits, .glue_used] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_newClause_flags (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.watch_vec, .arena, .watch_stk, .wsort, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.flags, .tmp_lits]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.flags, .tmp_lits]) =
      [.watch_vec, .arena, .watch_stk, .wsort, .glue_used] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_newClause_copy (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.arena, .tmp_lits]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.arena, .tmp_lits]) =
      [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_newClause_mark (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.flags, .glue_used, .tmp_lits]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.flags, .glue_used, .tmp_lits]) =
      [.watch_vec, .arena, .watch_stk, .wsort] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_addBin_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := addBinArrs) (vs := vs) [.values]
    (by decide) addBinArrs_nodup (by decide)
  have hf : addBinArrs.filter (· ∉ [.values]) =
      [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
        .phases, .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by
    decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_addBin_mark (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
        ArrSet h [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := addBinArrs) (vs := vs) [.flags, .glue_used]
    (by decide) addBinArrs_nodup (by decide)
  have hf : addBinArrs.filter (· ∉ [.flags, .glue_used]) =
      [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
        .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by
    decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_addBin_flags (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        ArrSet h [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := addBinArrs) (vs := vs) [.flags]
    (by decide) addBinArrs_nodup (by decide)
  have hf : addBinArrs.filter (· ∉ [.flags]) =
      [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
        .phases, .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by
    decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_assignUnit_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h assignUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .frame_trail,
          .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
          .q_prev, .q_next] vs) := by
  have h1 := ArrSet.carve (h := h) (as := assignUnitArrs) (vs := vs) [.values]
    (by decide) assignUnitArrs_nodup (by decide)
  have hf : assignUnitArrs.filter (· ∉ [.values]) =
      [.flags, .level, .reason, .trail, .trail_pos, .frame_trail,
        .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
        .q_prev, .q_next] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

/-! ## 3. Arena Prefix, Rollback & Append Preservation (`Spec.Dense.Base`) -/

public theorem arenaSkipShrk_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, p ≤ alen → p ≤ arenaSkipShrk ar alen p fuel ∧
      arenaSkipShrk ar alen p fuel ≤ alen
  | _, 0, h => by simp [arenaSkipShrk, h]
  | p, fuel + 1, h => by
    unfold arenaSkipShrk; split
    · rename_i hlt; split
      · have ih := arenaSkipShrk_bounds (ar := ar) (alen := alen) (p := p + 1) (fuel := fuel)
          (by omega)
        omega
      · omega
    · omega

public theorem arenaSkipShrk_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat},
      (∀ k, p ≤ k → k < arenaSkipShrk ar1 alen p fuel → ar2[k]? = ar1[k]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel
  | _, 0, _ => rfl
  | p, fuel + 1, h => by
    unfold arenaSkipShrk; split
    · rename_i hpa
      have hp_lt : p < arenaSkipShrk ar1 alen p (fuel + 1) := by
        unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]; split
        · have hb := arenaSkipShrk_bounds (ar := ar1) (alen := alen) (p := p + 1) (fuel := fuel)
            (by omega)
          omega
        · omega
      rw [h p (Nat.le_refl _) hp_lt]; split
      · rename_i hne
        refine arenaSkipShrk_congr fun k hk1 hk2 => h k (by omega) ?_
        unfold arenaSkipShrk; simp only [hpa, hne, ↓reduceIte, ne_eq, not_false_eq_true]; exact hk2
      · rfl
    · rfl

public theorem arenaSkipShrk_eq_of_sentinel
    {ar1 ar2 : List (BitVec 32)} {alen alen' t fuel fuel' p : Nat}
    (ht2 : t < alen) (hal : alen ≤ alen') (hsent : ar1[t]? = some 0xFFFFFFFF#32)
    (hhold : ∀ i < alen, ar2[i]? = ar1[i]?) (hp : p ≤ t)
    (hf1 : t - p + 1 ≤ fuel) (hf2 : t - p + 1 ≤ fuel') :
    arenaSkipShrk ar2 alen' p fuel' = arenaSkipShrk ar1 alen p fuel := by
  induction fuel' generalizing fuel p with
  | zero => omega
  | succ f' ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hpa : p < alen := by omega
      have hpa' : p < alen' := by omega
      unfold arenaSkipShrk; simp only [hpa, hpa', ↓reduceIte, hhold p hpa]
      split
      · rename_i hne
        have hp_ne : p ≠ t := by rintro rfl; simp [hsent] at hne
        exact ih (by omega) (by omega) (by omega)
      · rfl

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (hle : cref + 3 ≤ alen) :
    cref < arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  unfold arenaNextOff
  have hnot : ¬ (cref + 3 > alen) := by omega
  simp only [hnot, ↓reduceIte]; split
  · exact ⟨by omega, by omega⟩
  · split
    · have hb := arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
        (fuel := alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)) (by omega)
      omega
    · exact ⟨by omega, by omega⟩

public theorem arenaScanRefs_mem_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, r ∈ arenaScanRefs ar alen pos fuel → pos ≤ r ∧ r + 3 ≤ alen
  | 0, _, _, h => by simp [arenaScanRefs] at h
  | fuel + 1, pos, r, h => by
    unfold arenaScanRefs at h; split at h
    · rename_i hle; simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨Nat.le_refl _, hle⟩
      · have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
        have ih := arenaScanRefs_mem_bounds hrest; omega
    · simp at h

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat},
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | 0, _, _ => rfl
  | fuel + 1, pos, h => by
    unfold arenaScanRefs; split
    · rename_i hle
      have heq := h pos (by simp [arenaScanRefs, hle])
      rw [heq, arenaScanRefs_congr (ar1 := ar1) (ar2 := ar2) (alen := alen) (fuel := fuel)
        (pos := arenaNextOff ar1 alen pos) fun r hr => h r (by simp [arenaScanRefs, hle, hr])]
    · rfl

private theorem arenaScanRefs_last {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat}, pos ≤ alen → pos + 3 ≤ alen →
      (∀ r ∈ arenaScanRefs ar alen pos fuel,
        arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r + 3 ≤ alen) →
      alen - pos ≤ fuel →
      ∃ r ∈ arenaScanRefs ar alen pos fuel, arenaNextOff ar alen r = alen
  | 0, _, _, h3, _, hf => by omega
  | fuel + 1, pos, hle, h3, hchain, hf => by
    unfold arenaScanRefs; simp only [h3, ↓reduceIte]
    have hp := hchain pos (by simp [arenaScanRefs, h3])
    rcases hp with hpe | hp3
    · exact ⟨pos, List.mem_cons_self, hpe⟩
    · have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) h3
      obtain ⟨r, hr, hre⟩ := arenaScanRefs_last (fuel := fuel) (pos := arenaNextOff ar alen pos)
        (by omega) hp3
        (fun r' hr' => hchain r' (by unfold arenaScanRefs; simp [h3, hr'])) (by omega)
      exact ⟨r, List.mem_cons_of_mem _ hr, hre⟩

public theorem arenaClausesInv_next_extend {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ al')
    (hhold : ∀ i < al, ar'[i]? = ar[i]?) :
    ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al' r = arenaNextOff ar al r := by
  intro r hr
  have hwf := ha.refs_wf r hr
  have hbd : r + 3 + arenaClauseSize ar r ≤ al := by omega
  have ha0 := hhold r (by omega); have ha2 := hhold (r + 2) (by omega)
  have h1 : ¬ (r + 3 > al) := by omega
  have h1' : ¬ (r + 3 > al') := by omega
  have h2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > al) := by
    unfold arenaClauseSize at hbd; omega
  have h2' : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > al') := by omega
  unfold arenaNextOff; simp only [h1, h1', ↓reduceIte, ha0, ha2, h2, h2']
  by_cases hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
  · simp [hshrk]
  · simp only [hshrk, ne_eq, not_false_eq_true, ↓reduceIte]
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshrk
    unfold arenaClauseSize at ht1
    exact arenaSkipShrk_eq_of_sentinel ht2 hal hsent hhold ht1 (by omega) (by omega)

public theorem arenaClauseLits_eq_of_hold {ar1 ar2 : List (BitVec 32)} {r : Nat}
    (hb1 : r + 3 + arenaClauseSize ar1 r ≤ ar1.length)
    (hb2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length)
    (hsz : arenaClauseSize ar2 r = arenaClauseSize ar1 r)
    (hhold : ∀ q < arenaClauseSize ar1 r, ar2[r + 3 + q]? = ar1[r + 3 + q]?) :
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  unfold arenaClauseLits; rw [hsz]; congr 1
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro q hq1 _
    have hq : q < arenaClauseSize ar1 r := by simp [List.length_take] at hq1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have heq := hhold q hq
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
    exact Option.some.inj heq

public theorem arenaClausesInv_rollback {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hal : al ≤ ar.length) (hal' : al ≤ ar'.length)
    (hhold : ∀ i < al, ar'[i]? = ar[i]?) :
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    (∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) ∧
    ArenaClausesInv F_cur cv al ar' ∧ (ArenaVarsNodup al ar → ArenaVarsNodup al ar') := by
  have hnxt := arenaClausesInv_next_extend ha (Nat.le_refl al) hhold
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al := arenaScanRefs_congr hnxt
  have hsz : ∀ r ∈ arenaClauseRefs ar al, arenaClauseSize ar' r = arenaClauseSize ar r :=
    fun r hr => by
    have := (ha.refs_wf r hr).1
    unfold arenaClauseSize; rw [hhold (r + 2) (by omega)]
  have hgarb : ∀ r ∈ arenaClauseRefs ar al, arenaClauseGarb ar' r = arenaClauseGarb ar r :=
    fun r hr => by
    have := (ha.refs_wf r hr).1
    unfold arenaClauseGarb arenaHdr; rw [hhold r (by omega)]
  have hlits : ∀ r ∈ arenaClauseRefs ar al, arenaClauseLits ar' r = arenaClauseLits ar r :=
    fun r hr => by
    have hwf := ha.refs_wf r hr
    exact arenaClauseLits_eq_of_hold (by omega) (by rw [hsz r hr]; omega) (hsz r hr)
      fun j hj => hhold (r + 3 + j) (by omega)
  refine ⟨hrefs, fun r hr => ⟨hgarb r hr, hlits r hr⟩, ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr; rw [hrefs] at hr; rw [hnxt r hr, hsz r hr]; exact ha.refs_wf r hr
  · intro r hr hsh; rw [hrefs] at hr
    have hwf := ha.refs_wf r hr
    have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
      unfold arenaHdr at hsh ⊢; rwa [hhold r (by omega)] at hsh
    obtain ⟨t, ht1, ht2, hts⟩ := ha.shrk_term r hr hsh0
    exact ⟨t, by rw [hsz r hr]; exact ht1, ht2, by rw [hhold t ht2]; exact hts⟩
  · intro r hr hng l hl; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr] at hl
    exact ha.lits_lt r hr hng l hl
  · intro r hr hng; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr]
    exact ha.entails r hr hng
  · intro hnd r hr hng; rw [hrefs] at hr
    rw [hgarb r hr] at hng; rw [hlits r hr]; exact hnd r hr hng

private theorem arenaScanRefs_append_one {ar : List (BitVec 32)} {alen sz : Nat}
    (hsz : 3 ≤ sz) (hhdr : (ar[alen]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz_eq : (ar[alen + 2]?.getD 0#32).toNat = sz) :
    ∀ fuel, 2 ≤ fuel → arenaScanRefs ar (alen + 3 + sz) alen fuel = [alen]
  | fuel + 1, hf => by
    have hp : alen + 3 ≤ alen + 3 + sz := by omega
    have hnxt : arenaNextOff ar (alen + 3 + sz) alen = alen + 3 + sz := by
      unfold arenaNextOff; simp [hsz_eq, hhdr]
    cases fuel with
    | zero => omega
    | succ f' =>
      have hp2 : ¬ (alen + 3 + sz + 3 ≤ alen + 3 + sz) := by omega
      simp [arenaScanRefs, hp, hnxt, hp2]

private theorem arenaScanRefs_append {ar1 ar2 : List (BitVec 32)} {alen sz : Nat}
    (hsz : 3 ≤ sz) (hhdr2 : (ar2[alen]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz2 : (ar2[alen + 2]?.getD 0#32).toNat = sz)
    (hchain : ∀ pos, pos ∈ arenaScanRefs ar1 alen 0 alen →
      arenaNextOff ar1 alen pos = alen ∨ arenaNextOff ar1 alen pos + 3 ≤ alen)
    (hlast : alen = 0 ∨ ∃ r ∈ arenaScanRefs ar1 alen 0 alen, arenaNextOff ar1 alen r = alen)
    (hhold : ∀ r ∈ arenaScanRefs ar1 alen 0 alen,
      arenaNextOff ar2 (alen + 3 + sz) r = arenaNextOff ar1 alen r) :
    arenaScanRefs ar2 (alen + 3 + sz) 0 (alen + 3 + sz) =
      arenaScanRefs ar1 alen 0 alen ++ [alen] := by
  have go : ∀ (fuel pos : Nat), alen - pos ≤ fuel →
      (pos = alen ∨ (pos + 3 ≤ alen ∧
        (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
          arenaNextOff ar1 alen r = alen ∨ arenaNextOff ar1 alen r + 3 ≤ alen))) →
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 (alen + 3 + sz) r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 (alen + 3 + sz) pos (fuel + 3 + sz) =
        arenaScanRefs ar1 alen pos fuel ++ [alen] := by
    intro fuel; induction fuel with
    | zero =>
      intro pos _ hpos _
      rcases hpos with rfl | ⟨_, _⟩
      · simp [arenaScanRefs]
        exact arenaScanRefs_append_one hsz hhdr2 hsz2 (3 + sz) (by omega)
      · omega
    | succ f ih =>
      intro pos hfl hpos hsub
      rcases hpos with rfl | ⟨hle, hstep_ok⟩
      · have h1 : ¬ (pos + 3 ≤ pos) := by omega
        rw [arenaScanRefs]; simp only [h1, ↓reduceIte, List.nil_append]
        exact arenaScanRefs_append_one hsz hhdr2 hsz2 (f + 1 + 3 + sz) (by omega)
      · have hp2 : pos + 3 ≤ alen + 3 + sz := by omega
        have hnxt := hsub pos (by simp [arenaScanRefs, hle])
        have hb := arenaNextOff_bounds (ar := ar1) (alen := alen) (cref := pos) hle
        have hstep : f + 1 + 3 + sz = (f + 3 + sz) + 1 := by omega
        rw [hstep]; unfold arenaScanRefs
        simp only [hle, hp2, ↓reduceIte, hnxt, List.cons_append]; congr 1
        have hok := hstep_ok pos (by simp [arenaScanRefs, hle])
        refine ih (arenaNextOff ar1 alen pos) (by omega) ?_ ?_
        · rcases hok with hn | hn3
          · exact Or.inl hn
          · exact Or.inr ⟨hn3, fun r hr => hstep_ok r (by simp [arenaScanRefs, hle, hr])⟩
        · intro r hr; exact hsub r (by simp [arenaScanRefs, hle, hr])
  rcases hlast with rfl | ⟨r, hr, _⟩
  · exact go 0 0 (by omega) (Or.inl rfl) (fun _ h => by simp [arenaScanRefs] at h)
  · have ha3 : 3 ≤ alen := by have := arenaScanRefs_mem_bounds hr; omega
    simpa [Nat.add_assoc] using go alen 0 (by omega) (Or.inr ⟨ha3, hchain⟩) hhold

public theorem arenaClausesInv_append {F_cur : List (List Nat)} {cv al len : Nat}
    {ar ar' tmp : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar)
    (hal_le : al ≤ ar.length) (hge3 : 3 ≤ len) (hal'_le : al + 3 + len ≤ ar'.length)
    (htmp_le : len ≤ tmp.length)
    (hlits_lt : ∀ l ∈ (tmp.take len).map BitVec.toNat, l < 2 * cv)
    (hnodup : ((tmp.take len).map fun x => x.toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take len).map BitVec.toNat)))
    (hhold : ∀ i < al, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[al]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[al]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[al + 2]?.getD 0#32).toNat = len)
    (hlits_eq : ∀ i < len, ar'[al + 3 + i]? = tmp[i]?) :
    let al' := al + 3 + len
    arenaClauseRefs ar' al' = arenaClauseRefs ar al ++ [al] ∧
    (∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) ∧
    arenaClauseGarb ar' al = false ∧
    arenaClauseLits ar' al = (tmp.take len).map BitVec.toNat ∧
    ArenaClausesInv F_cur cv al' ar' ∧ (ArenaVarsNodup al ar → ArenaVarsNodup al' ar') := by
  intro al'
  have hlast : al = 0 ∨ ∃ r ∈ arenaClauseRefs ar al, arenaNextOff ar al r = al := by
    rcases ha.len_ok with hz | h3
    · exact Or.inl hz
    · exact Or.inr (arenaScanRefs_last (fuel := al) (pos := 0) (Nat.zero_le _) h3
        (fun r hr => (ha.refs_wf r hr).2.2.2.2) (by omega))
  have hnxt_hold := arenaClausesInv_next_extend ha (by omega : al ≤ al') hhold
  have hrefs : arenaClauseRefs ar' al' = arenaClauseRefs ar al ++ [al] :=
    arenaScanRefs_append hge3 hnoshrk hsz (fun r hr => (ha.refs_wf r hr).2.2.2.2) hlast hnxt_hold
  have hsz_old : ∀ r ∈ arenaClauseRefs ar al, arenaClauseSize ar' r = arenaClauseSize ar r :=
    fun r hr => by
      have := (ha.refs_wf r hr).1; unfold arenaClauseSize; rw [hhold (r + 2) (by omega)]
  have hgarb_old : ∀ r ∈ arenaClauseRefs ar al, arenaClauseGarb ar' r = arenaClauseGarb ar r :=
    fun r hr => by
      have := (ha.refs_wf r hr).1; unfold arenaClauseGarb arenaHdr; rw [hhold r (by omega)]
  have hlits_old : ∀ r ∈ arenaClauseRefs ar al, arenaClauseLits ar' r = arenaClauseLits ar r :=
    fun r hr => by
      have hwf := ha.refs_wf r hr
      exact arenaClauseLits_eq_of_hold (by omega) (by rw [hsz_old r hr]; omega) (hsz_old r hr)
        fun j hj => hhold (r + 3 + j) (by omega)
  have hnew_garb : arenaClauseGarb ar' al = false := by
    unfold arenaClauseGarb arenaHdr; simp [hnogarb]
  have hnew_lits : arenaClauseLits ar' al = (tmp.take len).map BitVec.toNat := by
    unfold arenaClauseLits arenaClauseSize; rw [hsz]; congr 1
    apply List.ext_getElem
    · simp [htmp_le, List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      have hi : i < len := by simp [List.length_take] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop]
      have heq := hlits_eq i hi
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
      exact Option.some.inj heq
  have ha' : ArenaClausesInv F_cur cv al' ar' := by
    refine ⟨Or.inr (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · have hwf := ha.refs_wf r hr
        rw [hnxt_hold r hr, hsz_old r hr]
        refine ⟨by omega, hwf.2.1, hwf.2.2.1, by omega, ?_⟩
        rcases hwf.2.2.2.2 with h1 | h1 <;> exact Or.inr (by omega)
      · rw [heq]
        have hnxt_new : arenaNextOff ar' al' al = al' := by
          unfold arenaNextOff; simp [hsz, hnoshrk, al']
        have hsz_new : arenaClauseSize ar' al = len := hsz
        rw [hnxt_new, hsz_new]
        exact ⟨by omega, hge3, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩
    · intro r hr hsh; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · have hwf := ha.refs_wf r hr
        have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [hhold r (by omega)] at hsh
        obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
        exact ⟨t, by rw [hsz_old r hr]; exact ht1, by omega, by rw [hhold t ht2]; exact hsent⟩
      · rw [heq] at hsh; exact absurd hnoshrk (by simpa [arenaHdr] using hsh)
    · intro r hr hng l hl; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · rw [hgarb_old r hr] at hng; rw [hlits_old r hr] at hl; exact ha.lits_lt r hr hng l hl
      · rw [heq] at hl; rw [hnew_lits] at hl; exact hlits_lt l hl
    · intro r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · rw [hgarb_old r hr] at hng; rw [hlits_old r hr]; exact ha.entails r hr hng
      · rw [heq]; rw [hnew_lits]; exact hent
  have hnd' : ArenaVarsNodup al ar → ArenaVarsNodup al' ar' := by
    intro hnd r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | heq
    · rw [hgarb_old r hr] at hng; rw [hlits_old r hr]; exact hnd r hr hng
    · rw [heq]; rw [hnew_lits, List.map_map]; exact hnodup
  exact ⟨hrefs, fun r hr => ⟨hgarb_old r hr, hlits_old r hr⟩, hnew_garb, hnew_lits, ha', hnd'⟩

/-! ## 4. Watch-Slice, Push/Pop & `WatchBinExtendOk` Helpers -/

public theorem watchSliceOk_relocate_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit : Nat}
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al') :
    ∀ {p p' rem : Nat},
      (∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?) →
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      WatchSliceOk F_cur cv al' ar' wstk' lit p' rem
  | _, _, 0, _, .empty => .empty
  | p, p', rem + 1, hsame, .bin (w0 := w0) hw0 hhi hne hlt hent hrest => by
    have h0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at h0
    exact .bin (h0.trans hw0) hhi hne hlt hent
      (watchSliceOk_relocate_refs hrefs (p := p + 1) (p' := p' + 1)
        (fun idx hi => by grind) hrest)
  | p, p', rem + 2, hsame, .large (w0 := w0) (cref := cref) hw0 hw1 hlo hlt href hrest => by
    have h0 := hsame 0 (by omega); have h1 := hsame 1 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    exact .large (h0.trans hw0) (h1.trans hw1) hlo hlt (hrefs _ href)
      (watchSliceOk_relocate_refs hrefs (p := p + 2) (p' := p' + 2)
        (fun idx hi => by have := hsame (idx + 2) (by omega); grind) hrest)

public theorem watchSliceOk_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hsame : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0)
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceOk F_cur cv al ar wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hhi hne hlt hent .empty
  | @bin p rem w hp1 hfh hnh hlh heh _ ih =>
    have hs0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at hs0
    refine .bin (hs0.trans hp1) hfh hnh hlh heh (ih (p' := p' + 1) (fun _ _ => by grind) (by grind))
  | @large p rem w cr hp1 hp2 hfl hlh hcr _ ih =>
    have hs0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at hs0
    have hs1 := hsame 1 (by omega)
    refine .large (hs0.trans hp1) (hs1.trans hp2) hfl hlh hcr
      (ih (p' := p' + 2) (fun idx _ => by have := hsame (idx + 2) (by omega); grind) (by grind))

public theorem watchSliceOk_append_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hsame : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hw1 : wstk'[p' + rem + 1]? = some cref)
    (hlo : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchSliceOk F_cur cv al ar wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty =>
    exact .large (by simpa using hw0) (by simpa [Nat.add_assoc] using hw1) hlo hlt href .empty
  | @bin p rem w hp1 hfh hnh hlh heh _ ih =>
    have hs0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at hs0
    refine .bin (hs0.trans hp1) hfh hnh hlh heh
      (ih (p' := p' + 1) (fun _ _ => by grind) (by grind) (by grind))
  | @large p rem w cr hp1 hp2 hfl hlh hcr _ ih =>
    have hs0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at hs0
    have hs1 := hsame 1 (by omega)
    refine .large (hs0.trans hp1) (hs1.trans hp2) hfl hlh hcr
      (ih (p' := p' + 2)
        (fun idx _ => by have := hsame (idx + 2) (by omega); grind) (by grind) (by grind))

public theorem watchesInv_of_same_slices {F_cur : List (List Nat)} {cv al al' wl wl' : Nat}
    {ar ar' wvec wstk wvec' wstk' : List (BitVec 32)}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hsame : ∀ l < 2 * cv,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) :
    WatchesInv F_cur cv al' wl' ar' wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  obtain ⟨hsz, hsl⟩ := hsame l hl
  rw [hsz]
  exact watchSliceOk_relocate_refs hrefs hsl (hw.slices l hl)

public theorem watchesInv_of_push_bin {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hother : ∀ l < 2 * cv, l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 1)
    (hsame : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchesInv F_cur cv al wl' ar wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  by_cases hll : l = lit
  · subst hll; rw [hsz]
    exact watchSliceOk_append_bin hsame (hw.slices l hl) hw0 hhi hne hlt hent
  · obtain ⟨hszl, hsl⟩ := hother l hl hll
    rw [hszl]
    exact watchSliceOk_relocate_refs (fun _ hr => hr) hsl (hw.slices l hl)

public theorem watchesInv_of_push_large {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 cref : BitVec 32}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hother : ∀ l < 2 * cv, l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 2)
    (hsame : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hw1 : wstk'[watchOff wvec' lit + watchSize wvec lit + 1]? = some cref)
    (hlo : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchesInv F_cur cv al wl' ar wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  by_cases hll : l = lit
  · subst hll; rw [hsz]
    exact watchSliceOk_append_large hsame (hw.slices l hl) hw0 hw1 hlo hlt href
  · obtain ⟨hszl, hsl⟩ := hother l hl hll
    rw [hszl]
    exact watchSliceOk_relocate_refs (fun _ hr => hr) hsl (hw.slices l hl)

public theorem watchesInv_of_refs_subset {F_cur : List (List Nat)} {cv al al' wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al') :
    WatchesInv F_cur cv al' wl ar' wvec wstk :=
  watchesInv_of_same_slices hw hw.layout hrefs (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)

public theorem watchBinExtendOk_refl (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) :
    WatchBinExtendOk F_cur h vs vs := fun _ _ =>
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 => by omega⟩

public theorem watchBinExtendOk_trans {F_cur : List (List Nat)} {h1 h2 : FullHdr}
    {vs1 vs2 vs3 : ArrVals} (hcv : h2.cur_vars = h1.cur_vars)
    (h12 : WatchBinExtendOk F_cur h1 vs1 vs2) (h23 : WatchBinExtendOk F_cur h2 vs2 vs3) :
    WatchBinExtendOk F_cur h1 vs1 vs3 := by
  intro l hl
  obtain ⟨hle12, hpre12, hnew12⟩ := h12 l hl
  obtain ⟨hle23, hpre23, hnew23⟩ := h23 l (hcv ▸ hl)
  refine ⟨Nat.le_trans hle12 hle23, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · exact (hpre23 k (Nat.lt_of_lt_of_le hk hle12)).trans (hpre12 k hk)
  · by_cases hmid : k < watchSize vs2.watch_vec l
    · obtain ⟨w0, hw0, hhi, hne, hlt, hent⟩ := hnew12 k hk1 hmid
      exact ⟨w0, (hpre23 k hmid).trans hw0, hhi, hne, hlt, hent⟩
    · have := hnew23 k (by omega) hk2
      simpa [hcv] using this

public theorem watchBinExtendOk_of_push_bin {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit →
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsz : watchSize wvec' lit = watchSize vs.watch_vec lit + 1)
    (hsame : ∀ k < watchSize vs.watch_vec lit,
      wstk'[watchOff wvec' lit + k]? = vs.watch_stk[watchOff vs.watch_vec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize vs.watch_vec lit]? = some w0)
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchBinExtendOk F_cur h vs { vs with watch_vec := wvec', watch_stk := wstk' } := by
  intro l hl
  by_cases hll : l = lit
  · subst hll
    refine ⟨by change watchSize vs.watch_vec l ≤ watchSize wvec' l; omega, hsame,
      fun k hk1 hk2 => ?_⟩
    have hkeq : k = watchSize vs.watch_vec l := by
      change k < watchSize wvec' l at hk2; omega
    subst hkeq; exact ⟨w0, hw0, hhi, hne, hlt, hent⟩
  · obtain ⟨hszl, hpf⟩ := hother l hl hll
    refine ⟨by change watchSize vs.watch_vec l ≤ watchSize wvec' l; omega, hpf, fun k hk1 hk2 => ?_⟩
    change k < watchSize wvec' l at hk2; omega

/-! ## 5. CNF Entailment, `ClauseTrailOk`, and Level-0 Assignment Helpers -/

public theorem entails_unit_of_fals {F_cur : List (List Nat)} {a b : Nat}
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b]))
    (h2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a ^^^ 1])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [b]) :=
  entails_of_mem_or_false h1 fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inr h2
    · exact .inl List.mem_cons_self

public theorem entails_unit_self {F_cur : List (List Nat)} {a : Nat}
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, a])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [a]) :=
  entails_of_mem_or_false h1 fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact .inl List.mem_cons_self

public theorem entails_swap2 {F_cur : List (List Nat)} {a b : Nat}
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [b, a]) :=
  entails_of_mem_or_false h1 fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact .inl List.mem_cons_self

public theorem clauseTrailOk_false_lit_entailed {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) {l : Nat} (hlt : l < 2 * h.cur_vars.toNat)
    (hfals : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := by grind [nat_xor1_div2]
  have h1 := (ht.vals_neg_iff l hlt).mp hfals
  have hcl : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hle := ht.vals_lvl_le _ hl1 h1
  rw [hcl] at hle
  exact ht.vals_level0_sound _ hl1 h1 (Nat.le_zero.mp hle)

public theorem clauseTrailOk_bin_conflict_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) {a b : Nat} (ha : a < 2 * h.cur_vars.toNat)
    (hb : b < 2 * h.cur_vars.toNat) (hfa : vs.values[a]?.getD 0#8 = 0xFF#8)
    (hfb : vs.values[b]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F_cur).Unsat := by
  have ha1 := clauseTrailOk_false_lit_entailed ht hcl0 ha hfa
  have hb1 := clauseTrailOk_false_lit_entailed ht hcl0 hb hfb
  have hunit := entails_unit_of_fals hent ha1
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  have h1 := CNF.entails_clause_def.mp hunit α hsat
  have h2 := CNF.entails_clause_def.mp hb1 α hsat
  rw [← clauseEvalVal_iff] at h1 h2
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at h1 h2
  have hneg := evalLitVal_litNeg α b; simp only [litNeg] at hneg
  rw [hneg, h1] at h2; cases h2

public theorem clauseTrailOk_unit_conflict_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) {l : Nat} (hlt : l < 2 * h.cur_vars.toNat)
    (hfals : vs.values[l]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l])) :
    (cnfOfClauses F_cur).Unsat := by
  have hl1 := clauseTrailOk_false_lit_entailed ht hcl0 hlt hfals
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  have h1 := CNF.entails_clause_def.mp hent α hsat
  have h2 := CNF.entails_clause_def.mp hl1 α hsat
  rw [← clauseEvalVal_iff] at h1 h2
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at h1 h2
  have hneg := evalLitVal_litNeg α l; simp only [litNeg] at hneg
  rw [hneg, h1] at h2; cases h2

public theorem clauseTrailOk_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hdv
  have htrue := ht.trail_vals_true i hi
  have hcases : (vs.trail[i]?.getD 0#32).toNat = l ∨
      (vs.trail[i]?.getD 0#32).toNat = l ^^^ 1 :=
    (litVar_eq_iff _ _).mp hdv
  rcases hcases with heq | heq
  · rw [heq, hz] at htrue; cases htrue
  · have hff := (ht.vals_neg_iff l hl).mpr (by rwa [← heq])
    rw [hz] at hff; cases hff

public theorem clauseTrailOk_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat := by
  have hnot := clauseTrailOk_vals_zero_not_trail ht hl hun
  exact inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => ht.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := ht.trail_lits_lt i hi; omega)
    (v := l / 2) (by omega) hnot

public theorem clauseTrailOk_set_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hu : (cnfOfClauses F_cur).Unsat) :
    ClauseTrailOk F0 F_cur (h.set_inconsistent 1#64) vs :=
  { ext_sound := ht.ext_sound
    inconsistent_sound := fun _ => hu
    cur_level_le := ht.cur_level_le
    trail_lits_lt := ht.trail_lits_lt
    trail_vars_nodup := ht.trail_vars_nodup
    vals_domain := ht.vals_domain
    vals_neg_iff := ht.vals_neg_iff
    trail_vals_true := ht.trail_vals_true
    vals_pos_on_trail := ht.vals_pos_on_trail
    vals_lvl_le := ht.vals_lvl_le
    dec_earliest := ht.dec_earliest
    levels_inhabited := ht.levels_inhabited
    vals_level0_sound := ht.vals_level0_sound
    trail_pos_inv := ht.trail_pos_inv
    vals_level0_rsn_none := ht.vals_level0_rsn_none
    frame_trail_lt := ht.frame_trail_lt
    frame_trail_mono := ht.frame_trail_mono
    frame_trail_before_lt := ht.frame_trail_before_lt }

public theorem clauseTrailOk_assignLvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcl0 : h.cur_level = 0#64)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlvl_len : vs.level.length = h.max_vars.toNat)
    (hrsn_len : vs.reason.length = h.max_vars.toNat)
    (htrl_len : vs.trail.length = h.max_vars.toNat)
    (htp_len : vs.trail_pos.length = h.max_vars.toNat)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (h' : FullHdr) (_hcfg : h.CfgEq h') (hcv' : h'.cur_vars = h.cur_vars)
    (hinc' : h'.inconsistent = h.inconsistent) (hcl' : h'.cur_level = 0#64)
    (hte' : h'.trail_end.toNat = h.trail_end.toNat + 1)
    (flags' : List (BitVec 32)) (phases' : List (BitVec 8)) :
    let v := lit.toNat / 2
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs.level.set v 0#32
        reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    ClauseTrailOk F0 F_cur h' vs' := by
  intro v vs'
  have hte_lt := clauseTrailOk_trail_end_lt_of_unassigned ht hlit hun
  have hnot_var := clauseTrailOk_vals_zero_not_trail ht hlit hun
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hm_bd : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv; omega
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hcl_nat' : h'.cur_level.toNat = 0 := by grind
  have htrl_get : ∀ i < h.trail_end.toNat + 1,
      (vs'.trail[i]?.getD 0#32).toNat =
        if i = h.trail_end.toNat then lit.toNat else (vs.trail[i]?.getD 0#32).toNat := by
    dsimp only [vs']; grind
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 =
        if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
        else vs.values[l]?.getD 0#8 := by
    dsimp only [vs']; grind
  refine
    { ext_sound := hcv' ▸ ht.ext_sound
      inconsistent_sound := fun hne => ht.inconsistent_sound (hinc' ▸ hne)
      cur_level_le := by rw [hcl_nat', hte']; omega
      trail_lits_lt := fun i hi => by
        rw [hte'] at hi; rw [hcv', htrl_get i hi]; split
        · exact hlit
        · exact ht.trail_lits_lt i (by omega)
      trail_vars_nodup := fun i j hi hj hdv => by
        rw [hte'] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hdv; grind [ht.trail_vars_nodup]
      vals_domain := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl]; grind [ht.vals_domain]
      vals_neg_iff := fun l hl => by
        rw [hcv'] at hl
        have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := by grind [nat_xor1_div2]
        rw [hvals_get l hl, hvals_get (l ^^^ 1) hl1]
        have := ht.vals_neg_iff l hl
        grind [nat_xor1_xor1]
      trail_vals_true := fun i hi => by
        rw [hte'] at hi; rw [htrl_get i hi]
        by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; rw [hvals_get _ hlit]; simp [hne_lit.symm]
        · simp only [hie, ↓reduceIte]
          have hi0 : i < h.trail_end.toNat := by omega
          have hl_lt := ht.trail_lits_lt i hi0
          rw [hvals_get _ hl_lt]
          have hnv := hnot_var i hi0
          grind [nat_xor1_div2, ht.trail_vals_true]
      vals_pos_on_trail := fun l hl h1 hpos => by
        rw [hcv'] at hl; rw [hvals_get l hl] at h1
        have hlv : (vs'.level[l / 2]?.getD 0#32).toNat = 0 := by
          by_cases hlv_v : l / 2 = v
          · dsimp only [vs']; rw [hlv_v, List.getElem?_set_self (by omega)]; rfl
          · have hneq1 : l ≠ lit.toNat ^^^ 1 := fun h => hlv_v (by rw [h, nat_xor1_div2])
            have hneq2 : l ≠ lit.toNat := fun h => hlv_v (by rw [h])
            simp only [hneq1, hneq2, ↓reduceIte] at h1
            have hle := ht.vals_lvl_le l hl h1
            have hcl_in : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
            rw [hcl_in] at hle
            dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hlv_v)]; exact Nat.le_zero.mp hle
        omega
      vals_lvl_le := fun l hl h1 => by
        rw [hcv'] at hl; rw [hvals_get l hl] at h1
        by_cases hlv_v : l / 2 = v
        · dsimp only [vs']; rw [hlv_v, List.getElem?_set_self (by omega)]; simp
        · have hneq1 : l ≠ lit.toNat ^^^ 1 := fun h => hlv_v (by rw [h, nat_xor1_div2])
          have hneq2 : l ≠ lit.toNat := fun h => hlv_v (by rw [h])
          simp only [hneq1, hneq2, ↓reduceIte] at h1
          have hle := ht.vals_lvl_le l hl h1
          have hcl_in : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
          rw [hcl_in] at hle
          dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hlv_v)]; omega
      dec_earliest := fun i j hi hj _ hpos => by
        rw [hte'] at hi hj
        have hj_lv : (vs'.level[(vs'.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
          rw [htrl_get j hj]; dsimp only [vs', v]
          split
          · rw [List.getElem?_set_self (by omega)]; rfl
          · have hj0 : j < h.trail_end.toNat := by omega
            have hle := ht.lvl_le j hj0
            have hcl_in : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
            rw [List.getElem?_set_ne (Ne.symm (hnot_var j hj0))]; omega
        omega
      levels_inhabited := fun L h1 h2 => by omega
      vals_level0_sound := fun l hl h1 _ => by
        rw [hcv'] at hl; rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; exact hent
          · simp only [hp, ↓reduceIte] at h1
            have hle := ht.vals_lvl_le l hl h1
            have hcl_in : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
            rw [hcl_in] at hle
            exact ht.vals_level0_sound l hl h1 (Nat.le_zero.mp hle)
      trail_pos_inv := fun i hi => by
        rw [hte'] at hi; rw [htrl_get i hi]; dsimp only [vs', v]; grind [ht.trail_pos_inv]
      vals_level0_rsn_none := fun l hl h1 _ => by
        rw [hcv'] at hl; rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; dsimp only [vs', v]; rw [List.getElem?_set_self (by omega)]; rfl
          · simp only [hp, ↓reduceIte] at h1
            have hnv : l / 2 ≠ v := by grind [nat_xor1_div2]
            have hle := ht.vals_lvl_le l hl h1
            have hcl_in : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
            rw [hcl_in] at hle
            dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hnv)]
            exact ht.vals_level0_rsn_none l hl h1 (Nat.le_zero.mp hle)
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 h12 h2 => by
        have : L1 = L2 := by omega
        subst this; exact Nat.le_refl _
      frame_trail_before_lt := fun L h1 h2 => by omega }

public theorem coreWitnessInv_toClauseTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    ClauseTrailOk F0 F_cur h vs :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    cur_level_le := hw.cur_level_le, trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup, vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff, trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := hw.vals_pos_on_trail, vals_lvl_le := hw.vals_lvl_le
    dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited, vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt }

/-! ## 6. Wave-D `srch_ok` & `DenseWatchLargeOk` Helpers for `NewClause{Bin,Large}Post` -/

private theorem arenaWatchLargePairs_binTail {wstk : List (BitVec 32)} :
    ∀ {p d : Nat},
      (∀ k < d, ∃ w0 : BitVec 32, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32) →
      arenaWatchLargePairs wstk p d = []
  | _, 0, _ => rfl
  | p, d + 1, h => by
    obtain ⟨w0, hp, hf⟩ := h 0 (Nat.zero_lt_succ _)
    unfold arenaWatchLargePairs
    rw [Nat.add_zero] at hp
    rw [hp]; simp only [Option.getD_some, hf, ↓reduceIte]
    exact arenaWatchLargePairs_binTail fun k hk => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega)

private theorem arenaWatchLargePairs_of_watchSlice_binExtend
    {F_cur : List (List Nat)} {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p p' rem d : Nat},
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      (∀ k, rem ≤ k → k < rem + d →
        ∃ w0 : BitVec 32, wstk'[p' + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32) →
      arenaWatchLargePairs wstk' p' (rem + d) = arenaWatchLargePairs wstk p rem
  | p, p', 0, d, .empty, _, htail => by
    rw [Nat.zero_add] at htail ⊢
    exact arenaWatchLargePairs_binTail fun k hk => htail k (Nat.zero_le _) hk
  | p, p', rem + 1, d, .bin (w0 := w0) hp0 hf _ _ _ hrest, hpre, htail => by
    have hp0' : wstk'[p']? = some w0 := by
      simpa only [Nat.add_zero] using (hpre 0 (Nat.zero_lt_succ _)).trans hp0
    rw [show rem + 1 + d = (rem + d) + 1 by omega]
    unfold arenaWatchLargePairs
    rw [hp0, hp0']; simp only [Option.getD_some, hf, ↓reduceIte]
    exact arenaWatchLargePairs_of_watchSlice_binExtend hrest
      (fun k hk => by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hpre (k + 1) (by omega))
      (fun k hk1 hk2 => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using htail (k + 1) (by omega) (by omega))
  | p, p', rem + 2, d, .large (w0 := w0) (cref := cref) hp0 hp1 hf _ _ hrest, hpre, htail => by
    have hp0' : wstk'[p']? = some w0 := by
      simpa only [Nat.add_zero] using (hpre 0 (by omega)).trans hp0
    have hp1' : wstk'[p' + 1]? = some cref := (hpre 1 (by omega)).trans hp1
    rw [show rem + 2 + d = (rem + d) + 2 by omega]
    unfold arenaWatchLargePairs
    rw [hp0, hp1, hp0', hp1']; simp only [Option.getD_some, hf, ↓reduceIte]
    congr 1
    exact arenaWatchLargePairs_of_watchSlice_binExtend hrest
      (fun k hk => by simpa only [Nat.add_assoc, Nat.add_comm 2 k] using hpre (k + 2) (by omega))
      (fun k hk1 hk2 => by
        simpa only [Nat.add_assoc, Nat.add_comm 2 k] using htail (k + 2) (by omega) (by omega))

public theorem watchBinExtendOk_denseWatchLargeOk {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hdw : DenseWatchLargeOk h vs) (hwe : WatchBinExtendOk F_cur h vs vs')
    (hal : h'.arena_len = h.arena_len) (hcv : h'.cur_vars = h.cur_vars)
    (hdm : h'.dense_mode = h.dense_mode) (hoom : h'.oom = 0#64 → h.oom = 0#64)
    (har : vs'.arena = vs.arena) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  obtain ⟨hsz_le, hpre, hbin⟩ := hwe l hl0
  have heq_p : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
      (watchSize vs'.watch_vec l) =
      arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l) := by
    rw [show watchSize vs'.watch_vec l = watchSize vs.watch_vec l +
        (watchSize vs'.watch_vec l - watchSize vs.watch_vec l) by omega]
    exact arenaWatchLargePairs_of_watchSlice_binExtend (hwat.slices l hl0) hpre
      fun k hk1 hk2 => by
        obtain ⟨w0, hw0, hhf, _⟩ := hbin k hk1 (by omega)
        exact ⟨w0, hw0, hhf⟩
  have h0 := hdw (hdm ▸ hdm') l hl0
  rw [har, hal, hcv, heq_p]
  exact ⟨h0.1, fun pr hmem =>
    let ⟨hp1, hp2, hp3⟩ := h0.2 pr hmem
    ⟨hp1, hp2, fun ho' hng => hp3 (hoom ho') hng⟩⟩

public theorem newClauseBin_srch_watchOk {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {r : BitVec 64}
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
    (hdw : DenseWatchLargeOk h vs)
    (hal : h'.arena_len = h.arena_len) (hcv : h'.cur_vars = h.cur_vars)
    (hdm : h'.dense_mode = h.dense_mode) (hoom : h'.oom = h.oom)
    (hpost : NewClauseBinPost F_cur h h' vs vs' r) :
    arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena ∧
    DenseWatchLargeOk h' vs' :=
  ⟨by rw [hpost.arena_eq, hal]; exact hsrch,
   watchBinExtendOk_denseWatchLargeOk hwat hdw hpost.watch_ext hal hcv hdm
     (fun h0 => hoom ▸ h0) hpost.arena_eq⟩

private theorem arenaScanRefs_append_one_any {ar : List (BitVec 32)} {alen sz : Nat}
    (hsz : 3 ≤ sz) (hsz_eq : (ar[alen + 2]?.getD 0#32).toNat = sz) :
    ∀ fuel, 2 ≤ fuel → arenaScanRefs ar (alen + 3 + sz) alen fuel = [alen]
  | fuel + 1, hf => by
    have hp : alen + 3 ≤ alen + 3 + sz := by omega
    have hnxt : arenaNextOff ar (alen + 3 + sz) alen = alen + 3 + sz := by
      unfold arenaNextOff
      have hnot : ¬ (alen + 3 > alen + 3 + sz) := by omega
      have hnot2 : ¬ (alen + 3 + (ar[alen + 2]?.getD 0#32).toNat > alen + 3 + sz) := by omega
      simp only [hnot, ↓reduceIte, hsz_eq]
      have hnot3 : ¬ (alen + 3 + sz > alen + 3 + sz) := by omega
      simp only [hnot3, ↓reduceIte]
      split
      · simp [arenaSkipShrk, Nat.sub_self]
      · rfl
    cases fuel with
    | zero => omega
    | succ f' =>
      have hp2 : ¬ (alen + 3 + sz + 3 ≤ alen + 3 + sz) := by omega
      simp [arenaScanRefs, hp, hnxt, hp2]

private theorem arenaClauseRefs_append_new {F_cur : List (List Nat)} {cv al sz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hsz : 3 ≤ sz) (hsz_eq : (ar'[al + 2]?.getD 0#32).toNat = sz)
    (hhold : ∀ k < al, ar'[k]? = ar[k]?) :
    arenaClauseRefs ar' (al + 3 + sz) = arenaClauseRefs ar al ++ [al] := by
  have hlast : al = 0 ∨ ∃ r ∈ arenaClauseRefs ar al, arenaNextOff ar al r = al := by
    rcases ha.len_ok with hz | h3
    · exact Or.inl hz
    · exact Or.inr (arenaScanRefs_last (fuel := al) (pos := 0) (Nat.zero_le _) h3
        (fun r hr => (ha.refs_wf r hr).2.2.2.2) (by omega))
  have hnxt_hold := arenaClausesInv_next_extend ha (by omega : al ≤ al + 3 + sz) hhold
  have go : ∀ (fuel pos : Nat), al - pos ≤ fuel →
      (pos = al ∨ (pos + 3 ≤ al ∧
        (∀ r ∈ arenaScanRefs ar al pos fuel,
          arenaNextOff ar al r = al ∨ arenaNextOff ar al r + 3 ≤ al))) →
      (∀ r ∈ arenaScanRefs ar al pos fuel,
        arenaNextOff ar' (al + 3 + sz) r = arenaNextOff ar al r) →
      arenaScanRefs ar' (al + 3 + sz) pos (fuel + 3 + sz) =
        arenaScanRefs ar al pos fuel ++ [al] := by
    intro fuel; induction fuel with
    | zero =>
      intro pos _ hpos _
      rcases hpos with rfl | ⟨_, _⟩
      · simp [arenaScanRefs]
        exact arenaScanRefs_append_one_any hsz hsz_eq (3 + sz) (by omega)
      · omega
    | succ f ih =>
      intro pos _ hpos hsub
      rcases hpos with rfl | ⟨hle, hstep_ok⟩
      · have h1 : ¬ (pos + 3 ≤ pos) := by omega
        rw [arenaScanRefs]; simp only [h1, ↓reduceIte, List.nil_append]
        exact arenaScanRefs_append_one_any hsz hsz_eq (f + 1 + 3 + sz) (by omega)
      · have hp2 : pos + 3 ≤ al + 3 + sz := by omega
        have hnxt := hsub pos (by simp [arenaScanRefs, hle])
        have hb := arenaNextOff_bounds (ar := ar) (alen := al) (cref := pos) hle
        have hstep : f + 1 + 3 + sz = (f + 3 + sz) + 1 := by omega
        rw [hstep]; unfold arenaScanRefs
        simp only [hle, hp2, ↓reduceIte, hnxt, List.cons_append]; congr 1
        have hok := hstep_ok pos (by simp [arenaScanRefs, hle])
        refine ih (arenaNextOff ar al pos) (by omega) ?_ ?_
        · rcases hok with hn | hn3
          · exact Or.inl hn
          · exact Or.inr ⟨hn3, fun r hr => hstep_ok r (by simp [arenaScanRefs, hle, hr])⟩
        · intro r hr; exact hsub r (by simp [arenaScanRefs, hle, hr])
  rcases hlast with rfl | ⟨r, hr, _⟩
  · exact go 0 0 (by omega) (Or.inl rfl) (fun _ h => by simp [arenaScanRefs] at h)
  · have ha3 : 3 ≤ al := by have := arenaScanRefs_mem_bounds hr; omega
    simpa [arenaClauseRefs, Nat.add_assoc] using
      go al 0 (by omega) (Or.inr ⟨ha3, fun r hr => (ha.refs_wf r hr).2.2.2.2⟩) hnxt_hold

private theorem arenaWatchLargePairs_congr_eq {w1 w2 : List (BitVec 32)} :
    ∀ (rem p1 p2 : Nat),
      (∀ k < rem, w1[p1 + k]? = w2[p2 + k]?) →
      arenaWatchLargePairs w1 p1 rem = arenaWatchLargePairs w2 p2 rem
  | 0, _, _, _ => rfl
  | 1, p1, p2, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero, Nat.add_zero] at h0
    unfold arenaWatchLargePairs; rw [h0]; split <;> rfl
  | rem + 2, p1, p2, h => by
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    unfold arenaWatchLargePairs; rw [h0]
    split
    · dsimp only; rw [h1]; congr 1
      exact arenaWatchLargePairs_congr_eq rem (p1 + 2) (p2 + 2) fun k hk => by
        simpa only [Nat.add_assoc, Nat.add_comm 2 k] using h (k + 2) (by omega)
    · exact arenaWatchLargePairs_congr_eq (rem + 1) (p1 + 1) (p2 + 1) fun k hk => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega)
termination_by rem => rem

private theorem arenaWatchLargePairs_append_pair {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 cref : BitVec 32}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk[p + rem]? = some w0) (hw1 : wstk[p + rem + 1]? = some cref)
    (hf : (w0 &&& 0x80000000#32) = 0#32) :
    arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)] := by
  induction hs with
  | empty =>
    rw [Nat.add_zero] at hw0 hw1
    unfold arenaWatchLargePairs; rw [hw0, hw1]; simp only [Option.getD_some, hf, ↓reduceIte]; rfl
  | @bin p0 r0 wb hp0 hfb _ _ _ _ ih =>
    rw [show r0 + 1 + 2 = (r0 + 2) + 1 by omega]
    unfold arenaWatchLargePairs; rw [hp0]; simp only [Option.getD_some, hfb, ↓reduceIte]
    exact ih (by simpa only [Nat.add_assoc, Nat.add_comm 1 r0] using hw0)
      (by simpa only [Nat.add_assoc, Nat.add_comm 1 r0] using hw1)
  | @large p0 r0 wl cl hp0 hp1 hfl _ _ _ ih =>
    rw [show r0 + 2 + 2 = (r0 + 2) + 2 by omega]
    unfold arenaWatchLargePairs; rw [hp0, hp1]; simp only [Option.getD_some, hfl, ↓reduceIte]
    rw [List.cons_append]; congr 1
    exact ih (by simpa only [Nat.add_assoc, Nat.add_comm 2 r0] using hw0)
      (by simpa only [Nat.add_assoc, Nat.add_comm 2 r0] using hw1)

public theorem newClauseLarge_srch_watchOk {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {len : BitVec 32} {red : Bool} {r : BitVec 64}
    (hlen : ArrLensOk h newClauseArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
    (hdw : DenseWatchLargeOk h vs) (htmp : NewClauseTmpOk F_cur h vs len) (hge3 : 3 ≤ len.toNat)
    (hal_fail : r = 0xFFFFFFFF#64 → h'.arena_len = h.arena_len)
    (hal_ok : r = h.arena_len → h'.arena_len.toNat = h.arena_len.toNat + 3 + len.toNat)
    (hcv : h'.cur_vars = h.cur_vars) (hdm : h'.dense_mode = h.dense_mode)
    (hcap : h'.arena_cap = h.arena_cap) (hoom : h'.oom = h.oom)
    (hpost : NewClauseLargePost F_cur h h' vs vs' len red r) :
    arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena ∧
    DenseWatchLargeOk h' vs' := by
  have har_l : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have har_len : h.arena_len.toNat ≤ vs.arena.length := by
    rw [har_l, ← hcap]
    rcases hpost.ret with hr | hr
    · rw [← hal_fail hr]; exact hpost.ok.arena_len_le
    · have := hal_ok hr; have := hpost.ok.arena_len_le; omega
  have har'_l : vs'.arena.length = h'.arena_cap.toNat := hpost.ok.arr_lens .arena (by decide)
  have har'_len : h.arena_len.toNat ≤ vs'.arena.length := by
    rw [har'_l]
    rcases hpost.ret with hr | hr
    · rw [← hal_fail hr]; exact hpost.ok.arena_len_le
    · have := hal_ok hr; have := hpost.ok.arena_len_le; omega
  rcases hpost.ret with rfl | rfl
  · have hal' := hal_fail rfl
    have hrb := arenaClausesInv_rollback har har_len har'_len hpost.arena_prefix
    have hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat := by rw [hal']; exact hrb.1
    refine ⟨fun ref href hng => ?_, fun hdm' l hl => ?_⟩
    · rw [hrefs] at href
      have hwf := har.refs_wf ref href
      have h0 := hpost.arena_prefix ref (by omega)
      have h1 := hpost.arena_prefix (ref + 1) (by omega)
      have h2 := hpost.arena_prefix (ref + 2) (by omega)
      rw [h0] at hng
      simpa [h1, h2] using hsrch ref href hng
    · have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
      have hfw := hpost.on_fail_watches rfl l hl0
      have heq_p : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l) =
          arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l) := by
        rw [hfw.1]; exact arenaWatchLargePairs_congr_eq _ _ _ hfw.2
      have h0 := hdw (hdm ▸ hdm') l hl0
      rw [hrefs, hoom, hcv, heq_p]
      refine ⟨h0.1, fun pr hpr => ?_⟩
      obtain ⟨hp1, hp2, hp3⟩ := h0.2 pr hpr
      refine ⟨hp1, hp2, fun ho hng => ?_⟩
      have hwf := har.refs_wf pr.2.toNat hp2
      have hpr0 := hpost.arena_prefix pr.2.toNat (by omega)
      have hpr3 := hpost.arena_prefix (pr.2.toNat + 3) (by omega)
      have hpr4 := hpost.arena_prefix (pr.2.toNat + 4) (by omega)
      rw [hpr0] at hng; rw [hpr3, hpr4]; exact hp3 (hoom ▸ ho) hng
  · obtain ⟨hal'_nat, hnew_mem, _, hnew_lits⟩ := hpost.on_ok rfl
    have htmp_l : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
    have htmp_len : len.toNat ≤ vs.tmp_lits.length := by rw [htmp_l]; exact htmp.len_le
    have hwf_new := hpost.ok.arena.refs_wf h.arena_len.toNat hnew_mem
    have hal'_eq : h'.arena_len.toNat = h.arena_len.toNat + 3 + len.toNat := hal_ok rfl
    have hsz_le : arenaClauseSize vs'.arena h.arena_len.toNat ≤ len.toNat := by omega
    have hsz_ge : len.toNat ≤ arenaClauseSize vs'.arena h.arena_len.toNat := by
      have hlen_lits := congrArg List.length hnew_lits
      simp only [arenaClauseLits, List.length_map, List.length_take] at hlen_lits
      omega
    have hsz_new : (vs'.arena[h.arena_len.toNat + 2]?.getD 0#32).toNat = len.toNat := by
      change arenaClauseSize vs'.arena h.arena_len.toNat = len.toNat; omega
    have hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat ++ [h.arena_len.toNat] := by
      rw [hal'_eq]
      exact arenaClauseRefs_append_new har hge3 hsz_new hpost.arena_prefix
    have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena := by
      intro ref href hng
      rw [hrefs, List.mem_append, List.mem_singleton] at href
      rcases href with href | rfl
      · have hwf := har.refs_wf ref href
        have h0 := hpost.arena_prefix ref (by omega)
        have h1 := hpost.arena_prefix (ref + 1) (by omega)
        have h2 := hpost.arena_prefix (ref + 2) (by omega)
        rw [h0] at hng
        simpa [h1, h2] using hsrch ref href hng
      · rw [hpost.on_ok_srch rfl, hsz_new]; exact ⟨by decide, by omega⟩
    refine ⟨hsrch', fun hdm' l hl => ?_⟩
    have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
    have h0 := hdw (hdm ▸ hdm') l hl0
    have hw_on := hpost.on_ok_watches rfl
    let a := vs.tmp_lits[0]?.getD 0#32
    let b := vs.tmp_lits[1]?.getD 0#32
    let c32 := BitVec.setWidth 32 h.arena_len
    have hc32_eq : c32.toNat = h.arena_len.toNat := by
      have := hpost.ok.arena_cap_lt; have := hpost.ok.arena_len_le
      unfold dimacsBound at *; dsimp only [c32]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hlits_lt, hnd_tmp, _⟩ := htmp.on_ge2 (by omega)
    have ha_lt : a.toNat < 2 * h.cur_vars.toNat := hlits_lt a.toNat (by
      refine List.mem_map.mpr ⟨a, List.mem_take_iff_getElem.mpr ⟨0, by omega, ?_⟩, rfl⟩
      simp [a, List.getElem?_eq_getElem (by omega : 0 < vs.tmp_lits.length)])
    have hb_lt : b.toNat < 2 * h.cur_vars.toNat := hlits_lt b.toNat (by
      refine List.mem_map.mpr ⟨b, List.mem_take_iff_getElem.mpr ⟨1, by omega, ?_⟩, rfl⟩
      simp [b, List.getElem?_eq_getElem (by omega : 1 < vs.tmp_lits.length)])
    have hne_ab : a.toNat ≠ b.toNat := by
      intro heq
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hnd_tmp)
      have hne01 := hpw 0 1 (by simp [htmp_len]; omega) (by simp [htmp_len]; omega) (by decide)
      simp only [List.getElem_map, List.getElem_take] at hne01
      apply hne01
      have ha_g : vs.tmp_lits[0]'(by omega) = a := by
        simp [a, List.getElem?_eq_getElem (by omega : 0 < vs.tmp_lits.length)]
      have hb_g : vs.tmp_lits[1]'(by omega) = b := by
        simp [b, List.getElem?_eq_getElem (by omega : 1 < vs.tmp_lits.length)]
      rw [ha_g, hb_g, heq]
    have hnew_ar_eq : ∀ q < len.toNat,
        (vs'.arena[h.arena_len.toNat + 3 + q]?.getD 0#32).toNat =
          (vs.tmp_lits[q]?.getD 0#32).toNat := fun q hq => by
      have hthis := congrArg (·[q]?) hnew_lits
      have har_q : h.arena_len.toNat + 3 + q < vs'.arena.length := by
        rw [har'_l]; have := hpost.ok.arena_len_le; omega
      have hq_sz : q < arenaClauseSize vs'.arena h.arena_len.toNat := by omega
      simp only [arenaClauseLits, List.getElem?_map, List.getElem?_take, hq, hq_sz, ↓reduceIte,
        List.getElem?_drop, List.getElem?_eq_getElem har_q,
        List.getElem?_eq_getElem (by omega : q < vs.tmp_lits.length), Option.map_some] at hthis
      rw [List.getElem?_eq_getElem har_q,
        List.getElem?_eq_getElem (by omega : q < vs.tmp_lits.length)]
      exact Option.some.inj hthis
    have hold_pr : ∀ pr ∈ arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l),
        pr.1.toNat < 2 * h'.cur_vars.toNat ∧
        pr.2.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
        (h'.oom = 0#64 → ((vs'.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
          (vs'.arena[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
          (vs'.arena[pr.2.toNat + 4]?.getD 0#32).toNat = l) := by
      intro pr hpr
      obtain ⟨hp1, hp2, hp3⟩ := h0.2 pr hpr
      have hwf := har.refs_wf pr.2.toNat hp2
      refine ⟨hcv ▸ hp1, by rw [hrefs, List.mem_append]; exact Or.inl hp2, fun ho hng => ?_⟩
      have hpr0 := hpost.arena_prefix pr.2.toNat (by omega)
      have hpr3 := hpost.arena_prefix (pr.2.toNat + 3) (by omega)
      have hpr4 := hpost.arena_prefix (pr.2.toNat + 4) (by omega)
      rw [hpr0] at hng; rw [hpr3, hpr4]; exact hp3 (hoom ▸ ho) hng
    have hnot_old : ∀ l0 < 2 * h.cur_vars.toNat,
        h.arena_len.toNat ∉ (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l0)
          (watchSize vs.watch_vec l0)).map (·.2.toNat) := by
      intro l0 hl0_lt hmem
      rw [List.mem_map] at hmem; obtain ⟨pr, hp, heq⟩ := hmem
      have h2 := ((hdw (hdm ▸ hdm') l0 hl0_lt).2 pr hp).2.1
      have hwf := har.refs_wf pr.2.toNat h2; omega
    have hcv_29 : h.cur_vars.toNat < 2 ^ 29 := by
      have h1 := hpost.ok.cur_vars_le; have h2 := hpost.ok.max_vars_lt
      rw [hcv] at h1; unfold dimacsBound at h2; omega
    have hmask_lt : ∀ x : BitVec 32, x.toNat < 2 * h.cur_vars.toNat →
        (x &&& 0x7FFFFFFF#32) = x ∧ ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
      intro x hx
      have hx31 : x.toNat < 2 ^ 31 := by omega
      have h1 := (bv32_lit_lo31_props hx31).1
      have h2 := (bv32_lit_lo31_props hx31).2.1
      exact ⟨h1, h2⟩
    by_cases hla : l = a.toNat
    · subst hla
      have hslice_pre := watchSliceOk_relocate_refs
        (fun r hr => by rw [hrefs, List.mem_append]; exact Or.inl hr)
        hw_on.2.1 (hwat.slices a.toNat ha_lt)
      have heq_pre : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec a.toNat)
          (watchSize vs.watch_vec a.toNat) =
          arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec a.toNat)
            (watchSize vs.watch_vec a.toNat) := arenaWatchLargePairs_congr_eq _ _ _ hw_on.2.1
      obtain ⟨hb_mask, hb_flag⟩ := hmask_lt b hb_lt
      have happ := arenaWatchLargePairs_append_pair hslice_pre
        hw_on.2.2.1 hw_on.2.2.2.1 hb_flag
      rw [hw_on.1, happ, heq_pre]
      refine ⟨?_, fun pr hpr => ?_⟩
      · rw [List.map_append]; refine List.nodup_append.mpr ⟨h0.1, by simp, fun x hx y hy => ?_⟩
        simp only [List.mem_map, List.mem_singleton] at hy; rcases hy with ⟨_, rfl, rfl⟩
        rintro rfl; rw [hc32_eq] at hx; exact hnot_old a.toNat ha_lt hx
      · rcases List.mem_append.mp hpr with hpr | hpr
        · exact hold_pr pr hpr
        · simp only [List.mem_singleton] at hpr; subst hpr
          refine ⟨hcv ▸ by rw [hb_mask]; exact hb_lt,
            by rw [hc32_eq, hrefs, List.mem_append]; exact Or.inr (List.mem_singleton_self _),
            fun _ _ => Or.inl ?_⟩
          rw [hc32_eq]; exact hnew_ar_eq 0 (by omega)
    · by_cases hlb : l = b.toNat
      · subst hlb
        have hslice_pre := watchSliceOk_relocate_refs
          (fun r hr => by rw [hrefs, List.mem_append]; exact Or.inl hr)
          hw_on.2.2.2.2.2.1 (hwat.slices b.toNat hb_lt)
        have heq_pre : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec b.toNat)
            (watchSize vs.watch_vec b.toNat) =
            arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec b.toNat)
              (watchSize vs.watch_vec b.toNat) :=
          arenaWatchLargePairs_congr_eq _ _ _ hw_on.2.2.2.2.2.1
        obtain ⟨ha_mask, ha_flag⟩ := hmask_lt a ha_lt
        have happ := arenaWatchLargePairs_append_pair hslice_pre
          hw_on.2.2.2.2.2.2.1 hw_on.2.2.2.2.2.2.2.1 ha_flag
        rw [hw_on.2.2.2.2.1, happ, heq_pre]
        refine ⟨?_, fun pr hpr => ?_⟩
        · rw [List.map_append]; refine List.nodup_append.mpr ⟨h0.1, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_map, List.mem_singleton] at hy; rcases hy with ⟨_, rfl, rfl⟩
          rintro rfl; rw [hc32_eq] at hx; exact hnot_old b.toNat hb_lt hx
        · rcases List.mem_append.mp hpr with hpr | hpr
          · exact hold_pr pr hpr
          · simp only [List.mem_singleton] at hpr; subst hpr
            refine ⟨hcv ▸ by rw [ha_mask]; exact ha_lt,
              by rw [hc32_eq, hrefs, List.mem_append]; exact Or.inr (List.mem_singleton_self _),
              fun _ _ => Or.inr ?_⟩
            rw [hc32_eq]; exact hnew_ar_eq 1 (by omega)
      · obtain ⟨hsz, hpre⟩ := hw_on.2.2.2.2.2.2.2.2 l hl0 hla hlb
        have heq_p : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l) =
            arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
              (watchSize vs.watch_vec l) := by
          rw [hsz]; exact arenaWatchLargePairs_congr_eq _ _ _ hpre
        rw [heq_p]
        exact ⟨h0.1, hold_pr⟩

end LeanQbe.T.Examples.Kissat.Proofs.Clause
