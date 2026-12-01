/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.MemLemmas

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
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem bv32_lshr_1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_shr1_lt {lit : BitVec 32} {nv : Nat} (h : lit.toNat < 2 * nv) :
    (lit >>> 1#32).toNat < nv := by
  rw [bv32_lshr_1]; omega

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
  rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd (by decide) h1
  · exact absurd (by decide) h2

private theorem mask31_bit : ∀ i : Fin 32, (0x80000000#32)[i.val] = decide (i.val = 31) := by
  decide

private theorem maskLo31_bit : ∀ i : Fin 32, (0x7FFFFFFF#32)[i.val] = decide (i.val < 31) := by
  decide

public theorem bv32_lit_lo31_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  have hb31 : l[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hl]; rfl
  have hlo : (l &&& 0x7FFFFFFF#32) = l := by
    ext i hi; simp only [BitVec.getElem_and, maskLo31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; simp [hb31]
    · simp [show i < 31 by omega]
  have hhi : ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [hlo]; ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero, mask31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; simp [hb31]
    · simp [h31]
  have hne : (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
    intro heq; rw [heq] at hhi; exact absurd hhi (by decide)
  exact ⟨hlo, hhi, hne⟩

public theorem bv32_tag_bin_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31 - 1) :
    let w := (l &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
      (w &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  intro w
  have ⟨hlo, _, _⟩ := bv32_lit_lo31_props (by omega : l.toNat < 2 ^ 31)
  have hbit31 : l[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (by omega : l.toNat < 2 ^ 31)]; rfl
  have hand_hi : (w &&& 0x80000000#32) = 0x80000000#32 := by
    ext i hi; simp only [w, BitVec.getElem_and, BitVec.getElem_or, mask31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31 <;> simp [h31]
  have hand_lo : (w &&& 0x7FFFFFFF#32) = l := by
    ext i hi
    simp only [w, hlo, BitVec.getElem_and, BitVec.getElem_or,
      mask31_bit ⟨i, hi⟩, maskLo31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; simp [hbit31]
    · simp [h31, show i < 31 by omega]
  refine ⟨?_, ?_, congrArg BitVec.toNat hand_lo⟩
  · intro heq
    have := congrArg (· &&& 0x7FFFFFFF#32) heq
    rw [hand_lo] at this
    have hnat := congrArg BitVec.toNat this
    have hff : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 := rfl
    rw [hff] at hnat; omega
  · rw [hand_hi]; decide

public theorem arenaHdrWord_bits (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00800000#32) = 0#32 ∧
    (arenaHdrWord glue red &&& 0x00080000#32) = 0#32 := by
  have hb : ∀ x : BitVec 32,
      let y := if x > 0x7FFFF#32 then 0x7FFFF#32 else x
      (y &&& 0x00800000#32) = 0#32 ∧ (y &&& 0x00080000#32) = 0#32 := fun x => by
    have hle : (if x > 0x7FFFF#32 then 0x7FFFF#32 else x).toNat ≤ 0x7FFFF := by
      split
      · exact Nat.le_refl _
      · rename_i h; have : ¬ (0x7FFFF < x.toNat) := fun hc => h hc; omega
    constructor
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_zero]
      by_cases h23 : i = 23
      · subst h23
        have hf : (if x > 0x7FFFF#32 then 0x7FFFF#32 else x)[23] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (by omega : _ < 2 ^ 23)]; rfl
        simp [hf]
      · have hz : (0x00800000#32 : BitVec 32)[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, show (0x00800000#32).toNat = 2 ^ 23 by decide,
            Nat.testBit_two_pow]; simp [Ne.symm h23]
        simp [hz]
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_zero]
      by_cases h19 : i = 19
      · subst h19
        have hf : (if x > 0x7FFFF#32 then 0x7FFFF#32 else x)[19] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (by omega : _ < 2 ^ 19)]; rfl
        simp [hf]
      · have hz : (0x00080000#32 : BitVec 32)[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, show (0x00080000#32).toNat = 2 ^ 19 by decide,
            Nat.testBit_two_pow]; simp [Ne.symm h19]
        simp [hz]
  obtain ⟨h1, h2⟩ := hb glue
  unfold arenaHdrWord
  cases red
  · simpa using And.intro h1 h2
  · have hdist : ∀ a b c : BitVec 32, (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := fun a b c => by
      ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
      cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
    simp only [↓reduceIte, hdist, h1, h2]
    exact ⟨by decide, by decide⟩

/-! ## 2. Footprint Tag Lists, `ArrSet` Carving & `ArrLensOk` Helpers -/

@[expose] public def watchSortArrs : List ArrayFieldTag := [.watch_vec, .watch_stk, .wsort]
@[expose] public def popWatchArrs : List ArrayFieldTag := [.watch_vec, .watch_stk]
@[expose] public def hasBinArrs : List ArrayFieldTag := [.watch_vec, .watch_stk]
@[expose] public def assignLvlArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases]
@[expose] public def backtrackArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]

public theorem newClauseArrs_nodup : newClauseArrs.Nodup := by decide
public theorem addBinArrs_nodup : addBinArrs.Nodup := by decide
public theorem assignUnitArrs_nodup : assignUnitArrs.Nodup := by decide
public theorem watchSortArrs_nodup : watchSortArrs.Nodup := by decide
public theorem popWatchArrs_nodup : popWatchArrs.Nodup := by decide
public theorem hasBinArrs_nodup : hasBinArrs.Nodup := by decide
public theorem assignLvlArrs_nodup : assignLvlArrs.Nodup := by decide
public theorem backtrackArrs_nodup : backtrackArrs.Nodup := by decide

public theorem watchSortArrs_sub_newClause : watchSortArrs ⊆ newClauseArrs := by decide
public theorem popWatchArrs_sub_newClause : popWatchArrs ⊆ newClauseArrs := by decide
public theorem watchSortArrs_sub_addBin : watchSortArrs ⊆ addBinArrs := by decide
public theorem hasBinArrs_sub_addBin : hasBinArrs ⊆ addBinArrs := by decide
public theorem assignLvlArrs_sub_addBin : assignLvlArrs ⊆ addBinArrs := by decide
public theorem assignLvlArrs_sub_assignUnit : assignLvlArrs ⊆ assignUnitArrs := by decide
public theorem backtrackArrs_sub_assignUnit : backtrackArrs ⊆ assignUnitArrs := by decide

public theorem arrSet_carve_newClause_alloc (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .tmp_lits] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.arena]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.arena]) =
      [.flags, .watch_vec, .watch_stk, .wsort, .tmp_lits] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_newClause_flags (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.flags, .tmp_lits]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.flags, .tmp_lits]) =
      [.watch_vec, .arena, .watch_stk, .wsort] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_newClause_copy (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort] vs) := by
  have h1 := ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.arena, .tmp_lits]
    (by decide) newClauseArrs_nodup (by decide)
  have hf : newClauseArrs.filter (· ∉ [.arena, .tmp_lits]) =
      [.flags, .watch_vec, .watch_stk, .wsort] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_addBin_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .watch_vec,
          .watch_stk, .phases, .wsort] vs) := by
  have h1 := ArrSet.carve (h := h) (as := addBinArrs) (vs := vs) [.values]
    (by decide) addBinArrs_nodup (by decide)
  have hf : addBinArrs.filter (· ∉ [.values]) =
      [.flags, .level, .reason, .trail, .trail_pos, .watch_vec,
        .watch_stk, .phases, .wsort] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_addBin_flags (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        ArrSet h [.values, .level, .reason, .trail, .trail_pos, .watch_vec,
          .watch_stk, .phases, .wsort] vs) := by
  have h1 := ArrSet.carve (h := h) (as := addBinArrs) (vs := vs) [.flags]
    (by decide) addBinArrs_nodup (by decide)
  have hf : addBinArrs.filter (· ∉ [.flags]) =
      [.values, .level, .reason, .trail, .trail_pos, .watch_vec,
        .watch_stk, .phases, .wsort] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_assignUnit_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h assignUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .frame_trail,
          .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := assignUnitArrs) (vs := vs) [.values]
    (by decide) assignUnitArrs_nodup (by decide)
  have hf : assignUnitArrs.filter (· ∉ [.values]) =
      [.flags, .level, .reason, .trail, .trail_pos, .frame_trail,
        .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score] := by decide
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
        (fun idx hi => by
          have := hsame (idx + 1) (by omega)
          rwa [show p' + (idx + 1) = p' + 1 + idx by omega,
               show p + (idx + 1) = p + 1 + idx by omega] at this)
        hrest)
  | p, p', rem + 2, hsame, .large (w0 := w0) (cref := cref) hw0 hw1 hlo hlt href hrest => by
    have h0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at h0
    have h1 := hsame 1 (by omega)
    exact .large (h0.trans hw0) (h1.trans hw1) hlo hlt (hrefs _ href)
      (watchSliceOk_relocate_refs hrefs (p := p + 2) (p' := p' + 2)
        (fun idx hi => by
          have := hsame (idx + 2) (by omega)
          rwa [show p' + (idx + 2) = p' + 2 + idx by omega,
               show p + (idx + 2) = p + 2 + idx by omega] at this)
        hrest)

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
    refine .bin (hs0.trans hp1) hfh hnh hlh heh (ih (p' := p' + 1) ?_ ?_)
    · intro idx hi
      have := hsame (idx + 1) (by omega)
      rwa [show p' + (idx + 1) = p' + 1 + idx by omega,
           show p + (idx + 1) = p + 1 + idx by omega] at this
    · rwa [show p' + 1 + rem = p' + (rem + 1) by omega]
  | @large p rem w cr hp1 hp2 hfl hlh hcr _ ih =>
    have hs0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at hs0
    have hs1 := hsame 1 (by omega)
    refine .large (hs0.trans hp1) (hs1.trans hp2) hfl hlh hcr (ih (p' := p' + 2) ?_ ?_)
    · intro idx hi
      have := hsame (idx + 2) (by omega)
      rwa [show p' + (idx + 2) = p' + 2 + idx by omega,
           show p + (idx + 2) = p + 2 + idx by omega] at this
    · rwa [show p' + 2 + rem = p' + (rem + 2) by omega]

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
    refine .bin (hs0.trans hp1) hfh hnh hlh heh (ih (p' := p' + 1) ?_ ?_ ?_)
    · intro idx hi
      have := hsame (idx + 1) (by omega)
      rwa [show p' + (idx + 1) = p' + 1 + idx by omega,
           show p + (idx + 1) = p + 1 + idx by omega] at this
    · rwa [show p' + 1 + rem = p' + (rem + 1) by omega]
    · rwa [show p' + 1 + rem + 1 = p' + (rem + 1) + 1 by omega]
  | @large p rem w cr hp1 hp2 hfl hlh hcr _ ih =>
    have hs0 := hsame 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at hs0
    have hs1 := hsame 1 (by omega)
    refine .large (hs0.trans hp1) (hs1.trans hp2) hfl hlh hcr (ih (p' := p' + 2) ?_ ?_ ?_)
    · intro idx hi
      have := hsame (idx + 2) (by omega)
      rwa [show p' + (idx + 2) = p' + 2 + idx by omega,
           show p + (idx + 2) = p + 2 + idx by omega] at this
    · rwa [show p' + 2 + rem = p' + (rem + 2) by omega]
    · rwa [show p' + 2 + rem + 1 = p' + (rem + 2) + 1 by omega]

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
  obtain ⟨i, hi, heq⟩ := (ht.vals_false_iff l hlt).mp hfals
  have hcl : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have h0 := ht.level0_sound i hi (by have := ht.lvl_le i hi; omega)
  rwa [heq] at h0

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

public theorem clauseTrailOk_vals_zero_iff {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) :
    vs.values[l]?.getD 0#8 = 0#8 ↔
      ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  constructor
  · intro hz i hi hdv
    have hcases : (vs.trail[i]?.getD 0#32).toNat = l ∨
        (vs.trail[i]?.getD 0#32).toNat = l ^^^ 1 :=
      (litVar_eq_iff _ _).mp hdv
    rcases hcases with heq | heq
    · have h1 := (ht.vals_true_iff l hl).mpr ⟨i, hi, heq⟩; rw [hz] at h1; cases h1
    · have hff := (ht.vals_false_iff l hl).mpr ⟨i, hi, heq⟩; rw [hz] at hff; cases hff
  · intro hnot
    rcases ht.vals_domain l hl with h0 | h1 | hff
    · exact h0
    · obtain ⟨i, hi, heq⟩ := (ht.vals_true_iff l hl).mp h1
      exact absurd (congrArg (· / 2) heq) (hnot i hi)
    · obtain ⟨i, hi, heq⟩ := (ht.vals_false_iff l hl).mp hff
      have := hnot i hi; rw [heq, nat_xor1_div2] at this; exact absurd rfl this

public theorem clauseTrailOk_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat := by
  have hnot := (clauseTrailOk_vals_zero_iff ht hl).mp hun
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
    vals_true_iff := ht.vals_true_iff
    vals_false_iff := ht.vals_false_iff
    lvl_le := ht.lvl_le
    dec_earliest := ht.dec_earliest
    levels_inhabited := ht.levels_inhabited
    level0_sound := ht.level0_sound
    trail_pos_inv := ht.trail_pos_inv
    level0_rsn_none := ht.level0_rsn_none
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
  have hnot_var := (clauseTrailOk_vals_zero_iff ht hlit).mp hun
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hm_bd : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv; omega
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hcl_nat' : h'.cur_level.toNat = 0 := by rw [hcl']; rfl
  have htrl_get : ∀ i < h.trail_end.toNat + 1,
      (vs'.trail[i]?.getD 0#32).toNat =
        if i = h.trail_end.toNat then lit.toNat else (vs.trail[i]?.getD 0#32).toNat := fun i _ => by
    by_cases he : i = h.trail_end.toNat
    · subst he; simp [vs', List.getElem?_set_self (by rw [htrl_len]; exact hte_max)]
    · simp [vs', he, List.getElem?_set_ne (Ne.symm he)]
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 =
        if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
        else vs.values[l]?.getD 0#8 := fun l hl => by
    by_cases hn : l = lit.toNat ^^^ 1
    · subst hn; simp only [↓reduceIte]; dsimp only [vs']
      rw [List.getElem?_set_self (by rw [List.length_set, hvals_len]; omega)]; rfl
    · simp only [hn, ↓reduceIte]
      by_cases hp : l = lit.toNat
      · subst hp; simp only [↓reduceIte]; dsimp only [vs']
        rw [List.getElem?_set_ne (Ne.symm hn), List.getElem?_set_self (by rw [hvals_len]; omega)]
        rfl
      · simp only [hp, ↓reduceIte]; dsimp only [vs']
        rw [List.getElem?_set_ne (Ne.symm hn), List.getElem?_set_ne (Ne.symm hp)]
  refine
    { ext_sound := hcv' ▸ ht.ext_sound
      inconsistent_sound := fun hne => ht.inconsistent_sound (hinc' ▸ hne)
      cur_level_le := by rw [hcl_nat', hte']; omega
      trail_lits_lt := fun i hi => by
        rw [hte'] at hi; rw [hcv', htrl_get i hi]; split
        · exact hlit
        · exact ht.trail_lits_lt i (by omega)
      trail_vars_nodup := fun i j hi hj hdv => by
        rw [hte'] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hdv
        by_cases hie : i = h.trail_end.toNat
        · by_cases hje : j = h.trail_end.toNat
          · exact hie.trans hje.symm
          · simp [hie, hje] at hdv; exact absurd hdv.symm (hnot_var j (by omega))
        · by_cases hje : j = h.trail_end.toNat
          · simp [hie, hje] at hdv; exact absurd hdv (hnot_var i (by omega))
          · simp [hie, hje] at hdv; exact ht.trail_vars_nodup i j (by omega) (by omega) hdv
      vals_domain := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl]
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn]
        · simp only [hn, ↓reduceIte]; by_cases hp : l = lit.toNat
          · simp [hp]
          · simp only [hp, ↓reduceIte]; exact ht.vals_domain l hl
      vals_true_iff := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl, hte']; constructor
        · intro h1; by_cases hn : l = lit.toNat ^^^ 1
          · simp [hn] at h1
          · simp only [hn, ↓reduceIte] at h1; by_cases hp : l = lit.toNat
            · exact ⟨h.trail_end.toNat, by omega, by rw [htrl_get _ (by omega)]; simp [hp]⟩
            · simp only [hp, ↓reduceIte] at h1
              obtain ⟨i, hi, heq⟩ := (ht.vals_true_iff l hl).mp h1
              exact ⟨i, by omega,
                by rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]⟩
        · rintro ⟨i, hi, heq⟩; rw [htrl_get i hi] at heq
          by_cases hie : i = h.trail_end.toNat
          · simp only [hie, ↓reduceIte] at heq; subst heq; simp [Ne.symm hne_lit]
          · simp only [hie, ↓reduceIte] at heq
            have hlv : l / 2 ≠ v := by rw [← heq]; exact hnot_var i (by omega)
            have h1 : l ≠ lit.toNat ^^^ 1 := fun h => hlv (by rw [h, nat_xor1_div2])
            have h2 : l ≠ lit.toNat := fun h => hlv (by rw [h])
            simp only [h1, h2, ↓reduceIte]; exact (ht.vals_true_iff l hl).mpr ⟨i, by omega, heq⟩
      vals_false_iff := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl, hte']; constructor
        · intro h1; by_cases hn : l = lit.toNat ^^^ 1
          · exact ⟨h.trail_end.toNat, by omega, by
              rw [htrl_get _ (by omega)]; simp only [↓reduceIte, hn]; exact (litNeg_litNeg _).symm⟩
          · simp only [hn, ↓reduceIte] at h1; by_cases hp : l = lit.toNat
            · simp [hp] at h1
            · simp only [hp, ↓reduceIte] at h1
              obtain ⟨i, hi, heq⟩ := (ht.vals_false_iff l hl).mp h1
              exact ⟨i, by omega,
                by rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]⟩
        · rintro ⟨i, hi, heq⟩; rw [htrl_get i hi] at heq
          by_cases hie : i = h.trail_end.toNat
          · simp only [hie, ↓reduceIte] at heq
            have hl_eq : l = lit.toNat ^^^ 1 := by
              have h0 := congrArg litNeg heq; have h1 : litNeg (l ^^^ 1) = l := litNeg_litNeg l
              rw [h1] at h0; exact h0.symm
            simp [hl_eq]
          · simp only [hie, ↓reduceIte] at heq
            have hlv : l / 2 ≠ v := by
              have h0 := hnot_var i (by omega); rw [heq] at h0; rwa [nat_xor1_div2] at h0
            have h1 : l ≠ lit.toNat ^^^ 1 := fun h => hlv (by rw [h, nat_xor1_div2])
            have h2 : l ≠ lit.toNat := fun h => hlv (by rw [h])
            simp only [h1, h2, ↓reduceIte]; exact (ht.vals_false_iff l hl).mpr ⟨i, by omega, heq⟩
      lvl_le := fun i hi => by
        rw [hte'] at hi; rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; dsimp only [vs', v]
          rw [List.getElem?_set_self (by rw [hlvl_len]; exact hv_lt)]; simp [hcl_nat']
        · simp only [hie, ↓reduceIte]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
          have := ht.lvl_le i (by omega); rw [show h.cur_level.toNat = 0 by rw [hcl0]; rfl] at this
          omega
      dec_earliest := fun i j hi hj _ hpos => by
        rw [hte'] at hi hj
        have hj_lv : (vs'.level[(vs'.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
          rw [htrl_get j hj]; by_cases hje : j = h.trail_end.toNat
          · subst hje; simp only [↓reduceIte]; dsimp only [vs', v]
            rw [List.getElem?_set_self (by rw [hlvl_len]; exact hv_lt)]; rfl
          · simp only [hje, ↓reduceIte]; dsimp only [vs']
            rw [List.getElem?_set_ne (Ne.symm (hnot_var j (by omega)))]
            have := ht.lvl_le j (by omega)
            rw [show h.cur_level.toNat = 0 by rw [hcl0]; rfl] at this
            omega
        omega
      levels_inhabited := fun L h1 h2 => by omega
      level0_sound := fun i hi _ => by
        rw [hte'] at hi; rw [htrl_get i hi]; split
        · exact hent
        · exact ht.level0_sound i (by omega) (by
            have := ht.lvl_le i (by omega)
            rw [show h.cur_level.toNat = 0 by rw [hcl0]; rfl] at this
            omega)
      trail_pos_inv := fun i hi => by
        rw [hte'] at hi; rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; dsimp only [vs', v]
          rw [List.getElem?_set_self (by rw [htp_len]; exact hv_lt), Option.getD_some,
            bv32_ofNat_toNat hte_32]
        · simp only [hie, ↓reduceIte]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
          exact ht.trail_pos_inv i (by omega)
      level0_rsn_none := fun i hi _ => by
        rw [hte'] at hi; rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; dsimp only [vs', v]
          rw [List.getElem?_set_self (by rw [hrsn_len]; exact hv_lt)]; rfl
        · simp only [hie, ↓reduceIte]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
          exact ht.level0_rsn_none i (by omega) (by
            have := ht.lvl_le i (by omega)
            rw [show h.cur_level.toNat = 0 by rw [hcl0]; rfl] at this
            omega)
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; rw [hte']; exact Nat.le_trans (ht.frame_trail_lt 0 (Nat.zero_le _)) (by omega)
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
    vals_true_iff := hw.vals_true_iff, vals_false_iff := hw.vals_false_iff
    lvl_le := hw.lvl_le, dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited, level0_sound := hw.level0_sound
    trail_pos_inv := hw.trail_pos_inv, level0_rsn_none := hw.level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt }

end LeanQbe.T.Examples.Kissat.Proofs.Clause
