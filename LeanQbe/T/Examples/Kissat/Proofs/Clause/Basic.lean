/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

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

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

public theorem ClauseTrailOk.lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  ht.vals_lvl_le _ (ht.trail_lits_lt i hi) (ht.trail_vals_true i hi)

public theorem ClauseTrailOk.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  ht.vals_level0_sound _ (ht.trail_lits_lt i hi) (ht.trail_vals_true i hi) hl0

public theorem ClauseTrailOk.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  ht.vals_level0_rsn_none _ (ht.trail_lits_lt i hi) (ht.trail_vals_true i hi) hl0

end LeanQbe.T.Examples.Kissat.Spec.Clause

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure BitVec, Literal & Flag Helpers -/

public theorem bv32_shr1_lt {lit : BitVec 32} {nv : Nat} (h : lit.toNat < 2 * nv) :
    (lit >>> 1#32).toNat < nv := by
  rw [bv32_lshr1_toNat]; exact Nat.div_lt_of_lt_mul h

public theorem bv32_tag_bin_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31 - 1) :
    let w := (l &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
      (w &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  intro w
  have hl' : l.toNat < 2 ^ 31 := Nat.lt_trans hl (by decide)
  have hlo : w &&& 0x7FFFFFFF#32 = l := by
    dsimp only [w]; rw [(bv32_lit_lo31_props hl').1]; exact bv32_or_highbit_and_7fffffff hl'
  have hhi : w &&& 0x80000000#32 = 0x80000000#32 := by
    dsimp only [w]
    rw [BitVec.and_or_distrib_right, (bv32_lit_lo31_props hl').2.1, BitVec.zero_or]; rfl
  refine ⟨fun he => ?_, by rw [hhi]; decide, congrArg BitVec.toNat hlo⟩
  have h1 := congrArg (fun x : BitVec 32 => (x &&& 0x7FFFFFFF#32).toNat) he
  rw [hlo] at h1
  exact Nat.ne_of_lt hl h1

public theorem arenaHdrWord_bits (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00800000#32) = 0#32 ∧
    (arenaHdrWord glue red &&& 0x00080000#32) = 0#32 := by
  unfold arenaHdrWord
  let g := if glue > 0x7FFFF#32 then 0x7FFFF#32 else glue
  have hg_lt : g.toNat < 2 ^ 19 := by
    dsimp only [g]
    by_cases hgt : glue > 0x7FFFF#32
    · rw [ite_eq_left hgt]; decide
    · rw [ite_eq_right hgt]
      exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun hlt => hgt (BitVec.lt_def.mpr hlt))
  have hg : g = g &&& 0x7FFFF#32 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (0x7FFFF#32 : BitVec 32).toNat = 2 ^ 19 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hg_lt])
  have hmask : ∀ m : BitVec 32, (0x7FFFF#32 &&& m) = 0#32 → g &&& m = 0#32 := fun m hm => by
    rw [hg, BitVec.and_assoc, hm, BitVec.and_zero]
  cases red <;> exact ⟨by rw [BitVec.and_or_distrib_right, hmask _ rfl]; rfl,
    by rw [BitVec.and_or_distrib_right, hmask _ rfl]; rfl⟩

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

private theorem arrSet_carve1 {h : FullHdr} {as rest : List ArrayFieldTag} {vs : ArrVals}
    (a : ArrayFieldTag) (hnd : as.Nodup) (hm : [a] ⊆ as) (hf : as.filter (· ∉ [a]) = rest) :
    ArrSet h as vs = (arrAtom h a vs ⋆ ArrSet h rest vs) := by
  have h1 := ArrSet.carve (h := h) (as := as) (vs := vs) [a] hm hnd
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  rw [hf, ArrSet.cons, ArrSet.nil, sep_emp] at h1; exact h1

private theorem arrSet_carve2 {h : FullHdr} {as rest : List ArrayFieldTag} {vs : ArrVals}
    (a b : ArrayFieldTag) (hnd : as.Nodup) (hsub : [a, b].Nodup) (hm : [a, b] ⊆ as)
    (hf : as.filter (· ∉ [a, b]) = rest) :
    ArrSet h as vs = (arrAtom h a vs ⋆ arrAtom h b vs ⋆ ArrSet h rest vs) := by
  have h1 := ArrSet.carve (h := h) (as := as) (vs := vs) [a, b] hm hnd hsub
  rw [hf, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at h1; exact h1

private theorem arrSet_carve3 {h : FullHdr} {as rest : List ArrayFieldTag} {vs : ArrVals}
    (a b c : ArrayFieldTag) (hnd : as.Nodup) (hsub : [a, b, c].Nodup) (hm : [a, b, c] ⊆ as)
    (hf : as.filter (· ∉ [a, b, c]) = rest) :
    ArrSet h as vs = (arrAtom h a vs ⋆ arrAtom h b vs ⋆ arrAtom h c vs ⋆ ArrSet h rest vs) := by
  have h1 := ArrSet.carve (h := h) (as := as) (vs := vs) [a, b, c] hm hnd hsub
  rw [hf, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp, ← sep_assoc] at h1
  exact h1

public theorem arrSet_carve_newClause_alloc (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .tmp_lits, .glue_used] vs) :=
  arrSet_carve1 .arena newClauseArrs_nodup (by decide) (by decide)

public theorem arrSet_carve_newClause_flags (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.watch_vec, .arena, .watch_stk, .wsort, .glue_used] vs) :=
  arrSet_carve2 .flags .tmp_lits newClauseArrs_nodup (by decide) (by decide) (by decide)

public theorem arrSet_carve_newClause_copy (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] vs) :=
  arrSet_carve2 .arena .tmp_lits newClauseArrs_nodup (by decide) (by decide) (by decide)

public theorem arrSet_carve_newClause_mark (h : FullHdr) (vs : ArrVals) :
    ArrSet h newClauseArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] vs) :=
  arrSet_carve3 .flags .glue_used .tmp_lits newClauseArrs_nodup (by decide) (by decide) (by decide)

public theorem arrSet_carve_addBin_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) :=
  arrSet_carve1 .values addBinArrs_nodup (by decide) (by decide)

public theorem arrSet_carve_addBin_mark (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
        ArrSet h [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) :=
  arrSet_carve2 .flags .glue_used addBinArrs_nodup (by decide) (by decide) (by decide)

public theorem arrSet_carve_addBin_flags (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        ArrSet h [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) :=
  arrSet_carve1 .flags addBinArrs_nodup (by decide) (by decide)

public theorem arrSet_carve_assignUnit_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h assignUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .frame_trail,
          .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
          .q_prev, .q_next] vs) :=
  arrSet_carve1 .values assignUnitArrs_nodup (by decide) (by decide)

/-! ## 3. Arena Prefix, Rollback & Append Preservation (`Spec.Dense.Base`) -/

private theorem ref_end_le {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar) {r : Nat} (hr : r ∈ arenaClauseRefs ar al) :
    r + 3 + arenaClauseSize ar r ≤ al :=
  Nat.le_trans (ha.refs_wf r hr).2.2.1 (ha.refs_wf r hr).2.2.2.1

private theorem ref_add_lt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar) {r k : Nat} (hr : r ∈ arenaClauseRefs ar al)
    (hk : k < 6) : r + k < al :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk r)
    (Nat.le_trans (Nat.add_le_add_left (ha.refs_wf r hr).2.1 (r + 3)) (ref_end_le ha hr))

private theorem ref_lt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar) {r : Nat} (hr : r ∈ arenaClauseRefs ar al) :
    r < al :=
  Nat.add_zero r ▸ ref_add_lt ha hr (by decide)

private theorem ref_lit_lt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar) {r j : Nat} (hr : r ∈ arenaClauseRefs ar al)
    (hj : j < arenaClauseSize ar r) : r + 3 + j < al :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r + 3)) (ref_end_le ha hr)

private theorem sub_succ_le_of_lt {p t f : Nat} (hpt : p < t) (hf : t - p + 1 ≤ f + 1) :
    t - (p + 1) + 1 ≤ f := by
  have h1 : t - (p + 1) + 1 = t - p :=
    Nat.sub_succ t p ▸ Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hpt)
  rw [h1]; exact Nat.le_of_succ_le_succ hf

private theorem take_drop_eq_of_getElem? {α : Type _} {xs ys : List α} {p q n : Nat}
    (hx : p + n ≤ xs.length) (hy : q + n ≤ ys.length)
    (h : ∀ i < n, xs[p + i]? = ys[q + i]?) :
    (xs.drop p).take n = (ys.drop q).take n := by
  have hlen1 : ((xs.drop p).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hx)]
  have hlen2 : ((ys.drop q).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hy)]
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro i hi1 _
  have hi : i < n := hlen1 ▸ hi1
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  have heq := h i hi
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi p) hx),
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi q) hy)] at heq
  exact Option.some.inj heq

public theorem arenaSkipShrk_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, p ≤ alen → p ≤ arenaSkipShrk ar alen p fuel ∧
      arenaSkipShrk ar alen p fuel ≤ alen := by
  intro p fuel
  induction fuel generalizing p with
  | zero => intro h; dsimp only [arenaSkipShrk]; rw [Nat.min_eq_left h]; exact ⟨Nat.le_refl _, h⟩
  | succ fuel ih =>
    intro h; dsimp only [arenaSkipShrk]
    by_cases hlt : p < alen
    · rw [ite_eq_left hlt]
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne]
        have hb := ih hlt; exact ⟨Nat.le_trans (Nat.le_succ p) hb.1, hb.2⟩
      · rw [ite_eq_right hne]; exact ⟨Nat.le_succ p, hlt⟩
    · rw [ite_eq_right hlt]; exact ⟨h, Nat.le_refl _⟩

public theorem arenaSkipShrk_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat},
      (∀ k, p ≤ k → k < arenaSkipShrk ar1 alen p fuel → ar2[k]? = ar1[k]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel := by
  intro p fuel
  induction fuel generalizing p with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro h; dsimp only [arenaSkipShrk]
    by_cases hpa : p < alen
    · rw [ite_eq_left hpa, ite_eq_left hpa]
      have hp_lt : p < arenaSkipShrk ar1 alen p (fuel + 1) := by
        dsimp only [arenaSkipShrk]; rw [ite_eq_left hpa]
        by_cases hne : ar1[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
        · rw [ite_eq_left hne]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p)
            (arenaSkipShrk_bounds (ar := ar1) (alen := alen) (p := p + 1) (fuel := fuel) hpa).1
        · rw [ite_eq_right hne]; exact Nat.lt_succ_self p
      rw [h p (Nat.le_refl _) hp_lt]
      by_cases hne : ar1[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne, ite_eq_left hne]
        refine ih fun k hk1 hk2 => h k (Nat.le_trans (Nat.le_succ p) hk1) ?_
        dsimp only [arenaSkipShrk]; rw [ite_eq_left hpa, ite_eq_left hne]; exact hk2
      · rw [ite_eq_right hne, ite_eq_right hne]
    · rw [ite_eq_right hpa, ite_eq_right hpa]

public theorem arenaSkipShrk_eq_of_sentinel
    {ar1 ar2 : List (BitVec 32)} {alen alen' t fuel fuel' p : Nat}
    (ht2 : t < alen) (hal : alen ≤ alen') (hsent : ar1[t]? = some 0xFFFFFFFF#32)
    (hhold : ∀ i < alen, ar2[i]? = ar1[i]?) (hp : p ≤ t)
    (hf1 : t - p + 1 ≤ fuel) (hf2 : t - p + 1 ≤ fuel') :
    arenaSkipShrk ar2 alen' p fuel' = arenaSkipShrk ar1 alen p fuel := by
  induction fuel' generalizing fuel p with
  | zero => exact absurd hf2 (Nat.not_succ_le_zero _)
  | succ f' ih =>
    cases fuel with
    | zero => exact absurd hf1 (Nat.not_succ_le_zero _)
    | succ f =>
      have hpa : p < alen := Nat.lt_of_le_of_lt hp ht2
      have hpa' : p < alen' := Nat.lt_of_lt_of_le hpa hal
      dsimp only [arenaSkipShrk]
      rw [ite_eq_left hpa', ite_eq_left hpa, hhold p hpa]
      by_cases hne : ar1[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne, ite_eq_left hne]
        have hp_lt : p < t := Nat.lt_of_le_of_ne hp fun h => by
          subst h; exact hne (by rw [hsent]; rfl)
        exact ih hp_lt (sub_succ_le_of_lt hp_lt hf1) (sub_succ_le_of_lt hp_lt hf2)
      · rw [ite_eq_right hne, ite_eq_right hne]

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (hle : cref + 3 ≤ alen) :
    cref < arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  dsimp only [arenaNextOff]
  rw [ite_eq_right (Nat.not_lt.mpr hle)]
  have hcp : cref < cref + 3 + (ar[cref + 2]?.getD 0#32).toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ _)
  generalize cref + 3 + (ar[cref + 2]?.getD 0#32).toNat = p at hcp ⊢
  by_cases hgt : p > alen
  · rw [ite_eq_left hgt]
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hle, Nat.le_refl _⟩
  · rw [ite_eq_right hgt]
    have hple : p ≤ alen := Nat.le_of_not_lt hgt
    by_cases hsh : (ar[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh]
      have hb := arenaSkipShrk_bounds (ar := ar) (alen := alen) (p := p) (fuel := alen - p) hple
      exact ⟨Nat.lt_of_lt_of_le hcp hb.1, hb.2⟩
    · rw [ite_eq_right hsh]; exact ⟨hcp, hple⟩

private theorem arenaScanRefs_step {ar : List (BitVec 32)} {alen pos fuel : Nat}
    (hle : pos + 3 ≤ alen) :
    arenaScanRefs ar alen pos (fuel + 1) =
      pos :: arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel := by
  dsimp only [arenaScanRefs]; rw [ite_eq_left hle]

public theorem arenaScanRefs_mem_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, r ∈ arenaScanRefs ar alen pos fuel → pos ≤ r ∧ r + 3 ≤ alen := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro pos r h; dsimp only [arenaScanRefs] at h
    by_cases hle : pos + 3 ≤ alen
    · rw [ite_eq_left hle] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨Nat.le_refl _, hle⟩
      · have hb := (arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle).1
        have hr := ih hrest
        exact ⟨Nat.le_trans (Nat.le_of_lt hb) hr.1, hr.2⟩
    · rw [ite_eq_right hle] at h; cases h

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat},
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro pos h
    by_cases hle : pos + 3 ≤ alen
    · rw [arenaScanRefs_step hle, arenaScanRefs_step hle]
      rw [h pos (arenaScanRefs_step hle ▸ List.mem_cons_self)]
      exact congrArg (pos :: ·)
        (ih fun r hr => h r (arenaScanRefs_step hle ▸ List.mem_cons_of_mem _ hr))
    · dsimp only [arenaScanRefs]; rw [ite_eq_right hle, ite_eq_right hle]

public theorem arenaClausesInv_next_extend {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ al')
    (hhold : ∀ i < al, ar'[i]? = ar[i]?) :
    ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al' r = arenaNextOff ar al r := by
  intro r hr
  have hwf := ha.refs_wf r hr
  have hbd : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ al := ref_end_le ha hr
  have ha0 := hhold r (ref_lt ha hr)
  have ha2 := hhold (r + 2) (ref_add_lt ha hr (by decide))
  dsimp only [arenaNextOff]
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans hwf.1 hal)),
    ite_eq_right (Nat.not_lt.mpr hwf.1), ha0, ha2,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_trans hbd hal)), ite_eq_right (Nat.not_lt.mpr hbd)]
  by_cases hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
  · rw [ite_eq_right (fun h => h hshrk), ite_eq_right (fun h => h hshrk)]
  · rw [ite_eq_left hshrk, ite_eq_left hshrk]
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshrk
    have hf1 := Nat.sub_lt_sub_right ht1 ht2
    exact arenaSkipShrk_eq_of_sentinel ht2 hal hsent hhold ht1 hf1
      (Nat.le_trans hf1 (Nat.sub_le_sub_right hal _))

public theorem arenaClauseLits_eq_of_hold {ar1 ar2 : List (BitVec 32)} {r : Nat}
    (hb1 : r + 3 + arenaClauseSize ar1 r ≤ ar1.length)
    (hb2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length)
    (hsz : arenaClauseSize ar2 r = arenaClauseSize ar1 r)
    (hhold : ∀ q < arenaClauseSize ar1 r, ar2[r + 3 + q]? = ar1[r + 3 + q]?) :
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  unfold arenaClauseLits; rw [hsz]
  exact congrArg (List.map BitVec.toNat) (take_drop_eq_of_getElem? (hsz ▸ hb2) hb1 hhold)

private theorem ref_old_props {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hal : al ≤ ar.length) (hal' : al ≤ ar'.length) (hhold : ∀ i < al, ar'[i]? = ar[i]?)
    {r : Nat} (hr : r ∈ arenaClauseRefs ar al) :
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
    arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
    arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
    unfold arenaClauseSize; rw [hhold (r + 2) (ref_add_lt ha hr (by decide))]
  have hgarb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
    unfold arenaClauseGarb arenaHdr; rw [hhold r (ref_lt ha hr)]
  exact ⟨hsz, hgarb, arenaClauseLits_eq_of_hold (Nat.le_trans (ref_end_le ha hr) hal)
    (hsz ▸ Nat.le_trans (ref_end_le ha hr) hal') hsz
    (fun j hj => hhold (r + 3 + j) (ref_lit_lt ha hr hj))⟩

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
  have hold := fun r hr => ref_old_props ha hal hal' hhold (r := r) hr
  refine ⟨hrefs, fun r hr => (hold r hr).2, ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr; rw [hrefs] at hr; rw [hnxt r hr, (hold r hr).1]; exact ha.refs_wf r hr
  · intro r hr hsh; rw [hrefs] at hr
    have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
      unfold arenaHdr at hsh ⊢; rwa [hhold r (ref_lt ha hr)] at hsh
    obtain ⟨t, ht1, ht2, hts⟩ := ha.shrk_term r hr hsh0
    exact ⟨t, by rw [(hold r hr).1]; exact ht1, ht2, by rw [hhold t ht2]; exact hts⟩
  · intro r hr hng l hl; rw [hrefs] at hr
    rw [(hold r hr).2.1] at hng; rw [(hold r hr).2.2] at hl; exact ha.lits_lt r hr hng l hl
  · intro r hr hng; rw [hrefs] at hr
    rw [(hold r hr).2.1] at hng; rw [(hold r hr).2.2]; exact ha.entails r hr hng
  · intro hnd r hr hng; rw [hrefs] at hr
    rw [(hold r hr).2.1] at hng; rw [(hold r hr).2.2]; exact hnd r hr hng

private theorem arenaNextOff_at_end {ar : List (BitVec 32)} {alen sz : Nat}
    (hsz_eq : (ar[alen + 2]?.getD 0#32).toNat = sz) :
    arenaNextOff ar (alen + 3 + sz) alen = alen + 3 + sz := by
  dsimp only [arenaNextOff]
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), hsz_eq, ite_eq_right (Nat.lt_irrefl _)]
  by_cases hsh : (ar[alen]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
  · rw [ite_eq_left hsh, Nat.sub_self]; dsimp only [arenaSkipShrk]; exact Nat.min_self _
  · rw [ite_eq_right hsh]

private theorem arenaScanRefs_append_one_any {ar : List (BitVec 32)} {alen sz : Nat}
    (hsz_eq : (ar[alen + 2]?.getD 0#32).toNat = sz) :
    ∀ {fuel : Nat}, 2 ≤ fuel → arenaScanRefs ar (alen + 3 + sz) alen fuel = [alen] := by
  intro fuel hf
  cases fuel with
  | zero => exact absurd hf (by decide)
  | succ f =>
    cases f with
    | zero => exact absurd hf (by decide)
    | succ f' =>
      rw [arenaScanRefs_step (Nat.le_add_right _ _), arenaNextOff_at_end hsz_eq]
      dsimp only [arenaScanRefs]
      rw [ite_eq_right (Nat.not_le.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 3)))]

private theorem arenaClauseRefs_append_new {F_cur : List (List Nat)} {cv al sz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hsz_eq : (ar'[al + 2]?.getD 0#32).toNat = sz) (hhold : ∀ k < al, ar'[k]? = ar[k]?) :
    arenaClauseRefs ar' (al + 3 + sz) = arenaClauseRefs ar al ++ [al] := by
  have hal_le : al ≤ al + 3 + sz := Nat.le_trans (Nat.le_add_right al 3) (Nat.le_add_right _ sz)
  have hnxt_hold := arenaClausesInv_next_extend ha hal_le hhold
  have hge2 : 2 ≤ 3 + sz := Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_right 3 sz)
  have go : ∀ (fuel pos : Nat), al - pos ≤ fuel →
      (pos = al ∨ (pos + 3 ≤ al ∧
        (∀ r ∈ arenaScanRefs ar al pos fuel,
          arenaNextOff ar al r = al ∨ arenaNextOff ar al r + 3 ≤ al))) →
      (∀ r ∈ arenaScanRefs ar al pos fuel,
        arenaNextOff ar' (al + 3 + sz) r = arenaNextOff ar al r) →
      arenaScanRefs ar' (al + 3 + sz) pos (fuel + (3 + sz)) =
        arenaScanRefs ar al pos fuel ++ [al] := by
    intro fuel; induction fuel with
    | zero =>
      intro pos hfl hpos _
      rcases hpos with rfl | ⟨hle, _⟩
      · dsimp only [arenaScanRefs]; rw [Nat.zero_add, List.nil_append]
        exact arenaScanRefs_append_one_any hsz_eq hge2
      · exact absurd (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hle)) (Nat.not_lt.mpr hfl)
    | succ f ih =>
      intro pos hfl hpos hsub
      rcases hpos with rfl | ⟨hle, hstep_ok⟩
      · dsimp only [arenaScanRefs]
        rw [ite_eq_right (Nat.not_le.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 3))),
          List.nil_append]
        exact arenaScanRefs_append_one_any hsz_eq (Nat.le_trans hge2 (Nat.le_add_left _ _))
      · have hp2 : pos + 3 ≤ al + 3 + sz := Nat.le_trans hle hal_le
        have hmem0 : pos ∈ arenaScanRefs ar al pos (f + 1) :=
          arenaScanRefs_step hle ▸ List.mem_cons_self
        have hb := arenaNextOff_bounds (ar := ar) (alen := al) (cref := pos) hle
        rw [Nat.succ_add f (3 + sz), arenaScanRefs_step hp2, arenaScanRefs_step hle,
          hsub pos hmem0, List.cons_append]
        refine congrArg (pos :: ·) (ih (arenaNextOff ar al pos)
          (Nat.le_of_succ_le_succ
            (Nat.le_trans (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hb.1 hb.2) hb.1) hfl)) ?_ ?_)
        · rcases hstep_ok pos hmem0 with hn | hn3
          · exact Or.inl hn
          · exact Or.inr ⟨hn3, fun r hr =>
              hstep_ok r (arenaScanRefs_step hle ▸ List.mem_cons_of_mem _ hr)⟩
        · exact fun r hr => hsub r (arenaScanRefs_step hle ▸ List.mem_cons_of_mem _ hr)
  unfold arenaClauseRefs
  rw [show arenaScanRefs ar' (al + 3 + sz) 0 (al + 3 + sz) =
      arenaScanRefs ar' (al + 3 + sz) 0 (al + (3 + sz)) from congrArg _ (Nat.add_assoc al 3 sz)]
  rcases ha.len_ok with rfl | h3
  · exact go 0 0 (Nat.le_refl _) (Or.inl rfl) (fun _ h => by cases h)
  · exact go al 0 (Nat.sub_zero al ▸ Nat.le_refl al)
      (Or.inr ⟨Nat.zero_add 3 ▸ h3, fun r hr => (ha.refs_wf r hr).2.2.2.2⟩) hnxt_hold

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
  have hal_le' : al ≤ al' := Nat.le_trans (Nat.le_add_right al 3) (Nat.le_add_right _ len)
  have hnxt_hold := arenaClausesInv_next_extend ha hal_le' hhold
  have hrefs : arenaClauseRefs ar' al' = arenaClauseRefs ar al ++ [al] :=
    arenaClauseRefs_append_new ha hsz hhold
  have hold := fun r hr => ref_old_props ha hal_le (Nat.le_trans hal_le' hal'_le) hhold (r := r) hr
  have hnew_garb : arenaClauseGarb ar' al = false := by
    unfold arenaClauseGarb arenaHdr; rw [hnogarb]; rfl
  have hnew_lits : arenaClauseLits ar' al = (tmp.take len).map BitVec.toNat := by
    unfold arenaClauseLits arenaClauseSize; rw [hsz]
    exact congrArg (List.map BitVec.toNat) (take_drop_eq_of_getElem? (q := 0) hal'_le
      (by rw [Nat.zero_add]; exact htmp_le) fun i hi => by rw [Nat.zero_add]; exact hlits_eq i hi)
  have ha' : ArenaClausesInv F_cur cv al' ar' := by
    refine ⟨Or.inr (Nat.le_trans hge3 (Nat.le_add_left len (al + 3))), ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · have hwf := ha.refs_wf r hr
        rw [hnxt_hold r hr, (hold r hr).1]
        refine ⟨Nat.le_trans hwf.1 hal_le', hwf.2.1, hwf.2.2.1,
          Nat.le_trans hwf.2.2.2.1 hal_le', ?_⟩
        rcases hwf.2.2.2.2 with h1 | h1
        · exact Or.inr (by rw [h1]; exact Nat.le_add_right (al + 3) len)
        · exact Or.inr (Nat.le_trans h1 hal_le')
      · rw [heq, arenaNextOff_at_end hsz, show arenaClauseSize ar' al = len from hsz]
        exact ⟨Nat.le_add_right (al + 3) len, hge3, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩
    · intro r hr hsh; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [hhold r (ref_lt ha hr)] at hsh
        obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
        exact ⟨t, by rw [(hold r hr).1]; exact ht1, Nat.lt_of_lt_of_le ht2 hal_le',
          by rw [hhold t ht2]; exact hsent⟩
      · rw [heq] at hsh; exact absurd hnoshrk hsh
    · intro r hr hng l hl; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · rw [(hold r hr).2.1] at hng; rw [(hold r hr).2.2] at hl; exact ha.lits_lt r hr hng l hl
      · rw [heq, hnew_lits] at hl; exact hlits_lt l hl
    · intro r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | heq
      · rw [(hold r hr).2.1] at hng; rw [(hold r hr).2.2]; exact ha.entails r hr hng
      · rw [heq, hnew_lits]; exact hent
  have hnd' : ArenaVarsNodup al ar → ArenaVarsNodup al' ar' := by
    intro hnd r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | heq
    · rw [(hold r hr).2.1] at hng; rw [(hold r hr).2.2]; exact hnd r hr hng
    · rw [heq, hnew_lits, List.map_map]; exact hnodup
  exact ⟨hrefs, fun r hr => (hold r hr).2, hnew_garb, hnew_lits, ha', hnd'⟩

/-! ## 4. Watch-Slice, Push/Pop & `WatchBinExtendOk` Helpers -/

private theorem idx_shift1 {α : Type _} {a b : List α} {p p' rem : Nat}
    (h : ∀ idx < rem + 1, b[p' + idx]? = a[p + idx]?) :
    ∀ idx < rem, b[p' + 1 + idx]? = a[p + 1 + idx]? := fun idx hi => by
  rw [Nat.add_assoc, Nat.add_comm 1 idx, Nat.add_assoc, Nat.add_comm 1 idx]
  exact h (idx + 1) (Nat.succ_lt_succ hi)

private theorem idx_shift2 {α : Type _} {a b : List α} {p p' rem : Nat}
    (h : ∀ idx < rem + 2, b[p' + idx]? = a[p + idx]?) :
    ∀ idx < rem, b[p' + 2 + idx]? = a[p + 2 + idx]? := fun idx hi => by
  rw [Nat.add_assoc, Nat.add_comm 2 idx, Nat.add_assoc, Nat.add_comm 2 idx]
  exact h (idx + 2) (Nat.add_lt_add_right hi 2)

private theorem add_add_shift (a b c : Nat) : a + c + b = a + (b + c) := by
  rw [Nat.add_assoc, Nat.add_comm c b]

public theorem watchSliceOk_relocate_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit : Nat}
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al') :
    ∀ {p p' rem : Nat},
      (∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?) →
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      WatchSliceOk F_cur cv al' ar' wstk' lit p' rem := by
  intro p p' rem hsame h
  induction h generalizing p' with
  | empty => exact .empty
  | bin hw0 hhi hne hlt hent _ ih =>
    have h0 := hsame 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at h0
    exact .bin (h0.trans hw0) hhi hne hlt hent (ih (idx_shift1 hsame))
  | large hw0 hw1 hlo hlt href _ ih =>
    have h0 := hsame 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at h0
    exact .large (h0.trans hw0) ((hsame 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans hw1)
      hlo hlt (hrefs _ href) (ih (idx_shift2 hsame))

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
  | empty => exact .bin (Nat.add_zero p' ▸ hw0) hhi hne hlt hent .empty
  | @bin p rem w hp1 hfh hnh hlh heh _ ih =>
    have hs0 := hsame 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at hs0
    exact .bin (hs0.trans hp1) hfh hnh hlh heh
      (ih (idx_shift1 hsame) ((add_add_shift p' rem 1).symm ▸ hw0))
  | @large p rem w cr hp1 hp2 hfl hlh hcr _ ih =>
    have hs0 := hsame 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at hs0
    exact .large (hs0.trans hp1) ((hsame 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans hp2)
      hfl hlh hcr (ih (idx_shift2 hsame) ((add_add_shift p' rem 2).symm ▸ hw0))

public theorem watchSliceOk_append_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hsame : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hw1 : wstk'[p' + rem + 1]? = some cref)
    (hlo : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchSliceOk F_cur cv al ar wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty => exact .large (Nat.add_zero p' ▸ hw0) (Nat.add_zero p' ▸ hw1) hlo hlt href .empty
  | @bin p rem w hp1 hfh hnh hlh heh _ ih =>
    have hs0 := hsame 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at hs0
    exact .bin (hs0.trans hp1) hfh hnh hlh heh
      (ih (idx_shift1 hsame) ((add_add_shift p' rem 1).symm ▸ hw0)
        ((add_add_shift p' rem 1).symm ▸ hw1))
  | @large p rem w cr hp1 hp2 hfl hlh hcr _ ih =>
    have hs0 := hsame 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at hs0
    exact .large (hs0.trans hp1) ((hsame 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans hp2)
      hfl hlh hcr (ih (idx_shift2 hsame) ((add_add_shift p' rem 2).symm ▸ hw0)
        ((add_add_shift p' rem 2).symm ▸ hw1))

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
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2)⟩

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
    · exact hcv ▸ hnew23 k (Nat.le_of_not_lt hmid) hk2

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
    refine ⟨hsz ▸ Nat.le_succ _, hsame, fun k hk1 hk2 => ?_⟩
    change k < watchSize wvec' l at hk2; rw [hsz] at hk2
    have hkeq : k = watchSize vs.watch_vec l := Nat.le_antisymm (Nat.le_of_lt_succ hk2) hk1
    subst hkeq; exact ⟨w0, hw0, hhi, hne, hlt, hent⟩
  · obtain ⟨hszl, hpf⟩ := hother l hl hll
    refine ⟨hszl ▸ Nat.le_refl _, hpf, fun _ hk1 hk2 => ?_⟩
    change _ < watchSize wvec' l at hk2; rw [hszl] at hk2
    exact absurd hk2 (Nat.not_lt.mpr hk1)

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
  have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := nat_xor1_lt hlt
  have h1 := (ht.vals_neg_iff l hlt).mp hfals
  have hcl : h.cur_level.toNat = 0 := congrArg BitVec.toNat hcl0
  have hle := ht.vals_lvl_le _ hl1 h1
  rw [hcl] at hle
  exact ht.vals_level0_sound _ hl1 h1 (Nat.le_zero.mp hle)

private theorem unsat_of_unit_pair {F_cur : List (List Nat)} {l : Nat}
    (hpos : (cnfOfClauses F_cur).EntailsClause (cnfClause [l]))
    (hneg : (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) :
    (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  have h1 := CNF.entails_clause_def.mp hpos α hsat
  have h2 := CNF.entails_clause_def.mp hneg α hsat
  rw [← clauseEvalVal_iff] at h1 h2
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at h1 h2
  have hn := evalLitVal_litNeg α l; simp only [litNeg] at hn
  rw [hn, h1] at h2; cases h2

public theorem clauseTrailOk_bin_conflict_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) {a b : Nat} (ha : a < 2 * h.cur_vars.toNat)
    (hb : b < 2 * h.cur_vars.toNat) (hfa : vs.values[a]?.getD 0#8 = 0xFF#8)
    (hfb : vs.values[b]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F_cur).Unsat :=
  unsat_of_unit_pair
    (entails_unit_of_fals hent (clauseTrailOk_false_lit_entailed ht hcl0 ha hfa))
    (clauseTrailOk_false_lit_entailed ht hcl0 hb hfb)

public theorem clauseTrailOk_unit_conflict_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) {l : Nat} (hlt : l < 2 * h.cur_vars.toNat)
    (hfals : vs.values[l]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l])) :
    (cnfOfClauses F_cur).Unsat :=
  unsat_of_unit_pair hent (clauseTrailOk_false_lit_entailed ht hcl0 hlt hfals)

public theorem clauseTrailOk_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hdv
  have htrue := ht.trail_vals_true i hi
  have hcases : (vs.trail[i]?.getD 0#32).toNat = l ∨
      (vs.trail[i]?.getD 0#32).toNat = l ^^^ 1 := (litVar_eq_iff _ _).mp hdv
  rcases hcases with heq | heq
  · rw [heq, hz] at htrue; cases htrue
  · have hff := (ht.vals_neg_iff l hl).mpr (by rwa [← heq])
    rw [hz] at hff; cases hff

public theorem clauseTrailOk_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => ht.trail_vars_nodup i j hi hj heq)
    (fun i hi => Nat.div_lt_of_lt_mul (ht.trail_lits_lt i hi))
    (v := l / 2) (Nat.div_lt_of_lt_mul hl) (clauseTrailOk_vals_zero_not_trail ht hl hun)

public theorem clauseTrailOk_set_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hu : (cnfOfClauses F_cur).Unsat) :
    ClauseTrailOk F0 F_cur (h.set_inconsistent 1#64) vs :=
  { ext_sound := ht.ext_sound, inconsistent_sound := fun _ => hu
    cur_level_le := ht.cur_level_le, trail_lits_lt := ht.trail_lits_lt
    trail_vars_nodup := ht.trail_vars_nodup, vals_domain := ht.vals_domain
    vals_neg_iff := ht.vals_neg_iff, trail_vals_true := ht.trail_vals_true
    vals_pos_on_trail := ht.vals_pos_on_trail, vals_lvl_le := ht.vals_lvl_le
    dec_earliest := ht.dec_earliest, levels_inhabited := ht.levels_inhabited
    vals_level0_sound := ht.vals_level0_sound, trail_pos_inv := ht.trail_pos_inv
    vals_level0_rsn_none := ht.vals_level0_rsn_none, frame_trail_lt := ht.frame_trail_lt
    frame_trail_mono := ht.frame_trail_mono, frame_trail_before_lt := ht.frame_trail_before_lt }

private theorem getElem?_set_ite {α : Type _} {xs : List α} {i j : Nat} {v d : α}
    (hi : i < xs.length) : (xs.set i v)[j]?.getD d = if j = i then v else xs[j]?.getD d := by
  by_cases hj : j = i
  · subst hj; rw [ite_eq_left rfl, List.getElem?_set_self hi]; rfl
  · rw [ite_eq_right hj, List.getElem?_set_ne (Ne.symm hj)]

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
  have hv_lt : v < h.max_vars.toNat := Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hlit) hcv
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hte_lt hcv
  have hte_32 : h.trail_end.toNat < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hte_max hmv) (by decide)
  have hlit_vals : lit.toNat < vs.values.length :=
    hvals_len.symm ▸ Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hcv)
  have hlit1_vals : lit.toNat ^^^ 1 < vs.values.length :=
    hvals_len.symm ▸ Nat.lt_of_lt_of_le (nat_xor1_lt hlit) (Nat.mul_le_mul_left 2 hcv)
  have hcl_nat : h.cur_level.toNat = 0 := congrArg BitVec.toNat hcl0
  have hcl_nat' : h'.cur_level.toNat = 0 := congrArg BitVec.toNat hcl'
  have htrl_get : ∀ i, vs'.trail[i]?.getD 0#32 =
      if i = h.trail_end.toNat then lit else vs.trail[i]?.getD 0#32 :=
    fun _ => getElem?_set_ite (htrl_len.symm ▸ hte_max)
  have hvals_get : ∀ l, vs'.values[l]?.getD 0#8 =
      if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
      else vs.values[l]?.getD 0#8 := fun _ => by
    dsimp only [vs']
    rw [getElem?_set_ite (List.length_set.symm ▸ hlit1_vals), getElem?_set_ite hlit_vals]
  have htrl_lt : ∀ i < h'.trail_end.toNat,
      (vs'.trail[i]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat := fun i hi => by
    rw [hcv', htrl_get i]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hte' ▸ hi) with hi0 | rfl
    · rw [ite_eq_right (Nat.ne_of_lt hi0)]; exact ht.trail_lits_lt i hi0
    · rw [ite_eq_left rfl]; exact hlit
  have htrl_true : ∀ i < h'.trail_end.toNat,
      vs'.values[(vs'.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := fun i hi => by
    rw [htrl_get i, hvals_get]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hte' ▸ hi) with hi0 | rfl
    · rw [ite_eq_right (Nat.ne_of_lt hi0)]
      have hnv := hnot_var i hi0
      have hne1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 :=
        fun he => hnv (he ▸ nat_xor1_div2 lit.toNat)
      have hne2 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun he => hnv (he ▸ rfl)
      rw [ite_eq_right hne1, ite_eq_right hne2]; exact ht.trail_vals_true i hi0
    · rw [ite_eq_left rfl, ite_eq_right hne_lit.symm, ite_eq_left rfl]
  have hvals_old : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat → vs'.values[l]?.getD 0#8 = 1#8 →
      vs.values[l]?.getD 0#8 = 1#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ l / 2 ≠ v := by
    intro l hl hp h1; rw [hvals_get l] at h1
    by_cases hn : l = lit.toNat ^^^ 1
    · rw [ite_eq_left hn] at h1; cases h1
    · rw [ite_eq_right hn, ite_eq_right hp] at h1
      exact ⟨h1, Nat.le_zero.mp (hcl_nat ▸ ht.vals_lvl_le l hl h1),
        fun hdv => ((litVar_eq_iff l lit.toNat).mp hdv).elim hp hn⟩
  have hlvl_zero : ∀ l < 2 * h.cur_vars.toNat, vs'.values[l]?.getD 0#8 = 1#8 →
      (vs'.level[l / 2]?.getD 0#32).toNat = 0 := fun l hl h1 => by
    by_cases hp : l = lit.toNat
    · subst hp; dsimp only [vs', v]; rw [List.getElem?_set_self (hlvl_len.symm ▸ hv_lt)]; rfl
    · obtain ⟨_, hl0, hnv⟩ := hvals_old l hl hp h1
      dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hnv)]; exact hl0
  refine
    { ext_sound := hcv' ▸ ht.ext_sound
      inconsistent_sound := fun hne => ht.inconsistent_sound (hinc' ▸ hne)
      cur_level_le := hcl_nat'.symm ▸ Nat.zero_le _
      trail_lits_lt := htrl_lt
      trail_vars_nodup := fun i j hi hj hdv => by
        rw [htrl_get i, htrl_get j] at hdv
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hte' ▸ hi) with hi0 | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hte' ▸ hj) with hj0 | rfl
        · rw [ite_eq_right (Nat.ne_of_lt hi0), ite_eq_right (Nat.ne_of_lt hj0)] at hdv
          exact ht.trail_vars_nodup i j hi0 hj0 hdv
        · rw [ite_eq_right (Nat.ne_of_lt hi0), ite_eq_left rfl] at hdv
          exact absurd hdv (hnot_var i hi0)
        · rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hj0)] at hdv
          exact absurd hdv.symm (hnot_var j hj0)
        · rfl
      vals_domain := fun l hl => by
        rw [hvals_get l]
        by_cases h1 : l = lit.toNat ^^^ 1
        · rw [ite_eq_left h1]; exact Or.inr (Or.inr rfl)
        · rw [ite_eq_right h1]
          by_cases h2 : l = lit.toNat
          · rw [ite_eq_left h2]; exact Or.inr (Or.inl rfl)
          · rw [ite_eq_right h2]; exact ht.vals_domain l (hcv' ▸ hl)
      vals_neg_iff := fun l hl => by
        rw [hvals_get l, hvals_get (l ^^^ 1)]
        by_cases h1 : l = lit.toNat ^^^ 1
        · subst h1; rw [ite_eq_left rfl, nat_xor1_xor1, ite_eq_right hne_lit.symm, ite_eq_left rfl]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
        · rw [ite_eq_right h1]
          by_cases h2 : l = lit.toNat
          · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
            exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          · have h1' : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun he => h2 (by
              have := congrArg (· ^^^ 1) he; rwa [nat_xor1_xor1, nat_xor1_xor1] at this)
            have h2' : l ^^^ 1 ≠ lit.toNat := fun he => h1 (by
              have := congrArg (· ^^^ 1) he; rwa [nat_xor1_xor1] at this)
            rw [ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']
            exact ht.vals_neg_iff l (hcv' ▸ hl)
      trail_vals_true := htrl_true
      vals_pos_on_trail := fun l hl h1 hpos => by
        rw [hlvl_zero l (hcv' ▸ hl) h1] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
      vals_lvl_le := fun l hl h1 => by rw [hlvl_zero l (hcv' ▸ hl) h1]; exact Nat.zero_le _
      dec_earliest := fun _ j _ hj _ hpos => by
        have h0 := hpos.1
        rw [hlvl_zero _ (hcv' ▸ htrl_lt j hj) (htrl_true j hj)] at h0
        exact False.elim (Nat.lt_irrefl 0 h0)
      levels_inhabited := fun _ h1 h2 => absurd (Nat.le_trans h1 (hcl_nat' ▸ h2)) (by decide)
      vals_level0_sound := fun l hl h1 _ => by
        by_cases hp : l = lit.toNat
        · subst hp; exact hent
        · obtain ⟨h1', hl0, _⟩ := hvals_old l (hcv' ▸ hl) hp h1
          exact ht.vals_level0_sound l (hcv' ▸ hl) h1' hl0
      trail_pos_inv := fun i hi => by
        rw [htrl_get i]; dsimp only [vs']
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hte' ▸ hi) with hi0 | rfl
        · rw [ite_eq_right (Nat.ne_of_lt hi0), List.getElem?_set_ne (Ne.symm (hnot_var i hi0))]
          exact ht.trail_pos_inv i hi0
        · rw [ite_eq_left rfl, List.getElem?_set_self (htp_len.symm ▸ hv_lt), Option.getD_some,
            bv32_ofNat_toNat hte_32]
      vals_level0_rsn_none := fun l hl h1 _ => by
        by_cases hp : l = lit.toNat
        · subst hp; dsimp only [vs', v]; rw [List.getElem?_set_self (hrsn_len.symm ▸ hv_lt)]; rfl
        · obtain ⟨h1', hl0, hnv⟩ := hvals_old l (hcv' ▸ hl) hp h1
          dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hnv)]
          exact ht.vals_level0_rsn_none l (hcv' ▸ hl) h1' hl0
      frame_trail_lt := fun L hL => by
        have h0 : L = 0 := Nat.le_zero.mp (hcl_nat' ▸ hL); subst h0; exact Nat.zero_le _
      frame_trail_mono := fun L1 L2 h12 h2 => by
        have h2' : L2 = 0 := Nat.le_zero.mp (hcl_nat' ▸ h2); subst h2'
        have h1' : L1 = 0 := Nat.le_zero.mp h12; subst h1'; exact Nat.le_refl _
      frame_trail_before_lt := fun _ h1 h2 => absurd (Nat.le_trans h1 (hcl_nat' ▸ h2)) (by decide) }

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

private theorem awlp_step_bin {wstk : List (BitVec 32)} {p rem : Nat}
    (hf : (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    arenaWatchLargePairs wstk p (rem + 1) = arenaWatchLargePairs wstk (p + 1) rem := by
  conv => lhs; unfold arenaWatchLargePairs
  rw [ite_eq_right hf]

private theorem awlp_step_one {wstk : List (BitVec 32)} {p : Nat}
    (hf : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    arenaWatchLargePairs wstk p 1 = [] := by
  conv => lhs; unfold arenaWatchLargePairs
  rw [ite_eq_left hf]

private theorem awlp_step_large {wstk : List (BitVec 32)} {p rem : Nat}
    (hf : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    arenaWatchLargePairs wstk p (rem + 2) =
      (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) :: arenaWatchLargePairs wstk (p + 2) rem := by
  conv => lhs; unfold arenaWatchLargePairs
  rw [ite_eq_left hf]

private theorem arenaWatchLargePairs_binTail {wstk : List (BitVec 32)} :
    ∀ {p d : Nat},
      (∀ k < d, ∃ w0 : BitVec 32, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32) →
      arenaWatchLargePairs wstk p d = [] := by
  intro p d
  induction d generalizing p with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    obtain ⟨w0, hp, hf⟩ := h 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at hp
    rw [awlp_step_bin (by rw [hp]; exact hf)]
    exact ih fun k hk => by
      rw [Nat.add_assoc, Nat.add_comm 1 k]; exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem arenaWatchLargePairs_of_watchSlice_binExtend
    {F_cur : List (List Nat)} {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p p' rem d : Nat},
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      (∀ k, rem ≤ k → k < rem + d →
        ∃ w0 : BitVec 32, wstk'[p' + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32) →
      arenaWatchLargePairs wstk' p' (rem + d) = arenaWatchLargePairs wstk p rem := by
  intro p p' rem d h
  induction h generalizing p' with
  | empty =>
    intro _ htail
    rw [Nat.zero_add] at htail ⊢
    exact arenaWatchLargePairs_binTail fun k hk => htail k (Nat.zero_le _) hk
  | @bin p rem w0 hp0 hf _ _ _ _ ih =>
    intro hpre htail
    have hp0' := (Nat.add_zero p' ▸ Nat.add_zero p ▸ hpre 0 (Nat.zero_lt_succ _)).trans hp0
    rw [Nat.add_right_comm rem 1 d, awlp_step_bin (by rw [hp0']; exact hf),
      awlp_step_bin (by rw [hp0]; exact hf)]
    exact ih (idx_shift1 hpre) fun k hk1 hk2 => by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
      exact htail (k + 1) (Nat.succ_le_succ hk1) (Nat.add_right_comm rem 1 d ▸ Nat.succ_lt_succ hk2)
  | @large p rem w0 cref hp0 hp1 hf _ _ _ ih =>
    intro hpre htail
    have hp0' := (Nat.add_zero p' ▸ Nat.add_zero p ▸ hpre 0 (Nat.zero_lt_succ _)).trans hp0
    have hp1' := (hpre 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans hp1
    rw [Nat.add_right_comm rem 2 d, awlp_step_large (by rw [hp0']; exact hf),
      awlp_step_large (by rw [hp0]; exact hf), hp0, hp1, hp0', hp1']
    exact congrArg ((w0, cref) :: ·) (ih (idx_shift2 hpre) fun k hk1 hk2 => by
      rw [Nat.add_assoc, Nat.add_comm 2 k]
      exact htail (k + 2) (Nat.add_le_add_right hk1 2)
        (Nat.add_right_comm rem 2 d ▸ Nat.add_lt_add_right hk2 2))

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
    rw [← Nat.add_sub_of_le hsz_le]
    exact arenaWatchLargePairs_of_watchSlice_binExtend (hwat.slices l hl0) hpre fun k hk1 hk2 => by
      obtain ⟨w0, hw0, hhf, _⟩ := hbin k hk1 (Nat.add_sub_of_le hsz_le ▸ hk2)
      exact ⟨w0, hw0, hhf⟩
  have h0 := hdw (hdm ▸ hdm') l hl0
  rw [har, hal, hcv, heq_p]
  exact ⟨h0.1, fun pr hmem =>
    have hp := h0.2 pr hmem
    ⟨hp.1, hp.2.1, fun ho' hng => hp.2.2 (hoom ho') hng⟩⟩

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

private theorem arenaWatchLargePairs_eq {w1 w2 : List (BitVec 32)} :
    ∀ (rem p1 p2 : Nat),
      (∀ k < rem, w1[p1 + k]? = w2[p2 + k]?) →
      arenaWatchLargePairs w1 p1 rem = arenaWatchLargePairs w2 p2 rem := by
  suffices ∀ n rem p1 p2, rem ≤ n →
      (∀ k < rem, w1[p1 + k]? = w2[p2 + k]?) →
      arenaWatchLargePairs w1 p1 rem = arenaWatchLargePairs w2 p2 rem from
    fun rem p1 p2 h => this rem rem p1 p2 (Nat.le_refl _) h
  intro n; induction n with
  | zero => intro rem _ _ hle _; rw [Nat.le_zero.mp hle]; rfl
  | succ n ih =>
    intro rem p1 p2 hle h
    cases rem with
    | zero => rfl
    | succ rem' =>
      have h0 := h 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, Nat.add_zero] at h0
      by_cases hf : (w2[p2]?.getD 0#32 &&& 0x80000000#32) = 0#32
      · cases rem' with
        | zero => rw [awlp_step_one (by rw [h0]; exact hf), awlp_step_one hf]
        | succ rem'' =>
          rw [awlp_step_large (by rw [h0]; exact hf), awlp_step_large hf, h0,
            h 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))]
          exact congrArg (_ :: ·) (ih rem'' (p1 + 2) (p2 + 2)
            (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle)) (idx_shift2 h))
      · rw [awlp_step_bin (by rw [h0]; exact hf), awlp_step_bin hf]
        exact ih rem' (p1 + 1) (p2 + 1) (Nat.le_of_succ_le_succ hle) (idx_shift1 h)

private theorem arenaWatchLargePairs_append_pair {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 cref : BitVec 32}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk[p + rem]? = some w0) (hw1 : wstk[p + rem + 1]? = some cref)
    (hf : (w0 &&& 0x80000000#32) = 0#32) :
    arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)] := by
  induction hs with
  | empty =>
    rw [Nat.add_zero] at hw0 hw1
    rw [awlp_step_large (by rw [hw0]; exact hf), hw0, hw1]; rfl
  | @bin p0 r0 wb hp0 hfb _ _ _ _ ih =>
    rw [Nat.add_right_comm r0 1 2,
      awlp_step_bin (p := p0) (rem := r0 + 2) (by rw [hp0]; exact hfb),
      awlp_step_bin (p := p0) (rem := r0) (by rw [hp0]; exact hfb)]
    exact ih ((add_add_shift p0 r0 1).symm ▸ hw0) ((add_add_shift p0 r0 1).symm ▸ hw1)
  | @large p0 r0 wl cl hp0 hp1 hfl _ _ _ ih =>
    rw [Nat.add_right_comm r0 2 2,
      awlp_step_large (p := p0) (rem := r0 + 2) (by rw [hp0]; exact hfl),
      awlp_step_large (p := p0) (rem := r0) (by rw [hp0]; exact hfl), hp0, hp1]
    exact congrArg ((wl, cl) :: ·)
      (ih ((add_add_shift p0 r0 2).symm ▸ hw0) ((add_add_shift p0 r0 2).symm ▸ hw1))

private theorem arenaLargeSrch_prefix_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' : List (BitVec 32)} (har : ArenaClausesInv F_cur cv al ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hpre : ∀ k < al, ar'[k]? = ar[k]?) {ref : Nat} (href : ref ∈ arenaClauseRefs ar al)
    (hng : ((ar'[ref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false) :
    2 ≤ (ar'[ref + 1]?.getD 0#32).toNat ∧
    (ar'[ref + 1]?.getD 0#32).toNat < (ar'[ref + 2]?.getD 0#32).toNat := by
  rw [hpre ref (ref_lt har href)] at hng
  rw [hpre (ref + 1) (ref_add_lt har href (by decide)),
    hpre (ref + 2) (ref_add_lt har href (by decide))]
  exact hsrch ref href hng

private theorem watchLargePair_prefix_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' : List (BitVec 32)} {refs' : List Nat} {oom oom' : BitVec 64} {cv' l : Nat}
    (har : ArenaClausesInv F_cur cv al ar) (hcv : cv' = cv) (hoom : oom' = oom)
    (hpre : ∀ k < al, ar'[k]? = ar[k]?) (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ refs')
    {pr : BitVec 32 × BitVec 32}
    (hp : pr.1.toNat < 2 * cv ∧ pr.2.toNat ∈ arenaClauseRefs ar al ∧
      (oom = 0#64 → ((ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
        (ar[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
        (ar[pr.2.toNat + 4]?.getD 0#32).toNat = l)) :
    pr.1.toNat < 2 * cv' ∧ pr.2.toNat ∈ refs' ∧
      (oom' = 0#64 → ((ar'[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
        (ar'[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
        (ar'[pr.2.toNat + 4]?.getD 0#32).toNat = l) := by
  refine ⟨hcv ▸ hp.1, hrefs _ hp.2.1, fun ho hng => ?_⟩
  rw [hpre pr.2.toNat (ref_lt har hp.2.1)] at hng
  rw [hpre (pr.2.toNat + 3) (ref_add_lt har hp.2.1 (by decide)),
    hpre (pr.2.toNat + 4) (ref_add_lt har hp.2.1 (by decide))]
  exact hp.2.2 (hoom ▸ ho) hng

private theorem newClauseLarge_append_watchOk {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {l : Nat} {other c32 : BitVec 32}
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hslice : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
    (h0 : arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena h.oom
      h.cur_vars.toNat l (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l)))
    (hcv : h'.cur_vars = h.cur_vars) (hoom : h'.oom = h.oom)
    (hpre_ar : ∀ k < h.arena_len.toNat, vs'.arena[k]? = vs.arena[k]?)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat ++ [h.arena_len.toNat])
    (hc32 : c32.toNat = h.arena_len.toNat)
    (hsz : watchSize vs'.watch_vec l = watchSize vs.watch_vec l + 2)
    (hpre_w : ∀ i < watchSize vs.watch_vec l,
      vs'.watch_stk[watchOff vs'.watch_vec l + i]? = vs.watch_stk[watchOff vs.watch_vec l + i]?)
    (hw0 : vs'.watch_stk[watchOff vs'.watch_vec l + watchSize vs.watch_vec l]? =
      some (other &&& 0x7FFFFFFF#32))
    (hw1 : vs'.watch_stk[watchOff vs'.watch_vec l + watchSize vs.watch_vec l + 1]? = some c32)
    (hother_lt : other.toNat < 2 * h.cur_vars.toNat)
    (hother31 : other.toNat < 2 ^ 31)
    (hslot : (vs'.arena[h.arena_len.toNat + 3]?.getD 0#32).toNat = l ∨
      (vs'.arena[h.arena_len.toNat + 4]?.getD 0#32).toNat = l) :
    arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena h'.oom
      h'.cur_vars.toNat l (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l)) := by
  have hrefs_sub : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat := fun r hr =>
    hrefs.symm ▸ List.mem_append.mpr (Or.inl hr)
  have hslice_pre := watchSliceOk_relocate_refs hrefs_sub hpre_w hslice
  have heq_pre := arenaWatchLargePairs_eq _ _ _ hpre_w
  have hlo := bv32_lit_lo31_props hother31
  rw [hsz, arenaWatchLargePairs_append_pair hslice_pre hw0 hw1 hlo.2.1, heq_pre]
  refine ⟨?_, fun pr hpr => ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨h0.1,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy => ?_⟩
    obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_singleton.mp hmem with rfl
    rintro rfl
    obtain ⟨pr, hp, heq⟩ := List.mem_map.mp hx
    exact Nat.ne_of_lt (ref_lt har (h0.2 pr hp).2.1) (heq.trans hc32)
  · rcases List.mem_append.mp hpr with hpr | hpr
    · exact watchLargePair_prefix_step har (congrArg BitVec.toNat hcv) hoom hpre_ar hrefs_sub
        (h0.2 pr hpr)
    · rcases List.mem_singleton.mp hpr with rfl
      refine ⟨hcv ▸ hlo.1.symm ▸ hother_lt,
        hrefs.symm ▸ List.mem_append.mpr (Or.inr (hc32.symm ▸ List.mem_singleton_self _)),
        fun _ _ => hc32.symm ▸ hslot⟩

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
  have har'_l : vs'.arena.length = h'.arena_cap.toNat := hpost.ok.arr_lens .arena (by decide)
  rcases hpost.ret with rfl | rfl
  · have hal' := hal_fail rfl
    have har_len : h.arena_len.toNat ≤ vs.arena.length :=
      har_l.symm ▸ hcap ▸ hal' ▸ hpost.ok.arena_len_le
    have har'_len : h.arena_len.toNat ≤ vs'.arena.length :=
      har'_l.symm ▸ hal' ▸ hpost.ok.arena_len_le
    have hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat :=
      hal'.symm ▸ (arenaClausesInv_rollback har har_len har'_len hpost.arena_prefix).1
    refine ⟨fun ref href hng => arenaLargeSrch_prefix_step har hsrch hpost.arena_prefix
        (hrefs ▸ href) hng, fun hdm' l hl => ?_⟩
    have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
    have hfw := hpost.on_fail_watches rfl l hl0
    have heq_p : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l) := hfw.1.symm ▸ arenaWatchLargePairs_eq _ _ _ hfw.2
    have h0 := hdw (hdm ▸ hdm') l hl0
    rw [heq_p]
    exact ⟨h0.1, fun pr hpr => watchLargePair_prefix_step har (congrArg BitVec.toNat hcv) hoom
      hpost.arena_prefix (fun _ hr => hrefs.symm ▸ hr) (h0.2 pr hpr)⟩
  · obtain ⟨_, hnew_mem, _, hnew_lits⟩ := hpost.on_ok rfl
    have htmp_l : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
    have htmp_len : len.toNat ≤ vs.tmp_lits.length := htmp_l.symm ▸ htmp.len_le
    have hwf_new := hpost.ok.arena.refs_wf h.arena_len.toNat hnew_mem
    have hal'_eq : h'.arena_len.toNat = h.arena_len.toNat + 3 + len.toNat := hal_ok rfl
    have hsz_le : arenaClauseSize vs'.arena h.arena_len.toNat ≤ len.toNat :=
      Nat.le_of_add_le_add_left (hal'_eq ▸ Nat.le_trans hwf_new.2.2.1 hwf_new.2.2.2.1)
    have hsz_ge : len.toNat ≤ arenaClauseSize vs'.arena h.arena_len.toNat := by
      have hlen_lits := congrArg List.length hnew_lits
      rw [arenaClauseLits, List.length_map, List.length_map, List.length_take, List.length_take,
        Nat.min_eq_left htmp_len] at hlen_lits
      exact hlen_lits ▸ Nat.min_le_left _ _
    have hsz_new : (vs'.arena[h.arena_len.toNat + 2]?.getD 0#32).toNat = len.toNat :=
      Nat.le_antisymm hsz_le hsz_ge
    have hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat ++ [h.arena_len.toNat] :=
      hal'_eq.symm ▸ arenaClauseRefs_append_new har hsz_new hpost.arena_prefix
    have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena := by
      intro ref href hng
      rw [hrefs, List.mem_append, List.mem_singleton] at href
      rcases href with href | rfl
      · exact arenaLargeSrch_prefix_step har hsrch hpost.arena_prefix href hng
      · rw [hpost.on_ok_srch rfl, hsz_new]
        exact ⟨Nat.le_refl 2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hge3⟩
    refine ⟨hsrch', fun hdm' l hl => ?_⟩
    have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
    have h0 := hdw (hdm ▸ hdm') l hl0
    have hw_on := hpost.on_ok_watches rfl
    let a := vs.tmp_lits[0]?.getD 0#32
    let b := vs.tmp_lits[1]?.getD 0#32
    let c32 := BitVec.setWidth 32 h.arena_len
    have hal_lt32 : h.arena_len.toNat < 2 ^ 32 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans
        (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ len.toNat))
        (hal'_eq ▸ hpost.ok.arena_len_le)) hpost.ok.arena_cap_lt) (by decide)
    have hc32_eq : c32.toNat = h.arena_len.toNat := bv64_setWidth32_toNat hal_lt32
    obtain ⟨hlits_lt, _, _⟩ := htmp.on_ge2 (Nat.le_trans (by decide : 2 ≤ 3) hge3)
    have htmp_lt : ∀ q < len.toNat, (vs.tmp_lits[q]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
      fun q hq => hlits_lt _ (List.mem_map.mpr ⟨vs.tmp_lits[q]?.getD 0#32,
        List.mem_take_iff_getElem.mpr ⟨q, Nat.lt_min.mpr ⟨hq, Nat.lt_of_lt_of_le hq htmp_len⟩, by
          rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hq htmp_len)]; rfl⟩, rfl⟩)
    have ha_lt : a.toNat < 2 * h.cur_vars.toNat :=
      htmp_lt 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hge3)
    have hb_lt : b.toNat < 2 * h.cur_vars.toNat :=
      htmp_lt 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hge3)
    have hnew_ar_eq : ∀ q < len.toNat,
        (vs'.arena[h.arena_len.toNat + 3 + q]?.getD 0#32).toNat =
          (vs.tmp_lits[q]?.getD 0#32).toNat := fun q hq => by
      have hthis := congrArg (·[q]?) hnew_lits
      have har_q : h.arena_len.toNat + 3 + q < vs'.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _)
          (har'_l.symm ▸ hal'_eq ▸ hpost.ok.arena_len_le)
      have hq_tmp : q < vs.tmp_lits.length := Nat.lt_of_lt_of_le hq htmp_len
      have hq_sz : q < arenaClauseSize vs'.arena h.arena_len.toNat := by
        unfold arenaClauseSize; rwa [hsz_new]
      rw [arenaClauseLits, List.getElem?_map, List.getElem?_map, List.getElem?_take,
        List.getElem?_take, ite_eq_left hq_sz, ite_eq_left hq, List.getElem?_drop,
        List.getElem?_eq_getElem har_q, List.getElem?_eq_getElem hq_tmp,
        Option.map_some, Option.map_some] at hthis
      rw [List.getElem?_eq_getElem har_q, List.getElem?_eq_getElem hq_tmp]
      exact Option.some.inj hthis
    have hcv_29 : h.cur_vars.toNat < 2 * dimacsBound :=
      Nat.lt_of_le_of_lt (hcv ▸ hpost.ok.cur_vars_le) hpost.ok.max_vars_lt
    have hlt31 : ∀ {x : BitVec 32}, x.toNat < 2 * h.cur_vars.toNat → x.toNat < 2 ^ 31 :=
      fun hx => Nat.lt_trans hx (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hcv_29 (by decide : 0 < 2)) (by decide))
    by_cases hla : l = a.toNat
    · subst hla
      exact newClauseLarge_append_watchOk har (hwat.slices a.toNat ha_lt) h0 hcv hoom
        hpost.arena_prefix hrefs hc32_eq hw_on.1 hw_on.2.1 hw_on.2.2.1 hw_on.2.2.2.1
        hb_lt (hlt31 hb_lt) (Or.inl (hnew_ar_eq 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hge3)))
    · by_cases hlb : l = b.toNat
      · subst hlb
        exact newClauseLarge_append_watchOk har (hwat.slices b.toNat hb_lt) h0 hcv hoom
          hpost.arena_prefix hrefs hc32_eq hw_on.2.2.2.2.1 hw_on.2.2.2.2.2.1
          hw_on.2.2.2.2.2.2.1 hw_on.2.2.2.2.2.2.2.1 ha_lt (hlt31 ha_lt)
          (Or.inr (hnew_ar_eq 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hge3)))
      · obtain ⟨hsz, hpre⟩ := hw_on.2.2.2.2.2.2.2.2 l hl0 hla hlb
        have heq_p : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l) =
            arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
              (watchSize vs.watch_vec l) := hsz.symm ▸ arenaWatchLargePairs_eq _ _ _ hpre
        rw [heq_p]
        exact ⟨h0.1, fun pr hpr => watchLargePair_prefix_step har (congrArg BitVec.toNat hcv) hoom
          hpost.arena_prefix (fun _ hr => hrefs.symm ▸ List.mem_append.mpr (Or.inl hr))
          (h0.2 pr hpr)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Clause
