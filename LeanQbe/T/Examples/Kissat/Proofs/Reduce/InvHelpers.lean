/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic

/-!
# Shared Pure Invariant & Arena Helpers for `Proofs.Reduce` (`Proofs.Reduce.InvHelpers`)

Pure arena-scan, BitVec header-mask, `markReasonsEff`, `setHdrKeep`, `markGarb`, header-update,
and `Spec.Reduce` ↔ `Spec.Compact` / `Spec.Dense` witness-bridge lemmas (`0` `Proof.*` imports,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-! ## 1. Pure BitVec Header-Mask Helpers -/

public theorem bv32_lt_highbit_iff (r : BitVec 32) :
    r.toNat < 0x80000000 ↔ (r &&& 0x80000000#32) = 0#32 := by
  have hlt := r.isLt
  have hmsb : ∀ k : Fin 32, (0x80000000#32 : BitVec 32).getLsbD k.1 = decide (k.1 = 31) := by
    decide
  have htb : r.getLsbD 31 = decide (0x80000000 ≤ r.toNat) := by
    change r.toNat.testBit 31 = decide (0x80000000 ≤ r.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : 0x80000000 ≤ r.toNat
    · have : r.toNat / 2 ^ 31 = 1 := by omega
      simp [this, h]
    · have : r.toNat / 2 ^ 31 = 0 := by omega
      simp [this, h]
  constructor
  · intro hr
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmsb ⟨i, hi⟩]
    by_cases hi31 : i = 31
    · subst hi31; rw [htb]; simp [show ¬ 0x80000000 ≤ r.toNat by omega]
    · simp [hi31]
  · intro heq
    have h31 := congrArg (fun x : BitVec 32 => x.getLsbD 31) heq
    rw [BitVec.getLsbD_and, hmsb ⟨31, by omega⟩, BitVec.getLsbD_zero, htb] at h31
    simp at h31; omega

public theorem bv32_or_pres_of_disj {w upd bits : BitVec 32} (hu : upd &&& bits = 0#32) :
    ((w ||| upd) &&& bits) = (w &&& bits) := by
  rw [BitVec.and_or_distrib_right, hu, BitVec.or_zero]

public theorem bv32_mask_pres_of_disj {w m bits upd : BitVec 32}
    (hm : m &&& bits = 0#32) (hu : upd &&& ~~~m = 0#32) :
    (((w &&& ~~~m) ||| upd) &&& bits) = (w &&& bits) := by
  apply BitVec.eq_of_getElem_eq; intro k hk
  have hmk := congrArg (·[k]) hm
  have huk := congrArg (·[k]) hu
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
    at hmk huk ⊢
  cases hwk : w[k] <;> cases hbk : bits[k] <;> cases hmk' : m[k] <;> cases huk' : upd[k] <;>
    simp_all

public theorem bv32_bit21_clear_pres (w : BitVec 32) :
    ((w &&& ~~~0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) := by
  constructor
  · rw [BitVec.and_assoc,
      show (~~~0x00200000#32 &&& 0x00080000#32 : BitVec 32) = 0x00080000#32 from by decide]
  · rw [BitVec.and_assoc,
      show (~~~0x00200000#32 &&& 0x00800000#32 : BitVec 32) = 0x00800000#32 from by decide]

public theorem bv32_bit21_or_pres (w : BitVec 32) :
    ((w ||| 0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00200000#32) ≠ 0#32 := by
  refine ⟨bv32_or_pres_of_disj (by decide), bv32_or_pres_of_disj (by decide), ?_⟩
  intro h0
  have h21 := congrArg (fun x : BitVec 32 => x.getLsbD 21) h0
  simp at h21

public theorem bv32_bit19_or_pres (w : BitVec 32) :
    ((w ||| 0x00080000#32) &&& 0x00200000#32) = (w &&& 0x00200000#32) ∧
    ((w ||| 0x00080000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w ||| 0x00080000#32) &&& 0x00080000#32) ≠ 0#32 := by
  refine ⟨bv32_or_pres_of_disj (by decide), bv32_or_pres_of_disj (by decide), ?_⟩
  intro h0
  have h19 := congrArg (fun x : BitVec 32 => x.getLsbD 19) h0
  simp at h19

public theorem bv32_norsn_of_and_280000 {x : BitVec 32} (hx : (x &&& 0x00280000#32) = 0#32) :
    (x &&& 0x00200000#32) = 0#32 := by
  have h21 : (x &&& 0x00280000#32)[21] = false := by rw [hx]; decide
  have hb : (0x00280000#32 : BitVec 32)[21] = true := by decide
  simp only [BitVec.getElem_and, hb, Bool.and_true] at h21
  ext i hi
  by_cases hi21 : i = 21
  · subst hi21; simp [h21]
  · have hz : (0x00200000#32 : BitVec 32)[i] = false := by revert i hi hi21; decide
    simp [BitVec.getElem_and, hz]

private theorem bv32_shl27_and_07FFFFFF (y : BitVec 32) :
    (y <<< (27 : Nat)) &&& 0x07FFFFFF#32 = 0#32 := by
  ext i hi
  by_cases hlt : i < 27
  · simp [BitVec.getElem_and, BitVec.getElem_shiftLeft, hlt]
  · have hm0 : (0x07FFFFFF#32 : BitVec 32)[i] = false := by revert i hi hlt; decide
    simp [BitVec.getElem_and, hm0]

public theorem bv32_usage_dec_pres (x y : BitVec 32) :
    let w' := (x &&& 0x07FFFFFF#32) ||| (y <<< (27 : Nat))
    (w' &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    (w' &&& 0x00800000#32) = (x &&& 0x00800000#32) ∧
    (w' &&& 0x00200000#32) = (x &&& 0x00200000#32) := by
  have h_eq : (~~~(0xF8000000#32 : BitVec 32)) = 0x07FFFFFF#32 := by decide
  have hu : (y <<< (27 : Nat)) &&& ~~~(0xF8000000#32 : BitVec 32) = 0#32 := by
    rw [h_eq]; exact bv32_shl27_and_07FFFFFF y
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h_eq] using bv32_mask_pres_of_disj (w := x) (m := 0xF8000000#32)
      (bits := 0x00080000#32) (by decide) hu
  · simpa only [h_eq] using bv32_mask_pres_of_disj (w := x) (m := 0xF8000000#32)
      (bits := 0x00800000#32) (by decide) hu
  · simpa only [h_eq] using bv32_mask_pres_of_disj (w := x) (m := 0xF8000000#32)
      (bits := 0x00200000#32) (by decide) hu

public theorem bv32_noshrk_of_and_C00000 {x : BitVec 32} (hx : (x &&& 0x00C00000#32) = 0#32) :
    (x &&& 0x00800000#32) = 0#32 := by
  have h23 : (x &&& 0x00C00000#32)[23] = false := by rw [hx]; decide
  have hb : (0x00C00000#32 : BitVec 32)[23] = true := by decide
  simp only [BitVec.getElem_and, hb, Bool.and_true] at h23
  ext i hi
  by_cases hi23 : i = 23
  · subst hi23; simp [h23]
  · have hz : (0x00800000#32 : BitVec 32)[i] = false := by revert i hi hi23; decide
    simp [BitVec.getElem_and, hz]

/-! ## 2. Pure Arena Scan & Clause-Slice Helpers -/

public theorem arenaSkipShrk_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel p : Nat}, p ≤ alen →
      p ≤ arenaSkipShrk ar alen p fuel ∧ arenaSkipShrk ar alen p fuel ≤ alen
  | 0, _, hp => by unfold arenaSkipShrk; simp [Nat.min_eq_left hp, hp]
  | fuel + 1, p, hp => by
    unfold arenaSkipShrk; split
    · rename_i hlt; split
      · have ih := arenaSkipShrk_bounds (ar := ar) (alen := alen) (fuel := fuel) (p := p + 1)
          (by omega)
        omega
      · omega
    · omega

public theorem arenaSkipShrk_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel p : Nat},
      (∀ k, p ≤ k → k < arenaSkipShrk ar1 alen p fuel → ar2[k]? = ar1[k]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel
  | 0, _, _ => rfl
  | fuel + 1, p, heq => by
    unfold arenaSkipShrk; split
    · rename_i hlt
      have hb := arenaSkipShrk_bounds (ar := ar1) (alen := alen) (fuel := fuel)
        (p := p + 1) (by omega)
      have h0 : p < arenaSkipShrk ar1 alen p (fuel + 1) := by
        unfold arenaSkipShrk; simp only [hlt, ↓reduceIte]; split <;> omega
      have hpk : ar2[p]? = ar1[p]? := heq p (Nat.le_refl p) h0
      simp only [hpk]; split
      · rename_i hne
        refine arenaSkipShrk_congr (fuel := fuel) (p := p + 1) fun k hk1 hk2 =>
          heq k (by omega) (by
            unfold arenaSkipShrk
            simp only [hlt, hne, ↓reduceIte, ne_eq, not_false_eq_true]; exact hk2)
      · rfl
    · rfl

public theorem arenaSkipShrk_hits_sentinel {ar : List (BitVec 32)} {alen t : Nat} :
    ∀ {fuel p : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → alen - p ≤ fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32
  | 0, _, _, _, _, hfl => by omega
  | fuel + 1, p, hpt, hta, hsent, hfl => by
    have hlt : p < alen := by omega
    unfold arenaSkipShrk; simp only [hlt, ↓reduceIte]
    split
    · rename_i hne
      have hne_pt : p ≠ t := by
        intro heq; subst heq; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4⟩ := arenaSkipShrk_hits_sentinel (ar := ar) (alen := alen)
        (t := t) (fuel := fuel) (p := p + 1) (by omega) hta hsent (by omega)
      exact ⟨t0, by omega, h2, h3, h4⟩
    · rename_i hnot
      have hget : ar[p]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
        Classical.byContradiction fun hn => hnot hn
      by_cases hpe : p = t
      · subst hpe; exact ⟨p, Nat.le_refl p, Nat.le_refl p, rfl, hsent⟩
      · have hsome : ar[p]? = some 0xFFFFFFFF#32 := by
          cases hgp : ar[p]? with
          | none =>
            have : t < ar.length := by
              cases hgt : ar[t]? with
              | none => simp [hgt] at hsent
              | some _ => exact (List.getElem?_eq_some_iff.mp hgt).1
            exact absurd (List.getElem?_eq_none_iff.mp hgp) (by omega)
          | some w => simp [hgp] at hget; simp [hget]
        exact ⟨p, Nat.le_refl p, by omega, rfl, hsome⟩

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (hle : cref + 3 ≤ alen) :
    cref < arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  unfold arenaNextOff
  have hnot1 : ¬ (cref + 3 > alen) := by omega
  simp only [hnot1, ↓reduceIte]
  split
  · omega
  · rename_i hnot2; split
    · have hb := arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (fuel := alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat))
        (p := cref + 3 + (ar[cref + 2]?.getD 0#32).toNat) (by omega)
      omega
    · omega

public theorem arenaNextOff_eq_of_no_shrk {ar : List (BitVec 32)} {alen cref : Nat}
    (h3 : cref + 3 + arenaClauseSize ar cref ≤ alen)
    (hnosh : (arenaHdr ar cref &&& 0x00800000#32) = 0#32) :
    arenaNextOff ar alen cref = cref + 3 + arenaClauseSize ar cref := by
  unfold arenaClauseSize at h3 ⊢
  unfold arenaHdr at hnosh
  unfold arenaNextOff
  have h1 : ¬ (cref + 3 > alen) := by omega
  have h2 : ¬ (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen) := by omega
  simp only [h1, h2, hnosh, ↓reduceIte, ne_eq, not_true_eq_false]

public theorem arenaNextOff_congr_block {ar1 ar2 : List (BitVec 32)} {alen cref : Nat}
    (h0 : ar2[cref]? = ar1[cref]?) (h2 : ar2[cref + 2]? = ar1[cref + 2]?)
    (hpad : ∀ k, cref + 3 + (ar1[cref + 2]?.getD 0#32).toNat ≤ k →
      k < arenaNextOff ar1 alen cref → ar2[k]? = ar1[k]?) :
    arenaNextOff ar2 alen cref = arenaNextOff ar1 alen cref := by
  unfold arenaNextOff; split
  · rfl
  · rename_i hnot; simp only [h0, h2]; split
    · rfl
    · split
      · rename_i hle_p hshrk
        refine arenaSkipShrk_congr fun k hk1 hk2 => hpad k hk1 ?_
        unfold arenaNextOff
        simp only [hnot, ↓reduceIte, hle_p, hshrk, ne_eq, not_false_eq_true]; exact hk2
      · rfl

public theorem arenaNextOff_hits_sentinel {ar : List (BitVec 32)} {alen r t : Nat}
    (hr3 : r + 3 ≤ alen) (hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32)
    (ht1 : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t) (ht2 : t < alen)
    (hsent : ar[t]? = some 0xFFFFFFFF#32) :
    let nxt := arenaNextOff ar alen r
    ∃ t0, r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t0 ∧ t0 ≤ t ∧ nxt = t0 + 1 ∧
      ar[t0]? = some 0xFFFFFFFF#32 := by
  have hnot1 : ¬ (r + 3 > alen) := by omega
  have hnot2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) := by omega
  unfold arenaNextOff
  simp only [hnot1, hnot2, hshrk, ↓reduceIte, ne_eq, not_false_eq_true]
  exact arenaSkipShrk_hits_sentinel ht1 ht2 hsent (by omega)

public theorem arenaScanRefs_mem_self {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat}, alen - pos ≤ fuel → pos + 3 ≤ alen →
      pos ∈ arenaScanRefs ar alen pos fuel
  | 0, _, _, _ => by omega
  | _ + 1, _, _, hp => by unfold arenaScanRefs; simp [hp]

public theorem arenaScanRefs_mem_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, r ∈ arenaScanRefs ar alen pos fuel → pos ≤ r ∧ r + 3 ≤ alen
  | 0, _, _, hr => by unfold arenaScanRefs at hr; simp at hr
  | fuel + 1, pos, r, hr => by
    unfold arenaScanRefs at hr; split at hr
    · rename_i hle
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact ⟨Nat.le_refl _, hle⟩
      · have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
        have ih := arenaScanRefs_mem_bounds hr'
        omega
    · simp at hr

public theorem arenaScanRefs_disjoint {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r1 r2 : Nat},
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, h1, _, _ => by unfold arenaScanRefs at h1; simp at h1
  | fuel + 1, pos, r1, r2, h1, h2, hlt => by
    unfold arenaScanRefs at h1 h2; split at h1
    · rename_i hle; simp only [hle, ↓reduceIte, List.mem_cons] at h1 h2
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · omega
      · exact (arenaScanRefs_mem_bounds h2').1
      · have hb1 := arenaScanRefs_mem_bounds h1'; omega
      · exact arenaScanRefs_disjoint h1' h2' hlt
    · simp at h1

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat},
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | 0, _, _ => rfl
  | fuel + 1, pos, heq => by
    unfold arenaScanRefs; split
    · rename_i hle
      have hpos : pos ∈ arenaScanRefs ar1 alen pos (fuel + 1) := by
        unfold arenaScanRefs; simp [hle]
      rw [heq pos hpos]
      congr 1
      refine arenaScanRefs_congr fun r hr => heq r ?_
      unfold arenaScanRefs; simp [hle, hr]
    · rfl

public theorem arenaClauseRefs_zero_mem {F_cur : List (List Nat)} {h : FullHdr}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur h ar) (hpos : 0 < h.arena_len.toNat) :
    0 ∈ arenaClauseRefs h ar := by
  have h3 : 0 + 3 ≤ h.arena_len.toNat := by
    rcases ha.len_ok with h0 | hle <;> omega
  exact arenaScanRefs_mem_self (by omega) h3

private theorem arenaScanRefs_next_mem_aux {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat},
      (∀ q ∈ arenaScanRefs ar alen pos fuel,
        arenaNextOff ar alen q = alen ∨ arenaNextOff ar alen q + 3 ≤ alen) →
      alen - pos ≤ fuel → r ∈ arenaScanRefs ar alen pos fuel →
      arenaNextOff ar alen r = alen ∨
        arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel
  | 0, _, _, _, _, hr => by unfold arenaScanRefs at hr; simp at hr
  | fuel + 1, pos, r, hloc, hfl, hr => by
    unfold arenaScanRefs at hloc hr ⊢
    split at hr
    · rename_i hpos
      simp only [hpos, ↓reduceIte] at hloc ⊢
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr_tail
      · rcases hloc r List.mem_cons_self with heq | h3
        · exact Or.inl heq
        · right; apply List.mem_cons_of_mem
          have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r) hpos
          exact arenaScanRefs_mem_self (by omega) h3
      · have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hpos
        rcases arenaScanRefs_next_mem_aux
            (fun q hq => hloc q (List.mem_cons_of_mem _ hq)) (by omega) hr_tail with
          heq | hin
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hin)
    · simp at hr

public theorem arenaClauseRefs_next_mem {F_cur : List (List Nat)} {h : FullHdr}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur h ar) {r : Nat}
    (hr : r ∈ arenaClauseRefs h ar) :
    arenaNextOff ar h.arena_len.toNat r = h.arena_len.toNat ∨
      arenaNextOff ar h.arena_len.toNat r ∈ arenaClauseRefs h ar :=
  arenaScanRefs_next_mem_aux (fun q hq => (ha.refs_wf q hq).2.2.2.2) (Nat.sub_le _ _) hr

public theorem arenaClauseLits_eq_of_hold {ar1 ar2 : List (BitVec 32)} {r : Nat}
    (_hbd1 : r + 3 + arenaClauseSize ar1 r ≤ ar1.length)
    (_hbd2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length)
    (hsz : arenaClauseSize ar2 r = arenaClauseSize ar1 r)
    (hlit : ∀ j < arenaClauseSize ar1 r, ar2[r + 3 + j]? = ar1[r + 3 + j]?) :
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  unfold arenaClauseLits
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases hj : j < arenaClauseSize ar1 r
  · rw [hsz, List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
      List.getElem?_drop, List.getElem?_drop]
    exact hlit j hj
  · simp only [hsz, List.getElem?_take, hj, ↓reduceIte]

public theorem arenaClauseLits_set_outside {ar : List (BitVec 32)} {cref r : Nat} {v : BitVec 32}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length)
    (hdisj : r + 3 + arenaClauseSize ar r ≤ cref ∨ cref + 3 ≤ r) :
    arenaClauseSize (ar.set cref v) r = arenaClauseSize ar r ∧
    arenaClauseLits (ar.set cref v) r = arenaClauseLits ar r := by
  have hsz : arenaClauseSize (ar.set cref v) r = arenaClauseSize ar r := by
    unfold arenaClauseSize
    rcases hdisj with h1 | h2 <;> rw [List.getElem?_set_ne (by omega)]
  refine ⟨hsz, arenaClauseLits_eq_of_hold hbd (by simp [hsz, hbd]) hsz fun j hj => ?_⟩
  rcases hdisj with h1 | h2 <;> exact List.getElem?_set_ne (by omega)

/-! ## 3. `SparseWatchesInv` & `LastLearnedWf` Transport -/

public theorem sparseWatchSliceOk_congr {F_cur : List (List Nat)} {h1 h2 : FullHdr}
    {ar1 ar2 wstk : List (BitVec 32)} {lit : Nat}
    (hcv : h2.cur_vars = h1.cur_vars)
    (hrefs : ∀ r, r ∈ arenaClauseRefs h1 ar1 → r ∈ arenaClauseRefs h2 ar2) :
    ∀ {p rem : Nat},
      SparseWatchSliceOk F_cur h1 ar1 wstk lit p rem →
      SparseWatchSliceOk F_cur h2 ar2 wstk lit p rem
  | _, _, .empty => .empty
  | _, _, .bin h1' h2' h3' h4' h5' hr =>
    .bin h1' h2' h3' (hcv ▸ h4') h5' (sparseWatchSliceOk_congr hcv hrefs hr)
  | _, _, .large h1' h2' h3' h4' h5' hr =>
    .large h1' h2' h3' h4' (hrefs _ h5') (sparseWatchSliceOk_congr hcv hrefs hr)

public theorem sparseWatchesInv_congr {F_cur : List (List Nat)} {h1 h2 : FullHdr}
    {ar1 ar2 wvec wstk : List (BitVec 32)}
    (hcv : h2.cur_vars = h1.cur_vars) (hwl : h2.wlen = h1.wlen)
    (hrefs : ∀ r, r ∈ arenaClauseRefs h1 ar1 → r ∈ arenaClauseRefs h2 ar2)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs h2 ar2) ar2)
    (hlp : ∀ l < 2 * h2.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs h2 ar2) ar2 h2.oom h2.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hw : SparseWatchesInv F_cur h1 ar1 wvec wstk) :
    SparseWatchesInv F_cur h2 ar2 wvec wstk :=
  { bounds := fun l hl => hwl ▸ hw.bounds l (hcv ▸ hl)
    pos_off := fun l hl => hw.pos_off l (hcv ▸ hl)
    disjoint := fun l1 l2 h1' h2' => hw.disjoint l1 l2 (hcv ▸ h1') (hcv ▸ h2')
    no_sentinel := fun l hl => hw.no_sentinel l (hcv ▸ hl)
    slices := fun l hl => sparseWatchSliceOk_congr hcv hrefs (hw.slices l (hcv ▸ hl))
    srch_ok := hsrch
    large_pairs_ok := hlp }

public theorem lastLearnedWf_congr {h1 h2 : FullHdr} {ar1 ar2 ll : List (BitVec 32)}
    (hrefs : ∀ r, r ∈ arenaClauseRefs h1 ar1 → r ∈ arenaClauseRefs h2 ar2)
    (hll : LastLearnedWf h1 ar1 ll) : LastLearnedWf h2 ar2 ll := by
  intro i hi
  rcases hll i hi with h1' | h2'
  · exact Or.inl h1'
  · exact Or.inr (hrefs _ h2')

/-! ## 4. Header-Field Update Preservation (`ReduceSparseCoreInvW`, Lengths, `ReasonsMarked`) -/

/-- Any header update preserving the core cursor/mode fields preserves `ReduceSparseCoreInvW`. -/
public theorem reduceSparseCoreInvW_with_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hinc : h'.inconsistent = h.inconsistent)
    (hdm : h'.dense_mode = h.dense_mode) (hoom : h'.oom = h.oom) :
    ReduceSparseCoreInvW F0 F_cur h' vs := by
  have hrefs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  have harena : ArenaClausesInv F_cur h' vs.arena :=
    { len_ok := hal ▸ hc.arena.len_ok
      refs_wf := fun r hr => by rw [hrefs] at hr; rw [hal]; exact hc.arena.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [hrefs] at hr; rw [hal]; exact hc.arena.shrk_term r hr hsh
      lits_lt := fun r hr hng => by
        rw [hrefs] at hr; rw [hcv]; exact hc.arena.lits_lt r hr hng
      entails := fun r hr hng => by
        rw [hrefs] at hr; exact hc.arena.entails r hr hng }
  exact
    { ext_sound := hcv ▸ hc.ext_sound
      inconsistent_sound := hinc ▸ hc.inconsistent_sound
      dense_zero := hdm.trans hc.dense_zero
      arena := harena
      arena_nodup := fun r hr hng => hc.arena_nodup r (hrefs ▸ hr) hng
      watches := sparseWatchesInv_congr hcv hwl (fun r hr => hrefs ▸ hr)
        (hrefs ▸ hc.watches.srch_ok)
        (fun l hl => by simpa only [hrefs, hcv, hoom] using hc.watches.large_pairs_ok l (hcv ▸ hl))
        hc.watches
      last_learned := lastLearnedWf_congr (fun r hr => hrefs ▸ hr) hc.last_learned
      cur_level_le := hcl ▸ hte ▸ hc.cur_level_le
      trail_lits_lt := hte ▸ hcv ▸ hc.trail_lits_lt
      trail_vars_nodup := hte ▸ hc.trail_vars_nodup
      vals_domain := hcv ▸ hc.vals_domain
      vals_neg_iff := hcv ▸ hc.vals_neg_iff
      trail_vals_true := hte ▸ hc.trail_vals_true
      vals_pos_on_trail := hcv ▸ hte ▸ hc.vals_pos_on_trail
      vals_lvl_le := hcv ▸ hcl ▸ hc.vals_lvl_le
      dec_earliest := hte ▸ hc.dec_earliest
      levels_inhabited := hcl ▸ hte ▸ hc.levels_inhabited
      vals_level0_sound := hcv ▸ hc.vals_level0_sound
      trail_pos_inv := hte ▸ hc.trail_pos_inv
      vals_level0_rsn_none := hcv ▸ hc.vals_level0_rsn_none
      frame_trail_lt := hcl ▸ hte ▸ hc.frame_trail_lt
      frame_trail_mono := hcl ▸ hc.frame_trail_mono
      frame_trail_before_lt := hcl ▸ hc.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        rw [hte] at hidx
        have hrs := hc.reason_inv idx hidx hne
        dsimp only at hrs ⊢
        by_cases hb : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hb] at hrs ⊢; rw [hcv]; exact hrs
        · rw [ite_eq_right hb] at hrs ⊢; rw [hrefs]; exact hrs
      reason_lit_mem := hte ▸ hc.reason_lit_mem }

public theorem reducePurgeLengthsOk_with_hdr {h h' : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) (hcfg : h.CfgEq h')
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) :
    ReducePurgeLengthsOk h' vs := by
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  exact
    { max_vars_lt := hmx ▸ hl.max_vars_lt
      arena_cap_lt := hac ▸ hl.arena_cap_lt
      wcap_lt := hwc ▸ hl.wcap_lt
      delayed_cap_lt := hdc ▸ hl.delayed_cap_lt
      scratch_cap_lt := hsc ▸ hl.scratch_cap_lt
      cur_vars_le := hcv ▸ hmx ▸ hl.cur_vars_le
      arena_len_le := hal ▸ hac ▸ hl.arena_len_le
      wlen_le := hwl ▸ hwc ▸ hl.wlen_le
      trail_end_le := hte ▸ hcv ▸ hl.trail_end_le
      propagated_le := hpr ▸ hte ▸ hl.propagated_le
      values_len := hmx ▸ hl.values_len
      flags_len := hmx ▸ hl.flags_len
      level_len := hmx ▸ hl.level_len
      reason_len := hmx ▸ hl.reason_len
      trail_len := hmx ▸ hl.trail_len
      trail_pos_len := hmx ▸ hl.trail_pos_len
      frame_trail_len := hmx ▸ hl.frame_trail_len
      watch_vec_len := hmx ▸ hl.watch_vec_len
      arena_len_arr := hac ▸ hl.arena_len_arr
      watch_stk_len := hwc ▸ hl.watch_stk_len
      phases_len := hmx ▸ hl.phases_len
      phases_target_len := hmx ▸ hl.phases_target_len
      phases_best_len := hmx ▸ hl.phases_best_len
      heap_len_arr := hmx ▸ hl.heap_len_arr
      pos_len := hmx ▸ hl.pos_len
      q_prev_len := hmx ▸ hl.q_prev_len
      q_next_len := hmx ▸ hl.q_next_len
      q_stamp_len := hmx ▸ hl.q_stamp_len
      wsort_len := hmx ▸ hl.wsort_len
      score_len := hmx ▸ hl.score_len
      glue_used_len := hl.glue_used_len
      last_learned_len := hl.last_learned_len
      delayed_len_arr := hdc ▸ hl.delayed_len_arr
      scratch_buf_len := hsc ▸ hl.scratch_buf_len }

public theorem reduceLengthsOk_with_hdr {h h' : FullHdr} {vs : ArrVals}
    (hl : ReduceLengthsOk h vs) (hcfg : h.CfgEq h')
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) (hel : h'.extend_len = h.extend_len) :
    ReduceLengthsOk h' vs := by
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hbv : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  exact
    { toReducePurgeLengthsOk :=
        reducePurgeLengthsOk_with_hdr hl.toReducePurgeLengthsOk hcfg hcv hal hwl hte hpr
      red_cap_lt := hrc ▸ hl.red_cap_lt
      extend_cap_lt := hec ▸ hl.extend_cap_lt
      extend_len_le := hel ▸ hec ▸ hl.extend_len_le
      mv_le_max := hmv ▸ hmx ▸ hl.mv_le_max
      bva_cap_eq := hbv ▸ hmx ▸ hmv ▸ hl.bva_cap_eq
      frame_dec_len := hmx ▸ hl.frame_dec_len
      walk_best_len := hmx ▸ hl.walk_best_len
      work_stk1_len := hmx ▸ hl.work_stk1_len
      work_stk2_len := hmx ▸ hl.work_stk2_len
      red_refs_len := hrc ▸ hl.red_refs_len
      extend_stk_len := hec ▸ hl.extend_stk_len }

public theorem reducePurgeLengthsOk_set_arena {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) {ar' : List (BitVec 32)}
    (har : ar'.length = vs.arena.length) :
    ReducePurgeLengthsOk h (vs.set .arena ar') :=
  { hl with arena_len_arr := har.trans hl.arena_len_arr }

public theorem reduceLengthsOk_set_arena {h : FullHdr} {vs : ArrVals}
    (hl : ReduceLengthsOk h vs) {ar' : List (BitVec 32)}
    (har : ar'.length = vs.arena.length) :
    ReduceLengthsOk h (vs.set .arena ar') :=
  { toReducePurgeLengthsOk := reducePurgeLengthsOk_set_arena hl.toReducePurgeLengthsOk har
    red_cap_lt := hl.red_cap_lt
    extend_cap_lt := hl.extend_cap_lt
    extend_len_le := hl.extend_len_le
    mv_le_max := hl.mv_le_max
    bva_cap_eq := hl.bva_cap_eq
    frame_dec_len := hl.frame_dec_len
    walk_best_len := hl.walk_best_len
    work_stk1_len := hl.work_stk1_len
    work_stk2_len := hl.work_stk2_len
    red_refs_len := hl.red_refs_len
    extend_stk_len := hl.extend_stk_len }

public theorem reduceLengthsOk_set_red_scratch {h : FullHdr} {vs : ArrVals}
    (hl : ReduceLengthsOk h vs) {rr' sb' : List (BitVec 32)}
    (hrr : rr'.length = vs.red_refs.length) (hsb : sb'.length = vs.scratch_buf.length) :
    ReduceLengthsOk h ((vs.set .red_refs rr').set .scratch_buf sb') :=
  { toReducePurgeLengthsOk :=
      { hl.toReducePurgeLengthsOk with
        scratch_buf_len := hsb.trans hl.scratch_buf_len }
    red_cap_lt := hl.red_cap_lt
    extend_cap_lt := hl.extend_cap_lt
    extend_len_le := hl.extend_len_le
    mv_le_max := hl.mv_le_max
    bva_cap_eq := hl.bva_cap_eq
    frame_dec_len := hl.frame_dec_len
    walk_best_len := hl.walk_best_len
    work_stk1_len := hl.work_stk1_len
    work_stk2_len := hl.work_stk2_len
    red_refs_len := hrr.trans hl.red_refs_len
    extend_stk_len := hl.extend_stk_len }

/-! ## 5. Single-Header Update (`setHdrKeep` & `markGarb`) Preservation -/

/-- Updating `vs.arena[cref]` while keeping `PH_GARB` and `PH_SHRK` preserves `arenaClauseRefs`,
all clause sizes/garb/literals, and `ReduceSparseCoreInvW`. -/
public theorem setHdrKeep_preserves_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har_len_eq : vs.arena.length = h.arena_cap.toNat)
    (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs h vs.arena) (w' : BitVec 32)
    (hgarb : (w' &&& 0x00080000#32) = (arenaHdr vs.arena cref &&& 0x00080000#32))
    (hshrk : (w' &&& 0x00800000#32) = (arenaHdr vs.arena cref &&& 0x00800000#32)) :
    let vs' := vs.set .arena (vs.arena.set cref w')
    arenaClauseRefs h vs'.arena = arenaClauseRefs h vs.arena ∧
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r) ∧
    ReduceSparseCoreInvW F0 F_cur h vs' := by
  intro vs'
  have hvs'_ar : vs'.arena = vs.arena.set cref w' := rfl
  have hcref_wf := hc.arena.refs_wf cref href
  have hcref_lt : cref < vs.arena.length := by omega
  have ha_cref : vs'.arena[cref]? = some w' := by
    rw [hvs'_ar]; exact List.getElem?_set_self hcref_lt
  have hne_out : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      (r + 3 + arenaClauseSize vs.arena r ≤ cref ∧
        arenaNextOff vs.arena h.arena_len.toNat r ≤ cref) ∨
      (cref + 3 ≤ arenaNextOff vs.arena h.arena_len.toNat cref ∧
        arenaNextOff vs.arena h.arena_len.toNat cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdj := arenaScanRefs_disjoint hr href hlt
      exact Or.inl ⟨by have := (hc.arena.refs_wf r hr).2.2.1; omega, hdj⟩
    · exact Or.inr ⟨by omega, arenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff vs'.arena h.arena_len.toNat r =
        arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr; rw [hvs'_ar]; by_cases hrc : r = cref
    · subst r
      have h2eq : (vs.arena.set cref w')[cref + 2]? = vs.arena[cref + 2]? :=
        List.getElem?_set_ne (by omega)
      have h1 : ¬ (cref + 3 > h.arena_len.toNat) := by omega
      have h2 : ¬ (cref + 3 + (vs.arena[cref + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
        unfold arenaClauseSize at hcref_wf; omega
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2eq, h2, List.getElem?_set_self hcref_lt, Option.getD_some,
        hshrk, show arenaHdr vs.arena cref = vs.arena[cref]?.getD 0#32 from rfl]
      split
      · exact arenaSkipShrk_congr fun i hi _ => List.getElem?_set_ne (by omega)
      · rfl
    · refine arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc)) ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (hc.arena.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
      · intro i _ _
        rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · have := (hc.arena.refs_wf r hr).2.2.1; exact List.getElem?_set_ne (by omega)
  have hrefs : arenaClauseRefs h vs'.arena = arenaClauseRefs h vs.arena :=
    arenaScanRefs_congr hnxt
  have hcl_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r := fun r hr => by
    have hrwf := hc.arena.refs_wf r hr
    have hbd : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by omega
    rw [hvs'_ar]
    by_cases hrc : r = cref
    · subst r
      have hsz : arenaClauseSize (vs.arena.set cref w') cref = arenaClauseSize vs.arena cref := by
        unfold arenaClauseSize; rw [List.getElem?_set_ne (by omega)]
      refine ⟨hsz, by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_set_self hcref_lt, Option.getD_some, hgarb]; rfl,
        arenaClauseLits_eq_of_hold hbd (by simp [hsz, hbd]) hsz fun j _ =>
          List.getElem?_set_ne (by omega)⟩
    · have hout : r + 3 + arenaClauseSize vs.arena r ≤ cref ∨ cref + 3 ≤ r := by
        rcases hne_out r hr hrc with ⟨h1, _⟩ | ⟨h3, h2⟩ <;> omega
      have hls := arenaClauseLits_set_outside (v := w') hbd hout
      exact ⟨hls.1,
        by unfold arenaClauseGarb arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)],
        hls.2⟩
  have harena' : ArenaClausesInv F_cur h vs'.arena := by
    refine ⟨hc.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have h0 := hc.arena.refs_wf r hr
      rw [hnxt r hr, (hcl_eq r hr).1]; exact h0
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold arenaHdr at hsh ⊢; rwa [ha_cref, Option.getD_some, hshrk] at hsh
        · unfold arenaHdr at hsh ⊢
          rw [hvs'_ar, List.getElem?_set_ne (Ne.symm hrc)] at hsh; exact hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := hc.arena.shrk_term r hr hsh0
      have hget_r : vs.arena[r]? = some (arenaHdr vs.arena r) := by
        have : r < vs.arena.length := by have := (hc.arena.refs_wf r hr).1; omega
        unfold arenaHdr; rw [List.getElem?_eq_getElem this, Option.getD_some]
      obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := arenaNextOff_hits_sentinel
        (hc.arena.refs_wf r hr).1 (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have ht0_ne : t0 ≠ cref := by
        by_cases hrc : r = cref
        · subst r; omega
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := (hc.arena.refs_wf r hr).2.1; omega
      have hnxt_le := (hc.arena.refs_wf r hr).2.2.2.1
      exact ⟨t0, by rw [(hcl_eq r hr).1]; exact ht0_lo, by omega,
        by rw [hvs'_ar, List.getElem?_set_ne ht0_ne.symm]; exact ht0_sent⟩
    · intro r hr hng l hl; rw [hrefs] at hr
      rw [(hcl_eq r hr).2.1] at hng; rw [(hcl_eq r hr).2.2] at hl
      exact hc.arena.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      rw [(hcl_eq r hr).2.1] at hng; rw [(hcl_eq r hr).2.2]; exact hc.arena.entails r hr hng
  have hnodup' : ArenaVarsNodup h vs'.arena := fun r hr hng => by
    rw [hrefs] at hr
    rw [(hcl_eq r hr).2.1] at hng; rw [(hcl_eq r hr).2.2]
    exact hc.arena_nodup r hr hng
  have hvs'_rsn : vs'.reason = vs.reason := rfl
  have hvs'_trl : vs'.trail = vs.trail := rfl
  refine ⟨hrefs, hcl_eq, { hc with
    arena := harena'
    arena_nodup := hnodup'
    watches := sparseWatchesInv_congr rfl rfl (fun r hr => hrefs ▸ hr)
      (fun r hr hng => by
        rw [hrefs] at hr; have heq := (hcl_eq r hr).2.1
        unfold arenaClauseGarb arenaHdr at heq
        have hng0 : ((arenaHdr vs.arena r &&& 0x00080000#32) != 0#32) = false := by
          unfold arenaHdr; rw [← heq]; exact hng
        have h12 : vs'.arena[r + 1]? = vs.arena[r + 1]? ∧
            vs'.arena[r + 2]? = vs.arena[r + 2]? := by
          by_cases hrc : r = cref
          · subst r; exact ⟨by rw [hvs'_ar, List.getElem?_set_ne (by omega)],
              by rw [hvs'_ar, List.getElem?_set_ne (by omega)]⟩
          · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
            · have := (hc.arena.refs_wf r hr).2.1
              exact ⟨by rw [hvs'_ar, List.getElem?_set_ne (by omega)],
                by rw [hvs'_ar, List.getElem?_set_ne (by omega)]⟩
            · exact ⟨by rw [hvs'_ar, List.getElem?_set_ne (by omega)],
                by rw [hvs'_ar, List.getElem?_set_ne (by omega)]⟩
        simpa only [hvs'_ar] using h12.1 ▸ h12.2 ▸ hc.watches.srch_ok r hr hng0)
      (fun l hl => by
        obtain ⟨hnd, hall⟩ := hc.watches.large_pairs_ok l hl
        refine ⟨hnd, fun pr hmem => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hall pr hmem
        have hr : pr.2.toNat ∈ arenaClauseRefs h vs.arena := h2
        refine ⟨h1, hrefs ▸ h2, fun hoom hng => ?_⟩
        have heq := (hcl_eq _ hr).2.1
        unfold arenaClauseGarb arenaHdr at heq
        have hng0 : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          rw [← heq]; exact hng
        have h34 : vs'.arena[pr.2.toNat + 3]? = vs.arena[pr.2.toNat + 3]? ∧
            vs'.arena[pr.2.toNat + 4]? = vs.arena[pr.2.toNat + 4]? := by
          by_cases hrc : pr.2.toNat = cref
          · subst hrc; exact ⟨by rw [hvs'_ar, List.getElem?_set_ne (by omega)],
              by rw [hvs'_ar, List.getElem?_set_ne (by omega)]⟩
          · rcases hne_out _ hr hrc with ⟨h1', _⟩ | ⟨_, h2'⟩
            · have := (hc.arena.refs_wf _ hr).2.1
              have hle5 : pr.2.toNat + 5 ≤ cref := by omega
              exact ⟨by rw [hvs'_ar, List.getElem?_set_ne (by omega)],
                by rw [hvs'_ar, List.getElem?_set_ne (by omega)]⟩
            · exact ⟨by rw [hvs'_ar, List.getElem?_set_ne (by omega)],
                by rw [hvs'_ar, List.getElem?_set_ne (by omega)]⟩
        rw [h34.1, h34.2]; exact h3 hoom hng0)
      hc.watches
    last_learned := lastLearnedWf_congr (fun r hr => hrefs ▸ hr) hc.last_learned
    reason_inv := fun idx hidx hne => by
      have hrs := hc.reason_inv idx hidx hne
      dsimp only at hrs ⊢
      rw [hvs'_rsn, hvs'_trl]
      by_cases hb : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hb] at hrs ⊢; exact hrs
      · rw [ite_eq_right hb] at hrs ⊢
        have hc' := hcl_eq _ hrs.1
        exact ⟨hrefs ▸ hrs.1, hc'.2.1.trans hrs.2.1, fun q hq => hrs.2.2 q (hc'.2.2 ▸ hq)⟩
    reason_lit_mem := fun idx hidx hne hlg => by
      have hrs := hc.reason_inv idx hidx hne
      dsimp only at hrs ⊢
      rw [hvs'_rsn, hvs'_trl] at hne hlg ⊢
      rw [ite_eq_right (fun h0 => h0 hlg)] at hrs
      exact (hcl_eq _ hrs.1).2.2 ▸ hc.reason_lit_mem idx hidx hne hlg }⟩

/-- Setting `PH_GARB` on a non-reason clause (`(hdr &&& PH_RSN) = 0`) under `ReasonsMarked`
preserves `arenaClauseRefs`, `ReduceSparseCoreInvW`, and `ReasonsMarked`. -/
public theorem markGarb_preserves_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har_len_eq : vs.arena.length = h.arena_cap.toNat)
    (hc : ReduceSparseCoreInvW F0 F_cur h vs) (hmrk : ReasonsMarked h vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs h vs.arena)
    (hnr : (arenaHdr vs.arena cref &&& 0x00200000#32) = 0#32) :
    let w' := arenaHdr vs.arena cref ||| 0x00080000#32
    let vs' := vs.set .arena (vs.arena.set cref w')
    arenaClauseRefs h vs'.arena = arenaClauseRefs h vs.arena ∧
    ReduceSparseCoreInvW F0 F_cur h vs' ∧ ReasonsMarked h vs' := by
  intro w' vs'
  have hvs'_ar : vs'.arena = vs.arena.set cref w' := rfl
  have hcref_wf := hc.arena.refs_wf cref href
  have hcref_lt : cref < vs.arena.length := by omega
  have ha_cref : vs'.arena[cref]? = some w' := by
    rw [hvs'_ar]; exact List.getElem?_set_self hcref_lt
  have hbit19 := bv32_bit19_or_pres (arenaHdr vs.arena cref)
  have hnonact : ∀ idx < h.trail_end.toNat,
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 → rsn.toNat ≠ cref := by
    intro idx hidx rsn hne hlg heqc
    have hpos : 0 < (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
      Nat.zero_lt_of_ne_zero fun hl0 => hne (hc.level0_rsn_none idx hidx hl0)
    have hmk := hmrk idx hidx hpos hne hlg
    rw [heqc] at hmk; exact hmk hnr
  have hne_out : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      (r + 3 + arenaClauseSize vs.arena r ≤ cref ∧
        arenaNextOff vs.arena h.arena_len.toNat r ≤ cref) ∨
      (cref + 3 ≤ arenaNextOff vs.arena h.arena_len.toNat cref ∧
        arenaNextOff vs.arena h.arena_len.toNat cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdj := arenaScanRefs_disjoint hr href hlt
      exact Or.inl ⟨by have := (hc.arena.refs_wf r hr).2.2.1; omega, hdj⟩
    · exact Or.inr ⟨by omega, arenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff vs'.arena h.arena_len.toNat r =
        arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr; rw [hvs'_ar]; by_cases hrc : r = cref
    · subst r
      have h2eq : (vs.arena.set cref w')[cref + 2]? = vs.arena[cref + 2]? :=
        List.getElem?_set_ne (by omega)
      have h1 : ¬ (cref + 3 > h.arena_len.toNat) := by omega
      have h2 : ¬ (cref + 3 + (vs.arena[cref + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
        unfold arenaClauseSize at hcref_wf; omega
      have hsh_eq : (w' &&& 0x00800000#32) = (vs.arena[cref]?.getD 0#32 &&& 0x00800000#32) :=
        hbit19.2.1
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2eq, h2, List.getElem?_set_self hcref_lt, Option.getD_some,
        hsh_eq]
      split
      · exact arenaSkipShrk_congr fun i hi _ => List.getElem?_set_ne (by omega)
      · rfl
    · refine arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc)) ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (hc.arena.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
      · intro i _ _
        rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · have := (hc.arena.refs_wf r hr).2.2.1; exact List.getElem?_set_ne (by omega)
  have hrefs : arenaClauseRefs h vs'.arena = arenaClauseRefs h vs.arena :=
    arenaScanRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r := fun r hr => by
    unfold arenaClauseSize; rw [hvs'_ar]
    by_cases hrc : r = cref
    · subst r; rw [List.getElem?_set_ne (by omega)]
    · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
      · have := (hc.arena.refs_wf r hr).2.1; rw [List.getElem?_set_ne (by omega)]
      · rw [List.getElem?_set_ne (by omega)]
  have hgarb_self : arenaClauseGarb vs'.arena cref = true := by
    unfold arenaClauseGarb arenaHdr
    rw [ha_cref, Option.getD_some]
    exact decide_eq_true hbit19.2.2
  have hother : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r := fun r hr hne => by
    have hbd : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
      have := (hc.arena.refs_wf r hr).2.2.1; have := (hc.arena.refs_wf r hr).2.2.2.1; omega
    have hout : r + 3 + arenaClauseSize vs.arena r ≤ cref ∨ cref + 3 ≤ r := by
      rcases hne_out r hr hne with ⟨h1, _⟩ | ⟨h3, h2⟩ <;> omega
    rw [hvs'_ar]
    exact ⟨by unfold arenaClauseGarb arenaHdr; rw [List.getElem?_set_ne (Ne.symm hne)],
      (arenaClauseLits_set_outside (v := w') hbd hout).2⟩
  have harena' : ArenaClausesInv F_cur h vs'.arena := by
    refine ⟨hc.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have h0 := hc.arena.refs_wf r hr
      rw [hnxt r hr, hsz_eq r hr]; exact h0
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold arenaHdr at hsh ⊢; rwa [ha_cref, Option.getD_some, hbit19.2.1] at hsh
        · unfold arenaHdr at hsh ⊢
          rw [hvs'_ar, List.getElem?_set_ne (Ne.symm hrc)] at hsh; exact hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := hc.arena.shrk_term r hr hsh0
      have hget_r : vs.arena[r]? = some (arenaHdr vs.arena r) := by
        have : r < vs.arena.length := by have := (hc.arena.refs_wf r hr).1; omega
        unfold arenaHdr; rw [List.getElem?_eq_getElem this, Option.getD_some]
      obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := arenaNextOff_hits_sentinel
        (hc.arena.refs_wf r hr).1 (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have ht0_ne : t0 ≠ cref := by
        by_cases hrc : r = cref
        · subst r; omega
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := (hc.arena.refs_wf r hr).2.1; omega
      have hnxt_le := (hc.arena.refs_wf r hr).2.2.2.1
      exact ⟨t0, by rw [hsz_eq r hr]; exact ht0_lo, by omega,
        by rw [hvs'_ar, List.getElem?_set_ne ht0_ne.symm]; exact ht0_sent⟩
    · intro r hr hng l hl; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; rw [hgarb_self] at hng; cases hng
      · obtain ⟨hg, hli⟩ := hother r hr hrc
        rw [hg] at hng; rw [hli] at hl; exact hc.arena.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; rw [hgarb_self] at hng; cases hng
      · obtain ⟨hg, hli⟩ := hother r hr hrc
        rw [hg] at hng; rw [hli]; exact hc.arena.entails r hr hng
  have hnodup' : ArenaVarsNodup h vs'.arena := fun r hr hng => by
    rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst r; rw [hgarb_self] at hng; cases hng
    · obtain ⟨hg, hli⟩ := hother r hr hrc
      rw [hg] at hng; rw [hli]; exact hc.arena_nodup r hr hng
  have hvs'_rsn : vs'.reason = vs.reason := rfl
  have hvs'_trl : vs'.trail = vs.trail := rfl
  have hvs'_lvl : vs'.level = vs.level := rfl
  have hmrk' : ReasonsMarked h vs' := by
    intro idx hidx v hpos rsn hne hlg
    dsimp only [v, rsn] at hpos hne hlg ⊢
    rw [hvs'_lvl, hvs'_trl] at hpos
    rw [hvs'_rsn, hvs'_trl] at hne hlg ⊢
    rw [hvs'_ar]
    have hmk := hmrk idx hidx hpos hne hlg
    have hnec := hnonact idx hidx hne hlg
    unfold arenaHdr
    rw [List.getElem?_set_ne (Ne.symm hnec)]
    exact hmk
  refine ⟨hrefs, { hc with
    arena := harena'
    arena_nodup := hnodup'
    watches := sparseWatchesInv_congr rfl rfl (fun r hr => hrefs ▸ hr)
      (fun r hr hng => by
        rw [hrefs] at hr
        by_cases hrc : r = cref
        · subst hrc; have hgf : arenaClauseGarb vs'.arena r = true := hgarb_self
          unfold arenaClauseGarb arenaHdr at hgf; rw [hgf] at hng; cases hng
        · obtain ⟨hg, _⟩ := hother r hr hrc; unfold arenaClauseGarb arenaHdr at hg
          have hng0 : ((arenaHdr vs.arena r &&& 0x00080000#32) != 0#32) = false := by
            unfold arenaHdr; rw [← hg]; exact hng
          rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · have := (hc.arena.refs_wf r hr).2.1
            simpa only [hvs'_ar, List.getElem?_set_ne (by omega : cref ≠ r + 1),
              List.getElem?_set_ne (by omega : cref ≠ r + 2)] using hc.watches.srch_ok r hr hng0
          · simpa only [hvs'_ar, List.getElem?_set_ne (by omega : cref ≠ r + 1),
              List.getElem?_set_ne (by omega : cref ≠ r + 2)] using hc.watches.srch_ok r hr hng0)
      (fun l hl => by
        obtain ⟨hnd, hall⟩ := hc.watches.large_pairs_ok l hl
        refine ⟨hnd, fun pr hmem => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hall pr hmem
        have hr : pr.2.toNat ∈ arenaClauseRefs h vs.arena := h2
        refine ⟨h1, hrefs ▸ h2, fun hoom hng => ?_⟩
        by_cases hrc : pr.2.toNat = cref
        · rw [hrc] at hng; have hgf : arenaClauseGarb vs'.arena cref = true := hgarb_self
          unfold arenaClauseGarb arenaHdr at hgf; rw [hgf] at hng; cases hng
        · obtain ⟨hg, _⟩ := hother _ hr hrc; unfold arenaClauseGarb arenaHdr at hg
          have hng0 : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
            rwa [← hg]
          rcases hne_out _ hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · have := (hc.arena.refs_wf _ hr).2.1
            have hle5 : pr.2.toNat + 5 ≤ cref := by omega
            rw [hvs'_ar, List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)]; exact h3 hoom hng0
          · rw [hvs'_ar, List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)]; exact h3 hoom hng0)
      hc.watches
    last_learned := lastLearnedWf_congr (fun r hr => hrefs ▸ hr) hc.last_learned
    reason_inv := fun idx hidx hne => by
      have hrs := hc.reason_inv idx hidx hne
      dsimp only at hrs ⊢
      rw [hvs'_rsn, hvs'_trl]
      by_cases hb : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hb] at hrs ⊢; exact hrs
      · rw [ite_eq_right hb] at hrs ⊢
        have hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
          Classical.byContradiction fun hn => hb hn
        have hnec := hnonact idx hidx hne hlg
        obtain ⟨hg, hli⟩ := hother _ hrs.1 hnec
        exact ⟨hrefs ▸ hrs.1, hg.trans hrs.2.1, fun q hq => hrs.2.2 q (hli ▸ hq)⟩
    reason_lit_mem := fun idx hidx hne hlg => by
      have hrs := hc.reason_inv idx hidx hne
      dsimp only at hrs ⊢
      rw [hvs'_rsn, hvs'_trl] at hne hlg ⊢
      rw [ite_eq_right (fun h0 => h0 hlg)] at hrs
      exact (hother _ hrs.1 (hnonact idx hidx hne hlg)).2 ▸
        hc.reason_lit_mem idx hidx hne hlg }, hmrk'⟩

/-! ## 6. `Spec.Collect.markReasonsEff` Preservation & `ReasonsMarked` Establishment -/

private def MarkReasonPrefOk (set_flag : Bool) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (k : Nat) (arL : List (BitVec 32)) : Prop :=
  arL.length = vs.arena.length ∧
  let vsL := vs.set .arena arL
  ReduceSparseCoreInvW F0 F_cur h vsL ∧
  arenaClauseRefs h arL = arenaClauseRefs h vs.arena ∧
  (set_flag = true → ∀ idx < k,
    let v := (vs.trail[idx]?.getD 0#32).toNat / 2
    0 < (vs.level[v]?.getD 0#32).toNat →
    let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
    (arenaHdr arL rsn.toNat &&& 0x00200000#32) ≠ 0#32)

private theorem markReasonOne_step (set_flag : Bool) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (hl : ReducePurgeLengthsOk h vs) (i : Nat)
    (hi : i < h.trail_end.toNat) (arL : List (BitVec 32))
    (hpref : MarkReasonPrefOk set_flag F0 F_cur h vs i arL) :
    MarkReasonPrefOk set_flag F0 F_cur h vs (i + 1)
      (markReasonOne set_flag h.cur_vars.toNat h.arena_len.toNat vs.level vs.reason arL
        (vs.trail[i]?.getD 0#32)) := by
  obtain ⟨harL, hcL, hrefsL, hmkL⟩ := hpref
  let vsL := vs.set .arena arL
  have harL_cap : arL.length = h.arena_cap.toNat := harL.trans hl.arena_len_arr
  let trl_i := vs.trail[i]?.getD 0#32
  let vNat := trl_i.toNat / 2
  have hv_shr : (trl_i >>> 1#32).toNat = vNat := Proofs.Collect.lit_ushiftRight_one trl_i
  have hv_lt : vNat < h.cur_vars.toNat := by
    have := hcL.trail_lits_lt i hi; change trl_i.toNat < 2 * h.cur_vars.toNat at this; omega
  let r32 := vs.reason[vNat]?.getD 0xFFFFFFFF#32
  unfold markReasonOne
  dsimp only
  rw [hv_shr, decide_eq_true hv_lt, Bool.true_and]
  by_cases hlvl : 0 < (vs.level[vNat]?.getD 0#32).toNat
  · rw [decide_eq_true hlvl]; simp only [↓reduceIte]
    by_cases hr_lt : r32.toNat < 0x80000000
    · have hr_ne : r32 ≠ 0xFFFFFFFF#32 := fun h0 => by
        have := congrArg BitVec.toNat h0; simp at this; omega
      have hr_lg : (r32 &&& 0x80000000#32) = 0#32 := (bv32_lt_highbit_iff r32).mp hr_lt
      have hvsL_rsn : vsL.reason = vs.reason := rfl
      have hvsL_trl : vsL.trail = vs.trail := rfl
      have hri := hcL.reason_inv i hi hr_ne
      dsimp only at hri
      rw [hvsL_rsn, hvsL_trl] at hri
      have hnotb : ¬ (vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 := fun h0 => h0 hr_lg
      rw [ite_eq_right hnotb] at hri
      have hr_in : r32.toNat ∈ arenaClauseRefs h arL := hri.1
      have hr_wf := hcL.arena.refs_wf r32.toNat hr_in
      have hr_3 : r32.toNat + 3 ≤ h.arena_len.toNat := hr_wf.1
      rw [decide_eq_true hr_lt, decide_eq_true hr_3, Bool.true_and]; simp only [↓reduceIte]
      let w0 := arL[r32.toNat]?.getD 0#32
      let w1 := if set_flag then w0 ||| 0x00200000#32 else w0 &&& ~~~0x00200000#32
      have hgarb_shrk :
          (w1 &&& 0x00080000#32) = (arenaHdr arL r32.toNat &&& 0x00080000#32) ∧
          (w1 &&& 0x00800000#32) = (arenaHdr arL r32.toNat &&& 0x00800000#32) := by
        cases set_flag
        · exact bv32_bit21_clear_pres w0
        · exact ⟨(bv32_bit21_or_pres w0).1, (bv32_bit21_or_pres w0).2.1⟩
      obtain ⟨hrefs1, _, hc1⟩ := setHdrKeep_preserves_core (vs := vsL) hl.arena_len_le harL_cap
        hcL hr_in w1 hgarb_shrk.1 hgarb_shrk.2
      have hset_vs : vsL.set .arena (vsL.arena.set r32.toNat w1) =
          vs.set .arena (arL.set r32.toNat w1) := by
        apply ArrVals.ext; intro a; cases a <;> rfl
      rw [hset_vs] at hc1
      refine ⟨by simp [harL], hc1, hrefs1.trans hrefsL, fun hsf idx hidx hpos hne' hlg' => ?_⟩
      have hr_lt_ar : r32.toNat < arL.length := by have := hl.arena_len_le; omega
      by_cases hsame : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat = r32.toNat
      · unfold arenaHdr
        rw [hsame, List.getElem?_set_self hr_lt_ar, Option.getD_some]
        rw [hsf]; simp only [↓reduceIte]
        exact (bv32_bit21_or_pres w0).2.2
      · have hidx_lt : idx < i := by
          by_cases heqi : idx = i
          · subst heqi; exact absurd rfl hsame
          · omega
        unfold arenaHdr
        rw [List.getElem?_set_ne (Ne.symm hsame)]
        exact hmkL hsf idx hidx_lt hpos hne' hlg'
    · rw [decide_eq_false hr_lt, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨harL, hcL, hrefsL, fun hsf idx hidx hpos hne' hlg' => ?_⟩
      by_cases heqi : idx = i
      · subst heqi
        exact absurd ((bv32_lt_highbit_iff r32).mpr hlg') hr_lt
      · exact hmkL hsf idx (by omega) hpos hne' hlg'
  · rw [decide_eq_false hlvl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨harL, hcL, hrefsL, fun hsf idx hidx hpos hne' hlg' => ?_⟩
    by_cases heqi : idx = i
    · subst heqi; exact absurd hpos hlvl
    · exact hmkL hsf idx (by omega) hpos hne' hlg'

private theorem markReasonsLoop_preserves (set_flag : Bool) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (hl : ReducePurgeLengthsOk h vs) :
    ∀ (n i : Nat) (arL : List (BitVec 32)), i + n ≤ h.trail_end.toNat →
      MarkReasonPrefOk set_flag F0 F_cur h vs i arL →
      MarkReasonPrefOk set_flag F0 F_cur h vs (i + n)
        (markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
          vs.trail vs.level vs.reason n i arL)
  | 0, _, _, _, hpref => hpref
  | n + 1, i, arL, hle, hpref => by
    unfold markReasonsLoop
    have h1 := markReasonOne_step set_flag F0 F_cur h vs hl i (by omega) arL hpref
    have h2 := markReasonsLoop_preserves set_flag F0 F_cur h vs hl n (i + 1) _ (by omega) h1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

/-- `Spec.Collect.markReasonsEff` preserves `ReduceSparseCoreInvW`, `arena.length`, and
`arenaClauseRefs`, and establishes `ReasonsMarked` when `set_flag = true`. -/
public theorem markReasonsEff_preserves_core (set_flag : Bool) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) (hc : ReduceSparseCoreInvW F0 F_cur h vs) :
    let ar' := markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena
    let vs' := vs.set .arena ar'
    ar'.length = vs.arena.length ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    ReduceSparseCoreInvW F0 F_cur h vs' ∧
    (set_flag = true → ReasonsMarked h vs') := by
  intro ar' vs'
  by_cases hcl0 : h.cur_level = 0#64
  · have har_eq : ar' = vs.arena := by
      dsimp only [ar']; unfold markReasonsEff; rw [beq_iff_eq.mpr hcl0]; rfl
    have hvs_eq : vs' = vs := by
      dsimp only [vs']; rw [har_eq]; apply ArrVals.ext; intro a; cases a <;> rfl
    refine ⟨by rw [har_eq], by rw [har_eq], hvs_eq ▸ hc, fun _ idx hidx hpos => ?_⟩
    have hle := hc.lvl_le idx hidx
    rw [hcl0, ← hvs_eq] at hle
    simp at hle; omega
  · have hcl_pos : 0 < h.cur_level.toNat :=
      Nat.zero_lt_of_ne_zero fun h0 => hcl0 (BitVec.eq_of_toNat_eq h0)
    have hbeq : (h.cur_level == 0#64) = false := beq_false_of_ne hcl0
    have har_eq : ar' = markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
        vs.trail vs.level vs.reason (h.trail_end.toNat - (vs.frame_trail[1]?.getD 0#32).toNat)
        (vs.frame_trail[1]?.getD 0#32).toNat vs.arena := by
      dsimp only [ar']; unfold markReasonsEff; rw [hbeq]; rfl
    have hi0_le : (vs.frame_trail[1]?.getD 0#32).toNat ≤ h.trail_end.toNat :=
      hc.frame_trail_lt 1 (by omega)
    have hinit : MarkReasonPrefOk set_flag F0 F_cur h vs
        (vs.frame_trail[1]?.getD 0#32).toNat vs.arena := by
      refine ⟨rfl, ?_, rfl, fun _ idx hidx hpos => ?_⟩
      · have hvs_id : vs.set .arena vs.arena = vs := by
          apply ArrVals.ext; intro a; cases a <;> rfl
        rw [hvs_id]; exact hc
      · have hlt1 := hc.frame_trail_before_lt 1 (Nat.le_refl 1) (by omega) idx hidx
        omega
    have hfin := markReasonsLoop_preserves set_flag F0 F_cur h vs hl
      (h.trail_end.toNat - (vs.frame_trail[1]?.getD 0#32).toNat)
      (vs.frame_trail[1]?.getD 0#32).toNat vs.arena (by omega) hinit
    rw [← har_eq, Nat.add_sub_cancel' hi0_le] at hfin
    obtain ⟨hlen', hc', hrefs', hmk'⟩ := hfin
    exact ⟨hlen', hrefs', hc', fun hsf => hmk' hsf⟩

/-! ## 7. `RedRefsOk` Helpers (for `kissat_reduce` Collect & Sort) -/

/-- Every ref in `vs.red_refs[0 ..< rc)` is a valid arena ref with `PH_RSN = 0`. -/
@[expose] public def RedRefsOk (h : FullHdr) (vs : ArrVals) (rc : Nat) : Prop :=
  ∀ j < rc,
    let r := (vs.red_refs[j]?.getD 0#32).toNat
    r ∈ arenaClauseRefs h vs.arena ∧ (arenaHdr vs.arena r &&& 0x00200000#32) = 0#32

public theorem redRefsOk_zero (h : FullHdr) (vs : ArrVals) : RedRefsOk h vs 0 :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

public theorem redRefsOk_push {h : FullHdr} {vs : ArrVals} {rc p : Nat}
    (hrr_len : vs.red_refs.length = h.red_cap.toNat) (hrc_lt : rc < h.red_cap.toNat)
    (hp_lt32 : p < 2 ^ 32) (hp_mem : p ∈ arenaClauseRefs h vs.arena)
    (hp_norsn : (arenaHdr vs.arena p &&& 0x00200000#32) = 0#32)
    (hprev : RedRefsOk h vs rc) :
    RedRefsOk h (vs.set .red_refs (vs.red_refs.set rc (BitVec.ofNat 32 p))) (rc + 1) := by
  intro j hj
  by_cases hje : j = rc
  · subst j
    have hget : (vs.red_refs.set rc (BitVec.ofNat 32 p))[rc]? = some (BitVec.ofNat 32 p) :=
      List.getElem?_set_self (by omega)
    dsimp only [ArrVals.set]
    simpa [hget, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt32] using
      And.intro hp_mem hp_norsn
  · have hget : (vs.red_refs.set rc (BitVec.ofNat 32 p))[j]? = vs.red_refs[j]? :=
      List.getElem?_set_ne (Ne.symm hje)
    dsimp only [ArrVals.set]
    simpa [hget] using hprev j (by omega)

public theorem redRefsOk_of_subset {h : FullHdr} {vs : ArrVals} {rr' sb' : List (BitVec 32)}
    {rc : Nat} (hok : RedRefsOk h vs rc) (hsub : RedRefsSubset vs.red_refs rr' rc) :
    RedRefsOk h ((vs.set .red_refs rr').set .scratch_buf sb') rc := by
  intro j hj
  obtain ⟨k, hk, heq⟩ := hsub j hj
  have h1 := hok k hk
  dsimp only [ArrVals.set]
  simpa [heq] using h1

public theorem redRefsOk_set_arena {h : FullHdr} {vs : ArrVals} {rc cref : Nat} {w' : BitVec 32}
    (hok : RedRefsOk h vs rc)
    (hrefs : arenaClauseRefs h (vs.arena.set cref w') = arenaClauseRefs h vs.arena)
    (hbit21 : (w' &&& 0x00200000#32) = (arenaHdr vs.arena cref &&& 0x00200000#32)) :
    RedRefsOk h (vs.set .arena (vs.arena.set cref w')) rc := by
  intro j hj
  obtain ⟨hmem, hnr⟩ := hok j hj
  refine ⟨by dsimp only [ArrVals.set]; simpa [hrefs] using hmem, ?_⟩
  let r := (vs.red_refs[j]?.getD 0#32).toNat
  change (arenaHdr (vs.arena.set cref w') r &&& 0x00200000#32) = 0#32
  by_cases hrc : r = cref
  · subst hrc
    unfold arenaHdr
    by_cases hlt : r < vs.arena.length
    · rw [List.getElem?_set_self hlt, Option.getD_some, hbit21]; exact hnr
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt)]; exact hnr
  · unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]; exact hnr

public theorem redRefsBounded_of_redRefsOk {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {rc : Nat} (hl : ReducePurgeLengthsOk h vs)
    (ha : ArenaClausesInv F_cur h vs.arena) (hok : RedRefsOk h vs rc) :
    RedRefsBounded vs.arena vs.red_refs rc := by
  intro k hk
  have hmem := (hok k hk).1
  have h3 := (ha.refs_wf _ hmem).1
  have := hl.arena_len_le; have := hl.arena_len_arr; omega

/-! ## 8. `Spec.Reduce` ↔ `Spec.Compact` / `Spec.Dense` Bridges -/

private theorem reduce_arenaScanRefs_eq_dense (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel,
      Spec.Reduce.arenaScanRefs ar alen pos fuel = Spec.Dense.arenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Reduce.arenaScanRefs Spec.Dense.arenaScanRefs
    split
    · rw [reduce_arenaScanRefs_eq_dense]
    · rfl

public theorem reduce_arenaClauseRefs_eq_dense (h : FullHdr) (ar : List (BitVec 32)) :
    Spec.Reduce.arenaClauseRefs h ar = Spec.Dense.arenaClauseRefs ar h.arena_len.toNat :=
  reduce_arenaScanRefs_eq_dense ar h.arena_len.toNat 0 h.arena_len.toNat

private theorem sparseWatchSliceOk_to_dense {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat},
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit p rem
  | _, _, .empty => .empty
  | _, _, .bin h1 h2 h3 h4 h5 hr => .bin h1 h2 h3 h4 h5 (sparseWatchSliceOk_to_dense hr)
  | _, _, .large h1 h2 h3 h4 h5 hr =>
    .large h1 h2 h3 h4 (reduce_arenaClauseRefs_eq_dense h ar ▸ h5)
      (sparseWatchSliceOk_to_dense hr)

private theorem denseWatchSliceOk_to_reduce {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat},
      Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit p rem →
      SparseWatchSliceOk F_cur h ar wstk lit p rem
  | _, _, .empty => .empty
  | _, _, .bin h1 h2 h3 h4 h5 hr => .bin h1 h2 h3 h4 h5 (denseWatchSliceOk_to_reduce hr)
  | _, _, .large h1 h2 h3 h4 h5 hr =>
    .large h1 h2 h3 h4 ((reduce_arenaClauseRefs_eq_dense h ar).symm ▸ h5)
      (denseWatchSliceOk_to_reduce hr)

public theorem reduceCore_to_denseCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs) :
    Spec.Dense.CoreWitnessInv F0 F_cur h vs ∧
    Spec.Dense.DenseWatchLargeOk h vs ∧
    Spec.Dense.ArenaVarsNodup h.arena_len.toNat vs.arena ∧
    Spec.Dense.LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned := by
  have hreq := reduce_arenaClauseRefs_eq_dense h vs.arena
  have harena : Spec.Dense.ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena :=
    { len_ok := hc.arena.len_ok
      refs_wf := fun r hr => hc.arena.refs_wf r (hreq.symm ▸ hr)
      shrk_term := fun r hr => hc.arena.shrk_term r (hreq.symm ▸ hr)
      lits_lt := fun r hr => hc.arena.lits_lt r (hreq.symm ▸ hr)
      entails := fun r hr => hc.arena.entails r (hreq.symm ▸ hr) }
  have hwat : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    unfold Spec.Dense.ModeWatchesInv
    rw [ite_eq_left hc.dense_zero]
    exact
      { layout :=
          { bounds := hc.watches.bounds
            pos_off := hc.watches.pos_off
            disjoint := hc.watches.disjoint
            no_sentinel := hc.watches.no_sentinel }
        slices := fun l hl => sparseWatchSliceOk_to_dense (hc.watches.slices l hl) }
  refine ⟨?_, fun _ l hl => by
    simpa only [← hreq, Spec.Reduce.watchOff, Spec.Reduce.watchSize,
      Spec.Dense.watchOff, Spec.Dense.watchSize] using hc.watches.large_pairs_ok l hl,
    fun r hr => hc.arena_nodup r (hreq.symm ▸ hr),
    fun i hi => by simpa only [← hreq] using hc.last_learned i hi⟩
  exact
    { ext_sound := hc.ext_sound
      inconsistent_sound := hc.inconsistent_sound
      arena := harena
      watches := hwat
      cur_level_le := hc.cur_level_le
      trail_lits_lt := hc.trail_lits_lt
      trail_vars_nodup := hc.trail_vars_nodup
      vals_domain := hc.vals_domain
      vals_neg_iff := hc.vals_neg_iff
      trail_vals_true := hc.trail_vals_true
      vals_pos_on_trail := hc.vals_pos_on_trail
      vals_lvl_le := hc.vals_lvl_le
      dec_earliest := hc.dec_earliest
      levels_inhabited := hc.levels_inhabited
      vals_level0_sound := hc.vals_level0_sound
      trail_pos_inv := hc.trail_pos_inv
      vals_level0_rsn_none := hc.vals_level0_rsn_none
      frame_trail_lt := hc.frame_trail_lt
      frame_trail_mono := hc.frame_trail_mono
      frame_trail_before_lt := hc.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        have hrs := hc.reason_inv idx hidx hne
        dsimp only at hrs ⊢
        by_cases hb : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hb] at hrs ⊢; exact hrs
        · rw [ite_eq_right hb] at hrs ⊢; rw [← hreq]; exact hrs
      reason_lit_mem := hc.reason_lit_mem
      srch_ok := by simpa only [← hreq] using hc.watches.srch_ok }

public theorem reduceFirstRed_to_dense {h : FullHdr} {ar : List (BitVec 32)}
    (hf : FirstReducibleOk h ar) :
    Spec.Dense.FirstReducibleOk h.arena_len.toNat h.first_reducible ar :=
  hf.imp id (fun hm => (reduce_arenaClauseRefs_eq_dense h ar) ▸ hm)

public theorem denseFirstRed_to_reduce {h : FullHdr} {ar : List (BitVec 32)}
    (hf : Spec.Dense.FirstReducibleOk h.arena_len.toNat h.first_reducible ar) :
    FirstReducibleOk h ar :=
  hf.imp id (fun hm => (reduce_arenaClauseRefs_eq_dense h ar).symm ▸ hm)

public theorem denseCore_to_reduceCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : Spec.Dense.CoreWitnessInv F0 F_cur h vs)
    (hwat : Spec.Dense.DenseWatchLargeOk h vs)
    (hnd : Spec.Dense.ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : Spec.Dense.LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hdm : h.dense_mode = 0#64) :
    ReduceSparseCoreInvW F0 F_cur h vs := by
  have hreq := reduce_arenaClauseRefs_eq_dense h vs.arena
  have hwat0 : Spec.Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hc.watches
    unfold Spec.Dense.ModeWatchesInv at hm
    rwa [ite_eq_left hdm] at hm
  exact
    { ext_sound := hc.ext_sound
      inconsistent_sound := hc.inconsistent_sound
      dense_zero := hdm
      arena :=
        { len_ok := hc.arena.len_ok
          refs_wf := fun r hr => hc.arena.refs_wf r (hreq ▸ hr)
          shrk_term := fun r hr => hc.arena.shrk_term r (hreq ▸ hr)
          lits_lt := fun r hr => hc.arena.lits_lt r (hreq ▸ hr)
          entails := fun r hr => hc.arena.entails r (hreq ▸ hr) }
      arena_nodup := fun r hr => hnd r (hreq ▸ hr)
      watches :=
        { bounds := hwat0.layout.bounds
          pos_off := hwat0.layout.pos_off
          disjoint := hwat0.layout.disjoint
          no_sentinel := hwat0.layout.no_sentinel
          slices := fun l hl => denseWatchSliceOk_to_reduce (hwat0.slices l hl)
          srch_ok := by simpa only [hreq] using hc.srch_ok
          large_pairs_ok := fun l hl => by
            simpa only [hreq, Spec.Reduce.watchOff, Spec.Reduce.watchSize,
              Spec.Dense.watchOff, Spec.Dense.watchSize] using hwat hdm l hl }
      last_learned := fun i hi => by simpa only [hreq] using hll i hi
      cur_level_le := hc.cur_level_le
      trail_lits_lt := hc.trail_lits_lt
      trail_vars_nodup := hc.trail_vars_nodup
      vals_domain := hc.vals_domain
      vals_neg_iff := hc.vals_neg_iff
      trail_vals_true := hc.trail_vals_true
      vals_pos_on_trail := hc.vals_pos_on_trail
      vals_lvl_le := hc.vals_lvl_le
      dec_earliest := hc.dec_earliest
      levels_inhabited := hc.levels_inhabited
      vals_level0_sound := hc.vals_level0_sound
      trail_pos_inv := hc.trail_pos_inv
      vals_level0_rsn_none := hc.vals_level0_rsn_none
      frame_trail_lt := hc.frame_trail_lt
      frame_trail_mono := hc.frame_trail_mono
      frame_trail_before_lt := hc.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        have hrs := hc.reason_inv idx hidx hne
        dsimp only at hrs ⊢
        by_cases hb : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hb] at hrs ⊢; exact hrs
        · rw [ite_eq_right hb] at hrs ⊢; rw [hreq]; exact hrs
      reason_lit_mem := hc.reason_lit_mem }

public theorem compactArrLens_of_reduceLengths {h : FullHdr} {vs : ArrVals}
    (hl : ReduceLengthsOk h vs) :
    Spec.Dense.ArrLensOk h compactArrs vs := by
  intro a ha
  cases a <;> first
    | exact hl.values_len | exact hl.flags_len | exact hl.level_len | exact hl.reason_len
    | exact hl.trail_len | exact hl.trail_pos_len | exact hl.frame_trail_len
    | exact hl.watch_vec_len | exact hl.arena_len_arr | exact hl.watch_stk_len
    | exact hl.phases_len | exact hl.phases_target_len | exact hl.phases_best_len
    | exact hl.heap_len_arr | exact hl.pos_len | exact hl.q_stamp_len | exact hl.score_len
    | exact hl.wsort_len | exact hl.delayed_len_arr | exact hl.work_stk1_len
    | exact hl.work_stk2_len | exact hl.extend_stk_len | exact hl.last_learned_len
    | exact hl.frame_dec_len | exact hl.walk_best_len | exact hl.q_prev_len
    | exact hl.q_next_len | exact hl.glue_used_len | (exfalso; revert ha; decide)

public theorem compactHdrBounds_of_reduceLengths {h : FullHdr} {vs : ArrVals}
    (hl : ReduceLengthsOk h vs) (hdel : h.delayed_cap.toNat < dimacsBound) :
    CompactHdrBounds h :=
  { dense :=
      { max_vars_lt := hl.max_vars_lt
        arena_cap_lt := hl.arena_cap_lt
        wcap_lt := hl.wcap_lt
        cur_vars_le := hl.cur_vars_le
        arena_len_le := hl.arena_len_le
        wlen_le := hl.wlen_le
        trail_end_le := hl.trail_end_le
        propagated_le := hl.propagated_le }
    extend_cap_lt := hl.extend_cap_lt
    extend_len_le := hl.extend_len_le
    delayed_cap_lt := hdel }

public theorem reduceCfgCompat_of_compact {h0 h h' : FullHdr}
    (hcfg0 : h0.CfgEq h) (hl0 : h0.bva_cap.toNat = h0.max_vars.toNat - h0.d.mv.toNat)
    (hfr : CompactHdrFrame h h') (_hb' : CompactHdrBounds h') :
    ReduceCfgCompat h0 h' := by
  have hmv_eq : h.d.mv = h0.d.mv := congrArg FullHdrCfg.mv hcfg0
  have hbva_eq : h.bva_cap = h0.bva_cap := congrArg FullHdrCfg.bva_cap hcfg0
  have hmx_eq : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfg0
  have hcfg' : { h'.cfg with mv := h0.d.mv, bva_cap := h0.bva_cap } = h0.cfg := by
    rw [← hmv_eq, ← hbva_eq]
    exact hfr.compat.cfg_eq.trans hcfg0
  have hmv_le : h'.d.mv.toNat ≤ h0.d.mv.toNat := hmv_eq ▸ hfr.compat.mv_le
  have hbva' : h'.bva_cap.toNat = h0.max_vars.toNat - h'.d.mv.toNat := by
    rcases hfr.compat.bva_upd with ⟨hm1, hb1⟩ | hsum
    · rw [hb1, hbva_eq, hm1, hmv_eq]; exact hl0
    · rw [hmx_eq] at hsum; omega
  exact ⟨hcfg', hmv_le, hbva'⟩

public theorem reduceLengthsOk_of_compact {h h' : FullHdr} {vs vs' : ArrVals}
    (hl : ReduceLengthsOk h vs) (hfr : CompactHdrFrame h h') (hb' : CompactHdrBounds h')
    (hal' : Spec.Dense.ArrLensOk h' compactArrs vs')
    (hrr : vs'.red_refs = vs.red_refs) (hsb : vs'.scratch_buf = vs.scratch_buf) :
    ReduceLengthsOk h' vs' := by
  have hrc_eq : h'.red_cap = h.red_cap := hfr.compat.red_cap_eq
  have hsc_eq : h'.scratch_cap = h.scratch_cap := hfr.compat.scratch_cap_eq
  have hmx_eq : h'.max_vars = h.max_vars := hfr.compat.max_vars_eq
  have hbva' : h'.bva_cap.toNat = h'.max_vars.toNat - h'.d.mv.toNat := by
    rcases hfr.compat.bva_upd with ⟨hm1, hb1⟩ | hsum
    · rw [hb1, hm1, hmx_eq]; exact hl.bva_cap_eq
    · rw [hmx_eq]; omega
  have hget := fun (a : ArrayFieldTag) (ha : a ∈ compactArrs) => hal' a ha
  exact
    { max_vars_lt := hb'.dense.max_vars_lt
      arena_cap_lt := hb'.dense.arena_cap_lt
      wcap_lt := hb'.dense.wcap_lt
      delayed_cap_lt := by have := hb'.delayed_cap_lt; omega
      scratch_cap_lt := hsc_eq ▸ hl.scratch_cap_lt
      cur_vars_le := hb'.dense.cur_vars_le
      arena_len_le := hb'.dense.arena_len_le
      wlen_le := hb'.dense.wlen_le
      trail_end_le := hb'.dense.trail_end_le
      propagated_le := hb'.dense.propagated_le
      values_len := hget .values (by decide)
      flags_len := hget .flags (by decide)
      level_len := hget .level (by decide)
      reason_len := hget .reason (by decide)
      trail_len := hget .trail (by decide)
      trail_pos_len := hget .trail_pos (by decide)
      frame_trail_len := hget .frame_trail (by decide)
      watch_vec_len := hget .watch_vec (by decide)
      arena_len_arr := hget .arena (by decide)
      watch_stk_len := hget .watch_stk (by decide)
      phases_len := hget .phases (by decide)
      phases_target_len := hget .phases_target (by decide)
      phases_best_len := hget .phases_best (by decide)
      heap_len_arr := hget .heap (by decide)
      pos_len := hget .pos (by decide)
      q_stamp_len := hget .q_stamp (by decide)
      wsort_len := hget .wsort (by decide)
      score_len := hget .score (by decide)
      glue_used_len := hget .glue_used (by decide)
      last_learned_len := hget .last_learned (by decide)
      delayed_len_arr := hget .delayed (by decide)
      scratch_buf_len := hsb ▸ hsc_eq ▸ hl.scratch_buf_len
      red_cap_lt := hrc_eq ▸ hl.red_cap_lt
      extend_cap_lt := hb'.extend_cap_lt
      extend_len_le := hb'.extend_len_le
      mv_le_max := Nat.le_trans hfr.compat.mv_le (hmx_eq ▸ hl.mv_le_max)
      bva_cap_eq := hbva'
      frame_dec_len := hget .frame_dec (by decide)
      walk_best_len := hget .walk_best (by decide)
      q_prev_len := hget .q_prev (by decide)
      q_next_len := hget .q_next (by decide)
      work_stk1_len := hget .work_stk1 (by decide)
      work_stk2_len := hget .work_stk2 (by decide)
      red_refs_len := hrr ▸ hrc_eq ▸ hl.red_refs_len
      extend_stk_len := hget .extend_stk (by decide) }

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
