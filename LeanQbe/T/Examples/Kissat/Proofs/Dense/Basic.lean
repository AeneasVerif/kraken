/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers & Invariants for `Proofs.Dense` (`Proofs.Dense.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. Pure `BitVec` and literal arithmetic helpers.
2. `PH_SHRK`-aware `arenaNextOff` / `arenaScanRefs` / `ArenaClausesInv` / `ArenaPermEq` lemmas
   (`swapClauseLits_perm`, `modifyClauseBody_preserves_arena`, `arenaClausesInv_markGarb`).
3. `WatchSliceOk` / `DenseWatchSliceOk` / `ModeWatchesInv` step, relocation, and append lemmas.
4. `Level0WitnessInv` / `CoreWitnessInv` CNF resolution, refutation, `markGarb`, and level-0
   assignment preservation lemmas.
5. `ArrSet` carving/merging and `M6ExtW2aRel` helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Pure `BitVec`, Domain & Indexing Helpers -/

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 :=
  litVar_litNeg l

public theorem nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l :=
  litNeg_litNeg l

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv32_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem bv64_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv64_shl1_bv_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat :=
  bv64_shl1_toNat h

public theorem idx_mul4_div4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    n * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv32_mask_7fffffff_props {sz : BitVec 32} (hge : 3 ≤ sz.toNat)
    (hlt : sz.toNat < 2 ^ 31) :
    ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (sz &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    3 ≤ (sz &&& 0x7FFFFFFF#32).toNat := by
  have hbit : ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
  have hne : (sz &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
    intro heq; rw [heq] at hbit; revert hbit; decide
  have hto : (sz &&& 0x7FFFFFFF#32).toNat = sz.toNat := by
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨hbit, hne, by omega⟩

public theorem bv32_mask_7fffffff_basic (x : BitVec 32) :
    ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  have hbit : ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
  have hne : (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
    intro heq; rw [heq] at hbit; revert hbit; decide
  exact ⟨hbit, hne⟩

public theorem bv32_or_garb_bits (hdr : BitVec 32) :
    let h' := hdr ||| 0x00080000#32
    (h' &&& 0x00080000#32) ≠ 0#32 ∧
    (h' &&& 0x00200000#32) = (hdr &&& 0x00200000#32) ∧
    (h' &&& 0x00800000#32) = (hdr &&& 0x00800000#32) := by
  intro h'
  have h19 : (h' &&& 0x00080000#32) ≠ 0#32 := by
    intro h0; have := congrArg (·[19]) h0
    revert this; simp [h', show (0x00080000#32)[19] = true from rfl]
  have hdisj : ∀ mask : BitVec 32, (0x00080000#32 &&& mask) = 0#32 →
      (h' &&& mask) = (hdr &&& mask) := fun mask hm => by
    ext i hi
    have hi0 := congrArg (·[i]) hm
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0
    simp only [h', BitVec.getElem_and, BitVec.getElem_or]
    rw [Bool.and_or_distrib_right, hi0, Bool.or_false]
  exact ⟨h19, hdisj 0x00200000#32 (by decide), hdisj 0x00800000#32 (by decide)⟩

public theorem bv32_and_garb_red_eq_zero {hdr : BitVec 32}
    (h : (hdr &&& 0x00480000#32) = 0#32) : (hdr &&& 0x00080000#32) = 0#32 := by
  ext i hi
  have hi0 := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0 ⊢
  by_cases h19 : i = 19
  · subst h19
    have h48 : (0x00480000#32 : BitVec 32).toNat.testBit 19 = true := by decide
    have h08 : (0x00080000#32 : BitVec 32).toNat.testBit 19 = true := by decide
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, h48, Bool.and_true] at hi0
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, h08, Bool.and_true]
    exact hi0
  · have hz : (0x00080000#32 : BitVec 32)[i] = false := by
      have hmask : (0x00080000#32).toNat = 2 ^ 19 := by decide
      rw [BitVec.getElem_eq_testBit_toNat, hmask, Nat.testBit_two_pow]; simp [Ne.symm h19]
    rw [hz, Bool.and_false]

public theorem bv8_sext32_sgt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((0#32 : BitVec 32).slt (b.signExtend 32) = true) ↔ b = 1#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_slt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = true) ↔ b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_sge0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = false) ↔ (b = 0#8 ∨ b = 1#8) := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_eq0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    b.signExtend 32 = 0#32 ↔ b = 0#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_dom_neg_of_not_pos_ne0 {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hnp : ¬ ((0#32 : BitVec 32).slt (b.signExtend 32) = true))
    (hnz : b.signExtend 32 ≠ 0#32) : b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl hnz
  · exact absurd (by decide) hnp
  · rfl

public theorem bv8_dom_zero_of_not_pos_neg {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hnp : ¬ ((0#32 : BitVec 32).slt (b.signExtend 32) = true))
    (hnn : ¬ ((b.signExtend 32).slt 0#32 = true)) : b = 0#8 := by
  rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd (by decide) hnp
  · exact absurd (by decide) hnn

public theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem m6ExtW2aRel_trans {e0 e1 e2 : List (BitVec 64)}
    (h01 : M6ExtW2aRel e0 e1) (h12 : M6ExtW2aRel e1 e2) : M6ExtW2aRel e0 e2 :=
  fun hi0 =>
    let ⟨hi1, hp01⟩ := h01 hi0
    let ⟨hi2, hp12⟩ := h12 hi1
    ⟨hi2, fun k h1 h8 => (hp12 k h1 h8).trans (hp01 k h1 h8)⟩

public theorem denseHdrBounds_max_vars_lt32 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.max_vars.toNat < 2 ^ 32 := by
  have hm := hb.max_vars_lt; unfold dimacsBound at hm; omega

public theorem arrLensOk_get {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} (ha : a ∈ as) :
    (vs a).length = expectedArrLen h a :=
  hl a ha

public theorem arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hl a ha).trans (expectedArrLen_congr_hdr hc a).symm

public theorem arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hl : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hl a (hsub ha)

/-! ## 2. Pure Arena Scanner, Permutation & Mutation Lemmas -/

public theorem arenaSkipShrk_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, p ≤ alen →
      p ≤ arenaSkipShrk ar alen p fuel ∧ arenaSkipShrk ar alen p fuel ≤ alen
  | p, 0, hp => by simp [arenaSkipShrk, Nat.min_eq_left hp]; exact hp
  | p, fuel + 1, hp => by
    unfold arenaSkipShrk; split
    · rename_i hlt; split
      · have ih := arenaSkipShrk_bounds (ar := ar) (alen := alen) (p := p + 1) (fuel := fuel)
          (by omega)
        omega
      · omega
    · omega

public theorem arenaSkipShrk_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat},
      (∀ i, p ≤ i → i < arenaSkipShrk ar1 alen p fuel → ar2[i]? = ar1[i]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel
  | _, 0, _ => rfl
  | p, fuel + 1, h => by
    unfold arenaSkipShrk; split
    · rename_i hlt
      have hp_lt : p < arenaSkipShrk ar1 alen p (fuel + 1) := by
        unfold arenaSkipShrk; simp only [hlt, ↓reduceIte]; split
        · have hb := arenaSkipShrk_bounds (ar := ar1) (alen := alen) (p := p + 1) (fuel := fuel)
            (by omega)
          omega
        · omega
      have hpeq := h p (Nat.le_refl _) hp_lt
      rw [hpeq]; split
      · rename_i hne
        exact arenaSkipShrk_congr fun i hi1 hi2 => h i (by omega) (by
          unfold arenaSkipShrk
          simp only [hlt, ↓reduceIte, hne, ne_eq, not_false_eq_true]; exact hi2)
      · rfl
    · rfl

public theorem arenaSkipShrk_hits_sentinel {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → t - p < fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32
  | _, 0, _, _, _, _, hfl => by omega
  | p, fuel + 1, t, hpt, ht, hsent, hfl => by
    have hplt : p < alen := by omega
    unfold arenaSkipShrk; simp only [hplt, ↓reduceIte]; split
    · rename_i hne
      have hpne : p ≠ t := by intro heq; subst heq; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4⟩ := arenaSkipShrk_hits_sentinel (ar := ar) (alen := alen)
        (p := p + 1) (fuel := fuel) (t := t) (by omega) ht hsent (by omega)
      exact ⟨t0, by omega, h2, h3, h4⟩
    · rename_i heq
      have hsent_p : ar[p]? = some 0xFFFFFFFF#32 := by
        cases hget : ar[p]? with
        | none =>
          exfalso
          have hge_p : ar.length ≤ p := by
            by_cases hlt_len : p < ar.length
            · rw [List.getElem?_eq_getElem hlt_len] at hget; cases hget
            · omega
          have hlt_t : t < ar.length := by
            by_cases hlt_len : t < ar.length
            · exact hlt_len
            · exfalso; rw [List.getElem?_eq_none (by omega)] at hsent; cases hsent
          omega
        | some v =>
          rw [hget, Option.getD_some] at heq
          have hv : v = 0xFFFFFFFF#32 := Classical.byContradiction heq
          rw [hv]
      exact ⟨p, Nat.le_refl _, hpt, rfl, hsent_p⟩

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (h3 : cref + 3 ≤ alen) :
    cref + 3 ≤ arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  have hnot : ¬ (cref + 3 > alen) := by omega
  unfold arenaNextOff; simp only [hnot, ↓reduceIte]; split
  · exact ⟨by omega, by omega⟩
  · split
    · rename_i hle_p _
      have hb := arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
        (fuel := alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)) (by omega)
      omega
    · exact ⟨by omega, by omega⟩

public theorem arenaNextOff_congr_block {ar1 ar2 : List (BitVec 32)} {alen r : Nat}
    (h0 : ar2[r]? = ar1[r]?) (h2 : ar2[r + 2]? = ar1[r + 2]?)
    (hpad : ∀ k, r + 3 + (ar1[r + 2]?.getD 0#32).toNat ≤ k →
      k < arenaNextOff ar1 alen r → ar2[k]? = ar1[k]?) :
    arenaNextOff ar2 alen r = arenaNextOff ar1 alen r := by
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

public theorem arenaScanRefs_disjoint {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r1 r2 : Nat},
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, h1, _, _ => by simp [arenaScanRefs] at h1
  | fuel + 1, pos, r1, r2, h1, h2, hlt => by
    unfold arenaScanRefs at h1 h2; split at h1
    · rename_i hle; simp only [hle, ↓reduceIte, List.mem_cons] at h1 h2
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · omega
      · exact (arenaScanRefs_mem_bounds h2').1
      · have := (arenaScanRefs_mem_bounds h1').1; omega
      · exact arenaScanRefs_disjoint h1' h2' hlt
    · simp at h1

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat},
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | 0, _, _ => rfl
  | fuel + 1, pos, h => by
    unfold arenaScanRefs at h ⊢; split
    · rename_i hle
      have hpos : arenaNextOff ar2 alen pos = arenaNextOff ar1 alen pos :=
        h pos (by simp [hle])
      rw [hpos]
      exact congrArg (pos :: ·) (arenaScanRefs_congr fun r hr => h r (by simp [hle, hr]))
    · rfl

public theorem arenaClauseRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat}
    (hnxt : ∀ r ∈ arenaClauseRefs ar1 alen, arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) :
    arenaClauseRefs ar2 alen = arenaClauseRefs ar1 alen :=
  arenaScanRefs_congr hnxt

public theorem arenaScanRefs_next_mem {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, alen - pos ≤ fuel →
      r ∈ arenaScanRefs ar alen pos fuel →
      (∀ x ∈ arenaScanRefs ar alen pos fuel,
        arenaNextOff ar alen x = alen ∨ arenaNextOff ar alen x + 3 ≤ alen) →
      arenaNextOff ar alen r = alen ∨
        arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel
  | 0, _, _, _, hr, _ => by simp [arenaScanRefs] at hr
  | fuel + 1, pos, r, hfl, hr, hchain => by
    unfold arenaScanRefs at hr hchain ⊢; split at hr
    · rename_i hle
      simp only [hle, ↓reduceIte, List.mem_cons] at hr hchain ⊢
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases hr with rfl | hrest
      · rcases hchain r (Or.inl rfl) with hend | hmore
        · exact Or.inl hend
        · right; right
          cases fuel with
          | zero => omega
          | succ f' => unfold arenaScanRefs; simp [hmore]
      · rcases arenaScanRefs_next_mem (fuel := fuel) (pos := arenaNextOff ar alen pos)
            (r := r) (by omega) hrest (fun x hx => hchain x (Or.inr hx)) with hend | hmem
        · exact Or.inl hend
        · exact Or.inr (Or.inr hmem)
    · simp at hr

public theorem arenaClauseRefs_zero_mem {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cur_vars alen ar) (hpos : 0 < alen) :
    0 ∈ arenaClauseRefs ar alen := by
  have h3 : 3 ≤ alen := ha.len_ok.resolve_left (by omega)
  unfold arenaClauseRefs
  cases h : alen with
  | zero => omega
  | succ f => unfold arenaScanRefs; simp [← h, h3]

public theorem arenaClauseRefs_next_mem {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cur_vars alen ar)
    {r : Nat} (hr : r ∈ arenaClauseRefs ar alen) :
    arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r ∈ arenaClauseRefs ar alen :=
  arenaScanRefs_next_mem (by omega) hr fun x hx => (ha.refs_wf x hx).2.2.2.2

public theorem arenaClauseLits_length {ar : List (BitVec 32)} {r : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    (arenaClauseLits ar r).length = arenaClauseSize ar r := by
  unfold arenaClauseLits; simp; omega

public theorem arenaClauseLits_getElem {ar : List (BitVec 32)} {r k : Nat}
    (hk : k < arenaClauseSize ar r) (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    (arenaClauseLits ar r)[k]'(by rw [arenaClauseLits_length hbd]; exact hk) =
      (ar[r + 3 + k]'(by omega)).toNat := by
  simp [arenaClauseLits]

public theorem arenaClauseLits_mem_iff {ar : List (BitVec 32)} {r l : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    l ∈ arenaClauseLits ar r ↔
      ∃ k < arenaClauseSize ar r, (ar[r + 3 + k]?.getD 0#32).toNat = l := by
  constructor
  · intro hl
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hl
    rw [arenaClauseLits_length hbd] at hk
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa [arenaClauseLits_getElem hk hbd] using heq
  · rintro ⟨k, hk, heq⟩
    have hmem : (arenaClauseLits ar r)[k]'(by rw [arenaClauseLits_length hbd]; exact hk) ∈
        arenaClauseLits ar r := List.getElem_mem _
    rw [arenaClauseLits_getElem hk hbd] at hmem
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at heq
    rwa [heq] at hmem

public theorem arenaClauseLits_eq_of_hold {ar1 ar2 : List (BitVec 32)} {r : Nat}
    (hbd1 : r + 3 + arenaClauseSize ar1 r ≤ ar1.length)
    (hbd2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length)
    (hsz : arenaClauseSize ar2 r = arenaClauseSize ar1 r)
    (hlits : ∀ j < arenaClauseSize ar1 r, ar2[r + 3 + j]? = ar1[r + 3 + j]?) :
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  refine List.ext_getElem (by rw [arenaClauseLits_length hbd2, arenaClauseLits_length hbd1, hsz])
    fun k hk2 hk1 => ?_
  have hk : k < arenaClauseSize ar1 r := by rwa [arenaClauseLits_length hbd1] at hk1
  have hk' : k < arenaClauseSize ar2 r := by omega
  rw [arenaClauseLits_getElem hk' hbd2, arenaClauseLits_getElem hk hbd1]
  have heq := hlits k hk
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
  rw [Option.some.inj heq]

public theorem arenaPermEq_refl (alen : Nat) (ar : List (BitVec 32)) :
    ArenaPermEq alen ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩

public theorem arenaPermEq_trans {alen : Nat} {ar1 ar2 ar3 : List (BitVec 32)}
    (h12 : ArenaPermEq alen ar1 ar2) (h23 : ArenaPermEq alen ar2 ar3) :
    ArenaPermEq alen ar1 ar3 :=
  ⟨h23.1.trans h12.1, fun r hr =>
    let ⟨s1, g1, p1⟩ := h12.2 r hr
    let ⟨s2, g2, p2⟩ := h23.2 r (h12.1.symm ▸ hr)
    ⟨s2.trans s1, g2.trans g1, p2.trans p1⟩⟩

private theorem list_set_swap_perm_lt {α : Type} (xs : List α) {a b : Nat}
    (hab : a < b) (hb : b < xs.length) :
    List.Perm ((xs.set a (xs[b]'hb)).set b (xs[a]'(by omega))) xs := by
  let pre := xs.take a
  let mid := (xs.drop (a + 1)).take (b - a - 1)
  let suf := xs.drop (b + 1)
  have hpre : pre.length = a := by simp [pre]; omega
  have hmid : mid.length = b - a - 1 := by simp [mid]; omega
  have hsuf : suf.length = xs.length - b - 1 := by simp [suf]; omega
  have hsplit : ∀ (ys : List α) (x y : α) (hl : ys.length = xs.length),
      ys[a]'(by omega) = x → ys[b]'(by omega) = y →
      (∀ j (hj : j < ys.length), j ≠ a → j ≠ b → ys[j]'hj = xs[j]'(by omega)) →
      ys = pre ++ (x :: (mid ++ [y])) ++ suf := by
    intro ys x y hl hya hyb hoth
    refine List.ext_getElem (by simp [hpre, hmid, hsuf]; omega) fun j hj1 _ => ?_
    by_cases h1 : j < a
    · rw [List.getElem_append_left (by simp [hpre, hmid]; omega),
        List.getElem_append_left (by omega)]
      simp only [pre, List.getElem_take]; exact hoth j hj1 (by omega) (by omega)
    · by_cases h2 : j = a
      · subst j; rw [List.getElem_append_left (by simp [hpre, hmid]),
          List.getElem_append_right (by omega)]; simp [hpre, hya]
      · by_cases h3 : j < b
        · rw [List.getElem_append_left (by simp [hpre, hmid]; omega),
            List.getElem_append_right (by omega)]
          simp only [show j - pre.length = (j - a - 1) + 1 by omega, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          simp only [mid, List.getElem_take, List.getElem_drop,
            show a + 1 + (j - a - 1) = j by omega]
          exact hoth j hj1 (by omega) (by omega)
        · by_cases h4 : j = b
          · subst j; rw [List.getElem_append_left (by simp [hpre, hmid]; omega),
              List.getElem_append_right (by omega)]
            simp only [show b - pre.length = (b - a - 1) + 1 by omega, List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]; simp [hmid, hyb]
          · rw [List.getElem_append_right (by simp [hpre, hmid]; omega)]
            simp only [suf, List.getElem_drop,
              show b + 1 + (j - (pre ++ x :: (mid ++ [y])).length) = j by
                simp [hpre, hmid]; omega]
            exact hoth j hj1 h2 h4
  have hxs := hsplit xs (xs[a]'(by omega)) (xs[b]'hb) rfl rfl rfl (fun _ _ _ _ => rfl)
  have hsw := hsplit ((xs.set a (xs[b]'hb)).set b (xs[a]'(by omega))) (xs[b]'hb)
    (xs[a]'(by omega)) (by simp)
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)])
    (by rw [List.getElem_set_self (by simp; omega)])
    (fun j _ hja hjb => by
      rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hja)])
  have h1 : List.Perm (mid ++ [xs[a]'(by omega)]) (xs[a]'(by omega) :: mid) := by simp
  have h2 : List.Perm (xs[b]'hb :: mid) (mid ++ [xs[b]'hb]) := by
    simpa using (List.perm_middle (l₁ := mid) (l₂ := []) (a := xs[b]'hb)).symm
  have hp : List.Perm (pre ++ (xs[b]'hb :: (mid ++ [xs[a]'(by omega)])) ++ suf)
      (pre ++ (xs[a]'(by omega) :: (mid ++ [xs[b]'hb])) ++ suf) :=
    (((h1.cons _).trans ((List.Perm.swap _ _ mid).trans (h2.cons _))).append_left pre).append_right
      suf
  exact (List.Perm.of_eq hsw).trans (hp.trans (List.Perm.of_eq hxs.symm))

public theorem swapClauseLits_perm {ar : List (BitVec 32)} {p sz a b : Nat}
    (ha : a < sz) (hb : b < sz) (hbd : p + 3 + sz ≤ ar.length) :
    let pa := p + 3 + a; let pb := p + 3 + b
    let ar' := (ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))
    List.Perm (((ar'.drop (p + 3)).take sz).map BitVec.toNat)
      (((ar.drop (p + 3)).take sz).map BitVec.toNat) := by
  intro pa pb ar'
  have hlen1 : ((ar.drop (p + 3)).take sz).length = sz := by simp; omega
  have h1 : (ar'.drop (p + 3)).take sz =
      (((ar.drop (p + 3)).take sz).set a (((ar.drop (p + 3)).take sz)[b]'(by omega))).set b
        (((ar.drop (p + 3)).take sz)[a]'(by omega)) := by
    refine List.ext_getElem (by simp [ar']) fun j hj1 _ => ?_
    have hjsz : j < sz := by simp [ar'] at hj1; omega
    simp only [List.getElem_take, List.getElem_drop, ar', pa, pb]
    by_cases hjb : j = b
    · subst hjb; rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp; omega)]
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hjb)]
      by_cases hja : j = a
      · subst hja
        rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp; omega)]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hja)]
        simp only [List.getElem_take, List.getElem_drop]
  rw [h1]
  by_cases hlt : a < b
  · exact (list_set_swap_perm_lt ((ar.drop (p + 3)).take sz) hlt (by omega)).map BitVec.toNat
  · by_cases heq_ab : a = b
    · subst heq_ab
      have heq :
          (((ar.drop (p + 3)).take sz).set a (((ar.drop (p + 3)).take sz)[a]'(by omega))).set a
            (((ar.drop (p + 3)).take sz)[a]'(by omega)) =
          (ar.drop (p + 3)).take sz := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        by_cases hja : j = a
        · subst hja; simp
        · rw [List.getElem_set_ne (Ne.symm hja), List.getElem_set_ne (Ne.symm hja)]
      rw [heq]
    · have hgt : b < a := by omega
      have hswap :
          (((ar.drop (p + 3)).take sz).set a (((ar.drop (p + 3)).take sz)[b]'(by omega))).set b
            (((ar.drop (p + 3)).take sz)[a]'(by omega)) =
          (((ar.drop (p + 3)).take sz).set b (((ar.drop (p + 3)).take sz)[a]'(by omega))).set a
            (((ar.drop (p + 3)).take sz)[b]'(by omega)) := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        by_cases hjb : j = b
        · subst hjb; rw [List.getElem_set_self (by simp; omega), List.getElem_set_ne (by omega),
            List.getElem_set_self (by simp; omega)]
        · by_cases hja : j = a
          · subst hja; rw [List.getElem_set_ne (Ne.symm hjb),
              List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp; omega)]
          · rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hja),
              List.getElem_set_ne (Ne.symm hja), List.getElem_set_ne (Ne.symm hjb)]
      rw [hswap]
      exact (list_set_swap_perm_lt ((ar.drop (p + 3)).take sz) hgt (by omega)).map BitVec.toNat

public theorem modifyClauseBody_preserves_arena {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar ar' : List (BitVec 32)} (halen : alen ≤ ar.length) (hlen_ar : ar'.length = ar.length)
    (ha : ArenaClausesInv F_cur cur_vars alen ar) {p : Nat} (hp : p ∈ arenaClauseRefs ar alen)
    (hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]?)
    (h2 : ar'[p + 2]? = ar[p + 2]?)
    (hperm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p)) :
    ArenaClausesInv F_cur cur_vars alen ar' ∧ ArenaPermEq alen ar ar' := by
  have hpwf := ha.refs_wf p hp
  have hne_out : ∀ r ∈ arenaClauseRefs ar alen, r ≠ p →
      (r + 3 + arenaClauseSize ar r ≤ p ∧ arenaNextOff ar alen r ≤ p) ∨
      (p + 3 + arenaClauseSize ar p ≤ arenaNextOff ar alen p ∧
        arenaNextOff ar alen p ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := arenaScanRefs_disjoint hr hp hlt
                       have := (ha.refs_wf r hr).2.2.1; omega,
        arenaScanRefs_disjoint hr hp hlt⟩
    · exact Or.inr ⟨hpwf.2.2.1, arenaScanRefs_disjoint hp hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; by_cases hrc : r = p
    · subst r
      exact arenaNextOff_congr_block (hout p (Or.inl (by omega))) h2
        (fun i hi _ => hout i (Or.inr hi))
    · refine arenaNextOff_congr_block ?_ ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact hout r (Or.inl (by omega))
        · exact hout r (Or.inr (by omega))
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact hout (r + 2) (Or.inl (by omega))
        · exact hout (r + 2) (Or.inr (by omega))
      · intro idx _ hi2; rcases hne_out r hr hrc with ⟨_, hle⟩ | ⟨_, hgt⟩
        · exact hout idx (Or.inl (by omega))
        · exact hout idx (Or.inr (by have := (ha.refs_wf r hr).2.2.1; omega))
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen :=
    arenaClauseRefs_congr hnxt
  have hmeta : ∀ r ∈ arenaClauseRefs ar alen,
      arenaHdr ar' r = arenaHdr ar r ∧ arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r := fun r hr => by
    by_cases hrp : r = p
    · subst r; have h0 := hout p (Or.inl (by omega))
      exact ⟨by unfold arenaHdr; rw [h0],
        by unfold arenaClauseSize; rw [h2],
        by unfold arenaClauseGarb arenaHdr; rw [h0]⟩
    · rcases hne_out r hr hrp with ⟨_, _⟩ | ⟨_, _⟩
      · have h0 := hout r (Or.inl (by omega))
        have hs := hout (r + 2) (Or.inl (by omega))
        exact ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseSize; rw [hs],
          by unfold arenaClauseGarb arenaHdr; rw [h0]⟩
      · have h0 := hout r (Or.inr (by omega))
        have hs := hout (r + 2) (Or.inr (by omega))
        exact ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseSize; rw [hs],
          by unfold arenaClauseGarb arenaHdr; rw [h0]⟩
  have hperm_all : ∀ r ∈ arenaClauseRefs ar alen,
      (arenaClauseLits ar' r).Perm (arenaClauseLits ar r) := fun r hr => by
    by_cases hrp : r = p
    · subst r; exact hperm
    · have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by
        have := (ha.refs_wf r hr).2.2.1; have := (ha.refs_wf r hr).2.2.2.1; omega
      have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
        rw [(hmeta r hr).2.1, hlen_ar]; exact hbd1
      have heq := arenaClauseLits_eq_of_hold hbd1 hbd2 (hmeta r hr).2.1 fun j _ => by
        rcases hne_out r hr hrp with ⟨_, _⟩ | ⟨_, _⟩
        · exact hout (r + 3 + j) (Or.inl (by omega))
        · exact hout (r + 3 + j) (Or.inr (by omega))
      rw [heq]
  refine ⟨⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, hrefs, fun r hr =>
    ⟨(hmeta r hr).2.1, (hmeta r hr).2.2, hperm_all r hr⟩⟩
  · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
    rw [hnxt r hr, (hmeta r hr).2.1]; exact hwf
  · intro r hr hsh; rw [hrefs] at hr; rw [(hmeta r hr).1] at hsh
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh
    have hr3 := (ha.refs_wf r hr).1
    have hget_r : ar[r]? = some (arenaHdr ar r) := by
      unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := arenaNextOff_hits_sentinel hr3
      (by rw [hget_r, Option.getD_some]; exact hsh) ht1 ht2 hsent
    have hnxt_le := (ha.refs_wf r hr).2.2.2.1
    refine ⟨t0, by rw [(hmeta r hr).2.1]; exact ht0_lo, by omega, ?_⟩
    by_cases hrp : r = p
    · subst r; rw [hout t0 (Or.inr ht0_lo)]; exact ht0_sent
    · rcases hne_out r hr hrp with ⟨_, _⟩ | ⟨_, _⟩
      · rw [hout t0 (Or.inl (by omega))]; exact ht0_sent
      · rw [hout t0 (Or.inr (by have := (ha.refs_wf r hr).2.2.1; omega))]; exact ht0_sent
  · intro r hr hng l hl; rw [hrefs] at hr; rw [(hmeta r hr).2.2] at hng
    exact ha.lits_lt r hr hng l ((hperm_all r hr).mem_iff.mp hl)
  · intro r hr hng; rw [hrefs] at hr; rw [(hmeta r hr).2.2] at hng
    exact entails_of_mem_or_false (ha.entails r hr hng) fun l hl =>
      Or.inl ((hperm_all r hr).mem_iff.mpr hl)

public theorem arenaClausesInv_markGarb {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (halen : alen ≤ ar.length)
    (ha : ArenaClausesInv F_cur cur_vars alen ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar alen) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00080000#32)
    arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
    ArenaClausesInv F_cur cur_vars alen ar' ∧
    (ArenaVarsNodup alen ar → ArenaVarsNodup alen ar') ∧
    (∀ ll, LastLearnedWf alen ar ll → LastLearnedWf alen ar' ll) ∧
    (∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      arenaClauseLits ar' r = arenaClauseLits ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r) := by
  intro ar'
  have hcref_wf := ha.refs_wf cref href
  have har_len : cref < ar.length := by omega
  have hget_cref : ar[cref]? = some (arenaHdr ar cref) := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem har_len, Option.getD_some]
  have ha_cref : ar'[cref]? = some (arenaHdr ar cref ||| 0x00080000#32) :=
    List.getElem?_set_self har_len
  have hbits := bv32_or_garb_bits (arenaHdr ar cref)
  have hne_out : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      (r + 3 + arenaClauseSize ar r ≤ cref ∧ arenaNextOff ar alen r ≤ cref) ∨
      (cref + 3 ≤ arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := arenaScanRefs_disjoint hr href hlt
                       have := (ha.refs_wf r hr).2.2.1; omega,
        arenaScanRefs_disjoint hr href hlt⟩
    · exact Or.inr ⟨by omega, arenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; by_cases hrc : r = cref
    · subst r
      have h2eq : ar'[cref + 2]? = ar[cref + 2]? := List.getElem?_set_ne (by omega)
      have h1 : ¬ (cref + 3 > alen) := by omega
      have h2 : ¬ (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen) := by
        unfold arenaClauseSize at hcref_wf; omega
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2eq, h2, ha_cref, Option.getD_some, hbits.2.2]
      rw [show arenaHdr ar cref = ar[cref]?.getD 0#32 from rfl]
      split
      · exact arenaSkipShrk_congr fun i hi _ => List.getElem?_set_ne (by omega)
      · rfl
    · refine arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc)) ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (ha.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
      · intro i _ _; rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · have := (ha.refs_wf r hr).2.2.1; exact List.getElem?_set_ne (by omega)
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen := arenaClauseRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr; unfold arenaClauseSize; dsimp only [ar']
    by_cases hrc : r = cref
    · subst r; rw [List.getElem?_set_ne (by omega)]
    · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
      · have := (ha.refs_wf r hr).2.1; rw [List.getElem?_set_ne (by omega)]
      · rw [List.getElem?_set_ne (by omega)]
  have hgarb_cref : arenaClauseGarb ar' cref = true := by
    unfold arenaClauseGarb arenaHdr
    rw [ha_cref, Option.getD_some, bne_iff_ne]
    exact hbits.1
  have hoth : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      arenaClauseLits ar' r = arenaClauseLits ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r := fun r hr hne => by
    have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by
      have := (ha.refs_wf r hr).2.2.1; have := (ha.refs_wf r hr).2.2.2.1; omega
    have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq r hr, List.length_set]; exact hbd1
    refine ⟨arenaClauseLits_eq_of_hold hbd1 hbd2 (hsz_eq r hr) fun j _ => ?_, ?_⟩
    · rcases hne_out r hr hne with ⟨_, _⟩ | ⟨_, _⟩
      · exact List.getElem?_set_ne (by omega)
      · exact List.getElem?_set_ne (by omega)
    · unfold arenaClauseGarb arenaHdr; dsimp only [ar']
      rw [List.getElem?_set_ne (Ne.symm hne)]
  have ha' : ArenaClausesInv F_cur cur_vars alen ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
      rw [hnxt r hr, hsz_eq r hr]; exact hwf
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold arenaHdr at hsh ⊢
          simpa [ha_cref, hget_cref, hbits.2.2] using hsh
        · unfold arenaHdr at hsh ⊢; simpa [ar', List.getElem?_set_ne (Ne.symm hrc)] using hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      have hget_r : ar[r]? = some (arenaHdr ar r) := by
        have hr3 := (ha.refs_wf r hr).1
        unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := arenaNextOff_hits_sentinel (ha.refs_wf r hr).1
        (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have ht0_ne : t0 ≠ cref := by
        by_cases hrc : r = cref
        · subst r; have := (ha.refs_wf cref hr).2.1; omega
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := (ha.refs_wf r hr).2.1; omega
      refine ⟨t0, by rw [hsz_eq r hr]; exact ht0_lo,
        by have := (ha.refs_wf r hr).2.2.2.1; omega, ?_⟩
      dsimp only [ar']; rw [List.getElem?_set_ne ht0_ne.symm]; exact ht0_sent
    · intro r hr hng l hl; rw [hrefs] at hr
      have hne : r ≠ cref := fun h => by subst h; rw [hgarb_cref] at hng; cases hng
      rw [(hoth r hr hne).2] at hng; rw [(hoth r hr hne).1] at hl
      exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      have hne : r ≠ cref := fun h => by subst h; rw [hgarb_cref] at hng; cases hng
      rw [(hoth r hr hne).2] at hng; rw [(hoth r hr hne).1]
      exact ha.entails r hr hng
  refine ⟨hrefs, ha', fun hnd r hr hng => ?_, fun ll hll i hi => ?_, hoth⟩
  · rw [hrefs] at hr
    have hne : r ≠ cref := fun h => by subst h; rw [hgarb_cref] at hng; cases hng
    rw [(hoth r hr hne).2] at hng; rw [(hoth r hr hne).1]
    exact hnd r hr hng
  · rw [hrefs]; exact hll i hi

/-! ## 3. Watch Slice & Mode-Indexed Watch Helpers -/

public theorem watchSliceOk_mono {F F' : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F)) (hcv : cv ≤ cv')
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hw : ∀ j < rem, wstk'[p + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F' cv' al' ar' wstk' lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne (by omega)
      (CNF.entails_clause_trans hF hent) (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @large p rem w0 cref hp1 hp2 hf hlt hcr _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hlt (href _ hcr)
      (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem watchSliceOk_relocate {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @large p rem w0 cref hp1 hp2 hf hlt hcr _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hlt hcr
      (ih (p' := p' + 2) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem watchSliceOk_append_large {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hcr : wstk'[p' + rem + 1]? = some cref)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchSliceOk F cv al ar wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty =>
    exact .large (by simpa using hw0) (by simpa [Nat.add_assoc] using hcr) hfl hlt href .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hn hl he
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))
  | @large p rem w cr hp1 hp2 hf2 hlt2 hcr2 _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf2 hlt2 hcr2
      (ih (p' := p' + 2)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))

public theorem denseWatchSliceOk_toWatchSliceOk {F : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hn hl he _ ih => exact .bin hp hf hn hl he ih
  | occ hp1 hp2 hf _ hlt hcr _ ih => exact .large hp1 hp2 hf hlt hcr ih

public theorem denseWatchesInv_toWatchesInv {F : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} (h : DenseWatchesInv F cv al wl ar wvec wstk) :
    WatchesInv F cv al wl ar wvec wstk :=
  ⟨h.layout, fun l hl => denseWatchSliceOk_toWatchSliceOk (h.slices l hl)⟩

public theorem denseWatchSliceOk_mono {F F' : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F)) (hcv : cv ≤ cv')
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hw : ∀ j < rem, wstk'[p + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem) :
    DenseWatchSliceOk F' cv' al' ar' wstk' lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne (by omega)
      (CNF.entails_clause_trans hF hent) (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @occ p rem w0 cref hp1 hp2 hf hge3 hlt hcr _ ih =>
    refine .occ (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hge3 hlt (href _ hcr)
      (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem denseWatchSliceOk_relocate {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem) :
    DenseWatchSliceOk F cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @occ p rem w0 cref hp1 hp2 hf hge3 hlt hcr _ ih =>
    refine .occ (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hge3 hlt hcr
      (ih (p' := p' + 2) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem denseWatchSliceOk_append_occ {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hcr : wstk'[p' + rem + 1]? = some cref)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hge3 : 3 ≤ w0.toNat) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    DenseWatchSliceOk F cv al ar wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty =>
    exact .occ (by simpa using hw0) (by simpa [Nat.add_assoc] using hcr) hfl hge3 hlt href .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hn hl he
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))
  | @occ p rem w cr hp1 hp2 hf2 hge2 hlt2 hcr2 _ ih =>
    refine .occ (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf2 hge2 hlt2 hcr2
      (ih (p' := p' + 2)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))

public theorem denseSlice_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    1 ≤ rem ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    DenseWatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1) := by
  cases hslice with
  | empty => simp at hpos
  | @bin _ rem' w0' hp' _ _ hlt hent hrest =>
    rw [hp'] at hp; cases hp; exact ⟨by omega, hlt, hent, hrest⟩
  | @occ _ _ _ _ hp' _ hocc =>
    rw [hp'] at hp; cases hp; exact absurd hocc hbin

public theorem denseSlice_step_occ {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hocc : (w0 &&& 0x80000000#32) = 0#32) :
    ∃ (cref : BitVec 32),
      2 ≤ rem ∧ wstk[p + 1]? = some cref ∧ 3 ≤ w0.toNat ∧ cref.toNat < 0x80000000 ∧
      cref.toNat ∈ arenaClauseRefs ar al ∧
      DenseWatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2) := by
  cases hslice with
  | empty => simp at hpos
  | @bin _ _ _ hp' hbin =>
    rw [hp'] at hp; cases hp; exact absurd hocc hbin
  | @occ _ rem' w0' cref hp' hp1 _ hsz hlt href hrest =>
    rw [hp'] at hp; cases hp
    exact ⟨cref, by omega, hp1, hsz, hlt, href, hrest⟩

public theorem denseSlice_congr {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p p' rem rem' : Nat}
    (hp : p = p') (hrem : rem = rem')
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p' rem' := by
  subst hp hrem; exact h

public theorem modeWatchesInv_layout {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    WatchStackLayout cv wl wvec wstk := by
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h
  · exact h.layout
  · exact h.layout

public theorem modeWatchesInv_with_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al) :
    ModeWatchesInv F_cur cv al wl dm ar' wvec wstk := by
  have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h ⊢
  · exact ⟨h.layout, fun l hl =>
      watchSliceOk_mono hent (Nat.le_refl _) href (fun _ _ => rfl) (h.slices l hl)⟩
  · exact ⟨h.layout, fun l hl =>
      denseWatchSliceOk_mono hent (Nat.le_refl _) href (fun _ _ => rfl) (h.slices l hl)⟩

public theorem modeWatchesInv_mono {F F' : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (h : ModeWatchesInv F cv al wl dm ar wvec wstk) :
    ModeWatchesInv F' cv al wl dm ar wvec wstk := by
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h ⊢
  · exact ⟨h.layout, fun l hl =>
      watchSliceOk_mono hF (Nat.le_refl _) (fun _ r => r) (fun _ _ => rfl) (h.slices l hl)⟩
  · exact ⟨h.layout, fun l hl =>
      denseWatchSliceOk_mono hF (Nat.le_refl _) (fun _ r => r) (fun _ _ => rfl) (h.slices l hl)⟩

public theorem modeWatchesInv_to_sparse {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl 0#64 ar wvec wstk := by
  simp only [ModeWatchesInv, ↓reduceIte]
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h
  · exact h
  · exact denseWatchesInv_toWatchesInv h

/-! ## 4. CNF Resolution, `Level0WitnessInv` & `CoreWitnessInv` Helpers -/

public theorem dense_vals_true_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hlt : l < 2 * h.cur_vars.toNat) (htrue : vs.values[l]?.getD 0#8 = 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l]) :=
  hw.vals_level0_sound l hlt htrue

public theorem dense_vals_false_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hlt : l < 2 * h.cur_vars.toNat) (hfalse : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) :=
  hw.vals_level0_sound _ (by have := nat_xor1_div2 l; omega) ((hw.vals_neg_iff l hlt).mp hfalse)

public theorem dense_resolve_bin_unit {F : CNF Nat} {l a b : Nat}
    (hbin : F.EntailsClause (cnfClause [a, b])) (heq : a = l ∨ b = l)
    (hneg : F.EntailsClause (cnfClause [l ^^^ 1])) :
    F.EntailsClause (cnfClause [if a = l then b else a]) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hbin α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hneg α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s1 s2 ⊢
  have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
    simpa [litNeg] using evalLitVal_litNeg α l
  rw [hnl] at s2
  rcases heq with rfl | rfl
  · cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all
  · by_cases hal : a = b
    · subst hal; cases ha : evalLitVal α a <;> simp_all
    · simp only [hal, ↓reduceIte]
      cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all

public theorem dense_unsat_of_lit_neg {F : CNF Nat} {l : Nat}
    (hp : F.EntailsClause (cnfClause [l])) (hn : F.EntailsClause (cnfClause [l ^^^ 1])) :
    F.Unsat := by
  refine unsat_of_entails_nil (CNF.entails_clause_def.mpr fun α hα => ?_)
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hp α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hn α hα)
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s1 s2
  have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
    simpa [litNeg] using evalLitVal_litNeg α l
  rw [hnl, s1] at s2; simp at s2

public theorem dense_clause_all_false_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {cl : List Nat} (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hlts : ∀ l ∈ cl, l < 2 * h.cur_vars.toNat)
    (hvals : ∀ l ∈ cl, vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).Unsat :=
  unsat_of_entails_nil (entails_of_mem_or_false hent fun l hl =>
    Or.inr (dense_vals_false_entails hw (hlts l hl) (hvals l hl)))

public theorem dense_clause_one_unass_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {cl : List Nat} (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hlts : ∀ l ∈ cl, l < 2 * h.cur_vars.toNat) {u : Nat}
    (hother : ∀ l ∈ cl, l ≠ u → vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [u]) :=
  entails_of_mem_or_false hent fun l hl => by
    by_cases hlu : l = u
    · subst hlu; exact Or.inl List.mem_cons_self
    · exact Or.inr (dense_vals_false_entails hw (hlts l hl) (hother l hl hlu))

public theorem level0WitnessInv_inconsistent_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.ext_sound.2 (hw.inconsistent_sound hinc)

public theorem coreWitnessInv_inconsistent_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.ext_sound.2 (hw.inconsistent_sound hinc)

public theorem level0WitnessInv_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hdv
  have ht := hw.trail_vals_true i hi
  rcases (litVar_eq_iff _ l).mp hdv with h1 | h2
  · rw [h1, hz] at ht; cases ht
  · simp only [litNeg] at h2
    have hff := (hw.vals_neg_iff l hl).mpr (by rwa [← h2])
    rw [hz] at hff; cases hff

public theorem level0WitnessInv_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hw.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hw.trail_lits_lt i hi; omega) (by omega)
    (level0WitnessInv_vals_zero_not_trail hw hl hun)

public theorem level0WitnessInv_set_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (huns : (cnfOfClauses F_cur).Unsat) :
    Level0WitnessInv F0 F_cur (h.set_inconsistent 1#64) vs :=
  { hw with inconsistent_sound := fun _ => huns }

public theorem level0WitnessInv_unsat_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) (huns : F0.Unsat) :
    Level0WitnessInv F0 ([] :: F_cur) (h.set_inconsistent 1#64) vs := by
  have hnil_uns : (cnfOfClauses ([] :: F_cur)).Unsat := by
    rw [CNF.unsat_iff_not_sat]; intro α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hsat
    have h0 := (clause_sat_cnfClause_iff α []).mp (hsat [] List.mem_cons_self)
    rcases h0 with ⟨_, hmem, _⟩; exact nomatch hmem
  have hent : (cnfOfClauses ([] :: F_cur)).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; intro α hsat
    exfalso; exact (CNF.unsat_iff_not_sat.mp hnil_uns) α hsat
  exact
    { cur_level_zero := hw.cur_level_zero
      ext_sound := ⟨fun cl hcl => by
        rcases List.mem_cons.mp hcl with rfl | hmem
        · exact fun _ hx => nomatch hx
        · exact hw.ext_sound.1 cl hmem, fun _ => huns⟩
      inconsistent_sound := fun _ => hnil_uns
      arena :=
        { len_ok := hw.arena.len_ok, refs_wf := hw.arena.refs_wf
          shrk_term := hw.arena.shrk_term, lits_lt := hw.arena.lits_lt
          entails := fun r hr hng => CNF.entails_clause_trans hent (hw.arena.entails r hr hng) }
      watches := modeWatchesInv_mono hent hw.watches
      trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain, vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true, vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := fun l hl h1 =>
        CNF.entails_clause_trans hent (hw.vals_level0_sound l hl h1)
      trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := hw.srch_ok }

public theorem coreWitnessInv_unsat_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (huns : F0.Unsat) :
    CoreWitnessInv F0 ([] :: F_cur) (h.set_inconsistent 1#64) vs := by
  have hnil_uns : (cnfOfClauses ([] :: F_cur)).Unsat := by
    rw [CNF.unsat_iff_not_sat]; intro α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hsat
    have h0 := (clause_sat_cnfClause_iff α []).mp (hsat [] List.mem_cons_self)
    rcases h0 with ⟨_, hmem, _⟩; exact nomatch hmem
  have hent : (cnfOfClauses ([] :: F_cur)).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; intro α hsat
    exfalso; exact (CNF.unsat_iff_not_sat.mp hnil_uns) α hsat
  exact
    { ext_sound := ⟨fun cl hcl => by
        rcases List.mem_cons.mp hcl with rfl | hmem
        · exact fun _ hx => nomatch hx
        · exact hw.ext_sound.1 cl hmem, fun _ => huns⟩
      inconsistent_sound := fun _ => hnil_uns
      arena :=
        { len_ok := hw.arena.len_ok, refs_wf := hw.arena.refs_wf
          shrk_term := hw.arena.shrk_term, lits_lt := hw.arena.lits_lt
          entails := fun r hr hng => CNF.entails_clause_trans hent (hw.arena.entails r hr hng) }
      watches := modeWatchesInv_mono hent hw.watches
      cur_level_le := hw.cur_level_le, trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup, vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff, trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := hw.vals_pos_on_trail, vals_lvl_le := hw.vals_lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      vals_level0_sound := fun l hl h1 hl0 =>
        CNF.entails_clause_trans hent (hw.vals_level0_sound l hl h1 hl0)
      trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt
      reason_inv := fun idx hidx hrs => by
        have h := hw.reason_inv idx hidx hrs
        dsimp only at h ⊢
        split at h <;> split
        · exact ⟨h.1, CNF.entails_clause_trans hent h.2.1, h.2.2⟩
        · rename_i h1 h2; exact absurd h1 h2
        · rename_i h1 h2; exact absurd h2 h1
        · exact h
      reason_lit_mem := hw.reason_lit_mem
      srch_ok := hw.srch_ok }

public theorem arenaLargeSrchOk_markGarb {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (halen : alen ≤ ar.length) (ha : ArenaClausesInv F_cur cur_vars alen ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar alen)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00080000#32)
    arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  intro ar'
  obtain ⟨hrefs, _, _, _, _⟩ := arenaClausesInv_markGarb halen ha href
  have hcref_wf := ha.refs_wf cref href
  have hlt : cref < ar.length := by omega
  have hdisj : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      (r + 3 + arenaClauseSize ar r ≤ cref) ∨
      (cref + 3 + arenaClauseSize ar cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have := arenaScanRefs_disjoint hr href h1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint href hr h2; have := hcref_wf.2.2.1; omega
  have hgarb_c : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = true := by
    dsimp only [ar']; rw [List.getElem?_set_self hlt, Option.getD_some, bne_iff_ne]
    exact (bv32_or_garb_bits (arenaHdr ar cref)).1
  intro r hr hng; rw [hrefs] at hr
  by_cases hrc : r = cref
  · subst hrc; rw [hgarb_c] at hng; cases hng
  · have hne0 : cref ≠ r := Ne.symm hrc
    have hne1 : cref ≠ r + 1 := by
      rcases hdisj r hr hrc with h1 | h2
      · have := (ha.refs_wf r hr).2.1; omega
      · omega
    have hne2 : cref ≠ r + 2 := by
      rcases hdisj r hr hrc with h1 | h2
      · have := (ha.refs_wf r hr).2.1; omega
      · omega
    have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      dsimp only [ar'] at hng; rwa [List.getElem?_set_ne hne0] at hng
    have h0 := hsrch r hr hng0
    dsimp only [ar']
    rwa [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]

public theorem denseWatchLargeOk_markGarb {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hwat : DenseWatchLargeOk h vs) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    DenseWatchLargeOk (h.set_arena_garbage ag') { vs with arena := ar' } := by
  intro ar' hdm l hl
  obtain ⟨hrefs, _, _, _, _⟩ := arenaClausesInv_markGarb halen ha href
  have hcref_wf := ha.refs_wf cref href
  have hlt : cref < vs.arena.length := by omega
  have hdisj : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref →
      (r + 3 + arenaClauseSize vs.arena r ≤ cref) ∨
      (cref + 3 + arenaClauseSize vs.arena cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have := arenaScanRefs_disjoint hr href h1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint href hr h2; have := hcref_wf.2.2.1; omega
  have hgarb_c : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = true := by
    dsimp only [ar']; rw [List.getElem?_set_self hlt, Option.getD_some, bne_iff_ne]
    exact (bv32_or_garb_bits (arenaHdr vs.arena cref)).1
  have ⟨hnd, hall⟩ := hwat hdm l hl
  refine ⟨hnd, fun pr hmem => ?_⟩
  have ⟨h1, h2, h3⟩ := hall pr hmem
  refine ⟨h1, hrefs ▸ h2, fun hoom hng => ?_⟩
  by_cases hrc : pr.2.toNat = cref
  · rw [hrc] at hng; rw [hgarb_c] at hng; cases hng
  · have hne0 : cref ≠ pr.2.toNat := Ne.symm hrc
    have hng0 : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      dsimp only [ar'] at hng; rwa [List.getElem?_set_ne hne0] at hng
    have hne3 : cref ≠ pr.2.toNat + 3 := by
      rcases hdisj pr.2.toNat h2 hrc with h1' | h2'
      · have := (ha.refs_wf _ h2).2.1; omega
      · omega
    have hne4 : cref ≠ pr.2.toNat + 4 := by
      rcases hdisj pr.2.toNat h2 hrc with h1' | h2'
      · have := (ha.refs_wf _ h2).2.1; omega
      · omega
    dsimp only [ar']
    rw [List.getElem?_set_ne hne3, List.getElem?_set_ne hne4]
    exact h3 hoom hng0

public theorem level0WitnessInv_markGarb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hw : Level0WitnessInv F0 F_cur h vs) {cref : Nat}
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    let vs' := { vs with arena := ar' }
    let h' := h.set_arena_garbage ag'
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
    Level0WitnessInv F0 F_cur h' vs' ∧
    (ArenaVarsNodup h.arena_len.toNat vs.arena → ArenaVarsNodup h.arena_len.toNat ar') := by
  intro ar' vs' h'
  obtain ⟨hrefs, ha', hnd', _, _⟩ := arenaClausesInv_markGarb halen hw.arena href
  have hsrch' := arenaLargeSrchOk_markGarb halen hw.arena href hw.srch_ok
  exact ⟨hrefs,
    { hw with
      arena := ha'
      watches := modeWatchesInv_with_refs hw.watches (fun r hr => hrefs ▸ hr)
      srch_ok := hsrch' },
    hnd'⟩

public theorem coreWitnessInv_markGarb_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (ag' ni' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    let vs' := { vs with arena := ar' }
    let h' := (h.set_arena_garbage ag').set_num_irred ni'
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
    CoreWitnessInv F0 F_cur h' vs' ∧
    (ArenaVarsNodup h.arena_len.toNat vs.arena → ArenaVarsNodup h.arena_len.toNat ar') ∧
    (LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned →
      LastLearnedWf h.arena_len.toNat ar' vs.last_learned) := by
  intro ar' vs' h'
  obtain ⟨hrefs, ha', hnd', hll', _⟩ := arenaClausesInv_markGarb halen hw.arena href
  have hsrch' := arenaLargeSrchOk_markGarb halen hw.arena href hw.srch_ok
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hnone : ∀ idx < h.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => hw.level0_rsn_none idx hi (Nat.le_zero.mp (hcl0 ▸ hw.lvl_le idx hi))
  exact ⟨hrefs,
    { hw with
      arena := ha'
      watches := modeWatchesInv_with_refs hw.watches (fun r hr => hrefs ▸ hr)
      reason_inv := fun idx hi hne => absurd (hnone idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone idx hi) hne
      srch_ok := hsrch' },
    hnd', hll' vs.last_learned⟩

public theorem level0WitnessInv_assignLvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h densePropArrs vs)
    (hw : Level0WitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hfl_len : flags'.length = h.max_vars.toNat)
    (hph_len : phases'.length = h.max_vars.toNat)
    (unass' unfl' : BitVec 64) :
    let v := lit.toNat / 2
    let h' := ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed unfl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set v 0#32
        reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    DenseHdrBounds h' ∧ ArrLensOk h' densePropArrs vs' ∧ Level0WitnessInv F0 F_cur h' vs' := by
  intro v h' vs'
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned hw hlit hun
  have hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v :=
    level0WitnessInv_vals_zero_not_trail hw hlit hun
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hcv_le := hb.cur_vars_le
  have hmv32 : h.max_vars.toNat < 2 ^ 32 := denseHdrBounds_max_vars_lt32 hb
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_add : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    have : h.trail_end.toNat < 2 ^ 32 := by omega
    bv_omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have hb' : DenseHdrBounds h' :=
    { hb with
      trail_end_le := by
        change (h.trail_end + 1#64).toNat ≤ h.cur_vars.toNat
        rw [hte_add]; omega
      propagated_le := by
        change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat
        rw [hte_add]; have := hb.propagated_le; omega }
  have hlen' : ArrLensOk h' densePropArrs vs' := fun a ha => by
    have ha0 := hlen a ha
    cases a with
    | values =>
      change ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8).length =
        2 * h.max_vars.toNat
      simp [hvals_len]
    | flags => exact hfl_len
    | level => change (vs.level.set v 0#32).length = h.max_vars.toNat; simp [hlvl_len]
    | reason => change (vs.reason.set v 0xFFFFFFFF#32).length = h.max_vars.toNat; simp [hrsn_len]
    | trail =>
      change (vs.trail.set h.trail_end.toNat lit).length = h.max_vars.toNat; simp [htrl_len]
    | trail_pos =>
      change (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)).length = h.max_vars.toNat
      simp [htp_len]
    | phases => exact hph_len
    | watch_vec => exact ha0
    | arena => exact ha0
    | watch_stk => exact ha0
    | q_prev | q_next | q_stamp | heap | pos | score => exact ha0
    | _ => exact absurd ha (by decide)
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
  refine ⟨hb', hlen', ?_⟩
  refine
    { cur_level_zero := hw.cur_level_zero
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      trail_lits_lt := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; split
        · exact hlit
        · exact hw.trail_lits_lt i (by omega)
      trail_vars_nodup := fun i j hi hj hdv => by
        change i < (h.trail_end + 1#64).toNat at hi; change j < (h.trail_end + 1#64).toNat at hj
        rw [hte_add] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hdv
        by_cases hie : i = h.trail_end.toNat
        · by_cases hje : j = h.trail_end.toNat
          · exact hie.trans hje.symm
          · simp [hie, hje] at hdv; exact absurd hdv.symm (hnot_var j (by omega))
        · by_cases hje : j = h.trail_end.toNat
          · simp [hie, hje] at hdv; exact absurd hdv (hnot_var i (by omega))
          · simp [hie, hje] at hdv; exact hw.trail_vars_nodup i j (by omega) (by omega) hdv
      vals_domain := fun l hl => by
        rw [hvals_get l hl]
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          by_cases hp : l = lit.toNat
          · simp [hp]
          · simp only [hp, ↓reduceIte]; exact hw.vals_domain l hl
      vals_neg_iff := fun l hl => by
        have hl' : l < 2 * h.cur_vars.toNat := hl
        have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul hl'
        rw [hvals_get l hl', hvals_get (l ^^^ 1) hl1]
        by_cases hln : l = lit.toNat ^^^ 1
        · subst hln; simp [nat_xor1_xor1, hne_lit.symm]
        · by_cases hlp : l = lit.toNat
          · subst hlp; simp [hne_lit.symm]
          · have h1n : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun h => hlp (by
              have := congrArg (· ^^^ 1) h; rwa [nat_xor1_xor1, nat_xor1_xor1] at this)
            have h1p : l ^^^ 1 ≠ lit.toNat := fun h => hln (by
              have := congrArg (· ^^^ 1) h; rwa [nat_xor1_xor1] at this)
            simp only [hln, hlp, h1n, h1p, ↓reduceIte]
            exact hw.vals_neg_iff l hl
      trail_vals_true := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; rw [hvals_get _ hlit]; simp [hne_lit.symm]
        · simp only [hie, ↓reduceIte]
          have hi0 : i < h.trail_end.toNat := by omega
          have hl_lt := hw.trail_lits_lt i hi0
          have hnv : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := hnot_var i hi0
          have h1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 := fun h =>
            hnv (by rw [h, nat_xor1_div2])
          have h2 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun h => hnv (by rw [h])
          rw [hvals_get _ hl_lt]; simp only [h1, h2, ↓reduceIte]
          exact hw.trail_vals_true i hi0
      vals_lvl_zero := fun l hl h1 => by
        rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; dsimp only [vs', v]
            rw [List.getElem?_set_self (by rw [hlvl_len]; exact hv_lt)]; rfl
          · simp only [hp, ↓reduceIte] at h1
            have hne_v : l / 2 ≠ v := fun hdv => by
              rcases (litVar_eq_iff l lit.toNat).mp hdv with rfl | rfl <;> contradiction
            dsimp only [vs']
            rw [List.getElem?_set_ne (Ne.symm hne_v)]
            exact hw.vals_lvl_zero l hl h1
      vals_level0_sound := fun l hl h1 => by
        rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; exact hent
          · simp only [hp, ↓reduceIte] at h1
            exact hw.vals_level0_sound l hl h1
      trail_pos_inv := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; dsimp only [vs', v]
          rw [List.getElem?_set_self (by rw [htp_len]; exact hv_lt), Option.getD_some,
            bv32_ofNat_toNat (by omega)]
        · simp only [hie, ↓reduceIte]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
          exact hw.trail_pos_inv i (by omega)
      vals_level0_rsn_none := fun l hl h1 => by
        rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; dsimp only [vs', v]
            rw [List.getElem?_set_self (by rw [hrsn_len]; exact hv_lt)]; rfl
          · simp only [hp, ↓reduceIte] at h1
            have hne_v : l / 2 ≠ v := fun hdv => by
              rcases (litVar_eq_iff l lit.toNat).mp hdv with rfl | rfl <;> contradiction
            dsimp only [vs']
            rw [List.getElem?_set_ne (Ne.symm hne_v)]
            exact hw.vals_level0_rsn_none l hl h1
      srch_ok := hw.srch_ok }

/-- Variant of `level0WitnessInv_assignLvl0` for `Backtrack.assignAtLevelSpec` (`alvl = 0`)
with VMTF/VSIDS deactivation arrays (`q_prev, q_next, heap, pos`) and header cursors. -/
public theorem level0WitnessInv_assignLvl0_deact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h densePropArrs vs)
    (hw : Level0WitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hfl_len : flags'.length = h.max_vars.toNat) (hph_len : phases'.length = h.max_vars.toNat)
    (hqp_len : qp'.length = h.max_vars.toNat) (hqn_len : qn'.length = h.max_vars.toNat)
    (hhp_len : hp'.length = h.max_vars.toNat) (hps_len : ps'.length = h.max_vars.toNat)
    (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) :
    let v := lit.toNat / 2
    let h' := (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
      unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
      ql').set_heap_len hl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs.level.set v 0#32, reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
    DenseHdrBounds h' ∧ ArrLensOk h' densePropArrs vs' ∧ Level0WitnessInv F0 F_cur h' vs' := by
  intro v h' vs'
  obtain ⟨hb0, hlen0, hw0⟩ :=
    level0WitnessInv_assignLvl0 hb hlen hw hlit hun hent hfl_len hph_len unass' unfl'
  refine ⟨{ hb0 with }, fun a ha => ?_, { hw0 with cur_level_zero := hw0.cur_level_zero }⟩
  have hcfg : (((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
      unfl').CfgEq h' := rfl
  change (vs'.get a).length = expectedArrLen h' a
  rw [expectedArrLen_congr_hdr hcfg]
  cases a with
  | q_prev => exact hqp_len
  | q_next => exact hqn_len
  | heap => exact hhp_len
  | pos => exact hps_len
  | _ => exact hlen0 _ ha

public theorem denseWatchLargeOk_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk h vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hoom : h'.oom = h.oom)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  rw [hal, hcv, hoom, har, hwv, hws]
  exact hwat (hdm ▸ hdm') l (hcv ▸ hl)

public theorem denseWatchLargeOk_of_dense_nz {h : FullHdr} {vs : ArrVals}
    (hdm : h.dense_mode ≠ 0#64) : DenseWatchLargeOk h vs :=
  fun hz => absurd hz hdm

public theorem denseWatchLargeOk_of_sublist {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk h vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hoom : h'.oom = h.oom)
    (har : vs'.arena = vs.arena)
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  have h1 := hwat (hdm ▸ hdm') l (hcv ▸ hl)
  rw [hal, hcv, hoom, har]
  exact ⟨((hsub l (hcv ▸ hl)).map _).nodup h1.1,
    fun pr hmem => h1.2 pr ((hsub l (hcv ▸ hl)).mem hmem)⟩

private theorem arenaWatchLargePairs_succ (wstk : List (BitVec 32)) (p rem : Nat) :
    arenaWatchLargePairs wstk p (rem + 1) =
      if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
        match rem with
        | 0 => []
        | rem' + 1 =>
          (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) :: arenaWatchLargePairs wstk (p + 2) rem'
      else arenaWatchLargePairs wstk (p + 1) rem := by cases rem <;> rfl

public theorem arenaWatchLargePairs_congr_slice {w1 w2 : List (BitVec 32)} :
    ∀ {rem p1 p2 : Nat}, (∀ j < rem, w1[p1 + j]? = w2[p2 + j]?) →
      arenaWatchLargePairs w1 p1 rem = arenaWatchLargePairs w2 p2 rem
  | 0, _, _, _ => rfl
  | r + 1, p1, p2, heq => by
    have h0 : w1[p1]?.getD 0#32 = w2[p2]?.getD 0#32 := by
      have := heq 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
    rw [arenaWatchLargePairs_succ, arenaWatchLargePairs_succ, h0]
    by_cases hfl : (w2[p2]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl
      | succ r' =>
        dsimp only; rw [show w1[p1 + 1]?.getD 0#32 = w2[p2 + 1]?.getD 0#32 by rw [heq 1 (by omega)]]
        congr 1; exact arenaWatchLargePairs_congr_slice fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 2 j] using heq (j + 2) (by omega)
    · simp only [hfl, ↓reduceIte]
      exact arenaWatchLargePairs_congr_slice fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq (j + 1) (by omega)

public theorem arenaWatchLargePairs_append_pair {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 cref : BitVec 32}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    wstk[p + rem]? = some w0 → wstk[p + rem + 1]? = some cref →
    (w0 &&& 0x80000000#32) = 0#32 →
    arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)] := by
  induction hs with
  | empty =>
    intro hw0 hw1 hflag
    rw [Nat.add_zero] at hw0 hw1
    rw [show (2 : Nat) = (0 + 1) + 1 from rfl, arenaWatchLargePairs_succ]
    simp [hw0, hflag, hw1, arenaWatchLargePairs]
  | @bin p r bw hp hhi _ _ _ _ ih =>
    intro hw0 hw1 hflag
    have h1 : arenaWatchLargePairs wstk p (r + 1 + 2) =
        arenaWatchLargePairs wstk (p + 1) (r + 2) := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, arenaWatchLargePairs_succ]
      simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    have h2 : arenaWatchLargePairs wstk p (r + 1) = arenaWatchLargePairs wstk (p + 1) r := by
      rw [arenaWatchLargePairs_succ]; simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    rw [h1, h2]
    exact ih (by rwa [show p + 1 + r = p + (r + 1) by omega])
      (by rwa [show p + 1 + r + 1 = p + (r + 1) + 1 by omega]) hflag
  | @large p r lw0 lcr hp0 hp1 hlo _ _ _ ih =>
    intro hw0 hw1 hflag
    have hlhs : arenaWatchLargePairs wstk p (r + 2 + 2) =
        (lw0, lcr) :: arenaWatchLargePairs wstk (p + 2) (r + 2) := by
      rw [show r + 2 + 2 = (r + 2 + 1) + 1 by omega, arenaWatchLargePairs_succ]
      simp [hp0, hlo, hp1]
    have hcur : arenaWatchLargePairs wstk p (r + 2) =
        (lw0, lcr) :: arenaWatchLargePairs wstk (p + 2) r := by
      rw [show r + 2 = (r + 1) + 1 by omega, arenaWatchLargePairs_succ]; simp [hp0, hlo, hp1]
    rw [hlhs, hcur, List.cons_append,
      ih (by rwa [show p + 2 + r = p + (r + 2) by omega])
         (by rwa [show p + 2 + r + 1 = p + (r + 2) + 1 by omega]) hflag]

/-! ## 5. `ArrSet` Carving Helpers for `Dense` Footprints -/

public theorem arrSet_carve_denseProp_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h densePropArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .phases,
          .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := densePropArrs) (vs := vs)
    [.values, .watch_vec, .watch_stk, .arena] (by decide) densePropArrs_nodup (by decide)
  have hfilt : densePropArrs.filter (· ∉ [.values, .watch_vec, .watch_stk, .arena]) =
      [.flags, .level, .reason, .trail, .trail_pos, .phases,
       .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_denseProp_trail (h : FullHdr) (vs : ArrVals) :
    ArrSet h densePropArrs vs =
      (array (t := i32) h.trail vs.trail ⋆
        ArrSet h [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena,
          .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := densePropArrs) (vs := vs)
    [.trail] (by decide) densePropArrs_nodup (by decide)
  have hfilt : densePropArrs.filter (· ∉ [.trail]) =
      [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena, .watch_stk, .phases,
       .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by
    decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_denseUnit_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h denseUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .phases, .q_prev, .q_next,
          .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best] vs) := by
  have h1 := ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs)
    [.values, .watch_vec, .watch_stk, .arena] (by decide) denseUnitArrs_nodup (by decide)
  have hfilt : denseUnitArrs.filter (· ∉ [.values, .watch_vec, .watch_stk, .arena]) =
      [.flags, .level, .reason, .trail, .trail_pos, .phases, .q_prev, .q_next,
        .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_denseUnit_trail (h : FullHdr) (vs : ArrVals) :
    ArrSet h denseUnitArrs vs =
      (array (t := i32) h.trail vs.trail ⋆
        ArrSet h [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena,
          .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
          .frame_trail, .phases_target, .phases_best] vs) := by
  have h1 := ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs)
    [.trail] (by decide) denseUnitArrs_nodup (by decide)
  have hfilt : denseUnitArrs.filter (· ∉ [.trail]) =
      [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena, .watch_stk,
        .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
        .frame_trail, .phases_target, .phases_best] := by
    decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_enterDense_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h enterDenseArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail,
          .phases_target, .phases_best, .wsort, .last_learned, .delayed, .scratch_buf,
          .lit_mark, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    [.values, .arena] (by decide) enterDenseArrs_nodup (by decide)
  have hfilt : enterDenseArrs.filter (· ∉ [.values, .arena]) =
      [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
        .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail,
        .phases_target, .phases_best, .wsort, .last_learned, .delayed, .scratch_buf,
        .lit_mark, .glue_used] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_enterDense_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h enterDenseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec,
          .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
          .frame_trail, .phases_target, .phases_best, .wsort, .last_learned, .delayed,
          .scratch_buf, .lit_mark, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    [.arena] (by decide) enterDenseArrs_nodup (by decide)
  have hfilt : enterDenseArrs.filter (· ∉ [.arena]) =
      [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec,
        .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
        .frame_trail, .phases_target, .phases_best, .wsort, .last_learned, .delayed,
        .scratch_buf, .lit_mark, .glue_used] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem denseWatchLargeOk_set_oom {h : FullHdr} {vs : ArrVals}
    (hwat : DenseWatchLargeOk h vs) :
    DenseWatchLargeOk (h.set_oom 1#64) vs := by
  intro hdm l hl
  have h0 := hwat hdm l hl
  refine ⟨h0.1, fun pr hmem => ⟨(h0.2 pr hmem).1, (h0.2 pr hmem).2.1, fun hoom =>
    absurd hoom (fun hc => by cases hc)⟩⟩

public theorem denseWatchLargeOk_of_no_large {h : FullHdr} {vs : ArrVals}
    (hnil : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) :
    DenseWatchLargeOk h vs := by
  intro hdm l hl
  rw [hnil hdm l hl]
  exact ⟨List.nodup_nil, fun _ hmem => nomatch hmem⟩

public theorem arenaWatchLargePairs_eq_nil_of_bin {wstk : List (BitVec 32)} :
    ∀ {p rem : Nat},
      (∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      Spec.Arena.arenaWatchLargePairs wstk p rem = []
  | _, 0, _ => rfl
  | p, rem + 1, hbin => by
    have hp0 := hbin 0 (Nat.zero_lt_succ rem)
    simp only [Nat.add_zero] at hp0
    unfold Spec.Arena.arenaWatchLargePairs
    simp only [hp0, ↓reduceIte]
    exact arenaWatchLargePairs_eq_nil_of_bin fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbin (j + 1) (by omega)

public theorem arenaWatchLargePairs_congr {wstk wstk' : List (BitVec 32)} :
    ∀ {rem p p' : Nat},
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      Spec.Arena.arenaWatchLargePairs wstk' p' rem =
        Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _, _, _ => rfl
  | 1, p, p', h => by
    have h0 : wstk'[p']? = wstk[p]? := by simpa using h 0 (Nat.zero_lt_succ 0)
    unfold Spec.Arena.arenaWatchLargePairs
    rw [h0]
    split <;> rfl
  | rem + 2, p, p', h => by
    have h0 : wstk'[p']? = wstk[p]? := by simpa using h 0 (Nat.zero_lt_succ (rem + 1))
    have h1 : wstk'[p' + 1]? = wstk[p + 1]? := h 1 (by omega)
    have hrem : ∀ k < rem + 1, wstk'[(p' + 1) + k]? = wstk[(p + 1) + k]? := fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 1) (by omega)
    have hrem2 : ∀ k < rem, wstk'[(p' + 2) + k]? = wstk[(p + 2) + k]? := fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 2) (by omega)
    unfold Spec.Arena.arenaWatchLargePairs
    rw [h0]
    split
    · dsimp only
      rw [h1, arenaWatchLargePairs_congr hrem2]
    · exact arenaWatchLargePairs_congr hrem

public theorem arenaLargeSrchOk_set_hdr_pres {F_cur : List (List Nat)} {cv alen cref : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hcref : cref ∈ arenaClauseRefs ar alen)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen)
    (hout : ∀ idx, idx ≠ cref → ar'[idx]? = ar[idx]?)
    (hgb : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((ar[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32)) :
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  have hcref_wf := ha.refs_wf cref hcref
  intro r hr hng
  rw [hrefs] at hr
  have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    by_cases hrc : r = cref
    · subst hrc; rwa [hgb] at hng
    · rwa [hout r hrc] at hng
  have h0 := hsrch r hr hng0
  have hne1 : r + 1 ≠ cref := fun heq => by
    have hrc : r ≠ cref := by omega
    rcases Nat.lt_or_gt_of_ne hrc with h1 | h2
    · have := arenaScanRefs_disjoint hr hcref h1
      have := (ha.refs_wf r hr).2.1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint hcref hr h2
      have := hcref_wf.2.1; have := hcref_wf.2.2.1; omega
  have hne2 : r + 2 ≠ cref := fun heq => by
    have hrc : r ≠ cref := by omega
    rcases Nat.lt_or_gt_of_ne hrc with h1 | h2
    · have := arenaScanRefs_disjoint hr hcref h1
      have := (ha.refs_wf r hr).2.1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint hcref hr h2
      have := hcref_wf.2.1; have := hcref_wf.2.2.1; omega
  rwa [hout (r + 1) hne1, hout (r + 2) hne2]

public theorem arenaLargeSrchOk_disj_upd {F_cur : List (List Nat)} {cv alen cref : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hcref : cref ∈ arenaClauseRefs ar alen)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen)
    (hout : ∀ idx, idx < cref ∨ cref + 3 + arenaClauseSize ar cref ≤ idx → ar'[idx]? = ar[idx]?)
    (hself : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (ar'[cref + 1]?.getD 0#32).toNat ∧
      (ar'[cref + 1]?.getD 0#32).toNat < (ar'[cref + 2]?.getD 0#32).toNat) :
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  have hcref_wf := ha.refs_wf cref hcref
  intro r hr hng
  rw [hrefs] at hr
  by_cases hrc : r = cref
  · subst hrc; exact hself hng
  · have hdisj : r + 3 + arenaClauseSize ar r ≤ cref ∨
        cref + 3 + arenaClauseSize ar cref ≤ r := by
      rcases Nat.lt_or_gt_of_ne hrc with h1 | h2
      · left; have := arenaScanRefs_disjoint hr hcref h1; have := (ha.refs_wf r hr).2.2.1; omega
      · right; have := arenaScanRefs_disjoint hcref hr h2; have := hcref_wf.2.2.1; omega
    have hr0 : ar'[r]? = ar[r]? := hout r (by
      rcases hdisj with h1 | h2
      · left; omega
      · right; exact h2)
    have hr1 : ar'[r + 1]? = ar[r + 1]? := hout (r + 1) (by
      rcases hdisj with h1 | h2
      · left; have := (ha.refs_wf r hr).2.1; omega
      · right; omega)
    have hr2 : ar'[r + 2]? = ar[r + 2]? := hout (r + 2) (by
      rcases hdisj with h1 | h2
      · left; have := (ha.refs_wf r hr).2.1; omega
      · right; omega)
    rw [hr0] at hng
    rw [hr1, hr2]
    exact hsrch r hr hng

public theorem arenaLargeSrchOk_append {alen alen' : Nat} {ar ar' : List (BitVec 32)}
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs_bd : ∀ r ∈ arenaClauseRefs ar alen, r + 3 ≤ alen)
    (hrefs' : arenaClauseRefs ar' alen' = arenaClauseRefs ar alen ++ [alen])
    (hhold : ∀ i < alen, ar'[i]? = ar[i]?)
    (hsrch_new : (ar'[alen + 1]?.getD 0#32).toNat = 2)
    (hsz_new : 3 ≤ (ar'[alen + 2]?.getD 0#32).toNat) :
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen') ar' := by
  intro r hr hng
  rw [hrefs', List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · have hbd := hrefs_bd r hr
    rw [hhold r (by omega)] at hng
    rw [hhold (r + 1) (by omega), hhold (r + 2) (by omega)]
    exact hsrch r hr hng
  · rw [hsrch_new]; omega

end LeanQbe.T.Examples.Kissat.Proofs.Dense
