/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpz_poly_mul` & `fmpz_poly_inflate` (`FmpzPolyMulInf.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `16` (`fmpz_poly_mul`) and `28` (`fmpz_poly_inflate`), plus shared arena-steal
conservation and `zPolyMul`/`zPolyInflate` coefficient lemmas.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared Math & Arena-Steal Conservation Helpers -/

theorem fmpzPolyBinPre_mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes m) :
    FmpzPolyBinPre st' resPtr aPtr bPtr A B alloc dRes m := by
  unfold FmpzPolyBinPre at hm ⊢
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact ⟨hm.1, FmpzPolyAtCap.mono hExt hm.2.1, hm.2.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono2 (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩)
        (fun _ h => FmpzPolyAt.mono hExt h) _ hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono2 (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩)
        (fun _ h => FmpzPolyAt.mono hExt h) _ hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact ⟨hm.1, sep_mono_r (fun _ h => FmpzPolyAt.mono hExt h) hm.2⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact sep_mono2
          (fun _ h => sep_mono_r (fun _ ha => FmpzPolyAt.mono hExt ha) h)
          (fun _ hb => FmpzPolyAt.mono hExt hb) _ hm

theorem fmpzPolyBinCapPre_mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB m) :
    FmpzPolyBinCapPre st' resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB m := by
  unfold FmpzPolyBinCapPre at hm ⊢
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact ⟨hm.1, FmpzPolyAtCap.mono hExt hm.2.1, hm.2.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono2 (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩)
        (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩) _ hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono2 (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩)
        (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩) _ hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact ⟨hm.1, sep_mono_r (fun _ h => ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩) hm.2⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact sep_mono2
          (fun _ h => sep_mono_r (fun _ ha => ⟨FmpzPolyAtCap.mono hExt ha.1, ha.2⟩) h)
          (fun _ hb => ⟨FmpzPolyAtCap.mono hExt hb.1, hb.2⟩) _ hm

theorem zPolyIsNormal_mulI (A B : FmpzPoly) : zPolyIsNormal (zPolyMul A B) :=
  zPolyIsNormal_normalise _

private theorem intSum_zero_of_all {f : Nat → Int} {n : Nat} (h : ∀ j, j < n → f j = 0) :
    intSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum, ih (fun j hj => h j (by omega)), h m (by omega), Int.add_zero]

private theorem intSum_point_diff (n i : Nat) (f g : Nat → Int) (d : Int)
    (hother : ∀ j, j < n → j ≠ i → f j = g j)
    (hat : i < n → f i = g i + d) :
    intSum f n = intSum g n + if i < n then d else 0 := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum]
    by_cases h1 : i < m
    · have hneq : m ≠ i := by omega
      have hih := ih (fun j hj hne => hother j (by omega) hne) (fun _ => hat (by omega))
      simp only [h1, show i < m + 1 by omega, ↓reduceIte] at hih ⊢
      rw [hih, hother m (by omega) hneq]; omega
    · by_cases h2 : i = m
      · subst h2
        have hih := ih (fun j hj hne => hother j (by omega) hne) (fun h => absurd h h1)
        simp only [h1, show i < i + 1 by omega, ↓reduceIte, Int.add_zero] at hih ⊢
        rw [hih, hat (by omega)]; omega
      · have hih := ih (fun j hj hne => hother j (by omega) hne) (fun h => absurd h h1)
        have hlt' : ¬ i < m + 1 := by omega
        simp only [h1, hlt', ↓reduceIte, Int.add_zero] at hih ⊢
        rw [hih, hother m (by omega) (by omega)]

theorem zPolyMul_take_succ_getD (A B : FmpzPoly) {i : Nat} (hi : i < A.length) (k : Nat) :
    (zPolyMul (A.take (i + 1)) B).getD k 0 =
      (zPolyMul (A.take i) B).getD k 0 +
        if i ≤ k ∧ k < i + B.length then (A[i]'hi) * B.getD (k - i) 0 else 0 := by
  rw [zPolyMul_getD, zPolyMul_getD]
  have hsum := intSum_point_diff (k + 1) i
    (fun j => (A.take (i + 1)).getD j 0 * B.getD (k - j) 0)
    (fun j => (A.take i).getD j 0 * B.getD (k - j) 0)
    ((A[i]'hi) * B.getD (k - i) 0)
    (fun j _ hne => by
      by_cases hji : j < i
      · rw [list_getD_lt (l := A.take (i + 1)) (by simp; omega), List.getElem_take,
          list_getD_lt (l := A.take i) (by simp; omega), List.getElem_take]
      · rw [list_getD_eq_zero_of_le (l := A.take (i + 1)) (by simp; omega),
          list_getD_eq_zero_of_le (l := A.take i) (by simp; omega)])
    (fun _ => by
      rw [list_getD_lt (l := A.take (i + 1)) (by simp; omega), List.getElem_take,
        list_getD_eq_zero_of_le (l := A.take i) (by simp; omega), Int.zero_mul, Int.zero_add])
  rw [hsum]; congr 1
  by_cases h1 : i ≤ k
  · simp only [show i < k + 1 by omega, h1, true_and, ↓reduceIte]
    by_cases h2 : k < i + B.length
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      rw [list_getD_eq_zero_of_le (by omega), Int.mul_zero]
  · simp only [show ¬ i < k + 1 by omega, h1, false_and, ↓reduceIte]

theorem zPolyMul_length_le_add_sub {A B : FmpzPoly} (hA : A ≠ []) (hB : B ≠ []) :
    (zPolyMul A B).length ≤ A.length + B.length - 1 := by
  by_cases h0 : zPolyMul A B = []
  · simp [h0]
  · have hlast := zPolyIsNormal_last_ne_zero (zPolyIsNormal_mulI A B) h0
    exact Classical.byContradiction fun hgt => by
      have hge : A.length + B.length - 1 ≤ (zPolyMul A B).length - 1 := by omega
      have hz : (zPolyMul A B).getD ((zPolyMul A B).length - 1) 0 = 0 := by
        rw [zPolyMul_getD]
        apply intSum_zero_of_all
        intro j hj
        by_cases h1 : j < A.length
        · have h2 : B.length ≤ (zPolyMul A B).length - 1 - j := by
            have : 1 ≤ A.length := by cases A with | nil => exact absurd rfl hA | cons _ _ => simp
            have : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hB | cons _ _ => simp
            omega
          rw [list_getD_eq_zero_of_le h2, Int.mul_zero]
        · rw [list_getD_eq_zero_of_le (by omega), Int.zero_mul]
      exact hlast hz

theorem zPolyNormalise_eq_of_len_getD {cs P : FmpzPoly} (hnormP : zPolyIsNormal P)
    (hlen : P.length ≤ cs.length) (hget : ∀ k, k < cs.length → cs.getD k 0 = P.getD k 0) :
    zPolyNormalise cs = P := by
  have h1 : zPolyNormalise cs = zPolyNormalise P := by
    apply zPolyNormalise_eq_of_getD
    intro k
    by_cases hk : k < cs.length
    · exact hget k hk
    · rw [list_getD_eq_zero_of_le (by omega), list_getD_eq_zero_of_le (by omega)]
  rwa [← hnormP] at h1

theorem arena_steal_conserves {ar : ArenaState} {resPtr cOld tmpPtr : BitVec 64}
    {allocOld tmpBytes totalBytes : Nat} {dRes dScratch : BitVec 64 → Prop}
    (hdRes : ∀ k, dRes k ↔ inRange resPtr 24 k ∨ inRange cOld (8 * allocOld) k)
    (hDelta : ∀ k, inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) totalBytes k ↔
      inRange tmpPtr tmpBytes k ∨ dScratch k) :
    ar.Conserves
      ((ar.bump totalBytes).retire (fun k => inRange cOld (8 * allocOld) k ∨ dScratch k))
      dRes (fun k => inRange resPtr 24 k ∨ inRange tmpPtr tmpBytes k) := by
  intro k
  have h1 := hdRes k
  have h2 := hDelta k
  dsimp only [ArenaState.retire, ArenaState.bump, ArenaState.Delta]
  have hsub : ar.top + totalBytes - ar.top = totalBytes := by omega
  rw [hsub]
  grind

theorem zPolyInflate_length_eq {A : FmpzPoly} {n : Nat}
    (hnorm : zPolyIsNormal A) (hne : A ≠ []) (hn : 1 ≤ n) :
    (zPolyInflate A n).length = (A.length - 1) * n + 1 := by
  have hApos : 1 ≤ A.length := by cases A with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlastNz : A.getD (A.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hnorm hne
  have hinfNorm : zPolyIsNormal (zPolyInflate A n) := by
    unfold zPolyInflate
    cases n with
    | zero => omega
    | succ k => cases k with
      | zero => exact zPolyIsNormal_normalise A
      | succ _ => exact zPolyIsNormal_normalise _
  have htopNz : (zPolyInflate A n).getD ((A.length - 1) * n) 0 ≠ 0 := by
    rw [zPolyInflate_getD A hn]
    have hm : (A.length - 1) * n % n = 0 := Nat.mul_mod_left _ _
    have hd : (A.length - 1) * n / n = A.length - 1 := Nat.mul_div_cancel _ (by omega)
    simp only [hm, ↓reduceIte, hd]; exact hlastNz
  have hge : (A.length - 1) * n + 1 ≤ (zPolyInflate A n).length :=
    Classical.byContradiction fun hlt => htopNz (list_getD_eq_zero_of_le (by omega))
  have hle : (zPolyInflate A n).length ≤ (A.length - 1) * n + 1 :=
    Classical.byContradiction fun hgt => by
      have hinfNe : zPolyInflate A n ≠ [] := by
        intro h0; rw [h0] at hge; simp at hge
      have hl := zPolyIsNormal_last_ne_zero hinfNorm hinfNe
      rw [zPolyInflate_getD A hn] at hl
      split at hl
      · rename_i hmod
        have hdiv : A.length ≤ ((zPolyInflate A n).length - 1) / n := by
          have hdm := Nat.div_add_mod ((zPolyInflate A n).length - 1) n
          rw [hmod, Nat.add_zero] at hdm
          have hltq : A.length - 1 < ((zPolyInflate A n).length - 1) / n :=
            Classical.byContradiction fun hle => by
              have hmul := Nat.mul_le_mul_left n (show ((zPolyInflate A n).length - 1) / n ≤
                A.length - 1 by omega)
              rw [Nat.mul_comm n (A.length - 1)] at hmul; omega
          omega
        exact hl (list_getD_eq_zero_of_le hdiv)
      · exact hl rfl
  omega

private theorem arena_restore_clearRetired_m {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar.clearRetired ⋆ (MemDom ar.retired ⋆ R)) m) :
    (FlintArenaAt arena ar ⋆ R) m := by
  unfold FlintArenaAt at hm ⊢
  dsimp only [ArenaState.clearRetired] at hm
  rw [memDom_empty] at hm
  framecalc using hm

private theorem arena_bump_restore_m {arena : BitVec 64} {ar : ArenaState} {al : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena (ar.clearRetired.bump al) ⋆ (MemDom ar.retired ⋆ R)) m) :
    (FlintArenaAt arena (ar.bump al) ⋆ R) m := by
  unfold FlintArenaAt at hm ⊢
  dsimp only [ArenaState.bump, ArenaState.clearRetired] at hm ⊢
  rw [memDom_empty] at hm
  framecalc using hm

private theorem pull_array_to_release_m {arena tmp : BitVec 64} {arF ar : ArenaState}
    {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * tmpWs.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆ R) m) :
    (FlintArenaAt arena arF ⋆ MemDom (inRange tmp (8 * tmpWs.length)) ⋆
      MemDom ar.retired ⋆ R) m := by
  have hr := sep_mono (P' := MemDom (inRange tmp (8 * tmpWs.length)))
    (fun _ ha => region_to_memDom hfit (array64_to_region hfit ha))
    (by framecalc using hm : (array64 tmp tmpWs ⋆ _) m)
  framecalc using hr

private theorem mul_inner_set_denotes {st2 st4 : PoolState} {tw2 : List (BitVec 64)}
    {tz2 : List Int} {idx : Nat} {sum : BitVec 64} {val : Int}
    (hExt : st2.Extends st4) (hlen : tw2.length = tz2.length) (hden : BigIntListDenotes st2 tw2 tz2)
    (hsum : BigInt.Denotes st4 sum val) :
    BigIntListDenotes st4 (tw2.set idx sum) (tz2.set idx val) := by
  apply BigIntListDenotes.of_getElem (by simp [hlen])
  intro k hk1 hk2
  by_cases hke : k = idx
  · subst hke; simpa using hsum
  · simp only [List.getElem_set_ne (Ne.symm hke)]
    exact BigInt.Denotes.mono hExt (BigIntListDenotes.getElem hden k
      (by simp at hk1; omega) (by simp at hk2; omega))

private theorem mul_inner_set_inv {A B : FmpzPoly} {tz2 : List Int} {i j outN : Nat}
    (hi : i < A.length) (hj : j < B.length) (htzLen : tz2.length = outN)
    (hinv : ∀ t, t < outN → tz2.getD t 0 = (zPolyMul (A.take i) B).getD t 0 +
      if i ≤ t ∧ t < i + j then (A[i]'hi) * B.getD (t - i) 0 else 0)
    (hijLt : i + j < outN) (t : Nat) (ht : t < outN) :
    (tz2.set (i + j) (tz2[i + j]'(by omega) + (A[i]'hi) * (B[j]'hj))).getD t 0 =
      (zPolyMul (A.take i) B).getD t 0 +
        if i ≤ t ∧ t < i + (j + 1) then (A[i]'hi) * B.getD (t - i) 0 else 0 := by
  rw [list_getD_lt (by simp [htzLen]; exact ht)]
  by_cases hte : t = i + j
  · subst hte; simp only [List.getElem_set_self]
    have ht0 := hinv (i + j) ht
    rw [list_getD_lt (by omega)] at ht0
    simp only [show ¬ (i ≤ i + j ∧ i + j < i + j) by omega, ↓reduceIte, Int.add_zero] at ht0
    rw [ht0]
    split
    · rw [Nat.add_sub_cancel_left, list_getD_lt hj]
    · omega
  · simp only [List.getElem_set_ne (by omega : i + j ≠ t)]
    have ht0 := hinv t ht; rw [list_getD_lt (by omega)] at ht0; rw [ht0]; congr 1
    by_cases h1 : i ≤ t ∧ t < i + j
    · simp [h1, show i ≤ t ∧ t < i + (j + 1) by omega]
    · simp [h1, show ¬ (i ≤ t ∧ t < i + (j + 1)) by omega]

private theorem mul_inner_zero_inv {A B : FmpzPoly} {tz2 : List Int} {i j outN : Nat}
    (hi : i < A.length) (hj : j < B.length) (hB0 : B[j]'hj = 0)
    (hinv : ∀ t, t < outN → tz2.getD t 0 = (zPolyMul (A.take i) B).getD t 0 +
      if i ≤ t ∧ t < i + j then (A[i]'hi) * B.getD (t - i) 0 else 0)
    (t : Nat) (ht : t < outN) :
    tz2.getD t 0 = (zPolyMul (A.take i) B).getD t 0 +
      if i ≤ t ∧ t < i + (j + 1) then (A[i]'hi) * B.getD (t - i) 0 else 0 := by
  rw [hinv t ht]; congr 1
  by_cases hte : t = i + j
  · subst hte
    split
    · omega
    · split
      · rw [Nat.add_sub_cancel_left, list_getD_lt hj, hB0, Int.mul_zero]
      · omega
  · by_cases h1 : i ≤ t ∧ t < i + j
    · simp [h1, show i ≤ t ∧ t < i + (j + 1) by omega]
    · simp [h1, show ¬ (i ≤ t ∧ t < i + (j + 1)) by omega]

private theorem mul_release_fail_m {ctx pool arena res a b tmp : BitVec 64}
    {stF : PoolState} {ar arF : ArenaState} {A B : FmpzPoly} {alloc allocA allocB outN : Nat}
    {dRes dA dB : BitVec 64 → Prop} {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap)
    (htop : ar.top ≤ arF.top) (hlenF : tmpWs.length = outN) (houtFit : 8 * outN ≤ 2 ^ 64)
    (hArDom : ∀ k, inRange tmp (8 * outN) k ∨ arF.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hmF : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
      FmpzPolyBinCapPre stF res a b A B alloc allocA allocB dRes dA dB ⋆ R) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stF ar ⋆
      FmpzPolyBinCapFail stF res a b A B alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hrel := pull_array_to_release_m (arF := arF) (ar := ar) (by omega)
    (by framecalc using hmF : (FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FmpzPolyBinCapPre stF res a b A B alloc allocA allocB dRes dA dB ⋆ R)) mF)
  rw [hlenF] at hrel
  obtain ⟨hstTop, mF'⟩ := arena_release_frame (ar0 := ar) (arF := arF)
    (dDead := inRange tmp (8 * outN)) hwfF hbuf hcap htop hArDom hrel
  have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
      FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB)
    (fun _ => fmpzPolyBinCapPre_to_res)
    (by framecalc using mF' :
      (FmpzPolyBinCapPre stF res a b A B alloc allocA allocB dRes dA dB ⋆ _)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := stF) (ar := ar)
    (by framecalc using hmRes : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool stF ⋆ FlintArenaAt arena ar ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hstTop, by unfold FmpzPolyBinCapFail; framecalc using hctxF⟩

private theorem mul_copy_finish_m {ctx pool arena res a b tmp cR ol : BitVec 64}
    {stl : PoolState} {ar arF : ArenaState} {A B : FmpzPoly} {nR alloc allocA allocB outN : Nat}
    {dRes dA dB : BitVec 64 → Prop} {tmpWs wsC : List (BitVec 64)} {tmpZs : List Int}
    {R : Mem 64 → Prop} {mc : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap)
    (htop : ar.top ≤ arF.top) (htmpLen : tmpWs.length = outN) (houtFit : 8 * outN ≤ 2 ^ 64)
    (hlenC : wsC.length = alloc) (hltR : alloc < 2 ^ 58) (holLe : ol.toNat ≤ alloc)
    (htkC : wsC.take ol.toNat = tmpWs.take ol.toNat) (htkEq : zPolyMul A B = tmpZs.take ol.toNat)
    (holLen : ol.toNat = (zPolyMul A B).length) (holBv : ol = BitVec.ofNat 64 (zPolyMul A B).length)
    (hdenT : BigIntListDenotes stl tmpWs tmpZs)
    (hdRes : ∀ k, dRes k ↔ inRange res 24 k ∨ inRange cR (8 * alloc) k)
    (hArDom : ∀ k, inRange tmp (8 * outN) k ∨ arF.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hmc : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆ cell64 res cR ⋆
      cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cR wsC ⋆ FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ R) mc) :
    storeOk mc i64 (res + 8#64) ∧
    storeOk (storeMem mc i64 (res + 8#64) ol) i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stl ar ⋆
      FmpzPolyBinCapPost stl res a b A B (zPolyMul A B) alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem (storeMem mc i64 (res + 8#64) ol) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hstLen, hmc1⟩ := store_cell64 ol
    (by framecalc using hmc : (cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆ _) mc)
  have hrel := pull_array_to_release_m (arF := arF) (ar := ar) (by omega)
    (by framecalc using hmc1 : (FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ cell64 res cR ⋆
       cell64 (res + 8#64) ol ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆
       array64 cR wsC ⋆ FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ R))
      (storeMem mc i64 (res + 8#64) ol))
  rw [htmpLen] at hrel
  obtain ⟨hstTop, hmc2⟩ := arena_release_frame (ar0 := ar) (arF := arF)
    (dDead := inRange tmp (8 * outN)) hwfF hbuf hcap htop hArDom hrel
  have hsplit : wsC = wsC.take ol.toNat ++ wsC.drop ol.toNat :=
    (List.take_append_drop ol.toNat wsC).symm
  have hpack := fmpzPolyAtCap_withDom_pack (st := stl) (p := res) (cPtr := cR)
    (P := zPolyMul A B) (hs := wsC.take ol.toNat) (tail := wsC.drop ol.toNat)
    (alloc := alloc) (D := dRes)
    (m := storeMem (storeMem mc i64 (res + 8#64) ol) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
    (zPolyIsNormal_mulI A B) (by simp [hlenC]; omega) (by simp [hlenC]; omega) hltR
    (by rw [htkC, htkEq]; exact BigIntListDenotes.take ol.toNat hdenT) hdRes
    (by rw [← hsplit, ← holBv]; framecalc using hmc2)
  have hctxE := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := stl) (ar := ar)
    (by framecalc using hpack : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool stl ⋆ FlintArenaAt arena ar ⋆ _)
      (storeMem (storeMem mc i64 (res + 8#64) ol) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hstLen, hstTop, by unfold FmpzPolyBinCapPost; framecalc using hctxE⟩

private theorem mul_steal_finish_m {ctx pool arena res a b tmp cR ol : BitVec 64}
    {stl : PoolState} {ar : ArenaState} {A B : FmpzPoly} {nR alloc allocA allocB outN : Nat}
    {dA dB : BitVec 64 → Prop} {tmpWs wsR : List (BitVec 64)} {tmpZs : List Int}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (htmpLen : tmpWs.length = outN) (hlenR : wsR.length = alloc)
    (hltR : alloc < 2 ^ 58) (houtLt : outN < 2 ^ 58) (holLe : ol.toNat ≤ outN)
    (htkEq : zPolyMul A B = tmpZs.take ol.toNat) (holLen : ol.toNat = (zPolyMul A B).length)
    (holBv : ol = BitVec.ofNat 64 (zPolyMul A B).length)
    (hdenT : BigIntListDenotes stl tmpWs tmpZs)
    (hflatR : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      FlintArenaAt arena (ar.clearRetired.bump (8 * outN)) ⋆ array64 tmp tmpWs ⋆
      MemDom ar.retired ⋆ cell64 res cR ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsR ⋆
      FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ R) ml) :
    let m1 := storeMem ml i64 res tmp
    let m2 := storeMem m1 i64 (res + 16#64) (BitVec.ofNat 64 outN)
    let m3 := storeMem m2 i64 (res + 8#64) ol
    storeOk ml i64 res ∧ storeOk m1 i64 (res + 16#64) ∧ storeOk m2 i64 (res + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stl ((ar.bump (8 * outN)).retire (inRange cR (8 * alloc))) ⋆
      FmpzPolyBinCapPost stl res a b A B (zPolyMul A B) outN allocA allocB
        (fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k) dA dB ⋆ R) m3 := by
  obtain ⟨hst1, hms1⟩ := store_cell64 tmp (by framecalc using hflatR : (cell64 res cR ⋆ _) ml)
  obtain ⟨hst2, hms2⟩ := store_cell64 (BitVec.ofNat 64 outN)
    (by framecalc using hms1 :
      (cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) (storeMem ml i64 res tmp))
  obtain ⟨hst3, hms3⟩ := store_cell64 ol
    (by framecalc using hms2 : (cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆ _)
      (storeMem (storeMem ml i64 res tmp) i64 (res + 16#64) (BitVec.ofNat 64 outN)))
  have hAbs0 := arena_bump_restore_m (ar := ar) (al := 8 * outN)
    (by framecalc using hms3 : (FlintArenaAt arena (ar.clearRetired.bump (8 * outN)) ⋆
      (MemDom ar.retired ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       array64 tmp tmpWs ⋆ cell64 res tmp ⋆ cell64 (res + 8#64) ol ⋆
       cell64 (res + 16#64) (BitVec.ofNat 64 outN) ⋆ array64 cR wsR ⋆
       FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ R)))
      (storeMem (storeMem (storeMem ml i64 res tmp) i64 (res + 16#64)
        (BitVec.ofNat 64 outN)) i64 (res + 8#64) ol))
  have hAbs := arena_absorb_array64 (by omega : 8 * wsR.length ≤ 2 ^ 64)
    (by framecalc using hAbs0 : (FlintArenaAt arena (ar.bump (8 * outN)) ⋆ array64 cR wsR ⋆ _)
      (storeMem (storeMem (storeMem ml i64 res tmp) i64 (res + 16#64)
        (BitVec.ofNat 64 outN)) i64 (res + 8#64) ol))
  rw [hlenR] at hAbs
  have hsplit : tmpWs = tmpWs.take ol.toNat ++ tmpWs.drop ol.toNat :=
    (List.take_append_drop ol.toNat tmpWs).symm
  have hpack := fmpzPolyAtCap_withDom_pack (st := stl) (p := res) (cPtr := tmp)
    (P := zPolyMul A B) (hs := tmpWs.take ol.toNat) (tail := tmpWs.drop ol.toNat)
    (alloc := outN) (D := fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k)
    (m := storeMem (storeMem (storeMem ml i64 res tmp) i64 (res + 16#64)
      (BitVec.ofNat 64 outN)) i64 (res + 8#64) ol)
    (zPolyIsNormal_mulI A B) (by simp [htmpLen]; omega) (by simp [htmpLen]; omega)
    houtLt (by rw [htkEq]; exact BigIntListDenotes.take ol.toNat hdenT) (fun _ => Iff.rfl)
    (by rw [← hsplit, ← holBv]; framecalc using hAbs)
  have hctxE := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := stl) (ar := (ar.bump (8 * outN)).retire (inRange cR (8 * alloc)))
    (by framecalc using hpack : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool stl ⋆ FlintArenaAt arena ((ar.bump (8 * outN)).retire (inRange cR (8 * alloc)))
      ⋆ _) (storeMem (storeMem (storeMem ml i64 res tmp) i64 (res + 16#64)
        (BitVec.ofNat 64 outN)) i64 (res + 8#64) ol))
  exact ⟨hst1, hst2, hst3, by unfold FmpzPolyBinCapPost; framecalc using hctxE⟩

private theorem inflate_steal_finish_m {arena res a tmp cR : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A : FmpzPoly} {nR alloc allocA outN n : Nat}
    {dA : BitVec 64 → Prop} {tmpWs2 wsR : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hinfNorm : zPolyIsNormal (zPolyInflate A n)) (hinfLen : (zPolyInflate A n).length = outN)
    (htmpLen2 : tmpWs2.length = outN) (hlenR : wsR.length = alloc)
    (hltR : alloc < 2 ^ 58) (houtLt : outN < 2 ^ 58)
    (hdenInf : BigIntListDenotes st tmpWs2 (zPolyInflate A n))
    (hflatR : (FlintArenaAt arena (ar.clearRetired.bump (8 * outN)) ⋆ array64 tmp tmpWs2 ⋆
      MemDom ar.retired ⋆ cell64 res cR ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsR ⋆
      FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R) m2) :
    let m1 := storeMem m2 i64 res tmp
    let m2' := storeMem m1 i64 (res + 16#64) (BitVec.ofNat 64 outN)
    let m3 := storeMem m2' i64 (res + 8#64) (BitVec.ofNat 64 outN)
    storeOk m2 i64 res ∧ storeOk m1 i64 (res + 16#64) ∧ storeOk m2' i64 (res + 8#64) ∧
    (FlintArenaAt arena ((ar.bump (8 * outN)).retire (inRange cR (8 * alloc))) ⋆
      FmpzPolyUnaryCapPost st res a A (zPolyInflate A n) outN allocA
        (fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k) dA ⋆ R) m3 := by
  obtain ⟨hst1, hms1⟩ := store_cell64 tmp (by framecalc using hflatR : (cell64 res cR ⋆ _) m2)
  obtain ⟨hst2, hms2⟩ := store_cell64 (BitVec.ofNat 64 outN)
    (by framecalc using hms1 :
      (cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) (storeMem m2 i64 res tmp))
  obtain ⟨hst3, hms3⟩ := store_cell64 (BitVec.ofNat 64 outN)
    (by framecalc using hms2 : (cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆ _)
      (storeMem (storeMem m2 i64 res tmp) i64 (res + 16#64) (BitVec.ofNat 64 outN)))
  have hAbs0 := arena_bump_restore_m (ar := ar) (al := 8 * outN)
    (by framecalc using hms3 : (FlintArenaAt arena (ar.clearRetired.bump (8 * outN)) ⋆
      (MemDom ar.retired ⋆ (array64 tmp tmpWs2 ⋆ cell64 res tmp ⋆
       cell64 (res + 8#64) (BitVec.ofNat 64 outN) ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 outN) ⋆
       array64 cR wsR ⋆ FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R)))
      (storeMem (storeMem (storeMem m2 i64 res tmp) i64 (res + 16#64)
        (BitVec.ofNat 64 outN)) i64 (res + 8#64) (BitVec.ofNat 64 outN)))
  have hAbs := arena_absorb_array64 (by omega : 8 * wsR.length ≤ 2 ^ 64)
    (by framecalc using hAbs0 : (FlintArenaAt arena (ar.bump (8 * outN)) ⋆ array64 cR wsR ⋆ _)
      (storeMem (storeMem (storeMem m2 i64 res tmp) i64 (res + 16#64)
        (BitVec.ofNat 64 outN)) i64 (res + 8#64) (BitVec.ofNat 64 outN)))
  rw [hlenR] at hAbs
  have hpack := fmpzPolyAtCap_withDom_pack (st := st) (p := res) (cPtr := tmp)
    (P := zPolyInflate A n) (hs := tmpWs2) (tail := []) (alloc := outN)
    (D := fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k)
    (m := storeMem (storeMem (storeMem m2 i64 res tmp) i64 (res + 16#64)
      (BitVec.ofNat 64 outN)) i64 (res + 8#64) (BitVec.ofNat 64 outN))
    hinfNorm (by omega) (by simp [htmpLen2]) houtLt hdenInf (fun _ => Iff.rfl)
    (by rw [List.append_nil, hinfLen]; framecalc using hAbs)
  exact ⟨hst1, hst2, hst3, by unfold FmpzPolyUnaryCapPost; framecalc using hpack⟩

private theorem mul_zero_case_m {ctx pool arena res a b : BitVec 64} {st : PoolState}
    {ar : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hzero : A = [] ∨ B = [])
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    storeOk m i64 (res + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapPost st res a b A B (zPolyMul A B) alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem m i64 (res + 8#64) 0#64) := by
  have hmul0 : zPolyMul A B = [] := by
    rcases hzero with rfl | rfl
    · rfl
    · exact zPolyMul_zero A
  have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
      FmpzPolyBinCapRest st res a b A B allocA allocB dA dB)
    (fun _ => fmpzPolyBinCapPre_to_res)
    (by framecalc using hm :
      (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
    (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
  exact ⟨hst, by unfold FmpzPolyBinCapPost; rw [hmul0]; framecalc using hm1⟩

private theorem mul_fail_m {ctx pool arena res a b : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapFail st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m := by
  have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
      FmpzPolyBinCapRest st res a b A B allocA allocB dA dB)
    (fun _ => fmpzPolyBinCapPre_to_res)
    (by framecalc using hm :
      (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  unfold FmpzPolyBinCapFail; framecalc using hmRes

private theorem mul_alloc_fail_m {ctx pool arena res a b : BitVec 64} {st : PoolState}
    {ar : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (FlintArenaAt arena ar.clearRetired ⋆
      (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆
       (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R))) m1) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapFail st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m1 := by
  have hm1R := arena_restore_clearRetired_m (by simpa only [sep_assoc] using hm1)
  have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
      FmpzPolyBinCapRest st res a b A B allocA allocB dA dB)
    (fun _ => fmpzPolyBinCapPre_to_res)
    (by framecalc using hm1R :
      (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m1)
  have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar)
    (by framecalc using hmRes : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ _) m1)
  unfold FmpzPolyBinCapFail; framecalc using hctx1

private theorem steal_conserves_single {ar : ArenaState} {res cR tmp : BitVec 64}
    {alloc outN : Nat} {dRes : BitVec 64 → Prop}
    (hdRes : ∀ k, dRes k ↔ inRange res 24 k ∨ inRange cR (8 * alloc) k)
    (htmpEq : tmp = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top) :
    ar.Conserves ((ar.bump (8 * outN)).retire (inRange cR (8 * alloc))) dRes
      (fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k) := by
  have hc := arena_steal_conserves (ar := ar) (resPtr := res) (cOld := cR) (tmpPtr := tmp)
    (allocOld := alloc) (tmpBytes := 8 * outN) (totalBytes := 8 * outN) (dRes := dRes)
    (dScratch := fun _ => False) hdRes
    (by intro k; dsimp only [ArenaState.clearRetired] at htmpEq; rw [htmpEq]; simp)
  intro k; have hk := hc k; dsimp only [ArenaState.retire] at hk ⊢; grind

private theorem bv64_add1_toNat {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem mul_outN_arith {aLen bLen : Nat} (hApos : 1 ≤ aLen) (hBpos : 1 ≤ bLen)
    (hALe : aLen ≤ 0x0FFFFFFF) (hBLe : bLen ≤ 0x0FFFFFFF) :
    let outN := aLen + bLen - 1
    BitVec.ofNat 64 aLen + BitVec.ofNat 64 bLen - 1#64 = BitVec.ofNat 64 outN ∧
    (BitVec.ofNat 64 outN).toNat = outN ∧
    (BitVec.ofNat 64 outN * 8#64).toNat = 8 * outN ∧
    (((if (BitVec.ofNat 64 outN * 8#64).toNat = 0 then 8
      else (BitVec.ofNat 64 outN * 8#64).toNat) + 7) / 8) * 8 = 8 * outN := by
  intro outN
  have hAN : (BitVec.ofNat 64 aLen).toNat = aLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBN : (BitVec.ofNat 64 bLen).toNat = bLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have houtNat : (BitVec.ofNat 64 outN).toNat = outN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have houtBv : BitVec.ofNat 64 aLen + BitVec.ofNat 64 bLen - 1#64 = BitVec.ofNat 64 outN := by
    apply BitVec.eq_of_toNat_eq
    have hsum : (BitVec.ofNat 64 aLen + BitVec.ofNat 64 bLen).toNat = aLen + bLen := by
      rw [BitVec.toNat_add, hAN, hBN, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsum]; change 1 ≤ aLen + bLen; omega),
      hsum, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hbytesNat : (BitVec.ofNat 64 outN * 8#64).toNat = 8 * outN := by
    rw [BitVec.toNat_mul, houtNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨houtBv, houtNat, hbytesNat, ?_⟩
  rw [hbytesNat]; split <;> omega

private theorem mul_read_a {st : PoolState} {res a b i : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < A.length)
    (hm : (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ cA vA, loadVal m i64 a = some cA ∧ loadVal m i64 (cA + i * 8#64) = some vA ∧
      BigInt.Denotes st vA (A[i.toNat]'hi) := by
  have ⟨hRdA, _⟩ := fmpzPolyBinCapPre_reads hm
  rcases hRdA with ⟨cA, hsA, _, _, hlenA, _, _, hdenA, hldCA, _, _, hallA⟩
  refine ⟨cA, hsA[i.toNat]'(by omega), hldCA, ?_,
    BigIntListDenotes.getElem hdenA i.toNat (by omega) hi⟩
  rw [Ext.bv64_ptr_add_mul8]; exact hallA i.toNat (by omega)

private theorem mul_read_b {st : PoolState} {res a b j : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hj : j.toNat < B.length)
    (hm : (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ cB vB, loadVal m i64 b = some cB ∧ loadVal m i64 (cB + j * 8#64) = some vB ∧
      BigInt.Denotes st vB (B[j.toNat]'hj) := by
  have ⟨_, hRdB⟩ := fmpzPolyBinCapPre_reads hm
  rcases hRdB with ⟨cB, hsB, _, _, hlenB, _, _, hdenB, hldCB, _, _, hallB⟩
  refine ⟨cB, hsB[j.toNat]'(by omega), hldCB, ?_,
    BigIntListDenotes.getElem hdenB j.toNat (by omega) hj⟩
  rw [Ext.bv64_ptr_add_mul8]; exact hallB j.toNat (by omega)

private theorem mul_ctx_enter {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arena ∧ loadVal m i64 ctx = some pool ∧
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
    (FlintArenaAt arena ar.clearRetired ⋆
      (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ R)) m := by
  have hctx := flintPolyCtxPtrs_unpack hm
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hctx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hctx)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hctx; framecalc using hctx)
  have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
    (by framecalc using hctx : (FlintArenaAt arena ar ⋆ _) m)
  exact ⟨hldAr, hldPool, hldTop, by framecalc using hmFrm⟩

/-! ## 2. `fmpz_poly_mul` (`16`) -/

set_option maxHeartbeats 800000 in
/-- `fmpz_poly_mul(ctx, res, a, b) -> {0, 1}`: capacity/domain-preserving product `A * B`. -/
theorem fmpz_poly_mul_cap_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec) :
    ∀ xs m Q X,
      ((fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
        ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
          (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
          st.Wf ∧ ar.Wf ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
           FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
          ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
            (dRes' : BitVec 64 → Prop) (m' : Mem 64),
            (rc = 0#64 ∨ rc = 1#64) →
            st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
            ((zPolyMul A B).length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
            (rc = 1#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyBinCapPost st' resPtr aPtr bPtr A B (zPolyMul A B)
                 alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
            (rc = 0#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyBinCapFail st' resPtr aPtr bPtr A B
                 alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')) :
        Spec [i64, i64, i64, i64] [i64]) xs m Q X →
      Func.wp Γ fmpz_poly_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf, hm, hQ⟩
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads (by framecalc using hm :
    (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdA0 with ⟨cA0, hsA0, _, hnormA, hlenA0, hAle0, hltA0, hdenA0, hldCA0, hldLA0, _, hallA0⟩
  rcases hRdB0 with ⟨cB0, hsB0, _, hnormB, hlenB0, hBle0, hltB0, hdenB0, hldCB0, hldLB0, _, hallB0⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_mul, fmpz_poly_mul_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA0, BitVec.ofNat 64 B.length, hldLB0, ?_⟩
  refine wp_join0_same (A = [] ∨ B = []) ?_ ?_
  · intro _ hzero; dsimp only [Blocks.get_here]
    obtain ⟨hst, hpost0⟩ := mul_zero_case_m hzero hm
    wp_unfold; exact ⟨hst, (hQ 1#64 st ar alloc dRes _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      harWf (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl hpost0⟩
  · intro J0 hJ0
    fbranch ha0 haNz
    · exact hJ0 (Or.inl (List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat ha0; rwa [hANat] at this)))
    · fbranch hb0 hbNz
      · exact hJ0 (Or.inr (List.eq_nil_of_length_eq_zero
          (by have := congrArg BitVec.toNat hb0; rwa [hBNat] at this)))
      · have hAne : A ≠ [] := fun h => haNz (by rw [h]; rfl)
        have hBne : B ≠ [] := fun h => hbNz (by rw [h]; rfl)
        have hApos : 1 ≤ A.length := by
          cases A with | nil => exact absurd rfl hAne | cons _ _ => simp
        have hBpos : 1 ≤ B.length := by
          cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
        have hRet0 : Q (0#64, ()) m := (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf
          (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
          (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (mul_fail_m hm)
        fbranch hAbig hAsmall
        · exact hRet0
        · fbranch hBbig hBsmall
          · exact hRet0
          · have hAleBig : A.length ≤ 0x0FFFFFFF := by rw [hANat] at hAsmall; exact hAsmall
            have hBleBig : B.length ≤ 0x0FFFFFFF := by rw [hBNat] at hBsmall; exact hBsmall
            let outN := A.length + B.length - 1
            obtain ⟨houtBv, houtNat, hbytesNat, halEq⟩ :=
              mul_outN_arith hApos hBpos hAleBig hBleBig
            obtain ⟨hldAr, hldPool, hldTop, hmFrm⟩ := mul_ctx_enter
              (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
            refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
            wp_unfold; rw [show (1 : BitVec 64) = 1#64 from rfl, houtBv]
            refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, hmFrm, ?_⟩
            dsimp only; intro tmp m1 hAllocRes
            fbranch htmp0 htmpNz
            · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
              · exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)
                  harWf (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                  (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (mul_alloc_fail_m hm1)
              · exact absurd htmp0 hne
            · rcases hAllocRes with ⟨h0, _⟩ | ⟨htmpEq, _, halLe, hwfF, hExtF, hm1⟩
              · exact absurd h0 htmpNz
              rw [show (8 : BitVec 64) = 8#64 from rfl, halEq] at halLe hwfF hExtF hm1
              obtain ⟨tmpInit, htmpInitLen, hm1Arr⟩ := region_to_array64_sep (n := outN)
                (by omega) (by framecalc using hm1 : (region tmp (8 * outN) ⋆ _) m1)
              let arF := ar.clearRetired.bump (8 * outN)
              have hArDom : ∀ k, inRange tmp (8 * outN) k ∨ arF.retired k ↔
                  inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
                intro k; dsimp only [arF, ArenaState.bump, ArenaState.clearRetired] at htmpEq ⊢
                rw [htmpEq, Nat.add_sub_cancel_left]; simp
              have hReleaseFail : ∀ (stF : PoolState) (tmpWs : List (BitVec 64)) (mF : Mem 64),
                  stF.Wf → st.Extends stF → tmpWs.length = outN →
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                   FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
                   FmpzPolyBinCapPre stF res a b A B alloc allocA allocB dRes dA dB ⋆ R) mF →
                  storeOk mF i64 (arena + 8#64) ∧
                  Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
                intro stF tmpWs mF hwfF' hExtF' hlenF hmF
                obtain ⟨hstTop, hpostF⟩ := mul_release_fail_m (ar := ar) (arF := arF) hwfF rfl rfl
                  (by dsimp [arF, ArenaState.bump, ArenaState.clearRetired]; omega)
                  hlenF (by omega) hArDom hmF
                exact ⟨hstTop, (hQ 0#64 stF ar alloc dRes _ (Or.inl rfl) hwfF' hExtF' harWf
                  (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                  (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hpostF⟩
              refine wp_loop_vars1 (fun k => outN - k.toNat)
                (fun k ml => ∃ tmpWs : List (BitVec 64),
                  k.toNat ≤ outN ∧ tmpWs.length = outN ∧
                  BigIntListDenotes st (tmpWs.take k.toNat) (List.replicate k.toNat 0) ∧
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                   FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
                   FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆
                   R) ml) ?_ ?_
              · rintro J k ml hBack ⟨tmpWs, hkle, htmpLen, hdenZ, hml⟩
                dsimp only [Blocks.get_here]
                fbranch hklt hkge
                · rw [houtNat] at hklt
                  obtain ⟨hstOk, hm2⟩ := array64_store_idx (i := k) (v := 1#64) (by omega)
                    (by framecalc using hml : (array64 tmp tmpWs ⋆ _) ml)
                  have hk1 := bv64_add1_toNat hklt (by omega)
                  refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, lift2]
                  refine hBack (k + 1#64) _ (by omega) ⟨tmpWs.set k.toNat 1#64, by omega,
                    by simp [htmpLen], ?_, by framecalc using hm2⟩
                  rw [hk1, list_take_set_prefix (by omega), List.replicate_succ']
                  exact BigIntListDenotes.append hdenZ ⟨BigInt.Denotes.zero st, trivial⟩
                · rw [houtNat] at hkge
                  have hkEq : k.toNat = outN := by omega
                  rw [hkEq, List.take_of_length_le (by omega)] at hdenZ
                  refine wp_loop_vars1 (fun i => A.length - i.toNat)
                    (fun i ml => ∃ (stl : PoolState) (tmpWs : List (BitVec 64)) (tmpZs : List Int),
                      stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.length ∧
                      tmpWs.length = outN ∧ tmpZs.length = outN ∧
                      BigIntListDenotes stl tmpWs tmpZs ∧
                      (∀ t, t < outN →
                        tmpZs.getD t 0 = (zPolyMul (A.take i.toNat) B).getD t 0) ∧
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                       FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
                       FmpzPolyBinCapPre stl res a b A B alloc allocA allocB dRes dA dB ⋆
                       R) ml) ?_ ?_
                  · rintro J i ml hBack ⟨stl, tmpWs, tmpZs, hwfL, hExtL, hile, htmpLen, htzLen,
                      hdenT, hinvT, hml⟩
                    dsimp only [Blocks.get_here]
                    fbranch hilt hige
                    · rw [hANat] at hilt
                      obtain ⟨cA, vA, hldCA, hldAi, hdAi⟩ := mul_read_a hilt
                        (by framecalc using hml :
                          (FmpzPolyBinCapPre stl res a b A B alloc allocA allocB
                            dRes dA dB ⋆ _) ml)
                      have hi1 := bv64_add1_toNat hilt (by omega)
                      refine ⟨cA, hldCA, vA, hldAi, ?_⟩
                      refine wp_join0 (fun mNext =>
                        ∃ (stN : PoolState) (tmpWsN : List (BitVec 64)) (tmpZsN : List Int),
                          stN.Wf ∧ st.Extends stN ∧ tmpWsN.length = outN ∧ tmpZsN.length = outN ∧
                          BigIntListDenotes stN tmpWsN tmpZsN ∧
                          (∀ t, t < outN →
                            tmpZsN.getD t 0 = (zPolyMul (A.take (i.toNat + 1)) B).getD t 0) ∧
                          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stN ⋆
                           FlintArenaAt arena arF ⋆ array64 tmp tmpWsN ⋆ MemDom ar.retired ⋆
                           FmpzPolyBinCapPre stN res a b A B alloc allocA allocB dRes dA dB ⋆
                           R) mNext) ?_ ?_
                      · rintro _ mNext ⟨stN, tmpWsN, tmpZsN, hwfN, hExtN, hlWN, hlZN, hdenN,
                          hinvN, hmN⟩
                        dsimp only [Blocks.get_here]; wp_unfold
                        exact hBack (i + 1#64) mNext (by omega) ⟨stN, tmpWsN, tmpZsN, hwfN, hExtN,
                          by omega, hlWN, hlZN, hdenN, by rw [hi1]; exact hinvN, hmN⟩
                      · intro J1 hJ1; fbranch haiNz hai0
                        · refine wp_loop_vars1 (fun j => B.length - j.toNat)
                            (fun j m2 =>
                              ∃ (st2 : PoolState) (tw2 : List (BitVec 64)) (tz2 : List Int),
                              st2.Wf ∧ st.Extends st2 ∧ j.toNat ≤ B.length ∧
                              tw2.length = outN ∧ tz2.length = outN ∧
                              BigIntListDenotes st2 tw2 tz2 ∧
                              BigInt.Denotes st2 vA (A[i.toNat]'hilt) ∧
                              (∀ t, t < outN → tz2.getD t 0 =
                                (zPolyMul (A.take i.toNat) B).getD t 0 +
                                if i.toNat ≤ t ∧ t < i.toNat + j.toNat
                                  then (A[i.toNat]'hilt) * B.getD (t - i.toNat) 0 else 0) ∧
                              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
                               FlintArenaAt arena arF ⋆ array64 tmp tw2 ⋆ MemDom ar.retired ⋆
                               FmpzPolyBinCapPre st2 res a b A B alloc allocA allocB dRes dA dB ⋆
                               R) m2) ?_ ?_
                          · rintro _ j m2 hBack2 ⟨st2, tw2, tz2, hwf2, hExt2, hjle, htwLen,
                              htzLen2, hden2, hdAi2, hinv2, hm2⟩
                            dsimp only [Blocks.get_here]
                            fbranch hjlt hjge
                            · rw [hBNat] at hjlt
                              obtain ⟨cB, vB, hldCB, hldBj, hdBj⟩ := mul_read_b hjlt
                                (by framecalc using hm2 :
                                  (FmpzPolyBinCapPre st2 res a b A B alloc allocA allocB
                                    dRes dA dB ⋆ _) m2)
                              have hj1 := bv64_add1_toNat hjlt (by omega)
                              have hijNat : (i + j).toNat = i.toNat + j.toNat := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                              refine ⟨cB, hldCB, vB, hldBj, ?_⟩
                              refine wp_join0 (fun m3 =>
                                ∃ (st3 : PoolState) (tw3 : List (BitVec 64)) (tz3 : List Int),
                                  st3.Wf ∧ st.Extends st3 ∧ tw3.length = outN ∧
                                  tz3.length = outN ∧ BigIntListDenotes st3 tw3 tz3 ∧
                                  BigInt.Denotes st3 vA (A[i.toNat]'hilt) ∧
                                  (∀ t, t < outN → tz3.getD t 0 =
                                    (zPolyMul (A.take i.toNat) B).getD t 0 +
                                    if i.toNat ≤ t ∧ t < i.toNat + (j.toNat + 1)
                                      then (A[i.toNat]'hilt) * B.getD (t - i.toNat) 0 else 0) ∧
                                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                                   BiPool.At pool st3 ⋆ FlintArenaAt arena arF ⋆
                                   array64 tmp tw3 ⋆ MemDom ar.retired ⋆
                                   FmpzPolyBinCapPre st3 res a b A B alloc allocA allocB
                                     dRes dA dB ⋆ R) m3) ?_ ?_
                              · rintro _ m3 ⟨st3, tw3, tz3, hwf3, hExt3, htw3, htz3, hden3, hdAi3,
                                  hinv3, hm3⟩
                                dsimp only [Blocks.get_here]; wp_unfold
                                exact hBack2 (j + 1#64) m3 (by omega) ⟨st3, tw3, tz3, hwf3, hExt3,
                                  by omega, htw3, htz3, hden3, hdAi3, by rw [hj1]; exact hinv3, hm3⟩
                              · intro J2 hJ2; fbranch hbjNz hbj0
                                · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                                  refine ⟨st2, A[i.toNat]'hilt, B[j.toNat]'hjlt, _, hwf2, hdAi2,
                                    hdBj, by framecalc using hm2, ?_⟩
                                  dsimp only; intro prod st3 m3 hwf3 hExt23 hprodRes hm3
                                  have hExt03 := PoolState.Extends.trans hExt2 hExt23
                                  have hm3' := sep_mono (P' := FmpzPolyBinCapPre st3 res a b A B
                                      alloc allocA allocB dRes dA dB)
                                    (fun _ => fmpzPolyBinCapPre_mono hExt23)
                                    (by framecalc using hm3 :
                                      (FmpzPolyBinCapPre st2 res a b A B alloc allocA allocB
                                        dRes dA dB ⋆ _) m3)
                                  fbranch hp0 hpNz
                                  · exact hReleaseFail st3 tw2 m3 hwf3 hExt03 htwLen
                                      (by framecalc using hm3')
                                  · have hpDen : BigInt.Denotes st3 prod
                                        ((A[i.toNat]'hilt) * (B[j.toNat]'hjlt)) := by
                                      rcases hprodRes with h0 | hd
                                      · exact absurd h0 hpNz
                                      · exact hd
                                    have hldT : loadVal m3 i64 (tmp + (i + j) * 8#64) =
                                        some (tw2[(i + j).toNat]'(by omega)) :=
                                      array64_load_idx (by omega) (by framecalc using hm3')
                                    have hdT : BigInt.Denotes st3 (tw2[(i + j).toNat]'(by omega))
                                        (tz2[(i + j).toNat]'(by omega)) :=
                                      BigInt.Denotes.mono hExt23 (BigIntListDenotes.getElem hden2
                                        (i + j).toNat (by omega) (by omega))
                                    refine ⟨tw2[(i + j).toNat]'(by omega), hldT, ?_⟩
                                    refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                                    refine ⟨st3, tz2[(i + j).toNat]'(by omega),
                                      (A[i.toNat]'hilt) * (B[j.toNat]'hjlt), _, hwf3, hdT, hpDen,
                                      by framecalc using hm3', ?_⟩
                                    dsimp only; intro sum st4 m4 hwf4 hExt34 hsumRes hm4
                                    have hExt04 := PoolState.Extends.trans hExt03 hExt34
                                    have hm4' := sep_mono (P' := FmpzPolyBinCapPre st4 res a b A B
                                        alloc allocA allocB dRes dA dB)
                                      (fun _ => fmpzPolyBinCapPre_mono hExt34)
                                      (by framecalc using hm4 :
                                        (FmpzPolyBinCapPre st3 res a b A B alloc allocA allocB
                                          dRes dA dB ⋆ _) m4)
                                    fbranch hs0 hsNz
                                    · exact hReleaseFail st4 tw2 m4 hwf4 hExt04 htwLen
                                        (by framecalc using hm4')
                                    · have hsDen : BigInt.Denotes st4 sum
                                          (tz2[(i + j).toNat]'(by omega) +
                                           (A[i.toNat]'hilt) * (B[j.toNat]'hjlt)) := by
                                        rcases hsumRes with h0 | hd
                                        · exact absurd h0 hsNz
                                        · exact hd
                                      obtain ⟨hstOk, hm5⟩ := array64_store_idx (i := i + j)
                                        (v := sum) (by omega)
                                        (by framecalc using hm4' : (array64 tmp tw2 ⋆ _) m4)
                                      let tw4 := tw2.set (i + j).toNat sum
                                      let tz4 := tz2.set (i + j).toNat
                                        (tz2[(i + j).toNat]'(by omega) +
                                         (A[i.toNat]'hilt) * (B[j.toNat]'hjlt))
                                      refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, lift2]
                                      refine hJ2 _ ⟨st4, tw4, tz4, hwf4, hExt04,
                                        by simp [tw4, htwLen], by simp [tz4, htzLen2],
                                        mul_inner_set_denotes
                                          (PoolState.Extends.trans hExt23 hExt34) (by omega)
                                          hden2 hsDen,
                                        BigInt.Denotes.mono
                                          (PoolState.Extends.trans hExt23 hExt34) hdAi2,
                                        fun t ht => by
                                          dsimp only [tz4]
                                          have hget : tz2[(i + j).toNat]'(by omega) =
                                              tz2[i.toNat + j.toNat]'(by omega) := by congr 1
                                          rw [hget]; simp only [hijNat]
                                          exact mul_inner_set_inv hilt hjlt htzLen2 hinv2
                                            (by omega) t ht,
                                        by framecalc using hm5⟩
                                · have hB0 : B[j.toNat]'hjlt = 0 :=
                                    (BigInt.Denotes.eq_one_iff hdBj).mp hbj0
                                  exact hJ2 m2 ⟨st2, tw2, tz2, hwf2, hExt2, htwLen, htzLen2,
                                    hden2, hdAi2, mul_inner_zero_inv hilt hjlt hB0 hinv2, hm2⟩
                            · rw [hBNat] at hjge
                              have hjEq : j.toNat = B.length := by omega
                              refine hJ1 m2 ⟨st2, tw2, tz2, hwf2, hExt2, htwLen, htzLen2, hden2,
                                fun t ht => by
                                  rw [hinv2 t ht, hjEq, zPolyMul_take_succ_getD A B hilt t],
                                hm2⟩
                          · intro J2 hJ2; wp_unfold
                            refine hJ2 0#64 ml ⟨stl, tmpWs, tmpZs, hwfL, hExtL, Nat.zero_le _,
                              htmpLen, htzLen, hdenT, hdAi, ?_, hml⟩
                            intro t ht; rw [hinvT t ht]
                            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                            split
                            · omega
                            · simp
                        · have hA0 : A[i.toNat]'hilt = 0 :=
                            (BigInt.Denotes.eq_one_iff hdAi).mp hai0
                          refine hJ1 ml ⟨stl, tmpWs, tmpZs, hwfL, hExtL, htmpLen, htzLen, hdenT,
                            fun t ht => by
                              rw [hinvT t ht, zPolyMul_take_succ_getD A B hilt t, hA0, Int.zero_mul]
                              simp,
                            hml⟩
                    · rw [hANat] at hige
                      have hiEq : i.toNat = A.length := by omega
                      rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hinvT
                      have hnormEq : zPolyNormalise tmpZs = zPolyMul A B :=
                        zPolyNormalise_eq_of_len_getD (zPolyIsNormal_mulI A B)
                          (by rw [htzLen]; exact zPolyMul_length_le_add_sub hAne hBne)
                          (by rw [htzLen]; exact hinvT)
                      refine wp_loop_vars1 (fun ol => ol.toNat)
                        (fun ol m3 => ml = m3 ∧ ol.toNat ≤ outN ∧
                          ∀ t, ol.toNat ≤ t → t < outN → tmpZs.getD t 0 = 0) ?_ ?_
                      · rintro _ ol m3 hBack3 ⟨rfl, holLe, holZ⟩
                        dsimp only [Blocks.get_here]
                        refine wp_join0_same (ol.toNat = 0 ∨ tmpZs.getD (ol.toNat - 1) 0 ≠ 0) ?_ ?_
                        · intro _ hdone; dsimp only [Blocks.get_here]
                          have htkEq : zPolyMul A B = tmpZs.take ol.toNat := by
                            rw [← hnormEq]; exact zPolyNormalise_eq_take (by omega)
                              (by rw [htzLen]; exact holZ) hdone
                          have holLen : ol.toNat = (zPolyMul A B).length := by
                            rw [htkEq, List.length_take_of_le (by omega)]
                          have holBv : ol = BitVec.ofNat 64 (zPolyMul A B).length :=
                            holLen ▸ BitVec.eq_of_toNat_eq
                              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ol.isLt])
                          have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
                              FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB)
                            (fun _ => fmpzPolyBinCapPre_to_res) (by framecalc using hml :
                              (FmpzPolyBinCapPre stl res a b A B alloc allocA allocB
                                dRes dA dB ⋆ _) ml)
                          obtain ⟨cR, nR, wsR, _, hlenR, hltR, hdRes, hflatR⟩ :=
                            fmpzPolySlotCap_withDom_unpack (by framecalc using hmRes :
                              (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) ml)
                          have hldAl : loadVal ml i64 (res + 16#64) =
                              some (BitVec.ofNat 64 alloc) :=
                            loadVal_cell64 (by framecalc using hflatR)
                          have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          wp_unfold; refine ⟨BitVec.ofNat 64 alloc, hldAl, ?_⟩
                          fbranch hgeAl hltAl
                          · have hfitAl : ol.toNat ≤ alloc := by rw [← halNat]; exact hgeAl
                            refine wp_loop_vars1 (fun k => ol.toNat - k.toNat)
                              (fun k mc => ∃ wsC : List (BitVec 64),
                                k.toNat ≤ ol.toNat ∧ wsC.length = alloc ∧
                                wsC.take k.toNat = tmpWs.take k.toNat ∧
                                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                                 BiPool.At pool stl ⋆ FlintArenaAt arena arF ⋆
                                 array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
                                 cell64 res cR ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆
                                 cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsC ⋆
                                 FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ R) mc)
                              ?_ ?_
                            · rintro _ k mc hBackC ⟨wsC, hkleC, hlenC, htkC, hmc⟩
                              dsimp only [Blocks.get_here]
                              fbranch hkltC hkgeC
                              · have hldTk : loadVal mc i64 (tmp + k * 8#64) =
                                    some (tmpWs[k.toNat]'(by omega)) :=
                                  array64_load_idx (by omega) (by framecalc using hmc)
                                have hldCR : loadVal mc i64 res = some cR :=
                                  loadVal_cell64 (by framecalc using hmc)
                                obtain ⟨hstOk, hmc1⟩ := array64_store_idx (i := k)
                                  (v := tmpWs[k.toNat]'(by omega)) (by omega)
                                  (by framecalc using hmc : (array64 cR wsC ⋆ _) mc)
                                have hk1 := bv64_add1_toNat hkltC (by omega)
                                refine ⟨cR, hldCR, tmpWs[k.toNat]'(by omega), hldTk, hstOk, ?_⟩
                                dsimp only [Arg.val, lift2]
                                refine hBackC (k + 1#64) _ (by omega) ⟨wsC.set k.toNat
                                  (tmpWs[k.toNat]'(by omega)), by omega, by simp [hlenC], ?_,
                                  by framecalc using hmc1⟩
                                rw [hk1, list_take_set_prefix (by omega), htkC,
                                  List.take_succ_eq_append_getElem (by omega)]
                              · have hkEqC : k.toNat = ol.toNat := by omega
                                rw [hkEqC] at htkC
                                obtain ⟨hstLen, hstTop, hpostC⟩ := mul_copy_finish_m (ar := ar)
                                  (arF := arF) hwfF rfl rfl
                                  (by dsimp [arF, ArenaState.bump, ArenaState.clearRetired]; omega)
                                  htmpLen (by omega) hlenC hltR hfitAl htkC htkEq holLen holBv
                                  hdenT hdRes hArDom hmc
                                exact ⟨hstLen, hstTop, (hQ 1#64 stl ar alloc dRes _ (Or.inr rfl)
                                  hwfL hExtL harWf (ArenaState.Extends.refl ar)
                                  (ArenaState.Conserves.refl ar dRes)
                                  (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl hpostC⟩
                            · intro Jc hJc; wp_unfold
                              exact hJc 0#64 ml ⟨wsR, Nat.zero_le _, hlenR, by simp,
                                by framecalc using hflatR⟩
                          · have hltAlN : alloc < (zPolyMul A B).length := by
                              rw [← halNat, ← holLen]; exact hltAl
                            obtain ⟨hst1, hst2, hst3, hpostS⟩ := mul_steal_finish_m (ar := ar)
                              (ml := ml) htmpLen hlenR hltR (by omega) holLe htkEq holLen holBv
                              hdenT (by framecalc using hflatR : (_ ⋆ R) ml)
                            let ar' := (ar.bump (8 * outN)).retire (inRange cR (8 * alloc))
                            let dNew : BitVec 64 → Prop :=
                              fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k
                            rw [houtBv]
                            exact ⟨hst1, hst2, hst3, (hQ 1#64 stl ar' outN dNew _ (Or.inr rfl)
                              hwfL hExtL
                              (ArenaState.Wf.retire (ArenaState.Wf.bump harWf halLe (by omega)))
                              (ArenaState.Extends.trans (ArenaState.Extends.bump ar _)
                                (ArenaState.Extends.retire _ _))
                              (steal_conserves_single hdRes htmpEq)
                              (fun h => by omega)).1 rfl hpostS⟩
                        · intro Jd hJd
                          fbranch hgt0 hle0
                          · have holPos : 0 < ol.toNat := by simpa using hgt0
                            have hidx : (ol - 1#64).toNat = ol.toNat - 1 := by
                              rw [BitVec.toNat_sub_of_le (by
                                  rw [BitVec.le_def]; change 1 ≤ ol.toNat; omega)]; rfl
                            have hldT : loadVal ml i64 (tmp + (ol - 1#64) * 8#64) =
                                some (tmpWs[(ol - 1#64).toNat]'(by omega)) :=
                              array64_load_idx (by omega) (by framecalc using hml)
                            have hdT : BigInt.Denotes stl (tmpWs[ol.toNat - 1]'(by omega))
                                (tmpZs[ol.toNat - 1]'(by omega)) :=
                              BigIntListDenotes.getElem hdenT (ol.toNat - 1) (by omega) (by omega)
                            refine ⟨tmpWs[(ol - 1#64).toNat]'(by omega), hldT, ?_⟩
                            fbranch htz0 htzNz
                            · simp only [hidx] at htz0
                              have hz : tmpZs[ol.toNat - 1]'(by omega) = 0 :=
                                (BigInt.Denotes.eq_one_iff hdT).mp htz0
                              refine hBack3 (ol - 1#64) ml (by omega) ⟨rfl, by omega,
                                fun t ht1 ht2 => by
                                  by_cases hte : t = ol.toNat - 1
                                  · subst hte; rw [list_getD_lt (by omega)]; exact hz
                                  · exact holZ t (by omega) ht2⟩
                            · simp only [hidx] at htzNz
                              have hnzT : tmpZs.getD (ol.toNat - 1) 0 ≠ 0 := by
                                rw [list_getD_lt (by omega)]
                                exact fun h0 => htzNz ((BigInt.Denotes.eq_one_iff hdT).mpr h0)
                              exact hJd (Or.inr hnzT)
                          · have hol0 : ol.toNat = 0 := by
                              rw [show (0 : BitVec 64).toNat = 0 from rfl] at hle0; omega
                            exact hJd (Or.inl hol0)
                      · intro J3 hJ3; wp_unfold
                        exact hJ3 (BitVec.ofNat 64 outN) ml
                          ⟨rfl, by rw [houtNat]; exact Nat.le_refl _,
                           fun _ h1 h2 => by rw [houtNat] at h1; omega⟩
                  · intro J2 hJ2; wp_unfold
                    refine hJ2 0#64 ml ⟨st, tmpWs, List.replicate outN 0, hwf,
                      PoolState.Extends.refl st, Nat.zero_le _, htmpLen, by simp, hdenZ,
                      fun t ht => by simp [List.getD_eq_getElem?_getD, ht]; rfl, hml⟩
              · intro J1 hJ1; wp_unfold
                exact hJ1 0#64 m1 ⟨tmpInit, Nat.zero_le _, htmpInitLen,
                  by simp [BigIntListDenotes], by framecalc using hm1Arr⟩


/-- `fmpz_poly_mul(ctx, res, a, b) -> {0, 1}`: aliasing-safe schoolbook product `A * B`. -/
theorem fmpz_poly_mul_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec) :
    ∀ xs m Q X, fmpzPolyMulSpec xs m Q X → Func.wp Γ fmpz_poly_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre
    (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hcap : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  refine fmpz_poly_mul_cap_wp Γ hAlloc hMulOom hAddOom (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      by framecalc using hptrs, fun rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr
        hCons hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapPost at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1
      (by unfold FmpzPolyBinPost; framecalc using h2)
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapFail at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyBinFail; framecalc using h2)

/-! ## 3. `fmpz_poly_inflate` (`28`) -/

set_option maxHeartbeats 800000 in
/-- `fmpz_poly_inflate(arena, res, a, n) -> {0, 1}` preserving `a`'s capacity & domain. -/
theorem fmpz_poly_inflate_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpzPolyInflateCapSpec xs m Q X → Func.wp Γ fmpz_poly_inflate.body xs m Q X := by
  rintro ⟨arena, res, a, n, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, allocA, dRes, dA, R,
    hwf, harWf, hn1, hm, hQ⟩
  have hRd0 := fmpzPolyUnaryCapPre_reads
    (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  rcases hRd0 with ⟨cA0, hsA0, _, hnormA, hlenA0, hAle0, hltA0, hdenA0, hldCA0, hldLA0, _, hallA0⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_inflate, fmpz_poly_inflate_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
  fbranch hl0 hlNz
  · have hA0 : A = [] := List.eq_nil_of_length_eq_zero
      (by have := congrArg BitVec.toNat hl0; rwa [hANat] at this)
    have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
        FmpzPolyUnaryCapRest st res a A allocA dA)
      (fun _ => fmpzPolyUnaryCapPre_to_res)
      (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
      (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
    refine ⟨hst, ?_⟩
    exact (hQ 1#64 ar alloc dRes (storeMem m i64 (res + 8#64) 0#64) (Or.inr rfl) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
      (by unfold FmpzPolyUnaryCapPost; rw [hA0] at hm1 ⊢
          have hinf0 : zPolyInflate [] n.toNat = [] := by
            unfold zPolyInflate; cases n.toNat with
            | zero => rfl | succ k => cases k <;> rfl
          rw [hinf0]; framecalc using hm1)
  · have hAne : A ≠ [] := fun h => hlNz (by rw [h]; rfl)
    have hApos : 1 ≤ A.length := by cases A with | nil => exact absurd rfl hAne | cons _ _ => simp
    refine wp_join0_same (n.toNat = 1 ∨ A.length = 1) ?_ ?_
    · intro _ htriv; dsimp only [Blocks.get_here]
      have hinfEq : zPolyInflate A n.toNat = A := by
        rcases htriv with hn1' | hA1
        · rw [hn1']; unfold zPolyInflate; exact hnormA.symm
        · cases hAc : A with
          | nil => simp [hAc] at hA1
          | cons c tl =>
            cases tl with
            | nil =>
              unfold zPolyInflate; rw [← hAc, ← hnormA, hAc]
              cases hn0 : n.toNat with
              | zero => omega
              | succ k => cases k with
                | zero => rfl
                | succ _ => simp [zPolyInflateAux]; rw [← hAc]; exact hnormA.symm
            | cons _ _ => simp [hAc] at hA1
      have hneedEq : (if A = [] then 0 else (A.length - 1) * n.toNat + 1) = A.length := by
        simp only [hAne, ↓reduceIte]
        rcases htriv with hn1' | hA1
        · rw [hn1']; omega
        · rw [hA1]; simp
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, ?_⟩
      dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1 hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        exact (hQ rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1
          (by rw [hneedEq]; exact hNoRe)).1 h1 (by rw [hinfEq]; exact hm1)
      · intro h0 hm1; wp_unfold
        exact (hQ rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1
          (by rw [hneedEq]; exact hNoRe)).2 h0 hm1
    · intro Jt hJt
      fbranch hnEq1 hnNe1
      · exact hJt (Or.inl (congrArg BitVec.toNat hnEq1))
      · refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
        fbranch hl1 hlNe1
        · exact hJt (Or.inr (by have := congrArg BitVec.toNat hl1; rwa [hANat] at this))
        · have hRet0 : Q (0#64, ()) m := by
            have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
                FmpzPolyUnaryCapRest st res a A allocA dA)
              (fun _ => fmpzPolyUnaryCapPre_to_res)
              (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
            exact (hQ 0#64 ar alloc dRes m (Or.inl rfl) harWf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
              (by unfold FmpzPolyUnaryCapFail; framecalc using hmRes)
          fbranch hn0 hnNz
          · exact hRet0
          · fbranch hnbig hnsmall
            · exact hRet0
            · refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
              fbranch hAbig hAsmall
              · exact hRet0
              · have hnLe : n.toNat ≤ 0x0FFFFFFF := by
                  rw [show (0x0FFFFFFF : BitVec 64).toNat = 0x0FFFFFFF from rfl] at hnsmall
                  exact hnsmall
                have hALe : A.length ≤ 0x0FFFFFFF := by
                  rw [hANat, show (0x0FFFFFFF : BitVec 64).toNat = 0x0FFFFFFF from rfl] at hAsmall
                  exact hAsmall
                have hdegBv : BitVec.ofNat 64 A.length - 1#64 =
                    BitVec.ofNat 64 (A.length - 1) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le
                      (by rw [BitVec.le_def, hANat]; change 1 ≤ A.length; omega),
                    hANat, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
                wp_unfold; rw [show (1 : BitVec 64) = 1#64 from rfl, hdegBv]
                refine wp_udiv_of hnNz ?_
                fbranch hdegBig hdegOk
                · exact hRet0
                ·
                    have hdegBound : (A.length - 1) * n.toNat ≤ 0x0FFFFFFF := by
                      have h1 : (A.length - 1) ≤ 0x0FFFFFFF / n.toNat := by
                        dsimp only [Arg.val] at hdegOk
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                          BitVec.toNat_udiv,
                          show (0x0FFFFFFF : BitVec 64).toNat = 0x0FFFFFFF from rfl] at hdegOk
                        exact hdegOk
                      have := Nat.mul_le_mul_right n.toNat h1
                      have := Nat.div_mul_le_self 0x0FFFFFFF n.toNat
                      omega
                    let outN := (A.length - 1) * n.toNat + 1
                    have houtBv : BitVec.ofNat 64 (A.length - 1) * n + 1#64 =
                        BitVec.ofNat 64 outN := by
                      apply BitVec.eq_of_toNat_eq
                      have hsub : (BitVec.ofNat 64 (A.length - 1)).toNat = A.length - 1 := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hm1 : (BitVec.ofNat 64 (A.length - 1) * n).toNat =
                          (A.length - 1) * n.toNat := by
                        rw [BitVec.toNat_mul, hsub,
                          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdegBound (by omega))]
                      rw [BitVec.toNat_add, hm1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have houtNat : (BitVec.ofNat 64 outN).toNat = outN := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
                      loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
                    have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
                      (by framecalc using hm : (FlintArenaAt arena ar ⋆ _) m)
                    have hbytesNat : (BitVec.ofNat 64 outN * 8#64).toNat = 8 * outN := by
                      rw [BitVec.toNat_mul, houtNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                    have halEq : (((if (BitVec.ofNat 64 outN * 8#64).toNat = 0 then 8
                        else (BitVec.ofNat 64 outN * 8#64).toNat) + 7) / 8) * 8 = 8 * outN := by
                      rw [hbytesNat]; split <;> omega
                    refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
                    wp_unfold; rw [houtBv]
                    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
                    refine ⟨ar.clearRetired,
                      MemDom ar.retired ⋆ FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R,
                      ArenaState.Wf.clearRetired harWf, by framecalc using hmFrm, ?_⟩
                    dsimp only; intro tmp m1 hAllocRes
                    fbranch htmp0 htmpNz
                    · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
                      · have hm1R := arena_restore_clearRetired_m
                          (by simpa only [sep_assoc] using hm1)
                        have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
                            FmpzPolyUnaryCapRest st res a A allocA dA)
                          (fun _ => fmpzPolyUnaryCapPre_to_res)
                          (by framecalc using hm1R :
                            (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m1)
                        exact (hQ 0#64 ar alloc dRes m1 (Or.inl rfl) harWf
                          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
                          (by unfold FmpzPolyUnaryCapFail; framecalc using hmRes)
                      · exact absurd htmp0 hne
                    · rcases hAllocRes with ⟨h0, _⟩ | ⟨htmpEq, _, halLe, hwfF, _, hm1⟩
                      · exact absurd h0 htmpNz
                      rw [show (8 : BitVec 64) = 8#64 from rfl, halEq] at halLe hwfF hm1
                      obtain ⟨tmpInit, htmpInitLen, hm1Arr⟩ := region_to_array64_sep (n := outN)
                        (by omega) (by framecalc using hm1 : (region tmp (8 * outN) ⋆ _) m1)
                      let arF := ar.clearRetired.bump (8 * outN)
                      have hArDom : ∀ k, inRange tmp (8 * outN) k ∨ arF.retired k ↔
                          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
                        intro k
                        dsimp only [arF, ArenaState.bump, ArenaState.clearRetired] at htmpEq ⊢
                        rw [htmpEq, Nat.add_sub_cancel_left]; simp
                      -- Loop 1: zero-fill `tmp[0..outN)`
                      refine wp_loop_vars1 (fun i => outN - i.toNat)
                        (fun i ml =>
                          ∃ (tmpWs : List (BitVec 64)) (htmpLen : tmpWs.length = outN)
                            (hile : i.toNat ≤ outN),
                            (∀ k (hk : k < i.toNat), tmpWs[k]'(by omega) = 1#64) ∧
                            (FlintArenaAt arena arF ⋆ array64 tmp tmpWs ⋆ MemDom ar.retired ⋆
                             FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) ml) ?_ ?_
                      · rintro _ i ml hBack ⟨tmpWs, htmpLen, hile, hallZ, hml⟩
                        dsimp only [Blocks.get_here]
                        fbranch hilt hige
                        · rw [houtNat] at hilt
                          obtain ⟨hstOk, hm2⟩ := array64_store_idx (i := i) (v := 1#64) (by omega)
                            (by framecalc using hml : (array64 tmp tmpWs ⋆ _) ml)
                          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          refine ⟨hstOk, ?_⟩
                          dsimp only [Arg.val, lift2]
                          refine hBack (i + 1#64) _ (by omega) ⟨tmpWs.set i.toNat 1#64,
                            by simp [htmpLen], by omega, ?_, by framecalc using hm2⟩
                          intro k hk; rw [hi1] at hk
                          by_cases hke : k = i.toNat
                          · subst hke; simp
                          · rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                            exact hallZ k (by omega)
                        · rw [houtNat] at hige
                          have hiEq : i.toNat = outN := by omega
                          -- Loop 2: scatter `tmp[i * n] = a->coeffs[i]`
                          refine wp_loop_vars1 (fun i => A.length - i.toNat)
                            (fun i m2 =>
                              ∃ (tmpWs2 : List (BitVec 64)) (htmpLen2 : tmpWs2.length = outN),
                                i.toNat ≤ A.length ∧
                                (∀ k (hk : k < outN), BigInt.Denotes st (tmpWs2[k]'(by omega))
                                  (if k % n.toNat = 0 ∧ k / n.toNat < i.toNat
                                    then A.getD (k / n.toNat) 0 else 0)) ∧
                                (FlintArenaAt arena arF ⋆ array64 tmp tmpWs2 ⋆ MemDom ar.retired ⋆
                                 FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) m2) ?_ ?_
                          · rintro _ i m2 hBack2 ⟨tmpWs2, htmpLen2, hile2, hden2, hm2⟩
                            dsimp only [Blocks.get_here]
                            have hRd2 := fmpzPolyUnaryCapPre_reads
                              (by framecalc using hm2 :
                                (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m2)
                            rcases hRd2 with ⟨cA2, hsA2, _, _, hlenA2, _, _, hdenA2, hldCA2, hldLA2,
                              _, hallA2⟩
                            wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA2, ?_⟩
                            fbranch hilt2 hige2
                            · rw [hANat] at hilt2
                              have hldAi : loadVal m2 i64 (cA2 + i * 8#64) =
                                  some (hsA2[i.toNat]'(by omega)) := by
                                rw [Ext.bv64_ptr_add_mul8]; exact hallA2 i.toNat (by omega)
                              have hinNat : (i * n).toNat = i.toNat * n.toNat := by
                                rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by
                                  have : i.toNat * n.toNat ≤ (A.length - 1) * n.toNat :=
                                    Nat.mul_le_mul_right _ (by omega)
                                  omega)]
                              have hinLt : (i * n).toNat < outN := by
                                rw [hinNat]
                                have : i.toNat * n.toNat ≤ (A.length - 1) * n.toNat :=
                                  Nat.mul_le_mul_right _ (by omega)
                                omega
                              obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i * n)
                                (v := hsA2[i.toNat]'(by omega)) (by omega)
                                (by framecalc using hm2 : (array64 tmp tmpWs2 ⋆ _) m2)
                              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine ⟨cA2, hldCA2, hsA2[i.toNat]'(by omega), hldAi, hstOk, ?_⟩
                              refine hBack2 (i + 1#64) _ (by omega)
                                ⟨tmpWs2.set (i * n).toNat (hsA2[i.toNat]'(by omega)),
                                 by simp [htmpLen2], by omega, ?_, by framecalc using hm3⟩
                              intro k hk
                              by_cases hke : k = (i * n).toNat
                              · subst hke
                                simp only [List.getElem_set_self, hinNat, Nat.mul_mod_left,
                                  Nat.mul_div_cancel _ (by omega : 0 < n.toNat), hi1,
                                  show i.toNat < i.toNat + 1 by omega, and_self, ↓reduceIte,
                                  list_getD_lt hilt2]
                                exact BigIntListDenotes.getElem hdenA2 i.toNat (by omega) hilt2
                              · rw [List.getElem_set_ne (Ne.symm hke)]
                                have hneDiv : ¬ (k % n.toNat = 0 ∧ k / n.toNat = i.toNat) := by
                                  rintro ⟨hm0, hd⟩
                                  have : k = i.toNat * n.toNat := by
                                    have := Nat.div_add_mod k n.toNat
                                    rw [hm0, hd, Nat.add_zero, Nat.mul_comm] at this
                                    exact this.symm
                                  exact hke (by rw [hinNat]; exact this)
                                have hcond : (k % n.toNat = 0 ∧ k / n.toNat < (i + 1#64).toNat) ↔
                                    (k % n.toNat = 0 ∧ k / n.toNat < i.toNat) := by
                                  rw [hi1]; constructor <;> rintro ⟨h1, h2⟩
                                  · exact ⟨h1, Classical.byContradiction fun hge =>
                                      hneDiv ⟨h1, by omega⟩⟩
                                  · exact ⟨h1, by omega⟩
                                simp only [hcond]; exact hden2 k hk
                            · rw [hANat] at hige2
                              have hiEq2 : i.toNat = A.length := by omega
                              have hinfLen : (zPolyInflate A n.toNat).length = outN :=
                                zPolyInflate_length_eq hnormA hAne hn1
                              have hinfNorm : zPolyIsNormal (zPolyInflate A n.toNat) := by
                                unfold zPolyInflate
                                cases h : n.toNat with
                                | zero => omega
                                | succ k => cases k with
                                  | zero => exact zPolyIsNormal_normalise A
                                  | succ _ => exact zPolyIsNormal_normalise _
                              have hdenInf : BigIntListDenotes st tmpWs2 (zPolyInflate A n.toNat) :=
                                by apply BigIntListDenotes.of_getElem (by omega)
                                   intro k hk1 hk2
                                   have h1 := hden2 k (by omega)
                                   have h2 := zPolyInflate_getD A hn1 k
                                   rw [list_getD_lt hk2] at h2
                                   rw [h2]; rw [hiEq2] at h1
                                   by_cases hm0 : k % n.toNat = 0
                                   · simp only [hm0, ↓reduceIte, true_and] at h1 ⊢
                                     by_cases hdiv : k / n.toNat < A.length
                                     · simpa [hdiv] using h1
                                     · simp only [hdiv, ↓reduceIte] at h1
                                       rwa [list_getD_eq_zero_of_le (by omega)]
                                   · simpa [hm0] using h1
                              have hmRes := sep_mono
                                (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
                                  FmpzPolyUnaryCapRest st res a A allocA dA)
                                (fun _ => fmpzPolyUnaryCapPre_to_res)
                                (by framecalc using hm2 :
                                  (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m2)
                              obtain ⟨cR, nR, wsR, _, hlenR, hltR, hdRes, hflatR⟩ :=
                                fmpzPolySlotCap_withDom_unpack (by framecalc using hmRes :
                                  (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m2)
                              have hldAl : loadVal m2 i64 (res + 16#64) =
                                  some (BitVec.ofNat 64 alloc) :=
                                loadVal_cell64 (by framecalc using hflatR)
                              have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                              refine ⟨BitVec.ofNat 64 alloc, hldAl, ?_⟩
                              fbranch hgeAl hltAl
                              · have hfitAl : outN ≤ alloc := by
                                  rw [← halNat, ← houtNat]; exact hgeAl
                                refine wp_loop_vars1 (fun i => outN - i.toNat)
                                  (fun i mc =>
                                    ∃ wsC : List (BitVec 64),
                                      i.toNat ≤ outN ∧ wsC.length = alloc ∧
                                      wsC.take i.toNat = tmpWs2.take i.toNat ∧
                                      (FlintArenaAt arena arF ⋆ array64 tmp tmpWs2 ⋆
                                       MemDom ar.retired ⋆ cell64 res cR ⋆
                                       cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆
                                       cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆
                                       array64 cR wsC ⋆
                                       FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R) mc) ?_ ?_
                                · rintro _ i mc hBackC ⟨wsC, hileC, hlenC, htkC, hmc⟩
                                  dsimp only [Blocks.get_here]
                                  fbranch hiltC higeC
                                  · rw [houtNat] at hiltC
                                    have hldTi : loadVal mc i64 (tmp + i * 8#64) =
                                        some (tmpWs2[i.toNat]'(by omega)) :=
                                      array64_load_idx (by omega) (by framecalc using hmc)
                                    have hldCR : loadVal mc i64 res = some cR :=
                                      loadVal_cell64 (by framecalc using hmc)
                                    obtain ⟨hstOk, hmc1⟩ := array64_store_idx (i := i)
                                      (v := tmpWs2[i.toNat]'(by omega)) (by omega)
                                      (by framecalc using hmc : (array64 cR wsC ⋆ _) mc)
                                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                      rw [BitVec.toNat_add,
                                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    refine ⟨cR, hldCR, tmpWs2[i.toNat]'(by omega), hldTi, hstOk, ?_⟩
                                    dsimp only [Arg.val, lift2]
                                    refine hBackC (i + 1#64) _ (by omega) ⟨wsC.set i.toNat
                                      (tmpWs2[i.toNat]'(by omega)), by omega, by simp [hlenC], ?_,
                                      by framecalc using hmc1⟩
                                    rw [hi1, list_take_set_prefix (by omega), htkC,
                                      List.take_succ_eq_append_getElem (by omega)]
                                  · rw [houtNat] at higeC
                                    have hiEqC : i.toNat = outN := by omega
                                    have htkC' := htkC
                                    rw [hiEqC,
                                      List.take_of_length_le (l := tmpWs2) (by omega)] at htkC'
                                    have htkC := htkC'
                                    obtain ⟨hstLen, hmc1⟩ := store_cell64 (BitVec.ofNat 64 outN)
                                      (by framecalc using hmc :
                                        (cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆ _) mc)
                                    have hrel := pull_array_to_release_m (arF := arF) (ar := ar)
                                      (by omega) (by framecalc using hmc1 :
                                        (FlintArenaAt arena arF ⋆ array64 tmp tmpWs2 ⋆
                                         MemDom ar.retired ⋆ (cell64 res cR ⋆
                                         cell64 (res + 8#64) (BitVec.ofNat 64 outN) ⋆
                                         cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆
                                         array64 cR wsC ⋆
                                         FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R))
                                        (storeMem mc i64 (res + 8#64) (BitVec.ofNat 64 outN)))
                                    rw [htmpLen2] at hrel
                                    obtain ⟨hstTop, hmc2⟩ := arena_release_frame (ar0 := ar)
                                      (arF := arF) (dDead := inRange tmp (8 * outN)) hwfF rfl rfl
                                      (by dsimp [arF, ArenaState.bump, ArenaState.clearRetired]
                                          omega) hArDom hrel
                                    have hsplit : wsC = wsC.take outN ++ wsC.drop outN :=
                                      (List.take_append_drop outN wsC).symm
                                    have hpack := fmpzPolyAtCap_withDom_pack (st := st) (p := res)
                                      (cPtr := cR) (P := zPolyInflate A n.toNat)
                                      (hs := wsC.take outN) (tail := wsC.drop outN)
                                      (alloc := alloc) (D := dRes)
                                      (m := storeMem (storeMem mc i64 (res + 8#64)
                                        (BitVec.ofNat 64 outN)) i64 (arena + 8#64)
                                        (BitVec.ofNat 64 ar.top))
                                      hinfNorm (by simp [hlenC, hinfLen]; omega)
                                      (by simp [hlenC]; omega) hltR
                                      (by rw [htkC]; exact hdenInf) hdRes
                                      (by rw [← hsplit, hinfLen]; framecalc using hmc2)
                                    refine ⟨hstLen, hstTop, ?_⟩
                                    dsimp only [Arg.val, lift2]
                                    exact (hQ 1#64 ar alloc dRes _ (Or.inr rfl) harWf
                                      (ArenaState.Extends.refl ar)
                                      (ArenaState.Conserves.refl ar dRes)
                                      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
                                      (by unfold FmpzPolyUnaryCapPost; framecalc using hpack)
                                · intro Jc hJc; wp_unfold
                                  exact hJc 0#64 m2 ⟨wsR, Nat.zero_le _, hlenR, by simp,
                                    by framecalc using hflatR⟩
                              · -- Steal `tmp` (`res->alloc < outN`)
                                have hltAlN : alloc < outN := by
                                  rw [← halNat, ← houtNat]; exact hltAl
                                obtain ⟨hst1, hst2, hst3, hpostS⟩ := inflate_steal_finish_m
                                  (ar := ar) (m2 := m2) hinfNorm hinfLen htmpLen2 hlenR hltR
                                  (by omega) hdenInf (by framecalc using hflatR :
                                    (FlintArenaAt arena (ar.clearRetired.bump (8 * outN)) ⋆
                                     array64 tmp tmpWs2 ⋆ MemDom ar.retired ⋆ cell64 res cR ⋆
                                     cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆
                                     cell64 (res + 16#64) (BitVec.ofNat 64 alloc) ⋆
                                     array64 cR wsR ⋆
                                     FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R) m2)
                                let ar' := (ar.bump (8 * outN)).retire (inRange cR (8 * alloc))
                                let dNew : BitVec 64 → Prop :=
                                  fun k => inRange res 24 k ∨ inRange tmp (8 * outN) k
                                exact ⟨hst1, hst2, hst3,
                                  (hQ 1#64 ar' outN dNew _ (Or.inr rfl)
                                    (ArenaState.Wf.retire
                                      (ArenaState.Wf.bump harWf halLe (by omega)))
                                    (ArenaState.Extends.trans (ArenaState.Extends.bump ar _)
                                      (ArenaState.Extends.retire _ _))
                                    (steal_conserves_single hdRes htmpEq)
                                    (fun h => by simp only [hAne, ↓reduceIte] at h; omega)).1
                                    rfl hpostS⟩
                          · intro J2 hJ2; wp_unfold
                            refine hJ2 0#64 ml ⟨tmpWs, htmpLen, Nat.zero_le _, ?_, hml⟩
                            intro k hk
                            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl,
                              Nat.not_lt_zero, and_false, ↓reduceIte]
                            rw [hallZ k (by omega)]; exact BigInt.Denotes.zero st
                      · intro J1 hJ1; wp_unfold
                        exact hJ1 0#64 m1 ⟨tmpInit, htmpInitLen, Nat.zero_le _,
                          fun _ h => absurd h (Nat.not_lt_zero _), by framecalc using hm1Arr⟩

theorem fmpz_poly_inflate_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpzPolyInflateSpec xs m Q X → Func.wp Γ fmpz_poly_inflate.body xs m Q X := by
  rintro ⟨arena, res, a, n, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, dRes, R, hwf, harWf, hn1, hm, hQ⟩
  obtain ⟨allocA, dA, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hm : (FmpzPolyUnaryPre st res a A alloc dRes ⋆ _) m)
  refine fmpz_poly_inflate_cap_wp Γ hSet hAlloc (arena, res, a, n, ()) m Q X
    ⟨st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hn1, by framecalc using hcap, ?_⟩
  dsimp only; intro rc ar' alloc' dRes' m' hrc har' hExt hCons hNoRe
  constructor
  · intro h1 hm'
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapPost at hm'; framecalc using hm' :
        (FmpzPolyUnaryCapRest st res a A allocA dA ⋆ _) m')
    exact (hQ rc ar' alloc' dRes' m' hrc har' hExt hCons hNoRe).1 h1
      (by unfold FmpzPolyUnaryPost; framecalc using h2)
  · intro h0 hm'
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapFail at hm'; framecalc using hm' :
        (FmpzPolyUnaryCapRest st res a A allocA dA ⋆ _) m')
    exact (hQ rc ar' alloc' dRes' m' hrc har' hExt hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2)

theorem fmpz_poly_inflate_full_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpzPolyInflateFullSpec xs m Q X → Func.wp Γ fmpz_poly_inflate.body xs m Q X :=
  Spec.impl_or (fmpz_poly_inflate_wp Γ hSet hAlloc) (fmpz_poly_inflate_cap_wp Γ hSet hAlloc)

end

end LeanQbe.T.Examples.Flint.Proofs
