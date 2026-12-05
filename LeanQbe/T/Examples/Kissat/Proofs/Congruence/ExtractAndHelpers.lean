/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array

/-!
# Helpers for `kissat_congruence_extract_and_clause` (`Proofs.Congruence.ExtractAndHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Pure bitvector/countP/mark/slice/gate-sequence helpers, `ArrSet` carve/merge lemmas, and loop
invariants for `kissat_congruence_extract_and_clause`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Pure BitVec, Index & `countP` Helpers -/

public theorem ae_bv64_shl1_nat_eq {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem ae_bv32_zext64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem ae_wvec_off {wvec : List (BitVec 32)} {l i : Nat}
    (hi : i = 2 * l) (hlt : i < wvec.length) :
    (BitVec.setWidth 64 (wvec[i]'hlt)).toNat = watchOff wvec l := by
  subst hi
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (wvec[2 * l]'hlt).isLt (by decide))]
  simp [watchOff, List.getElem?_eq_getElem hlt]

public theorem ae_wvec_add_toNat {wvec : List (BitVec 32)} {l i0 i1 : Nat}
    (h0 : i0 = 2 * l) (h1 : i1 = 2 * l + 1) (hlt0 : i0 < wvec.length) (hlt1 : i1 < wvec.length) :
    (wvec[i0]'hlt0).toNat + (wvec[i1]'hlt1).toNat = watchOff wvec l + watchSize wvec l := by
  subst h0 h1
  simp [watchOff, watchSize, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1]

public theorem ae_litNeg_invol (x : Nat) : litNeg (litNeg x) = x := by
  unfold litNeg; rw [Nat.xor_assoc, show 1 ^^^ 1 = 0 from rfl, Nat.xor_zero]

public theorem ae_not_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]; split <;> omega

private theorem ae_idx_get_eq {α : Type _} {l : List α} {i1 i2 : Nat}
    (h1 : i1 < l.length) (h2 : i2 < l.length) (hi : i1 = i2) : l[i1] = l[i2] := by
  subst hi; rfl

private theorem ae_list_getElem_congr {α : Type _} {l : List α} {i j : Nat}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] := by
  subst hij; rfl

public theorem ae_countP_inc {n i k : Nat} {f g : Nat → Bool}
    (hk : k < n) (hki : k ≠ i) (hf : f k = false) (hg : g k = true)
    (hother : ∀ j, j < n → j ≠ k → g j = f j) :
    (List.range n).countP (fun j => decide (j ≠ i) && g j) =
      (List.range n).countP (fun j => decide (j ≠ i) && f j) + 1 := by
  induction n with
  | zero => simp at hk
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_cons,
      List.countP_cons, List.countP_nil, List.countP_nil]
    by_cases hkm : k = m
    · subst hkm
      have heq : List.countP (fun j => decide (j ≠ i) && g j) (List.range k) =
          List.countP (fun j => decide (j ≠ i) && f j) (List.range k) := by
        apply List.countP_congr; intro j hj
        have hjk : j ≠ k := Nat.ne_of_lt (List.mem_range.mp hj)
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [hother j (Nat.lt_succ_of_lt (List.mem_range.mp hj)) hjk]
      rw [heq]; simp [hki, hf, hg]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      have ih' := ih hk' (fun j hj hjk => hother j (Nat.lt_succ_of_lt hj) hjk)
      have hmn := hother m (Nat.lt_succ_self m) (Ne.symm hkm)
      simp only [hmn]; rw [ih']; omega

public theorem ae_countP_le_excl (n i : Nat) (f : Nat → Bool) :
    (List.range n).countP (fun j => decide (j ≠ i) && f j) ≤ if i < n then n - 1 else n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hmi : m = i
    · subst hmi
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl m))] at ih
      have hc0 : (if (decide (m ≠ m) && f m) = true then 1 else 0) = 0 := by simp
      rw [hc0, Nat.add_zero]
      rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_self m) h), Nat.add_sub_cancel]
      exact ih
    · by_cases him : i < m
      · have hlt : i < m + 1 := Nat.lt_succ_of_lt him
        rw [ite_eq_left_iff.mpr (fun h => absurd him h)] at ih
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        have hc1 : (if (decide (m ≠ i) && f m) = true then 1 else 0) ≤ 1 := by
          split <;> omega
        omega
      · have hn : ¬ i < m + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h him)] at ih
        rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
        have hc1 : (if (decide (m ≠ i) && f m) = true then 1 else 0) ≤ 1 := by
          split <;> omega
        omega

public theorem ae_countP_full {n i : Nat} {f : Nat → Bool}
    (hi : i < n) (hcnt : (List.range n).countP (fun j => decide (j ≠ i) && f j) = n - 1) :
    ∀ k, k < n → k ≠ i → f k = true := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at hcnt
    have hle := ae_countP_le_excl m i f
    intro k hk hki
    by_cases hmi : m = i
    · subst hmi
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl m))] at hle
      have hc0 : (if (decide (m ≠ m) && f m) = true then 1 else 0) = 0 := by simp
      rw [hc0, Nat.add_zero] at hcnt
      have hkm : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki
      have hall : (List.range m).countP (fun j => decide (j ≠ m) && f j) =
          (List.range m).length := by simpa [List.length_range] using hcnt
      have hmem := (List.countP_eq_length.mp hall) k (List.mem_range.mpr hkm)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact hmem.2
    · have him : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (Ne.symm hmi)
      rw [ite_eq_left_iff.mpr (fun h => absurd him h)] at hle
      have hfm : f m = true := by
        cases hfv : f m
        · exfalso
          have hc0 : (if (decide (m ≠ i) && f m) = true then 1 else 0) = 0 := by simp [hfv]
          rw [hc0] at hcnt; omega
        · rfl
      have hc1 : (if (decide (m ≠ i) && f m) = true then 1 else 0) = 1 := by simp [hmi, hfm]
      have hsub : (List.range m).countP (fun j => decide (j ≠ i) && f j) = m - 1 := by
        rw [hc1] at hcnt; omega
      by_cases hkm : k = m
      · subst hkm; exact hfm
      · exact ih him hsub k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm) hki

/-! ## 2. Slice Step & `mword` Gate Encoding Helpers -/

public abbrev aeSliceOk (F_cur : List (List Nat)) (h : FullHdr) (alen : Nat)
    (ar wstk : List (BitVec 32)) (lhs : BitVec 32) (widx wend : BitVec 64) : Prop :=
  if h.dense_mode = 0#64 then
    WatchSliceOk F_cur h.cur_vars.toNat alen ar wstk lhs.toNat widx.toNat (wend.toNat - widx.toNat)
  else
    DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar wstk lhs.toNat widx.toNat
      (wend.toNat - widx.toNat)

public theorem ae_mode_slices {F_cur : List (List Nat)} {h : FullHdr} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} (hb : WatchHdrBounds h)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) :
    watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wcap.toNat ∧
      (if h.dense_mode = 0#64 then
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk l
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)
      else
        DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk l
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)) := by
  have hw_le := hb.wlen_le
  unfold ModeWatchesInv at hwt
  by_cases hdm : h.dense_mode = 0#64 <;> simp only [hdm, ↓reduceIte] at hwt ⊢
  · exact ⟨Nat.le_trans (hwt.layout.bounds l hl) hw_le, hwt.slices l hl⟩
  · exact ⟨Nat.le_trans (hwt.layout.bounds l hl) hw_le, hwt.slices l hl⟩

public theorem ae_watch_step {F_cur : List (List Nat)} {h : FullHdr} {alen : Nat}
    {ar wstk : List (BitVec 32)} {lhs : BitVec 32} {w_idx w_nx wend64 : BitVec 64}
    {d : Nat} (hd : 0 < d) (hw_eq : w_nx.toNat = w_idx.toNat + d)
    (hwn_le : w_nx.toNat ≤ wend64.toNat)
    (hns : if h.dense_mode = 0#64 then
        WatchSliceOk F_cur h.cur_vars.toNat alen ar wstk lhs.toNat
          (w_idx.toNat + d) (wend64.toNat - w_idx.toNat - d)
      else
        DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar wstk lhs.toNat
          (w_idx.toNat + d) (wend64.toNat - w_idx.toNat - d)) :
    w_idx.toNat < w_nx.toNat ∧ w_nx.toNat ≤ wend64.toNat ∧
      aeSliceOk F_cur h alen ar wstk lhs w_nx wend64 :=
  ⟨by omega, hwn_le, by
    simpa [aeSliceOk, hw_eq, show wend64.toNat - (w_idx.toNat + d) =
      wend64.toNat - w_idx.toNat - d by omega] using hns⟩

private theorem ae_congGateArity_of_ne3 {w : BitVec 32} (h : (w >>> 28) ≠ 3#32) :
    congGateArity w = (w &&& 0xFF#32).toNat := by simp [congGateArity, h]

private theorem ae_congGateArity_of_eq3 {w : BitVec 32} (h : (w >>> 28) = 3#32) :
    congGateArity w = (w &&& 0x03FFFFFF#32).toNat := by simp [congGateArity, h]

public theorem ae_mword_ok {usz : BitVec 32} (h3 : 3 ≤ usz.toNat)
    (hmax : usz.toNat - 1 ≤ congAndArityMax) :
    let rhs := usz - 1#32
    let mword := if rhs.ule 64#32 then rhs else (3#32 <<< 28) ||| rhs
    congGateArity mword = usz.toNat - 1 ∧
      ((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
       (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) := by
  intro rhs mword
  have h1 : rhs.toNat = usz.toNat - 1 := by dsimp only [rhs]; bv_omega
  have hbd : rhs.toNat ≤ 1000000 := by
    have : congAndArityMax = 1000000 := rfl
    omega
  by_cases h64 : rhs.ule 64#32 = true
  · have hle : rhs.toNat ≤ 64 := by simpa [BitVec.ule] using h64
    have hm : mword = rhs := by simp [mword, h64]
    have hs : rhs >>> 28 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
    have hand : rhs &&& 255#32 = rhs := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have har : congGateArity mword = usz.toNat - 1 := by
      rw [hm, ae_congGateArity_of_ne3 (by rw [hs]; decide), hand, h1]
    exact ⟨har, Or.inl ⟨by rw [hm, hs]; rfl, by omega, by omega⟩⟩
  · have hgt : 64 < rhs.toNat := by
      have hf : rhs.ule 64#32 = false := Bool.eq_false_iff.mpr h64
      simpa [BitVec.ule] using hf
    have hm : mword = (3#32 <<< 28) ||| rhs := by simp [mword, h64]
    have hlt28 : rhs.toNat < 2 ^ 28 := by omega
    have hbit_rhs : ∀ k, 28 ≤ k → rhs.getLsbD k = false := fun k hk =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt28 (Nat.pow_le_pow_right (by omega) hk))
    have hsh3 : ∀ x : Fin 4,
        (3#32 <<< 28 : BitVec 32).getLsbD (x.val + 28) = (3#32).getLsbD x.val := by
      decide
    have hsh0 : ∀ x : Fin 28, (3#32 <<< 28 : BitVec 32).getLsbD x.val = false := by decide
    have hs : mword >>> 28 = 3#32 := by
      rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro k hk32
      rw [BitVec.getLsbD_ushiftRight]
      by_cases hk4 : k < 4
      · rw [BitVec.getLsbD_or, hbit_rhs _ (by omega), Bool.or_false]
        have q := hsh3 ⟨k, hk4⟩; rwa [Nat.add_comm] at q
      · rw [BitVec.getLsbD_or, hbit_rhs _ (by omega), Bool.or_false]
        have hge : (3#32 <<< 28 : BitVec 32).getLsbD (28 + k) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hge]; symm
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (3#32).toNat < 2 ^ 4)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    have hlt26 : rhs.toNat < 2 ^ 26 := by omega
    have hbit_rhs26 : ∀ k, 26 ≤ k → rhs.getLsbD k = false := fun k hk =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt26 (Nat.pow_le_pow_right (by omega) hk))
    have hand : mword &&& 67108863#32 = rhs := by
      rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro k hk32
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      by_cases hk26 : k < 26
      · have hm1 : (67108863#32 : BitVec 32).getLsbD k = true := by
          change (2 ^ 26 - 1).testBit k = true
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk26
        rw [hsh0 ⟨k, by omega⟩, hm1, Bool.false_or, Bool.and_true]
      · have hm0 : (67108863#32 : BitVec 32).getLsbD k = false := by
          change (2 ^ 26 - 1).testBit k = false
          rw [Nat.testBit_two_pow_sub_one]; simp; omega
        rw [hbit_rhs26 _ (by omega), hm0, Bool.and_false]
    have har : congGateArity mword = usz.toNat - 1 := by
      rw [ae_congGateArity_of_eq3 hs, hand, h1]
    exact ⟨har, Or.inr ⟨by rw [hs]; rfl, by omega⟩⟩

public theorem ae_mword_no_flag {usz : BitVec 32} (h3 : 3 ≤ usz.toNat)
    (hmax : usz.toNat - 1 ≤ congAndArityMax) :
    let rhs := usz - 1#32
    let mword := if rhs.ule 64#32 then rhs else (3#32 <<< 28) ||| rhs
    (mword &&& 0x08000000#32) = 0#32 := by
  intro rhs mword
  rw [show congAndArityMax = 1000000 from rfl] at hmax
  have h1 : rhs.toNat = usz.toNat - 1 := by dsimp only [rhs]; bv_omega
  have hbit : rhs.getLsbD 27 = false := Nat.testBit_lt_two_pow (by omega : rhs.toNat < 2 ^ 27)
  have hk_m : ∀ k < 32, k ≠ 27 → (0x08000000#32 : BitVec 32).getLsbD k = false := by decide
  have hm : mword = rhs ∨ mword = (3#32 <<< 28) ||| rhs := by
    dsimp only [mword]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply BitVec.eq_of_getLsbD_eq; intro k hk32
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hk27 : k = 27
  · subst hk27
    have h27 : mword.getLsbD 27 = false := by
      rcases hm with hm' | hm' <;> rw [hm']
      · exact hbit
      · rw [BitVec.getLsbD_or, hbit, Bool.or_false]; decide
    rw [h27, Bool.false_and]
  · simp [hk_m k hk32 hk27]

public theorem ae_mword_le (u : BitVec 32) (h : (u - 1#32).toNat ≤ 64) :
    u - 1#32 = if (u - 1#32).ule 64#32 = true then u - 1#32 else 3#32 <<< 28 ||| u - 1#32 := by
  have hu : (u - 1#32).ule 64#32 = true := by simp [BitVec.ule]; bv_omega
  rw [hu]; rfl

public theorem ae_mword_gt (u : BitVec 32) (h : ¬ (u - 1#32).toNat ≤ 64) :
    3#32 <<< 28 ||| u - 1#32 =
      if (u - 1#32).ule 64#32 = true then u - 1#32 else 3#32 <<< 28 ||| u - 1#32 := by
  have hu : (u - 1#32).ule 64#32 = false := by simp [BitVec.ule]; bv_omega
  rw [hu]; rfl

/-! ## 3. Mark, Candidate, Survivor & Gate-Write Invariants & Lemmas -/

public abbrev aeMarkInv (mv : Nat) (ws2 : List (BitVec 32)) (usz : Nat)
    (lm : List (BitVec 8)) : Prop :=
  ∀ l, l < 2 * mv → lm[l]?.getD 0#8 ≠ 0#8 → ∃ k, k < usz ∧ l = litNeg (ws2[k]?.getD 0#32).toNat

public abbrev aeBit1Pre (mv : Nat) (ws2 : List (BitVec 32)) (m : Nat)
    (lm : List (BitVec 8)) : Prop :=
  (∀ j, j < m → lm[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
  (∀ l, l < 2 * mv → lm[l]?.getD 0#8 = 0#8 ∨ lm[l]?.getD 0#8 = 1#8)

public abbrev aeBit0Ok (mv : Nat) (ws2 : List (BitVec 32)) (usz : Nat)
    (lm : List (BitVec 8)) : Prop :=
  aeMarkInv mv ws2 usz lm ∧
  (∀ k, k < usz → (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
  (∀ l, l < 2 * mv → (lm[l]?.getD 0#8 &&& 4#8) = 0#8)

public abbrev aeCandsOk (ws2 cands : List (BitVec 32)) (usz ncand : Nat) : Prop :=
  ∀ q, q < ncand → ∃ idx, idx < usz ∧ cands[q]? = some (ws2[idx]?.getD 0#32)

public abbrev aeSurvOk (ws2 surv : List (BitVec 32)) (usz sn : Nat) : Prop :=
  ∀ r, r < sn → ∃ k, k < usz ∧ (surv[r]?.getD 0#32).toNat = litNeg (ws2[k]?.getD 0#32).toNat

@[expose] public def aeMarkGood (lm : List (BitVec 8)) (ws2 : List (BitVec 32))
    (k : Nat) : Bool :=
  (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) != 0#8

@[expose] public def aeSeenGood (lm : List (BitVec 8)) (ws2 : List (BitVec 32))
    (k : Nat) : Bool :=
  (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 4#8) != 0#8

public theorem ae_andGateDef {F_cur : List (List Nat)} {ws2 : List (BitVec 32)} {usz isel : Nat}
    (hisel : isel < usz)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (ws2[j]?.getD 0#32).toNat) (List.range usz))))
    (hm2 : ∀ k, k < usz → k ≠ isel →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [litNeg (ws2[isel]?.getD 0#32).toNat, litNeg (ws2[k]?.getD 0#32).toNat]))
    {rhs : List Nat}
    (hrhs_mem : ∀ x, x ∈ rhs ↔ ∃ k, k < usz ∧ k ≠ isel ∧ x = litNeg (ws2[k]?.getD 0#32).toNat) :
    AndGateDef (cnfOfClauses F_cur) (ws2[isel]?.getD 0#32).toNat rhs := by
  refine ⟨?_, ?_⟩
  · apply cg_entails_perm_clause _ hent
    intro lit hlit; rw [List.mem_map] at hlit
    rcases hlit with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
    by_cases hki : k = isel
    · subst hki; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨litNeg (ws2[k]?.getD 0#32).toNat, (hrhs_mem _).mpr ⟨k, hk, hki, rfl⟩,
          ae_litNeg_invol _⟩)
  · intro x hx; rcases (hrhs_mem x).mp hx with ⟨k, hk, hki, rfl⟩; exact hm2 k hk hki

public theorem ae_markInv_set {mv : Nat} {ws2 : List (BitVec 32)} {usz idx k : Nat}
    {lm : List (BitVec 8)} (hinv : aeMarkInv mv ws2 usz lm) (hk_usz : k < usz)
    (hidx : idx = litNeg (ws2[k]?.getD 0#32).toNat) (v : BitVec 8) :
    aeMarkInv mv ws2 usz (lm.set idx v) := by
  subst hidx; intro l hl hne
  by_cases hlk : l = litNeg (ws2[k]?.getD 0#32).toNat
  · exact ⟨k, hk_usz, hlk⟩
  · rw [List.getElem?_set_ne (Ne.symm hlk)] at hne; exact hinv l hl hne

public theorem ae_cleanup_clear {mv : Nat} {ws2 : List (BitVec 32)} {usz : Nat}
    {lm : List (BitVec 8)} (hinv : aeMarkInv mv ws2 usz lm)
    (hdone : ∀ k, k < usz → lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 = 0#8) :
    CongLitMarksClear mv lm := by
  intro l hl; by_cases h0 : lm[l]?.getD 0#8 = 0#8
  · exact h0
  · rcases hinv l hl h0 with ⟨k, hk, hlk⟩; subst hlk; exact absurd (hdone k hk) h0

public theorem ae_clear_step {mv : Nat} {ws2 : List (BitVec 32)} {usz k idx : Nat}
    {lm : List (BitVec 8)} (hk : k < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat ≠ (ws2[j2]?.getD 0#32).toNat)
    (hnot_eq : idx = litNeg (ws2[k]?.getD 0#32).toNat) (hnot_lt : idx < lm.length)
    (hclr_k : ∀ j, j < k → lm[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 = 0#8)
    (hinv_k : aeMarkInv mv ws2 usz lm) :
    (∀ j, j < k + 1 → (lm.set idx 0#8)[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
      aeMarkInv mv ws2 usz (lm.set idx 0#8) := by
  subst hnot_eq; refine ⟨fun j hj => ?_, fun l hl hne => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      rw [List.getElem?_eq_getElem (by simp [hnot_lt]), Option.getD_some, List.getElem_set_self]
    · have hne : litNeg (ws2[j]?.getD 0#32).toNat ≠ litNeg (ws2[k]?.getD 0#32).toNat := by
        intro heq; have := congrArg litNeg heq
        rw [ae_litNeg_invol, ae_litNeg_invol] at this
        exact hnd j (by omega) k hk hjk this
      rw [List.getElem?_set_ne (Ne.symm hne)]; exact hclr_k j (by omega)
  · by_cases hlk : l = litNeg (ws2[k]?.getD 0#32).toNat
    · subst hlk
      rw [List.getElem?_eq_getElem (by simp [hnot_lt]),
        Option.getD_some, List.getElem_set_self] at hne
      exact absurd rfl hne
    · rw [List.getElem?_set_ne (Ne.symm hlk)] at hne; exact hinv_k l hl hne

public theorem ae_phase1_mark {mv : Nat} {ws2 : List (BitVec 32)} {usz m idx : Nat}
    {lm : List (BitVec 8)} (_hlm : lm.length = 2 * mv) (hmk : aeMarkInv mv ws2 usz lm)
    (hpre : aeBit1Pre mv ws2 m lm) (hm : m < usz)
    (hidx : idx = litNeg (ws2[m]?.getD 0#32).toNat) (hidx_lt : idx < lm.length) :
    aeMarkInv mv ws2 usz (lm.set idx 1#8) ∧ aeBit1Pre mv ws2 (m + 1) (lm.set idx 1#8) := by
  refine ⟨ae_markInv_set hmk hm hidx 1#8, fun j hj => ?_, fun l hl => ?_⟩
  · by_cases hj_idx : litNeg (ws2[j]?.getD 0#32).toNat = idx
    · rw [hj_idx, List.getElem?_set_self hidx_lt, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hj_idx)]
      have hjm : j ≠ m := fun h => hj_idx (by subst h; exact hidx.symm)
      exact hpre.1 j (by omega)
  · by_cases hl_idx : l = idx
    · subst hl_idx; right; rw [List.getElem?_set_self hidx_lt, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hl_idx)]; exact hpre.2 l hl

public theorem ae_not_idx {mv : Nat} {ws2 : List (BitVec 32)} {usz cv : Nat}
    {lm : List (BitVec 8)} {k : BitVec 32}
    (hws2_lt : ∀ j, j < usz → (ws2[j]?.getD 0#32).toNat < 2 * cv) (hcv_le : cv ≤ mv)
    (hlml : lm.length = 2 * mv) (hk_nat : k.toNat < usz) (hk_ws2 : k.toNat < ws2.length) :
    let lit := ws2[k.toNat]'hk_ws2 ^^^ 1#32
    lit.toNat < 2 * cv ∧ (BitVec.setWidth 64 lit).toNat < lm.length ∧
      (BitVec.setWidth 64 lit).toNat = litNeg (ws2[k.toNat]?.getD 0#32).toNat := by
  intro lit
  have hc_lt : (ws2[k.toNat]'hk_ws2).toNat < 2 * cv := by
    have q := hws2_lt k.toNat hk_nat
    rwa [List.getElem?_eq_getElem hk_ws2, Option.getD_some] at q
  have h1 : lit.toNat < 2 * cv := ae_not_lt hc_lt
  refine ⟨h1, by rw [ae_bv32_zext64_toNat, hlml]; omega, ?_⟩
  rw [ae_bv32_zext64_toNat, cg_bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hk_ws2,
    Option.getD_some]

public theorem ae_cands_set {ws2 tmp : List (BitVec 32)} {usz ncand q : Nat} {v : BitVec 32}
    (hca : aeCandsOk ws2 tmp usz ncand) (hq : q < tmp.length)
    (hv : ∃ i, i < usz ∧ v = ws2[i]?.getD 0#32) :
    aeCandsOk ws2 (tmp.set q v) usz ncand := by
  intro r hr; by_cases hrq : r = q
  · subst hrq; rcases hv with ⟨i, hi, rfl⟩; exact ⟨i, hi, List.getElem?_set_self hq⟩
  · rw [List.getElem?_set_ne (Ne.symm hrq)]; exact hca r hr

public theorem ae_all_good_m2 {F_cur : List (List Nat)} {ws2 : List (BitVec 32)}
    {usz isel : Nat} (hisel : isel < usz)
    (good : List (BitVec 8) → List (BitVec 32) → Nat → Bool)
    {lmw : List (BitVec 8)} {lhs : BitVec 32}
    (hlhs : lhs.toNat = litNeg (ws2[isel]?.getD 0#32).toNat)
    (hcnt : usz - 1 = (List.range usz).countP (fun k => decide (k ≠ isel) && good lmw ws2 k))
    (hentw : ∀ k, k < usz → k ≠ isel → good lmw ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) :
    ∀ k, k < usz → k ≠ isel → (cnfOfClauses F_cur).EntailsClause
      (cnfClause [litNeg (ws2[isel]?.getD 0#32).toNat, litNeg (ws2[k]?.getD 0#32).toNat]) :=
  fun k hk hki => by
    rw [← hlhs]; exact hentw k hk hki (ae_countP_full hisel hcnt.symm k hk hki)

public theorem ae_scan_init_mask_ok {mv : Nat} {F_cur : List (List Nat)} {ws2 : List (BitVec 32)}
    {usz isel cv : Nat} (mask : BitVec 8)
    (good : List (BitVec 8) → List (BitVec 32) → Nat → Bool)
    (hgood : ∀ lm k, good lm ws2 k =
      ((lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& mask) != 0#8))
    (hws2_lt : ∀ k, k < usz → (ws2[k]?.getD 0#32).toNat < 2 * cv) (hle : cv ≤ mv)
    {lm2 : List (BitVec 8)} (hb : ∀ l, l < 2 * mv → (lm2[l]?.getD 0#8 &&& mask) = 0#8)
    (lhs : BitVec 32) :
    ((0#32 : BitVec 32).toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && good lm2 ws2 k)) ∧
    (∀ k, k < usz → k ≠ isel → good lm2 ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) := by
  have hcl : ∀ k, k < usz → good lm2 ws2 k = false := fun k hk => by
    have hlt : litNeg (ws2[k]?.getD 0#32).toNat < 2 * mv :=
      Nat.lt_of_lt_of_le (by rw [← cg_bv32_xor1_eq_litNeg]; exact ae_not_lt (hws2_lt k hk))
        (by omega)
    rw [hgood, hb _ hlt]; decide
  refine ⟨?_, fun k hk _ hg => by simp [hcl k hk] at hg⟩
  symm; change (List.range usz).countP _ = 0
  rw [List.countP_eq_zero]; intro k hk; simp [hcl k (List.mem_range.mp hk)]

public theorem ae_scan0_init_all {mv : Nat} {F_cur : List (List Nat)} {ws2 : List (BitVec 32)}
    {usz isel cv : Nat} (hws2_lt : ∀ k, k < usz → (ws2[k]?.getD 0#32).toNat < 2 * cv)
    (hle : cv ≤ mv) {lm2 : List (BitVec 8)}
    (hb1 : ∀ k, k < usz → lm2[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmk : aeMarkInv mv ws2 usz lm2) (lhs : BitVec 32) :
    ((0#32 : BitVec 32).toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && aeMarkGood lm2 ws2 k)) ∧
    (∀ k, k < usz → k ≠ isel → aeMarkGood lm2 ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) :=
  ae_scan_init_mask_ok 2#8 aeMarkGood (fun _ _ => rfl) hws2_lt hle
    (fun l hl => by
      by_cases h0 : lm2[l]?.getD 0#8 = 0#8
      · rw [h0]; decide
      · rcases hmk l hl h0 with ⟨k, hk, rfl⟩; rw [hb1 k hk]; decide) lhs

private theorem ae_bit1_of_mask3 : ∀ x : BitVec 8, x &&& 3#8 = 1#8 →
    (x &&& 2#8 != 0#8) = false ∧ ((x ||| 2#8) &&& 2#8 != 0#8) = true := by
  decide

private theorem ae_bit5_of_eq1 : ∀ x : BitVec 8, BitVec.setWidth 32 x &&& 5#32 = 1#32 →
    (x &&& 4#8 != 0#8) = false ∧ ((x ||| 4#8) &&& 4#8 != 0#8) = true ∧
    ((x ||| 4#8) &&& 1#8) = x &&& 1#8 := by decide

private theorem ae_bit3_mask : ∀ x : BitVec 8,
    ((x &&& 3#8) &&& 1#8) = (x &&& 1#8) ∧ ((x &&& 3#8) &&& 4#8) = 0#8 := by decide

public theorem ae_scan_step {mv : Nat} {F_cur : List (List Nat)} {ws2 : List (BitVec 32)}
    {usz isel : Nat} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat ≠ (ws2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (_hlmw : lmw.length = 2 * mv) (hinvw : aeMarkInv mv ws2 usz lmw)
    {mcnt : BitVec 32}
    (hcntw : mcnt.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && aeMarkGood lmw ws2 k))
    {lhs other : BitVec 32} (hlhs_eq : lhs = (ws2[isel]?.getD 0#32) ^^^ 1#32)
    (hot_lt : other.toNat < 2 * mv) (hot_ne : other ≠ lhs) (hot_lm : other.toNat < lmw.length)
    (hmk3 : lmw[other.toNat]'hot_lm &&& 3#8 = 1#8)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → aeMarkGood lmw ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) :
    let new_v := lmw[other.toNat]'hot_lm ||| 2#8
    let lmw' := lmw.set other.toNat new_v
    aeMarkInv mv ws2 usz lmw' ∧
    (mcnt.toNat + 1 = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && aeMarkGood lmw' ws2 k)) ∧
    (∀ k, k < usz → k ≠ isel → aeMarkGood lmw' ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) := by
  intro new_v lmw'
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_lm, Option.getD_some] at h0
    rw [h0] at hmk3; simp at hmk3
  rcases hinvw other.toNat hot_lt hmk_nz with ⟨kw, hkw_lt, hkw_eq⟩
  have hkw_ne : kw ≠ isel := by
    intro heq; subst heq; apply hot_ne; apply BitVec.eq_of_toNat_eq
    rw [hkw_eq, hlhs_eq, cg_bv32_xor1_eq_litNeg]
  have hgood_f : aeMarkGood lmw ws2 kw = false := by
    dsimp only [aeMarkGood]; rw [← hkw_eq, List.getElem?_eq_getElem hot_lm, Option.getD_some]
    exact (ae_bit1_of_mask3 _ hmk3).1
  have hinc := ae_countP_inc (n := usz) (i := isel) (k := kw) (g := aeMarkGood lmw' ws2)
    hkw_lt hkw_ne hgood_f ?_ (fun j hj hjk => ?_)
  · refine ⟨ae_markInv_set hinvw hkw_lt hkw_eq new_v, by rw [hcntw, hinc], fun k hk hki hg => ?_⟩
    by_cases hkk : k = kw
    · subst hkk; rw [← hkw_eq]; exact hent_bin
    · apply hentw k hk hki
      have hne2 : litNeg (ws2[k]?.getD 0#32).toNat ≠ other.toNat := by
        rw [hkw_eq]; intro heq; have := congrArg litNeg heq
        rw [ae_litNeg_invol, ae_litNeg_invol] at this; exact hnd k hk kw hkw_lt hkk this
      dsimp only [aeMarkGood, lmw'] at hg ⊢; rw [List.getElem?_set_ne hne2.symm] at hg; exact hg
  · dsimp only [aeMarkGood, lmw']
    rw [← hkw_eq, List.getElem?_eq_getElem (by simp [hot_lm]), Option.getD_some,
      List.getElem_set_self]
    exact (ae_bit1_of_mask3 _ hmk3).2
  · dsimp only [aeMarkGood, lmw']
    have hne2 : litNeg (ws2[j]?.getD 0#32).toNat ≠ other.toNat := by
      rw [hkw_eq]; intro heq; have := congrArg litNeg heq
      rw [ae_litNeg_invol, ae_litNeg_invol] at this; exact hnd j hj kw hkw_lt hjk this
    rw [List.getElem?_set_ne hne2.symm]

public theorem ae_surv_step {mv : Nat} {ws2 mclr : List (BitVec 32)} {usz sn sw sr : Nat}
    (hsr : sr < sn) (hsw : sw ≤ sr) (hsn_bd : sn ≤ mv) (hmclrl : mclr.length = mv)
    (hsurv : aeSurvOk ws2 mclr usz sw)
    (htail : ∀ r, sr ≤ r → r < sn → ∃ k, k < usz ∧
      (mclr[r]?.getD 0#32).toNat = litNeg (ws2[k]?.getD 0#32).toNat) :
    let sl := mclr[sr]'(by omega)
    (∃ k, k < usz ∧ sl.toNat = litNeg (ws2[k]?.getD 0#32).toNat) ∧
    (∀ r, sr + 1 ≤ r → r < sn → ∃ k, k < usz ∧
      ((mclr.set sw sl)[r]?.getD 0#32).toNat = litNeg (ws2[k]?.getD 0#32).toNat) ∧
    aeSurvOk ws2 (mclr.set sw sl) usz (sw + 1) := by
  have hsl_len : sr < mclr.length := by omega
  have hsl_ok := htail sr (Nat.le_refl _) hsr
  rw [List.getElem?_eq_getElem hsl_len, Option.getD_some] at hsl_ok
  refine ⟨hsl_ok, fun r hr1 hr2 => ?_, fun r hr => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact htail r (by omega) hr2
  · by_cases hrs : r = sw
    · subst hrs; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hsl_ok
    · rw [List.getElem?_set_ne (Ne.symm hrs)]; exact hsurv r (by omega)

public theorem ae_surv_else_ok {mv : Nat} {ws2 : List (BitVec 32)} {usz seen_n : Nat}
    {lm : List (BitVec 8)} (_hlm : lm.length = 2 * mv) (hmk : aeMarkInv mv ws2 usz lm)
    (hb0 : ∀ k, k < usz → (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8)
    {wsort : List (BitVec 32)}
    (hb4 : ∀ l, l < 2 * mv → (lm[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l)
    {sl : BitVec 32} (hsl : ∃ k, k < usz ∧ sl.toNat = litNeg (ws2[k]?.getD 0#32).toNat)
    (hsl_lm : sl.toNat < lm.length) (_hnot4 : (lm[sl.toNat]'hsl_lm &&& 4#8) = 0#8) :
    aeMarkInv mv ws2 usz (lm.set sl.toNat 1#8) ∧
    (∀ k, k < usz → ((lm.set sl.toNat 1#8)[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&&
      1#8) = 1#8) ∧
    (∀ l, l < 2 * mv → ((lm.set sl.toNat 1#8)[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l) := by
  rcases hsl with ⟨k0, hk0, hsk⟩
  refine ⟨ae_markInv_set hmk hk0 hsk 1#8, fun k hk => ?_, fun l hl hne => ?_⟩
  · by_cases hke : litNeg (ws2[k]?.getD 0#32).toNat = sl.toNat
    · rw [hke, List.getElem?_set_self hsl_lm, Option.getD_some]; decide
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hb0 k hk
  · by_cases hle : l = sl.toNat
    · subst hle; rw [List.getElem?_set_self hsl_lm, Option.getD_some] at hne; exact absurd rfl hne
    · rw [List.getElem?_set_ne (Ne.symm hle)] at hne; exact hb4 l hl hne

public theorem ae_seen_clr_step {mv : Nat} {ws2 wsort : List (BitVec 32)} {usz sr seen_n : Nat}
    {lm : List (BitVec 8)} (_hlm : lm.length = 2 * mv) (hmk : aeMarkInv mv ws2 usz lm)
    (hb0 : ∀ k, k < usz → (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8)
    (hb4 : ∀ l, l < 2 * mv → (lm[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sr ≤ r ∧ r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l)
    {sl : BitVec 32} (hsl : ∃ k, k < usz ∧ sl.toNat = litNeg (ws2[k]?.getD 0#32).toNat)
    (hsl_lm : sl.toNat < lm.length) (hsl_ws : (wsort[sr]?.getD 0#32).toNat = sl.toNat) :
    let lm' := lm.set sl.toNat (lm[sl.toNat]'hsl_lm &&& 3#8)
    aeMarkInv mv ws2 usz lm' ∧
    (∀ k, k < usz → (lm'[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
    (∀ l, l < 2 * mv → (lm'[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sr + 1 ≤ r ∧ r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l) := by
  rcases hsl with ⟨k0, hk0, hsk⟩
  refine ⟨ae_markInv_set hmk hk0 hsk _, fun k hk => ?_, fun l hl hne => ?_⟩
  · by_cases hke : litNeg (ws2[k]?.getD 0#32).toNat = sl.toNat
    · rw [hke, List.getElem?_set_self hsl_lm, Option.getD_some, (ae_bit3_mask _).1]
      have := hb0 k hk
      rw [hke, List.getElem?_eq_getElem hsl_lm, Option.getD_some] at this; exact this
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hb0 k hk
  · by_cases hle : l = sl.toNat
    · subst hle; rw [List.getElem?_set_self hsl_lm, Option.getD_some, (ae_bit3_mask _).2] at hne
      exact absurd rfl hne
    · rw [List.getElem?_set_ne (Ne.symm hle)] at hne
      rcases hb4 l hl hne with ⟨r, hr1, hr2, hgr⟩
      have hne_r : r ≠ sr := fun heq => hle (by rw [← hgr, heq, hsl_ws])
      exact ⟨r, by omega, hr2, hgr⟩

public theorem ae_gateLoop_write_step {scr_cap : Nat} {ws2 : List (BitVec 32)}
    {usz isel g_cap_n : Nat} {g_cur : BitVec 64} {csel mword oi k5 : BitVec 32}
    {scr2 scrk : List (BitVec 32)} (hk5_lt : k5.toNat < usz) (hisel_lt : isel < usz)
    (husz_bd : usz ≤ 2 ^ 31) (hne_nat : k5.toNat ≠ isel)
    (hoi : oi.toNat = if k5.toNat ≤ isel then k5.toNat else k5.toNat - 1)
    (hscrk : scrk.length = scr_cap) (hg_room : g_cur.toNat + 2 + (usz - 1) ≤ g_cap_n)
    (hg_cap : g_cap_n ≤ scr_cap) (hk5_ws2 : k5.toNat < ws2.length)
    (hpk : ∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?)
    (hgk0 : scrk[g_cur.toNat]? = some csel) (hgk1 : scrk[g_cur.toNat + 1]? = some mword)
    (hk_has : ∀ j, j < k5.toNat → j ≠ isel → litNeg (ws2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk)))
    (hk_mem : ∀ t, t < oi.toNat → ∃ j, j < k5.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (ws2[j]?.getD 0#32 ^^^ 1#32))
    (hpre_hi : ∀ idx, g_cap_n ≤ idx → scrk[idx]? = scr2[idx]?) :
    let wlit := ws2[k5.toNat]'hk5_ws2 ^^^ 1#32
    let scrk' := scrk.set (g_cur.toNat + 2 + oi.toNat) wlit
    (oi + 1#32).toNat = (if k5.toNat + 1 ≤ isel then k5.toNat + 1 else k5.toNat) ∧
    scrk'.length = scr_cap ∧
    (∀ idx, idx < g_cur.toNat → scrk'[idx]? = scr2[idx]?) ∧
    (∀ idx, g_cap_n ≤ idx → scrk'[idx]? = scr2[idx]?) ∧
    scrk'[g_cur.toNat]? = some csel ∧ scrk'[g_cur.toNat + 1]? = some mword ∧
    (∀ j, j < k5.toNat + 1 → j ≠ isel → litNeg (ws2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk'))) ∧
    (∀ t, t < (oi + 1#32).toNat → ∃ j, j < k5.toNat + 1 ∧ j ≠ isel ∧
      scrk'[g_cur.toNat + 2 + t]? = some (ws2[j]?.getD 0#32 ^^^ 1#32)) := by
  intro wlit scrk'
  have hoi_lt : oi.toNat < usz - 1 := by rw [hoi]; split <;> omega
  have hoi1 : (oi + 1#32).toNat = oi.toNat + 1 := by bv_omega
  refine ⟨by rw [hoi1, hoi]; split <;> split <;> omega, by simp [scrk', hscrk],
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hpk idx hi,
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hpre_hi idx hi,
    by rw [List.getElem?_set_ne (by omega)]; exact hgk0,
    by rw [List.getElem?_set_ne (by omega)]; exact hgk1,
    fun j hj1 hj2 => ?_, fun t ht => ?_⟩
  · have hsub : ∀ z ∈ List.map BitVec.toNat (List.take oi.toNat
        (List.drop (g_cur.toNat + 2) scrk)), z ∈ List.map
        BitVec.toNat (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk')) := by
      intro z hz; rw [List.mem_map] at hz ⊢; rcases hz with ⟨v, hv, rfl⟩; refine ⟨v, ?_, rfl⟩
      rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
      simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop] at ht ⊢
      have ht_oi : t < oi.toNat := by omega
      have htake : t <
          (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk')).length := by
        simp [scrk', hscrk, hoi1]; omega
      have hget : (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk'))[t]'htake =
          scrk[g_cur.toNat + 2 + t] := by
        simp only [List.getElem_take, List.getElem_drop, scrk']; rw [List.getElem_set_ne (by omega)]
      rw [← hget]; exact List.getElem_mem _
    by_cases hjk : j = k5.toNat
    · subst hjk
      have htake : oi.toNat <
          (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk')).length := by
        simp [scrk', hscrk, hoi1]; omega
      have hget : (List.take (oi + 1#32).toNat
          (List.drop (g_cur.toNat + 2) scrk'))[oi.toNat]'htake = wlit := by
        simp only [List.getElem_take, List.getElem_drop, scrk']; rw [List.getElem_set_self]
      rw [List.mem_map]; refine ⟨wlit, by rw [← hget]; exact List.getElem_mem _, ?_⟩
      dsimp only [wlit]
      rw [cg_bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hk5_ws2, Option.getD_some]
    · exact hsub _ (hk_has j (by omega) hj2)
  · by_cases hto : t = oi.toNat
    · subst hto; refine ⟨k5.toNat, by omega, hne_nat, ?_⟩
      simp only [scrk']
      rw [List.getElem?_eq_getElem (by simp [hscrk]; omega), List.getElem_set_self]
      dsimp only [wlit]; rw [List.getElem?_eq_getElem hk5_ws2, Option.getD_some]
    · have hto' : t < oi.toNat := by omega
      rcases hk_mem t hto' with ⟨j, hj1, hj2, hsq⟩
      refine ⟨j, by omega, hj2, ?_⟩
      rw [← hsq]; dsimp only [scrk']; exact List.getElem?_set_ne (by omega)

private theorem ae_congGateAt_frame {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr scr' : List (BitVec 32)} (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (h : CongGateAt maxA F_cur cv scr g_len g) : CongGateAt maxA F_cur cv scr' g_len g := by
  obtain ⟨lhs, mword, eff_a, h0, h1, hlhs, hbd, hst, hcv, ha, heff, hfl, hsent, hrhs, hsem⟩ := h
  have ha_le_s : congGateArity mword ≤ congGateStride mword := hst
  have hdt : (scr'.drop (g + 2)).take eff_a = (scr.drop (g + 2)).take eff_a := by
    have hle1 : g + 2 + eff_a ≤ scr.length := by
      have h1l : g + 1 < scr.length := (List.getElem?_eq_some_iff.mp h1).1
      rcases Nat.eq_zero_or_pos eff_a with hz | hp
      · omega
      · obtain ⟨_, hr, _⟩ := hrhs (eff_a - 1) (by omega)
        have hrl := (List.getElem?_eq_some_iff.mp hr).1; omega
    have hle2 : g + 2 + eff_a ≤ scr'.length := by
      have h1' := (hpref (g + 1) (by omega)).trans h1
      have h1l : g + 1 < scr'.length := (List.getElem?_eq_some_iff.mp h1').1
      rcases Nat.eq_zero_or_pos eff_a with hz | hp
      · omega
      · obtain ⟨_, hr, _⟩ := hrhs (eff_a - 1) (by omega)
        have hr' := (hpref (g + 2 + (eff_a - 1)) (by omega)).trans hr
        have hrl := (List.getElem?_eq_some_iff.mp hr').1; omega
    refine List.ext_getElem
      (by simp only [List.length_take, List.length_drop]; omega) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    have hk_lt : k < eff_a := by simp only [List.length_take, List.length_drop] at hk1; omega
    have heq := hpref (g + 2 + k) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
    exact Option.some.inj heq
  refine ⟨lhs, mword, eff_a, (hpref g (by omega)).trans h0, (hpref (g + 1) (by omega)).trans h1,
    hlhs, hbd, hst, hcv, ha, heff, hfl,
    fun hlt => (hpref (g + 2 + eff_a) (by omega)).trans (hsent hlt),
    fun k hk => ?_, fun hng => ?_⟩
  · obtain ⟨r, hr, hne, hlt⟩ := hrhs k hk
    exact ⟨r, (hpref (g + 2 + k) (by omega)).trans hr, hne, hlt⟩
  · obtain ⟨h2eff, hsem0⟩ := hsem hng
    refine ⟨h2eff, ?_⟩
    rcases hsem0 with ⟨ht, hand⟩ | ⟨ht, h2, h4, hxor⟩ | ⟨ht, h3, he3, hite⟩
    · exact Or.inl ⟨ht, by rwa [hdt]⟩
    · exact Or.inr (Or.inl ⟨ht, h2, h4, by rwa [hdt]⟩)
    · refine Or.inr (Or.inr ⟨ht, h3, he3, ?_⟩)
      have har3 : congGateArity mword = 3 := h3
      have hst3 : 3 ≤ congGateStride mword := har3 ▸ ha_le_s
      rw [hpref (g + 2) (by omega), hpref (g + 3) (by omega), hpref (g + 4) (by omega)]
      exact hite

private theorem ae_congGateAt_ext_len {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g_len' g : Nat} {scr : List (BitVec 32)} (hle : g_len ≤ g_len')
    (h : CongGateAt maxA F_cur cv scr g_len g) : CongGateAt maxA F_cur cv scr g_len' g := by
  obtain ⟨lhs, mword, eff_a, h0, h1, hlhs, hbd, hst, hcv, ha, heff, hfl, hsent, hrhs, hsem⟩ := h
  exact ⟨lhs, mword, eff_a, h0, h1, hlhs, Nat.le_trans hbd hle, hst, hcv, ha, heff, hfl, hsent,
    hrhs, hsem⟩

public theorem ae_congGateSeqOk_append_gate {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g_len' g : Nat} {scr scr' : List (BitVec 32)}
    (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len g)
    (htail : CongGateSeqOk maxA F_cur cv scr' g_len' g_len) (hle : g_len ≤ g_len') :
    CongGateSeqOk maxA F_cur cv scr' g_len' g := by
  induction hseq with
  | done => exact htail
  | @step g0 hg _ ih =>
    have hg' := ae_congGateAt_ext_len hle (ae_congGateAt_frame hpref hg)
    obtain ⟨_, _, _, _, _, _, hbd, _⟩ := hg
    have hm_eq : scr'[g0 + 1]?.getD 0#32 = scr[g0 + 1]?.getD 0#32 := by
      rw [hpref (g0 + 1) (by omega)]
    exact .step hg' (by rw [hm_eq]; exact ih)

public theorem ae_gateLoop_done {maxA scr_cap cv : Nat} {F_cur : List (List Nat)}
    {ws2 scr_init scr2 scrk : List (BitVec 32)} {usz k5 oi : BitVec 32} {isel : Nat}
    {g_len g_cur g_cap : BitVec 64} {mword : BitVec 32} (hisel_lt : isel < usz.toNat)
    (husz_maxA : usz.toNat - 1 ≤ maxA) (husz_cv : usz.toNat ≤ cv)
    (hcv_bd : 2 * cv < 0xFFFFFFFF)
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ scr_cap) (hscrk : scrk.length = scr_cap)
    (hws2_lt : ∀ j, j < usz.toNat → (ws2[j]?.getD 0#32).toNat < 2 * cv)
    (hisel_ws2 : isel < ws2.length)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause (List.map
      (fun j => (ws2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hall_m2 : ∀ k, k < usz.toNat → k ≠ isel → (cnfOfClauses F_cur).EntailsClause
      (cnfClause [litNeg (ws2[isel]?.getD 0#32).toNat, litNeg (ws2[k]?.getD 0#32).toNat]))
    (hmok1 : congGateArity mword = usz.toNat - 1)
    (hmok2 : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (hno_flag : (mword &&& 0x08000000#32) = 0#32)
    (hpre2 : ∀ idx, idx < g_len.toNat → scr2[idx]? = scr_init[idx]?)
    (hhi2 : ∀ idx, g_cap.toNat ≤ idx → scr2[idx]? = scr_init[idx]?)
    (hseq2 : CongGateSeqOk maxA F_cur cv scr2 g_cur.toNat 0)
    (hpk : ∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?)
    (hhi_k : ∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr2[idx]?)
    (hgk0 : scrk[g_cur.toNat]? = some (ws2[isel]'hisel_ws2))
    (hgk1 : scrk[g_cur.toNat + 1]? = some mword) (hk5_eq : k5.toNat = usz.toNat)
    (hoi : oi.toNat = if k5.toNat ≤ isel then k5.toNat else k5.toNat - 1)
    (hk_has : ∀ j, j < k5.toNat → j ≠ isel → litNeg (ws2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk)))
    (hk_mem : ∀ t, t < oi.toNat → ∃ j, j < k5.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (ws2[j]?.getD 0#32 ^^^ 1#32)) :
    let g_nx := g_cur + 2#64 + BitVec.setWidth 64 (usz - 1#32)
    g_len.toNat ≤ g_nx.toNat ∧ g_nx.toNat ≤ g_cap.toNat ∧
      (∀ idx, idx < g_len.toNat → scrk[idx]? = scr_init[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr_init[idx]?) ∧
      CongGateSeqOk maxA F_cur cv scrk g_nx.toNat 0 := by
  intro g_nx
  have hoi_eq : oi.toNat = usz.toNat - 1 := by
    rw [hoi, hk5_eq, ite_eq_right_iff.mpr (fun h => by omega)]
  rw [hk5_eq, hoi_eq] at hk_has hk_mem
  have hpre_all : ∀ idx, idx < g_len.toNat → scrk[idx]? = scr_init[idx]? :=
    fun idx hi => (hpk idx (Nat.lt_of_lt_of_le hi hg_c1)).trans (hpre2 idx hi)
  have hhi_all : ∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr_init[idx]? :=
    fun idx hi => (hhi_k idx hi).trans (hhi2 idx hi)
  have hdrop : List.take (usz.toNat - 1) (List.drop (g_cur.toNat + 2) scrk) =
      List.map (fun t => scrk[g_cur.toNat + 2 + t]?.getD 0#32) (List.range (usz.toNat - 1)) := by
    apply List.ext_getElem; simp; omega
    intro t ht1 _; have htu : t < usz.toNat - 1 := by simp at ht1; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hrhs_lt : ∀ t, t < usz.toNat - 1 → (scrk[g_cur.toNat + 2 + t]?.getD 0#32).toNat < 2 * cv :=
    fun t ht => by
      rcases hk_mem t ht with ⟨j, hj, _, hsq⟩
      rw [hsq, Option.getD_some]; exact ae_not_lt (hws2_lt j hj)
  have hiff : ∀ x, x ∈ List.map BitVec.toNat
      (List.take (usz.toNat - 1) (List.drop (g_cur.toNat + 2) scrk)) ↔
      ∃ k, k < usz.toNat ∧ k ≠ isel ∧ x = litNeg (ws2[k]?.getD 0#32).toNat := by
    intro x; constructor
    · intro hx; rw [hdrop, List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
      rw [List.mem_map] at hv; rcases hv with ⟨t, ht, rfl⟩
      rcases hk_mem t (List.mem_range.mp ht) with ⟨j, hj, hji, hsq⟩
      exact ⟨j, hj, hji, by rw [hsq, Option.getD_some, cg_bv32_xor1_eq_litNeg]⟩
    · rintro ⟨j, hj, hji, rfl⟩; exact hk_has j hj hji
  have hdp_eq := ae_andGateDef hisel_lt hent hall_m2 hiff
  have hstride : congGateStride mword = usz.toNat - 1 := by simp [congGateStride, hno_flag, hmok1]
  have hgk0' : scrk[g_cur.toNat]? = some (ws2[isel]?.getD 0#32) := by
    rw [List.getElem?_eq_getElem hisel_ws2, Option.getD_some]; exact hgk0
  have h2eff : 2 ≤ usz.toNat - 1 := by rcases hmok2 with ⟨_, h2, _⟩ | ⟨_, h65⟩ <;> omega
  have hat : CongGateAt maxA F_cur cv scrk (g_cur.toNat + 2 + (usz.toNat - 1)) g_cur.toNat :=
    ⟨ws2[isel]?.getD 0#32, mword, usz.toNat - 1, hgk0', hgk1, hws2_lt isel hisel_lt,
      ⟨by rw [hstride]; omega, by rw [hstride, hmok1]; omega, by omega, by omega,
       by omega, fun hnz => absurd hno_flag hnz, fun hlt => absurd hlt (by omega),
       fun k hk => by
         have hgk : g_cur.toNat + 2 + k < scrk.length := by omega
         have q := hrhs_lt k hk
         have hne : scrk[g_cur.toNat + 2 + k] ≠ 0xFFFFFFFF#32 := fun heq => by
           rw [List.getElem?_eq_getElem hgk, Option.getD_some, heq] at q
           simp at q; omega
         refine ⟨scrk[g_cur.toNat + 2 + k], List.getElem?_eq_getElem hgk, hne, ?_⟩
         rwa [List.getElem?_eq_getElem hgk, Option.getD_some] at q,
       fun _ => ⟨h2eff, Or.inl ⟨hmok2, by simpa [hmok1] using hdp_eq⟩⟩⟩⟩
  have hseq_nx : CongGateSeqOk maxA F_cur cv scrk (g_cur.toNat + 2 + (usz.toNat - 1)) 0 := by
    refine ae_congGateSeqOk_append_gate hpk hseq2 ?_ (by omega)
    refine CongGateSeqOk.step hat ?_
    rw [hgk1, Option.getD_some, hstride]; exact CongGateSeqOk.done
  have hg_fin : g_nx.toNat = g_cur.toNat + 2 + (usz.toNat - 1) := by dsimp only [g_nx]; bv_omega
  exact ⟨by omega, by omega, hpre_all, hhi_all, hg_fin ▸ hseq_nx⟩

/-! ## 4. Memory Carve/Merge & Loop Invariant Abbreviations (`ArrSet` Native) -/

@[expose] public def aeSortTags : List ArrayFieldTag := [.tmp_lits, .min_clr]
@[expose] public def aeEmitTags : List ArrayFieldTag := [.work_stk2, .scratch_buf]
@[expose] public def aeClrTags : List ArrayFieldTag := [.work_stk2, .lit_mark]
@[expose] public def aeMutTags : List ArrayFieldTag :=
  [.tmp_lits, .lit_mark, .min_clr, .wsort, .scratch_buf]

@[expose] public def ae_mem (h : FullHdr) (vs : ArrVals) (tmp mclr wsort scr : List (BitVec 32))
    (lm : List (BitVec 8)) : Mem 64 → Prop :=
  ArrSet h congExtractAndArrs
    (((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set .wsort wsort).set
      .scratch_buf scr)

@[expose] public def ae_sort_mem (h : FullHdr) (vs : ArrVals) (tmp mclr : List (BitVec 32))
    (lm : List (BitVec 8)) (wsort scr : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.min_clr mclr ⋆
    ArrSet h (congExtractAndArrs.filter (· ∉ aeSortTags))
      (((vs.set .lit_mark lm).set .wsort wsort).set .scratch_buf scr)

@[expose] public def ae_emit_mem (h : FullHdr) (vs : ArrVals) (tmp : List (BitVec 32))
    (lm : List (BitVec 8)) (mclr wsort scr : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.scratch_buf scr ⋆
    ArrSet h (congExtractAndArrs.filter (· ∉ aeEmitTags))
      ((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set .wsort wsort)

@[expose] public def ae_clr_mem (h : FullHdr) (vs : ArrVals) (tmp mclr wsort scr : List (BitVec 32))
    (lm : List (BitVec 8)) : Mem 64 → Prop :=
  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i8) h.lit_mark lm ⋆
    ArrSet h (congExtractAndArrs.filter (· ∉ aeClrTags))
      ((((vs.set .tmp_lits tmp).set .min_clr mclr).set .wsort wsort).set .scratch_buf scr)

@[expose] public def ae_scan_mem (h : FullHdr) (vs : ArrVals)
    (tmp mclr wsort scr : List (BitVec 32))
    (lm : List (BitVec 8)) : Mem 64 → Prop :=
  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.min_clr mclr ⋆ array (t := i32) h.wsort wsort ⋆
    array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.work_stk1 vs.work_stk1

public theorem ae_mem_eq_scan {h : FullHdr} {vs : ArrVals} {tmp mclr wsort scr : List (BitVec 32)}
    {lm : List (BitVec 8)} :
    ae_mem h vs tmp mclr wsort scr lm = ae_scan_mem h vs tmp mclr wsort scr lm := by
  unfold ae_mem ae_scan_mem congExtractAndArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom, ArrVals.set, sep_emp]
  ac_rfl

public theorem ae_carve_sort {h : FullHdr} {vs : ArrVals} {tmp mclr wsort scr : List (BitVec 32)}
    {lm : List (BitVec 8)} :
    ae_mem h vs tmp mclr wsort scr lm = ae_sort_mem h vs tmp mclr lm wsort scr := by
  let vs' := (((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set
    .wsort wsort).set .scratch_buf scr)
  have h1 : ae_mem h vs tmp mclr wsort scr lm = ArrSet h congExtractAndArrs vs' := rfl
  have hcarve := ArrSet.carve (h := h) (as := congExtractAndArrs) (vs := vs') aeSortTags
    (by decide) congExtractAndArrs_nodup (by decide)
  have hL : ArrSet h aeSortTags vs' =
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.min_clr mclr) := by
    unfold aeSortTags ArrSet
    simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom, vs', ArrVals.set, sep_emp]
  have hR : ArrSet h (congExtractAndArrs.filter (· ∉ aeSortTags)) vs' =
      ArrSet h (congExtractAndArrs.filter (· ∉ aeSortTags))
        (((vs.set .lit_mark lm).set .wsort wsort).set .scratch_buf scr) :=
    ArrSet.congr_vals fun a ha => by
      have hna : a ∉ aeSortTags := by
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf; exact hf
      cases a <;> first
        | exact absurd (by decide : ArrayFieldTag.tmp_lits ∈ aeSortTags) hna
        | exact absurd (by decide : ArrayFieldTag.min_clr ∈ aeSortTags) hna
        | rfl
  rw [h1, hcarve, hL, hR]; unfold ae_sort_mem; ac_rfl

public theorem ae_carve_emit {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {lm : List (BitVec 8)} {mclr wsort scr : List (BitVec 32)} :
    ae_mem h vs tmp mclr wsort scr lm = ae_emit_mem h vs tmp lm mclr wsort scr := by
  let vs' := (((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set
    .wsort wsort).set .scratch_buf scr)
  have h1 : ae_mem h vs tmp mclr wsort scr lm = ArrSet h congExtractAndArrs vs' := rfl
  have hcarve := ArrSet.carve (h := h) (as := congExtractAndArrs) (vs := vs') aeEmitTags
    (by decide) congExtractAndArrs_nodup (by decide)
  have hL : ArrSet h aeEmitTags vs' =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.scratch_buf scr) := by
    unfold aeEmitTags ArrSet
    simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom, vs', ArrVals.set, sep_emp]
  have hR : ArrSet h (congExtractAndArrs.filter (· ∉ aeEmitTags)) vs' =
      ArrSet h (congExtractAndArrs.filter (· ∉ aeEmitTags))
        ((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set .wsort wsort) :=
    ArrSet.congr_vals fun a ha => by
      have hna : a ∉ aeEmitTags := by
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf; exact hf
      cases a <;> first
        | exact absurd (by decide : ArrayFieldTag.scratch_buf ∈ aeEmitTags) hna
        | rfl
  rw [h1, hcarve, hL, hR]; unfold ae_emit_mem; ac_rfl

public theorem ae_carve_clr {h : FullHdr} {vs : ArrVals} {tmp mclr wsort scr : List (BitVec 32)}
    {lm : List (BitVec 8)} :
    ae_mem h vs tmp mclr wsort scr lm = ae_clr_mem h vs tmp mclr wsort scr lm := by
  let vs' := (((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set
    .wsort wsort).set .scratch_buf scr)
  have h1 : ae_mem h vs tmp mclr wsort scr lm = ArrSet h congExtractAndArrs vs' := rfl
  have hcarve := ArrSet.carve (h := h) (as := congExtractAndArrs) (vs := vs') aeClrTags
    (by decide) congExtractAndArrs_nodup (by decide)
  have hL : ArrSet h aeClrTags vs' =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i8) h.lit_mark lm) := by
    unfold aeClrTags ArrSet
    simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom, vs', ArrVals.set, sep_emp]
  have hR : ArrSet h (congExtractAndArrs.filter (· ∉ aeClrTags)) vs' =
      ArrSet h (congExtractAndArrs.filter (· ∉ aeClrTags))
        ((((vs.set .tmp_lits tmp).set .min_clr mclr).set .wsort wsort).set .scratch_buf scr) :=
    ArrSet.congr_vals fun a ha => by
      have hna : a ∉ aeClrTags := by
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf; exact hf
      cases a <;> first
        | exact absurd (by decide : ArrayFieldTag.lit_mark ∈ aeClrTags) hna
        | rfl
  rw [h1, hcarve, hL, hR]; unfold ae_clr_mem; ac_rfl

public theorem ae_mem_init {h : FullHdr} {vs : ArrVals} :
    ArrSet h congExtractAndArrs vs =
      ae_mem h vs vs.tmp_lits vs.min_clr vs.wsort vs.scratch_buf vs.lit_mark := by
  unfold ae_mem
  have heq : (((((vs.set .tmp_lits vs.tmp_lits).set .lit_mark vs.lit_mark).set
      .min_clr vs.min_clr).set .wsort vs.wsort).set .scratch_buf vs.scratch_buf) = vs := by
    cases vs; rfl
  rw [heq]

public theorem ae_mem_hdr_set_res_sz {h : FullHdr} {rsz : BitVec 64} {vs : ArrVals}
    {tmp mclr wsort scr : List (BitVec 32)} {lm : List (BitVec 8)} :
    ae_mem (h.set_res_sz rsz) vs tmp mclr wsort scr lm = ae_mem h vs tmp mclr wsort scr lm :=
  ArrSet.congr_hdr (rfl : h.CfgEq (h.set_res_sz rsz))

public theorem ae_arrLens_out {h : FullHdr} {vs : ArrVals} {rsz : BitVec 64}
    {tmp : List (BitVec 32)} {lm : List (BitVec 8)} {mclr wsort scr : List (BitVec 32)}
    (hlen : ArrLensOk h congExtractAndArrs vs) (htmp : tmp.length = h.max_vars.toNat)
    (hlm : lm.length = 2 * h.max_vars.toNat) (hmclr : mclr.length = h.max_vars.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat) :
    ArrLensOk (h.set_res_sz rsz) congExtractAndArrs
      ((((((vs.set .tmp_lits tmp).set .lit_mark lm).set .min_clr mclr).set .wsort wsort).set
        .scratch_buf scr)) := by
  have hcfg : h.CfgEq (h.set_res_sz rsz) := rfl
  intro a ha
  rw [expectedArrLen_congr_hdr hcfg a]
  simp only [congExtractAndArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ArrVals.get, ArrVals.set]
  · exact hscr
  · exact hlen .work_stk1 (by decide)
  · exact hlen .work_stk2 (by decide)
  · exact htmp
  · exact hmclr
  · exact hws
  · exact hlen .watch_vec (by decide)
  · exact hlen .watch_stk (by decide)
  · exact hlm

public abbrev aePhase1Inv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (usz : BitVec 32)
    (R : Mem 64 → Prop) (m ncand : BitVec 32) (m1 : Mem 64) : Prop :=
  m.toNat ≤ usz.toNat ∧ ncand.toNat ≤ m.toNat ∧
  ∃ tmp1 : List (BitVec 32), ∃ lm1 : List (BitVec 8), ∃ mclr1 : List (BitVec 32),
    tmp1.length = h.max_vars.toNat ∧ lm1.length = 2 * h.max_vars.toNat ∧
    mclr1.length = h.max_vars.toNat ∧
    aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat lm1 ∧
    aeBit1Pre h.max_vars.toNat vs.work_stk2 m.toNat lm1 ∧
    aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1

public abbrev aeCleanInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (usz : Nat)
    (rsz : BitVec 64) (tmp mclr wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (m_c : BitVec 32) (mk : Mem 64) : Prop :=
  m_c.toNat ≤ usz ∧ ∃ lmc : List (BitVec 8), lmc.length = 2 * h.max_vars.toNat ∧
    (∀ j, j < m_c.toNat → lmc[litNeg (vs.work_stk2[j]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
    aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmc ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ae_mem h vs tmp mclr wsort scr lmc ⋆ R) mk

public abbrev aeCiOut (maxA : Nat) (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (vs : ArrVals) (usz : Nat) (g_len g_cap : BitVec 64) (R : Mem 64 → Prop)
    (ret rsz : BitVec 64) (mo : Mem 64) : Prop :=
  g_len.toNat ≤ ret.toNat ∧ ret.toNat ≤ g_cap.toNat ∧
  ∃ tmp lm mclr wsort scr,
    tmp.length = h.max_vars.toNat ∧ lm.length = 2 * h.max_vars.toNat ∧
    mclr.length = h.max_vars.toNat ∧ wsort.length = 2 * h.max_vars.toNat ∧
    scr.length = h.scratch_cap.toNat ∧
    (∀ idx, idx < g_len.toNat → scr[idx]? = vs.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scr[idx]? = vs.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur h.cur_vars.toNat scr ret.toNat 0 ∧
    aeMarkInv h.max_vars.toNat vs.work_stk2 usz lm ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) mo

public abbrev aeCiNextInv (maxA : Nat) (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (vs : ArrVals) (usz : Nat) (g_len g_cap : BitVec 64) (tmp : List (BitVec 32))
    (R : Mem 64 → Prop) (g_nx : BitVec 64) (sn_nx : BitVec 32) (mn : Mem 64) : Prop :=
  g_len.toNat ≤ g_nx.toNat ∧ g_nx.toNat ≤ g_cap.toNat ∧ sn_nx.toNat ≤ usz - 1 ∧
  ∃ lmn mclrn wsortn scrn, lmn.length = 2 * h.max_vars.toNat ∧ mclrn.length = h.max_vars.toNat ∧
    wsortn.length = 2 * h.max_vars.toNat ∧ scrn.length = h.scratch_cap.toNat ∧
    (∀ idx, idx < g_len.toNat → scrn[idx]? = vs.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scrn[idx]? = vs.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur h.cur_vars.toNat scrn g_nx.toNat 0 ∧
    aeBit0Ok h.max_vars.toNat vs.work_stk2 usz lmn ∧
    aeSurvOk vs.work_stk2 mclrn usz sn_nx.toNat ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclrn wsortn scrn lmn ⋆ R) mn

public abbrev aeScanInv (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (usz isel : Nat) (lhs : BitVec 32) (tmp mclr wsort scr : List (BitVec 32))
    (R : Mem 64 → Prop) (sn : BitVec 32) (lmw : List (BitVec 8)) (mw : Mem 64) : Prop :=
  lmw.length = 2 * h.max_vars.toNat ∧ mclr.length = h.max_vars.toNat ∧
  aeBit0Ok h.max_vars.toNat vs.work_stk2 usz lmw ∧ aeSurvOk vs.work_stk2 mclr usz sn.toNat ∧
  sn.toNat = (List.range usz).countP (fun k =>
    decide (k ≠ isel) && aeMarkGood lmw vs.work_stk2 k) ∧
  (∀ k, k < usz → k ≠ isel → aeMarkGood lmw vs.work_stk2 k = true →
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lhs.toNat, litNeg (vs.work_stk2[k]?.getD 0#32).toNat])) ∧
  (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lmw ⋆ R) mw

public abbrev aeScanKInv (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (usz isel : Nat) (lhs : BitVec 32) (tmp mclr scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (seen_n : BitVec 32) (lmw : List (BitVec 8)) (wsortw : List (BitVec 32)) (mw : Mem 64) : Prop :=
  lmw.length = 2 * h.max_vars.toNat ∧ wsortw.length = 2 * h.max_vars.toNat ∧
  aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmw ∧
  (∀ k, k < usz → (lmw[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
  (∀ l, l < 2 * h.max_vars.toNat → (lmw[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
    ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
  aeSurvOk vs.work_stk2 wsortw usz seen_n.toNat ∧
  seen_n.toNat = (List.range usz).countP (fun k =>
    decide (k ≠ isel) && aeSeenGood lmw vs.work_stk2 k) ∧
  (∀ k, k < usz → k ≠ isel → aeSeenGood lmw vs.work_stk2 k = true →
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lhs.toNat, litNeg (vs.work_stk2[k]?.getD 0#32).toNat])) ∧
  (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsortw scr lmw ⋆ R) mw

public abbrev aeEmitPost (maxA : Nat) (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (vs : ArrVals) (g_len g_cap : BitVec 64) (tmp : List (BitVec 32)) (lmw : List (BitVec 8))
    (mclr wsort : List (BitVec 32)) (R : Mem 64 → Prop) (g_nx : BitVec 64) (mg : Mem 64) : Prop :=
  g_len.toNat ≤ g_nx.toNat ∧ g_nx.toNat ≤ g_cap.toNat ∧
  ∃ scr3 : List (BitVec 32), scr3.length = h.scratch_cap.toNat ∧
    (∀ idx, idx < g_len.toNat → scr3[idx]? = vs.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scr3[idx]? = vs.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 g_nx.toNat 0 ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr3 lmw ⋆ R) mg

public abbrev aeStateInv (maxA : Nat) (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (vs : ArrVals) (usz ncand : Nat) (g_len g_cap : BitVec 64) (R : Mem 64 → Prop)
    (g_cur : BitVec 64) (sn ci : BitVec 32) (tmp : List (BitVec 32)) (lm : List (BitVec 8))
    (mclr wsort scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  g_len.toNat ≤ g_cur.toNat ∧ g_cur.toNat ≤ g_cap.toNat ∧ sn.toNat ≤ usz - 1 ∧
  tmp.length = h.max_vars.toNat ∧ lm.length = 2 * h.max_vars.toNat ∧
  mclr.length = h.max_vars.toNat ∧ wsort.length = 2 * h.max_vars.toNat ∧
  scr.length = h.scratch_cap.toNat ∧
  (∀ idx, idx < g_len.toNat → scr[idx]? = vs.scratch_buf[idx]?) ∧
  (∀ idx, g_cap.toNat ≤ idx → scr[idx]? = vs.scratch_buf[idx]?) ∧
  CongGateSeqOk maxA F_cur h.cur_vars.toNat scr g_cur.toNat 0 ∧
  aeCandsOk vs.work_stk2 tmp usz ncand ∧ aeBit0Ok h.max_vars.toNat vs.work_stk2 usz lm ∧
  (ci = 0#32 → sn = 0#32 ∧
    ∀ k, k < usz → lm[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
  aeSurvOk vs.work_stk2 mclr usz sn.toNat ∧
  (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m

public theorem ae_scan_step_ok {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {usz isel : Nat} {lhs : BitVec 32}
    {tmp mclr wsort scr : List (BitVec 32)} {R : Mem 64 → Prop} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * h.max_vars.toNat)
    (hmclrl : mclr.length = h.max_vars.toNat) {sn : BitVec 32}
    (hbw : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz lmw)
    (hsvw : aeSurvOk vs.work_stk2 mclr usz sn.toNat)
    (hcntw : sn.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && aeMarkGood lmw vs.work_stk2 k))
    (hlhs_eq : lhs = (vs.work_stk2[isel]?.getD 0#32) ^^^ 1#32)
    (husz_bd : usz < 2 ^ 31) (_husz_cv : usz ≤ h.max_vars.toNat)
    {other : BitVec 32} (hot_lt : other.toNat < 2 * h.max_vars.toNat) (hot_ne : other ≠ lhs)
    (hot_lm : other.toNat < lmw.length) (hmk1 : lmw[other.toNat]'hot_lm = 1#8)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → aeMarkGood lmw vs.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (vs.work_stk2[k]?.getD 0#32).toNat]))
    {mw : Mem 64}
    (hmw' : (Eq (h.At hp) ⋆ ae_mem h vs tmp (mclr.set sn.toNat other) wsort scr
      (lmw.set other.toNat 3#8) ⋆ R) mw) :
    sn.toNat < mclr.length ∧
    aeScanInv hp F_cur h vs usz isel lhs tmp (mclr.set sn.toNat other) wsort scr R
      (sn + 1#32) (lmw.set other.toNat 3#8) mw := by
  have hot_lmo : lmw[other.toNat]'hot_lm &&& 3#8 = 1#8 := by rw [hmk1]; decide
  have hot_val : (lmw[other.toNat]'hot_lm ||| 2#8) = 3#8 := by rw [hmk1]; decide
  have hscan := ae_scan_step hisel hnd hlmw hbw.1 hcntw hlhs_eq hot_lt hot_ne hot_lm
    hot_lmo hent_bin hentw
  rw [hot_val] at hscan
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_lm, Option.getD_some, hmk1] at h0; cases h0
  have hot_kw := hbw.1 other.toNat hot_lt hmk_nz
  have hsn_lt : sn.toNat < usz - 1 := by
    have hle := ae_countP_le_excl usz isel (aeMarkGood (lmw.set other.toNat 3#8) vs.work_stk2)
    rw [← hscan.2.1] at hle; simp [hisel] at hle; omega
  have hsn_mc : sn.toNat < mclr.length := by rw [hmclrl]; omega
  have hsn1 : (sn + 1#32).toNat = sn.toNat + 1 := by bv_omega
  refine ⟨hsn_mc, by simp [hlmw], by simp [hmclrl], ⟨hscan.1, ?_, ?_⟩, ?_,
    by rw [hsn1]; exact hscan.2.1, hscan.2.2, hmw'⟩
  · intro k hk
    by_cases hke : litNeg (vs.work_stk2[k]?.getD 0#32).toNat = other.toNat
    · rw [hke, List.getElem?_set_self hot_lm, Option.getD_some]; decide
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hbw.2.1 k hk
  · intro l hl
    by_cases hle : l = other.toNat
    · rw [hle, List.getElem?_set_self hot_lm, Option.getD_some]; decide
    · rw [List.getElem?_set_ne (Ne.symm hle)]; exact hbw.2.2 l hl
  · intro r hr; rw [hsn1] at hr
    by_cases hrs : r = sn.toNat
    · subst hrs; rw [List.getElem?_set_self hsn_mc, Option.getD_some]; exact hot_kw
    · rw [List.getElem?_set_ne (Ne.symm hrs)]; exact hsvw r (by omega)

public theorem ae_scank_step_ok {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {usz isel : Nat} {lhs : BitVec 32}
    {tmp mclr wsortw scr : List (BitVec 32)} {R : Mem 64 → Prop} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * h.max_vars.toNat)
    (hwsl : wsortw.length = 2 * h.max_vars.toNat) {seen_n : BitVec 32}
    (hmk : aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmw)
    (hb0 : ∀ k, k < usz → (lmw[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&&
      1#8) = 1#8)
    (hb4 : ∀ l, l < 2 * h.max_vars.toNat → (lmw[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l)
    (hseen_ok : aeSurvOk vs.work_stk2 wsortw usz seen_n.toNat)
    (hcntw : seen_n.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && aeSeenGood lmw vs.work_stk2 k))
    (hlhs_eq : lhs = (vs.work_stk2[isel]?.getD 0#32) ^^^ 1#32)
    (husz_bd : usz < 2 ^ 31) (_husz_cv : usz ≤ h.max_vars.toNat)
    {other : BitVec 32} (hot_lt : other.toNat < 2 * h.max_vars.toNat) (hot_ne : other ≠ lhs)
    (hot_lm : other.toNat < lmw.length)
    (hmk5 : BitVec.setWidth 32 (lmw[other.toNat]'hot_lm) &&& 5#32 = 1#32)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → aeSeenGood lmw vs.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (vs.work_stk2[k]?.getD 0#32).toNat]))
    {mw : Mem 64}
    (hmw' : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr (wsortw.set seen_n.toNat other) scr
      (lmw.set other.toNat (lmw[other.toNat]'hot_lm ||| 4#8)) ⋆ R) mw) :
    seen_n.toNat < wsortw.length ∧
    aeScanKInv hp F_cur h vs usz isel lhs tmp mclr scr R (seen_n + 1#32)
      (lmw.set other.toNat (lmw[other.toNat]'hot_lm ||| 4#8))
      (wsortw.set seen_n.toNat other) mw := by
  obtain ⟨hf, ht, hbit0⟩ := ae_bit5_of_eq1 _ hmk5
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_lm, Option.getD_some] at h0
    rw [h0] at hmk5; revert hmk5; decide
  rcases hmk other.toNat hot_lt hmk_nz with ⟨kw, hkw_lt, hkw_eq⟩
  have hkw_ne : kw ≠ isel := fun heq => hot_ne (BitVec.eq_of_toNat_eq (by
    rw [hkw_eq, heq, hlhs_eq, cg_bv32_xor1_eq_litNeg]))
  have hgf : aeSeenGood lmw vs.work_stk2 kw = false := by
    dsimp only [aeSeenGood]; rw [← hkw_eq, List.getElem?_eq_getElem hot_lm, Option.getD_some]
    exact hf
  let new_v := lmw[other.toNat]'hot_lm ||| 4#8
  let lmw' := lmw.set other.toNat new_v
  have hinc := ae_countP_inc (n := usz) (i := isel) (k := kw)
    (g := aeSeenGood lmw' vs.work_stk2) hkw_lt hkw_ne hgf (by
      dsimp only [aeSeenGood, lmw', new_v]
      rw [← hkw_eq, List.getElem?_eq_getElem (by simp [hot_lm]), Option.getD_some,
        List.getElem_set_self]
      exact ht)
    (fun j hj hjk => by
      have hne2 : litNeg (vs.work_stk2[j]?.getD 0#32).toNat ≠ other.toNat := by
        rw [hkw_eq]; intro heq; have := congrArg litNeg heq
        rw [ae_litNeg_invol, ae_litNeg_invol] at this; exact hnd j hj kw hkw_lt hjk this
      dsimp only [aeSeenGood, lmw']; rw [List.getElem?_set_ne hne2.symm])
  have hsn_le : seen_n.toNat + 1 ≤ usz - 1 := by
    have hle := ae_countP_le_excl usz isel (aeSeenGood lmw' vs.work_stk2)
    rw [hinc, ← hcntw] at hle; simp [hisel] at hle; exact hle
  have hsn_ws : seen_n.toNat < wsortw.length := by rw [hwsl]; omega
  have hsn1 : (seen_n + 1#32).toNat = seen_n.toNat + 1 := by bv_omega
  refine ⟨hsn_ws, by simp [hlmw], by simp [hwsl],
    ae_markInv_set hmk hkw_lt hkw_eq new_v, ?_, ?_, ?_, by rw [hsn1, hcntw, hinc], ?_, hmw'⟩
  · intro k hk
    by_cases hke : litNeg (vs.work_stk2[k]?.getD 0#32).toNat = other.toNat
    · rw [hke, List.getElem?_set_self hot_lm, Option.getD_some, hbit0]
      have := hb0 k hk; rw [hke, List.getElem?_eq_getElem hot_lm, Option.getD_some] at this
      exact this
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hb0 k hk
  · intro l hl hne
    by_cases hle : l = other.toNat
    · refine ⟨seen_n.toNat, by rw [hsn1]; omega, ?_⟩
      rw [hle, List.getElem?_set_self hsn_ws, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hle)] at hne
      rcases hb4 l hl hne with ⟨r, hr, hgetr⟩
      refine ⟨r, by rw [hsn1]; omega, ?_⟩
      rw [List.getElem?_set_ne (by omega)]; exact hgetr
  · intro r hr; rw [hsn1] at hr
    by_cases hrs : r = seen_n.toNat
    · subst hrs; rw [List.getElem?_set_self hsn_ws, Option.getD_some]; exact ⟨kw, hkw_lt, hkw_eq⟩
    · rw [List.getElem?_set_ne (Ne.symm hrs)]; exact hseen_ok r (by omega)
  · intro k hk hki hg
    by_cases hkk : k = kw
    · subst hkk; rw [← hkw_eq]; exact hent_bin
    · apply hentw k hk hki
      have hne2 : litNeg (vs.work_stk2[k]?.getD 0#32).toNat ≠ other.toNat := by
        rw [hkw_eq]; intro heq; have := congrArg litNeg heq
        rw [ae_litNeg_invol, ae_litNeg_invol] at this; exact hnd k hk kw hkw_lt hkk this
      dsimp only [aeSeenGood, lmw'] at hg ⊢; rw [List.getElem?_set_ne hne2.symm] at hg; exact hg

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
