/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MontWrapProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CurveMath
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Contiguous `Fe12` Local-Slot Array & Call-Composition Kit (`P384StepKit`)

Provides O(1) spatial framing for multi-slot stack frames (`curve_rhs`, `jac_to_affine`,
`pt_double`, `pt_add`, `parse_sec1_pubkey`, `verify_p384_prehash_der`):
1. `fe12Arr base n vals` — contiguous `n × 48 B` `Fe12` stack-slot array with `fe12Upd`
   pull/put lemmas (`fe12Arr_open1`, `fe12Arr_open2`, `fe12Arr_open3`).
2. `frameFe12Arr_split` & `frameFe12Arr_merge_exists` — generic split/merge for any
   `(nCal, nPad, nSlots, nSave)` stack frame layout.
3. `p384Pure_then_call2` & `p384Pure_then_call3` — straight-line arg-setup + `AUIPC/JALR` call
   combinators.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Slot Update & Contiguous `Fe12` Slot Array (`fe12Arr`) -/

/-- Functional update of a `Nat → Fe12` slot table at index `j`. -/
noncomputable def fe12Upd (vals : Nat → Fe12) (j : Nat) (v : Fe12) : Nat → Fe12 :=
  fun i => if i = j then v else vals i

@[simp] theorem fe12Upd_same (vals : Nat → Fe12) (j : Nat) (v : Fe12) :
    fe12Upd vals j v j = v := by simp [fe12Upd]

theorem fe12Upd_ne {vals : Nat → Fe12} {i j : Nat} {v : Fe12} (h : i ≠ j) :
    fe12Upd vals j v i = vals i := by simp [fe12Upd, h]

theorem fe12Upd_self_eq (vals : Nat → Fe12) (j : Nat) :
    fe12Upd vals j (vals j) = vals := by
  funext i
  by_cases h : i = j
  · subst h; simp [fe12Upd]
  · simp [fe12Upd, h]

/-- Contiguous array of `n` 48-byte `Fe12` values at `base`, indexed `0 .. n-1`. -/
noncomputable def fe12Arr (base : BitVec 32) : (n : Nat) → (Nat → Fe12) → (Mem 32 → Prop)
  | 0, _ => (P384Region.word 0#32 0 (fun _ => 0#32)).asSep
  | n + 1, vals =>
    fe12Sep base (vals 0) ⋆ fe12Arr (base + 48#32) n (fun i => vals (i + 1))

theorem fe12Arr_congr {base : BitVec 32} {n : Nat} {v1 v2 : Nat → Fe12}
    (h : ∀ i, i < n → v1 i = v2 i) :
    fe12Arr base n v1 = fe12Arr base n v2 := by
  induction n generalizing base v1 v2 with
  | zero => rfl
  | succ n ih =>
    unfold fe12Arr
    rw [h 0 (by omega), ih (fun i hi => h (i + 1) (by omega))]

private theorem wordRegion_zero_asSep (base : BitVec 32) (ws : Nat → BitVec 32) :
    (P384Region.word base 0 ws).asSep = (P384Region.word 0#32 0 (fun _ => 0#32)).asSep := by
  have h1 : (P384Region.word base 0 ws).asSep = Eq (([] : List UInt8).At base) := rfl
  have h2 : (P384Region.word 0#32 0 (fun _ => 0#32)).asSep = Eq (([] : List UInt8).At 0#32) := rfl
  rw [h1, h2]
  congr 1
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [get?_At [] base k (by decide), get?_At [] 0#32 k (by decide)]
  simp

theorem wordRegion_eq_fe12Arr (base : BitVec 32) :
    ∀ (n : Nat) (ws : Nat → BitVec 32),
      base.toNat + 48 * n ≤ 2 ^ 32 →
      (P384Region.word base (12 * n) ws).asSep =
        fe12Arr base n (fun j => wordsToFe12 (fun i => ws (12 * j + i)))
  | 0, ws, _ => wordRegion_zero_asSep base ws
  | n + 1, ws, hWrap => by
    have hSp := wordRegion_split_add base 12 (12 * n) ws (by omega)
    have hMul : 12 * (n + 1) = 12 + 12 * n := by omega
    rw [hMul, hSp, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl, wordRegion_eq_fe12Sep]
    have hNextWrap : (base + 48#32).toNat + 48 * n ≤ 2 ^ 32 := by
      by_cases hn : n = 0
      · subst hn; have := (base + 48#32).isLt; omega
      · rw [bv32_add_toNat_of_le (by omega)]; omega
    rw [wordRegion_eq_fe12Arr (base + 48#32) n (fun i => ws (12 + i)) hNextWrap]
    dsimp only [fe12Arr]
    have h0 : wordsToFe12 ws = wordsToFe12 (fun i => ws (12 * 0 + i)) := by
      funext j; simp [wordsToFe12]
    rw [h0]
    exact congrArg (fe12Sep base (wordsToFe12 (fun i => ws (12 * 0 + i))) ⋆ ·)
      (fe12Arr_congr (fun j _ => by
        funext k
        unfold wordsToFe12
        dsimp only
        congr 1
        omega))

theorem fe12Arr_eq_wordRegion (base : BitVec 32) (n : Nat) (vals : Nat → Fe12)
    (hWrap : base.toNat + 48 * n ≤ 2 ^ 32) :
    fe12Arr base n vals =
      (P384Region.word base (12 * n) (fun i => fe12Words (vals (i / 12)) (i % 12))).asSep := by
  rw [wordRegion_eq_fe12Arr base n _ hWrap]
  exact fe12Arr_congr (fun j _ => by
    funext k
    have hk := k.isLt
    unfold wordsToFe12 fe12Words
    dsimp only
    have hDiv : (12 * j + k.val) / 12 = j := by omega
    have hMod : (12 * j + k.val) % 12 = k.val := by omega
    rw [hDiv, hMod]
    simp [hk])

theorem fe12Arr_slot_align {base : BitVec 32} {n j : Nat}
    (hAl : base.toNat % 4 = 0) (hWrap : base.toNat + 48 * n ≤ 2 ^ 32) (hj : j < n) :
    (base + BitVec.ofNat 32 (48 * j)).toNat % 4 = 0 :=
  bv32_add_align4 hAl (by omega) (by omega)

theorem fe12Arr_slot_wrap {base : BitVec 32} {n j : Nat}
    (hWrap : base.toNat + 48 * n ≤ 2 ^ 32) (hj : j < n) :
    (base + BitVec.ofNat 32 (48 * j)).toNat + 48 ≤ 2 ^ 32 := by
  rw [bv32_add_toNat_of_le (by omega)]
  omega

private theorem fe12Arr_addr_succ (base : BitVec 32) (k : Nat) :
    (base + 48#32) + BitVec.ofNat 32 (48 * k) = base + BitVec.ofNat 32 (48 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (48 + 48 * k % 2 ^ 32) % 2 ^ 32 = (48 * (k + 1)) % 2 ^ 32
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 48 + 48 * k = 48 * (k + 1) by omega]

theorem fe12Arr_pull1 (base : BitVec 32) :
    ∀ (n j : Nat) (vals : Nat → Fe12), j < n →
      ∃ rest : Mem 32 → Prop, ∀ v : Fe12,
        fe12Arr base n (fe12Upd vals j v) =
          fe12Sep (base + BitVec.ofNat 32 (48 * j)) v ⋆ rest
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, 0, vals, _ => by
    refine ⟨fe12Arr (base + 48#32) n (fun i => vals (i + 1)), fun v => ?_⟩
    dsimp only [fe12Arr]
    have h0 : base + BitVec.ofNat 32 (48 * 0) = base := by simp
    rw [h0, fe12Upd_same]
    exact congrArg (fe12Sep base v ⋆ ·)
      (fe12Arr_congr (v1 := fun i => fe12Upd vals 0 v (i + 1)) (v2 := fun i => vals (i + 1))
        (fun i _ => fe12Upd_ne (by omega)))
  | n + 1, j + 1, vals, hj => by
    obtain ⟨rest, hRest⟩ := fe12Arr_pull1 (base + 48#32) n j (fun i => vals (i + 1)) (by omega)
    refine ⟨fe12Sep base (vals 0) ⋆ rest, fun v => ?_⟩
    unfold fe12Arr
    have hHead : fe12Upd vals (j + 1) v 0 = vals 0 := by simp [fe12Upd]
    have hTail : (fun i => fe12Upd vals (j + 1) v (i + 1)) =
        fe12Upd (fun i => vals (i + 1)) j v := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [fe12Upd]
      · simp [fe12Upd, hi]
    rw [hHead, hTail, hRest v, fe12Arr_addr_succ]
    sep_perm

theorem fe12Arr_pull2 (base : BitVec 32) (n j1 j2 : Nat) (vals : Nat → Fe12)
    (h1 : j1 < n) (h2 : j2 < n) (hne : j1 ≠ j2) :
    ∃ rest : Mem 32 → Prop, ∀ v1 v2 : Fe12,
      fe12Arr base n (fe12Upd (fe12Upd vals j1 v1) j2 v2) =
        fe12Sep (base + BitVec.ofNat 32 (48 * j1)) v1 ⋆
          (fe12Sep (base + BitVec.ofNat 32 (48 * j2)) v2 ⋆ rest) := by
  induction n generalizing base j1 j2 vals with
  | zero => exact absurd h1 (Nat.not_lt_zero _)
  | succ n ih =>
    have h0 : base + BitVec.ofNat 32 (48 * 0) = base := by simp
    cases j1 with
    | zero =>
      cases j2 with
      | zero => exact absurd rfl hne
      | succ j2 =>
        obtain ⟨rest, hRest⟩ := fe12Arr_pull1 (base + 48#32) n j2 (fun i => vals (i + 1)) (by omega)
        refine ⟨rest, fun v1 v2 => ?_⟩
        unfold fe12Arr
        have hHead : fe12Upd (fe12Upd vals 0 v1) (j2 + 1) v2 0 = v1 := by simp [fe12Upd]
        have hTail : (fun i => fe12Upd (fe12Upd vals 0 v1) (j2 + 1) v2 (i + 1)) =
            fe12Upd (fun i => vals (i + 1)) j2 v2 := by
          funext i
          by_cases hi : i = j2
          · subst hi; simp [fe12Upd]
          · simp [fe12Upd, hi]
        rw [hHead, hTail, hRest v2, h0, fe12Arr_addr_succ]
    | succ j1 =>
      cases j2 with
      | zero =>
        obtain ⟨rest, hRest⟩ := fe12Arr_pull1 (base + 48#32) n j1 (fun i => vals (i + 1)) (by omega)
        refine ⟨rest, fun v1 v2 => ?_⟩
        unfold fe12Arr
        have hHead : fe12Upd (fe12Upd vals (j1 + 1) v1) 0 v2 0 = v2 := by simp [fe12Upd]
        have hTail : (fun i => fe12Upd (fe12Upd vals (j1 + 1) v1) 0 v2 (i + 1)) =
            fe12Upd (fun i => vals (i + 1)) j1 v1 := by
          funext i
          by_cases hi : i = j1
          · subst hi; simp [fe12Upd]
          · simp [fe12Upd, hi]
        rw [hHead, hTail, hRest v1, h0, fe12Arr_addr_succ]
        sep_perm
      | succ j2 =>
        obtain ⟨rest, hRest⟩ := ih (base + 48#32) j1 j2 (fun i => vals (i + 1))
          (by omega) (by omega) (by omega)
        refine ⟨fe12Sep base (vals 0) ⋆ rest, fun v1 v2 => ?_⟩
        unfold fe12Arr
        have hHead : fe12Upd (fe12Upd vals (j1 + 1) v1) (j2 + 1) v2 0 = vals 0 := by simp [fe12Upd]
        have hTail : (fun i => fe12Upd (fe12Upd vals (j1 + 1) v1) (j2 + 1) v2 (i + 1)) =
            fe12Upd (fe12Upd (fun i => vals (i + 1)) j1 v1) j2 v2 := by
          funext i
          by_cases h2' : i = j2
          · subst h2'; simp [fe12Upd]
          · by_cases h1' : i = j1
            · subst h1'; simp [fe12Upd, h2']
            · simp [fe12Upd, h1', h2']
        rw [hHead, hTail, hRest v1 v2, fe12Arr_addr_succ, fe12Arr_addr_succ]
        sep_perm

theorem fe12Arr_pull3 (base : BitVec 32) (n j1 j2 j3 : Nat) (vals : Nat → Fe12)
    (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) :
    ∃ rest : Mem 32 → Prop, ∀ v1 v2 v3 : Fe12,
      fe12Arr base n (fe12Upd (fe12Upd (fe12Upd vals j1 v1) j2 v2) j3 v3) =
        fe12Sep (base + BitVec.ofNat 32 (48 * j1)) v1 ⋆
          (fe12Sep (base + BitVec.ofNat 32 (48 * j2)) v2 ⋆
            (fe12Sep (base + BitVec.ofNat 32 (48 * j3)) v3 ⋆ rest)) := by
  induction n generalizing base j1 j2 j3 vals with
  | zero => exact absurd h1 (Nat.not_lt_zero _)
  | succ n ih =>
    have h0 : base + BitVec.ofNat 32 (48 * 0) = base := by simp
    cases j1 with
    | zero =>
      cases j2 with
      | zero => exact absurd rfl h12
      | succ j2 =>
        cases j3 with
        | zero => exact absurd rfl h13
        | succ j3 =>
          obtain ⟨rest, hRest⟩ := fe12Arr_pull2 (base + 48#32) n j2 j3 (fun i => vals (i + 1))
            (by omega) (by omega) (by omega)
          refine ⟨rest, fun v1 v2 v3 => ?_⟩
          unfold fe12Arr
          have hH : fe12Upd (fe12Upd (fe12Upd vals 0 v1) (j2 + 1) v2) (j3 + 1) v3 0 = v1 := by
            simp [fe12Upd]
          have hT :
              (fun i => fe12Upd (fe12Upd (fe12Upd vals 0 v1) (j2 + 1) v2) (j3 + 1) v3 (i + 1)) =
              fe12Upd (fe12Upd (fun i => vals (i + 1)) j2 v2) j3 v3 := by
            funext i
            by_cases h3' : i = j3
            · subst h3'; simp [fe12Upd]
            · by_cases h2' : i = j2
              · subst h2'; simp [fe12Upd, h3']
              · simp [fe12Upd, h2', h3']
          rw [hH, hT, hRest v2 v3, h0, fe12Arr_addr_succ, fe12Arr_addr_succ]
    | succ j1 =>
      cases j2 with
      | zero =>
        cases j3 with
        | zero => exact absurd rfl h23
        | succ j3 =>
          obtain ⟨rest, hRest⟩ := fe12Arr_pull2 (base + 48#32) n j1 j3 (fun i => vals (i + 1))
            (by omega) (by omega) (by omega)
          refine ⟨rest, fun v1 v2 v3 => ?_⟩
          unfold fe12Arr
          have hH : fe12Upd (fe12Upd (fe12Upd vals (j1 + 1) v1) 0 v2) (j3 + 1) v3 0 = v2 := by
            simp [fe12Upd]
          have hT :
              (fun i => fe12Upd (fe12Upd (fe12Upd vals (j1 + 1) v1) 0 v2) (j3 + 1) v3 (i + 1)) =
              fe12Upd (fe12Upd (fun i => vals (i + 1)) j1 v1) j3 v3 := by
            funext i
            by_cases h3' : i = j3
            · subst h3'; simp [fe12Upd]
            · by_cases h1' : i = j1
              · subst h1'; simp [fe12Upd, h3']
              · simp [fe12Upd, h1', h3']
          rw [hH, hT, hRest v1 v3, h0, fe12Arr_addr_succ, fe12Arr_addr_succ]
          sep_perm
      | succ j2 =>
        cases j3 with
        | zero =>
          obtain ⟨rest, hRest⟩ := fe12Arr_pull2 (base + 48#32) n j1 j2 (fun i => vals (i + 1))
            (by omega) (by omega) (by omega)
          refine ⟨rest, fun v1 v2 v3 => ?_⟩
          unfold fe12Arr
          have hH : fe12Upd (fe12Upd (fe12Upd vals (j1 + 1) v1) (j2 + 1) v2) 0 v3 0 = v3 := by
            simp [fe12Upd]
          have hT :
              (fun i => fe12Upd (fe12Upd (fe12Upd vals (j1 + 1) v1) (j2 + 1) v2) 0 v3 (i + 1)) =
              fe12Upd (fe12Upd (fun i => vals (i + 1)) j1 v1) j2 v2 := by
            funext i
            by_cases h2' : i = j2
            · subst h2'; simp [fe12Upd]
            · by_cases h1' : i = j1
              · subst h1'; simp [fe12Upd, h2']
              · simp [fe12Upd, h1', h2']
          rw [hH, hT, hRest v1 v2, h0, fe12Arr_addr_succ, fe12Arr_addr_succ]
          sep_perm
        | succ j3 =>
          obtain ⟨rest, hRest⟩ := ih (base + 48#32) j1 j2 j3 (fun i => vals (i + 1))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          refine ⟨fe12Sep base (vals 0) ⋆ rest, fun v1 v2 v3 => ?_⟩
          unfold fe12Arr
          have hH : fe12Upd (fe12Upd (fe12Upd vals (j1 + 1) v1) (j2 + 1) v2) (j3 + 1) v3 0 =
              vals 0 := by simp [fe12Upd]
          have hT : (fun i => fe12Upd (fe12Upd (fe12Upd vals (j1 + 1) v1) (j2 + 1) v2)
              (j3 + 1) v3 (i + 1)) =
              fe12Upd (fe12Upd (fe12Upd (fun i => vals (i + 1)) j1 v1) j2 v2) j3 v3 := by
            funext i
            by_cases h3' : i = j3
            · subst h3'; simp [fe12Upd]
            · by_cases h2' : i = j2
              · subst h2'; simp [fe12Upd, h3']
              · by_cases h1' : i = j1
                · subst h1'; simp [fe12Upd, h2', h3']
                · simp [fe12Upd, h1', h2', h3']
          rw [hH, hT, hRest v1 v2 v3, fe12Arr_addr_succ, fe12Arr_addr_succ, fe12Arr_addr_succ]
          sep_perm

theorem fe12Arr_open1 {base : BitVec 32} {n j : Nat} {vals : Nat → Fe12} (hj : j < n) :
    ∃ rest : Mem 32 → Prop,
      fe12Arr base n vals = fe12Sep (base + BitVec.ofNat 32 (48 * j)) (vals j) ⋆ rest ∧
      (∀ v', fe12Sep (base + BitVec.ofNat 32 (48 * j)) v' ⋆ rest =
        fe12Arr base n (fe12Upd vals j v')) := by
  obtain ⟨rest, hR⟩ := fe12Arr_pull1 base n j vals hj
  refine ⟨rest, ?_, fun v' => (hR v').symm⟩
  have h := hR (vals j)
  rwa [fe12Upd_self_eq] at h

theorem fe12Arr_open2 {base : BitVec 32} {n dst src : Nat} {vals : Nat → Fe12}
    (h1 : dst < n) (h2 : src < n) (hne : dst ≠ src) :
    ∃ rest : Mem 32 → Prop,
      fe12Arr base n vals =
        fe12Sep (base + BitVec.ofNat 32 (48 * dst)) (vals dst) ⋆
          (fe12Sep (base + BitVec.ofNat 32 (48 * src)) (vals src) ⋆ rest) ∧
      (∀ v',
        fe12Sep (base + BitVec.ofNat 32 (48 * dst)) v' ⋆
          (fe12Sep (base + BitVec.ofNat 32 (48 * src)) (vals src) ⋆ rest) =
        fe12Arr base n (fe12Upd vals dst v')) := by
  obtain ⟨rest, hR⟩ := fe12Arr_pull2 base n dst src vals h1 h2 hne
  refine ⟨rest, ?_, fun v' => ?_⟩
  · have h := hR (vals dst) (vals src)
    rwa [fe12Upd_self_eq, fe12Upd_self_eq] at h
  · have h := hR v' (vals src)
    have hEq : fe12Upd (fe12Upd vals dst v') src (vals src) = fe12Upd vals dst v' := by
      funext i
      by_cases hs : i = src
      · subst hs; simp [fe12Upd, Ne.symm hne]
      · simp [fe12Upd, hs]
    rw [hEq] at h
    exact h.symm

theorem fe12Arr_open3 {base : BitVec 32} {n dst s1 s2 : Nat} {vals : Nat → Fe12}
    (h0 : dst < n) (h1 : s1 < n) (h2 : s2 < n)
    (h01 : dst ≠ s1) (h02 : dst ≠ s2) (h12 : s1 ≠ s2) :
    ∃ rest : Mem 32 → Prop,
      fe12Arr base n vals =
        fe12Sep (base + BitVec.ofNat 32 (48 * dst)) (vals dst) ⋆
          (fe12Sep (base + BitVec.ofNat 32 (48 * s1)) (vals s1) ⋆
            (fe12Sep (base + BitVec.ofNat 32 (48 * s2)) (vals s2) ⋆ rest)) ∧
      (∀ v',
        fe12Sep (base + BitVec.ofNat 32 (48 * dst)) v' ⋆
          (fe12Sep (base + BitVec.ofNat 32 (48 * s1)) (vals s1) ⋆
            (fe12Sep (base + BitVec.ofNat 32 (48 * s2)) (vals s2) ⋆ rest)) =
        fe12Arr base n (fe12Upd vals dst v')) := by
  obtain ⟨rest, hR⟩ := fe12Arr_pull3 base n dst s1 s2 vals h0 h1 h2 h01 h02 h12
  refine ⟨rest, ?_, fun v' => ?_⟩
  · have h := hR (vals dst) (vals s1) (vals s2)
    rwa [fe12Upd_self_eq, fe12Upd_self_eq, fe12Upd_self_eq] at h
  · have h := hR v' (vals s1) (vals s2)
    have hEq : fe12Upd (fe12Upd (fe12Upd vals dst v') s1 (vals s1)) s2 (vals s2) =
        fe12Upd vals dst v' := by
      funext i
      by_cases h2' : i = s2
      · subst h2'; simp [fe12Upd, Ne.symm h02]
      · by_cases h1' : i = s1
        · subst h1'; simp [fe12Upd, Ne.symm h01, h2']
        · simp [fe12Upd, h1', h2']
    rw [hEq] at h
    exact h.symm

/-! ## 2. Generic Stack-Frame Split/Merge for `(nCal, nPad, nSlots, nSave)` -/

theorem frameFe12Arr_split (sp : BitVec 32) (nCal nPad nSlots nSave : Nat)
    (ws : Nat → BitVec 32)
    (hGe : 4 * (nCal + (nPad + 12 * nSlots + nSave)) ≤ sp.toNat) :
    let spB := sp - BitVec.ofNat 32 (4 * (nPad + 12 * nSlots + nSave))
    stackSep sp (nCal + (nPad + 12 * nSlots + nSave)) ws =
      stackSep spB nCal ws ⋆
      ((P384Region.word spB nPad (fun i => ws (nCal + i))).asSep ⋆
      (fe12Arr (spB + BitVec.ofNat 32 (4 * nPad)) nSlots
        (fun j => wordsToFe12 (fun i => ws (nCal + nPad + 12 * j + i))) ⋆
      (P384Region.word (spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave
        (fun i => ws (nCal + nPad + 12 * nSlots + i))).asSep)) := by
  intro spB
  have hSubToNat : spB.toNat = sp.toNat - 4 * (nPad + 12 * nSlots + nSave) :=
    bv32_sub_toNat (by omega)
  have hSpBWrap : spB.toNat + 4 * (nPad + 12 * nSlots + nSave) ≤ 2 ^ 32 := by
    have := sp.isLt; omega
  rw [stackSep_split sp nCal (nPad + 12 * nSlots + nSave) ws hGe]
  dsimp only [spB]
  congr 1
  have hSp1 := wordRegion_split_add spB nPad (12 * nSlots + nSave)
    (fun i => ws (nCal + i)) (by omega)
  dsimp only [spB] at hSp1
  have hPadAdd : (spB + BitVec.ofNat 32 (4 * nPad)).toNat + 4 * (12 * nSlots + nSave) ≤ 2 ^ 32 := by
    by_cases h0 : 12 * nSlots + nSave = 0
    · rw [h0]; have := (spB + BitVec.ofNat 32 (4 * nPad)).isLt; omega
    · rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSp2 := wordRegion_split_add (spB + BitVec.ofNat 32 (4 * nPad)) (12 * nSlots) nSave
    (fun i => ws (nCal + (nPad + i))) hPadAdd
  dsimp only [spB] at hSp2
  have hAddrSave : (spB + BitVec.ofNat 32 (4 * nPad)) + BitVec.ofNat 32 (4 * (12 * nSlots)) =
      spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hSum : 4 * nPad + 4 * (12 * nSlots) = 4 * (nPad + 12 * nSlots) := by omega
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hSum]
  have hSp1' : (P384Region.word spB (nPad + 12 * nSlots + nSave) (fun i => ws (nCal + i))).asSep =
      (P384Region.word spB nPad (fun i => ws (nCal + i))).asSep ⋆
      (P384Region.word (spB + BitVec.ofNat 32 (4 * nPad)) (12 * nSlots + nSave)
        (fun i => ws (nCal + (nPad + i)))).asSep := by
    rw [show nPad + 12 * nSlots + nSave = nPad + (12 * nSlots + nSave) by omega]
    exact wordRegion_split_add spB nPad (12 * nSlots + nSave) (fun i => ws (nCal + i)) (by omega)
  dsimp only [spB] at hSp1'
  rw [hSp1']
  congr 1
  dsimp only [spB] at hPadAdd
  rw [hSp2, hAddrSave, wordRegion_eq_fe12Arr _ nSlots _ (by omega)]
  have hArrEq :
      fe12Arr (spB + BitVec.ofNat 32 (4 * nPad)) nSlots
        (fun j => wordsToFe12 (fun i => ws (nCal + (nPad + (12 * j + i))))) =
      fe12Arr (spB + BitVec.ofNat 32 (4 * nPad)) nSlots
        (fun j => wordsToFe12 (fun i => ws (nCal + nPad + 12 * j + i))) :=
    fe12Arr_congr (fun j _ => by
      funext k
      unfold wordsToFe12
      dsimp only
      congr 1
      omega)
  have hSvEq :
      (P384Region.word (spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave
        (fun i => ws (nCal + (nPad + (12 * nSlots + i))))).asSep =
      (P384Region.word (spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave
        (fun i => ws (nCal + nPad + 12 * nSlots + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  rw [hArrEq, hSvEq]

theorem frameFe12Arr_merge_exists {sp : BitVec 32} {nCal nPad nSlots nSave : Nat}
    {wsCal wPad wSv : Nat → BitVec 32} {vals : Nat → Fe12}
    {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hGe : 4 * (nCal + (nPad + 12 * nSlots + nSave)) ≤ sp.toNat)
    (hMem : dmem =⋆ stackSep (sp - BitVec.ofNat 32 (4 * (nPad + 12 * nSlots + nSave))) nCal wsCal ⋆
      ((P384Region.word (sp - BitVec.ofNat 32 (4 * (nPad + 12 * nSlots + nSave))) nPad wPad).asSep ⋆
      (fe12Arr (sp - BitVec.ofNat 32 (4 * (nPad + 12 * nSlots + nSave)) +
        BitVec.ofNat 32 (4 * nPad)) nSlots vals ⋆
      ((P384Region.word (sp - BitVec.ofNat 32 (4 * (nPad + 12 * nSlots + nSave)) +
        BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave wSv).asSep ⋆ frame)))) :
    ∃ wsSp', dmem =⋆ stackSep sp (nCal + (nPad + 12 * nSlots + nSave)) wsSp' ⋆ frame := by
  let spB := sp - BitVec.ofNat 32 (4 * (nPad + 12 * nSlots + nSave))
  have hSubToNat : spB.toNat = sp.toNat - 4 * (nPad + 12 * nSlots + nSave) :=
    bv32_sub_toNat (by omega)
  have hSpBWrap : spB.toNat + 4 * (nPad + 12 * nSlots + nSave) ≤ 2 ^ 32 := by
    have := sp.isLt; omega
  have hPadAdd : (spB + BitVec.ofNat 32 (4 * nPad)).toNat + 4 * (12 * nSlots + nSave) ≤ 2 ^ 32 := by
    by_cases h0 : 12 * nSlots + nSave = 0
    · rw [h0]; have := (spB + BitVec.ofNat 32 (4 * nPad)).isLt; omega
    · rw [bv32_add_toNat_of_le (by omega)]; omega
  let wArr : Nat → BitVec 32 := fun i => fe12Words (vals (i / 12)) (i % 12)
  let wFr : Nat → BitVec 32 := fun i =>
    if i < nPad then wPad i
    else if i < nPad + 12 * nSlots then wArr (i - nPad)
    else wSv (i - (nPad + 12 * nSlots))
  have hFr : (P384Region.word spB (nPad + 12 * nSlots + nSave) wFr).asSep =
      (P384Region.word spB nPad wPad).asSep ⋆
      (fe12Arr (spB + BitVec.ofNat 32 (4 * nPad)) nSlots vals ⋆
      (P384Region.word (spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave wSv).asSep) := by
    have hSp1 := wordRegion_split_add spB nPad (12 * nSlots + nSave) wFr (by omega)
    have hSp2 := wordRegion_split_add (spB + BitVec.ofNat 32 (4 * nPad)) (12 * nSlots) nSave
      (fun i => wFr (nPad + i)) hPadAdd
    have hAddrSave : (spB + BitVec.ofNat 32 (4 * nPad)) + BitVec.ofNat 32 (4 * (12 * nSlots)) =
        spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hSum : 4 * nPad + 4 * (12 * nSlots) = 4 * (nPad + 12 * nSlots) := by omega
      rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hSum]
    rw [show nPad + 12 * nSlots + nSave = nPad + (12 * nSlots + nSave) by omega, hSp1, hSp2,
      hAddrSave, fe12Arr_eq_wordRegion _ nSlots vals (by omega)]
    have hA : (P384Region.word spB nPad wFr).asSep = (P384Region.word spB nPad wPad).asSep :=
      wordRegion_congr (fun i hi => by dsimp only [wFr]; simp only [hi, ↓reduceIte])
    have hB : (P384Region.word (spB + BitVec.ofNat 32 (4 * nPad)) (12 * nSlots)
        (fun i => wFr (nPad + i))).asSep =
        (P384Region.word (spB + BitVec.ofNat 32 (4 * nPad)) (12 * nSlots) wArr).asSep :=
      wordRegion_congr (fun i hi => by
        dsimp only [wFr]
        simp only [show ¬(nPad + i < nPad) by omega, show nPad + i < nPad + 12 * nSlots by omega,
          ↓reduceIte]
        congr 1; omega)
    have hC : (P384Region.word (spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave
        (fun i => wFr (nPad + (12 * nSlots + i)))).asSep =
        (P384Region.word (spB + BitVec.ofNat 32 (4 * (nPad + 12 * nSlots))) nSave wSv).asSep :=
      wordRegion_congr (fun i _ => by
        dsimp only [wFr]
        simp only [show ¬(nPad + (12 * nSlots + i) < nPad) by omega,
          show ¬(nPad + (12 * nSlots + i) < nPad + 12 * nSlots) by omega, ↓reduceIte]
        congr 1; omega)
    rw [hA, hB, hC]
  have hAll : dmem =⋆ stackSep spB nCal wsCal ⋆
      ((P384Region.word spB (nPad + 12 * nSlots + nSave) wFr).asSep ⋆ frame) := by
    rw [hFr]
    dsimp only [spB]
    fperm
  exact stackSep_merge_exists (nCal := nCal) (nFrame := nPad + 12 * nSlots + nSave) hGe hAll

/-! ## 3. Straight-Line Arg-Setup + Call Combinators -/

private theorem callee_eq_of_pure {rf0 rf1 : RegFile 32} {regs1 : CryptoRegsV2}
    (hRegs : ∀ r, rf1.get r = (regs1.get r).eval)
    (hCal : p384CalleeOfSym regs1 = p384CalleeOfRf rf0) :
    p384CalleeOfRf rf1 = p384CalleeOfRf rf0 := by
  unfold p384CalleeOfSym at hCal
  unfold p384CalleeOfRf
  rw [hRegs .sp, hRegs .gp, hRegs .tp, hRegs .s0, hRegs .s1, hRegs .s2, hRegs .s3,
      hRegs .s4, hRegs .s5, hRegs .s6, hRegs .s7, hRegs .s8, hRegs .s9, hRegs .s10, hRegs .s11]
  exact hCal

/-- Execute a straight-line pure arg-setup trace `tr` (setting `a0, a1` and preserving all
callee-saved registers) followed by `AUIPC ra, hi; JALR lo(ra)` to `target`. -/
theorem p384Pure_then_call2 {tr : List (BitVec 32 × Nat × Operation)}
    {pc0 pcCall target : BitVec 32} {hi lo : Int64} {st0 : MachineState 32}
    {vA0 vA1 : BitVec 32}
    (hChk : p384CheckTrace tr)
    (hPc0 : st0.pc = p384Pc64 pc0)
    (hSym : Option.map
        (fun cs => (cs.mem, cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
          p384CalleeOfSym cs.regs))
        (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcCall, vA0, vA1, p384CalleeOfRf st0.data.regs))
    (hCallChk : p384CheckTrace [(pcCall, 4, .AUIPC .ra (.int64 hi)),
      (pcCall + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pcCall + (hi.toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32) &&&
        ~~~1#32 = target := by decide)
    (hTgtAl : target.toNat % 2 = 0 := by decide) :
    ∃ st1, P384SafeSteps (tr.length + 2) st0 st1 ∧
      st1.pc = p384Pc64 target ∧
      st1.data.regs.get .ra = pcCall + 8#32 ∧
      st1.data.regs.get .a0 = vA0 ∧
      st1.data.regs.get .a1 = vA1 ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem = st0.data.dmem := by
  have hSym' : Option.map
      (fun cs => (cs.mem, cs.pc,
        ((cs.regs.get .a0).eval, (cs.regs.get .a1).eval, p384CalleeOfSym cs.regs)))
      (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcCall, (vA0, vA1, p384CalleeOfRf st0.data.regs)) := hSym
  obtain ⟨regs1, st1a, hTr, hPc1a, hRegs1a, hOut, hDm1a⟩ :=
    p384Trace_pure_checkpoint hChk hPc0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
      (vA0, vA1, p384CalleeOfRf st0.data.regs) hSym'
  obtain ⟨st1, hCall, hPc1, hRa1, hRegs1b, hDm1b⟩ :=
    p384Step_call_at pcCall target hi lo hPc1a hCallChk hTgt hTgtAl
  refine ⟨st1, hTr.trans hCall, hPc1, hRa1,
    (hRegs1b .a0 (by decide)).trans ((hRegs1a .a0).trans (congrArg Prod.fst hOut)),
    (hRegs1b .a1 (by decide)).trans ((hRegs1a .a1).trans (congrArg (fun x => x.2.1) hOut)),
    p384AbiPreserved_of_calleeEq (by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1b)]
      exact callee_eq_of_pure hRegs1a (congrArg (fun x => x.2.2) hOut)),
    hDm1b.trans hDm1a⟩

/-- Execute a straight-line pure arg-setup trace `tr` (setting `a0, a1, a2` and preserving all
callee-saved registers) followed by `AUIPC ra, hi; JALR lo(ra)` to `target`. -/
theorem p384Pure_then_call3 {tr : List (BitVec 32 × Nat × Operation)}
    {pc0 pcCall target : BitVec 32} {hi lo : Int64} {st0 : MachineState 32}
    {vA0 vA1 vA2 : BitVec 32}
    (hChk : p384CheckTrace tr)
    (hPc0 : st0.pc = p384Pc64 pc0)
    (hSym : Option.map
        (fun cs => (cs.mem, cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
          (cs.regs.get .a2).eval, p384CalleeOfSym cs.regs))
        (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcCall, vA0, vA1, vA2, p384CalleeOfRf st0.data.regs))
    (hCallChk : p384CheckTrace [(pcCall, 4, .AUIPC .ra (.int64 hi)),
      (pcCall + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pcCall + (hi.toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32) &&&
        ~~~1#32 = target := by decide)
    (hTgtAl : target.toNat % 2 = 0 := by decide) :
    ∃ st1, P384SafeSteps (tr.length + 2) st0 st1 ∧
      st1.pc = p384Pc64 target ∧
      st1.data.regs.get .ra = pcCall + 8#32 ∧
      st1.data.regs.get .a0 = vA0 ∧
      st1.data.regs.get .a1 = vA1 ∧
      st1.data.regs.get .a2 = vA2 ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem = st0.data.dmem := by
  have hSym' : Option.map
      (fun cs => (cs.mem, cs.pc,
        ((cs.regs.get .a0).eval, (cs.regs.get .a1).eval, (cs.regs.get .a2).eval,
          p384CalleeOfSym cs.regs)))
      (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcCall, (vA0, vA1, vA2, p384CalleeOfRf st0.data.regs)) := hSym
  obtain ⟨regs1, st1a, hTr, hPc1a, hRegs1a, hOut, hDm1a⟩ :=
    p384Trace_pure_checkpoint hChk hPc0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (vA0, vA1, vA2, p384CalleeOfRf st0.data.regs) hSym'
  obtain ⟨st1, hCall, hPc1, hRa1, hRegs1b, hDm1b⟩ :=
    p384Step_call_at pcCall target hi lo hPc1a hCallChk hTgt hTgtAl
  refine ⟨st1, hTr.trans hCall, hPc1, hRa1,
    (hRegs1b .a0 (by decide)).trans ((hRegs1a .a0).trans (congrArg Prod.fst hOut)),
    (hRegs1b .a1 (by decide)).trans ((hRegs1a .a1).trans (congrArg (fun x => x.2.1) hOut)),
    (hRegs1b .a2 (by decide)).trans ((hRegs1a .a2).trans (congrArg (fun x => x.2.2.1) hOut)),
    p384AbiPreserved_of_calleeEq (by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1b)]
      exact callee_eq_of_pure hRegs1a (congrArg (fun x => x.2.2.2) hOut)),
    hDm1b.trans hDm1a⟩

/-- Execute a straight-line pure arg-setup trace `tr` (setting `a0` and preserving all
callee-saved registers) followed by `AUIPC ra, hi; JALR lo(ra)` to `target`. -/
theorem p384Pure_then_call1 {tr : List (BitVec 32 × Nat × Operation)}
    {pc0 pcCall target : BitVec 32} {hi lo : Int64} {st0 : MachineState 32}
    {vA0 : BitVec 32}
    (hChk : p384CheckTrace tr)
    (hPc0 : st0.pc = p384Pc64 pc0)
    (hSym : Option.map
        (fun cs => (cs.mem, cs.pc, (cs.regs.get .a0).eval, p384CalleeOfSym cs.regs))
        (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcCall, vA0, p384CalleeOfRf st0.data.regs))
    (hCallChk : p384CheckTrace [(pcCall, 4, .AUIPC .ra (.int64 hi)),
      (pcCall + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pcCall + (hi.toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32) &&&
        ~~~1#32 = target := by decide)
    (hTgtAl : target.toNat % 2 = 0 := by decide) :
    ∃ st1, P384SafeSteps (tr.length + 2) st0 st1 ∧
      st1.pc = p384Pc64 target ∧
      st1.data.regs.get .ra = pcCall + 8#32 ∧
      st1.data.regs.get .a0 = vA0 ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem = st0.data.dmem := by
  have hSym' : Option.map
      (fun cs => (cs.mem, cs.pc, ((cs.regs.get .a0).eval, p384CalleeOfSym cs.regs)))
      (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcCall, (vA0, p384CalleeOfRf st0.data.regs)) := hSym
  obtain ⟨regs1, st1a, hTr, hPc1a, hRegs1a, hOut, hDm1a⟩ :=
    p384Trace_pure_checkpoint hChk hPc0
      (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (vA0, p384CalleeOfRf st0.data.regs) hSym'
  obtain ⟨st1, hCall, hPc1, hRa1, hRegs1b, hDm1b⟩ :=
    p384Step_call_at pcCall target hi lo hPc1a hCallChk hTgt hTgtAl
  refine ⟨st1, hTr.trans hCall, hPc1, hRa1,
    (hRegs1b .a0 (by decide)).trans ((hRegs1a .a0).trans (congrArg Prod.fst hOut)),
    p384AbiPreserved_of_calleeEq (by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1b)]
      exact callee_eq_of_pure hRegs1a (congrArg Prod.snd hOut)),
    hDm1b.trans hDm1a⟩

/-- Helper to split `stackSep spB (nDrop + nUse)` into unused bottom words + callee `stackSep`. -/
theorem stackSep_borrow (spB : BitVec 32) (nDrop nUse : Nat) (ws : Nat → BitVec 32)
    (hGe : 4 * (nDrop + nUse) ≤ spB.toNat) :
    stackSep spB (nDrop + nUse) ws =
      stackSep (spB - BitVec.ofNat 32 (4 * nUse)) nDrop ws ⋆
      stackSep spB nUse (fun i => ws (nDrop + i)) := by
  have h := stackSep_split spB nDrop nUse ws hGe
  exact h

/-- Re-merge borrowed callee `stackSep` back into `stackSep spB (nDrop + nUse)`. -/
theorem stackSep_return {spB : BitVec 32} {nDrop nUse : Nat}
    {wsBot wsUse : Nat → BitVec 32} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hGe : 4 * (nDrop + nUse) ≤ spB.toNat)
    (hMem : dmem =⋆ stackSep (spB - BitVec.ofNat 32 (4 * nUse)) nDrop wsBot ⋆
      (stackSep spB nUse wsUse ⋆ frame)) :
    ∃ ws', dmem =⋆ stackSep spB (nDrop + nUse) ws' ⋆ frame :=
  stackSep_merge_exists (nCal := nDrop) (nFrame := nUse) hGe hMem

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
