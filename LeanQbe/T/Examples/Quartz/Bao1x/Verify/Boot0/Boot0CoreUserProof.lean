/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit
import LeanQbe.T.OpsLemmas

/-!
# O(5) SRAM+Branch Symbolic Executor & `Coreuser::set` Proof (`CoreUserBoot0Init`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CoreUserProof`)

Strictly `<= std3`, zero-`sorry` machine-code verification of Theorem 4
(`bao1xBoot0_coreUser_set_init`): full `1,314`-step execution of `Coreuser::set`
(`0x6000_2c08..0x6000_2c18` via `0x6000_7f3e..0x6000_81fe`) on `bao1x-boot0.img`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

@[expose] public section

/-- Generic O(depth) 4-way radix tree of optional values (`depth 5` = 1,024 SRAM bytes; `depth 3` =
32 regs). -/
inductive OptTree4 (α : Type) where
  | empty
  | leaf (val : Option α)
  | node4 (c0 c1 c2 c3 : OptTree4 α)
  deriving Repr, DecidableEq

def OptTree4.get {α : Type} : Nat → OptTree4 α → Nat → Option α
  | _, .empty, _ => none
  | _, .leaf v, _ => v
  | 0, .node4 c0 _ _ _, _ => OptTree4.get 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx =>
    let q := (idx >>> (2 * d)) &&& 3
    if q == 0 then OptTree4.get d c0 idx
    else if q == 1 then OptTree4.get d c1 idx
    else if q == 2 then OptTree4.get d c2 idx
    else OptTree4.get d c3 idx

def OptTree4.withChild0 {α : Type} (c1 c2 c3 : OptTree4 α) : OptTree4 α → OptTree4 α
  | .empty => .node4 .empty c1 c2 c3
  | .leaf v => .node4 (.leaf v) c1 c2 c3
  | .node4 a b c d => .node4 (.node4 a b c d) c1 c2 c3

def OptTree4.withChild1 {α : Type} (c0 c2 c3 : OptTree4 α) : OptTree4 α → OptTree4 α
  | .empty => .node4 c0 .empty c2 c3
  | .leaf v => .node4 c0 (.leaf v) c2 c3
  | .node4 a b c d => .node4 c0 (.node4 a b c d) c2 c3

def OptTree4.withChild2 {α : Type} (c0 c1 c3 : OptTree4 α) : OptTree4 α → OptTree4 α
  | .empty => .node4 c0 c1 .empty c3
  | .leaf v => .node4 c0 c1 (.leaf v) c3
  | .node4 a b c d => .node4 c0 c1 (.node4 a b c d) c3

def OptTree4.withChild3 {α : Type} (c0 c1 c2 : OptTree4 α) : OptTree4 α → OptTree4 α
  | .empty => .node4 c0 c1 c2 .empty
  | .leaf v => .node4 c0 c1 c2 (.leaf v)
  | .node4 a b c d => .node4 c0 c1 c2 (.node4 a b c d)

private theorem OptTree4.withChild0_eq {α : Type} (c0 c1 c2 c3 : OptTree4 α) :
    OptTree4.withChild0 c1 c2 c3 c0 = .node4 c0 c1 c2 c3 := by cases c0 <;> rfl
private theorem OptTree4.withChild1_eq {α : Type} (c0 c1 c2 c3 : OptTree4 α) :
    OptTree4.withChild1 c0 c2 c3 c1 = .node4 c0 c1 c2 c3 := by cases c1 <;> rfl
private theorem OptTree4.withChild2_eq {α : Type} (c0 c1 c2 c3 : OptTree4 α) :
    OptTree4.withChild2 c0 c1 c3 c2 = .node4 c0 c1 c2 c3 := by cases c2 <;> rfl
private theorem OptTree4.withChild3_eq {α : Type} (c0 c1 c2 c3 : OptTree4 α) :
    OptTree4.withChild3 c0 c1 c2 c3 = .node4 c0 c1 c2 c3 := by cases c3 <;> rfl

def OptTree4.set {α : Type} : Nat → OptTree4 α → Nat → Option α → OptTree4 α
  | 0, _, _, v => .leaf v
  | d + 1, t, idx, v =>
    let (c0, c1, c2, c3) := match t with
      | .node4 a b c e => (a, b, c, e)
      | .leaf b => (.leaf b, .leaf b, .leaf b, .leaf b)
      | .empty => (.empty, .empty, .empty, .empty)
    let q := (idx >>> (2 * d)) &&& 3
    if q == 0 then OptTree4.withChild0 c1 c2 c3 (OptTree4.set d c0 idx v)
    else if q == 1 then OptTree4.withChild1 c0 c2 c3 (OptTree4.set d c1 idx v)
    else if q == 2 then OptTree4.withChild2 c0 c1 c3 (OptTree4.set d c2 idx v)
    else OptTree4.withChild3 c0 c1 c2 (OptTree4.set d c3 idx v)

private theorem optTree4_set_succ {α : Type} (d : Nat) (t : OptTree4 α) (idx : Nat) (v : Option α) :
    OptTree4.set (d + 1) t idx v =
      let (c0, c1, c2, c3) := match t with
        | .node4 a b c e => (a, b, c, e)
        | .leaf b => (.leaf b, .leaf b, .leaf b, .leaf b)
        | .empty => (.empty, .empty, .empty, .empty)
      let q := (idx >>> (2 * d)) &&& 3
      if q == 0 then .node4 (OptTree4.set d c0 idx v) c1 c2 c3
      else if q == 1 then .node4 c0 (OptTree4.set d c1 idx v) c2 c3
      else if q == 2 then .node4 c0 c1 (OptTree4.set d c2 idx v) c3
      else .node4 c0 c1 c2 (OptTree4.set d c3 idx v) := by
  conv => lhs; unfold OptTree4.set
  dsimp only
  rw [OptTree4.withChild0_eq, OptTree4.withChild1_eq, OptTree4.withChild2_eq,
    OptTree4.withChild3_eq]

private theorem optTree4_get_set_same {α : Type} :
    ∀ (d : Nat) (t : OptTree4 α) (idx : Nat) (v : Option α),
      (OptTree4.set d t idx v).get d idx = v
  | 0, _, _, _ => rfl
  | d + 1, t, idx, v => by
    rw [optTree4_set_succ]; dsimp only
    by_cases h0 : ((idx >>> (2 * d)) &&& 3) == 0
    · simp only [h0, ↓reduceIte, OptTree4.get]; exact optTree4_get_set_same d _ idx v
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : ((idx >>> (2 * d)) &&& 3) == 1
      · simp only [h1, ↓reduceIte, OptTree4.get, h0, Bool.false_eq_true]
        exact optTree4_get_set_same d _ idx v
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ((idx >>> (2 * d)) &&& 3) == 2
        · simp only [h2, ↓reduceIte, OptTree4.get, h0, h1, Bool.false_eq_true]
          exact optTree4_get_set_same d _ idx v
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, OptTree4.get, h0, h1]
          exact optTree4_get_set_same d _ idx v

private theorem optTree4_get_mod {α : Type} :
    ∀ (k : Nat) (u : OptTree4 α) (x y : Nat),
      x % 4 ^ k = y % 4 ^ k → u.get k x = u.get k y
  | 0, u, _, _, _ => by cases u <;> rfl
  | k + 1, u, x, y, hxy => by
    have hP : 2 ^ (2 * k) = 4 ^ k := by rw [Nat.pow_mul]
    have h4k : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
    have hQeq : ((x >>> (2 * k)) &&& 3) = ((y >>> (2 * k)) &&& 3) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hP,
          Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.and_two_pow_sub_one_eq_mod _ 2]
      rw [h4k] at hxy
      have hDiv : ∀ n : Nat, (n / 4 ^ k) % 4 = (n % (4 ^ k * 4)) / 4 ^ k := fun n => by
        rw [Nat.mod_mul_right_div_self]
      rw [hDiv x, hDiv y, hxy]
    have hDvd : 4 ^ k ∣ 4 ^ (k + 1) := ⟨4, h4k⟩
    have hMod : x % 4 ^ k = y % 4 ^ k := by
      rw [← Nat.mod_mod_of_dvd x hDvd, ← Nat.mod_mod_of_dvd y hDvd, hxy]
    cases u with
    | empty | leaf _ => rfl
    | node4 a0 a1 a2 a3 =>
      unfold OptTree4.get; dsimp only; rw [hQeq]
      by_cases h0 : ((y >>> (2 * k)) &&& 3) == 0
      · simp only [h0, ↓reduceIte]; exact optTree4_get_mod k a0 x y hMod
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ((y >>> (2 * k)) &&& 3) == 1
        · simp only [h1, ↓reduceIte]; exact optTree4_get_mod k a1 x y hMod
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ((y >>> (2 * k)) &&& 3) == 2
          · simp only [h2, ↓reduceIte]; exact optTree4_get_mod k a2 x y hMod
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact optTree4_get_mod k a3 x y hMod

private theorem optTree4_set_mod {α : Type} (v : Option α) :
    ∀ (k : Nat) (u : OptTree4 α) (x y z w : Nat),
      x % 4 ^ k = y % 4 ^ k → z % 4 ^ k = w % 4 ^ k →
      (OptTree4.set k u x v).get k z = (OptTree4.set k u y v).get k w
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, u, x, y, z, w, hxy, hzw => by
    have hP : 2 ^ (2 * k) = 4 ^ k := by rw [Nat.pow_mul]
    have h4k : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
    have hQ : ∀ a b : Nat, a % 4 ^ (k + 1) = b % 4 ^ (k + 1) →
        ((a >>> (2 * k)) &&& 3) = ((b >>> (2 * k)) &&& 3) := by
      intro a b hab
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hP,
          Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.and_two_pow_sub_one_eq_mod _ 2]
      rw [h4k] at hab
      have hDiv : ∀ n : Nat, (n / 4 ^ k) % 4 = (n % (4 ^ k * 4)) / 4 ^ k := fun n => by
        rw [Nat.mod_mul_right_div_self]
      rw [hDiv a, hDiv b, hab]
    have hDvd : 4 ^ k ∣ 4 ^ (k + 1) := ⟨4, h4k⟩
    have hxy' : x % 4 ^ k = y % 4 ^ k := by
      rw [← Nat.mod_mod_of_dvd x hDvd, ← Nat.mod_mod_of_dvd y hDvd, hxy]
    have hzw' : z % 4 ^ k = w % 4 ^ k := by
      rw [← Nat.mod_mod_of_dvd z hDvd, ← Nat.mod_mod_of_dvd w hDvd, hzw]
    have hStep4 : ∀ (c0 c1 c2 c3 : OptTree4 α),
        (let q := (x >>> (2 * k)) &&& 3
         if q == 0 then OptTree4.node4 (OptTree4.set k c0 x v) c1 c2 c3
         else if q == 1 then OptTree4.node4 c0 (OptTree4.set k c1 x v) c2 c3
         else if q == 2 then OptTree4.node4 c0 c1 (OptTree4.set k c2 x v) c3
         else OptTree4.node4 c0 c1 c2 (OptTree4.set k c3 x v)).get (k + 1) z =
        (let q := (y >>> (2 * k)) &&& 3
         if q == 0 then OptTree4.node4 (OptTree4.set k c0 y v) c1 c2 c3
         else if q == 1 then OptTree4.node4 c0 (OptTree4.set k c1 y v) c2 c3
         else if q == 2 then OptTree4.node4 c0 c1 (OptTree4.set k c2 y v) c3
         else OptTree4.node4 c0 c1 c2 (OptTree4.set k c3 y v)).get (k + 1) w := by
      intro c0 c1 c2 c3
      dsimp only; rw [hQ x y hxy]
      by_cases h0 : ((y >>> (2 * k)) &&& 3) == 0
      · simp only [h0, ↓reduceIte, OptTree4.get]; rw [hQ z w hzw]
        by_cases g0 : ((w >>> (2 * k)) &&& 3) == 0
        · simp only [g0, ↓reduceIte]; exact optTree4_set_mod v k c0 x y z w hxy' hzw'
        · simp only [g0, Bool.false_eq_true, ↓reduceIte]
          by_cases g1 : ((w >>> (2 * k)) &&& 3) == 1
          · simp only [g1, ↓reduceIte]; exact optTree4_get_mod k c1 z w hzw'
          · simp only [g1, Bool.false_eq_true, ↓reduceIte]
            by_cases g2 : ((w >>> (2 * k)) &&& 3) == 2
            · simp only [g2, ↓reduceIte]; exact optTree4_get_mod k c2 z w hzw'
            · simp only [g2, Bool.false_eq_true, ↓reduceIte]; exact optTree4_get_mod k c3 z w hzw'
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ((y >>> (2 * k)) &&& 3) == 1
        · simp only [h1, ↓reduceIte, OptTree4.get]; rw [hQ z w hzw]
          by_cases g0 : ((w >>> (2 * k)) &&& 3) == 0
          · simp only [g0, ↓reduceIte]; exact optTree4_get_mod k c0 z w hzw'
          · simp only [g0, Bool.false_eq_true, ↓reduceIte]
            by_cases g1 : ((w >>> (2 * k)) &&& 3) == 1
            · simp only [g1, ↓reduceIte]; exact optTree4_set_mod v k c1 x y z w hxy' hzw'
            · simp only [g1, Bool.false_eq_true, ↓reduceIte]
              by_cases g2 : ((w >>> (2 * k)) &&& 3) == 2
              · simp only [g2, ↓reduceIte]; exact optTree4_get_mod k c2 z w hzw'
              · simp only [g2, Bool.false_eq_true, ↓reduceIte]; exact optTree4_get_mod k c3 z w hzw'
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ((y >>> (2 * k)) &&& 3) == 2
          · simp only [h2, ↓reduceIte, OptTree4.get]; rw [hQ z w hzw]
            by_cases g0 : ((w >>> (2 * k)) &&& 3) == 0
            · simp only [g0, ↓reduceIte]; exact optTree4_get_mod k c0 z w hzw'
            · simp only [g0, Bool.false_eq_true, ↓reduceIte]
              by_cases g1 : ((w >>> (2 * k)) &&& 3) == 1
              · simp only [g1, ↓reduceIte]; exact optTree4_get_mod k c1 z w hzw'
              · simp only [g1, Bool.false_eq_true, ↓reduceIte]
                by_cases g2 : ((w >>> (2 * k)) &&& 3) == 2
                · simp only [g2, ↓reduceIte]; exact optTree4_set_mod v k c2 x y z w hxy' hzw'
                · simp only [g2, Bool.false_eq_true, ↓reduceIte]
                  exact optTree4_get_mod k c3 z w hzw'
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, OptTree4.get]; rw [hQ z w hzw]
            by_cases g0 : ((w >>> (2 * k)) &&& 3) == 0
            · simp only [g0, ↓reduceIte]; exact optTree4_get_mod k c0 z w hzw'
            · simp only [g0, Bool.false_eq_true, ↓reduceIte]
              by_cases g1 : ((w >>> (2 * k)) &&& 3) == 1
              · simp only [g1, ↓reduceIte]; exact optTree4_get_mod k c1 z w hzw'
              · simp only [g1, Bool.false_eq_true, ↓reduceIte]
                by_cases g2 : ((w >>> (2 * k)) &&& 3) == 2
                · simp only [g2, ↓reduceIte]; exact optTree4_get_mod k c2 z w hzw'
                · simp only [g2, Bool.false_eq_true, ↓reduceIte]
                  exact optTree4_set_mod v k c3 x y z w hxy' hzw'
    cases u with
    | empty => rw [optTree4_set_succ, optTree4_set_succ]; exact hStep4 .empty .empty .empty .empty
    | leaf b =>
      rw [optTree4_set_succ, optTree4_set_succ]
      exact hStep4 (.leaf b) (.leaf b) (.leaf b) (.leaf b)
    | node4 a0 a1 a2 a3 => rw [optTree4_set_succ, optTree4_set_succ]; exact hStep4 a0 a1 a2 a3

private theorem optTree4_get_set_ne {α : Type} :
    ∀ (d : Nat) (t : OptTree4 α) (i j : Nat) (v : Option α),
      i < 4 ^ d → j < 4 ^ d → i ≠ j →
      (OptTree4.set d t i v).get d j = t.get d j
  | 0, _, i, j, _, hi, hj, hne => by omega
  | d + 1, t, i, j, v, hi, hj, hne => by
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hPow2 : 2 ^ (2 * d) = 4 ^ d := by rw [Nat.pow_mul]
    have hShiftEq : ∀ a : Nat, a < 4 ^ (d + 1) → ((a >>> (2 * d)) &&& 3) = a / 4 ^ d := by
      intro a ha
      rw [Nat.shiftRight_eq_div_pow, hPow2]
      have hq : a / 4 ^ d < 4 := by rw [h4] at ha; exact Nat.div_lt_of_lt_mul (by omega)
      have hAnd : (a / 4 ^ d) &&& 3 = (a / 4 ^ d) % 4 :=
        Nat.and_two_pow_sub_one_eq_mod (a / 4 ^ d) 2
      rw [hAnd, Nat.mod_eq_of_lt hq]
    have hqi := hShiftEq i hi
    have hqj := hShiftEq j hj
    have hqiLt : i / 4 ^ d < 4 := by rw [h4] at hi; exact Nat.div_lt_of_lt_mul (by omega)
    have hqjLt : j / 4 ^ d < 4 := by rw [h4] at hj; exact Nat.div_lt_of_lt_mul (by omega)
    have hModNe : i / 4 ^ d = j / 4 ^ d → i % 4 ^ d ≠ j % 4 ^ d := by
      intro hdiv hmod; apply hne
      have h1 : i = 4 ^ d * (i / 4 ^ d) + i % 4 ^ d := (Nat.div_add_mod i (4 ^ d)).symm
      have h2 : j = 4 ^ d * (j / 4 ^ d) + j % 4 ^ d := (Nat.div_add_mod j (4 ^ d)).symm
      rw [h1, h2, hdiv, hmod]
    have hChild : ∀ (u : OptTree4 α), i / 4 ^ d = j / 4 ^ d →
        (OptTree4.set d u i v).get d j = u.get d j := by
      intro u hdiv
      rw [optTree4_set_mod v d u i (i % 4 ^ d) j (j % 4 ^ d) (Nat.mod_mod i _).symm
        (Nat.mod_mod j _).symm,
          optTree4_get_set_ne d u (i % 4 ^ d) (j % 4 ^ d) v
            (Nat.mod_lt i (Nat.pow_pos (by decide))) (Nat.mod_lt j (Nat.pow_pos (by decide)))
              (hModNe hdiv),
          ← optTree4_get_mod d u j (j % 4 ^ d) (Nat.mod_mod j _).symm]
    have hNode : ∀ (c0 c1 c2 c3 : OptTree4 α),
        (OptTree4.set (d + 1) (.node4 c0 c1 c2 c3) i v).get (d + 1) j =
        (OptTree4.node4 c0 c1 c2 c3).get (d + 1) j := by
      intro c0 c1 c2 c3
      rw [optTree4_set_succ]; dsimp only; rw [hqi]
      by_cases h0 : (i / 4 ^ d) == 0
      · have hi0 : i / 4 ^ d = 0 := beq_iff_eq.mp h0
        simp only [h0, ↓reduceIte, OptTree4.get, hqj]
        by_cases g0 : (j / 4 ^ d) == 0
        · simp only [g0, ↓reduceIte]; exact hChild c0 (hi0.trans (beq_iff_eq.mp g0).symm)
        · simp only [g0, Bool.false_eq_true, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (i / 4 ^ d) == 1
        · have hi1 : i / 4 ^ d = 1 := beq_iff_eq.mp h1
          simp only [h1, ↓reduceIte, OptTree4.get, hqj]
          by_cases g0 : (j / 4 ^ d) == 0
          · simp only [g0, ↓reduceIte]
          · simp only [g0, Bool.false_eq_true, ↓reduceIte]
            by_cases g1 : (j / 4 ^ d) == 1
            · simp only [g1, ↓reduceIte]; exact hChild c1 (hi1.trans (beq_iff_eq.mp g1).symm)
            · simp only [g1, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (i / 4 ^ d) == 2
          · have hi2 : i / 4 ^ d = 2 := beq_iff_eq.mp h2
            simp only [h2, ↓reduceIte, OptTree4.get, hqj]
            by_cases g0 : (j / 4 ^ d) == 0
            · simp only [g0, ↓reduceIte]
            · simp only [g0, Bool.false_eq_true, ↓reduceIte]
              by_cases g1 : (j / 4 ^ d) == 1
              · simp only [g1, ↓reduceIte]
              · simp only [g1, Bool.false_eq_true, ↓reduceIte]
                by_cases g2 : (j / 4 ^ d) == 2
                · simp only [g2, ↓reduceIte]; exact hChild c2 (hi2.trans (beq_iff_eq.mp g2).symm)
                · simp only [g2, Bool.false_eq_true, ↓reduceIte]
          · have hi3 : i / 4 ^ d = 3 := by
              have n0 : i / 4 ^ d ≠ 0 := fun e => h0 (beq_iff_eq.mpr e)
              have n1 : i / 4 ^ d ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
              have n2 : i / 4 ^ d ≠ 2 := fun e => h2 (beq_iff_eq.mpr e)
              omega
            simp only [h2, Bool.false_eq_true, ↓reduceIte, OptTree4.get, hqj]
            by_cases g0 : (j / 4 ^ d) == 0
            · simp only [g0, ↓reduceIte]
            · simp only [g0, Bool.false_eq_true, ↓reduceIte]
              by_cases g1 : (j / 4 ^ d) == 1
              · simp only [g1, ↓reduceIte]
              · simp only [g1, Bool.false_eq_true, ↓reduceIte]
                by_cases g2 : (j / 4 ^ d) == 2
                · simp only [g2, ↓reduceIte]
                · have hj3 : j / 4 ^ d = 3 := by
                    have n0 : j / 4 ^ d ≠ 0 := fun e => g0 (beq_iff_eq.mpr e)
                    have n1 : j / 4 ^ d ≠ 1 := fun e => g1 (beq_iff_eq.mpr e)
                    have n2 : j / 4 ^ d ≠ 2 := fun e => g2 (beq_iff_eq.mpr e)
                    omega
                  simp only [g2, Bool.false_eq_true, ↓reduceIte]
                  exact hChild c3 (hi3.trans hj3.symm)
    cases t with
    | node4 c0 c1 c2 c3 => exact hNode c0 c1 c2 c3
    | empty =>
      have hEq := hNode .empty .empty .empty .empty
      have hGetEmpty : (OptTree4.node4 (α := α) .empty .empty .empty .empty).get (d + 1) j = none :=
        by
        unfold OptTree4.get; dsimp only
        by_cases g0 : ((j >>> (2 * d)) &&& 3) == 0
        · simp only [g0, ↓reduceIte]; cases d <;> rfl
        · simp only [g0, Bool.false_eq_true, ↓reduceIte]
          by_cases g1 : ((j >>> (2 * d)) &&& 3) == 1
          · simp only [g1, ↓reduceIte]; cases d <;> rfl
          · simp only [g1, Bool.false_eq_true, ↓reduceIte]
            by_cases g2 : ((j >>> (2 * d)) &&& 3) == 2
            · simp only [g2, ↓reduceIte]; cases d <;> rfl
            · simp only [g2, Bool.false_eq_true, ↓reduceIte]; cases d <;> rfl
      have hSetSame : OptTree4.set (d + 1) (OptTree4.empty (α := α)) i v =
          OptTree4.set (d + 1) (.node4 .empty .empty .empty .empty) i v := rfl
      rw [hSetSame, hEq, hGetEmpty]; rfl
    | leaf b =>
      have hEq := hNode (.leaf b) (.leaf b) (.leaf b) (.leaf b)
      have hGetLeaf : ∀ (k : Nat) (x : Nat), (OptTree4.leaf b).get k x = b := fun k x => by
        cases k <;> rfl
      have hGetN : (OptTree4.node4 (.leaf b) (.leaf b) (.leaf b) (.leaf b)).get (d + 1) j = b := by
        unfold OptTree4.get; dsimp only
        by_cases g0 : ((j >>> (2 * d)) &&& 3) == 0
        · simp only [g0, ↓reduceIte, hGetLeaf]
        · simp only [g0, Bool.false_eq_true, ↓reduceIte]
          by_cases g1 : ((j >>> (2 * d)) &&& 3) == 1
          · simp only [g1, ↓reduceIte, hGetLeaf]
          · simp only [g1, Bool.false_eq_true, ↓reduceIte]
            by_cases g2 : ((j >>> (2 * d)) &&& 3) == 2
            · simp only [g2, ↓reduceIte, hGetLeaf]
            · simp only [g2, Bool.false_eq_true, ↓reduceIte, hGetLeaf]
      have hSetSame : OptTree4.set (d + 1) (OptTree4.leaf b) i v =
          OptTree4.set (d + 1) (.node4 (.leaf b) (.leaf b) (.leaf b) (.leaf b)) i v := rfl
      rw [hSetSame, hEq, hGetN]; rfl

/-- Bijective index `0..31` for `Kraken.RISCV.Reg` (for O(3) `OptTree4` register file!). -/
def regIdx : Reg → Nat
  | .x0  => 0  | .x1  => 1  | .x2  => 2  | .x3  => 3  | .x4  => 4  | .x5  => 5  | .x6  =>
    6  | .x7  => 7
  | .x8  => 8  | .x9  => 9  | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 =>
    14 | .x15 => 15
  | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 =>
    22 | .x23 => 23
  | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 =>
    30 | .x31 => 31

def regOfIdx : Nat → Reg
  | 0  => .x0  | 1  => .x1  | 2  => .x2  | 3  => .x3  | 4  => .x4  | 5  => .x5  | 6  => .x6  | 7  =>
    .x7
  | 8  => .x8  | 9  => .x9  | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13 | 14 => .x14 | 15 =>
    .x15
  | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20 | 21 => .x21 | 22 => .x22 | 23 =>
    .x23
  | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27 | 28 => .x28 | 29 => .x29 | 30 => .x30 | _  =>
    .x31

private theorem regOfIdx_regIdx (r : Reg) : regOfIdx (regIdx r) = r := by cases r <;> rfl
private theorem regIdx_lt (r : Reg) : regIdx r < 4 ^ 3 := by cases r <;> decide
private theorem regIdx_inj {r1 r2 : Reg} (h : regIdx r1 = regIdx r2) : r1 = r2 := by
  have := congrArg regOfIdx h; rwa [regOfIdx_regIdx, regOfIdx_regIdx] at this

abbrev FastRegs := OptTree4 (BitVec 32)

def FastRegs.empty : FastRegs := OptTree4.empty

def FastRegs.get (fr : FastRegs) (r : Reg) : Option (BitVec 32) :=
  if regIdx r == 0 then some 0#32 else OptTree4.get 3 fr (regIdx r)

def FastRegs.set (fr : FastRegs) (r : Reg) (v : Option (BitVec 32)) : FastRegs :=
  if regIdx r == 0 then fr else OptTree4.set 3 fr (regIdx r) v

def FastRegs.agrees (fr : FastRegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (v : BitVec 32), fr.get r = some v → rf.get r = v

private theorem FastRegs.empty_agrees (rf : RegFile 32) : FastRegs.empty.agrees rf := by
  intro r v h; unfold FastRegs.get FastRegs.empty at h
  by_cases h0 : (regIdx r == 0) = true
  · have hr : r = .x0 := regIdx_inj (beq_iff_eq.mp h0)
    subst hr; simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h0, OptTree4.get] at h; cases h

private theorem FastRegs.set_agrees {fr : FastRegs} {rf : RegFile 32}
    (hA : fr.agrees rf) (r : Reg) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    (fr.set r sv).agrees (rf.set r v) := by
  intro r' x hx
  by_cases h0 : r' = .x0
  · subst h0; unfold FastRegs.get at hx
    have hz : (regIdx Reg.x0 == 0) = true := rfl
    simp only [hz, ↓reduceIte, Option.some.injEq] at hx; subst hx
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [regFile_get_set_ne rf r .x0 hr]; rfl
  · have h0b : (regIdx r' == 0) = false := beq_false_of_ne (fun e => h0 (regIdx_inj e))
    by_cases he : r' = r
    · subst he; unfold FastRegs.get FastRegs.set at hx
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, optTree4_get_set_same] at hx
      rw [regFile_get_set_eq rf r' h0, ← hv x hx]
    · have hOldF : (fr.set r sv).get r' = fr.get r' := by
        unfold FastRegs.get FastRegs.set
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : r = .x0
        · subst hr0; rfl
        · have hr0b : (regIdx r == 0) = false := beq_false_of_ne (fun e => hr0 (regIdx_inj e))
          simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
          exact optTree4_get_set_ne 3 fr (regIdx r) (regIdx r') sv (regIdx_lt r) (regIdx_lt r')
            (fun h => he (regIdx_inj h).symm)
      rw [hOldF] at hx
      rw [regFile_get_set_ne rf r r' (Ne.symm he)]
      exact hA r' x hx

private theorem FastRegs.set_agrees_same {fr : FastRegs} {rf : RegFile 32} (r : Reg) (v : BitVec 32)
    (hA : fr.agrees rf) (hrv : rf.get r = v) :
    (fr.set r (some v)).agrees rf := by
  have h1 := FastRegs.set_agrees hA r v (some v) (fun _ h => (Option.some.inj h).symm)
  intro r' x hx
  have h2 := h1 r' x hx
  by_cases he : r' = r
  · subst he
    by_cases h0 : r' = .x0
    · subst h0; rw [← h2]; rfl
    · rw [regFile_get_set_eq rf r' h0] at h2; exact hrv.trans h2
  · rw [regFile_get_set_ne rf r r' (Ne.symm he)] at h2; exact h2

/-- Convert `FastRegs` to `SymRegs` (for delegating to `Boot0VerifierCore.symExecAlu`). -/
def FastRegs.toSym (fr : FastRegs) : SymRegs := fun r => fr.get r

/-- O(5) SRAM byte-window operations on `[frameBase, frameBase + 1024)`. -/
abbrev FastSram := OptTree4 UInt8

def fastSramSetBytes (t : FastSram) (off : Nat) : List (Option UInt8) → FastSram
  | [] => t
  | b :: bs => fastSramSetBytes (t.set 5 off b) (off + 1) bs

def fastSramSetWord32 (t : FastSram) (off : Nat) (v : Option (BitVec 32)) : FastSram :=
  match v with
  | some x => fastSramSetBytes t off ((Int.toBytes 4 x.toInt).map some)
  | none   => fastSramSetBytes t off [none, none, none, none]

def fastSramGetWord32 (t : FastSram) (off : Nat) : Option (BitVec 32) :=
  match t.get 5 off, t.get 5 (off + 1), t.get 5 (off + 2), t.get 5 (off + 3) with
  | some b0, some b1, some b2, some b3 => some (BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]))
  | _, _, _, _ => none

/-- Agreement of `FastSram` with `dmem` on `[frameBase, frameBase + 1024)`. -/
def FastSram.agrees (base : BitVec 32) (t : FastSram) (dmem : Mem 32) : Prop :=
  ∀ (off : Nat) (b : UInt8), off < 1024 → t.get 5 off = some b →
    dmem.get? (base + BitVec.ofNat 32 off) = some b

private theorem fastSram_agrees_empty (base : BitVec 32) (dmem : Mem 32) :
    FastSram.agrees base .empty dmem := by
  intro _ _ _ h; cases h

private theorem fastSram_agrees_set_byte {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    (hSpanBase : InSramSpan base 1024)
    (hA : FastSram.agrees base t dmem)
    {off : Nat} (hoff : off < 1024) (v : BitVec 8) (sv : Option UInt8)
    (hv : ∀ b, sv = some b → b = (Int.toBytes 1 v.toInt)[0]'(by simp [Int.toBytes_length])) :
    FastSram.agrees base (t.set 5 off sv) (Mem.storeInt dmem (base +
      BitVec.ofNat 32 off) 1 v.toInt) := by
  intro j b hj hget
  have h1024 : 1024 = 4 ^ 5 := by decide
  rw [LeanQbe.T.mem_storeInt_def]
  have hlen : (Int.toBytes 1 v.toInt).length ≤ 2 ^ 32 := by rw [Int.toBytes_length]; decide
  by_cases he : j = off
  · subst he
    rw [optTree4_get_set_same] at hget
    have hb := hv b hget
    have hIn := storeBytes_get?_inside (m := dmem) (a := base + BitVec.ofNat 32 j)
      (bs := Int.toBytes 1 v.toInt) hlen (i := 0) (by simp [Int.toBytes_length])
    simpa [hb] using hIn
  · rw [optTree4_get_set_ne 5 t off j sv (by omega) (by omega) (Ne.symm he)] at hget
    rw [storeBytes_get?_outside hlen]
    · exact hA j b hj hget
    · intro idx hidx heq
      rw [Int.toBytes_length] at hidx
      have hidx0 : idx = 0 := by omega
      subst hidx0
      simp only [BitVec.add_zero] at heq
      have hTo := congrArg BitVec.toNat heq
      have hNW1 : base.toNat + j < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      have hNW2 : base.toNat + off < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      rw [bv32_add_ofNat_toNat hNW1, bv32_add_ofNat_toNat hNW2] at hTo
      omega

private theorem list_len4_exists {α : Type} {l : List α} (h : l.length = 4) :
    ∃ b0 b1 b2 b3, l = [b0, b1, b2, b3] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, rfl⟩

private theorem fastSram_agrees_set_word32 {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    (hSpanBase : InSramSpan base 1024)
    (hA : FastSram.agrees base t dmem)
    {off : Nat} (hoff : off + 4 ≤ 1024) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    FastSram.agrees base (fastSramSetWord32 t off sv)
      (Mem.storeInt dmem (base + BitVec.ofNat 32 off) 4 v.toInt) := by
  intro j b hj hget
  rw [LeanQbe.T.mem_storeInt_def]
  have hlen4 : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
  have hlen : (Int.toBytes 4 v.toInt).length ≤ 2 ^ 32 := by omega
  have h4p : 4 ^ 5 = 1024 := by decide
  by_cases hIn : off ≤ j ∧ j < off + 4
  · have hOffEq : base + BitVec.ofNat 32 j = (base + BitVec.ofNat 32 off) +
      BitVec.ofNat 32 (j - off) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hOffEq, storeBytes_get?_inside hlen (by omega)]
    cases sv with
    | none =>
      simp only [fastSramSetWord32, fastSramSetBytes] at hget
      have h0123 : j = off ∨ j = off + 1 ∨ j = off + 2 ∨ j = off + 3 := by omega
      rcases h0123 with hj0 | hj1 | hj2 | hj3
      · rw [hj0] at hget
        rw [optTree4_get_set_ne 5 _ (off+3) off _ (by omega) (by omega) (by omega),
            optTree4_get_set_ne 5 _ (off+2) off _ (by omega) (by omega) (by omega),
            optTree4_get_set_ne 5 _ (off+1) off _ (by omega) (by omega) (by omega),
            optTree4_get_set_same] at hget; cases hget
      · rw [hj1] at hget
        rw [optTree4_get_set_ne 5 _ (off+3) (off+1) _ (by omega) (by omega) (by omega),
            optTree4_get_set_ne 5 _ (off+2) (off+1) _ (by omega) (by omega) (by omega),
            optTree4_get_set_same] at hget; cases hget
      · rw [hj2] at hget
        rw [optTree4_get_set_ne 5 _ (off+3) (off+2) _ (by omega) (by omega) (by omega),
            optTree4_get_set_same] at hget; cases hget
      · rw [hj3] at hget
        rw [optTree4_get_set_same] at hget; cases hget
    | some x =>
      have hxv := hv x rfl; subst hxv
      obtain ⟨b0, b1, b2, b3, hBs⟩ := list_len4_exists hlen4
      simp only [fastSramSetWord32, hBs, List.map_cons, List.map_nil, fastSramSetBytes] at hget
      have h0123 : j = off ∨ j = off + 1 ∨ j = off + 2 ∨ j = off + 3 := by omega
      rcases h0123 with hj0 | hj1 | hj2 | hj3
      · rw [hj0] at hget
        rw [optTree4_get_set_ne 5 _ (off+3) off _ (by omega) (by omega) (by omega),
            optTree4_get_set_ne 5 _ (off+2) off _ (by omega) (by omega) (by omega),
            optTree4_get_set_ne 5 _ (off+1) off _ (by omega) (by omega) (by omega),
            optTree4_get_set_same] at hget
        injection hget with hb; subst hb
        have hEl : (Int.toBytes 4 x.toInt)[j - off]? = some b0 := by
          rw [hBs, hj0, Nat.sub_self]; rfl
        rwa [List.getElem?_eq_getElem (by omega)] at hEl
      · rw [hj1] at hget
        rw [optTree4_get_set_ne 5 _ (off+3) (off+1) _ (by omega) (by omega) (by omega),
            optTree4_get_set_ne 5 _ (off+2) (off+1) _ (by omega) (by omega) (by omega),
            optTree4_get_set_same] at hget
        injection hget with hb; subst hb
        have hEl : (Int.toBytes 4 x.toInt)[j - off]? = some b1 := by
          rw [hBs, hj1, Nat.add_sub_cancel_left]; rfl
        rwa [List.getElem?_eq_getElem (by omega)] at hEl
      · rw [hj2] at hget
        rw [optTree4_get_set_ne 5 _ (off+3) (off+2) _ (by omega) (by omega) (by omega),
            optTree4_get_set_same] at hget
        injection hget with hb; subst hb
        have hEl : (Int.toBytes 4 x.toInt)[j - off]? = some b2 := by
          rw [hBs, hj2, Nat.add_sub_cancel_left]; rfl
        rwa [List.getElem?_eq_getElem (by omega)] at hEl
      · rw [hj3] at hget
        rw [optTree4_get_set_same] at hget
        injection hget with hb; subst hb
        have hEl : (Int.toBytes 4 x.toInt)[j - off]? = some b3 := by
          rw [hBs, hj3, Nat.add_sub_cancel_left]; rfl
        rwa [List.getElem?_eq_getElem (by omega)] at hEl
  · have hOut : ∀ idx < (Int.toBytes 4 v.toInt).length,
        base + BitVec.ofNat 32 j ≠ (base + BitVec.ofNat 32 off) + BitVec.ofNat 32 idx := by
      intro idx hidx heq
      rw [hlen4] at hidx
      have hTo := congrArg BitVec.toNat heq
      have hNW1 : base.toNat + j < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      have hNW2 : base.toNat + (off + idx) < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat hNW1,
        bv32_add_ofNat_toNat hNW2] at hTo
      omega
    rw [storeBytes_get?_outside hlen hOut]
    have hSet4Ne : ∀ (a0 a1 a2 a3 : Option UInt8),
        (fastSramSetBytes t off [a0, a1, a2, a3]).get 5 j = t.get 5 j := by
      intro a0 a1 a2 a3
      simp only [fastSramSetBytes]
      rw [optTree4_get_set_ne 5 _ (off+3) j _ (by omega) (by omega) (by omega),
          optTree4_get_set_ne 5 _ (off+2) j _ (by omega) (by omega) (by omega),
          optTree4_get_set_ne 5 _ (off+1) j _ (by omega) (by omega) (by omega),
          optTree4_get_set_ne 5 _ off j _ (by omega) (by omega) (by omega)]
    cases sv with
    | none =>
      simp only [fastSramSetWord32] at hget; rw [hSet4Ne] at hget; exact hA j b hj hget
    | some x =>
      have hxv := hv x rfl; subst hxv
      obtain ⟨b0, b1, b2, b3, hBs⟩ := list_len4_exists hlen4
      simp only [fastSramSetWord32, hBs, List.map_cons, List.map_nil] at hget
      rw [hSet4Ne] at hget; exact hA j b hj hget

private theorem fastSram_getWord32_sound {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    (hA : FastSram.agrees base t dmem) {off : Nat} (hoff : off + 4 ≤ 1024)
    {x : BitVec 32} (hGet : fastSramGetWord32 t off = some x) :
    ∃ raw : Int, Mem.loadInt dmem (base + BitVec.ofNat 32 off) 4 = some raw ∧
      BitVec.ofInt 32 raw = x := by
  unfold fastSramGetWord32 at hGet
  cases h0 : t.get 5 off with
  | none => rw [h0] at hGet; cases hGet
  | some b0 =>
    cases h1 : t.get 5 (off + 1) with
    | none => rw [h0, h1] at hGet; cases hGet
    | some b1 =>
      cases h2 : t.get 5 (off + 2) with
      | none => rw [h0, h1, h2] at hGet; cases hGet
      | some b2 =>
        cases h3 : t.get 5 (off + 3) with
        | none => rw [h0, h1, h2, h3] at hGet; cases hGet
        | some b3 =>
          rw [h0, h1, h2, h3] at hGet
          injection hGet with hx
          have hAll : ∀ (i : Nat) (hi : i < ([b0, b1, b2, b3] : List UInt8).length),
              dmem.get? ((base + BitVec.ofNat 32 off) + BitVec.ofNat 32 i) =
                some ([b0, b1, b2, b3])[i] := by
            intro i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have h0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
            rcases h0123 with rfl | rfl | rfl | rfl
            · simp only [Nat.add_zero]; exact hA off b0 (by omega) h0
            · exact hA (off + 1) b1 (by omega) h1
            · exact hA (off + 2) b2 (by omega) h2
            · exact hA (off + 3) b3 (by omega) h3
          have hLb : Mem.loadBytes dmem (base + BitVec.ofNat 32 off) 4 = some [b0, b1, b2, b3] :=
            mem_loadBytes_eq_some_of_get? hAll
          refine ⟨Int.ofBytes [b0, b1, b2, b3], ?_, hx⟩
          rw [LeanQbe.T.mem_loadInt_def, hLb]; rfl

/-- O(5) SRAM + Branch + M0/M1 Symbolic State for `Coreuser::set` (zero closure blowup!). -/
structure SramSymState where
  frameBase   : BitVec 32
  pc          : BitVec 32
  regs        : FastRegs
  sram        : FastSram := .empty
  emitted     : List (MmioEvent 32) := []
  anyWrites32 : List (BitVec 32) := []

def SramSymState.matches (sym : SramSymState) (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 sym.pc ∧
  sym.regs.agrees st.mach.data.regs ∧
  FastSram.agrees sym.frameBase sym.sram st.mach.data.dmem

def optBin32 (f : BitVec 32 → BitVec 32 → BitVec 32) :
    Option (BitVec 32) → Option (BitVec 32) → Option (BitVec 32)
  | some a, some b => some (f a b)
  | _, _           => none

/-- Single symbolic step on `SramSymState` (handles ALU, JAL, JALR, branches, M0/M1 SW/LW,
Boot0 ROM LW/LBU, and SRAM `[frameBase, frameBase + 1024)` SW/SB/LW/LBU!). -/
def sramSymExecOp (r8 : Nat → UInt8) (r32 : Nat → BitVec 32)
    (sz : Nat) (op : Operation) (sym : SramSymState) : Option SramSymState :=
  let nextPc := sym.pc + BitVec.ofNat 32 sz
  let r := sym.regs
  let fb := sym.frameBase
  match op with
  | .LUI rd (.int64 imm) =>
    some { sym with pc := nextPc, regs := r.set rd (some ((imm.toBitVec.setWidth 32) <<< 12)) }
  | .AUIPC rd (.int64 imm) =>
    some { sym with
      pc := nextPc
      regs := r.set rd (some (sym.pc + ((imm.toBitVec.setWidth 32) <<< 12))) }
  | .JAL rd (.int64 imm) =>
    let dst := sym.pc + imm.toBitVec.setWidth 32
    if dst.toNat % 2 = 0 then some { sym with pc := dst, regs := r.set rd (some nextPc) } else none
  | .JALR rd rs1 (.int64 imm) =>
    match r.get rs1 with
    | some base =>
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      if dst.toNat % 2 =
        0 then some { sym with pc := dst, regs := r.set rd (some nextPc) } else none
    | none => none
  | .BEQ r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with
    | some a, some b =>
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if a == b then (if dst.toNat % 2 = 0 then some { sym with pc := dst } else none)
      else some { sym with pc := nextPc }
    | _, _ => none
  | .BNE r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with
    | some a, some b =>
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if a != b then (if dst.toNat % 2 = 0 then some { sym with pc := dst } else none)
      else some { sym with pc := nextPc }
    | _, _ => none
  | .BLTU r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with
    | some a, some b =>
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if a.ult b then (if dst.toNat % 2 = 0 then some { sym with pc := dst } else none)
      else some { sym with pc := nextPc }
    | _, _ => none
  | .BGEU r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with
    | some a, some b =>
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if !a.ult b then (if dst.toNat % 2 = 0 then some { sym with pc := dst } else none)
      else some { sym with pc := nextPc }
    | _, _ => none
  | .ADDI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· + imm.toBitVec.setWidth 32)) }
  | .XORI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· ^^^ imm.toBitVec.setWidth 32)) }
  | .ORI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· ||| imm.toBitVec.setWidth 32)) }
  | .ANDI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· &&& imm.toBitVec.setWidth 32)) }
  | .SLLI rd rs1 sh =>
    if sh < 32 then
      some { sym with
        pc := nextPc, regs := r.set rd ((r.get rs1).map (fun (x : BitVec 32) => x <<< sh)) }
    else none
  | .ADD rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin32 (· + ·) (r.get rs1) (r.get rs2)) }
  | .SUB rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin32 (· - ·) (r.get rs1) (r.get rs2)) }
  | .SLL rd rs1 rs2 =>
    some { sym with
      pc := nextPc
      regs := r.set rd (optBin32 (fun a b => a <<< (b.toNat % 32)) (r.get rs1) (r.get rs2)) }
  | .OR rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin32 (· ||| ·) (r.get rs1) (r.get rs2)) }
  | .AND rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin32 (· &&& ·) (r.get rs1) (r.get rs2)) }
  | .SW rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W32 addr then
        if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
          let em' := match r.get rs2 with
            | some v => sym.emitted ++ [.write addr v 32]
            | none   => sym.emitted
          let aw' := if addr ∈ sym.anyWrites32 then sym.anyWrites32 else addr :: sym.anyWrites32
          some { sym with pc := nextPc, emitted := em', anyWrites32 := aw' }
        else if fb.toNat ≤ addr.toNat ∧ addr.toNat + 4 ≤ fb.toNat + 1024 then
          let off := addr.toNat - fb.toNat
          some { sym with pc := nextPc, sram := fastSramSetWord32 sym.sram off (r.get rs2) }
        else none
      else none
    | none => none
  | .SB rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if fb.toNat ≤ addr.toNat ∧ addr.toNat + 1 ≤ fb.toNat + 1024 then
        let off := addr.toNat - fb.toNat
        let sv : Option UInt8 := (r.get rs2).map (fun v => (v.setWidth 8).toNat.toUInt8)
        some { sym with pc := nextPc, sram := sym.sram.set 5 off sv }
      else none
    | none => none
  | .LW rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W32 addr then
        if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
          some { sym with pc := nextPc, regs := r.set rd none }
        else if BOOT0_START.toNat ≤ addr.toNat ∧
          addr.toNat + 4 ≤ BOOT0_START.toNat + bao1xBoot0Size then
          some { sym with
            pc := nextPc
            regs := r.set rd (some (r32 (addr.toNat - BOOT0_START.toNat))) }
        else if fb.toNat ≤ addr.toNat ∧ addr.toNat + 4 ≤ fb.toNat + 1024 then
          let off := addr.toNat - fb.toNat
          some { sym with pc := nextPc, regs := r.set rd (fastSramGetWord32 sym.sram off) }
        else none
      else none
    | none => none
  | .LBU rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if BOOT0_START.toNat ≤ addr.toNat ∧ addr.toNat < BOOT0_START.toNat + bao1xBoot0Size then
        some { sym with
          pc := nextPc
          regs := r.set rd (some ((r8 (addr.toNat - BOOT0_START.toNat)).toBitVec.zeroExtend 32)) }
      else if fb.toNat ≤ addr.toNat ∧ addr.toNat + 1 ≤ fb.toNat + 1024 then
        let off := addr.toNat - fb.toNat
        some { sym with
          pc := nextPc
          regs := r.set rd ((sym.sram.get 5 off).map (fun b => b.toBitVec.zeroExtend 32)) }
      else none
    | none => none
  | _ => none

def sramSymStep (sym : SramSymState) : Option SramSymState :=
  match boot0FetchDecode sym.pc with
  | none => none
  | some (sz, ⟨op⟩) => sramSymExecOp boot0ByteAt boot0U32At sz op sym

def sramSymSteps : Nat → SramSymState → Option SramSymState
  | 0, sym     => some sym
  | n + 1, sym =>
    match sramSymStep sym with
    | none      => none
    | some sym' => sramSymSteps n sym'

private theorem fastRegs_optMap {f : BitVec 32 →
  BitVec 32} {oa : Option (BitVec 32)} {a : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) : ∀ y, oa.map f = some y → y = f a := by
  intro y hy; cases oa with
  | none => cases hy
  | some x => simp only [Option.map_some, Option.some.injEq] at hy; rw [← hy, ha x rfl]

private theorem fastRegs_optBin {f : BitVec 32 → BitVec 32 → BitVec 32}
    {oa ob : Option (BitVec 32)} {a b : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) (hb : ∀ x, ob = some x → x = b) :
    ∀ y, optBin32 f oa ob = some y → y = f a b := by
  intro y hy; cases oa with
  | none => cases hy
  | some x1 =>
    cases ob with
    | none => cases hy
    | some x2 => simp only [optBin32, Option.some.injEq] at hy; rw [← hy, ha x1 rfl, hb x2 rfl]

private theorem int_toBytes1_get0 (v : BitVec 32) :
    (Int.toBytes 1 (v.setWidth 8).toInt)[0]'(by simp [Int.toBytes_length]) =
      (v.setWidth 8).toNat.toUInt8 := by
  have h1 : (Int.toBytes 1 (v.setWidth 8).toInt) = [((v.setWidth 8).toInt.take 8).toNat.toUInt8] :=
    rfl
  simp only [h1, List.getElem_cons_zero]
  congr 1
  unfold Int.take
  have hlt := (v.setWidth 8).isLt
  have htoInt : (v.setWidth 8).toInt =
      if (v.setWidth 8).toNat < 128 then ((v.setWidth 8).toNat : Int)
      else ((v.setWidth 8).toNat : Int) - 256 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [htoInt]; split <;> omega

private theorem sramSymStep_sound_mem (env : MmioEnv 32) {sym sym' : SramSymState}
  {st : MmioState 32}
    {sz : Nat} {op : Operation}
    (hSpanBase : InSramSpan sym.frameBase 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hAny : ∀ a ∈ sym.anyWrites32, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode sym.pc = some (sz, ⟨op⟩))
    (hMemOp : match op with | .SW _ _ | .SB _ _ | .LW _ _ | .LBU _ _ => True | _ => False)
    (hStep : sramSymExecOp boot0ByteAt boot0U32At sz op sym = some sym') :
    sym'.frameBase = sym.frameBase ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted ∧
      (∀ a ∈ sym'.anyWrites32, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32)) := by
  unfold sramSymExecOp at hStep
  cases op with
  | SW rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        split at hStep
        · rename_i hAl
          have hRsB := hMatch.2.1 breg base hB
          split at hStep
          · -- M0/M1 SW
            rename_i hApB; injection hStep with hEq; subst hEq
            have hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1 := by
              rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
              · exact Or.inl (beq_iff_eq.mp h0)
              · exact Or.inr (beq_iff_eq.mp h1)
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_mmio_sw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
                (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hAl hAp
            refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
              ⟨[_], hL'⟩, ?_, ?_⟩
            · rw [hL']
              cases hRs2 : sym.regs.get rs2 with
              | none => exact hasOrderedMmio_cons_head _ hOrd
              | some v =>
                have hv := hMatch.2.1 rs2 v hRs2
                rw [hv]; exact hasOrderedMmio_snoc_new _ hOrd (MmioLogExtends.refl _)
            · intro a ha; rw [hL']
              change a ∈
                (if addr ∈ sym.anyWrites32 then sym.anyWrites32 else addr :: sym.anyWrites32) at ha
              split at ha
              · obtain ⟨v, hv⟩ := hAny a ha; exact ⟨v, List.mem_cons_of_mem _ hv⟩
              · rcases List.mem_cons.mp ha with rfl | hTail
                · exact ⟨st.mach.data.regs.get rs2, List.mem_cons_self ..⟩
                · obtain ⟨v, hv⟩ := hAny a hTail; exact ⟨v, List.mem_cons_of_mem _ hv⟩
          · split at hStep
            · -- SRAM SW inside `[frameBase, frameBase + 1024)`
              rename_i hInWin; injection hStep with hEq; subst hEq
              have hSb1 : SRAM_BASE.toNat ≤ sym.frameBase.toNat := hSpanBase.1
              have hSb2 : sym.frameBase.toNat + 1024 ≤ SRAM_TOP.toNat := hSpanBase.2
              have hIn1 : sym.frameBase.toNat ≤ addr.toNat := hInWin.1
              have hIn2 : addr.toNat + 4 ≤ sym.frameBase.toNat + 1024 := hInWin.2
              have hSpanAddr : InSramSpan addr 4 := ⟨by omega, by omega⟩
              have hAddrEq : sym.frameBase +
                BitVec.ofNat 32 (addr.toNat - sym.frameBase.toNat) = addr := by
                apply BitVec.eq_of_toNat_eq
                have hNW : sym.frameBase.toNat + (addr.toNat - sym.frameBase.toNat) < 2 ^ 32 := by
                  have := sram_top_lt_pow32; omega
                rw [bv32_add_ofNat_toNat hNW, Nat.add_sub_of_le hIn1]
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd (addr := addr)
                  (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hAl hSpanAddr
              have hAgr' : FastSram.agrees sym.frameBase
                  (fastSramSetWord32 sym.sram (addr.toNat - sym.frameBase.toNat) (sym.regs.get rs2))
                  st'.mach.data.dmem := by
                have hStepA :=
                  fastSram_agrees_set_word32 hSpanBase hMatch.2.2 (off :=
                    addr.toNat - sym.frameBase.toNat)
                  (by omega) (st.mach.data.regs.get rs2)
                  (sym.regs.get rs2) (fun x hx => (hMatch.2.1 rs2 x hx).symm)
                rw [hAddrEq] at hStepA; rw [hD']; exact hStepA
              exact ⟨rfl, st', hS, hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpanAddr _,
                hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 4 (by decide) _,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, hAgr'⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                by rw [hL']; exact hAny⟩
            · cases hStep
        · cases hStep
    | _ => cases hStep
  | SB rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        split at hStep
        · rename_i hInWin; injection hStep with hEq; subst hEq
          have hRsB := hMatch.2.1 breg base hB
          have hSb1 : SRAM_BASE.toNat ≤ sym.frameBase.toNat := hSpanBase.1
          have hSb2 : sym.frameBase.toNat + 1024 ≤ SRAM_TOP.toNat := hSpanBase.2
          have hIn1 : sym.frameBase.toNat ≤ addr.toNat := hInWin.1
          have hIn2 : addr.toNat + 1 ≤ sym.frameBase.toNat + 1024 := hInWin.2
          have hSpanAddr : InSramSpan addr 1 := ⟨by omega, by omega⟩
          have hAddrEq : sym.frameBase +
            BitVec.ofNat 32 (addr.toNat - sym.frameBase.toNat) = addr := by
            apply BitVec.eq_of_toNat_eq
            have hNW : sym.frameBase.toNat + (addr.toNat - sym.frameBase.toNat) < 2 ^ 32 := by
              have := sram_top_lt_pow32; omega
            rw [bv32_add_ofNat_toNat hNW, Nat.add_sub_of_le hIn1]
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_sram_sb_ex (env := env) hSram hMatch.1 hd (addr := addr)
              (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hSpanAddr
          have hAgr' : FastSram.agrees sym.frameBase
              (sym.sram.set 5 (addr.toNat - sym.frameBase.toNat) ((sym.regs.get rs2).map (fun v =>
                (v.setWidth 8).toNat.toUInt8)))
              st'.mach.data.dmem := by
            have hStepA : FastSram.agrees sym.frameBase
                (sym.sram.set 5 (addr.toNat - sym.frameBase.toNat) ((sym.regs.get rs2).map (fun v =>
                  (v.setWidth 8).toNat.toUInt8)))
                (Mem.storeInt st.mach.data.dmem (sym.frameBase +
                  BitVec.ofNat 32 (addr.toNat - sym.frameBase.toNat)) 1
                  ((st.mach.data.regs.get rs2).setWidth 8).toInt) := by
              refine fastSram_agrees_set_byte hSpanBase hMatch.2.2 (off :=
                addr.toNat - sym.frameBase.toNat)
                (by omega) ((st.mach.data.regs.get rs2).setWidth 8) _ ?_
              intro b hb
              cases hRs2 : sym.regs.get rs2 with
              | none => rw [hRs2] at hb; cases hb
              | some x =>
                rw [hRs2] at hb; simp only [Option.map_some, Option.some.injEq] at hb
                rw [← hb, ← hMatch.2.1 rs2 x hRs2, int_toBytes1_get0]
            rw [hAddrEq] at hStepA; rw [hD']; exact hStepA
          exact ⟨rfl, st', hS, hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpanAddr _,
            hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 1 (by decide) _,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc', by rw [hR']; exact hMatch.2.1, hAgr'⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
            by rw [hL']; exact hAny⟩
        · cases hStep
    | _ => cases hStep
  | LW rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        split at hStep
        · rename_i hAl
          have hRsB := hMatch.2.1 breg base hB
          split at hStep
          · -- M0/M1 LW
            rename_i hApB; injection hStep with hEq; subst hEq
            have hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1 := by
              rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
              · exact Or.inl (beq_iff_eq.mp h0)
              · exact Or.inr (beq_iff_eq.mp h1)
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_mmio_lw_ex (env := env) hLayout hMatch.1 hd (addr :=
                addr) (by rw [hRsB]) hAl hAp
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc',
                by rw [hR']; exact FastRegs.set_agrees hMatch.2.1 rd _ none (fun _ h => by cases h),
               hD'.symm ▸ hMatch.2.2⟩,
              ⟨[_], hL'⟩, by rw [hL']; exact hasOrderedMmio_cons_head _ hOrd,
              fun a ha => by
                rw [hL']; obtain ⟨v, hv⟩ := hAny a ha
                exact ⟨v, List.mem_cons_of_mem _ hv⟩⟩
          · split at hStep
            · -- Boot0 ROM LW
              rename_i hRom; injection hStep with hEq; subst hEq
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_rom_lw_ex (env := env) hLayout hMatch.1 hd (addr :=
                  addr) (by rw [hRsB]) hAl hRom.1 hRom.2
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc',
                  (by rw [hR']
                      exact FastRegs.set_agrees hMatch.2.1 rd _ _
                        (fun _ h => (Option.some.inj h).symm)),
                 hD'.symm ▸ hMatch.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                by rw [hL']; exact hAny⟩
            · split at hStep
              · -- SRAM LW inside `[frameBase, frameBase + 1024)`
                rename_i hInWin; injection hStep with hEq; subst hEq
                have hSb1 : SRAM_BASE.toNat ≤ sym.frameBase.toNat := hSpanBase.1
                have hSb2 : sym.frameBase.toNat + 1024 ≤ SRAM_TOP.toNat := hSpanBase.2
                have hIn1 : sym.frameBase.toNat ≤ addr.toNat := hInWin.1
                have hIn2 : addr.toNat + 4 ≤ sym.frameBase.toNat + 1024 := hInWin.2
                have hSpanAddr : InSramSpan addr 4 := ⟨by omega, by omega⟩
                have hAddrEq : sym.frameBase +
                  BitVec.ofNat 32 (addr.toNat - sym.frameBase.toNat) = addr := by
                  apply BitVec.eq_of_toNat_eq
                  have hNW : sym.frameBase.toNat + (addr.toNat - sym.frameBase.toNat) < 2 ^ 32 := by
                    have := sram_top_lt_pow32; omega
                  rw [bv32_add_ofNat_toNat hNW, Nat.add_sub_of_le hIn1]
                obtain ⟨raw, hRaw⟩ := sram_loadInt_isSome hSram hSpanAddr
                obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                  boot0Step_mem_lw_ex (env := env) hMatch.1 hd (addr := addr) (raw :=
                    raw) (by rw [hRsB]) hAl hRaw
                have hSv : ∀ x,
                  fastSramGetWord32 sym.sram (addr.toNat - sym.frameBase.toNat) = some x →
                    x = BitVec.ofInt 32 raw := by
                  intro x hx
                  obtain ⟨raw', hRaw', hEqX⟩ :=
                    fastSram_getWord32_sound hMatch.2.2 (off :=
                      addr.toNat - sym.frameBase.toNat) (by omega) hx
                  rw [hAddrEq, hRaw] at hRaw'
                  injection hRaw' with hRR; rw [← hEqX, hRR]
                exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                  by rw [hC']; exact IrqCsrsEq.refl _,
                  ⟨hPc', by rw [hR']; exact FastRegs.set_agrees hMatch.2.1 rd _ _ hSv,
                    hD'.symm ▸ hMatch.2.2⟩,
                  by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                  by rw [hL']; exact hAny⟩
              · cases hStep
        · cases hStep
    | _ => cases hStep
  | LBU rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        have hRsB := hMatch.2.1 breg base hB
        split at hStep
        · -- Boot0 ROM LBU
          rename_i hRom; injection hStep with hEq; subst hEq
          have hRom1 : BOOT0_START.toNat ≤ addr.toNat := hRom.1
          have hRom2 : addr.toNat < BOOT0_START.toNat + bao1xBoot0Size := hRom.2
          have hAddrEq : BOOT0_START + BitVec.ofNat 32 (addr.toNat - BOOT0_START.toNat) = addr := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hlt := addr.isLt
            have hsub : (addr.toNat - BOOT0_START.toNat) % 2 ^ 32 =
              addr.toNat - BOOT0_START.toNat :=
              Nat.mod_eq_of_lt (by omega)
            rw [hsub, Nat.add_sub_of_le hRom1, Nat.mod_eq_of_lt hlt]
          have hLd0 := hLayout.2.1 (addr.toNat - BOOT0_START.toNat) (by omega)
          rw [hAddrEq] at hLd0
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_mem_lbu_ex (env := env) hMatch.1 hd (addr := addr) (by rw [hRsB]) hLd0
          exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc',
              (by rw [hR']
                  exact FastRegs.set_agrees hMatch.2.1 rd _ _
                    (fun _ h => (Option.some.inj h).symm)),
             hD'.symm ▸ hMatch.2.2⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
            by rw [hL']; exact hAny⟩
        · split at hStep
          · -- SRAM LBU inside `[frameBase, frameBase + 1024)`
            rename_i hInWin; injection hStep with hEq; subst hEq
            have hSb1 : SRAM_BASE.toNat ≤ sym.frameBase.toNat := hSpanBase.1
            have hSb2 : sym.frameBase.toNat + 1024 ≤ SRAM_TOP.toNat := hSpanBase.2
            have hIn1 : sym.frameBase.toNat ≤ addr.toNat := hInWin.1
            have hIn2 : addr.toNat + 1 ≤ sym.frameBase.toNat + 1024 := hInWin.2
            have hSpanAddr : InSramSpan addr 1 := ⟨by omega, by omega⟩
            have hAddrEq : sym.frameBase +
              BitVec.ofNat 32 (addr.toNat - sym.frameBase.toNat) = addr := by
              apply BitVec.eq_of_toNat_eq
              have hNW : sym.frameBase.toNat + (addr.toNat - sym.frameBase.toNat) < 2 ^ 32 := by
                have := sram_top_lt_pow32; omega
              rw [bv32_add_ofNat_toNat hNW, Nat.add_sub_of_le hIn1]
            obtain ⟨b, hb⟩ := hSram addr hSpanAddr.1 (by have := hSpanAddr.2; omega)
            have hLb : Mem.loadBytes st.mach.data.dmem addr 1 = some [b] := by
              rw [LeanQbe.T.mem_loadBytes_def]
              simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hb,
                List.mapM_cons, id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
                  Option.bind_some]
            have hLd : Mem.loadInt st.mach.data.dmem addr 1 = some (b.toNat : Int) := by
              rw [LeanQbe.T.mem_loadInt_def, hLb]; simp [Int.ofBytes]
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_mem_lbu_ex (env := env) hMatch.1 hd (addr := addr) (by rw [hRsB]) hLd
            have hSv : ∀ x,
              (sym.sram.get 5 (addr.toNat - sym.frameBase.toNat)).map (fun y =>
                y.toBitVec.zeroExtend 32) = some x →
                x = b.toBitVec.zeroExtend 32 := by
              intro x hx
              cases hg : sym.sram.get 5 (addr.toNat - sym.frameBase.toNat) with
              | none => rw [hg] at hx; cases hx
              | some b' =>
                rw [hg] at hx; simp only [Option.map_some, Option.some.injEq] at hx
                have hb' := hMatch.2.2 (addr.toNat - sym.frameBase.toNat) b' (by omega) hg
                rw [hAddrEq, hb] at hb'; injection hb' with hbb; rw [← hx, hbb]
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', by rw [hR']; exact FastRegs.set_agrees hMatch.2.1 rd _ _ hSv,
                hD'.symm ▸ hMatch.2.2⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
              by rw [hL']; exact hAny⟩
          · cases hStep
    | _ => cases hStep
  | _ => exact False.elim hMemOp

private theorem sramSymStep_sound (env : MmioEnv 32) {sym sym' : SramSymState} {st : MmioState 32}
    (hSpanBase : InSramSpan sym.frameBase 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hAny : ∀ a ∈ sym.anyWrites32, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hStep : sramSymStep sym = some sym') :
    sym'.frameBase = sym.frameBase ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted ∧
      (∀ a ∈ sym'.anyWrites32, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32)) := by
  unfold sramSymStep at hStep
  cases hd : boot0FetchDecode sym.pc with
  | none => rw [hd] at hStep; cases hStep
  | some pair =>
    rcases pair with ⟨sz, ⟨op⟩⟩
    rw [hd] at hStep
    -- Helper for pure ALU register update step
    have hPure : ∀ (rd : Reg) (v : BitVec 32) (sv : Option (BitVec 32)),
        (∀ x, sv = some x → x = v) →
        sym' = { sym with pc := sym.pc + BitVec.ofNat 32 sz, regs := sym.regs.set rd sv } →
        (∀ uCause, evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 sym.pc⟩
          st.tick st.mmioLog
          (execDecoded bao1xCfg
            ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
              pc64 sym.pc⟩
            sz ⟨op⟩ .done) uCause =
          some (⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd v
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, st.mmioLog)) →
        sym'.frameBase = sym.frameBase ∧
        ∃ st', Boot0Step env st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
          SramMapped st'.mach.data.dmem ∧
          IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧ sym'.matches st' ∧
          MmioLogExtends st.mmioLog st'.mmioLog ∧ HasOrderedMmio st'.mmioLog sym'.emitted ∧
          (∀ a ∈ sym'.anyWrites32, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32)) := by
      intro rd v sv hv hEq hEv; subst hEq
      exact ⟨rfl, _, boot0Step_of_eval hMatch.1 hd hEv, hLayout, hSram, IrqCsrsEq.refl _,
        ⟨rfl, FastRegs.set_agrees hMatch.2.1 rd v sv hv, hMatch.2.2⟩,
        MmioLogExtends.refl _, hOrd, hAny⟩
    unfold sramSymExecOp at hStep
    cases op with
    | LUI rd imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd ((i.toBitVec.setWidth 32) <<< 12) _ (fun _ h =>
          (Option.some.inj h).symm) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
        have hSe : ((i.toBitVec.setWidth 32) <<< 12).signExtend 32 =
          (i.toBitVec.setWidth 32) <<< 12 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
        rw [hSe, pc64_add_nat']
      | _ => cases hStep
    | AUIPC rd imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd (sym.pc + ((i.toBitVec.setWidth 32) <<< 12)) _ (fun _ h =>
          (Option.some.inj h).symm) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
        have hSe : ((i.toBitVec.setWidth 32) <<< 12).signExtend 32 =
          (i.toBitVec.setWidth 32) <<< 12 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
        rw [pc32_pc64, hSe]; rfl
      | _ => cases hStep
    | JAL rd target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep; split at hStep
        · rename_i hAl; injection hStep with hEq; subst hEq
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_jal_ex (env := env) hMatch.1 hd (tgt :=
              sym.pc + imm.toBitVec.setWidth 32) rfl hAl
          exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc',
              (by rw [hR']
                  exact FastRegs.set_agrees hMatch.2.1 rd _ _
                    (fun _ h => (Option.some.inj h).symm)),
             hD'.symm ▸ hMatch.2.2⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
            by rw [hL']; exact hAny⟩
        · cases hStep
      | _ => cases hStep
    | JALR rd rs1 off =>
      cases off with
      | int64 imm =>
        dsimp only at hStep
        cases hB : sym.regs.get rs1 with
        | none => rw [hB] at hStep; cases hStep
        | some base =>
          rw [hB] at hStep; dsimp only at hStep; split at hStep
          · rename_i hAl; injection hStep with hEq; subst hEq
            have hRs1 := hMatch.2.1 rs1 base hB
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_jalr_ex (env := env) hMatch.1 hd (tgt :=
                (base + imm.toBitVec.setWidth 32) &&& ~~~1#32)
                (by rw [hRs1]) hAl
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc',
                (by rw [hR']
                    exact FastRegs.set_agrees hMatch.2.1 rd _ _
                      (fun _ h => (Option.some.inj h).symm)),
               hD'.symm ▸ hMatch.2.2⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
              by rw [hL']; exact hAny⟩
          · cases hStep
      | _ => cases hStep
    | BEQ r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : sym.regs.get r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : sym.regs.get r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep; dsimp only at hStep
            have ha := hMatch.2.1 r1 a h1; have hb := hMatch.2.1 r2 b h2
            by_cases hc : (a == b) = true
            · simp only [hc, ↓reduceIte] at hStep; split at hStep
              · rename_i hAl; injection hStep with hEq; subst hEq
                obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                  boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true) (tgt :=
                    sym.pc + imm.toBitVec.setWidth 32)
                    ⟨by rw [ha, hb, hc], rfl⟩ (fun _ => hAl)
                exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                  by rw [hC']; exact IrqCsrsEq.refl _,
                  ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                  by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                  by rw [hL']; exact hAny⟩
              · cases hStep
            · simp only [hc] at hStep; injection hStep with hEq; subst hEq
              have hcf : (a == b) = false := Bool.eq_false_iff.mpr hc
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false) (tgt :=
                  sym.pc + imm.toBitVec.setWidth 32)
                  ⟨by rw [ha, hb, hcf], rfl⟩ (fun h => by cases h)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                by rw [hL']; exact hAny⟩
      | _ => cases hStep
    | BNE r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : sym.regs.get r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : sym.regs.get r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep; dsimp only at hStep
            have ha := hMatch.2.1 r1 a h1; have hb := hMatch.2.1 r2 b h2
            by_cases hc : (a != b) = true
            · simp only [hc, ↓reduceIte] at hStep; split at hStep
              · rename_i hAl; injection hStep with hEq; subst hEq
                obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                  boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true) (tgt :=
                    sym.pc + imm.toBitVec.setWidth 32)
                    ⟨by rw [ha, hb, hc], rfl⟩ (fun _ => hAl)
                exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                  by rw [hC']; exact IrqCsrsEq.refl _,
                  ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                  by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                  by rw [hL']; exact hAny⟩
              · cases hStep
            · simp only [hc] at hStep; injection hStep with hEq; subst hEq
              have hcf : (a != b) = false := Bool.eq_false_iff.mpr hc
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false) (tgt :=
                  sym.pc + imm.toBitVec.setWidth 32)
                  ⟨by rw [ha, hb, hcf], rfl⟩ (fun h => by cases h)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                by rw [hL']; exact hAny⟩
      | _ => cases hStep
    | BLTU r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : sym.regs.get r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : sym.regs.get r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep; dsimp only at hStep
            have ha := hMatch.2.1 r1 a h1; have hb := hMatch.2.1 r2 b h2
            by_cases hc : a.ult b = true
            · simp only [hc, ↓reduceIte] at hStep; split at hStep
              · rename_i hAl; injection hStep with hEq; subst hEq
                obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                  boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true) (tgt :=
                    sym.pc + imm.toBitVec.setWidth 32)
                    ⟨by rw [ha, hb, hc], rfl⟩ (fun _ => hAl)
                exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                  by rw [hC']; exact IrqCsrsEq.refl _,
                  ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                  by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                  by rw [hL']; exact hAny⟩
              · cases hStep
            · simp only [hc] at hStep; injection hStep with hEq; subst hEq
              have hcf : a.ult b = false := Bool.eq_false_iff.mpr hc
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false) (tgt :=
                  sym.pc + imm.toBitVec.setWidth 32)
                  ⟨by rw [ha, hb, hcf], rfl⟩ (fun h => by cases h)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                by rw [hL']; exact hAny⟩
      | _ => cases hStep
    | BGEU r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : sym.regs.get r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : sym.regs.get r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep; dsimp only at hStep
            have ha := hMatch.2.1 r1 a h1; have hb := hMatch.2.1 r2 b h2
            by_cases hc : (!a.ult b) = true
            · simp only [hc, ↓reduceIte] at hStep; split at hStep
              · rename_i hAl; injection hStep with hEq; subst hEq
                obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                  boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true) (tgt :=
                    sym.pc + imm.toBitVec.setWidth 32)
                    ⟨by rw [ha, hb, hc], rfl⟩ (fun _ => hAl)
                exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                  by rw [hC']; exact IrqCsrsEq.refl _,
                  ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                  by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                  by rw [hL']; exact hAny⟩
              · cases hStep
            · simp only [hc] at hStep; injection hStep with hEq; subst hEq
              have hcf : (!a.ult b) = false := Bool.eq_false_iff.mpr hc
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false) (tgt :=
                  sym.pc + imm.toBitVec.setWidth 32)
                  ⟨by rw [ha, hb, hcf], rfl⟩ (fun h => by cases h)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
                by rw [hL']; exact hAny⟩
      | _ => cases hStep
    | ADDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd (st.mach.data.regs.get rs1 + i.toBitVec.setWidth 32) _
          (fastRegs_optMap (f := fun (x : BitVec 32) => x + i.toBitVec.setWidth 32)
            (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
        rw [pc64_add_nat']
      | _ => cases hStep
    | XORI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd (st.mach.data.regs.get rs1 ^^^ i.toBitVec.setWidth 32) _
          (fastRegs_optMap (f := fun (x : BitVec 32) => x ^^^ i.toBitVec.setWidth 32)
            (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
        rw [pc64_add_nat']
      | _ => cases hStep
    | ORI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd (st.mach.data.regs.get rs1 ||| i.toBitVec.setWidth 32) _
          (fastRegs_optMap (f := fun (x : BitVec 32) => x ||| i.toBitVec.setWidth 32)
            (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
        rw [pc64_add_nat']
      | _ => cases hStep
    | ANDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd (st.mach.data.regs.get rs1 &&& i.toBitVec.setWidth 32) _
          (fastRegs_optMap (f := fun (x : BitVec 32) => x &&& i.toBitVec.setWidth 32)
            (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
        rw [pc64_add_nat']
      | _ => cases hStep
    | SLLI rd rs1 sh =>
      dsimp only at hStep; split at hStep
      · rename_i hSh; injection hStep with hEq
        refine hPure rd (st.mach.data.regs.get rs1 <<< sh) _
          (fastRegs_optMap (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm ?_
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
        rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [pc64_add_nat']
      · cases hStep
    | ADD rd rs1 rs2 =>
      injection hStep with hEq
      refine hPure rd (st.mach.data.regs.get rs1 + st.mach.data.regs.get rs2) _
        (fastRegs_optBin (fun x hx => (hMatch.2.1 rs1 x hx).symm) (fun x hx =>
          (hMatch.2.1 rs2 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat']
    | SUB rd rs1 rs2 =>
      injection hStep with hEq
      refine hPure rd (st.mach.data.regs.get rs1 - st.mach.data.regs.get rs2) _
        (fastRegs_optBin (fun x hx => (hMatch.2.1 rs1 x hx).symm) (fun x hx =>
          (hMatch.2.1 rs2 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat']
    | SLL rd rs1 rs2 =>
      injection hStep with hEq
      refine hPure rd (st.mach.data.regs.get rs1 <<< ((st.mach.data.regs.get rs2).toNat % 32)) _
        (fastRegs_optBin (fun x hx => (hMatch.2.1 rs1 x hx).symm) (fun x hx =>
          (hMatch.2.1 rs2 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat']
    | OR rd rs1 rs2 =>
      injection hStep with hEq
      refine hPure rd (st.mach.data.regs.get rs1 ||| st.mach.data.regs.get rs2) _
        (fastRegs_optBin (fun x hx => (hMatch.2.1 rs1 x hx).symm) (fun x hx =>
          (hMatch.2.1 rs2 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat']
    | AND rd rs1 rs2 =>
      injection hStep with hEq
      refine hPure rd (st.mach.data.regs.get rs1 &&& st.mach.data.regs.get rs2) _
        (fastRegs_optBin (fun x hx => (hMatch.2.1 rs1 x hx).symm) (fun x hx =>
          (hMatch.2.1 rs2 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat']
    | SW _ _ | SB _ _ | LW _ _ | LBU _ _ =>
      exact sramSymStep_sound_mem env hSpanBase hLayout hSram hMatch hOrd hAny hd trivial hStep
    | _ => cases hStep

theorem sramSymSteps_sound (env : MmioEnv 32) :
    ∀ (n : Nat) {sym sym' : SramSymState} {st : MmioState 32},
      InSramSpan sym.frameBase 1024 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      sym.matches st →
      HasOrderedMmio st.mmioLog sym.emitted →
      (∀ a ∈ sym.anyWrites32, ∃ v, HasMmioEvent st.mmioLog (.write a v 32)) →
      sramSymSteps n sym = some sym' →
      sym'.frameBase = sym.frameBase ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        sym'.matches st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasOrderedMmio st'.mmioLog sym'.emitted ∧
        (∀ a ∈ sym'.anyWrites32, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32))
  | 0, _, _, st, _, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    injection hSteps with hEq; subst hEq
    exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
      MmioLogExtends.refl _, hOrd, hAny⟩
  | n + 1, sym, sym', st, hSpan, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    unfold sramSymSteps at hSteps
    cases h1 : sramSymStep sym with
    | none => rw [h1] at hSteps; cases hSteps
    | some sym1 =>
      rw [h1] at hSteps
      obtain ⟨hFb1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩ :=
        sramSymStep_sound env hSpan hLayout hSram hMatch hOrd hAny h1
      obtain ⟨hFb2, st2, hS2, hL2, hSr2, hIrq2, hM2, hExt2, hOrd2, hAny2⟩ :=
        sramSymSteps_sound env n (hFb1.symm ▸ hSpan) hL1 hSr1 hM1 hOrd1 hAny1 hSteps
      exact ⟨hFb2.trans hFb1, st2, .step hS1 hS2, hL2, hSr2, hIrq1.trans hIrq2, hM2,
        hExt1.trans hExt2, hOrd2, hAny2⟩

/-- Strictly forces `FastRegs`, `FastSram`, `emitted`, and `anyWrites32` constructors on every
step so zero lazy projection/update chains accumulate across `> 1,000` steps. -/
def sramSymForceAw (fb pc : BitVec 32) (r : FastRegs) (sram : FastSram)
    (em : List (MmioEvent 32)) : List (BitVec 32) → SramSymState
  | [] => ⟨fb, pc, r, sram, em, []⟩
  | a :: as => ⟨fb, pc, r, sram, em, a :: as⟩

def sramSymForceEm (fb pc : BitVec 32) (r : FastRegs) (sram : FastSram)
    (aw : List (BitVec 32)) : List (MmioEvent 32) → SramSymState
  | [] => sramSymForceAw fb pc r sram [] aw
  | e :: es => sramSymForceAw fb pc r sram (e :: es) aw

def sramSymForceSram (fb pc : BitVec 32) (r : FastRegs)
    (em : List (MmioEvent 32)) (aw : List (BitVec 32)) : FastSram → SramSymState
  | .empty => sramSymForceEm fb pc r .empty aw em
  | .leaf v => sramSymForceEm fb pc r (.leaf v) aw em
  | .node4 a b c d => sramSymForceEm fb pc r (.node4 a b c d) aw em

def sramSymForceMk (fb pc : BitVec 32) (em : List (MmioEvent 32)) (aw : List (BitVec 32))
    (r : FastRegs) (sram : FastSram) : SramSymState :=
  match r with
  | .empty => sramSymForceSram fb pc .empty em aw sram
  | .leaf v => sramSymForceSram fb pc (.leaf v) em aw sram
  | .node4 a b c d => sramSymForceSram fb pc (.node4 a b c d) em aw sram

private theorem sramSymForceMk_eq (fb pc : BitVec 32) (em : List (MmioEvent 32))
  (aw : List (BitVec 32))
    (r : FastRegs) (sram : FastSram) :
    sramSymForceMk fb pc em aw r sram = ⟨fb, pc, r, sram, em, aw⟩ := by
  cases r <;> cases sram <;> cases em <;> cases aw <;> rfl

def sramSymStepStrict : SramSymState → Option SramSymState
  | ⟨fb, pc, r, sram, em, aw⟩ =>
    match sramSymStep ⟨fb, pc, r, sram, em, aw⟩ with
    | none => none
    | some ⟨fb', pc', r', sram', em', aw'⟩ => some (sramSymForceMk fb' pc' em' aw' r' sram')

private theorem sramSymStepStrict_eq (s : SramSymState) :
    sramSymStepStrict s = sramSymStep s := by
  cases s; unfold sramSymStepStrict; dsimp only
  cases h : sramSymStep _ with
  | none => rfl
  | some s' => cases s'; dsimp only; rw [sramSymForceMk_eq]

/-- Balanced divide-and-conquer runner for `sramSymStep` (O(log n) kernel WHNF stack depth!). -/
def sramSymStepsFast : Nat → Nat → SramSymState → Option SramSymState
  | 0, n, sym     => if n == 0 then some sym else none
  | f + 1, n, sym =>
    if n == 0 then some sym
    else if n == 1 then sramSymStepStrict sym
    else
      let half := n / 2
      match sramSymStepsFast f half sym with
      | none      => none
      | some sym1 => sramSymStepsFast f (n - half) sym1

theorem sramSymStepsFast_sound (env : MmioEnv 32) :
    ∀ (fuel n : Nat) {sym sym' : SramSymState} {st : MmioState 32},
      InSramSpan sym.frameBase 1024 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      sym.matches st →
      HasOrderedMmio st.mmioLog sym.emitted →
      (∀ a ∈ sym.anyWrites32, ∃ v, HasMmioEvent st.mmioLog (.write a v 32)) →
      sramSymStepsFast fuel n sym = some sym' →
      sym'.frameBase = sym.frameBase ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        sym'.matches st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasOrderedMmio st'.mmioLog sym'.emitted ∧
        (∀ a ∈ sym'.anyWrites32, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32))
  | 0, n, sym, sym', st, _, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    unfold sramSymStepsFast at hSteps
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hSteps; subst hSteps
      exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
        MmioLogExtends.refl _, hOrd, hAny⟩
    · simp only [h0] at hSteps; cases hSteps
  | f + 1, n, sym, sym', st, hSpan, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    unfold sramSymStepsFast at hSteps
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hSteps; subst hSteps
      exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
        MmioLogExtends.refl _, hOrd, hAny⟩
    · simp only [h0] at hSteps
      by_cases h1 : (n == 1) = true
      · have hn1 : n = 1 := beq_iff_eq.mp h1; subst hn1
        simp only [h1, ↓reduceIte, sramSymStepStrict_eq] at hSteps
        obtain ⟨hFb1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩ :=
          sramSymStep_sound env hSpan hLayout hSram hMatch hOrd hAny hSteps
        exact ⟨hFb1, st1, .step hS1 (.refl (cfg := bao1xCfg) st1), hL1, hSr1, hIrq1, hM1, hExt1,
          hOrd1, hAny1⟩
      · simp only [h1] at hSteps
        cases hL : sramSymStepsFast f (n / 2) sym with
        | none => rw [hL] at hSteps; cases hSteps
        | some sym1 =>
          rw [hL] at hSteps
          obtain ⟨hFb1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩ :=
            sramSymStepsFast_sound env f (n / 2) hSpan hLayout hSram hMatch hOrd hAny hL
          obtain ⟨hFb2, st2, hS2, hL2, hSr2, hIrq2, hM2, hExt2, hOrd2, hAny2⟩ :=
            sramSymStepsFast_sound env f (n - n / 2) (hFb1.symm ▸ hSpan) hL1 hSr1 hM1 hOrd1 hAny1
              hSteps
          have hSum : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
          exact ⟨hFb2.trans hFb1, st2, hSum ▸ boot0Steps_trans hS1 hS2, hL2, hSr2,
            hIrq1.trans hIrq2, hM2, hExt1.trans hExt2, hOrd2, hAny2⟩

/-! ### Theorem 4: `Coreuser::set` (`0x6000_7f3e..0x6000_81fe`) -/

private def COREUSER_FRAME_BASE : BitVec 32 := 0x611f_f660#32

private def coreUserStartSym : SramSymState :=
  { frameBase := COREUSER_FRAME_BASE
  , pc := 0x6000_2c08#32
  , regs := FastRegs.empty.set .sp (some 0x611f_f9cc#32) }

-- Execute `0x6000_2c08..0x6000_2c14` (5 steps: setup `&mut cu = HW_COREUSER_BASE` + call
-- `0x6000_7f3e`)
-- + `1299` steps of `Coreuser::set` (`0x6000_7f3e..0x6000_81da`) = `1304` steps!
private theorem coreUser_body_exec :
    (sramSymStepsFast 12 1304 coreUserStartSym).map
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .sp, s.sram.get 5 872, s.sram.get 5 873,
                 s.sram.get 5 874, s.sram.get 5 875, s.emitted,
                 s.anyWrites32.contains (HW_COREUSER_BASE + 0x08#32),
                 s.anyWrites32.contains (HW_COREUSER_BASE + 0x0c#32))) =
      some (0x6000_81da#32, some HW_COREUSER_BASE, some 0x611f_f67c#32,
            some (0x18 : UInt8), some (0x2c : UInt8), some (0x00 : UInt8), some (0x60 : UInt8),
            [MmioEvent.write (HW_COREUSER_BASE + 0x10#32) 0#32 32],
            true, true) := by
  rfl

private theorem coreUser_ctrl_dec :
    boot0FetchDecode 0x6000_81da#32 = some (4, ⟨.LW .a0 { base := .t0, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6000_81de#32 = some (4, ⟨.ORI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_81e2#32 = some (4, ⟨.SW .a0 { base := .t0, offset := .int64 0 }⟩) := by
  decide

private theorem coreUser_epilogue_exec :
    (sramSymSteps 7
      { frameBase := COREUSER_FRAME_BASE
      , pc := 0x6000_81e6#32
      , regs := FastRegs.empty.set .sp (some 0x611f_f67c#32)
      , sram := fastSramSetWord32 .empty 872 (some 0x6000_2c18#32) }).map
      (fun s => (s.pc, s.regs.get .sp, s.emitted)) =
      some (0x6000_2c18#32, some 0x611f_f9cc#32, []) := by
  rfl

/-- **Theorem 4 (`bao1xBoot0_coreUser_set_init`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
Starting at `0x6000_2c08` with `sp = 0x611f_f9cc` (exact postcondition of Theorem 3!), constructs
`Coreuser::new()` on stack (`HW_COREUSER_BASE = 0xE000_2000`), calls and executes ALL `1314`
machine instructions of `Coreuser::set()` (`0x6000_7f3e..0x6000_81fe`, including all 9 `memcpy`
calls and the 8-entry ASID LUT loop), enables `CONTROL.ENABLE` (bit 0 = `1`), and returns cleanly
to `0x6000_2c18` with `sp = 0x611f_f9cc`, preserving `Bao1xMmioMemLayout`, `SramMapped`, and
`IrqCsrsEq`, while establishing **`CoreUserBoot0Init st'.mmioLog`** for EVERY `env : MmioEnv 32`! -/
theorem bao1xBoot0_coreUser_set_init (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 0x6000_2c08#32)
    (hSp0 : st0.mach.data.regs.get .sp = 0x611f_f9cc#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram : SramMapped st0.mach.data.dmem) :
    ∃ st', Boot0Steps env 1314 st0 st' ∧
      st'.mach.pc = pc64 0x6000_2c18#32 ∧
      st'.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
      MmioLogExtends st0.mmioLog st'.mmioLog ∧
      CoreUserBoot0Init st'.mmioLog := by
  have hSpanFrame : InSramSpan COREUSER_FRAME_BASE 1024 := by
    unfold InSramSpan COREUSER_FRAME_BASE; decide
  have hM0 : coreUserStartSym.matches st0 :=
    ⟨hPc0, FastRegs.set_agrees_same .sp _ (FastRegs.empty_agrees _) hSp0, fastSram_agrees_empty _ _⟩
  cases hExec : sramSymStepsFast 12 1304 coreUserStartSym with
  | none =>
    have hc := coreUser_body_exec; rw [hExec] at hc; cases hc
  | some sym1 =>
    have hObs : (sym1.pc, sym1.regs.get .t0, sym1.regs.get .sp,
        sym1.sram.get 5 872, sym1.sram.get 5 873, sym1.sram.get 5 874, sym1.sram.get 5 875,
        sym1.emitted, sym1.anyWrites32.contains (HW_COREUSER_BASE + 0x08#32),
        sym1.anyWrites32.contains (HW_COREUSER_BASE + 0x0c#32)) =
        (0x6000_81da#32, some HW_COREUSER_BASE, some 0x611f_f67c#32,
         some (0x18 : UInt8), some (0x2c : UInt8), some (0x00 : UInt8), some (0x60 : UInt8),
         [MmioEvent.write (HW_COREUSER_BASE + 0x10#32) 0#32 32], true, true) := by
      have hc := coreUser_body_exec; rw [hExec] at hc; exact Option.some.inj hc
    obtain ⟨hFb1, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩ :=
      sramSymStepsFast_sound env 12 1304 (sym := coreUserStartSym) hSpanFrame hLayout hSram hM0
        trivial (fun _ h => by cases h) hExec
    have hPc1 : st1.mach.pc = pc64 0x6000_81da#32 := by
      have hp : sym1.pc = 0x6000_81da#32 := congrArg Prod.fst hObs; rw [hM1.1, hp]
    have ht0_1 : st1.mach.data.regs.get .t0 = HW_COREUSER_BASE :=
      hM1.2.1 .t0 _ (congrArg (fun x => x.2.1) hObs)
    have hsp_1 : st1.mach.data.regs.get .sp = 0x611f_f67c#32 :=
      hM1.2.1 .sp _ (congrArg (fun x => x.2.2.1) hObs)
    have hEm1 : sym1.emitted = [MmioEvent.write (HW_COREUSER_BASE + 0x10#32) 0#32 32] :=
      congrArg (fun x => x.2.2.2.2.2.2.2.1) hObs
    have hUv0_1 : HasMmioEvent st1.mmioLog (.write (HW_COREUSER_BASE + 0x10#32) 0#32 32) := by
      rw [hEm1] at hOrd1; exact hOrd1
    have hMapLo_1 : ∃ v, HasMmioEvent st1.mmioLog (.write (HW_COREUSER_BASE + 0x08#32) v 32) :=
      hAny1 _ (List.contains_iff_mem.mp (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hObs))
    have hMapHi_1 : ∃ v, HasMmioEvent st1.mmioLog (.write (HW_COREUSER_BASE + 0x0c#32) v 32) :=
      hAny1 _ (List.contains_iff_mem.mp (congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hObs))
    -- 3 steps: CONTROL |= 1 (`0x6000_81da..0x6000_81e2`)
    obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_mmio_lw_ex (env := env) hL1 hPc1 coreUser_ctrl_dec.1
        (addr := HW_COREUSER_BASE) (by rw [ht0_1]; decide) (by decide) (Or.inr (by decide))
    obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
      boot0Step_ori_ex (env := env) (st := st2) (by rw [hPc2]; rfl) coreUser_ctrl_dec.2.1
    have hCtrlVal : st3.mach.data.regs.get .a0 &&& 1#32 = 1#32 := by
      rw [hR3, regFile_get_set_eq _ .a0 (by decide)]
      have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
      rw [h1]; exact bv32_or_and_self _ _
    have ht0_3 : st3.mach.data.regs.get .t0 = HW_COREUSER_BASE := by
      rw [hR3, regFile_get_set_ne _ .a0 .t0 (by decide), hR2,
        regFile_get_set_ne _ .a0 .t0 (by decide), ht0_1]
    obtain ⟨st4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩ :=
      boot0Step_mmio_sw_ex (env :=
        env) (hD3.symm ▸ hD2.symm ▸ hL1) (by rw [hPc3]; rfl) coreUser_ctrl_dec.2.2
        (addr := HW_COREUSER_BASE) (val := st3.mach.data.regs.get .a0) (by rw [ht0_3]; decide) rfl
        (by decide) (Or.inr (by decide))
    have hD41 : st4.mach.data.dmem = st1.mach.data.dmem := (hD4.trans hD3).trans hD2
    have hExt14 : MmioLogExtends st1.mmioLog st4.mmioLog := by
      rw [hLog4, hLog3, hLog2]; exact ⟨[_, _], rfl⟩
    have hCtrlEv4 : ∃ v, v &&& 1#32 = 1#32 ∧
      HasMmioEvent st4.mmioLog (.write HW_COREUSER_BASE v 32) :=
      ⟨st3.mach.data.regs.get .a0, hCtrlVal, by rw [hLog4]; exact List.mem_cons_self ..⟩
    -- 7 steps: epilogue (`0x6000_81e6..0x6000_81fe` returning via `ra` saved at `844(sp) =
    -- frameBase + 872`!)
    let symEpIn : SramSymState :=
      { frameBase := COREUSER_FRAME_BASE
      , pc := 0x6000_81e6#32
      , regs := FastRegs.empty.set .sp (some 0x611f_f67c#32)
      , sram := fastSramSetWord32 .empty 872 (some 0x6000_2c18#32) }
    have hSp4 : st4.mach.data.regs.get .sp = 0x611f_f67c#32 := by
      rw [hR4, hR3, regFile_get_set_ne _ .a0 .sp (by decide), hR2,
        regFile_get_set_ne _ .a0 .sp (by decide), hsp_1]
    have hSramRa4 : FastSram.agrees COREUSER_FRAME_BASE
      (fastSramSetWord32 .empty 872 (some 0x6000_2c18#32)) st4.mach.data.dmem := by
      rw [hD41]
      have hAgr1 := hM1.2.2; rw [hFb1] at hAgr1
      have hb0 : sym1.sram.get 5 872 = some 0x18 := congrArg (fun x => x.2.2.2.1) hObs
      have hb1 : sym1.sram.get 5 873 = some 0x2c := congrArg (fun x => x.2.2.2.2.1) hObs
      have hb2 : sym1.sram.get 5 874 = some 0x00 := congrArg (fun x => x.2.2.2.2.2.1) hObs
      have hb3 : sym1.sram.get 5 875 = some 0x60 := congrArg (fun x => x.2.2.2.2.2.2.1) hObs
      intro off b hoff hg
      by_cases hIn : 872 ≤ off ∧ off < 876
      · have hCases : off = 872 ∨ off = 873 ∨ off = 874 ∨ off = 875 := by omega
        rcases hCases with rfl | rfl | rfl | rfl
        · have heq : b = 0x18 := by
            have hEval : (fastSramSetWord32 .empty 872 (some 0x6000_2c18#32)).get 5 872 =
              some 0x18 := by decide
            rw [hEval] at hg; exact (Option.some.inj hg).symm
          rw [heq]; exact hAgr1 872 0x18 (by decide) hb0
        · have heq : b = 0x2c := by
            have hEval : (fastSramSetWord32 .empty 872 (some 0x6000_2c18#32)).get 5 873 =
              some 0x2c := by decide
            rw [hEval] at hg; exact (Option.some.inj hg).symm
          rw [heq]; exact hAgr1 873 0x2c (by decide) hb1
        · have heq : b = 0x00 := by
            have hEval : (fastSramSetWord32 .empty 872 (some 0x6000_2c18#32)).get 5 874 =
              some 0x00 := by decide
            rw [hEval] at hg; exact (Option.some.inj hg).symm
          rw [heq]; exact hAgr1 874 0x00 (by decide) hb2
        · have heq : b = 0x60 := by
            have hEval : (fastSramSetWord32 .empty 872 (some 0x6000_2c18#32)).get 5 875 =
              some 0x60 := by decide
            rw [hEval] at hg; exact (Option.some.inj hg).symm
          rw [heq]; exact hAgr1 875 0x60 (by decide) hb3
      · exfalso
        have hSet4 : (fastSramSetWord32 .empty 872 (some 0x6000_2c18#32)).get 5 off = none := by
          unfold fastSramSetWord32; dsimp only
          have htb : Int.toBytes 4 (0x6000_2c18#32).toInt = [0x18, 0x2c, 0x00, 0x60] := by decide
          rw [htb]; simp only [List.map_cons, List.map_nil, fastSramSetBytes]
          rw [optTree4_get_set_ne 5 _ 875 off _ (by decide) (by omega) (by omega),
              optTree4_get_set_ne 5 _ 874 off _ (by decide) (by omega) (by omega),
              optTree4_get_set_ne 5 _ 873 off _ (by decide) (by omega) (by omega),
              optTree4_get_set_ne 5 _ 872 off _ (by decide) (by omega) (by omega)]
          rfl
        rw [hSet4] at hg; cases hg
    cases hEp : sramSymSteps 7 symEpIn with
    | none =>
      have hc := coreUser_epilogue_exec; dsimp only [symEpIn] at hEp; rw [hEp] at hc; cases hc
    | some symEnd =>
      have hObsEp : (symEnd.pc, symEnd.regs.get .sp, symEnd.emitted) =
          (0x6000_2c18#32, some 0x611f_f9cc#32, []) := by
        have hc := coreUser_epilogue_exec; dsimp only [symEpIn] at hEp; rw [hEp] at hc
        exact Option.some.inj hc
      obtain ⟨_, stEnd, hStepsEp, hLEnd, hSrEnd, hIrqEp, hMEnd, hExtEp, _, _⟩ :=
        sramSymSteps_sound env 7 (sym := symEpIn) hSpanFrame (hD41.symm ▸ hL1) (hD41.symm ▸ hSr1)
          ⟨by rw [hPc4]; rfl, FastRegs.set_agrees_same .sp _ (FastRegs.empty_agrees _) hSp4,
            hSramRa4⟩
          trivial (fun _ h => by cases h) hEp
      have hPcEnd : stEnd.mach.pc = pc64 0x6000_2c18#32 := by
        have hp : symEnd.pc = 0x6000_2c18#32 := congrArg Prod.fst hObsEp; rw [hMEnd.1, hp]
      have hSpEnd : stEnd.mach.data.regs.get .sp = 0x611f_f9cc#32 :=
        hMEnd.2.1 .sp _ (congrArg (fun x => x.2.1) hObsEp)
      have hExt1End : MmioLogExtends st1.mmioLog stEnd.mmioLog := hExt14.trans hExtEp
      have hIrq14 : IrqCsrsEq st1.mach.data.csrs st4.mach.data.csrs := by
        rw [hC4, hC3, hC2]; exact IrqCsrsEq.refl _
      obtain ⟨vLo, hLo⟩ := hMapLo_1
      obtain ⟨vHi, hHi⟩ := hMapHi_1
      obtain ⟨vCtrl, hCtrlBit, hCtrlEv⟩ := hCtrlEv4
      exact ⟨stEnd, boot0Steps_trans hSteps1 (.step hS2 (.step hS3 (.step hS4 hStepsEp))),
        hPcEnd, hSpEnd, hLEnd, hSrEnd, (hIrq1.trans hIrq14).trans hIrqEp,
        hExt1.trans hExt1End,
        ⟨hasMmioEvent_of_extends hExt1End hUv0_1,
         ⟨vLo, hasMmioEvent_of_extends hExt1End hLo⟩,
         ⟨vHi, hasMmioEvent_of_extends hExt1End hHi⟩,
         ⟨vCtrl, hCtrlBit, hasMmioEvent_of_extends hExtEp hCtrlEv⟩⟩⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
