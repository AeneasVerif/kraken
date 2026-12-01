/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared FrameCalc Helpers for `Proofs.Gates` (`Proofs.Gates.Basic`)

Pure BitVec / `List` / `ScrFrame` / `LitMarkClear` / `GateClauseOk` / `GateEntryOk` helpers
shared across `Proofs/Gates/*.lean` (`0` `Proof.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-! ## 1. Pure BitVec, Nat, and List Helpers -/

public theorem getElem_congr {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv64_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat / 4 = k.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 by decide,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_xor]
  have h1 : Nat.testBit 1 (i + 1) = false := by rw [Nat.testBit_succ]; simp
  rw [h1, Bool.xor_false]

public theorem bv32_xor1_lt {nv : Nat} (l : BitVec 32) (hl : l.toNat < 2 * nv) :
    (l ^^^ 1#32).toNat = l.toNat ^^^ 1 ∧ (l ^^^ 1#32).toNat < 2 * nv := by
  have h1 : (l ^^^ 1#32).toNat = l.toNat ^^^ 1 := by
    rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
  have hdiv : (l.toNat ^^^ 1) / 2 = l.toNat / 2 := nat_xor1_div2 l.toNat
  exact ⟨h1, by omega⟩

public theorem xor1_lt {nv : Nat} (l : BitVec 32) (hl : l.toNat < 2 * nv) :
    (l ^^^ 1#32).toNat < 2 * nv :=
  (bv32_xor1_lt l hl).2

public theorem u32_and7fff_lt {n : Nat} (r : BitVec 32)
    (hr : r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < n) (hne : r ≠ 0xFFFFFFFF#32) :
    (r &&& 0x7FFFFFFF#32).toNat < n :=
  hr.resolve_left hne

public theorem u32_and7fff_or8000 (j : BitVec 32) (hj : j.toNat < 2 ^ 31) :
    ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = j := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = (j &&& 0x7FFFFFFF#32) := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    have h0 : ((0x80000000#32 &&& 0x7FFFFFFF#32) : BitVec 32)[i] = false := by
      have : (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 := by decide
      rw [this]; simp
    simp only [BitVec.getElem_and] at h0
    rw [Bool.and_or_distrib_right, h0, Bool.or_false]
  rw [h1, BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hj]

public theorem u32_and7fff_or8000_toNat (j : BitVec 32) (hj : j.toNat < 2 ^ 31) :
    ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = j.toNat :=
  congrArg BitVec.toNat (u32_and7fff_or8000 j hj)

public theorem u32_and7fff_self (j : BitVec 32) (hj : j.toNat < 2 ^ 31) :
    (j &&& 0x7FFFFFFF#32).toNat = j.toNat := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hj]

public theorem m7_mask_lt_16 (idx : BitVec 32) (hi : idx.toNat < 512) :
    (idx >>> (5 : Nat)).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

public theorem m7_mask_idx_lo (base idx : BitVec 32)
    (hb : base.toNat = 1024 ∨ base.toNat = 1040) (hi : idx.toNat < 512) :
    1024 ≤ (base + (idx >>> (5 : Nat))).toNat ∧
    (base + (idx >>> (5 : Nat))).toNat < 1056 := by
  have hm := m7_mask_lt_16 idx hi
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

public theorem m7_bit_disjoint (p b : Nat) (hp : p < 16) (hb : b < 16) (hne : b ≠ p) :
    (1#32 <<< p) &&& (1#32 <<< b) = 0#32 := by
  have hall : ∀ p' < 16, ∀ b' < 16, b' ≠ p' → (1#32 <<< p') &&& (1#32 <<< b') = 0#32 := by
    decide
  exact hall p hp b hb hne

public theorem m7_bit_test_imp (mask p : BitVec 32) (_hp : p.toNat < 16)
    (h : ((mask >>> p.toNat) &&& 1#32) ≠ 0#32) : (mask &&& (1#32 <<< p.toNat)) ≠ 0#32 := by
  intro hz
  have hz1 := congrArg (·.getLsbD p.toNat) hz
  simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] at hz1
  have hfalse : mask.getLsbD p.toNat = false := by
    cases hm : mask.getLsbD p.toNat
    · rfl
    · exact absurd (by simpa [hm] using hz1) (by omega)
  apply h; ext i hi; simp
  by_cases hi0 : i = 0
  · subst hi0; simp [hfalse]
  · simp [hi0]

public theorem m7_xor_idx_lt (m : BitVec 8) (k : BitVec 32)
    (hm : (m.setWidth 32).slt 2#32 = false)
    (hk : ¬ k.toNat ≤ (2 ^ 32 - 2 % 2 ^ 32 + m.toNat) % 2 ^ 32 / 2) :
    ((m.setWidth 32 - 2#32) >>> (1 : Nat)).toNat < k.toNat := by
  have hm_lt : m.toNat < 256 := m.isLt
  have hge2 : 2 ≤ m.toNat := by
    rcases Nat.lt_or_ge m.toNat 2 with hlt | hge
    · rcases (by omega : m.toNat = 0 ∨ m.toNat = 1) with h | h
      · have hm0 : m = 0#8 := BitVec.eq_of_toNat_eq (by simp [h])
        rw [hm0] at hm; cases hm
      · have hm1 : m = 1#8 := BitVec.eq_of_toNat_eq (by simp [h])
        rw [hm1] at hm; cases hm
    · exact hge
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_one]
  omega

public theorem m7_xor_bit_lt (x : BitVec 32) (hx : x.toNat < 4) :
    (1#32 <<< (x.toNat % 32)).toNat < 16 := by
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3) with
    h | h | h | h <;> simp [h]

/-! ## 2. `ScrFrame` & `LitMarkClear` Helpers -/

public theorem scrFrame_refl (scr : List (BitVec 32)) (lo hi : Nat) :
    ScrFrame scr scr lo hi :=
  ⟨rfl, fun _ _ _ => rfl⟩

public theorem scrFrame_trans {scr0 scr1 scr2 : List (BitVec 32)} {lo hi : Nat}
    (h01 : ScrFrame scr0 scr1 lo hi) (h12 : ScrFrame scr1 scr2 lo hi) :
    ScrFrame scr0 scr2 lo hi :=
  ⟨h12.1.trans h01.1, fun i hi_len hor =>
    (h12.2 i (h01.1.symm ▸ hi_len) hor).trans (h01.2 i hi_len hor)⟩

public theorem scrFrame_weaken {scr0 scr1 : List (BitVec 32)} {lo1 hi1 lo2 hi2 : Nat}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (hf : ScrFrame scr0 scr1 lo1 hi1) :
    ScrFrame scr0 scr1 lo2 hi2 :=
  ⟨hf.1, fun i hi_len hor => hf.2 i hi_len (by rcases hor with h | h <;> omega)⟩

public theorem scrFrame_set {scr : List (BitVec 32)} {idx lo hi : Nat} {v : BitVec 32}
    (hlo : lo ≤ idx) (hhi : idx < hi) :
    ScrFrame scr (scr.set idx v) lo hi :=
  ⟨List.length_set, fun i _ hor => List.getElem?_set_ne (by omega)⟩

public theorem scrFrame_set_trans {scr0 scr1 : List (BitVec 32)} {idx lo hi : Nat}
    {v : BitVec 32} (hf : ScrFrame scr0 scr1 lo hi) (hlo : lo ≤ idx) (hhi : idx < hi) :
    ScrFrame scr0 (scr1.set idx v) lo hi :=
  scrFrame_trans hf (scrFrame_set hlo hhi)

public theorem lm_set_at {lm : List (BitVec 8)} {l : Nat} {v : BitVec 8} {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → P y) (hnew : P l) :
    ∀ y < (lm.set l v).length, (lm.set l v)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz
  rw [List.length_set] at hy
  by_cases hyl : y = l
  · subst hyl; exact hnew
  · rw [List.getElem?_set_ne (Ne.symm hyl)] at hnz; exact hprev y hy hnz

public theorem lm_set2_at {lm : List (BitVec 8)} {x0 x1 : Nat} {v0 v1 : BitVec 8}
    {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → P y)
    (hx0 : P x0) (hx1 : P x1) :
    ∀ y < ((lm.set x0 v0).set x1 v1).length,
      ((lm.set x0 v0).set x1 v1)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz
  simp only [List.length_set] at hy
  by_cases hy1 : y = x1
  · subst hy1; exact hx1
  · rw [List.getElem?_set_ne (Ne.symm hy1)] at hnz
    by_cases hy0 : y = x0
    · subst hy0; exact hx0
    · rw [List.getElem?_set_ne (Ne.symm hy0)] at hnz; exact hprev y hy hnz

public theorem lm_clear_step {lm : List (BitVec 8)} {l : Nat} {P : Nat → Prop}
    (hlm : l < lm.length)
    (hprev : ∀ x < lm.length, lm[x]?.getD 0#8 ≠ 0#8 → x = l ∨ P x) :
    ∀ x < (lm.set l 0#8).length, (lm.set l 0#8)[x]?.getD 0#8 ≠ 0#8 → P x := by
  intro x hx hnz
  rw [List.length_set] at hx
  by_cases hxl : x = l
  · subst hxl; simp [List.getElem?_set_self hlm] at hnz
  · rw [List.getElem?_set_ne (Ne.symm hxl)] at hnz
    exact (hprev x hx hnz).resolve_left hxl

public theorem lm_clear2_step {lm : List (BitVec 8)} {x0 x1 : Nat}
    (hx0 : x0 < lm.length) (hx1 : x1 < lm.length) {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → y = x0 ∨ y = x1 ∨ P y) :
    ∀ y < ((lm.set x0 0#8).set x1 0#8).length,
      ((lm.set x0 0#8).set x1 0#8)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz
  simp only [List.length_set] at hy
  by_cases hy1 : y = x1
  · subst y
    rw [List.getElem?_set_self (by simp [hx1]), Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hy1)] at hnz
    by_cases hy0 : y = x0
    · subst y
      rw [List.getElem?_set_self hx0, Option.getD_some] at hnz
      exact absurd rfl hnz
    · rw [List.getElem?_set_ne (Ne.symm hy0)] at hnz
      rcases hprev y hy hnz with h | h | h
      · exact absurd h hy0
      · exact absurd h hy1
      · exact h

/-! ## 3. `GateClauseOk` & `GateEntryOk` Helpers -/

public theorem gateClauseOk_sz_lt {ar : List (BitVec 32)} {nv : Nat} {cr : BitVec 32}
    (hok : GateClauseOk ar nv cr.toNat) :
    cr.toNat + 2 < ar.length ∧
    (ar[cr.toNat + 2]'(by have := hok.1; omega)).toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat := by
  have hlt : cr.toNat + 2 < ar.length := by have := hok.1; omega
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]

public theorem gateClauseOk_lit_lt {ar : List (BitVec 32)} {nv : Nat} {cr i : BitVec 32}
    (hok : GateClauseOk ar nv cr.toNat)
    (hi : i.toNat < (ar[cr.toNat + 2]?.getD 0#32).toNat) :
    cr.toNat + 3 + i.toNat < ar.length ∧
    (ar[cr.toNat + 3 + i.toNat]'(by have := hok.1; omega)).toNat < 2 * nv := by
  have hlt : cr.toNat + 3 + i.toNat < ar.length := by have := hok.1; omega
  refine ⟨hlt, ?_⟩
  have h := hok.2 i.toNat hi
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h
  exact h

public theorem gateEntryOk_bin {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hok : GateEntryOk ar nv w) (hbin : (w &&& 0x80000000#32) ≠ 0#32) :
    (w &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
  unfold GateEntryOk at hok
  rw [ite_eq_left hbin] at hok
  exact hok

public theorem gateEntryOk_clause {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hok : GateEntryOk ar nv w) (hnb : (w &&& 0x80000000#32) = 0#32) :
    GateClauseOk ar nv w.toNat := by
  unfold GateEntryOk at hok
  rw [ite_eq_right (fun h => h hnb)] at hok
  exact hok

end LeanQbe.T.Examples.Kissat.Proofs.Gates
