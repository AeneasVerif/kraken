/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.ValidateB64

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))


public theorem b32DecCharPackedBV_mask63 (fl c : BitVec 8) :
    have isHex := (fl &&& 1#8) != 0#8
    ∀ d, b32DecodeChar isHex ⟨c⟩ = some d →
      (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 0x3f#16).setWidth 8 =
        d.toBitVec ∧ d.toNat < 64 := by
  intro isHex d hd
  have h1 := (b32DecCharPackedBV_eq fl c).2 d hd
  have hMask : (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 0x3f#16) =
      (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 31#16) := by
    dsimp only [b32DecCharPackedBV]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb : ∀ j : Fin 16, j.val ≠ 5 →
        (0x3f#16 : BitVec 16).getLsbD j.val = (31#16 : BitVec 16).getLsbD j.val := by decide
    by_cases hi5 : i = 5
    · subst hi5
      simp
    · simp [BitVec.getLsbD_and, hb ⟨i, hi⟩ hi5]
  have hdLt : d.toNat < 64 := by
    have hEq := congrArg BitVec.toNat h1
    change (((b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 31#16).setWidth
      8).toNat) = d.toNat at hEq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (31#16 : BitVec 16).toNat = 31 by decide]
      at hEq
    have hLe : (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16)).toNat &&& 31 ≤ 31 :=
      Nat.and_le_right
    have hMod : ((b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16)).toNat &&& 31) %
        2 ^ 8 = (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16)).toNat &&& 31 :=
      Nat.mod_eq_of_lt (by omega)
    omega
  exact ⟨by rw [hMask]; exact h1, hdLt⟩

public theorem b32DecodeBytes_badLen (isHex usePad : Bool) :
    ∀ bs : List UInt8, bs ≠ [] →
    (if usePad then bs.length % 8 ≠ 0
      else bs.length % 8 = 1 ∨ bs.length % 8 = 3 ∨ bs.length % 8 = 6) →
    b32DecodeBytes isHex usePad bs = none
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by cases usePad <;> rfl
  | [_, _], _, hBad => by cases usePad <;> simp at hBad; rfl
  | [_, _, _], _, _ => by cases usePad <;> rfl
  | [_, _, _, _], _, hBad => by cases usePad <;> simp at hBad; rfl
  | [_, _, _, _, _], _, hBad => by cases usePad <;> simp at hBad; rfl
  | [_, _, _, _, _, _], _, _ => by cases usePad <;> rfl
  | [_, _, _, _, _, _, _], _, hBad => by cases usePad <;> simp at hBad; rfl
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _, hBad => by
    cases hP : usePad
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := by intro h; subst h; simp at hBad
      have ih := b32DecodeBytes_badLen isHex false rest hneR
        (by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b32DecodeBytes]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
      cases b32DecodeChar isHex a0 <;> first | rfl |
      cases b32DecodeChar isHex a1 <;> first | rfl |
      cases b32DecodeChar isHex a2 <;> first | rfl |
      cases b32DecodeChar isHex a3 <;> first | rfl |
      cases b32DecodeChar isHex a4 <;> first | rfl |
      cases b32DecodeChar isHex a5 <;> first | rfl |
      cases b32DecodeChar isHex a6 <;> first | rfl |
      cases b32DecodeChar isHex a7 <;> rfl
    · simp only [hP, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := by intro h; subst h; simp at hBad
      have hEmp : rest.isEmpty = false := List.isEmpty_eq_false_iff.mpr hneR
      have ih := b32DecodeBytes_badLen isHex true rest hneR
        (by simp only [↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b32DecodeBytes]
      simp only [Bool.and_true, hEmp, Bool.false_eq_true, ↓reduceIte, ih]
      cases b32DecodeChar isHex a0 <;> first | rfl |
      cases b32DecodeChar isHex a1 <;> first | rfl |
      cases b32DecodeChar isHex a2 <;> first | rfl |
      cases b32DecodeChar isHex a3 <;> first | rfl |
      cases b32DecodeChar isHex a4 <;> first | rfl |
      cases b32DecodeChar isHex a5 <;> first | rfl |
      cases b32DecodeChar isHex a6 <;> first | rfl |
      cases b32DecodeChar isHex a7 <;> rfl

private theorem wp_badLen_b32 {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (usePad : Bool) (r8 : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if usePad then (r8 != 0#64)
        else ((r8 == 1#64) || ((r8 == 3#64) || (r8 == 6#64)))) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ .var usePad thenₕ Builders.cmp .ne (.var r8) (size 0#64)
        elseₕ hOr (Builders.cmp .eq (.var r8) (size 1#64))
          (hOr (Builders.cmp .eq (.var r8) (size 3#64))
            (Builders.cmp .eq (.var r8) (size 6#64)))) m := by
  by_cases hP : usePad = true
  · refine wp_if_true hP ?_
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
    simpa [hP] using hQ
  · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
    refine wp_if_false hPf (wp_hOr_cmpSize3 r8 1#64 3#64 6#64 m ?_)
    simpa [hPf] using hQ

private theorem wp_pm_b32 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (nc : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if nc == 2#64 then 3#64 else if nc == 4#64 then 15#64
        else if nc == 5#64 then 1#64 else if nc == 7#64 then 7#64 else 0#64) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 3#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 4#64)) thenₕ size 15#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 5#64)) thenₕ size 1#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 7#64)) thenₕ size 7#64
        elseₕ size 0#64) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro h2; simp [h2] at hQ ⊢; exact hQ
  · intro hn2; simp [hn2] at hQ ⊢
    constructor
    · intro h4; simp [h4] at hQ ⊢; exact hQ
    · intro hn4; simp [hn4] at hQ ⊢
      constructor
      · intro h5; simp [h5] at hQ ⊢; exact hQ
      · intro hn5; simp [hn5] at hQ ⊢
        constructor
        · intro h7; simp [h7] at hQ ⊢; exact hQ
        · intro hn7; simp [hn7] at hQ ⊢; exact hQ

private theorem wp_outTail_b32 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (nc : Val .size) (m : _root_.Mem 64)
    (hQ : Q (((nc <<< (2#32).toNat) + nc) >>> (3#32).toNat) m) :
    Expr.Wp ρ Q Qret A (((.var nc <<ₕ u32 2#32) +ₕ .var nc) >>ₕ u32 3#32) m := by
  refine wp_shlConst nc 2#32 (by decide) m ?_
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by decide : (3#32 : BitVec 32).toNat < IntTy.size.width)]
  unfold evalShrExact
  simp only [IntTy.width]
  exact hQ

private theorem b32DecodeChar_pad (isHex : Bool) : b32DecodeChar isHex 61 = none := by
  cases isHex <;> decide

private theorem b32Dec1_spec (isHex : Bool) (c0 c1 : UInt8) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none) →
      b32Dec1 isHex c0 c1 = none) ∧
    (∀ d0 d1, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      (d1.toNat % 4 ≠ 0 → b32Dec1 isHex c0 c1 = none) ∧
      (d1.toNat % 4 = 0 → ∃ bs, b32Dec1 isHex c0 c1 = some bs ∧ bs.length = 1)) := by
  constructor
  · rintro (h | h) <;> cases b32DecodeChar isHex c0 <;> simp [b32Dec1, h]
  · intro d0 d1 h0 h1
    simp only [b32Dec1, h0, h1]
    constructor
    · intro hne; simp [beq_false_of_ne hne]
    · intro hz; simp [hz]

private theorem b32Dec2_spec (isHex : Bool) (c0 c1 c2 c3 : UInt8) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none) →
      b32Dec2 isHex c0 c1 c2 c3 = none) ∧
    (∀ d0 d1 d2 d3, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      (d3.toNat % 16 ≠ 0 → b32Dec2 isHex c0 c1 c2 c3 = none) ∧
      (d3.toNat % 16 = 0 → ∃ bs, b32Dec2 isHex c0 c1 c2 c3 = some bs ∧ bs.length = 2)) := by
  constructor
  · rintro (h | h | h | h)
    · simp [b32Dec2, h]
    · cases b32DecodeChar isHex c0 <;> simp [b32Dec2, h]
    · cases b32DecodeChar isHex c0 <;> cases b32DecodeChar isHex c1 <;> simp [b32Dec2, h]
    · cases b32DecodeChar isHex c0 <;> cases b32DecodeChar isHex c1 <;>
        cases b32DecodeChar isHex c2 <;> simp [b32Dec2, h]
  · intro d0 d1 d2 d3 h0 h1 h2 h3
    simp only [b32Dec2, h0, h1, h2, h3]
    constructor
    · intro hne; simp [beq_false_of_ne hne]
    · intro hz; simp [hz]

private theorem b32Dec3_spec (isHex : Bool) (c0 c1 c2 c3 c4 : UInt8) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
        b32DecodeChar isHex c4 = none) →
      b32Dec3 isHex c0 c1 c2 c3 c4 = none) ∧
    (∀ d0 d1 d2 d3 d4, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      b32DecodeChar isHex c4 = some d4 →
      (d4.toNat % 2 ≠ 0 → b32Dec3 isHex c0 c1 c2 c3 c4 = none) ∧
      (d4.toNat % 2 = 0 → ∃ bs, b32Dec3 isHex c0 c1 c2 c3 c4 = some bs ∧ bs.length = 3)) := by
  constructor
  · intro hbad
    dsimp only [b32Dec3]
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    (rcases hbad with h | h | h | h | h
      <;> simp [h0, h1, h2, h3, h4] at h)
  · intro d0 d1 d2 d3 d4 h0 h1 h2 h3 h4
    dsimp only [b32Dec3]
    simp only [h0, h1, h2, h3, h4]
    constructor
    · intro hne; simp [beq_false_of_ne hne]
    · intro hz; simp [hz]

private theorem b32Dec4_spec (isHex : Bool) (c0 c1 c2 c3 c4 c5 c6 : UInt8) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
        b32DecodeChar isHex c4 = none ∨ b32DecodeChar isHex c5 = none ∨
        b32DecodeChar isHex c6 = none) →
      b32Dec4 isHex c0 c1 c2 c3 c4 c5 c6 = none) ∧
    (∀ d0 d1 d2 d3 d4 d5 d6, b32DecodeChar isHex c0 = some d0 →
      b32DecodeChar isHex c1 = some d1 → b32DecodeChar isHex c2 = some d2 →
      b32DecodeChar isHex c3 = some d3 → b32DecodeChar isHex c4 = some d4 →
      b32DecodeChar isHex c5 = some d5 → b32DecodeChar isHex c6 = some d6 →
      (d6.toNat % 8 ≠ 0 → b32Dec4 isHex c0 c1 c2 c3 c4 c5 c6 = none) ∧
      (d6.toNat % 8 = 0 → ∃ bs, b32Dec4 isHex c0 c1 c2 c3 c4 c5 c6 = some bs ∧ bs.length = 4)) := by
  constructor
  · intro hbad
    dsimp only [b32Dec4]
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    cases h5 : b32DecodeChar isHex c5 <;> first | rfl |
    cases h6 : b32DecodeChar isHex c6 <;> first | rfl |
    (rcases hbad with h | h | h | h | h | h | h
      <;> simp [h0, h1, h2, h3, h4, h5, h6] at h)
  · intro d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6
    dsimp only [b32Dec4]
    simp only [h0, h1, h2, h3, h4, h5, h6]
    constructor
    · intro hne; simp [beq_false_of_ne hne]
    · intro hz; simp [hz]

private theorem b32Tail2_spec (isHex usePad : Bool) (c0 c1 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, 61, 61, 61, 61, 61, 61] else t = [c0, c1]) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      (d1.toNat % 4 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d1.toNat % 4 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 1)) := by
  cases usePad
  · simp at ht; subst ht
    dsimp only [b32DecodeBytes]; exact b32Dec1_spec isHex c0 c1
  · simp at ht; subst ht
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    simpa using b32Dec1_spec isHex c0 c1

private theorem b32_ne61_of_some {isHex : Bool} {c d : UInt8}
    (h : b32DecodeChar isHex c = some d) : c ≠ 61 := by
  intro heq; subst heq; simp [b32DecodeChar_pad] at h

private theorem b32Tail4_spec (isHex usePad : Bool) (c0 c1 c2 c3 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, c3, 61, 61, 61, 61] else t = [c0, c1, c2, c3])
    (hne23 : usePad = true → (c2 = 61 ∧ c3 = 61 → False)) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1 d2 d3, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      (d3.toNat % 16 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d3.toNat % 16 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 2)) := by
  cases usePad
  · simp at ht; subst ht
    dsimp only [b32DecodeBytes]; exact b32Dec2_spec isHex c0 c1 c2 c3
  · simp at ht; subst ht
    have hsp := b32Dec2_spec isHex c0 c1 c2 c3
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    constructor
    · intro hbad
      by_cases h2 : c2 = 61
      · have h3 : c3 ≠ 61 := fun h => absurd ⟨h2, h⟩ (hne23 rfl)
        simp [h2, h3, b32DecodeChar_pad]
      · by_cases h3 : c3 = 61
        · simp [h2, h3, b32DecodeChar_pad]
        · simp [h2, h3, hsp.1 hbad]
    · intro d0 d1 d2 d3 h0 h1 h2 h3
      have hn2 : c2 ≠ 61 := b32_ne61_of_some h2
      have hn3 : c3 ≠ 61 := b32_ne61_of_some h3
      simpa [hn2, hn3] using hsp.2 d0 d1 d2 d3 h0 h1 h2 h3

private theorem b32Tail5_spec (isHex usePad : Bool) (c0 c1 c2 c3 c4 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, c3, c4, 61, 61, 61] else t = [c0, c1, c2, c3, c4])
    (hne4 : usePad = true → c4 ≠ 61) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
        b32DecodeChar isHex c4 = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1 d2 d3 d4, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      b32DecodeChar isHex c4 = some d4 →
      (d4.toNat % 2 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d4.toNat % 2 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 3)) := by
  cases usePad
  · simp at ht; subst ht
    dsimp only [b32DecodeBytes]; exact b32Dec3_spec isHex c0 c1 c2 c3 c4
  · simp at ht; subst ht
    have hn4 : c4 ≠ 61 := hne4 rfl
    have hsp := b32Dec3_spec isHex c0 c1 c2 c3 c4
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    constructor
    · intro hbad
      by_cases h2 : c2 = 61
      · simp [h2, hn4, b32DecodeChar_pad]
      · by_cases h3 : c3 = 61
        · simp [h2, h3, hn4, b32DecodeChar_pad]
        · simp [h2, h3, hn4, hsp.1 hbad]
    · intro d0 d1 d2 d3 d4 h0 h1 h2 h3 h4
      have hn2 : c2 ≠ 61 := b32_ne61_of_some h2
      have hn3 : c3 ≠ 61 := b32_ne61_of_some h3
      simpa [hn2, hn3, hn4] using hsp.2 d0 d1 d2 d3 d4 h0 h1 h2 h3 h4

private theorem b32Tail7_spec (isHex usePad : Bool) (c0 c1 c2 c3 c4 c5 c6 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, c3, c4, c5, c6, 61] else t = [c0, c1, c2, c3, c4, c5, c6])
    (hne56 : usePad = true → (c5 = 61 ∧ c6 = 61 → False)) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
        b32DecodeChar isHex c4 = none ∨ b32DecodeChar isHex c5 = none ∨
        b32DecodeChar isHex c6 = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1 d2 d3 d4 d5 d6, b32DecodeChar isHex c0 = some d0 →
      b32DecodeChar isHex c1 = some d1 → b32DecodeChar isHex c2 = some d2 →
      b32DecodeChar isHex c3 = some d3 → b32DecodeChar isHex c4 = some d4 →
      b32DecodeChar isHex c5 = some d5 → b32DecodeChar isHex c6 = some d6 →
      (d6.toNat % 8 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d6.toNat % 8 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 4)) := by
  cases usePad
  · simp at ht; subst ht
    dsimp only [b32DecodeBytes]; exact b32Dec4_spec isHex c0 c1 c2 c3 c4 c5 c6
  · simp at ht; subst ht
    have hsp := b32Dec4_spec isHex c0 c1 c2 c3 c4 c5 c6
    have hn56 : c5 ≠ 61 ∨ c6 ≠ 61 := by
      by_cases h5 : c5 = 61
      · right; exact fun h6 => absurd ⟨h5, h6⟩ (hne56 rfl)
      · left; exact h5
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    constructor
    · intro hbad
      rcases hn56 with h5 | h6
      · by_cases h2 : c2 = 61
        · simp [h2, h5, b32DecodeChar_pad]
        · by_cases h3 : c3 = 61
          · simp [h2, h3, h5, b32DecodeChar_pad]
          · by_cases h4 : c4 = 61
            · simp [h2, h3, h4, h5, b32DecodeChar_pad]
            · by_cases h6 : c6 = 61
              · simp [h2, h3, h4, h5, h6, b32DecodeChar_pad]
              · simp [h2, h3, h4, h5, h6, hsp.1 hbad]
      · by_cases h2 : c2 = 61
        · simp [h2, h6, b32DecodeChar_pad]
        · by_cases h3 : c3 = 61
          · simp [h2, h3, h6, b32DecodeChar_pad]
          · by_cases h4 : c4 = 61
            · simp [h2, h3, h4, h6, b32DecodeChar_pad]
            · by_cases h5 : c5 = 61
              · simp [h2, h3, h4, h5, h6, b32DecodeChar_pad]
              · simp [h2, h3, h4, h5, h6, hsp.1 hbad]
    · intro d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6
      have hn2 : c2 ≠ 61 := b32_ne61_of_some h2
      have hn3 : c3 ≠ 61 := b32_ne61_of_some h3
      have hn4 : c4 ≠ 61 := b32_ne61_of_some h4
      have hn5 : c5 ≠ 61 := b32_ne61_of_some h5
      have hn6 : c6 ≠ 61 := b32_ne61_of_some h6
      simpa [hn2, hn3, hn4, hn5, hn6] using
        hsp.2 d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6

private theorem b32Tail8_spec (isHex : Bool) (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8) (hne7 : c7 ≠ 61) :
    ((b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
        b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
        b32DecodeChar isHex c4 = none ∨ b32DecodeChar isHex c5 = none ∨
        b32DecodeChar isHex c6 = none ∨ b32DecodeChar isHex c7 = none) →
      b32DecodeBytes isHex true [c0, c1, c2, c3, c4, c5, c6, c7] = none) ∧
    (∀ d0 d1 d2 d3 d4 d5 d6 d7, b32DecodeChar isHex c0 = some d0 →
      b32DecodeChar isHex c1 = some d1 → b32DecodeChar isHex c2 = some d2 →
      b32DecodeChar isHex c3 = some d3 → b32DecodeChar isHex c4 = some d4 →
      b32DecodeChar isHex c5 = some d5 → b32DecodeChar isHex c6 = some d6 →
      b32DecodeChar isHex c7 = some d7 →
      ∃ bs, b32DecodeBytes isHex true [c0, c1, c2, c3, c4, c5, c6, c7] = some bs ∧
        bs.length = 5) := by
  have hc7 : (c7 == 61) = false := beq_false_of_ne hne7
  dsimp only [b32DecodeBytes, List.isEmpty_nil]
  constructor
  · intro hbad
    simp only [Bool.true_and, hc7, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    cases h5 : b32DecodeChar isHex c5 <;> first | rfl |
    cases h6 : b32DecodeChar isHex c6 <;> first | rfl |
    cases h7 : b32DecodeChar isHex c7 <;> first | rfl |
    (rcases hbad with h | h | h | h | h | h | h | h
      <;> simp [h0, h1, h2, h3, h4, h5, h6, h7] at h)
  · intro d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7
    simp [hc7, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem wp_cmpU8_eq {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b : Val .u8) (m : _root_.Mem 64) (hQ : Q (a == b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .eq (.var a) (u8 b)) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  exact hQ

private theorem b32_add_lt_of_le {b k n : Nat} (hk : k < 8) (h : b + 8 ≤ n) : b + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk b) h

private theorem b32_getD_eq {l : List UInt8} {idx : Nat} (hi : idx < l.length) :
    l[idx]?.getD 0 = l[idx]'hi := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem wp_nc_b32 {retTy : HareTy} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} (usePad : Bool) (base r8 : BitVec 64)
    (hBound : usePad = true → base.toNat + 8 ≤ sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m)
    (hQ : Q (if usePad then
        let a2 := sbs.getD (base.toNat + 2) 0
        let a3 := sbs.getD (base.toNat + 3) 0
        let a4 := sbs.getD (base.toNat + 4) 0
        let a5 := sbs.getD (base.toNat + 5) 0
        let a6 := sbs.getD (base.toNat + 6) 0
        let a7 := sbs.getD (base.toNat + 7) 0
        let eq23 := (a2.toBitVec == 61#8) && (a3.toBitVec == 61#8)
        let eq4 := (a4.toBitVec == 61#8)
        let eq56 := (a5.toBitVec == 61#8) && (a6.toBitVec == 61#8)
        let eq7 := (a7.toBitVec == 61#8)
        if eq56 && eq7 then
          if eq23 && eq4 then 2#64 else if eq4 then 4#64 else 5#64
        else if eq7 then 7#64 else 8#64
      else r8) m) :
    Expr.Wp [] Q Qret A
      (ifₕ .var usePad thenₕ
        letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
        letₕ a3 := .sliceIndex (.var src) (.var base +ₕ size 3#64);
        letₕ a4 := .sliceIndex (.var src) (.var base +ₕ size 4#64);
        letₕ a5 := .sliceIndex (.var src) (.var base +ₕ size 5#64);
        letₕ a6 := .sliceIndex (.var src) (.var base +ₕ size 6#64);
        letₕ a7 := .sliceIndex (.var src) (.var base +ₕ size 7#64);
        letₕ eq23 := hAnd (Builders.cmp .eq (.var a2) (u8 61#8))
          (Builders.cmp .eq (.var a3) (u8 61#8));
        letₕ eq4 := Builders.cmp .eq (.var a4) (u8 61#8);
        letₕ eq56 := hAnd (Builders.cmp .eq (.var a5) (u8 61#8))
          (Builders.cmp .eq (.var a6) (u8 61#8));
        letₕ eq7 := Builders.cmp .eq (.var a7) (u8 61#8);
        ifₕ hAnd (.var eq56) (.var eq7) thenₕ
          ifₕ hAnd (.var eq23) (.var eq4) thenₕ size 2#64
          elseₕ ifₕ (.var eq4) thenₕ size 4#64 elseₕ size 5#64
        elseₕ ifₕ (.var eq7) thenₕ size 7#64 elseₕ size 8#64
      elseₕ .var r8) m := by
  by_cases hP : usePad = true
  · have hb : base.toNat + 8 ≤ sbs.length := hBound hP
    have hProps := sliceBytes_props_of_sep hm
    have hlt64 : sbs.length < 2 ^ 64 := hProps.2.1 ▸ src.len.isLt
    have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    have h5 : (5#64 : BitVec 64).toNat = 5 := rfl
    have h6 : (6#64 : BitVec 64).toNat = 6 := rfl
    have h7 : (7#64 : BitVec 64).toNat = 7 := rfl
    have hidx2 : base.toNat + 2 < sbs.length := b32_add_lt_of_le (by decide) hb
    have hidx3 : base.toNat + 3 < sbs.length := b32_add_lt_of_le (by decide) hb
    have hidx4 : base.toNat + 4 < sbs.length := b32_add_lt_of_le (by decide) hb
    have hidx5 : base.toNat + 5 < sbs.length := b32_add_lt_of_le (by decide) hb
    have hidx6 : base.toNat + 6 < sbs.length := b32_add_lt_of_le (by decide) hb
    have hidx7 : base.toNat + 7 < sbs.length := b32_add_lt_of_le (by decide) hb
    have ha2 : sbs[base.toNat + 2]?.getD 0 =
        sbs[base.toNat + (2#64 : BitVec 64).toNat]'hidx2 := b32_getD_eq hidx2
    have ha3 : sbs[base.toNat + 3]?.getD 0 =
        sbs[base.toNat + (3#64 : BitVec 64).toNat]'hidx3 := b32_getD_eq hidx3
    have ha4 : sbs[base.toNat + 4]?.getD 0 =
        sbs[base.toNat + (4#64 : BitVec 64).toNat]'hidx4 := b32_getD_eq hidx4
    have ha5 : sbs[base.toNat + 5]?.getD 0 =
        sbs[base.toNat + (5#64 : BitVec 64).toNat]'hidx5 := b32_getD_eq hidx5
    have ha6 : sbs[base.toNat + 6]?.getD 0 =
        sbs[base.toNat + (6#64 : BitVec 64).toNat]'hidx6 := b32_getD_eq hidx6
    have ha7 : sbs[base.toNat + 7]?.getD 0 =
        sbs[base.toNat + (7#64 : BitVec 64).toNat]'hidx7 := b32_getD_eq hidx7
    refine wp_if_true hP ?_
    refine wp_let (wp_sliceIndex_off base 2#64 hidx2 hm ?_)
    refine wp_let (wp_sliceIndex_off base 3#64 hidx3 hm ?_)
    refine wp_let (wp_sliceIndex_off base 4#64 hidx4 hm ?_)
    refine wp_let (wp_sliceIndex_off base 5#64 hidx5 hm ?_)
    refine wp_let (wp_sliceIndex_off base 6#64 hidx6 hm ?_)
    refine wp_let (wp_sliceIndex_off base 7#64 hidx7 hm ?_)
    refine wp_let (wp_hAnd_cmpU8 _ _ 61#8 61#8 m ?_)
    refine wp_let (wp_cmpU8_eq _ 61#8 m ?_)
    refine wp_let (wp_hAnd_cmpU8 _ _ 61#8 61#8 m ?_)
    refine wp_let (wp_cmpU8_eq _ 61#8 m ?_)
    refine wp_if (wp_hAnd_vars _ _ m ?_)
    simp only [hP, ↓reduceIte, List.getD, ha2, ha3, ha4, ha5, ha6, ha7] at hQ
    constructor
    · intro h567
      refine wp_if (wp_hAnd_vars _ _ m ?_)
      simp only [h567, ↓reduceIte] at hQ
      constructor
      · intro h234
        refine wp_const (t := .size) 2#64 m ?_
        simp only [h234, ↓reduceIte] at hQ; exact hQ
      · intro hn234
        refine wp_if (wp_var (t := .bool) _ m ?_)
        rw [hn234] at hQ
        simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        constructor
        · intro h4t; refine wp_const (t := .size) 4#64 m ?_
          simp only [h4t, ↓reduceIte] at hQ; exact hQ
        · intro h4f; refine wp_const (t := .size) 5#64 m ?_
          simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
    · intro hn567
      refine wp_if (wp_var (t := .bool) _ m ?_)
      rw [hn567] at hQ
      simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      constructor
      · intro h7t; refine wp_const (t := .size) 7#64 m ?_
        simp only [h7t, ↓reduceIte] at hQ; exact hQ
      · intro h7f; refine wp_const (t := .size) 8#64 m ?_
        simp only [h7f, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
  · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
    refine wp_if_false hPf (wp_var (t := .size) r8 m ?_)
    simpa [hPf] using hQ

private theorem b32_getD_drop_lt {l t : List UInt8} {b k : Nat} (ht : l.drop b = t)
    (hk : k < t.length) : l.getD (b + k) 0 = t[k]'hk := by
  have hlt : b + k < l.length := by
    have := hk; rw [← ht, List.length_drop, Nat.lt_sub_iff_add_lt] at this
    exact Nat.add_comm k b ▸ this
  dsimp [List.getD]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  subst ht; exact (List.getElem_drop (xs := l) (i := b) (j := k)).symm

private theorem b32_drop_pad8_getD {l : List UInt8} {b : Nat} {c0 c1 c2 c3 c4 c5 c6 c7 : UInt8}
    (ht : l.drop b = [c0, c1, c2, c3, c4, c5, c6, c7]) :
    l.getD (b + 2) 0 = c2 ∧ l.getD (b + 3) 0 = c3 ∧ l.getD (b + 4) 0 = c4 ∧
    l.getD (b + 5) 0 = c5 ∧ l.getD (b + 6) 0 = c6 ∧ l.getD (b + 7) 0 = c7 :=
  ⟨b32_getD_drop_lt ht (by simp), b32_getD_drop_lt ht (by simp), b32_getD_drop_lt ht (by simp),
   b32_getD_drop_lt ht (by simp), b32_getD_drop_lt ht (by simp), b32_getD_drop_lt ht (by simp)⟩

private theorem b32_elem_of_drop {l t : List UInt8} {b k : Nat} (ht : l.drop b = t)
    (hkb : b + k < l.length) : ∃ hk : k < t.length, l[b + k]'hkb = t[k]'hk := by
  have hk : k < t.length := by
    rw [← ht, List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm b k ▸ hkb)
  refine ⟨hk, ?_⟩
  subst ht; exact (List.getElem_drop (xs := l) (i := b) (j := k)).symm

private theorem b32_drop_len {l : List UInt8} {b r : Nat} (hb : b + r = l.length) :
    (l.drop b).length = r := by
  rw [List.length_drop, ← hb, Nat.add_sub_cancel_left]

private theorem b32_drop_of_len2 {l : List UInt8} {b : Nat} (hb : b + 2 = l.length) :
    ∃ c0 c1, l.drop b = [c0, c1] := by
  have hl := b32_drop_len hb
  rcases h : l.drop b with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;>
    first | exact ⟨_, _, rfl⟩ |
      (have hlen := congrArg List.length h; rw [hl] at hlen; simp at hlen; all_goals omega)

private theorem b32_drop_of_len4 {l : List UInt8} {b : Nat} (hb : b + 4 = l.length) :
    ∃ c0 c1 c2 c3, l.drop b = [c0, c1, c2, c3] := by
  have hl := b32_drop_len hb
  rcases h : l.drop b with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;>
    first | exact ⟨_, _, _, _, rfl⟩ |
      (have hlen := congrArg List.length h; rw [hl] at hlen; simp at hlen; all_goals omega)

private theorem b32_drop_of_len5 {l : List UInt8} {b : Nat} (hb : b + 5 = l.length) :
    ∃ c0 c1 c2 c3 c4, l.drop b = [c0, c1, c2, c3, c4] := by
  have hl := b32_drop_len hb
  rcases h : l.drop b with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩⟩ <;>
    first | exact ⟨_, _, _, _, _, rfl⟩ |
      (have hlen := congrArg List.length h; rw [hl] at hlen; simp at hlen; all_goals omega)

private theorem b32_drop_of_len7 {l : List UInt8} {b : Nat} (hb : b + 7 = l.length) :
    ∃ c0 c1 c2 c3 c4 c5 c6, l.drop b = [c0, c1, c2, c3, c4, c5, c6] := by
  have hl := b32_drop_len hb
  rcases h : l.drop b with
    _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    first | exact ⟨_, _, _, _, _, _, _, rfl⟩ |
      (have hlen := congrArg List.length h; rw [hl] at hlen; simp at hlen; all_goals omega)

private theorem b32_drop_of_len8 {l : List UInt8} {b : Nat} (hb : b + 8 = l.length) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7, l.drop b = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  have hl := b32_drop_len hb
  rcases h : l.drop b with
    _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | exact ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      (have hlen := congrArg List.length h; rw [hl] at hlen; simp at hlen; all_goals omega)

private theorem nat_5n_add_le {n fb k r : Nat} (hk : k ≤ r) (h : 8 * fb + r = n) :
    5 * fb + k ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right fb (by decide)) hk) (Nat.le_of_eq h)

private theorem b32_tail_2_lt_len (fb n : Nat) (h : 8 * fb + 2 = n) : 5 * fb + 1 ≤ n :=
  nat_5n_add_le (Nat.le_succ 1) h

private theorem b32_tail_4_lt_len (fb n : Nat) (h : 8 * fb + 4 = n) : 5 * fb + 2 ≤ n :=
  nat_5n_add_le (by decide) h

private theorem b32_tail_5_lt_len (fb n : Nat) (h : 8 * fb + 5 = n) : 5 * fb + 3 ≤ n :=
  nat_5n_add_le (by decide) h

private theorem b32_tail_7_lt_len (fb n : Nat) (h : 8 * fb + 7 = n) : 5 * fb + 4 ≤ n :=
  nat_5n_add_le (by decide) h

private theorem b32_tail_pad_lt_len {k : Nat} (hk : k ≤ 8) (fb n : Nat) (h : 8 * fb + 8 = n) :
    5 * fb + k ≤ n :=
  nat_5n_add_le hk h

private theorem b32_or_none_2 {isHex : Bool} {c0 c1 : UInt8} {k : Nat} (hk : k < 2)
    (h : b32DecodeChar isHex ([c0, c1][k]'hk) = none) :
    b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none := by
  cases k with
  | zero => exact Or.inl h
  | succ k => cases k with
    | zero => exact Or.inr h
    | succ _ => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))

private theorem b32_or_none_4 {isHex : Bool} {c0 c1 c2 c3 : UInt8} {k : Nat} (hk : k < 4)
    (h : b32DecodeChar isHex ([c0, c1, c2, c3][k]'hk) = none) :
    b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
    b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none := by
  rcases k with _ | _ | _ | _ | k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))

private theorem b32_or_none_5 {isHex : Bool} {c0 c1 c2 c3 c4 : UInt8} {k : Nat} (hk : k < 5)
    (h : b32DecodeChar isHex ([c0, c1, c2, c3, c4][k]'hk) = none) :
    b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
    b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
    b32DecodeChar isHex c4 = none := by
  rcases k with _ | _ | _ | _ | _ | k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))

private theorem b32_or_none_7 {isHex : Bool} {c0 c1 c2 c3 c4 c5 c6 : UInt8} {k : Nat}
    (hk : k < 7) (h : b32DecodeChar isHex ([c0, c1, c2, c3, c4, c5, c6][k]'hk) = none) :
    b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
    b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
    b32DecodeChar isHex c4 = none ∨ b32DecodeChar isHex c5 = none ∨
    b32DecodeChar isHex c6 = none := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))

private theorem b32_or_none_8 {isHex : Bool} {c0 c1 c2 c3 c4 c5 c6 c7 : UInt8} {k : Nat}
    (hk : k < 8)
    (h : b32DecodeChar isHex ([c0, c1, c2, c3, c4, c5, c6, c7][k]'hk) = none) :
    b32DecodeChar isHex c0 = none ∨ b32DecodeChar isHex c1 = none ∨
    b32DecodeChar isHex c2 = none ∨ b32DecodeChar isHex c3 = none ∨
    b32DecodeChar isHex c4 = none ∨ b32DecodeChar isHex c5 = none ∨
    b32DecodeChar isHex c6 = none ∨ b32DecodeChar isHex c7 = none := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))

private theorem b32_elem_of_drop_prefix {sbs t suf : List UInt8} {b k : Nat}
    (ht : sbs.drop b = t ++ suf) (hk : k < t.length) (hkb : b + k < sbs.length) :
    sbs[b + k]'hkb = t[k]'hk := by
  have h1 := (b32_elem_of_drop ht hkb).2
  have h2 : (t ++ suf)[k]'(b32_elem_of_drop ht hkb).1 = t[k]'hk := List.getElem_append_left hk
  exact h1.trans h2

private theorem b32_pre_list {isHex : Bool} {sbs t suf : List UInt8} {b : Nat} (i nc : Nat)
    (ht : sbs.drop b = t ++ suf) (hi : i < nc) (htLen : t.length = nc) (hbLe : b + nc ≤ sbs.length)
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < nc →
      (b32DecodeChar isHex sbs[b + k]).isSome = true) :
    ∃ d, b32DecodeChar isHex (t[i]'(htLen ▸ hi)) = some d := by
  have hkb : b + i < sbs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b) hbLe
  rw [← b32_elem_of_drop_prefix ht (htLen ▸ hi) hkb]
  exact Option.isSome_iff_exists.mp (hPre i hkb hi)

private theorem b32_last_list {isHex : Bool} {sbs t suf : List UInt8} {b : Nat} (nc : Nat)
    {dLast : UInt8} (ht : sbs.drop b = t ++ suf) (hpos : 0 < nc) (htLen : t.length = nc)
    (hkb : b + (nc - 1) < sbs.length)
    (hLast : b32DecodeChar isHex (sbs[b + (nc - 1)]'hkb) = some dLast) :
    b32DecodeChar isHex (t[nc - 1]'(by rw [htLen]; exact Nat.sub_lt hpos Nat.zero_lt_one)) =
      some dLast := by
  have hk : nc - 1 < t.length := by rw [htLen]; exact Nat.sub_lt hpos Nat.zero_lt_one
  rw [← b32_elem_of_drop_prefix ht hk hkb]
  exact hLast

private theorem b32_tail2_hts {isHex usePad : Bool} {sbs suf : List UInt8} {b : Nat}
    {c0 c1 dLast : UInt8} (ht : sbs.drop b = [c0, c1] ++ suf) (hbLe : b + 2 ≤ sbs.length)
    (htSpec : if usePad then ([c0, c1] ++ suf) = [c0, c1, 61, 61, 61, 61, 61, 61]
      else ([c0, c1] ++ suf) = [c0, c1])
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < 2 →
      (b32DecodeChar isHex sbs[b + k]).isSome = true)
    (hLast : b32DecodeChar isHex (sbs[b + 1]'(Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 1 < 2) b) hbLe)) = some dLast) :
    (dLast.toNat % 4 ≠ 0 → b32DecodeBytes isHex usePad (sbs.drop b) = none) ∧
    (dLast.toNat % 4 = 0 →
      ∃ bs, b32DecodeBytes isHex usePad (sbs.drop b) = some bs ∧ bs.length = 1) := by
  obtain ⟨d0, hd0⟩ := b32_pre_list 0 2 ht (by decide) rfl hbLe hPre
  have hd1 := b32_last_list 2 ht (by decide) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 - 1 < 2) b) hbLe) hLast
  rw [ht]; exact (b32Tail2_spec isHex usePad c0 c1 ([c0, c1] ++ suf) htSpec).2 d0 dLast hd0 hd1

private theorem b32_tail4_hts {isHex usePad : Bool} {sbs suf : List UInt8} {b : Nat}
    {c0 c1 c2 c3 dLast : UInt8} (ht : sbs.drop b = [c0, c1, c2, c3] ++ suf)
    (hbLe : b + 4 ≤ sbs.length)
    (htSpec : if usePad then ([c0, c1, c2, c3] ++ suf) = [c0, c1, c2, c3, 61, 61, 61, 61]
      else ([c0, c1, c2, c3] ++ suf) = [c0, c1, c2, c3])
    (hne23 : usePad = true → (c2 = 61 ∧ c3 = 61 → False))
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < 4 →
      (b32DecodeChar isHex sbs[b + k]).isSome = true)
    (hLast : b32DecodeChar isHex (sbs[b + 3]'(Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 3 < 4) b) hbLe)) = some dLast) :
    (dLast.toNat % 16 ≠ 0 → b32DecodeBytes isHex usePad (sbs.drop b) = none) ∧
    (dLast.toNat % 16 = 0 →
      ∃ bs, b32DecodeBytes isHex usePad (sbs.drop b) = some bs ∧ bs.length = 2) := by
  obtain ⟨d0, hd0⟩ := b32_pre_list 0 4 ht (by decide) rfl hbLe hPre
  obtain ⟨d1, hd1⟩ := b32_pre_list 1 4 ht (by decide) rfl hbLe hPre
  obtain ⟨d2, hd2⟩ := b32_pre_list 2 4 ht (by decide) rfl hbLe hPre
  have hd3 := b32_last_list 4 ht (by decide) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 - 1 < 4) b) hbLe) hLast
  rw [ht]
  exact (b32Tail4_spec isHex usePad c0 c1 c2 c3 ([c0, c1, c2, c3] ++ suf) htSpec hne23).2
    d0 d1 d2 dLast hd0 hd1 hd2 hd3

private theorem b32_tail5_hts {isHex usePad : Bool} {sbs suf : List UInt8} {b : Nat}
    {c0 c1 c2 c3 c4 dLast : UInt8} (ht : sbs.drop b = [c0, c1, c2, c3, c4] ++ suf)
    (hbLe : b + 5 ≤ sbs.length)
    (htSpec : if usePad then ([c0, c1, c2, c3, c4] ++ suf) = [c0, c1, c2, c3, c4, 61, 61, 61]
      else ([c0, c1, c2, c3, c4] ++ suf) = [c0, c1, c2, c3, c4])
    (hne4 : usePad = true → c4 ≠ 61)
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < 5 →
      (b32DecodeChar isHex sbs[b + k]).isSome = true)
    (hLast : b32DecodeChar isHex (sbs[b + 4]'(Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 4 < 5) b) hbLe)) = some dLast) :
    (dLast.toNat % 2 ≠ 0 → b32DecodeBytes isHex usePad (sbs.drop b) = none) ∧
    (dLast.toNat % 2 = 0 →
      ∃ bs, b32DecodeBytes isHex usePad (sbs.drop b) = some bs ∧ bs.length = 3) := by
  obtain ⟨d0, hd0⟩ := b32_pre_list 0 5 ht (by decide) rfl hbLe hPre
  obtain ⟨d1, hd1⟩ := b32_pre_list 1 5 ht (by decide) rfl hbLe hPre
  obtain ⟨d2, hd2⟩ := b32_pre_list 2 5 ht (by decide) rfl hbLe hPre
  obtain ⟨d3, hd3⟩ := b32_pre_list 3 5 ht (by decide) rfl hbLe hPre
  have hd4 := b32_last_list 5 ht (by decide) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 - 1 < 5) b) hbLe) hLast
  rw [ht]
  exact (b32Tail5_spec isHex usePad c0 c1 c2 c3 c4 ([c0, c1, c2, c3, c4] ++ suf) htSpec hne4).2
    d0 d1 d2 d3 dLast hd0 hd1 hd2 hd3 hd4

private theorem b32_tail7_hts {isHex usePad : Bool} {sbs suf : List UInt8} {b : Nat}
    {c0 c1 c2 c3 c4 c5 c6 dLast : UInt8}
    (ht : sbs.drop b = [c0, c1, c2, c3, c4, c5, c6] ++ suf)
    (hbLe : b + 7 ≤ sbs.length)
    (htSpec : if usePad then
        ([c0, c1, c2, c3, c4, c5, c6] ++ suf) = [c0, c1, c2, c3, c4, c5, c6, 61]
      else ([c0, c1, c2, c3, c4, c5, c6] ++ suf) = [c0, c1, c2, c3, c4, c5, c6])
    (hne56 : usePad = true → (c5 = 61 ∧ c6 = 61 → False))
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < 7 →
      (b32DecodeChar isHex sbs[b + k]).isSome = true)
    (hLast : b32DecodeChar isHex (sbs[b + 6]'(Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 6 < 7) b) hbLe)) = some dLast) :
    (dLast.toNat % 8 ≠ 0 → b32DecodeBytes isHex usePad (sbs.drop b) = none) ∧
    (dLast.toNat % 8 = 0 →
      ∃ bs, b32DecodeBytes isHex usePad (sbs.drop b) = some bs ∧ bs.length = 4) := by
  obtain ⟨d0, hd0⟩ := b32_pre_list 0 7 ht (by decide) rfl hbLe hPre
  obtain ⟨d1, hd1⟩ := b32_pre_list 1 7 ht (by decide) rfl hbLe hPre
  obtain ⟨d2, hd2⟩ := b32_pre_list 2 7 ht (by decide) rfl hbLe hPre
  obtain ⟨d3, hd3⟩ := b32_pre_list 3 7 ht (by decide) rfl hbLe hPre
  obtain ⟨d4, hd4⟩ := b32_pre_list 4 7 ht (by decide) rfl hbLe hPre
  obtain ⟨d5, hd5⟩ := b32_pre_list 5 7 ht (by decide) rfl hbLe hPre
  have hd6 := b32_last_list 7 ht (by decide) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 - 1 < 7) b) hbLe) hLast
  rw [ht]
  exact (b32Tail7_spec isHex usePad c0 c1 c2 c3 c4 c5 c6
      ([c0, c1, c2, c3, c4, c5, c6] ++ suf) htSpec hne56).2
    d0 d1 d2 d3 d4 d5 dLast hd0 hd1 hd2 hd3 hd4 hd5 hd6

private theorem b32_tail_finish {isHex usePad : Bool} {sbs pref bs : List UInt8}
    {fbBV ncBV fOutBV outTailBV : BitVec 64} {m : _root_.Mem 64}
    {Q : Post .size}
    (hSp' : ∀ r, b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex usePad sbs =
        match r with | some suf => some (pref ++ suf) | none => none)
    (hbs : b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = some bs)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat)
    (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hOutTail : outTailBV = ((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat)
    (hncLe8 : ncBV.toNat ≤ 8)
    (hbsLen : bs.length = (5 * ncBV.toNat) / 8)
    (hTotalLe : 5 * fbBV.toNat + bs.length ≤ sbs.length)
    (hSbsLt : sbs.length < 2 ^ 64)
    (hSome : ∀ out, b32DecodeBytes isHex usePad sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Q (fOutBV + outTailBV) m := by
  have hOut := hSp' (some bs) hbs
  have hShl : (ncBV <<< (2#32).toNat).toNat = 4 * ncBV.toNat := by
    rw [BitVec.toNat_shiftLeft, show (2#32 : BitVec 32).toNat = 2 by decide]
    change (ncBV.toNat <<< 2) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt (by omega)]
    omega
  have hMul5 : ((ncBV <<< (2#32).toNat) + ncBV).toNat = 5 * ncBV.toNat := by
    rw [BitVec.toNat_add, hShl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hTailNat : outTailBV.toNat = bs.length := by
    rw [hOutTail, bv64_shr3_toNat, hMul5, hbsLen]
  have hLen : (pref ++ bs).length = (fOutBV + outTailBV).toNat := by
    simp only [List.length_append, hPrefLen]
    rw [BitVec.toNat_add, hfOutNat, hTailNat, Nat.mod_eq_of_lt (by omega)]
  have hLeSbs : (pref ++ bs).length ≤ sbs.length := by
    simp only [List.length_append, hPrefLen]; omega
  have hBV : BitVec.ofNat 64 (pref ++ bs).length = fOutBV + outTailBV :=
    BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLen])
  exact hBV ▸ hSome (pref ++ bs) hOut hLeSbs

private theorem b32_tail_mask_ok {isHex usePad : Bool} {sbs pref : List UInt8}
    {fbBV ncBV fOutBV outTailBV : BitVec 64} {m : _root_.Mem 64}
    {Q : Post .size} {dLast : UInt8} {mask : Nat}
    (hm : mask = 0 ∨ mask = 1 ∨ mask = 3 ∨ mask = 7 ∨ mask = 15)
    (hSp' : ∀ r, b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex usePad sbs =
        match r with | some suf => some (pref ++ suf) | none => none)
    (hts : (dLast.toNat % (mask + 1) ≠ 0 →
        b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = none) ∧
      (dLast.toNat % (mask + 1) = 0 →
        ∃ bs, b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = some bs ∧
          bs.length = (5 * ncBV.toNat) / 8))
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat)
    (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hOutTail : outTailBV = ((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat)
    (hncLe8 : ncBV.toNat ≤ 8)
    (hTailLe : 5 * fbBV.toNat + (5 * ncBV.toNat) / 8 ≤ sbs.length)
    (hSbsLt : sbs.length < 2 ^ 64)
    (hNone : b32DecodeBytes isHex usePad sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b32DecodeBytes isHex usePad sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    (BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 mask ≠ 0#64 →
      Q 0xffffffffffffffff#64 m) ∧
    (BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 mask = 0#64 →
      Q (fOutBV + outTailBV) m) := by
  rw [bit64_and_mask_ne_zero hm, bit64_and_mask_eq_zero hm]
  constructor
  · intro hne; exact hNone (hSp' none (hts.1 hne))
  · intro hz
    obtain ⟨bs, hbs, hbsLen⟩ := hts.2 hz
    exact b32_tail_finish hSp' hbs hfOutNat hPrefLen hOutTail hncLe8 hbsLen
      (by omega) hSbsLt hSome

private theorem b32_pre_char {isHex : Bool} {sbs : List UInt8} {b nc i : Nat}
    (hBound : b + nc ≤ sbs.length) (hi : i < nc)
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < nc →
      (b32DecodeChar isHex sbs[b + k]).isSome = true) :
    ∃ d, b32DecodeChar isHex (sbs[b + i]'(by omega)) = some d :=
  Option.isSome_iff_exists.mp (hPre i (by omega) hi)

private theorem b32_pad_tail_class (c2 c3 c4 c5 c6 c7 : UInt8) :
    let eq23 := (c2.toBitVec == 61#8) && (c3.toBitVec == 61#8)
    let eq4 := c4.toBitVec == 61#8
    let eq56 := (c5.toBitVec == 61#8) && (c6.toBitVec == 61#8)
    let eq7 := c7.toBitVec == 61#8
    let ncBV : BitVec 64 := if eq56 && eq7 then
        if eq23 && eq4 then 2#64 else if eq4 then 4#64 else 5#64
      else if eq7 then 7#64 else 8#64
    (ncBV = 2#64 ∧ c2 = 61 ∧ c3 = 61 ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
    (ncBV = 4#64 ∧ ¬(c2 = 61 ∧ c3 = 61) ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
    (ncBV = 5#64 ∧ c4 ≠ 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
    (ncBV = 7#64 ∧ ¬(c5 = 61 ∧ c6 = 61) ∧ c7 = 61) ∨
    (ncBV = 8#64 ∧ c7 ≠ 61) := by
  dsimp only
  have heq61 : ∀ x : UInt8, (x.toBitVec == 61#8) = (x == 61) := fun x => by
    rw [show (61#8 : BitVec 8) = (61 : UInt8).toBitVec by rfl, u8_toBV_beq]
  simp only [heq61]
  by_cases hc7 : c7 = 61
  · by_cases h56 : c5 = 61 ∧ c6 = 61
    · by_cases hc4 : c4 = 61
      · by_cases h23 : c2 = 61 ∧ c3 = 61
        · left; simp [hc7, h56.1, h56.2, hc4, h23.1, h23.2]
        · right; left
          have h23f : ((c2 == 61) && (c3 == 61)) = false := by
            by_cases h2 : c2 = 61
            · simp [beq_false_of_ne (fun h => h23 ⟨h2, h⟩)]
            · simp [beq_false_of_ne h2]
          simp [hc7, h56.1, h56.2, hc4, h23f, h23]
      · right; right; left; simp [hc7, h56.1, h56.2, beq_false_of_ne hc4, hc4]
    · right; right; right; left
      have h56f : ((c5 == 61) && (c6 == 61)) = false := by
        by_cases h5 : c5 = 61
        · simp [beq_false_of_ne (fun h => h56 ⟨h5, h⟩)]
        · simp [beq_false_of_ne h5]
      simp [hc7, h56f, h56]
  · right; right; right; right; simp [beq_false_of_ne hc7, hc7]

private theorem b32_pad_tail_invalid_core {isHex : Bool} {sbs : List UInt8}
    {fbBV baseBV ncBV : BitVec 64} {k : Nat} {c0 c1 c2 c3 c4 c5 c6 c7 : UInt8}
    (hBaseNat : baseBV.toNat = 8 * fbBV.toNat)
    (hDrop8 : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4, c5, c6, c7])
    (hk : k < ncBV.toNat) (hkb : baseBV.toNat + k < sbs.length)
    (hnone : b32DecodeChar isHex sbs[baseBV.toNat + k] = none)
    (hCls : (ncBV = 2#64 ∧ c2 = 61 ∧ c3 = 61 ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 4#64 ∧ ¬(c2 = 61 ∧ c3 = 61) ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 5#64 ∧ c4 ≠ 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 7#64 ∧ ¬(c5 = 61 ∧ c6 = 61) ∧ c7 = 61) ∨
      (ncBV = 8#64 ∧ c7 ≠ 61)) :
    b32DecodeBytes isHex true (sbs.drop (8 * fbBV.toNat)) = none := by
  rw [← hBaseNat]
  rcases hCls with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, h23, rfl, rfl, rfl, rfl⟩ | ⟨rfl, h4, rfl, rfl, rfl⟩ |
      ⟨rfl, h56, rfl⟩ | ⟨rfl, h7⟩
  · have ht : sbs.drop baseBV.toNat = [c0, c1] ++ [61, 61, 61, 61, 61, 61] := hDrop8
    rw [b32_elem_of_drop_prefix ht hk hkb] at hnone
    rw [hDrop8]
    exact (b32Tail2_spec isHex true c0 c1 [c0, c1, 61, 61, 61, 61, 61, 61] rfl).1
      (b32_or_none_2 hk hnone)
  · have ht : sbs.drop baseBV.toNat = [c0, c1, c2, c3] ++ [61, 61, 61, 61] := hDrop8
    rw [b32_elem_of_drop_prefix ht hk hkb] at hnone
    rw [hDrop8]
    exact (b32Tail4_spec isHex true c0 c1 c2 c3 [c0, c1, c2, c3, 61, 61, 61, 61]
      rfl (fun _ => h23)).1 (b32_or_none_4 hk hnone)
  · have ht : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4] ++ [61, 61, 61] := hDrop8
    rw [b32_elem_of_drop_prefix ht hk hkb] at hnone
    rw [hDrop8]
    exact (b32Tail5_spec isHex true c0 c1 c2 c3 c4 [c0, c1, c2, c3, c4, 61, 61, 61]
      rfl (fun _ => h4)).1 (b32_or_none_5 hk hnone)
  · have ht : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4, c5, c6] ++ [61] := hDrop8
    rw [b32_elem_of_drop_prefix ht hk hkb] at hnone
    rw [hDrop8]
    exact (b32Tail7_spec isHex true c0 c1 c2 c3 c4 c5 c6 [c0, c1, c2, c3, c4, c5, c6, 61]
      rfl (fun _ => h56)).1 (b32_or_none_7 hk hnone)
  · have hElem8 := b32_elem_of_drop hDrop8 hkb
    rw [hElem8.2] at hnone
    rw [hDrop8]
    exact (b32Tail8_spec isHex c0 c1 c2 c3 c4 c5 c6 c7 h7).1 (b32_or_none_8 hk hnone)

private theorem b32_pad_tail_valid_8 {isHex : Bool} {sbs pref : List UInt8}
    {fbBV fOutBV baseBV : BitVec 64} {m : _root_.Mem 64} {Q : Post .size}
    {c0 c1 c2 c3 c4 c5 c6 c7 dLast : UInt8}
    (hSbsLt : sbs.length < 2 ^ 64) (hBaseLen : baseBV.toNat + 8 = sbs.length)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat)
    (hBaseNat : baseBV.toNat = 8 * fbBV.toNat) (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hDrop8 : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4, c5, c6, c7]) (h7 : c7 ≠ 61)
    (hSp' : ∀ r, b32DecodeBytes isHex true (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex true sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    (hSome : ∀ out, b32DecodeBytes isHex true sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m)
    (hPre : ∀ k, ∀ hk : baseBV.toNat + k < sbs.length, k < 8 →
      (b32DecodeChar isHex sbs[baseBV.toNat + k]).isSome = true)
    (hLast : b32DecodeChar isHex (sbs[baseBV.toNat + 7]'(Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 7 < 8) baseBV.toNat) (Nat.le_of_eq hBaseLen))) =
      some dLast) :
    let outTailBV := ((8#64 <<< (2#32).toNat) + 8#64) >>> (3#32).toNat
    ((BitVec.ofNat 64 dLast.toNat &&& 0#64) ≠ 0#64 → Q 0xffffffffffffffff#64 m) ∧
    ((BitVec.ofNat 64 dLast.toNat &&& 0#64) = 0#64 → Q (fOutBV + outTailBV) m) := by
  have hbLe : baseBV.toNat + 8 ≤ sbs.length := Nat.le_of_eq hBaseLen
  have ht : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4, c5, c6, c7] ++ [] := by simpa using hDrop8
  obtain ⟨d0, hd0⟩ := b32_pre_list 0 8 ht (by decide) rfl hbLe hPre
  obtain ⟨d1, hd1⟩ := b32_pre_list 1 8 ht (by decide) rfl hbLe hPre
  obtain ⟨d2, hd2⟩ := b32_pre_list 2 8 ht (by decide) rfl hbLe hPre
  obtain ⟨d3, hd3⟩ := b32_pre_list 3 8 ht (by decide) rfl hbLe hPre
  obtain ⟨d4, hd4⟩ := b32_pre_list 4 8 ht (by decide) rfl hbLe hPre
  obtain ⟨d5, hd5⟩ := b32_pre_list 5 8 ht (by decide) rfl hbLe hPre
  obtain ⟨d6, hd6⟩ := b32_pre_list 6 8 ht (by decide) rfl hbLe hPre
  have hd7 := b32_last_list 8 ht (by decide) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 8 - 1 < 8) baseBV.toNat) hbLe) hLast
  obtain ⟨bs, hbs, hbsLen⟩ := (b32Tail8_spec isHex c0 c1 c2 c3 c4 c5 c6 c7 h7).2
    d0 d1 d2 d3 d4 d5 d6 dLast hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7
  have hDropFb : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4, c5, c6, c7] := hBaseNat ▸ hDrop8
  have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 0) (by simp)
  have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 0) (by simp)
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 by rfl, hbm, hbz]
  refine ⟨fun h => absurd (Nat.mod_one dLast.toNat) h, fun _ => ?_⟩
  exact b32_tail_finish hSp' (hDropFb ▸ hbs) hfOutNat hPrefLen rfl (by decide) hbsLen
    (nat_5n_add_le (by rw [hbsLen]; decide) (hBaseNat ▸ hBaseLen)) hSbsLt hSome

private theorem b32Validate_pad_tail_valid_aux {isHex : Bool} {sbs pref : List UInt8}
    {fbBV fOutBV baseBV ncBV : BitVec 64} {m : _root_.Mem 64} {Q : Post .size}
    {c0 c1 c2 c3 c4 c5 c6 c7 dLast : UInt8}
    (hSbsLt : sbs.length < 2 ^ 64) (hBaseLen : baseBV.toNat + 8 = sbs.length)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat)
    (hBaseNat : baseBV.toNat = 8 * fbBV.toNat) (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hDrop8 : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4, c5, c6, c7])
    (hSp' : ∀ r, b32DecodeBytes isHex true (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex true sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    (hNone : b32DecodeBytes isHex true sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b32DecodeBytes isHex true sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m)
    (hPre : ∀ k, ∀ hk : baseBV.toNat + k < sbs.length, k < ncBV.toNat →
      (b32DecodeChar isHex sbs[baseBV.toNat + k]).isSome = true)
    (hCls : (ncBV = 2#64 ∧ c2 = 61 ∧ c3 = 61 ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 4#64 ∧ ¬(c2 = 61 ∧ c3 = 61) ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 5#64 ∧ c4 ≠ 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 7#64 ∧ ¬(c5 = 61 ∧ c6 = 61) ∧ c7 = 61) ∨
      (ncBV = 8#64 ∧ c7 ≠ 61))
    (hLast : b32DecodeChar isHex (sbs[baseBV.toNat + (ncBV.toNat - 1)]'(Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by
        rcases hCls with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) _)
      (Nat.le_of_eq hBaseLen))) = some dLast) :
    let pmBV := if ncBV == 2#64 then 3#64 else if ncBV == 4#64 then 15#64
      else if ncBV == 5#64 then 1#64 else if ncBV == 7#64 then 7#64 else 0#64
    let outTailBV := ((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat
    ((BitVec.ofNat 64 dLast.toNat &&& pmBV) ≠ 0#64 → Q 0xffffffffffffffff#64 m) ∧
    ((BitVec.ofNat 64 dLast.toNat &&& pmBV) = 0#64 → Q (fOutBV + outTailBV) m) := by
  have h8len : 8 * fbBV.toNat + 8 = sbs.length := hBaseNat ▸ hBaseLen
  have h8le : 8 * fbBV.toNat + 8 ≤ sbs.length := Nat.le_of_eq h8len
  rcases hCls with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, h23, rfl, rfl, rfl, rfl⟩ | ⟨rfl, h4, rfl, rfl, rfl⟩ |
      ⟨rfl, h56, rfl⟩ | ⟨rfl, h7⟩
  · have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1] ++ [61, 61, 61, 61, 61, 61] :=
      hBaseNat ▸ hDrop8
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 2 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail2_hts (usePad := true) ht
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) h8le) rfl hPre'
      (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 3) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 3) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 2#64) (mask := 3) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_pad_lt_len (by decide) _ _ h8len) hSbsLt hNone hSome
  · have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3] ++ [61, 61, 61, 61] :=
      hBaseNat ▸ hDrop8
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 4 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail4_hts (usePad := true) ht
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) h8le) rfl (fun _ => h23) hPre'
      (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 15) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 15) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 4#64) (mask := 15) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_pad_lt_len (by decide) _ _ h8len) hSbsLt hNone hSome
  · have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4] ++ [61, 61, 61] :=
      hBaseNat ▸ hDrop8
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 5 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail5_hts (usePad := true) ht
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) h8le) rfl (fun _ => h4) hPre'
      (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 1) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 1) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 5#64) (mask := 1) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_pad_lt_len (by decide) _ _ h8len) hSbsLt hNone hSome
  · have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4, c5, c6] ++ [61] :=
      hBaseNat ▸ hDrop8
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 7 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail7_hts (usePad := true) ht
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) h8le) rfl (fun _ => h56) hPre'
      (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 7) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 7) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 7#64) (mask := 7) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_pad_lt_len (by decide) _ _ h8len) hSbsLt hNone hSome
  · exact b32_pad_tail_valid_8 hSbsLt hBaseLen hfOutNat hBaseNat hPrefLen hDrop8 h7 hSp' hSome
      hPre (by simpa using hLast)

private theorem b32Validate_pad_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs pref : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (isHex : Bool) (fbBV fOutBV baseBV : BitVec 64)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m) (hSbsLt : sbs.length < 2 ^ 64) (hPos : 0 < sbs.length)
    (hOkLen : sbs.length % 8 = 0) (hfbNat : fbBV.toNat = sbs.length / 8 - 1)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat) (hBaseNat : baseBV.toNat = 8 * fbBV.toNat)
    (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hSp' : ∀ r, b32DecodeBytes isHex true (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex true sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b32DecodeBytes isHex true sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b32DecodeBytes isHex true sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    let a2 := sbs.getD (baseBV.toNat + 2) 0
    let a3 := sbs.getD (baseBV.toNat + 3) 0
    let a4 := sbs.getD (baseBV.toNat + 4) 0
    let a5 := sbs.getD (baseBV.toNat + 5) 0
    let a6 := sbs.getD (baseBV.toNat + 6) 0
    let a7 := sbs.getD (baseBV.toNat + 7) 0
    let eq23 := (a2.toBitVec == 61#8) && (a3.toBitVec == 61#8)
    let eq4 := (a4.toBitVec == 61#8)
    let eq56 := (a5.toBitVec == 61#8) && (a6.toBitVec == 61#8)
    let eq7 := (a7.toBitVec == 61#8)
    let ncBV := if eq56 && eq7 then
        if eq23 && eq4 then 2#64 else if eq4 then 4#64 else 5#64
      else if eq7 then 7#64 else 8#64
    (HareCmp.evalBits false HareCmp.eq ncBV 0#64 = true →
      Expr.Wp [] Q Qret A (.var (V := Val) (t := .size) fOutBV) m) ∧
    (HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false →
      Expr.Wp [] Q Qret A
        (letₕ pm := ifₕ (Builders.cmp .eq (.var ncBV) (size 2#64)) thenₕ size 3#64
          elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 4#64)) thenₕ size 15#64
          elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 5#64)) thenₕ size 1#64
          elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 7#64)) thenₕ size 7#64
          elseₕ size 0#64;
        letₕ outTail := ((.var ncBV <<ₕ u32 2#32) +ₕ .var ncBV) >>ₕ u32 3#32;
        letₕ okRet := .var fOutBV +ₕ .var outTail;
        tailCharsCheckExpr fDec src baseBV flags ncBV pm okRet) m) := by
  intro a2 a3 a4 a5 a6 a7 eq23 eq4 eq56 eq7 ncBV
  have hBaseLen : baseBV.toNat + 8 = sbs.length := by rw [hBaseNat, hfbNat]; omega
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hDrop8⟩ := b32_drop_of_len8 hBaseLen
  obtain ⟨ha2, ha3, ha4, ha5, ha6, ha7⟩ := b32_drop_pad8_getD hDrop8
  have hCls : (ncBV = 2#64 ∧ c2 = 61 ∧ c3 = 61 ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 4#64 ∧ ¬(c2 = 61 ∧ c3 = 61) ∧ c4 = 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 5#64 ∧ c4 ≠ 61 ∧ c5 = 61 ∧ c6 = 61 ∧ c7 = 61) ∨
      (ncBV = 7#64 ∧ ¬(c5 = 61 ∧ c6 = 61) ∧ c7 = 61) ∨
      (ncBV = 8#64 ∧ c7 ≠ 61) := by
    simpa only [ncBV, eq56, eq7, eq23, eq4, a2, a3, a4, a5, a6, a7,
      ha2, ha3, ha4, ha5, ha6, ha7] using b32_pad_tail_class c2 c3 c4 c5 c6 c7
  have hncPos : 1 ≤ ncBV.toNat := by
    rcases hCls with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have hncLe8 : ncBV.toNat ≤ 8 := by
    rcases hCls with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have hne0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false :=
    beq_false_of_ne fun h => by rw [h] at hncPos; exact absurd hncPos (by decide)
  constructor
  · intro h; exact absurd h (by rw [hne0]; decide)
  · intro _
    refine wp_let (wp_pm_b32 ncBV m ?_)
    refine wp_let (wp_outTail_b32 ncBV m ?_)
    refine wp_let (wp_addSize fOutBV _ m ?_)
    refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV ncBV _ _
      hDecSpec hncPos hncLe8
      (Nat.le_trans (Nat.add_le_add_left hncLe8 _) (Nat.le_of_eq hBaseLen)) hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      exact hNone (hSp' none (b32_pad_tail_invalid_core hBaseNat hDrop8 hk hkb hnone hCls))
    · intro dLast hPre hLast
      exact b32Validate_pad_tail_valid_aux hSbsLt hBaseLen hfOutNat hBaseNat hPrefLen hDrop8
        hSp' hNone hSome hPre hCls hLast

private theorem b32_raw_tail_invalid_aux {isHex : Bool} {sbs : List UInt8}
    {fbBV baseBV r8BV : BitVec 64} {k : Nat}
    (hMod : sbs.length % 8 = 2 ∨ sbs.length % 8 = 4 ∨ sbs.length % 8 = 5 ∨ sbs.length % 8 = 7)
    (hr8 : r8BV.toNat = sbs.length % 8) (hfbNat : fbBV.toNat = sbs.length / 8)
    (hBaseNat : baseBV.toNat = 8 * fbBV.toNat) (hk : k < r8BV.toNat)
    (hkb : baseBV.toNat + k < sbs.length)
    (hnone : b32DecodeChar isHex sbs[baseBV.toNat + k] = none) :
    b32DecodeBytes isHex false (sbs.drop (8 * fbBV.toNat)) = none := by
  have hBaseAdd : baseBV.toNat + sbs.length % 8 = sbs.length := by
    rw [hBaseNat, hfbNat]; exact Nat.div_add_mod sbs.length 8
  rw [← hBaseNat]; rw [hr8] at hk
  rcases hMod with hm2 | hm4 | hm5 | hm7
  · rw [hm2] at hBaseAdd hk
    obtain ⟨c0, c1, hd⟩ := b32_drop_of_len2 hBaseAdd
    rw [(b32_elem_of_drop hd hkb).2] at hnone
    rw [hd]
    exact (b32Tail2_spec isHex false c0 c1 [c0, c1] rfl).1 (b32_or_none_2 hk hnone)
  · rw [hm4] at hBaseAdd hk
    obtain ⟨c0, c1, c2, c3, hd⟩ := b32_drop_of_len4 hBaseAdd
    rw [(b32_elem_of_drop hd hkb).2] at hnone
    rw [hd]
    exact (b32Tail4_spec isHex false c0 c1 c2 c3 [c0, c1, c2, c3]
      rfl (fun h => absurd h Bool.false_ne_true)).1 (b32_or_none_4 hk hnone)
  · rw [hm5] at hBaseAdd hk
    obtain ⟨c0, c1, c2, c3, c4, hd⟩ := b32_drop_of_len5 hBaseAdd
    rw [(b32_elem_of_drop hd hkb).2] at hnone
    rw [hd]
    exact (b32Tail5_spec isHex false c0 c1 c2 c3 c4 [c0, c1, c2, c3, c4]
      rfl (fun h => absurd h Bool.false_ne_true)).1 (b32_or_none_5 hk hnone)
  · rw [hm7] at hBaseAdd hk
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, hd⟩ := b32_drop_of_len7 hBaseAdd
    rw [(b32_elem_of_drop hd hkb).2] at hnone
    rw [hd]
    exact (b32Tail7_spec isHex false c0 c1 c2 c3 c4 c5 c6 [c0, c1, c2, c3, c4, c5, c6]
      rfl (fun h => absurd h Bool.false_ne_true)).1 (b32_or_none_7 hk hnone)

private theorem b32_raw_tail_valid_aux {isHex : Bool} {sbs pref : List UInt8}
    {fbBV fOutBV baseBV r8BV : BitVec 64} {m : _root_.Mem 64} {Q : Post .size}
    (hSbsLt : sbs.length < 2 ^ 64)
    (hMod : sbs.length % 8 = 2 ∨ sbs.length % 8 = 4 ∨ sbs.length % 8 = 5 ∨ sbs.length % 8 = 7)
    (hr8 : r8BV.toNat = sbs.length % 8) (hfbNat : fbBV.toNat = sbs.length / 8)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat) (hBaseNat : baseBV.toNat = 8 * fbBV.toNat)
    (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hSp' : ∀ r, b32DecodeBytes isHex false (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex false sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    (hNone : b32DecodeBytes isHex false sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b32DecodeBytes isHex false sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m)
    (dLast : UInt8)
    (hPre : ∀ k, ∀ hk : baseBV.toNat + k < sbs.length, k < r8BV.toNat →
      (b32DecodeChar isHex sbs[baseBV.toNat + k]).isSome = true)
    (hLast : b32DecodeChar isHex (sbs[baseBV.toNat + (r8BV.toNat - 1)]'(by omega)) = some dLast) :
    let pmBV := if r8BV == 2#64 then 3#64 else if r8BV == 4#64 then 15#64
      else if r8BV == 5#64 then 1#64 else if r8BV == 7#64 then 7#64 else 0#64
    let outTailBV := ((r8BV <<< (2#32).toNat) + r8BV) >>> (3#32).toNat
    ((BitVec.ofNat 64 dLast.toNat &&& pmBV) ≠ 0#64 → Q 0xffffffffffffffff#64 m) ∧
    ((BitVec.ofNat 64 dLast.toNat &&& pmBV) = 0#64 → Q (fOutBV + outTailBV) m) := by
  have hBaseAdd : 8 * fbBV.toNat + sbs.length % 8 = sbs.length := by
    rw [hfbNat]; exact Nat.div_add_mod sbs.length 8
  rcases hMod with hm2 | hm4 | hm5 | hm7
  · have hnc2 : r8BV = 2#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm2])
    subst hnc2; rw [hm2] at hBaseAdd
    obtain ⟨c0, c1, hd⟩ := b32_drop_of_len2 hBaseAdd
    have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1] ++ [] := by simpa using hd
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 2 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail2_hts (usePad := false) ht (Nat.le_of_eq hBaseAdd) rfl hPre'
      (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 3) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 3) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 2#64) (mask := 3) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_2_lt_len _ _ hBaseAdd) hSbsLt hNone hSome
  · have hnc4 : r8BV = 4#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm4])
    subst hnc4; rw [hm4] at hBaseAdd
    obtain ⟨c0, c1, c2, c3, hd⟩ := b32_drop_of_len4 hBaseAdd
    have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3] ++ [] := by simpa using hd
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 4 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail4_hts (usePad := false) ht (Nat.le_of_eq hBaseAdd) rfl
      (fun h => absurd h Bool.false_ne_true) hPre' (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 15) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 15) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 4#64) (mask := 15) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_4_lt_len _ _ hBaseAdd) hSbsLt hNone hSome
  · have hnc5 : r8BV = 5#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm5])
    subst hnc5; rw [hm5] at hBaseAdd
    obtain ⟨c0, c1, c2, c3, c4, hd⟩ := b32_drop_of_len5 hBaseAdd
    have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4] ++ [] := by simpa using hd
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 5 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail5_hts (usePad := false) ht (Nat.le_of_eq hBaseAdd) rfl
      (fun h => absurd h Bool.false_ne_true) hPre' (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 1) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 1) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 5#64) (mask := 1) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_5_lt_len _ _ hBaseAdd) hSbsLt hNone hSome
  · have hnc7 : r8BV = 7#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm7])
    subst hnc7; rw [hm7] at hBaseAdd
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, hd⟩ := b32_drop_of_len7 hBaseAdd
    have ht : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4, c5, c6] ++ [] := by simpa using hd
    have hPre' : ∀ k, ∀ hk : 8 * fbBV.toNat + k < sbs.length, k < 7 →
        (b32DecodeChar isHex sbs[8 * fbBV.toNat + k]).isSome = true := hBaseNat ▸ hPre
    have hts := b32_tail7_hts (usePad := false) ht (Nat.le_of_eq hBaseAdd) rfl
      (fun h => absurd h Bool.false_ne_true) hPre' (by simpa [hBaseNat] using hLast)
    change ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 7) ≠ 0#64 →
        Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 7) = 0#64 → Q _ m)
    exact b32_tail_mask_ok (ncBV := 7#64) (mask := 7) (by simp) hSp' hts hfOutNat hPrefLen
      rfl (by decide) (b32_tail_7_lt_len _ _ hBaseAdd) hSbsLt hNone hSome

private theorem b32_raw_mod8_arith {n prefLen : Nat}
    (h136 : n % 8 ≠ 1 ∧ n % 8 ≠ 3 ∧ n % 8 ≠ 6) (hp : prefLen = 5 * (n / 8)) :
    (n % 8 = 0 ∧ n ≤ 8 * (n / 8) ∧ prefLen ≤ n) ∨
    ((n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 7) ∧
      1 ≤ n % 8 ∧ n % 8 ≤ 8 ∧ 8 * (n / 8) + n % 8 ≤ n) := by
  omega

private theorem b32Validate_raw_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs pref : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (isHex : Bool) (r8BV fbBV fOutBV baseBV : BitVec 64)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m) (hSbsLt : sbs.length < 2 ^ 64)
    (hOkLen : sbs.length % 8 ≠ 1 ∧ sbs.length % 8 ≠ 3 ∧ sbs.length % 8 ≠ 6)
    (hr8 : r8BV.toNat = sbs.length % 8) (hfbNat : fbBV.toNat = sbs.length / 8)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat) (hBaseNat : baseBV.toNat = 8 * fbBV.toNat)
    (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hSp' : ∀ r, b32DecodeBytes isHex false (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex false sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b32DecodeBytes isHex false sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b32DecodeBytes isHex false sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    (HareCmp.evalBits false HareCmp.eq r8BV 0#64 = true →
      Expr.Wp [] Q Qret A (.var (V := Val) (t := .size) fOutBV) m) ∧
    (HareCmp.evalBits false HareCmp.eq r8BV 0#64 = false →
      Expr.Wp [] Q Qret A
        (letₕ pm := ifₕ (Builders.cmp .eq (.var r8BV) (size 2#64)) thenₕ size 3#64
          elseₕ ifₕ (Builders.cmp .eq (.var r8BV) (size 4#64)) thenₕ size 15#64
          elseₕ ifₕ (Builders.cmp .eq (.var r8BV) (size 5#64)) thenₕ size 1#64
          elseₕ ifₕ (Builders.cmp .eq (.var r8BV) (size 7#64)) thenₕ size 7#64
          elseₕ size 0#64;
        letₕ outTail := ((.var r8BV <<ₕ u32 2#32) +ₕ .var r8BV) >>ₕ u32 3#32;
        letₕ okRet := .var fOutBV +ₕ .var outTail;
        tailCharsCheckExpr fDec src baseBV flags r8BV pm okRet) m) := by
  rcases b32_raw_mod8_arith hOkLen (hfbNat ▸ hPrefLen) with
      ⟨hm0, hDivLe, hPrefLe⟩ | ⟨hModNz, hPosN, hLe8N, hBndN⟩
  · have hr0 : r8BV = 0#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm0])
    have heq0 : HareCmp.evalBits false HareCmp.eq r8BV 0#64 = true := by rw [hr0]; decide
    constructor
    · intro _
      refine wp_var (t := .size) fOutBV m ?_
      have hDrop0 : sbs.drop (8 * fbBV.toNat) = [] := by
        rw [hfbNat]; exact List.drop_eq_nil_of_le hDivLe
      have hOut := hSp' (some []) (by rw [hDrop0]; rfl)
      simp only [List.append_nil] at hOut
      have hBV : BitVec.ofNat 64 pref.length = fOutBV := BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hPrefLe hSbsLt),
          hPrefLen, hfOutNat])
      exact hBV ▸ hSome pref hOut hPrefLe
    · intro h; exact absurd h (by rw [heq0]; decide)
  · have hPos : 1 ≤ r8BV.toNat := hr8 ▸ hPosN
    have hLe8 : r8BV.toNat ≤ 8 := hr8 ▸ hLe8N
    have hBound : baseBV.toNat + r8BV.toNat ≤ sbs.length := by
      rw [hBaseNat, hfbNat, hr8]; exact hBndN
    have hr8Ne0 : r8BV ≠ 0#64 := fun h => by rw [h] at hPos; exact absurd hPos (by decide)
    have hne0 : HareCmp.evalBits false HareCmp.eq r8BV 0#64 = false := beq_false_of_ne hr8Ne0
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b32 r8BV m ?_)
      refine wp_let (wp_outTail_b32 r8BV m ?_)
      refine wp_let (wp_addSize fOutBV _ m ?_)
      refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV r8BV _ _
        hDecSpec hPos hLe8 hBound hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        exact hNone (hSp' none (b32_raw_tail_invalid_aux hModNz hr8 hfbNat hBaseNat hk hkb hnone))
      · intro dLast hPre hLast
        exact b32_raw_tail_valid_aux hSbsLt hModNz hr8 hfbNat hfOutNat hBaseNat hPrefLen hSp'
          hNone hSome dLast hPre hLast

private theorem b32_len_mod8_bad (usePad : Bool) (r8BV : BitVec 64) {n : Nat}
    (hr8 : r8BV.toNat = n % 8) :
    ((if usePad then (r8BV != 0#64)
        else ((r8BV == 1#64) || ((r8BV == 3#64) || (r8BV == 6#64)))) = true →
      (if usePad then n % 8 ≠ 0 else n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 6)) ∧
    ((if usePad then (r8BV != 0#64)
        else ((r8BV == 1#64) || ((r8BV == 3#64) || (r8BV == 6#64)))) = false →
      (if usePad then n % 8 = 0 else n % 8 ≠ 1 ∧ n % 8 ≠ 3 ∧ n % 8 ≠ 6)) := by
  have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
  have h3Nat : (3#64 : BitVec 64).toNat = 3 := rfl
  have h6Nat : (6#64 : BitVec 64).toNat = 6 := rfl
  cases usePad
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · intro h; rcases h with h1 | h3 | h6
      · left; exact hr8 ▸ h1Nat ▸ congrArg BitVec.toNat (eq_of_beq h1)
      · right; left; exact hr8 ▸ h3Nat ▸ congrArg BitVec.toNat (eq_of_beq h3)
      · right; right; exact hr8 ▸ h6Nat ▸ congrArg BitVec.toNat (eq_of_beq h6)
    · rintro ⟨h1, h3, h6⟩
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have : r8BV = 1#64 := BitVec.eq_of_toNat_eq (hr8.trans h)
        simp [this] at h1
      · have : r8BV = 3#64 := BitVec.eq_of_toNat_eq (hr8.trans h)
        simp [this] at h3
      · have : r8BV = 6#64 := BitVec.eq_of_toNat_eq (hr8.trans h)
        simp [this] at h6
  · simp only [↓reduceIte]
    refine ⟨fun h hMod => ?_, fun h => ?_⟩
    · have : r8BV = 0#64 := BitVec.eq_of_toNat_eq (hr8.trans hMod)
      simp [this] at h
    · have : r8BV = 0#64 := by simpa using h
      exact hr8 ▸ congrArg BitVec.toNat this

private theorem b32_all8_pick {isHex : Bool} {sbs : List UInt8} {b k : Nat}
    (hk : k < 8) (h8b : 8 * b + 7 < sbs.length)
    (h8 : (b32DecodeChar isHex sbs[8 * b]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 1]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 2]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 3]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 4]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 5]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 6]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * b + 7]).isSome = true) :
    (b32DecodeChar isHex (sbs[8 * b + k]'(Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.le_pred_of_lt hk) _) h8b))).isSome = true := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact h8.1
  · exact h8.2.1
  · exact h8.2.2.1
  · exact h8.2.2.2.1
  · exact h8.2.2.2.2.1
  · exact h8.2.2.2.2.2.1
  · exact h8.2.2.2.2.2.2.1
  · exact h8.2.2.2.2.2.2.2
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))

private theorem b32_full_blk_bad_none (isHex : Bool) (n : Nat) (sbs : List UInt8)
    (hMul : n * 8 ≤ sbs.length)
    (hBad : ∃ b, b < n ∧ ∃ k, k < 8 ∧ ∃ hkb : b * 8 + k < sbs.length,
      b32DecodeChar isHex sbs[b * 8 + k] = none) :
    b32DecodeFull isHex n sbs = none := by
  cases hF : b32DecodeFull isHex n sbs
  · rfl
  · exfalso
    have hAll := (b32DecodeFull_isSome_iff isHex n sbs (by rw [Nat.mul_comm]; exact hMul)).mp
      (by rw [hF]; rfl)
    obtain ⟨b, hb, k, hk, hkb, hnone⟩ := hBad
    have h8b : 8 * b + 7 < sbs.length := by omega
    have h8 := hAll b h8b hb
    have hSome := b32_all8_pick hk h8b h8
    have hEq : sbs[b * 8 + k]'hkb = sbs[8 * b + k]'(Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_pred_of_lt hk) _) h8b) := by
      congr 1; omega
    rw [← hEq, hnone] at hSome
    cases hSome

private theorem b32_blkOk_to_all8 {isHex : Bool} {sbs : List UInt8} {n : Nat}
    (hBlkOk : ∀ b, b < n → ∀ k, k < 8 →
      ∃ hkb : b * 8 + k < sbs.length, (b32DecodeChar isHex sbs[b * 8 + k]).isSome = true) :
    ∀ k, ∀ hk : 8 * k + 7 < sbs.length, k < n →
      (b32DecodeChar isHex sbs[8 * k]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 1]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 2]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 3]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 4]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 5]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 6]).isSome = true ∧
      (b32DecodeChar isHex sbs[8 * k + 7]).isSome = true := by
  intro k _ hkb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 0 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 1 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 2 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 3 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 4 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 5 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 6 (by decide); simpa [Nat.mul_comm k 8] using hs
  · obtain ⟨_, hs⟩ := hBlkOk k hkb 7 (by decide); simpa [Nat.mul_comm k 8] using hs

private theorem b32_fb_arith (usePad : Bool) (n : Nat) (hPos : 0 < n) (hLt : n < 2 ^ 64)
    (hOk : if usePad then n % 8 = 0 else n % 8 ≠ 1 ∧ n % 8 ≠ 3 ∧ n % 8 ≠ 6) :
    let fb := if usePad then n / 8 - 1 else n / 8
    fb * 8 ≤ n ∧ 5 * fb < 2 ^ 64 ∧ 8 * fb < 2 ^ 64 := by
  cases usePad <;> simp at hOk ⊢ <;> omega

private theorem bv64_mul5_toNat (x : BitVec 64) (h : 5 * x.toNat < 2 ^ 64) :
    ((x <<< (2#32).toNat) + x).toNat = 5 * x.toNat := by
  have h1 : (x <<< (2#32).toNat).toNat = 4 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, show (2#32 : BitVec 32).toNat = 2 from rfl]
    change (x.toNat <<< 2) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_mul8_toNat (x : BitVec 64) (h : 8 * x.toNat < 2 ^ 64) :
    (x <<< (3#32).toNat).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, show (3#32 : BitVec 32).toNat = 3 from rfl]
  change (x.toNat <<< 3) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm x.toNat 8, Nat.mod_eq_of_lt h]

private theorem b32_pad_base_add8 {n fb base : Nat} (hPos : 0 < n) (hMod : n % 8 = 0)
    (hfb : fb = n / 8 - 1) (hbase : base = 8 * fb) : base + 8 ≤ n := by
  omega

public theorem b32ValidateCountBody_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) =
          !(b32DecodeChar ((flags &&& 1#8) != 0#8) c).isSome →
        (∀ d, b32DecodeChar ((flags &&& 1#8) != 0#8) c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b32DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = none →
      Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out,
      b32DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Expr.Wp [] Q Qret A (b32ValidateCountBody (V := Val) fDec src flags) m := by
  let isHex := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  have hProps := sliceBytes_props_of_sep hm
  have hLenNat : src.len.toNat = sbs.length := hProps.2.1
  have hSbsLt : sbs.length < 2 ^ 64 := hLenNat ▸ src.len.isLt
  unfold b32ValidateCountBody
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_if (wp_cmpSize .eq src.len 0#64 m ?_)
  constructor
  · intro hLen0
    have hNil : sbs = [] := by
      have ht : src.len = 0#64 := by simpa [HareCmp.evalBits] using hLen0
      have hz : sbs.length = 0 := by rw [← hLenNat, ht]; decide
      exact List.eq_nil_of_length_eq_zero hz
    subst hNil
    exact hSome [] rfl (Nat.zero_le _)
  · intro hLenNz
    have hPos : 0 < sbs.length := Nat.pos_of_ne_zero fun h0 => by
      have hz : src.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [hLenNat, h0]; rfl)
      simp [HareCmp.evalBits, hz] at hLenNz
    have hne : sbs ≠ [] := List.ne_nil_of_length_pos hPos
    refine wp_let (wp_bitFlag flags 2#8 m ?_)
    refine wp_let (wp_andSize src.len 7#64 m ?_)
    have hr8 : (src.len &&& 7#64).toNat = sbs.length % 8 := by
      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hLenNat]
    refine wp_let (wp_badLen_b32 usePad (src.len &&& 7#64) m ?_)
    refine wp_if (wp_var (t := .bool) _ m ?_)
    let r8BV := src.len &&& 7#64
    constructor
    · intro hBadBV
      exact hNone (b32DecodeBytes_badLen isHex usePad sbs hne
        ((b32_len_mod8_bad usePad r8BV hr8).1 hBadBV))
    · intro hOkLenBV
      have hOkLen := (b32_len_mod8_bad usePad r8BV hr8).2 hOkLenBV
      have hSp := b32DecodeBytes_split isHex usePad sbs hne hOkLen
      refine wp_let (wp_shrConst src.len 3#32 (by decide) m ?_)
      have hq : (src.len >>> (3#32).toNat).toNat = sbs.length / 8 := by
        rw [bv64_shr3_toNat, hLenNat]
      refine wp_let (wp_fullBlocks usePad (src.len >>> (3#32).toNat) m ?_)
      let fbBV := if usePad then (src.len >>> (3#32).toNat) - 1#64
        else (src.len >>> (3#32).toNat)
      have hfbNat : fbBV.toNat = if usePad then sbs.length / 8 - 1 else sbs.length / 8 := by
        by_cases hP : usePad = true
        · simp only [fbBV, hP, ↓reduceIte]
          have hqPos : 0 < sbs.length / 8 := by
            simp only [hP, ↓reduceIte] at hOkLen
            exact Nat.div_pos (Nat.le_of_dvd hPos (Nat.dvd_of_mod_eq_zero hOkLen)) (by decide)
          have hle1 : (1#64 : BitVec 64) ≤ src.len >>> (3#32).toNat := by
            rw [BitVec.le_def, hq, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hqPos
          rw [BitVec.toNat_sub_of_le hle1, hq, show (1#64 : BitVec 64).toNat = 1 from rfl]
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [fbBV, hPf, Bool.false_eq_true, ↓reduceIte]
          exact hq
      have hArith := b32_fb_arith usePad sbs.length hPos hSbsLt hOkLen
      have hfbMul : fbBV.toNat * 8 ≤ sbs.length := hfbNat ▸ hArith.1
      have h5Lt : 5 * fbBV.toNat < 2 ^ 64 := hfbNat ▸ hArith.2.1
      have h8Lt : 8 * fbBV.toNat < 2 ^ 64 := hfbNat ▸ hArith.2.2
      refine wp_let (wp_mul5_size fbBV m ?_)
      let fOutBV := (fbBV <<< (2#32).toNat) + fbBV
      have hfOutNat : fOutBV.toNat = 5 * fbBV.toNat := bv64_mul5_toNat fbBV h5Lt
      refine wp_let (checkBlocksExpr_wp (b32DecodeChar isHex) flags fbBV 3#32 8
        hDecSpec (by decide) (by decide) hfbMul hm ?_ ?_)
      · intro hBlkBad
        refine wp_if_false rfl ?_
        apply hNone
        rw [hSp]
        have hFullNone : b32DecodeFull isHex
            (if usePad then sbs.length / 8 - 1 else sbs.length / 8) sbs = none := by
          simpa [hfbNat] using b32_full_blk_bad_none isHex fbBV.toNat sbs hfbMul hBlkBad
        rw [hFullNone]
      · intro hBlkOk
        refine wp_if_true rfl ?_
        have hAllBlk8 := b32_blkOk_to_all8 hBlkOk
        have hFullSome : (b32DecodeFull isHex fbBV.toNat sbs).isSome = true :=
          (b32DecodeFull_isSome_iff isHex fbBV.toNat sbs
            (by rw [Nat.mul_comm]; exact hfbMul)).mpr hAllBlk8
        obtain ⟨pref, hPref⟩ := Option.isSome_iff_exists.mp hFullSome
        have hPrefLen : pref.length = 5 * fbBV.toNat :=
          b32DecodeFull_length isHex fbBV.toNat sbs pref hPref
        have hSp' : ∀ r, b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = r →
            b32DecodeBytes isHex usePad sbs = match r with
              | some suf => some (pref ++ suf) | none => none := by
          intro r hr
          rw [hSp]
          have hPref' : b32DecodeFull isHex
              (if usePad = true then sbs.length / 8 - 1 else sbs.length / 8) sbs = some pref := by
            simpa [hfbNat] using hPref
          have hfbEq : (if usePad = true then sbs.length / 8 - 1 else sbs.length / 8) =
              fbBV.toNat := hfbNat.symm
          rw [hPref', hfbEq, hr]
          cases r <;> rfl
        refine wp_let (wp_shlConst fbBV 3#32 (by decide) m ?_)
        let baseBV := fbBV <<< (3#32).toNat
        have hBaseNat : baseBV.toNat = 8 * fbBV.toNat := bv64_mul8_toNat fbBV h8Lt
        refine wp_let (wp_nc_b32 usePad baseBV r8BV (fun hP => by
            simp only [hP, ↓reduceIte] at hOkLen hfbNat
            exact b32_pad_base_add8 hPos hOkLen hfbNat hBaseNat) hm ?_)
        refine wp_if (wp_cmpSize .eq _ 0#64 m ?_)
        let a2 := sbs.getD (baseBV.toNat + 2) 0
        let a3 := sbs.getD (baseBV.toNat + 3) 0
        let a4 := sbs.getD (baseBV.toNat + 4) 0
        let a5 := sbs.getD (baseBV.toNat + 5) 0
        let a6 := sbs.getD (baseBV.toNat + 6) 0
        let a7 := sbs.getD (baseBV.toNat + 7) 0
        let eq23 := (a2.toBitVec == 61#8) && (a3.toBitVec == 61#8)
        let eq4 := (a4.toBitVec == 61#8)
        let eq56 := (a5.toBitVec == 61#8) && (a6.toBitVec == 61#8)
        let eq7 := (a7.toBitVec == 61#8)
        let ncBV := if usePad then
            if eq56 && eq7 then
              if eq23 && eq4 then 2#64 else if eq4 then 4#64 else 5#64
            else if eq7 then 7#64 else 8#64
          else r8BV
        by_cases hP : usePad = true
        · have hUt : ((flags &&& 2#8) != 0#8) = true := hP
          have hOkT : sbs.length % 8 = 0 := by
            simp only [hP, ↓reduceIte] at hOkLen; exact hOkLen
          have hfbT : fbBV.toNat = sbs.length / 8 - 1 := by
            simp only [hP, ↓reduceIte] at hfbNat; exact hfbNat
          have hSpT : ∀ r, b32DecodeBytes isHex true (sbs.drop (8 * fbBV.toNat)) = r →
              b32DecodeBytes isHex true sbs = match r with
                | some suf => some (pref ++ suf) | none => none := by
            intro r hr
            have := hSp' r (by simp only [hP]; exact hr)
            simp only [hP] at this; exact this
          have hNT : b32DecodeBytes isHex true sbs = none → Q 0xffffffffffffffff#64 m := by
            intro h; apply hNone; rw [hUt]; exact h
          have hST : ∀ out, b32DecodeBytes isHex true sbs = some out →
              out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m := by
            intro out ho hl; apply hSome out (by rw [hUt]; exact ho) hl
          simp only [hP, ↓reduceIte]
          exact b32Validate_pad_tail_wp flags isHex fbBV fOutBV baseBV
            hDecSpec hm hSbsLt hPos hOkT hfbT hfOutNat hBaseNat hPrefLen hSpT hNT hST
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          have hUf : ((flags &&& 2#8) != 0#8) = false := hPf
          have hOkF : sbs.length % 8 ≠ 1 ∧ sbs.length % 8 ≠ 3 ∧ sbs.length % 8 ≠ 6 := by
            simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hOkLen; exact hOkLen
          have hfbF : fbBV.toNat = sbs.length / 8 := by
            simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hfbNat; exact hfbNat
          have hSpF : ∀ r, b32DecodeBytes isHex false (sbs.drop (8 * fbBV.toNat)) = r →
              b32DecodeBytes isHex false sbs = match r with
                | some suf => some (pref ++ suf) | none => none := by
            intro r hr
            have := hSp' r (by simp only [hPf]; exact hr)
            simp only [hPf] at this; exact this
          have hNF : b32DecodeBytes isHex false sbs = none → Q 0xffffffffffffffff#64 m := by
            intro h; apply hNone; rw [hUf]; exact h
          have hSF : ∀ out, b32DecodeBytes isHex false sbs = some out →
              out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m := by
            intro out ho hl; apply hSome out (by rw [hUf]; exact ho) hl
          simp only [hPf, Bool.false_eq_true, ↓reduceIte]
          exact b32Validate_raw_tail_wp flags isHex r8BV fbBV fOutBV baseBV
            hDecSpec hm hSbsLt hOkF hr8 hfbF hfOutNat hBaseNat hPrefLen hSpF hNF hSF

end LeanQbe.T.Frontend.Hare.Std
