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
  | [_, _], _, hBad => by
    cases usePad <;> simp at hBad; unfold b32DecodeBytes; simp
  | [_, _, _], _, _ => by cases usePad <;> rfl
  | [_, _, _, _], _, hBad => by
    cases usePad <;> simp at hBad; unfold b32DecodeBytes; simp
  | [_, _, _, _, _], _, hBad => by
    cases usePad <;> simp at hBad; unfold b32DecodeBytes; simp
  | [_, _, _, _, _, _], _, _ => by cases usePad <;> rfl
  | [_, _, _, _, _, _, _], _, hBad => by
    cases usePad <;> simp at hBad; unfold b32DecodeBytes; simp
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _, hBad => by
    cases hP : usePad
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := by intro h; subst h; simp at hBad
      have ih := b32DecodeBytes_badLen isHex false rest hneR
        (by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hBad ⊢; omega)
      simp only [b32DecodeBytes, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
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
      simp only [b32DecodeBytes, Bool.and_true, hEmp, Bool.false_eq_true, ↓reduceIte, ih]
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
    simp only [b32Dec3]
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    (rcases hbad with h | h | h | h | h
      <;> simp [h0, h1, h2, h3, h4] at h)
  · intro d0 d1 d2 d3 d4 h0 h1 h2 h3 h4
    simp only [b32Dec3, h0, h1, h2, h3, h4]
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
    simp only [b32Dec4]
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
    simp only [b32Dec4, h0, h1, h2, h3, h4, h5, h6]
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
    simpa [b32DecodeBytes] using b32Dec1_spec isHex c0 c1
  · simp at ht; subst ht
    simpa [b32DecodeBytes, List.isEmpty_nil] using b32Dec1_spec isHex c0 c1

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
    simpa [b32DecodeBytes] using b32Dec2_spec isHex c0 c1 c2 c3
  · simp at ht; subst ht
    have hsp := b32Dec2_spec isHex c0 c1 c2 c3
    constructor
    · intro hbad
      by_cases h2 : c2 = 61
      · have h3 : c3 ≠ 61 := fun h => absurd ⟨h2, h⟩ (hne23 rfl)
        simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, b32DecodeChar_pad]
      · by_cases h3 : c3 = 61
        · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, b32DecodeChar_pad]
        · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, hsp.1 hbad]
    · intro d0 d1 d2 d3 h0 h1 h2 h3
      have hn2 : c2 ≠ 61 := b32_ne61_of_some h2
      have hn3 : c3 ≠ 61 := b32_ne61_of_some h3
      simpa [b32DecodeBytes, List.isEmpty_nil, hn2, hn3] using hsp.2 d0 d1 d2 d3 h0 h1 h2 h3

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
    simpa [b32DecodeBytes] using b32Dec3_spec isHex c0 c1 c2 c3 c4
  · simp at ht; subst ht
    have hn4 : c4 ≠ 61 := hne4 rfl
    have hsp := b32Dec3_spec isHex c0 c1 c2 c3 c4
    constructor
    · intro hbad
      by_cases h2 : c2 = 61
      · simp [b32DecodeBytes, List.isEmpty_nil, h2, hn4, b32DecodeChar_pad]
      · by_cases h3 : c3 = 61
        · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, hn4, b32DecodeChar_pad]
        · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, hn4, hsp.1 hbad]
    · intro d0 d1 d2 d3 d4 h0 h1 h2 h3 h4
      have hn2 : c2 ≠ 61 := b32_ne61_of_some h2
      have hn3 : c3 ≠ 61 := b32_ne61_of_some h3
      simpa [b32DecodeBytes, List.isEmpty_nil, hn2, hn3, hn4] using
        hsp.2 d0 d1 d2 d3 d4 h0 h1 h2 h3 h4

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
    simpa [b32DecodeBytes] using b32Dec4_spec isHex c0 c1 c2 c3 c4 c5 c6
  · simp at ht; subst ht
    have hsp := b32Dec4_spec isHex c0 c1 c2 c3 c4 c5 c6
    have hn56 : c5 ≠ 61 ∨ c6 ≠ 61 := by
      by_cases h5 : c5 = 61
      · right; exact fun h6 => absurd ⟨h5, h6⟩ (hne56 rfl)
      · left; exact h5
    constructor
    · intro hbad
      rcases hn56 with h5 | h6
      · by_cases h2 : c2 = 61
        · simp [b32DecodeBytes, List.isEmpty_nil, h2, h5, b32DecodeChar_pad]
        · by_cases h3 : c3 = 61
          · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h5, b32DecodeChar_pad]
          · by_cases h4 : c4 = 61
            · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h4, h5, b32DecodeChar_pad]
            · by_cases h6 : c6 = 61
              · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h4, h5, h6, b32DecodeChar_pad]
              · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h4, h5, h6, hsp.1 hbad]
      · by_cases h2 : c2 = 61
        · simp [b32DecodeBytes, List.isEmpty_nil, h2, h6, b32DecodeChar_pad]
        · by_cases h3 : c3 = 61
          · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h6, b32DecodeChar_pad]
          · by_cases h4 : c4 = 61
            · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h4, h6, b32DecodeChar_pad]
            · by_cases h5 : c5 = 61
              · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h4, h5, h6, b32DecodeChar_pad]
              · simp [b32DecodeBytes, List.isEmpty_nil, h2, h3, h4, h5, h6, hsp.1 hbad]
    · intro d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6
      have hn2 : c2 ≠ 61 := b32_ne61_of_some h2
      have hn3 : c3 ≠ 61 := b32_ne61_of_some h3
      have hn4 : c4 ≠ 61 := b32_ne61_of_some h4
      have hn5 : c5 ≠ 61 := b32_ne61_of_some h5
      have hn6 : c6 ≠ 61 := b32_ne61_of_some h6
      simpa [b32DecodeBytes, List.isEmpty_nil, hn2, hn3, hn4, hn5, hn6] using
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
  constructor
  · intro hbad
    simp only [b32DecodeBytes, List.isEmpty_nil, Bool.true_and, hc7, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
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
    simp [b32DecodeBytes, hc7, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem wp_cmpU8_eq {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b : Val .u8) (m : _root_.Mem 64) (hQ : Q (a == b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .eq (.var a) (u8 b)) m := by
  simpa only [Expr.Wp, BinOp.wp, HareCmp.evalBits] using hQ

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
    have h2 : (2#64 : BitVec 64).toNat = 2 := by decide
    have h3 : (3#64 : BitVec 64).toNat = 3 := by decide
    have h4 : (4#64 : BitVec 64).toNat = 4 := by decide
    have h5 : (5#64 : BitVec 64).toNat = 5 := by decide
    have h6 : (6#64 : BitVec 64).toNat = 6 := by decide
    have h7 : (7#64 : BitVec 64).toNat = 7 := by decide
    have hidx2 : base.toNat + (2#64 : BitVec 64).toNat < sbs.length := by rw [h2]; omega
    have hidx3 : base.toNat + (3#64 : BitVec 64).toNat < sbs.length := by rw [h3]; omega
    have hidx4 : base.toNat + (4#64 : BitVec 64).toNat < sbs.length := by rw [h4]; omega
    have hidx5 : base.toNat + (5#64 : BitVec 64).toNat < sbs.length := by rw [h5]; omega
    have hidx6 : base.toNat + (6#64 : BitVec 64).toNat < sbs.length := by rw [h6]; omega
    have hidx7 : base.toNat + (7#64 : BitVec 64).toNat < sbs.length := by rw [h7]; omega
    have ha2 : sbs[base.toNat + 2]?.getD 0 =
        sbs[base.toNat + (2#64 : BitVec 64).toNat]'hidx2 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    have ha3 : sbs[base.toNat + 3]?.getD 0 =
        sbs[base.toNat + (3#64 : BitVec 64).toNat]'hidx3 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    have ha4 : sbs[base.toNat + 4]?.getD 0 =
        sbs[base.toNat + (4#64 : BitVec 64).toNat]'hidx4 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    have ha5 : sbs[base.toNat + 5]?.getD 0 =
        sbs[base.toNat + (5#64 : BitVec 64).toNat]'hidx5 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    have ha6 : sbs[base.toNat + 6]?.getD 0 =
        sbs[base.toNat + (6#64 : BitVec 64).toNat]'hidx6 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    have ha7 : sbs[base.toNat + 7]?.getD 0 =
        sbs[base.toNat + (7#64 : BitVec 64).toNat]'hidx7 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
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

private theorem b32_drop8 (sbs : List UInt8) (b : Nat) (hb : b + 8 = sbs.length) :
    sbs.drop b = [sbs[b]'(by omega), sbs[b + 1]'(by omega), sbs[b + 2]'(by omega),
      sbs[b + 3]'(by omega), sbs[b + 4]'(by omega), sbs[b + 5]'(by omega),
      sbs[b + 6]'(by omega), sbs[b + 7]'(by omega)] := by
  rw [list_drop_eq_cons b sbs (by omega), list_drop_eq_cons (b + 1) sbs (by omega),
    list_drop_eq_cons (b + 2) sbs (by omega), list_drop_eq_cons (b + 3) sbs (by omega),
    list_drop_eq_cons (b + 4) sbs (by omega), list_drop_eq_cons (b + 5) sbs (by omega),
    list_drop_eq_cons (b + 6) sbs (by omega), list_drop_eq_cons (b + 7) sbs (by omega),
    List.drop_eq_nil_of_le (by omega)]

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
  have hBaseLen : baseBV.toNat + 8 = sbs.length := by
    rw [hBaseNat, hfbNat]; omega
  have hDrop8 := b32_drop8 sbs baseBV.toNat hBaseLen
  have hDrop8' : sbs.drop (8 * fbBV.toNat) =
      [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
       sbs[baseBV.toNat + 2]'(by omega), sbs[baseBV.toNat + 3]'(by omega),
       sbs[baseBV.toNat + 4]'(by omega), sbs[baseBV.toNat + 5]'(by omega),
       sbs[baseBV.toNat + 6]'(by omega), sbs[baseBV.toNat + 7]'(by omega)] := by
    rw [← hBaseNat]; exact hDrop8
  let c0 := sbs[baseBV.toNat]'(by omega)
  let c1 := sbs[baseBV.toNat + 1]'(by omega)
  let c2 := sbs[baseBV.toNat + 2]'(by omega)
  let c3 := sbs[baseBV.toNat + 3]'(by omega)
  let c4 := sbs[baseBV.toNat + 4]'(by omega)
  let c5 := sbs[baseBV.toNat + 5]'(by omega)
  let c6 := sbs[baseBV.toNat + 6]'(by omega)
  let c7 := sbs[baseBV.toNat + 7]'(by omega)
  have ha2 : a2 = c2 := by
    dsimp [a2, List.getD]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have ha3 : a3 = c3 := by
    dsimp [a3, List.getD]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have ha4 : a4 = c4 := by
    dsimp [a4, List.getD]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have ha5 : a5 = c5 := by
    dsimp [a5, List.getD]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have ha6 : a6 = c6 := by
    dsimp [a6, List.getD]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have ha7 : a7 = c7 := by
    dsimp [a7, List.getD]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have heq23 : eq23 = ((c2 == 61) && (c3 == 61)) := by
    simp only [eq23, ha2, ha3, show (61#8 : BitVec 8) = (61 : UInt8).toBitVec by rfl,
      u8_toBV_beq]
  have heq4 : eq4 = (c4 == 61) := by
    simp only [eq4, ha4, show (61#8 : BitVec 8) = (61 : UInt8).toBitVec by rfl,
      u8_toBV_beq]
  have heq56 : eq56 = ((c5 == 61) && (c6 == 61)) := by
    simp only [eq56, ha5, ha6, show (61#8 : BitVec 8) = (61 : UInt8).toBitVec by rfl,
      u8_toBV_beq]
  have heq7 : eq7 = (c7 == 61) := by
    simp only [eq7, ha7, show (61#8 : BitVec 8) = (61 : UInt8).toBitVec by rfl,
      u8_toBV_beq]
  have hncCases : ncBV = 2#64 ∨ ncBV = 4#64 ∨ ncBV = 5#64 ∨
      ncBV = 7#64 ∨ ncBV = 8#64 := by
    dsimp [ncBV]
    cases eq56 && eq7 <;> cases eq23 && eq4 <;> cases eq4 <;> cases eq7 <;> simp
  have hncNe0 : ncBV ≠ 0#64 := by
    rcases hncCases with h | h | h | h | h <;> rw [h] <;> decide
  have hne0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false := by
    dsimp [HareCmp.evalBits]; exact beq_false_of_ne hncNe0
  constructor
  · intro h; exact absurd h (by rw [hne0]; decide)
  · intro _
    refine wp_let (wp_pm_b32 ncBV m ?_)
    refine wp_let (wp_outTail_b32 ncBV m ?_)
    refine wp_let (wp_addSize fOutBV _ m ?_)
    let pmBV := if ncBV == 2#64 then 3#64 else if ncBV == 4#64 then 15#64
      else if ncBV == 5#64 then 1#64 else if ncBV == 7#64 then 7#64 else 0#64
    let outTailBV := ((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat
    let okBV := fOutBV + outTailBV
    have hncPos : 1 ≤ ncBV.toNat := by
      rcases hncCases with h | h | h | h | h <;> rw [h] <;> decide
    have hncLe8 : ncBV.toNat ≤ 8 := by
      rcases hncCases with h | h | h | h | h <;> rw [h] <;> decide
    have hncBound : baseBV.toNat + ncBV.toNat ≤ sbs.length := by omega
    refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV ncBV pmBV okBV
      hDecSpec hncPos hncLe8 hncBound hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      apply hNone
      by_cases hc7 : c7 = 61
      · by_cases h56 : c5 = 61 ∧ c6 = 61
        · by_cases hc4 : c4 = 61
          · by_cases h23 : c2 = 61 ∧ c3 = 61
            · have hnc2 : ncBV = 2#64 := by
                simp [ncBV, heq56, heq7, heq23, heq4, hc7, hc4, h56.1, h56.2,
                  h23.1, h23.2]
              rw [hnc2, show (2#64 : BitVec 64).toNat = 2 by decide] at hk
              have hts := (b32Tail2_spec isHex true c0 c1 [c0, c1, c2, c3, c4, c5, c6, c7]
                (by simp [h23.1, h23.2, hc4, h56.1, h56.2, hc7])).1 (by
                  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
                  · left; simpa using hnone
                  · right; simpa using hnone)
              exact hSp' none (by rw [hDrop8']; simpa using hts)
            · have hc23f : (c2 == 61 && c3 == 61) = false := by
                by_cases h2 : c2 = 61
                · have h3 : c3 ≠ 61 := fun h => absurd ⟨h2, h⟩ h23
                  simp [beq_false_of_ne h3]
                · simp [beq_false_of_ne h2]
              have hnc4 : ncBV = 4#64 := by
                simp [ncBV, heq56, heq7, heq23, heq4, hc7, hc4, h56.1, h56.2, hc23f]
              rw [hnc4, show (4#64 : BitVec 64).toNat = 4 by decide] at hk
              have hts := (b32Tail4_spec isHex true c0 c1 c2 c3
                [c0, c1, c2, c3, c4, c5, c6, c7]
                (by simp [hc4, h56.1, h56.2, hc7]) (fun _ => h23)).1 (by
                  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega)
                      with rfl | rfl | rfl | rfl
                  · left; simpa using hnone
                  · right; left; simpa using hnone
                  · right; right; left; simpa using hnone
                  · right; right; right; simpa using hnone)
              exact hSp' none (by rw [hDrop8']; simpa using hts)
          · have hne4 : (c4 == 61) = false := beq_false_of_ne hc4
            have hnc5 : ncBV = 5#64 := by
              simp [ncBV, heq56, heq7, heq4, hc7, h56.1, h56.2, hne4]
            rw [hnc5, show (5#64 : BitVec 64).toNat = 5 by decide] at hk
            have hts := (b32Tail5_spec isHex true c0 c1 c2 c3 c4
              [c0, c1, c2, c3, c4, c5, c6, c7]
              (by simp [h56.1, h56.2, hc7]) (fun _ => hc4)).1 (by
                rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega)
                    with rfl | rfl | rfl | rfl | rfl
                · left; simpa using hnone
                · right; left; simpa using hnone
                · right; right; left; simpa using hnone
                · right; right; right; left; simpa using hnone
                · right; right; right; right; simpa using hnone)
            exact hSp' none (by rw [hDrop8']; simpa using hts)
        · have hc56f : (c5 == 61 && c6 == 61) = false := by
            by_cases h5 : c5 = 61
            · have h6 : c6 ≠ 61 := fun h => absurd ⟨h5, h⟩ h56
              simp [beq_false_of_ne h6]
            · simp [beq_false_of_ne h5]
          have hnc7 : ncBV = 7#64 := by
            simp [ncBV, heq56, heq7, hc7, hc56f]
          rw [hnc7, show (7#64 : BitVec 64).toNat = 7 by decide] at hk
          have hts := (b32Tail7_spec isHex true c0 c1 c2 c3 c4 c5 c6
            [c0, c1, c2, c3, c4, c5, c6, c7] (by simp [hc7]) (fun _ => h56)).1 (by
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6
                  by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · left; simpa using hnone
              · right; left; simpa using hnone
              · right; right; left; simpa using hnone
              · right; right; right; left; simpa using hnone
              · right; right; right; right; left; simpa using hnone
              · right; right; right; right; right; left; simpa using hnone
              · right; right; right; right; right; right; simpa using hnone)
          exact hSp' none (by rw [hDrop8']; simpa using hts)
      · have hne7 : (c7 == 61) = false := beq_false_of_ne hc7
        have hnc8 : ncBV = 8#64 := by simp [ncBV, heq7, hne7]
        rw [hnc8, show (8#64 : BitVec 64).toNat = 8 by decide] at hk
        have hts := (b32Tail8_spec isHex c0 c1 c2 c3 c4 c5 c6 c7 hc7).1 (by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7
              by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; simpa using hnone
          · right; left; simpa using hnone
          · right; right; left; simpa using hnone
          · right; right; right; left; simpa using hnone
          · right; right; right; right; left; simpa using hnone
          · right; right; right; right; right; left; simpa using hnone
          · right; right; right; right; right; right; left; simpa using hnone
          · right; right; right; right; right; right; right; simpa using hnone)
        exact hSp' none (by rw [hDrop8']; simpa using hts)
    · intro dLast hPre hLast
      by_cases hc7 : c7 = 61
      · by_cases h56 : c5 = 61 ∧ c6 = 61
        · by_cases hc4 : c4 = 61
          · by_cases h23 : c2 = 61 ∧ c3 = 61
            · have hnc2 : ncBV = 2#64 := by
                simp [ncBV, heq56, heq7, heq23, heq4, hc7, hc4, h56.1, h56.2,
                  h23.1, h23.2]
              have hpm : pmBV = BitVec.ofNat 64 3 := by simp [pmBV, hnc2]
              obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
                (hPre 0 (by omega) (by rw [hnc2]; decide))
              have hd1 : b32DecodeChar isHex c1 = some dLast := by
                simpa [hnc2] using hLast
              have hts := (b32Tail2_spec isHex true c0 c1 [c0, c1, c2, c3, c4, c5, c6, c7]
                (by simp [h23.1, h23.2, hc4, h56.1, h56.2, hc7])).2
                d0 dLast (by simpa using hd0) hd1
              rw [hpm]
              exact b32_tail_mask_ok (mask := 3) (by simp) hSp'
                (by rw [hDrop8', hnc2]; simpa using hts)
                hfOutNat hPrefLen rfl hncLe8
                (by rw [hnc2]; change 5 * fbBV.toNat + 1 ≤ sbs.length; omega)
                hSbsLt hNone hSome
            · have hc23f : (c2 == 61 && c3 == 61) = false := by
                by_cases h2 : c2 = 61
                · have h3 : c3 ≠ 61 := fun h => absurd ⟨h2, h⟩ h23
                  simp [beq_false_of_ne h3]
                · simp [beq_false_of_ne h2]
              have hnc4 : ncBV = 4#64 := by
                simp [ncBV, heq56, heq7, heq23, heq4, hc7, hc4, h56.1, h56.2, hc23f]
              have hpm : pmBV = BitVec.ofNat 64 15 := by simp [pmBV, hnc4]
              obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
                (hPre 0 (by omega) (by rw [hnc4]; decide))
              obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
                (hPre 1 (by omega) (by rw [hnc4]; decide))
              obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
                (hPre 2 (by omega) (by rw [hnc4]; decide))
              have hd3 : b32DecodeChar isHex c3 = some dLast := by
                simpa [hnc4] using hLast
              have hts := (b32Tail4_spec isHex true c0 c1 c2 c3
                [c0, c1, c2, c3, c4, c5, c6, c7]
                (by simp [hc4, h56.1, h56.2, hc7]) (fun _ => h23)).2
                d0 d1 d2 dLast (by simpa using hd0) (by simpa using hd1)
                (by simpa using hd2) hd3
              rw [hpm]
              exact b32_tail_mask_ok (mask := 15) (by simp) hSp'
                (by rw [hDrop8', hnc4]; simpa using hts)
                hfOutNat hPrefLen rfl hncLe8
                (by rw [hnc4]; change 5 * fbBV.toNat + 2 ≤ sbs.length; omega)
                hSbsLt hNone hSome
          · have hne4 : (c4 == 61) = false := beq_false_of_ne hc4
            have hnc5 : ncBV = 5#64 := by
              simp [ncBV, heq56, heq7, heq4, hc7, h56.1, h56.2, hne4]
            have hpm : pmBV = BitVec.ofNat 64 1 := by simp [pmBV, hnc5]
            obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
              (hPre 0 (by omega) (by rw [hnc5]; decide))
            obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
              (hPre 1 (by omega) (by rw [hnc5]; decide))
            obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
              (hPre 2 (by omega) (by rw [hnc5]; decide))
            obtain ⟨d3, hd3⟩ := Option.isSome_iff_exists.mp
              (hPre 3 (by omega) (by rw [hnc5]; decide))
            have hd4 : b32DecodeChar isHex c4 = some dLast := by
              simpa [hnc5] using hLast
            have hts := (b32Tail5_spec isHex true c0 c1 c2 c3 c4
              [c0, c1, c2, c3, c4, c5, c6, c7]
              (by simp [h56.1, h56.2, hc7]) (fun _ => hc4)).2
              d0 d1 d2 d3 dLast (by simpa using hd0) (by simpa using hd1)
              (by simpa using hd2) (by simpa using hd3) hd4
            rw [hpm]
            exact b32_tail_mask_ok (mask := 1) (by simp) hSp'
              (by rw [hDrop8', hnc5]; simpa using hts)
              hfOutNat hPrefLen rfl hncLe8
              (by rw [hnc5]; change 5 * fbBV.toNat + 3 ≤ sbs.length; omega)
              hSbsLt hNone hSome
        · have hc56f : (c5 == 61 && c6 == 61) = false := by
            by_cases h5 : c5 = 61
            · have h6 : c6 ≠ 61 := fun h => absurd ⟨h5, h⟩ h56
              simp [beq_false_of_ne h6]
            · simp [beq_false_of_ne h5]
          have hnc7 : ncBV = 7#64 := by simp [ncBV, heq56, heq7, hc7, hc56f]
          have hpm : pmBV = BitVec.ofNat 64 7 := by simp [pmBV, hnc7]
          obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
            (hPre 0 (by omega) (by rw [hnc7]; decide))
          obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
            (hPre 1 (by omega) (by rw [hnc7]; decide))
          obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
            (hPre 2 (by omega) (by rw [hnc7]; decide))
          obtain ⟨d3, hd3⟩ := Option.isSome_iff_exists.mp
            (hPre 3 (by omega) (by rw [hnc7]; decide))
          obtain ⟨d4, hd4⟩ := Option.isSome_iff_exists.mp
            (hPre 4 (by omega) (by rw [hnc7]; decide))
          obtain ⟨d5, hd5⟩ := Option.isSome_iff_exists.mp
            (hPre 5 (by omega) (by rw [hnc7]; decide))
          have hd6 : b32DecodeChar isHex c6 = some dLast := by
            simpa [hnc7] using hLast
          have hts := (b32Tail7_spec isHex true c0 c1 c2 c3 c4 c5 c6
            [c0, c1, c2, c3, c4, c5, c6, c7] (by simp [hc7]) (fun _ => h56)).2
            d0 d1 d2 d3 d4 d5 dLast (by simpa using hd0) (by simpa using hd1)
            (by simpa using hd2) (by simpa using hd3) (by simpa using hd4)
            (by simpa using hd5) hd6
          rw [hpm]
          exact b32_tail_mask_ok (mask := 7) (by simp) hSp'
            (by rw [hDrop8', hnc7]; simpa using hts)
            hfOutNat hPrefLen rfl hncLe8
            (by rw [hnc7]; change 5 * fbBV.toNat + 4 ≤ sbs.length; omega)
            hSbsLt hNone hSome
      · have hne7 : (c7 == 61) = false := beq_false_of_ne hc7
        have hnc8 : ncBV = 8#64 := by simp [ncBV, heq7, hne7]
        have hpm : pmBV = BitVec.ofNat 64 0 := by simp [pmBV, hnc8]
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
          (hPre 0 (by omega) (by rw [hnc8]; decide))
        obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
          (hPre 1 (by omega) (by rw [hnc8]; decide))
        obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
          (hPre 2 (by omega) (by rw [hnc8]; decide))
        obtain ⟨d3, hd3⟩ := Option.isSome_iff_exists.mp
          (hPre 3 (by omega) (by rw [hnc8]; decide))
        obtain ⟨d4, hd4⟩ := Option.isSome_iff_exists.mp
          (hPre 4 (by omega) (by rw [hnc8]; decide))
        obtain ⟨d5, hd5⟩ := Option.isSome_iff_exists.mp
          (hPre 5 (by omega) (by rw [hnc8]; decide))
        obtain ⟨d6, hd6⟩ := Option.isSome_iff_exists.mp
          (hPre 6 (by omega) (by rw [hnc8]; decide))
        have hd7 : b32DecodeChar isHex c7 = some dLast := by
          simpa [hnc8] using hLast
        obtain ⟨bs, hbs, hbsLen⟩ := (b32Tail8_spec isHex c0 c1 c2 c3 c4 c5 c6 c7 hc7).2
          d0 d1 d2 d3 d4 d5 d6 dLast (by simpa using hd0) (by simpa using hd1)
          (by simpa using hd2) (by simpa using hd3) (by simpa using hd4)
          (by simpa using hd5) (by simpa using hd6) hd7
        have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 0) (by simp)
        have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 0) (by simp)
        rw [hpm, hbm, hbz]
        constructor
        · intro hne0'; exfalso; apply hne0'; omega
        · intro _
          exact b32_tail_finish hSp' (by rw [hDrop8']; simpa using hbs)
            hfOutNat hPrefLen rfl hncLe8
            (by rw [hnc8]; exact hbsLen) (by omega) hSbsLt hSome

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
  let ncBV := r8BV
  have hOkF := hOkLen
  have hnc : ncBV = r8BV := rfl
  have hModCases : sbs.length % 8 = 0 ∨ sbs.length % 8 = 2 ∨ sbs.length % 8 = 4 ∨
      sbs.length % 8 = 5 ∨ sbs.length % 8 = 7 := by omega
  rcases hModCases with hm0 | hm2 | hm4 | hm5 | hm7
  · have hr0 : r8BV = 0#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm0])
    have heq0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = true := by
      rw [hnc, hr0]; decide
    constructor
    · intro _
      refine wp_var (t := .size) fOutBV m ?_
      have hDrop0 : sbs.drop (8 * fbBV.toNat) = [] := by
        rw [hfbNat]
        exact List.drop_eq_nil_of_le (by omega)
      have hOut := hSp' (some []) (by rw [hDrop0]; simp [b32DecodeBytes])
      simp only [List.append_nil] at hOut
      have hLenEq : pref.length = fOutBV.toNat := by rw [hPrefLen, hfOutNat]
      have hLeSbs : pref.length ≤ sbs.length := by omega
      have hBV : BitVec.ofNat 64 pref.length = fOutBV :=
        BitVec.eq_of_toNat_eq
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLenEq])
      exact hBV ▸ hSome pref hOut hLeSbs
    · intro h; exact absurd h (by rw [heq0]; decide)
  · have hr2 : r8BV = 2#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm2])
    have hnc2 : ncBV = 2#64 := by rw [hnc, hr2]
    have hne0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false := by
      rw [hnc2]; decide
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b32 ncBV m ?_)
      refine wp_let (wp_outTail_b32 ncBV m ?_)
      refine wp_let ?_
      dsimp only [Expr.Wp, BinOp.wp]
      let pmBV := if ncBV == 2#64 then 3#64 else if ncBV == 4#64 then 15#64
        else if ncBV == 5#64 then 1#64 else if ncBV == 7#64 then 7#64 else 0#64
      have hBaseLen : baseBV.toNat + 2 = sbs.length := by
                rw [hBaseNat, hfbNat]; omega
      have hDrop2 : sbs.drop (8 * fbBV.toNat) =
          [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega)] := by
        rw [← hBaseNat, list_drop_eq_cons baseBV.toNat sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
          List.drop_eq_nil_of_le (by omega)]
      let c0 := sbs[baseBV.toNat]'(by omega)
      let c1 := sbs[baseBV.toNat + 1]'(by omega)
      refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV ncBV pmBV
        (fOutBV + (((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat))
        hDecSpec (by rw [hnc2]; decide) (by rw [hnc2]; decide)
        (by rw [hnc2, show (2#64 : BitVec 64).toNat = 2 by decide]; omega) hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        apply hNone
        rw [hnc2, show (2#64 : BitVec 64).toNat = 2 by decide] at hk
        have hts := (b32Tail2_spec isHex false c0 c1 [c0, c1] (by simp)).1 (by
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
          · left; simpa using hnone
          · right; simpa using hnone)
        exact hSp' none (by rw [hDrop2]; simpa using hts)
      · intro dLast hPre hLast
        have hpm : pmBV = BitVec.ofNat 64 3 := by simp [pmBV, hnc2]
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
          (hPre 0 (by omega) (by rw [hnc2]; decide))
        have hd1 : b32DecodeChar isHex c1 = some dLast := by simpa [hnc2] using hLast
        have hts := (b32Tail2_spec isHex false c0 c1 [c0, c1] (by simp)).2
          d0 dLast (by simpa using hd0) hd1
        rw [hpm]
        exact b32_tail_mask_ok (mask := 3) (by simp) hSp'
          (by rw [hDrop2, hnc2]; simpa using hts)
          hfOutNat hPrefLen rfl (by rw [hnc2]; decide)
          (by rw [hnc2]; change 5 * fbBV.toNat + 1 ≤ sbs.length; omega)
          hSbsLt hNone hSome
  · have hr4 : r8BV = 4#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm4])
    have hnc4 : ncBV = 4#64 := by rw [hnc, hr4]
    have hne0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false := by
      rw [hnc4]; decide
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b32 ncBV m ?_)
      refine wp_let (wp_outTail_b32 ncBV m ?_)
      refine wp_let ?_
      dsimp only [Expr.Wp, BinOp.wp]
      let pmBV := if ncBV == 2#64 then 3#64 else if ncBV == 4#64 then 15#64
        else if ncBV == 5#64 then 1#64 else if ncBV == 7#64 then 7#64 else 0#64
      have hBaseLen : baseBV.toNat + 4 = sbs.length := by
                rw [hBaseNat, hfbNat]; omega
      have hDrop4 : sbs.drop (8 * fbBV.toNat) =
          [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
           sbs[baseBV.toNat + 2]'(by omega), sbs[baseBV.toNat + 3]'(by omega)] := by
        rw [← hBaseNat, list_drop_eq_cons baseBV.toNat sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 2) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 3) sbs (by omega),
          List.drop_eq_nil_of_le (by omega)]
      let c0 := sbs[baseBV.toNat]'(by omega)
      let c1 := sbs[baseBV.toNat + 1]'(by omega)
      let c2 := sbs[baseBV.toNat + 2]'(by omega)
      let c3 := sbs[baseBV.toNat + 3]'(by omega)
      refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV ncBV pmBV
        (fOutBV + (((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat))
        hDecSpec (by rw [hnc4]; decide) (by rw [hnc4]; decide)
        (by rw [hnc4, show (4#64 : BitVec 64).toNat = 4 by decide]; omega) hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        apply hNone
        rw [hnc4, show (4#64 : BitVec 64).toNat = 4 by decide] at hk
        have hts := (b32Tail4_spec isHex false c0 c1 c2 c3 [c0, c1, c2, c3]
          (by simp) (fun h => absurd h Bool.false_ne_true)).1 (by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
            · left; simpa using hnone
            · right; left; simpa using hnone
            · right; right; left; simpa using hnone
            · right; right; right; simpa using hnone)
        exact hSp' none (by rw [hDrop4]; simpa using hts)
      · intro dLast hPre hLast
        have hpm : pmBV = BitVec.ofNat 64 15 := by simp [pmBV, hnc4]
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
          (hPre 0 (by omega) (by rw [hnc4]; decide))
        obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
          (hPre 1 (by omega) (by rw [hnc4]; decide))
        obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
          (hPre 2 (by omega) (by rw [hnc4]; decide))
        have hd3 : b32DecodeChar isHex c3 = some dLast := by simpa [hnc4] using hLast
        have hts := (b32Tail4_spec isHex false c0 c1 c2 c3 [c0, c1, c2, c3]
          (by simp) (fun h => absurd h Bool.false_ne_true)).2
          d0 d1 d2 dLast (by simpa using hd0) (by simpa using hd1)
          (by simpa using hd2) hd3
        rw [hpm]
        exact b32_tail_mask_ok (mask := 15) (by simp) hSp'
          (by rw [hDrop4, hnc4]; simpa using hts)
          hfOutNat hPrefLen rfl (by rw [hnc4]; decide)
          (by rw [hnc4]; change 5 * fbBV.toNat + 2 ≤ sbs.length; omega)
          hSbsLt hNone hSome
  · have hr5 : r8BV = 5#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm5])
    have hnc5 : ncBV = 5#64 := by rw [hnc, hr5]
    have hne0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false := by
      rw [hnc5]; decide
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b32 ncBV m ?_)
      refine wp_let (wp_outTail_b32 ncBV m ?_)
      refine wp_let ?_
      dsimp only [Expr.Wp, BinOp.wp]
      let pmBV := if ncBV == 2#64 then 3#64 else if ncBV == 4#64 then 15#64
        else if ncBV == 5#64 then 1#64 else if ncBV == 7#64 then 7#64 else 0#64
      have hBaseLen : baseBV.toNat + 5 = sbs.length := by
                rw [hBaseNat, hfbNat]; omega
      have hDrop5 : sbs.drop (8 * fbBV.toNat) =
          [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
           sbs[baseBV.toNat + 2]'(by omega), sbs[baseBV.toNat + 3]'(by omega),
           sbs[baseBV.toNat + 4]'(by omega)] := by
        rw [← hBaseNat, list_drop_eq_cons baseBV.toNat sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 2) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 3) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 4) sbs (by omega),
          List.drop_eq_nil_of_le (by omega)]
      let c0 := sbs[baseBV.toNat]'(by omega)
      let c1 := sbs[baseBV.toNat + 1]'(by omega)
      let c2 := sbs[baseBV.toNat + 2]'(by omega)
      let c3 := sbs[baseBV.toNat + 3]'(by omega)
      let c4 := sbs[baseBV.toNat + 4]'(by omega)
      refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV ncBV pmBV
        (fOutBV + (((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat))
        hDecSpec (by rw [hnc5]; decide) (by rw [hnc5]; decide)
        (by rw [hnc5, show (5#64 : BitVec 64).toNat = 5 by decide]; omega) hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        apply hNone
        rw [hnc5, show (5#64 : BitVec 64).toNat = 5 by decide] at hk
        have hts := (b32Tail5_spec isHex false c0 c1 c2 c3 c4 [c0, c1, c2, c3, c4]
          (by simp) (fun h => absurd h Bool.false_ne_true)).1 (by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega)
                with rfl | rfl | rfl | rfl | rfl
            · left; simpa using hnone
            · right; left; simpa using hnone
            · right; right; left; simpa using hnone
            · right; right; right; left; simpa using hnone
            · right; right; right; right; simpa using hnone)
        exact hSp' none (by rw [hDrop5]; simpa using hts)
      · intro dLast hPre hLast
        have hpm : pmBV = BitVec.ofNat 64 1 := by simp [pmBV, hnc5]
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
          (hPre 0 (by omega) (by rw [hnc5]; decide))
        obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
          (hPre 1 (by omega) (by rw [hnc5]; decide))
        obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
          (hPre 2 (by omega) (by rw [hnc5]; decide))
        obtain ⟨d3, hd3⟩ := Option.isSome_iff_exists.mp
          (hPre 3 (by omega) (by rw [hnc5]; decide))
        have hd4 : b32DecodeChar isHex c4 = some dLast := by simpa [hnc5] using hLast
        have hts := (b32Tail5_spec isHex false c0 c1 c2 c3 c4 [c0, c1, c2, c3, c4]
          (by simp) (fun h => absurd h Bool.false_ne_true)).2
          d0 d1 d2 d3 dLast (by simpa using hd0) (by simpa using hd1)
          (by simpa using hd2) (by simpa using hd3) hd4
        rw [hpm]
        exact b32_tail_mask_ok (mask := 1) (by simp) hSp'
          (by rw [hDrop5, hnc5]; simpa using hts)
          hfOutNat hPrefLen rfl (by rw [hnc5]; decide)
          (by rw [hnc5]; change 5 * fbBV.toNat + 3 ≤ sbs.length; omega)
          hSbsLt hNone hSome
  · have hr7 : r8BV = 7#64 := BitVec.eq_of_toNat_eq (by simp [hr8, hm7])
    have hnc7 : ncBV = 7#64 := by rw [hnc, hr7]
    have hne0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false := by
      rw [hnc7]; decide
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b32 ncBV m ?_)
      refine wp_let (wp_outTail_b32 ncBV m ?_)
      refine wp_let ?_
      dsimp only [Expr.Wp, BinOp.wp]
      let pmBV := if ncBV == 2#64 then 3#64 else if ncBV == 4#64 then 15#64
        else if ncBV == 5#64 then 1#64 else if ncBV == 7#64 then 7#64 else 0#64
      have hBaseLen : baseBV.toNat + 7 = sbs.length := by
                rw [hBaseNat, hfbNat]; omega
      have hDrop7 : sbs.drop (8 * fbBV.toNat) =
          [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
           sbs[baseBV.toNat + 2]'(by omega), sbs[baseBV.toNat + 3]'(by omega),
           sbs[baseBV.toNat + 4]'(by omega), sbs[baseBV.toNat + 5]'(by omega),
           sbs[baseBV.toNat + 6]'(by omega)] := by
        rw [← hBaseNat, list_drop_eq_cons baseBV.toNat sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 2) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 3) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 4) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 5) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 6) sbs (by omega),
          List.drop_eq_nil_of_le (by omega)]
      let c0 := sbs[baseBV.toNat]'(by omega)
      let c1 := sbs[baseBV.toNat + 1]'(by omega)
      let c2 := sbs[baseBV.toNat + 2]'(by omega)
      let c3 := sbs[baseBV.toNat + 3]'(by omega)
      let c4 := sbs[baseBV.toNat + 4]'(by omega)
      let c5 := sbs[baseBV.toNat + 5]'(by omega)
      let c6 := sbs[baseBV.toNat + 6]'(by omega)
      refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV ncBV pmBV
        (fOutBV + (((ncBV <<< (2#32).toNat) + ncBV) >>> (3#32).toNat))
        hDecSpec (by rw [hnc7]; decide) (by rw [hnc7]; decide)
        (by rw [hnc7, show (7#64 : BitVec 64).toNat = 7 by decide]; omega) hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        apply hNone
        rw [hnc7, show (7#64 : BitVec 64).toNat = 7 by decide] at hk
        have hts := (b32Tail7_spec isHex false c0 c1 c2 c3 c4 c5 c6
          [c0, c1, c2, c3, c4, c5, c6]
          (by simp) (fun h => absurd h Bool.false_ne_true)).1 (by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6
                by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · left; simpa using hnone
            · right; left; simpa using hnone
            · right; right; left; simpa using hnone
            · right; right; right; left; simpa using hnone
            · right; right; right; right; left; simpa using hnone
            · right; right; right; right; right; left; simpa using hnone
            · right; right; right; right; right; right; simpa using hnone)
        exact hSp' none (by rw [hDrop7]; simpa using hts)
      · intro dLast hPre hLast
        have hpm : pmBV = BitVec.ofNat 64 7 := by simp [pmBV, hnc7]
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp
          (hPre 0 (by omega) (by rw [hnc7]; decide))
        obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp
          (hPre 1 (by omega) (by rw [hnc7]; decide))
        obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp
          (hPre 2 (by omega) (by rw [hnc7]; decide))
        obtain ⟨d3, hd3⟩ := Option.isSome_iff_exists.mp
          (hPre 3 (by omega) (by rw [hnc7]; decide))
        obtain ⟨d4, hd4⟩ := Option.isSome_iff_exists.mp
          (hPre 4 (by omega) (by rw [hnc7]; decide))
        obtain ⟨d5, hd5⟩ := Option.isSome_iff_exists.mp
          (hPre 5 (by omega) (by rw [hnc7]; decide))
        have hd6 : b32DecodeChar isHex c6 = some dLast := by simpa [hnc7] using hLast
        have hts := (b32Tail7_spec isHex false c0 c1 c2 c3 c4 c5 c6
          [c0, c1, c2, c3, c4, c5, c6]
          (by simp) (fun h => absurd h Bool.false_ne_true)).2
          d0 d1 d2 d3 d4 d5 dLast (by simpa using hd0) (by simpa using hd1)
          (by simpa using hd2) (by simpa using hd3) (by simpa using hd4)
          (by simpa using hd5) hd6
        rw [hpm]
        exact b32_tail_mask_ok (mask := 7) (by simp) hSp'
          (by rw [hDrop7, hnc7]; simpa using hts)
          hfOutNat hPrefLen rfl (by rw [hnc7]; decide)
          (by rw [hnc7]; change 5 * fbBV.toNat + 4 ≤ sbs.length; omega)
          hSbsLt hNone hSome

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
    exact hSome [] rfl (by simp)
  · intro hLenNz
    have hPos : 0 < sbs.length := by
      by_cases h0 : sbs.length = 0
      · exfalso; have hz : src.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [hLenNat, h0]; rfl)
        simp [HareCmp.evalBits, hz] at hLenNz
      · omega
    have hne : sbs ≠ [] := List.ne_nil_of_length_pos hPos
    refine wp_let (wp_bitFlag flags 2#8 m ?_)
    refine wp_let (wp_andSize src.len 7#64 m ?_)
    have hr8 : (src.len &&& 7#64).toNat = sbs.length % 8 := by
      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hLenNat]
    refine wp_let (wp_badLen_b32 usePad (src.len &&& 7#64) m ?_)
    refine wp_if (wp_var (t := .bool) _ m ?_)
    let r8BV := src.len &&& 7#64
    constructor
    · intro hBadBV
      have hBad : (if usePad then sbs.length % 8 ≠ 0
          else sbs.length % 8 = 1 ∨ sbs.length % 8 = 3 ∨ sbs.length % 8 = 6) := by
        by_cases hP : usePad = true
        · simp only [hP, ↓reduceIte] at hBadBV ⊢
          have hne0 : (src.len &&& 7#64) ≠ 0#64 := by simpa using hBadBV
          intro hMod; apply hne0; apply BitVec.eq_of_toNat_eq; simpa [hr8] using hMod
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [hPf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hBadBV ⊢
          rcases hBadBV with h1 | h3 | h6
          · left; have heq1 : (src.len &&& 7#64) = 1#64 := by simpa using h1
            rw [← hr8, heq1]; decide
          · right; left; have heq3 : (src.len &&& 7#64) = 3#64 := by simpa using h3
            rw [← hr8, heq3]; decide
          · right; right; have heq6 : (src.len &&& 7#64) = 6#64 := by simpa using h6
            rw [← hr8, heq6]; decide
      exact hNone (b32DecodeBytes_badLen isHex usePad sbs hne hBad)
    · intro hOkLenBV
      have hOkLen : (if usePad then sbs.length % 8 = 0
          else sbs.length % 8 ≠ 1 ∧ sbs.length % 8 ≠ 3 ∧ sbs.length % 8 ≠ 6) := by
        by_cases hP : usePad = true
        · simp only [hP, ↓reduceIte] at hOkLenBV ⊢
          have heq0 : (src.len &&& 7#64) = 0#64 := by simpa using hOkLenBV
          rw [← hr8, heq0]; decide
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hOkLenBV ⊢
          refine ⟨fun h1 => ?_, fun h3 => ?_, fun h6 => ?_⟩
          · have heq1 : (src.len &&& 7#64) = 1#64 :=
              BitVec.eq_of_toNat_eq (by simpa [hr8] using h1)
            simp [heq1] at hOkLenBV
          · have heq3 : (src.len &&& 7#64) = 3#64 :=
              BitVec.eq_of_toNat_eq (by simpa [hr8] using h3)
            simp [heq3] at hOkLenBV
          · have heq6 : (src.len &&& 7#64) = 6#64 :=
              BitVec.eq_of_toNat_eq (by simpa [hr8] using h6)
            simp [heq6] at hOkLenBV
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
          have hqPos : 0 < sbs.length / 8 := by simp [hP] at hOkLen; omega
          have hle1 : (1#64 : BitVec 64) ≤ src.len >>> (3#32).toNat := by
            rw [BitVec.le_def, hq, show (1#64 : BitVec 64).toNat = 1 by decide]; exact hqPos
          rw [BitVec.toNat_sub_of_le hle1, hq, show (1#64 : BitVec 64).toNat = 1 by decide]
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [fbBV, hPf, Bool.false_eq_true, ↓reduceIte]
          exact hq
      have hfbMul : fbBV.toNat * 8 ≤ sbs.length := by
        rw [hfbNat]
        by_cases hP : usePad = true <;> simp [hP] <;> omega
      refine wp_let (wp_mul5_size fbBV m ?_)
      let fOutBV := (fbBV <<< (2#32).toNat) + fbBV
      have hfOutNat : fOutBV.toNat = 5 * fbBV.toNat := by
        have h1 : (fbBV <<< (2#32).toNat).toNat = 4 * fbBV.toNat := by
          rw [BitVec.toNat_shiftLeft, show (2#32 : BitVec 32).toNat = 2 by decide]
          change (fbBV.toNat <<< 2) % 2 ^ 64 = _
          rw [Nat.shiftLeft_eq, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt] <;> omega
        rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt] <;> omega
      refine wp_let (checkBlocksExpr_wp (b32DecodeChar isHex) flags fbBV 3#32 8
        hDecSpec (by decide) (by decide) hfbMul hm ?_ ?_)
      · intro hBlkBad
        refine wp_if_false rfl ?_
        apply hNone
        rw [hSp]
        obtain ⟨b, hb, k, hk, hkb, hnone⟩ := hBlkBad
        have hFullNone : b32DecodeFull isHex
            (if usePad then sbs.length / 8 - 1 else sbs.length / 8) sbs = none := by
          cases hF : b32DecodeFull isHex
              (if usePad then sbs.length / 8 - 1 else sbs.length / 8) sbs
          · rfl
          · exfalso
            have hSomeF : (b32DecodeFull isHex fbBV.toNat sbs).isSome = true := by
              rw [hfbNat, hF]; rfl
            have hAll := (b32DecodeFull_isSome_iff isHex fbBV.toNat sbs
              (by rw [Nat.mul_comm]; exact hfbMul)).mp hSomeF
            have hkb8 : 8 * b + 7 < sbs.length := by omega
            have h8 := hAll b hkb8 hb
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7
                by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hnone0 : b32DecodeChar isHex (sbs[8 * b]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone0] at h8; simp at h8
            · have hnone1 : b32DecodeChar isHex (sbs[8 * b + 1]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone1] at h8; simp at h8
            · have hnone2 : b32DecodeChar isHex (sbs[8 * b + 2]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone2] at h8; simp at h8
            · have hnone3 : b32DecodeChar isHex (sbs[8 * b + 3]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone3] at h8; simp at h8
            · have hnone4 : b32DecodeChar isHex (sbs[8 * b + 4]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone4] at h8; simp at h8
            · have hnone5 : b32DecodeChar isHex (sbs[8 * b + 5]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone5] at h8; simp at h8
            · have hnone6 : b32DecodeChar isHex (sbs[8 * b + 6]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone6] at h8; simp at h8
            · have hnone7 : b32DecodeChar isHex (sbs[8 * b + 7]'(by omega)) = none := by
                simpa [Nat.mul_comm b 8] using hnone
              rw [hnone7] at h8; simp at h8
        rw [hFullNone]
      · intro hBlkOk
        refine wp_if_true rfl ?_
        have hAllBlk8 : ∀ (k : Nat) (hk : 8 * k + 7 < sbs.length), k < fbBV.toNat →
            (b32DecodeChar isHex sbs[8 * k]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 1]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 2]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 3]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 4]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 5]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 6]).isSome = true ∧
            (b32DecodeChar isHex sbs[8 * k + 7]).isSome = true := by
          intro k hk hkb
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 0 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 1 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 2 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 3 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 4 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 5 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 6 (by decide); simpa [Nat.mul_comm k 8] using hs
          · obtain ⟨_, hs⟩ := hBlkOk k hkb 7 (by decide); simpa [Nat.mul_comm k 8] using hs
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
        have hBaseNat : baseBV.toNat = 8 * fbBV.toNat := by
          rw [BitVec.toNat_shiftLeft, show (3#32 : BitVec 32).toNat = 3 by decide]
          change (fbBV.toNat <<< 3) % 2 ^ 64 = _
          rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mod_eq_of_lt] <;> omega
        refine wp_let (wp_nc_b32 usePad baseBV r8BV (fun hP => by
            simp only [hP, ↓reduceIte] at hOkLen hfbNat
            rw [hBaseNat, hfbNat]; omega) hm ?_)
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
          have hOkT : sbs.length % 8 = 0 := by simp only [hP, ↓reduceIte] at hOkLen; exact hOkLen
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
