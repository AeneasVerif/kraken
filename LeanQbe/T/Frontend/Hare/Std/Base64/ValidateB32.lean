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

attribute [local simp] bind_const_none some_bind

public theorem b32DecodeBytes_badLen (isHex usePad : Bool) :
    ∀ bs : List UInt8, bs ≠ [] →
    (if usePad then bs.length % 8 ≠ 0
      else bs.length % 8 = 1 ∨ bs.length % 8 = 3 ∨ bs.length % 8 = 6) →
    b32DecodeBytes isHex usePad bs = none
  | [], hne, _ => absurd rfl hne
  | [_], _, _ | [_, _, _], _, _ | [_, _, _, _, _, _], _, _ => by cases usePad <;> rfl
  | [_, _], _, hBad | [_, _, _, _], _, hBad | [_, _, _, _, _], _, hBad
  | [_, _, _, _, _, _, _], _, hBad => by cases usePad <;> simp at hBad; rfl
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _, hBad => by
    cases hP : usePad
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := fun h => by subst h; simp at hBad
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
      have hneR : rest ≠ [] := fun h => by subst h; simp at hBad
      have ih := b32DecodeBytes_badLen isHex true rest hneR
        (by simp only [↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b32DecodeBytes]
      simp only [Bool.and_true, List.isEmpty_eq_false_iff.mpr hneR, Bool.false_eq_true,
        ↓reduceIte, ih]
      cases b32DecodeChar isHex a0 <;> first | rfl |
      cases b32DecodeChar isHex a1 <;> first | rfl |
      cases b32DecodeChar isHex a2 <;> first | rfl |
      cases b32DecodeChar isHex a3 <;> first | rfl |
      cases b32DecodeChar isHex a4 <;> first | rfl |
      cases b32DecodeChar isHex a5 <;> first | rfl |
      cases b32DecodeChar isHex a6 <;> first | rfl |
      cases b32DecodeChar isHex a7 <;> rfl

private theorem wp_pm_b32 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (nc : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if nc == 2#64 then 3#64 else if nc == 4#64 then 15#64
        else if nc == 5#64 then 1#64 else if nc == 7#64 then 7#64 else 0#64) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 3#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 4#64)) thenₕ size 15#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 5#64)) thenₕ size 1#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 7#64)) thenₕ size 7#64
        elseₕ size 0#64) m :=
  wp_if_cmpEq_size nc 2#64 3#64 _ m
    (fun _ => wp_if_cmpEq_size nc 4#64 15#64 _ m
      (fun _ => wp_if_cmpEq_size nc 5#64 1#64 _ m
        (fun _ => wp_if_cmpEq_size nc 7#64 7#64 _ m (fun _ => wp_const (t := .size) 0#64 m))))
    hQ

private theorem wp_outTail_b32 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (nc : Val .size) (m : _root_.Mem 64)
    (hQ : Q (((nc <<< (2#32).toNat) + nc) >>> (3#32).toNat) m) :
    Expr.Wp ρ Q Qret A (((.var nc <<ₕ u32 2#32) +ₕ .var nc) >>ₕ u32 3#32) m := by
  refine wp_shlConst nc 2#32 (by decide) m ?_
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by decide : (3#32 : BitVec 32).toNat < IntTy.size.width)]
  exact hQ

private theorem b32DecodeChar_pad (isHex : Bool) : b32DecodeChar isHex 61 = none := by
  cases isHex <;> decide

private theorem b32_ne61_of_some {isHex : Bool} {c d : UInt8}
    (h : b32DecodeChar isHex c = some d) : c ≠ 61 := fun heq => by
  subst heq; simp [b32DecodeChar_pad] at h

private theorem b32Dec1_spec (isHex : Bool) (c0 c1 : UInt8) :
    ((∃ c ∈ [c0, c1], b32DecodeChar isHex c = none) → b32Dec1 isHex c0 c1 = none) ∧
    (∀ d0 d1, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      (d1.toNat % 4 ≠ 0 → b32Dec1 isHex c0 c1 = none) ∧
      (d1.toNat % 4 = 0 → ∃ bs, b32Dec1 isHex c0 c1 = some bs ∧ bs.length = 1)) := by
  dsimp only [b32Dec1]
  refine ⟨fun ⟨c, hc, hb⟩ => ?_, fun d0 d1 h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp [hb]
    · cases b32DecodeChar isHex c0 <;> simp [hb]
  · simp only [h0, h1, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩

private theorem b32Dec2_spec (isHex : Bool) (c0 c1 c2 c3 : UInt8) :
    ((∃ c ∈ [c0, c1, c2, c3], b32DecodeChar isHex c = none) →
      b32Dec2 isHex c0 c1 c2 c3 = none) ∧
    (∀ d0 d1 d2 d3, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      (d3.toNat % 16 ≠ 0 → b32Dec2 isHex c0 c1 c2 c3 = none) ∧
      (d3.toNat % 16 = 0 → ∃ bs, b32Dec2 isHex c0 c1 c2 c3 = some bs ∧ bs.length = 2)) := by
  dsimp only [b32Dec2]
  refine ⟨fun ⟨c, hc, hb⟩ => ?_, fun d0 d1 d2 d3 h0 h1 h2 h3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    (rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3] at hb)
  · simp only [h0, h1, h2, h3, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩

private theorem b32Dec3_spec (isHex : Bool) (c0 c1 c2 c3 c4 : UInt8) :
    ((∃ c ∈ [c0, c1, c2, c3, c4], b32DecodeChar isHex c = none) →
      b32Dec3 isHex c0 c1 c2 c3 c4 = none) ∧
    (∀ d0 d1 d2 d3 d4, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      b32DecodeChar isHex c4 = some d4 →
      (d4.toNat % 2 ≠ 0 → b32Dec3 isHex c0 c1 c2 c3 c4 = none) ∧
      (d4.toNat % 2 = 0 → ∃ bs, b32Dec3 isHex c0 c1 c2 c3 c4 = some bs ∧ bs.length = 3)) := by
  dsimp only [b32Dec3]
  refine ⟨fun ⟨c, hc, hb⟩ => ?_, fun d0 d1 d2 d3 d4 h0 h1 h2 h3 h4 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    (rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4] at hb)
  · simp only [h0, h1, h2, h3, h4, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩

private theorem b32Dec4_spec (isHex : Bool) (c0 c1 c2 c3 c4 c5 c6 : UInt8) :
    ((∃ c ∈ [c0, c1, c2, c3, c4, c5, c6], b32DecodeChar isHex c = none) →
      b32Dec4 isHex c0 c1 c2 c3 c4 c5 c6 = none) ∧
    (∀ d0 d1 d2 d3 d4 d5 d6, b32DecodeChar isHex c0 = some d0 →
      b32DecodeChar isHex c1 = some d1 → b32DecodeChar isHex c2 = some d2 →
      b32DecodeChar isHex c3 = some d3 → b32DecodeChar isHex c4 = some d4 →
      b32DecodeChar isHex c5 = some d5 → b32DecodeChar isHex c6 = some d6 →
      (d6.toNat % 8 ≠ 0 → b32Dec4 isHex c0 c1 c2 c3 c4 c5 c6 = none) ∧
      (d6.toNat % 8 = 0 → ∃ bs, b32Dec4 isHex c0 c1 c2 c3 c4 c5 c6 = some bs ∧ bs.length = 4)) := by
  dsimp only [b32Dec4]
  refine ⟨fun ⟨c, hc, hb⟩ => ?_, fun d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    cases h5 : b32DecodeChar isHex c5 <;> first | rfl |
    cases h6 : b32DecodeChar isHex c6 <;> first | rfl |
    (rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h0, h1, h2, h3, h4, h5, h6] at hb)
  · simp only [h0, h1, h2, h3, h4, h5, h6, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩

private theorem b32Tail2_spec (isHex usePad : Bool) (c0 c1 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, 61, 61, 61, 61, 61, 61] else t = [c0, c1]) :
    ((∃ c ∈ [c0, c1], b32DecodeChar isHex c = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      (d1.toNat % 4 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d1.toNat % 4 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 1)) := by
  cases usePad <;> simp at ht <;> subst ht
  · dsimp only [b32DecodeBytes]; exact b32Dec1_spec isHex c0 c1
  · dsimp only [b32DecodeBytes, List.isEmpty_nil]; simpa using b32Dec1_spec isHex c0 c1

private theorem b32Tail4_spec (isHex usePad : Bool) (c0 c1 c2 c3 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, c3, 61, 61, 61, 61] else t = [c0, c1, c2, c3])
    (hne23 : usePad = true → (c2 = 61 ∧ c3 = 61 → False)) :
    ((∃ c ∈ [c0, c1, c2, c3], b32DecodeChar isHex c = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1 d2 d3, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      (d3.toNat % 16 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d3.toNat % 16 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 2)) := by
  cases usePad <;> simp at ht <;> subst ht
  · dsimp only [b32DecodeBytes]; exact b32Dec2_spec isHex c0 c1 c2 c3
  · have hsp := b32Dec2_spec isHex c0 c1 c2 c3
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    refine ⟨fun hbad => ?_, fun d0 d1 d2 d3 h0 h1 h2 h3 =>
      by simpa [b32_ne61_of_some h2, b32_ne61_of_some h3] using hsp.2 d0 d1 d2 d3 h0 h1 h2 h3⟩
    by_cases h2 : c2 = 61 <;> by_cases h3 : c3 = 61
    · exact absurd ⟨h2, h3⟩ (hne23 rfl)
    all_goals simp [h2, h3, beq_false_of_ne, b32DecodeChar_pad, hsp.1 hbad]

private theorem b32Tail5_spec (isHex usePad : Bool) (c0 c1 c2 c3 c4 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, c3, c4, 61, 61, 61] else t = [c0, c1, c2, c3, c4])
    (hne4 : usePad = true → c4 ≠ 61) :
    ((∃ c ∈ [c0, c1, c2, c3, c4], b32DecodeChar isHex c = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1 d2 d3 d4, b32DecodeChar isHex c0 = some d0 → b32DecodeChar isHex c1 = some d1 →
      b32DecodeChar isHex c2 = some d2 → b32DecodeChar isHex c3 = some d3 →
      b32DecodeChar isHex c4 = some d4 →
      (d4.toNat % 2 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d4.toNat % 2 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 3)) := by
  cases usePad <;> simp at ht <;> subst ht
  · dsimp only [b32DecodeBytes]; exact b32Dec3_spec isHex c0 c1 c2 c3 c4
  · have hn4 : c4 ≠ 61 := hne4 rfl
    have hsp := b32Dec3_spec isHex c0 c1 c2 c3 c4
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    refine ⟨fun hbad => by
        by_cases h2 : c2 = 61 <;> by_cases h3 : c3 = 61 <;>
          simp [h2, h3, hn4, b32DecodeChar_pad, hsp.1 hbad],
      fun d0 d1 d2 d3 d4 h0 h1 h2 h3 h4 => by
        simpa [b32_ne61_of_some h2, b32_ne61_of_some h3, hn4] using
          hsp.2 d0 d1 d2 d3 d4 h0 h1 h2 h3 h4⟩

private theorem b32Tail7_spec (isHex usePad : Bool)
    (c0 c1 c2 c3 c4 c5 c6 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, c3, c4, c5, c6, 61]
      else t = [c0, c1, c2, c3, c4, c5, c6])
    (hne56 : usePad = true → (c5 = 61 ∧ c6 = 61 → False)) :
    ((∃ c ∈ [c0, c1, c2, c3, c4, c5, c6], b32DecodeChar isHex c = none) →
      b32DecodeBytes isHex usePad t = none) ∧
    (∀ d0 d1 d2 d3 d4 d5 d6, b32DecodeChar isHex c0 = some d0 →
      b32DecodeChar isHex c1 = some d1 → b32DecodeChar isHex c2 = some d2 →
      b32DecodeChar isHex c3 = some d3 → b32DecodeChar isHex c4 = some d4 →
      b32DecodeChar isHex c5 = some d5 → b32DecodeChar isHex c6 = some d6 →
      (d6.toNat % 8 ≠ 0 → b32DecodeBytes isHex usePad t = none) ∧
      (d6.toNat % 8 = 0 → ∃ bs, b32DecodeBytes isHex usePad t = some bs ∧ bs.length = 4)) := by
  cases usePad <;> simp at ht <;> subst ht
  · dsimp only [b32DecodeBytes]; exact b32Dec4_spec isHex c0 c1 c2 c3 c4 c5 c6
  · have hsp := b32Dec4_spec isHex c0 c1 c2 c3 c4 c5 c6
    have hf56 : (c5 == 61 && c6 == 61) = false :=
      Bool.eq_false_iff.mpr fun h =>
        hne56 rfl ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1,
          eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩
    have hand : ∀ (a : Bool), (a && c5 == 61 && c6 == 61 && ((61 : UInt8) == 61)) = false := by
      intro a; rw [Bool.and_assoc a (c5 == 61) (c6 == 61), hf56, Bool.and_false, Bool.false_and]
    dsimp only [b32DecodeBytes, List.isEmpty_nil]
    rw [hand (c2 == 61 && c3 == 61 && c4 == 61),
      hand (c2 != 61 && c3 != 61 && c4 == 61),
      hand (c2 != 61 && c3 != 61 && c4 != 61)]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true]
    constructor
    · intro hbad
      by_cases hc : (c2 != 61 && c3 != 61 && c4 != 61 && c5 != 61 && c6 != 61) = true
      · simp only [hc, ↓reduceIte]; exact hsp.1 hbad
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
        rw [Option.bind_eq_none_iff]; intro v0 _
        rw [Option.bind_eq_none_iff]; intro v1 _
        rw [Option.bind_eq_none_iff]; intro v2 hv2
        rw [Option.bind_eq_none_iff]; intro v3 hv3
        rw [Option.bind_eq_none_iff]; intro v4 hv4
        rw [Option.bind_eq_none_iff]; intro v5 hv5
        rw [Option.bind_eq_none_iff]; intro v6 hv6
        exfalso; apply hc
        simp [b32_ne61_of_some hv2, b32_ne61_of_some hv3, b32_ne61_of_some hv4,
          b32_ne61_of_some hv5, b32_ne61_of_some hv6]
    · intro d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6
      have hc : (c2 != 61 && c3 != 61 && c4 != 61 && c5 != 61 && c6 != 61) = true := by
        simp [b32_ne61_of_some h2, b32_ne61_of_some h3, b32_ne61_of_some h4,
          b32_ne61_of_some h5, b32_ne61_of_some h6]
      simp only [hc, ↓reduceIte]
      exact hsp.2 d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6

private theorem b32Tail8_spec (isHex : Bool) (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8) (hne7 : c7 ≠ 61) :
    ((∃ c ∈ [c0, c1, c2, c3, c4, c5, c6, c7], b32DecodeChar isHex c = none) →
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
  · rintro ⟨c, hc, hbad⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Bool.true_and, hc7, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases h0 : b32DecodeChar isHex c0 <;> first | rfl |
    cases h1 : b32DecodeChar isHex c1 <;> first | rfl |
    cases h2 : b32DecodeChar isHex c2 <;> first | rfl |
    cases h3 : b32DecodeChar isHex c3 <;> first | rfl |
    cases h4 : b32DecodeChar isHex c4 <;> first | rfl |
    cases h5 : b32DecodeChar isHex c5 <;> first | rfl |
    cases h6 : b32DecodeChar isHex c6 <;> first | rfl |
    cases h7 : b32DecodeChar isHex c7 <;> first | rfl |
    (rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h0, h1, h2, h3, h4, h5, h6, h7] at hbad)
  · intro d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7
    simp [hc7, h0, h1, h2, h3, h4, h5, h6, h7]

private def b32PadNcFn (sbs : List UInt8) (b : Nat) : BitVec 64 :=
  let a2 := sbs.getD (b + 2) 0
  let a3 := sbs.getD (b + 3) 0
  let a4 := sbs.getD (b + 4) 0
  let a5 := sbs.getD (b + 5) 0
  let a6 := sbs.getD (b + 6) 0
  let a7 := sbs.getD (b + 7) 0
  let eq23 := (a2.toBitVec == 61#8) && (a3.toBitVec == 61#8)
  let eq4 := a4.toBitVec == 61#8
  let eq56 := (a5.toBitVec == 61#8) && (a6.toBitVec == 61#8)
  let eq7 := a7.toBitVec == 61#8
  if eq56 && eq7 then
    if eq23 && eq4 then 2#64 else if eq4 then 4#64 else 5#64
  else if eq7 then 7#64 else 8#64

private theorem wp_padNc_b32 {retTy : HareTy} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} (base : BitVec 64) (hb : base.toNat + 8 ≤ sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m) (hQ : Q (b32PadNcFn sbs base.toNat) m) :
    Expr.Wp [] Q Qret A
      (letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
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
       elseₕ ifₕ (.var eq7) thenₕ size 7#64 elseₕ size 8#64) m := by
  have hidx2 : base.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
  have hidx3 : base.toNat + (3#64 : BitVec 64).toNat < sbs.length := by
    rw [show (3#64 : BitVec 64).toNat = 3 from rfl]; omega
  have hidx4 : base.toNat + (4#64 : BitVec 64).toNat < sbs.length := by
    rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega
  have hidx5 : base.toNat + (5#64 : BitVec 64).toNat < sbs.length := by
    rw [show (5#64 : BitVec 64).toNat = 5 from rfl]; omega
  have hidx6 : base.toNat + (6#64 : BitVec 64).toNat < sbs.length := by
    rw [show (6#64 : BitVec 64).toNat = 6 from rfl]; omega
  have hidx7 : base.toNat + (7#64 : BitVec 64).toNat < sbs.length := by
    rw [show (7#64 : BitVec 64).toNat = 7 from rfl]; omega
  have ha2 : sbs.getD (base.toNat + 2) 0 = sbs[base.toNat + (2#64).toNat]'hidx2 :=
    getD_eq_getElem (by omega)
  have ha3 : sbs.getD (base.toNat + 3) 0 = sbs[base.toNat + (3#64).toNat]'hidx3 :=
    getD_eq_getElem (by omega)
  have ha4 : sbs.getD (base.toNat + 4) 0 = sbs[base.toNat + (4#64).toNat]'hidx4 :=
    getD_eq_getElem (by omega)
  have ha5 : sbs.getD (base.toNat + 5) 0 = sbs[base.toNat + (5#64).toNat]'hidx5 :=
    getD_eq_getElem (by omega)
  have ha6 : sbs.getD (base.toNat + 6) 0 = sbs[base.toNat + (6#64).toNat]'hidx6 :=
    getD_eq_getElem (by omega)
  have ha7 : sbs.getD (base.toNat + 7) 0 = sbs[base.toNat + (7#64).toNat]'hidx7 :=
    getD_eq_getElem (by omega)
  refine wp_let (wp_sliceIndex_off base 2#64 hidx2 hm ?_)
  refine wp_let (wp_sliceIndex_off base 3#64 hidx3 hm ?_)
  refine wp_let (wp_sliceIndex_off base 4#64 hidx4 hm ?_)
  refine wp_let (wp_sliceIndex_off base 5#64 hidx5 hm ?_)
  refine wp_let (wp_sliceIndex_off base 6#64 hidx6 hm ?_)
  refine wp_let (wp_sliceIndex_off base 7#64 hidx7 hm ?_)
  refine wp_let (wp_hAnd_cmpU8 _ _ 61#8 61#8 m ?_)
  refine wp_let (wp_cmp_eq8 _ 61#8 m ?_)
  refine wp_let (wp_hAnd_cmpU8 _ _ 61#8 61#8 m ?_)
  refine wp_let (wp_cmp_eq8 _ 61#8 m ?_)
  refine wp_if (wp_hAnd_vars _ _ m ?_)
  dsimp only [b32PadNcFn] at hQ
  rw [ha2, ha3, ha4, ha5, ha6, ha7] at hQ
  constructor
  · intro h567
    refine wp_if (wp_hAnd_vars _ _ m ?_)
    simp only [h567, ↓reduceIte] at hQ
    constructor
    · intro h234; exact wp_const (t := .size) 2#64 m (by simpa only [h234, ↓reduceIte] using hQ)
    · intro hn234
      refine wp_if (wp_var (t := .bool) _ m ?_)
      rw [hn234] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      exact ⟨fun h4t => wp_const (t := .size) 4#64 m (by simpa only [h4t, ↓reduceIte] using hQ),
        fun h4f => wp_const (t := .size) 5#64 m
          (by simpa only [h4f, Bool.false_eq_true, ↓reduceIte] using hQ)⟩
  · intro hn567
    refine wp_if (wp_var (t := .bool) _ m ?_)
    rw [hn567] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    exact ⟨fun h7t => wp_const (t := .size) 7#64 m (by simpa only [h7t, ↓reduceIte] using hQ),
      fun h7f => wp_const (t := .size) 8#64 m
        (by simpa only [h7f, Bool.false_eq_true, ↓reduceIte] using hQ)⟩

private theorem list_drop_end5 {α : Type} (b : Nat) (l : List α) (hb : b + 5 = l.length) :
    l.drop b = [l[b]'(by omega), l[b + 1]'(by omega), l[b + 2]'(by omega),
      l[b + 3]'(by omega), l[b + 4]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), list_drop_end4 (b + 1) l (by omega)]

private theorem list_drop_end7 {α : Type} (b : Nat) (l : List α) (hb : b + 7 = l.length) :
    l.drop b = [l[b]'(by omega), l[b + 1]'(by omega), l[b + 2]'(by omega),
      l[b + 3]'(by omega), l[b + 4]'(by omega), l[b + 5]'(by omega), l[b + 6]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), list_drop_eq_cons (b + 1) l (by omega),
    list_drop_end5 (b + 2) l (by omega)]

private theorem list_drop_end8 {α : Type} (b : Nat) (l : List α) (hb : b + 8 = l.length) :
    l.drop b = [l[b]'(by omega), l[b + 1]'(by omega), l[b + 2]'(by omega), l[b + 3]'(by omega),
      l[b + 4]'(by omega), l[b + 5]'(by omega), l[b + 6]'(by omega), l[b + 7]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), list_drop_end7 (b + 1) l (by omega)]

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
    rw [show (61#8 : BitVec 8) = (61 : UInt8).toBitVec from rfl, u8_toBV_beq]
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

private theorem b32Validate_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs pref : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (isHex usePad : Bool) (fbBV fOutBV baseBV ncBV : BitVec 64)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m) (hSbsLt : sbs.length < 2 ^ 64)
    (hfOutNat : fOutBV.toNat = 5 * fbBV.toNat) (hBaseNat : baseBV.toNat = 8 * fbBV.toNat)
    (hPrefLen : pref.length = 5 * fbBV.toNat)
    (hSp' : ∀ r, b32DecodeBytes isHex usePad (sbs.drop (8 * fbBV.toNat)) = r →
      b32DecodeBytes isHex usePad sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    (hCls :
      (∃ c0 c1 suf, ncBV = 2#64 ∧ baseBV.toNat + 2 ≤ sbs.length ∧
        5 * fbBV.toNat + 1 ≤ sbs.length ∧ sbs.drop (8 * fbBV.toNat) = [c0, c1] ++ suf ∧
        (if usePad then [c0, c1] ++ suf = [c0, c1, 61, 61, 61, 61, 61, 61]
          else [c0, c1] ++ suf = [c0, c1])) ∨
      (∃ c0 c1 c2 c3 suf, ncBV = 4#64 ∧ baseBV.toNat + 4 ≤ sbs.length ∧
        5 * fbBV.toNat + 2 ≤ sbs.length ∧ sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3] ++ suf ∧
        (if usePad then [c0, c1, c2, c3] ++ suf = [c0, c1, c2, c3, 61, 61, 61, 61]
          else [c0, c1, c2, c3] ++ suf = [c0, c1, c2, c3]) ∧
        (usePad = true → (c2 = 61 ∧ c3 = 61 → False))) ∨
      (∃ c0 c1 c2 c3 c4 suf, ncBV = 5#64 ∧ baseBV.toNat + 5 ≤ sbs.length ∧
        5 * fbBV.toNat + 3 ≤ sbs.length ∧
        sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4] ++ suf ∧
        (if usePad then [c0, c1, c2, c3, c4] ++ suf = [c0, c1, c2, c3, c4, 61, 61, 61]
          else [c0, c1, c2, c3, c4] ++ suf = [c0, c1, c2, c3, c4]) ∧
        (usePad = true → c4 ≠ 61)) ∨
      (∃ c0 c1 c2 c3 c4 c5 c6 suf, ncBV = 7#64 ∧ baseBV.toNat + 7 ≤ sbs.length ∧
        5 * fbBV.toNat + 4 ≤ sbs.length ∧
        sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4, c5, c6] ++ suf ∧
        (if usePad then [c0, c1, c2, c3, c4, c5, c6] ++ suf = [c0, c1, c2, c3, c4, c5, c6, 61]
          else [c0, c1, c2, c3, c4, c5, c6] ++ suf = [c0, c1, c2, c3, c4, c5, c6]) ∧
        (usePad = true → (c5 = 61 ∧ c6 = 61 → False))) ∨
      (∃ c0 c1 c2 c3 c4 c5 c6 c7, usePad = true ∧ ncBV = 8#64 ∧ baseBV.toNat + 8 = sbs.length ∧
        sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4, c5, c6, c7] ∧ c7 ≠ 61))
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b32DecodeBytes isHex usePad sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b32DecodeBytes isHex usePad sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Expr.Wp [] Q Qret A
      (letₕ pm := ifₕ (Builders.cmp .eq (.var ncBV) (size 2#64)) thenₕ size 3#64
        elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 4#64)) thenₕ size 15#64
        elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 5#64)) thenₕ size 1#64
        elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 7#64)) thenₕ size 7#64
        elseₕ size 0#64;
      letₕ outTail := ((.var ncBV <<ₕ u32 2#32) +ₕ .var ncBV) >>ₕ u32 3#32;
      letₕ okRet := .var fOutBV +ₕ .var outTail;
      tailCharsCheckExpr fDec src baseBV flags ncBV pm okRet) m := by
  refine wp_let (wp_pm_b32 ncBV m ?_)
  refine wp_let (wp_outTail_b32 ncBV m ?_)
  refine wp_let (wp_addSize fOutBV _ m ?_)
  rcases hCls with ⟨c0, c1, suf, rfl, hBnd, hFit, ht, htSpec⟩ |
      ⟨c0, c1, c2, c3, suf, rfl, hBnd, hFit, ht, htSpec, hne⟩ |
      ⟨c0, c1, c2, c3, c4, suf, rfl, hBnd, hFit, ht, htSpec, hne⟩ |
      ⟨c0, c1, c2, c3, c4, c5, c6, suf, rfl, hBnd, hFit, ht, htSpec, hne⟩ |
      ⟨c0, c1, c2, c3, c4, c5, c6, c7, hUp, rfl, hBnd, ht, hne7⟩
  · refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV 2#64 _ _
      hDecSpec (by decide) (by decide) hBnd hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      rw [elem_of_drop_prefix (hBaseNat ▸ ht) hk hkb] at hnone
      exact hNone (hSp' none (ht ▸ (b32Tail2_spec isHex usePad c0 c1 _ htSpec).1
        ⟨_, List.getElem_mem hk, hnone⟩))
    · intro dLast hPre hLast
      have hFit8 : 8 * fbBV.toNat + 2 ≤ sbs.length := hBaseNat ▸ hBnd
      have hPre' := hBaseNat ▸ hPre
      obtain ⟨d0, hd0⟩ := decChar_pre_of_drop 0 2 ht (by decide) rfl hFit8 hPre'
      have hd1 := decChar_last_of_drop 2 ht (by decide) rfl _ (by simpa [hBaseNat] using hLast)
      have hts := (b32Tail2_spec isHex usePad c0 c1 _ htSpec).2 d0 dLast hd0 hd1
      exact radix_tail_mask_ok (mask := 3) (tailLen := 1) (by decide) hSp'
        (ht ▸ hts) (hfOutNat.trans hPrefLen.symm) rfl (hPrefLen ▸ hFit) hSbsLt hNone hSome
  · refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV 4#64 _ _
      hDecSpec (by decide) (by decide) hBnd hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      rw [elem_of_drop_prefix (hBaseNat ▸ ht) hk hkb] at hnone
      exact hNone (hSp' none (ht ▸ (b32Tail4_spec isHex usePad c0 c1 c2 c3 _ htSpec hne).1
        ⟨_, List.getElem_mem hk, hnone⟩))
    · intro dLast hPre hLast
      have hFit8 : 8 * fbBV.toNat + 4 ≤ sbs.length := hBaseNat ▸ hBnd
      have hPre' := hBaseNat ▸ hPre
      obtain ⟨d0, hd0⟩ := decChar_pre_of_drop 0 4 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d1, hd1⟩ := decChar_pre_of_drop 1 4 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d2, hd2⟩ := decChar_pre_of_drop 2 4 ht (by decide) rfl hFit8 hPre'
      have hd3 := decChar_last_of_drop 4 ht (by decide) rfl _ (by simpa [hBaseNat] using hLast)
      have hts := (b32Tail4_spec isHex usePad c0 c1 c2 c3 _ htSpec hne).2
        d0 d1 d2 dLast hd0 hd1 hd2 hd3
      exact radix_tail_mask_ok (mask := 15) (tailLen := 2) (by decide) hSp'
        (ht ▸ hts) (hfOutNat.trans hPrefLen.symm) rfl (hPrefLen ▸ hFit) hSbsLt hNone hSome
  · refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV 5#64 _ _
      hDecSpec (by decide) (by decide) hBnd hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      rw [elem_of_drop_prefix (hBaseNat ▸ ht) hk hkb] at hnone
      exact hNone (hSp' none (ht ▸ (b32Tail5_spec isHex usePad c0 c1 c2 c3 c4 _ htSpec hne).1
        ⟨_, List.getElem_mem hk, hnone⟩))
    · intro dLast hPre hLast
      have hFit8 : 8 * fbBV.toNat + 5 ≤ sbs.length := hBaseNat ▸ hBnd
      have hPre' := hBaseNat ▸ hPre
      obtain ⟨d0, hd0⟩ := decChar_pre_of_drop 0 5 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d1, hd1⟩ := decChar_pre_of_drop 1 5 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d2, hd2⟩ := decChar_pre_of_drop 2 5 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d3, hd3⟩ := decChar_pre_of_drop 3 5 ht (by decide) rfl hFit8 hPre'
      have hd4 := decChar_last_of_drop 5 ht (by decide) rfl _ (by simpa [hBaseNat] using hLast)
      have hts := (b32Tail5_spec isHex usePad c0 c1 c2 c3 c4 _ htSpec hne).2
        d0 d1 d2 d3 dLast hd0 hd1 hd2 hd3 hd4
      exact radix_tail_mask_ok (mask := 1) (tailLen := 3) (by decide) hSp'
        (ht ▸ hts) (hfOutNat.trans hPrefLen.symm) rfl (hPrefLen ▸ hFit) hSbsLt hNone hSome
  · refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV 7#64 _ _
      hDecSpec (by decide) (by decide) hBnd hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      rw [elem_of_drop_prefix (hBaseNat ▸ ht) hk hkb] at hnone
      exact hNone (hSp' none
        (ht ▸ (b32Tail7_spec isHex usePad c0 c1 c2 c3 c4 c5 c6 _ htSpec hne).1
          ⟨_, List.getElem_mem hk, hnone⟩))
    · intro dLast hPre hLast
      have hFit8 : 8 * fbBV.toNat + 7 ≤ sbs.length := hBaseNat ▸ hBnd
      have hPre' := hBaseNat ▸ hPre
      obtain ⟨d0, hd0⟩ := decChar_pre_of_drop 0 7 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d1, hd1⟩ := decChar_pre_of_drop 1 7 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d2, hd2⟩ := decChar_pre_of_drop 2 7 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d3, hd3⟩ := decChar_pre_of_drop 3 7 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d4, hd4⟩ := decChar_pre_of_drop 4 7 ht (by decide) rfl hFit8 hPre'
      obtain ⟨d5, hd5⟩ := decChar_pre_of_drop 5 7 ht (by decide) rfl hFit8 hPre'
      have hd6 := decChar_last_of_drop 7 ht (by decide) rfl _ (by simpa [hBaseNat] using hLast)
      have hts := (b32Tail7_spec isHex usePad c0 c1 c2 c3 c4 c5 c6 _ htSpec hne).2
        d0 d1 d2 d3 d4 d5 dLast hd0 hd1 hd2 hd3 hd4 hd5 hd6
      exact radix_tail_mask_ok (mask := 7) (tailLen := 4) (by decide) hSp'
        (ht ▸ hts) (hfOutNat.trans hPrefLen.symm) rfl (hPrefLen ▸ hFit) hSbsLt hNone hSome
  · subst hUp
    refine tailCharsCheckExpr_wp (b32DecodeChar isHex) flags baseBV 8#64 _ _
      hDecSpec (by decide) (by decide) (Nat.le_of_eq hBnd) hm ?_ ?_
    · intro ⟨k, hk, hkb, hnone⟩
      have ht' : sbs.drop baseBV.toNat = [c0, c1, c2, c3, c4, c5, c6, c7] ++ [] := by
        simpa using (hBaseNat ▸ ht)
      have hk' : k < ([c0, c1, c2, c3, c4, c5, c6, c7] : List UInt8).length := hk
      rw [elem_of_drop_prefix ht' hk' hkb] at hnone
      exact hNone (hSp' none
        (ht ▸ (b32Tail8_spec isHex c0 c1 c2 c3 c4 c5 c6 c7 hne7).1
          ⟨_, List.getElem_mem hk', hnone⟩))
    · intro dLast hPre hLast
      have ht' : sbs.drop (8 * fbBV.toNat) = [c0, c1, c2, c3, c4, c5, c6, c7] ++ [] := by
        simpa using ht
      have hFit8 : 8 * fbBV.toNat + 8 ≤ sbs.length := Nat.le_of_eq (hBaseNat ▸ hBnd)
      have hPre' := hBaseNat ▸ hPre
      obtain ⟨d0, hd0⟩ := decChar_pre_of_drop 0 8 ht' (by decide) rfl hFit8 hPre'
      obtain ⟨d1, hd1⟩ := decChar_pre_of_drop 1 8 ht' (by decide) rfl hFit8 hPre'
      obtain ⟨d2, hd2⟩ := decChar_pre_of_drop 2 8 ht' (by decide) rfl hFit8 hPre'
      obtain ⟨d3, hd3⟩ := decChar_pre_of_drop 3 8 ht' (by decide) rfl hFit8 hPre'
      obtain ⟨d4, hd4⟩ := decChar_pre_of_drop 4 8 ht' (by decide) rfl hFit8 hPre'
      obtain ⟨d5, hd5⟩ := decChar_pre_of_drop 5 8 ht' (by decide) rfl hFit8 hPre'
      obtain ⟨d6, hd6⟩ := decChar_pre_of_drop 6 8 ht' (by decide) rfl hFit8 hPre'
      have hd7 := decChar_last_of_drop 8 ht' (by decide) rfl _ (by simpa [hBaseNat] using hLast)
      obtain ⟨bs, hbs, hbsLen⟩ := (b32Tail8_spec isHex c0 c1 c2 c3 c4 c5 c6 c7 hne7).2
        d0 d1 d2 d3 d4 d5 d6 dLast hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7
      exact radix_tail_mask_ok (mask := 0) (tailLen := 5) (by decide) hSp'
        ⟨fun hne => absurd (Nat.mod_one dLast.toNat) hne,
         fun _ => ⟨bs, ht ▸ hbs, hbsLen⟩⟩
        (hfOutNat.trans hPrefLen.symm) rfl (by rw [hPrefLen]; omega) hSbsLt hNone hSome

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
  refine radixValidateCountCore_wp (Qret := Qret) (A := A) 7#64 3#32 2#32 8 5 _ _ _
    (b32DecodeChar isHex) (b32DecodeFull isHex) (b32DecodeBytes isHex)
    (fun r8 => (r8 == 1#64) || ((r8 == 3#64) || (r8 == 6#64)))
    (fun u n => if u then n % 8 = 0 else n % 8 ≠ 1 ∧ n % 8 ≠ 3 ∧ n % 8 ≠ 6) b32PadNcFn
    flags hDecSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun r _ h => wp_hOr_cmpSize3 r 1#64 3#64 6#64 m h)
    (fun u rBV hne hr8 => by
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.or_eq_false_iff]
        refine ⟨fun h => b32DecodeBytes_badLen isHex false sbs hne ?_,
          fun ⟨h1, h3, h6⟩ => ⟨⟨?_, ?_, ?_⟩, fun hT => by cases hT⟩⟩
        · rcases h with h | h | h
          · left; rw [← hr8, eq_of_beq h]; rfl
          · right; left; rw [← hr8, eq_of_beq h]; rfl
          · right; right; rw [← hr8, eq_of_beq h]; rfl
        · intro hm
          have he : rBV = 1#64 := BitVec.eq_of_toNat_eq (hr8.trans hm)
          rw [he] at h1; cases h1
        · intro hm
          have he : rBV = 3#64 := BitVec.eq_of_toNat_eq (hr8.trans hm)
          rw [he] at h3; cases h3
        · intro hm
          have he : rBV = 6#64 := BitVec.eq_of_toNat_eq (hr8.trans hm)
          rw [he] at h6; cases h6
      · simp only [↓reduceIte]
        refine ⟨fun h => b32DecodeBytes_badLen isHex true sbs hne fun hm0 => ?_, fun h => ?_⟩
        · have he : rBV = 0#64 := BitVec.eq_of_toNat_eq (hr8.trans hm0)
          rw [he] at h; cases h
        · have hz : rBV = 0#64 := by simpa using h
          have hm0 : sbs.length % 8 = 0 := by rw [← hr8, hz]; rfl
          exact ⟨hm0, fun _ => hm0⟩)
    (fun u hne hOk => b32DecodeBytes_split isHex u sbs hne hOk)
    (fun q full hF => b32DecodeFull_length isHex q sbs full hF)
    (fun q hMul ⟨b, hb, k, hk, hkb, hnone⟩ => by
      cases hF : b32DecodeFull isHex q sbs
      · rfl
      · exfalso
        have h8b : 8 * b + 7 < sbs.length := by omega
        have h8 := (b32DecodeFull_isSome_iff isHex q sbs (Nat.mul_comm q 8 ▸ hMul)).mp
          (by rw [hF]; rfl) b h8b hb
        have hSomeK : (b32DecodeChar isHex (sbs[8 * b + k]'(by omega))).isSome = true := by
          rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
          · exact h8.1
          · exact h8.2.1
          · exact h8.2.2.1
          · exact h8.2.2.2.1
          · exact h8.2.2.2.2.1
          · exact h8.2.2.2.2.2.1
          · exact h8.2.2.2.2.2.2.1
          · exact h8.2.2.2.2.2.2.2
          · omega
        have hEq : sbs[b * 8 + k]'hkb = sbs[8 * b + k]'(by omega) := by congr 1; omega
        rw [← hEq, hnone] at hSomeK; cases hSomeK)
    (fun q hMul hBlkOk => (b32DecodeFull_isSome_iff isHex q sbs (Nat.mul_comm q 8 ▸ hMul)).mpr
      fun k _ hkb => by
        obtain ⟨_, h0⟩ := hBlkOk k hkb 0 (by decide)
        obtain ⟨_, h1⟩ := hBlkOk k hkb 1 (by decide)
        obtain ⟨_, h2⟩ := hBlkOk k hkb 2 (by decide)
        obtain ⟨_, h3⟩ := hBlkOk k hkb 3 (by decide)
        obtain ⟨_, h4⟩ := hBlkOk k hkb 4 (by decide)
        obtain ⟨_, h5⟩ := hBlkOk k hkb 5 (by decide)
        obtain ⟨_, h6⟩ := hBlkOk k hkb 6 (by decide)
        obtain ⟨_, h7⟩ := hBlkOk k hkb 7 (by decide)
        exact ⟨by simpa [Nat.mul_comm k 8] using h0, by simpa [Nat.mul_comm k 8] using h1,
          by simpa [Nat.mul_comm k 8] using h2, by simpa [Nat.mul_comm k 8] using h3,
          by simpa [Nat.mul_comm k 8] using h4, by simpa [Nat.mul_comm k 8] using h5,
          by simpa [Nat.mul_comm k 8] using h6, by simpa [Nat.mul_comm k 8] using h7⟩)
    (fun baseBV hb _ h => wp_padNc_b32 baseBV hb hm h)
    (fun b _ => by
      dsimp only [b32PadNcFn]
      split
      · split
        · decide
        · split <;> decide
      · split <;> decide)
    (fun usePad remBV fbBV fOutBV baseBV ncBV pref hUp _ hSbsLt hOkLen _ hRemNat
        hfbNat hfOutNat hBaseNat hPrefLen hNcEq hNcNz hSp' => by
      refine b32Validate_tail_wp flags isHex usePad fbBV fOutBV baseBV ncBV
        hDecSpec hm hSbsLt hfOutNat hBaseNat hPrefLen hSp' ?_
        (hUp ▸ hNone) (hUp ▸ hSome)
      cases hP : usePad
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hOkLen hfbNat hNcEq ⊢
        subst hNcEq
        have hRemNz : sbs.length % 8 ≠ 0 := fun h0 =>
          hNcNz (BitVec.eq_of_toNat_eq (hRemNat.trans h0))
        have hBaseAdd : baseBV.toNat + sbs.length % 8 = sbs.length := by
          rw [hBaseNat, hfbNat]; exact Nat.div_add_mod sbs.length 8
        rcases (show sbs.length % 8 = 2 ∨ sbs.length % 8 = 4 ∨
            sbs.length % 8 = 5 ∨ sbs.length % 8 = 7 by omega) with hm2 | hm4 | hm5 | hm7
        · left
          refine ⟨_, _, [], BitVec.eq_of_toNat_eq (hRemNat.trans hm2), by omega, by omega,
            by rw [← hBaseNat]; simpa using list_drop_end2 baseBV.toNat sbs (by omega), rfl⟩
        · right; left
          refine ⟨_, _, _, _, [], BitVec.eq_of_toNat_eq (hRemNat.trans hm4), by omega, by omega,
            by rw [← hBaseNat]; simpa using list_drop_end4 baseBV.toNat sbs (by omega),
            rfl, fun h => False.elim h⟩
        · right; right; left
          refine ⟨_, _, _, _, _, [], BitVec.eq_of_toNat_eq (hRemNat.trans hm5), by omega, by omega,
            by rw [← hBaseNat]; simpa using list_drop_end5 baseBV.toNat sbs (by omega),
            rfl, fun h => False.elim h⟩
        · right; right; right; left
          refine ⟨_, _, _, _, _, _, _, [], BitVec.eq_of_toNat_eq (hRemNat.trans hm7),
            by omega, by omega,
            by rw [← hBaseNat]; simpa using list_drop_end7 baseBV.toNat sbs (by omega),
            rfl, fun h => False.elim h⟩
      · simp only [hP, ↓reduceIte] at hOkLen hfbNat hNcEq ⊢
        have hBaseLen : baseBV.toNat + 8 = sbs.length := by rw [hBaseNat, hfbNat]; omega
        have hDrop8 := list_drop_end8 baseBV.toNat sbs hBaseLen
        have hDropFb : sbs.drop (8 * fbBV.toNat) =
            [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
             sbs[baseBV.toNat + 2]'(by omega), sbs[baseBV.toNat + 3]'(by omega),
             sbs[baseBV.toNat + 4]'(by omega), sbs[baseBV.toNat + 5]'(by omega),
             sbs[baseBV.toNat + 6]'(by omega), sbs[baseBV.toNat + 7]'(by omega)] := by
          rw [← hBaseNat]; exact hDrop8
        have hCls := b32_pad_tail_class
          (sbs[baseBV.toNat + 2]'(by omega)) (sbs[baseBV.toNat + 3]'(by omega))
          (sbs[baseBV.toNat + 4]'(by omega)) (sbs[baseBV.toNat + 5]'(by omega))
          (sbs[baseBV.toNat + 6]'(by omega)) (sbs[baseBV.toNat + 7]'(by omega))
        dsimp only at hCls
        dsimp only [b32PadNcFn] at hNcEq
        rw [← getD_eq_getElem (by omega : baseBV.toNat + 2 < sbs.length),
          ← getD_eq_getElem (by omega : baseBV.toNat + 3 < sbs.length),
          ← getD_eq_getElem (by omega : baseBV.toNat + 4 < sbs.length),
          ← getD_eq_getElem (by omega : baseBV.toNat + 5 < sbs.length),
          ← getD_eq_getElem (by omega : baseBV.toNat + 6 < sbs.length),
          ← getD_eq_getElem (by omega : baseBV.toNat + 7 < sbs.length),
          ← hNcEq] at hCls
        rcases hCls with ⟨h2, hc2, hc3, hc4, hc5, hc6, hc7⟩ |
            ⟨h4, h23, hc4, hc5, hc6, hc7⟩ | ⟨h5, h4, hc5, hc6, hc7⟩ |
            ⟨h7, h56, hc7⟩ | ⟨h8, h7⟩
        · left
          rw [getD_eq_getElem (by omega)] at hc2 hc3 hc4 hc5 hc6 hc7
          exact ⟨_, _, [61, 61, 61, 61, 61, 61], h2, by omega, by omega,
            by rw [hDropFb, hc2, hc3, hc4, hc5, hc6, hc7]; rfl, rfl⟩
        · right; left
          rw [getD_eq_getElem (by omega)] at h23 hc4 hc5 hc6 hc7
          rw [getD_eq_getElem (by omega)] at h23
          exact ⟨_, _, _, _, [61, 61, 61, 61], h4, by omega, by omega,
            by rw [hDropFb, hc4, hc5, hc6, hc7]; rfl, rfl, fun _ => h23⟩
        · right; right; left
          rw [getD_eq_getElem (by omega)] at h4 hc5 hc6 hc7
          exact ⟨_, _, _, _, _, [61, 61, 61], h5, by omega, by omega,
            by rw [hDropFb, hc5, hc6, hc7]; rfl, rfl, fun _ => h4⟩
        · right; right; right; left
          rw [getD_eq_getElem (by omega)] at h56 hc7
          rw [getD_eq_getElem (by omega)] at h56
          exact ⟨_, _, _, _, _, _, _, [61], h7, by omega, by omega,
            by rw [hDropFb, hc7]; rfl, rfl, fun _ => h56⟩
        · right; right; right; right
          rw [getD_eq_getElem (by omega)] at h7
          exact ⟨_, _, _, _, _, _, _, _, trivial, h8, hBaseLen, hDropFb, h7⟩)
    hm hNone hSome

end LeanQbe.T.Frontend.Hare.Std
