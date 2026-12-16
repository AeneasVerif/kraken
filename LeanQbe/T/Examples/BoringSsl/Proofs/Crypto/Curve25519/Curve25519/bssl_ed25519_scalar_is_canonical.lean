/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `bssl_ed25519_scalar_is_canonical`

Proves `bssl_ed25519_scalar_is_canonical_wp` against `bsslEd25519ScalarIsCanonicalSpec ro`
(`BytesReadable` RAM/`.rodata`, exact RFC 8032 §5.1.7 `S < Ed25519.edL`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ed25519_scalar_is_canonical`. -/
public theorem bssl_ed25519_scalar_is_canonical_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLoad : Γ.Has "asym_load_u64_le" (asymLoadU64LeSpec ro)) :
    ∀ a m Q X, bsslEd25519ScalarIsCanonicalSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ed25519_scalar_is_canonical_body a m Q X := by
  rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨s32, hlen, hb, hQ⟩
  unfold Func.wpRoInd bssl_ed25519_scalar_is_canonical_body
  let b0 := s32.take 8; let b1 := (s32.drop 8).take 8
  let b2 := (s32.drop 16).take 8; let b3 := (s32.drop 24).take 8
  have hb0 : BytesReadable ro m sPtr b0 := by
    simpa [b0] using bytesReadable_slice hb (off := 0) (len := 8) (by omega) (by omega)
  have hb1 : BytesReadable ro m (sPtr + 8#64) b1 :=
    bytesReadable_slice hb (off := 8) (len := 8) (by omega) (by omega)
  have hb2 : BytesReadable ro m (sPtr + 16#64) b2 :=
    bytesReadable_slice hb (off := 16) (len := 8) (by omega) (by omega)
  have hb3 : BytesReadable ro m (sPtr + 24#64) b3 :=
    bytesReadable_slice hb (off := 24) (len := 8) (by omega) (by omega)
  have hl0 : b0.length = 8 := by simp [b0, hlen]
  have hl1 : b1.length = 8 := by simp [b1, hlen]
  have hl2 : b2.length = 8 := by simp [b2, hlen]
  have hl3 : b3.length = 8 := by simp [b3, hlen]
  have hn0 : leBytesToNat b0 < 2 ^ 64 := by have h := leBytesToNat_lt b0; rwa [hl0] at h
  have hn1 : leBytesToNat b1 < 2 ^ 64 := by have h := leBytesToNat_lt b1; rwa [hl1] at h
  have hn2 : leBytesToNat b2 < 2 ^ 64 := by have h := leBytesToNat_lt b2; rwa [hl2] at h
  have hn3 : leBytesToNat b3 < 2 ^ 64 := by have h := leBytesToNat_lt b3; rwa [hl3] at h
  have hlex := ed25519_lex4_lt_iff _ _ _ _ hn0 hn1 hn2 hn3
  rw [← leBytesToNat_32_limbs s32 hlen] at hlex
  have hCanEq : ed25519ScalarIsCanonical s32 = decide (leBytesToNat s32 < edL) := by
    simp [ed25519ScalarIsCanonical, hlen]
  rw [hCanEq] at hQ
  have htoN : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hQ' : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 ↔ leBytesToNat s32 < edL) → Q (rc, ()) m := by
    intro rc hrc hiff
    by_cases hlt : leBytesToNat s32 < edL
    · have : rc = 1#32 := hiff.mpr hlt; subst this; simpa [hlt] using hQ
    · have : rc = 0#32 := by rcases hrc with rfl | rfl; rfl; exact absurd (hiff.mp rfl) hlt
      subst this; simpa [hlt] using hQ
  sym =>
    ftactic =>
      refine wpRoInd_call_has hLoad
        (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b0) ∧ m' = m)
        ⟨b0, hl0, hb0, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m0 ⟨hw, hm0⟩ => ?_; subst hw; subst m0
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_has hLoad
        (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b1) ∧ m' = m)
        ⟨b1, hl1, hb1, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m1 ⟨hw, hm1⟩ => ?_; subst hw; subst m1
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_has hLoad
        (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b2) ∧ m' = m)
        ⟨b2, hl2, hb2, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m2 ⟨hw, hm2⟩ => ?_; subst hw; subst m2
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_has hLoad
        (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b3) ∧ m' = m)
        ⟨b3, hl3, hb3, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m3 ⟨hw, hm3⟩ => ?_; subst hw; subst m3
    fsteps
    all_goals tactic =>
      first | exact Or.inl rfl | exact Or.inr rfl |
        (have hs := hlex.symm; dsimp only [b0, b1, b2, b3] at *
         have h0' := htoN _ hn0; have h1' := htoN _ hn1
         have h2' := htoN _ hn2; have h3' := htoN _ hn3
         have c0 : BitVec.toNat (0x5812631a5cf5d3ed : BitVec 64) = 0x5812631a5cf5d3ed := rfl
         have c1 : BitVec.toNat (0x14def9dea2f79cd6 : BitVec 64) = 0x14def9dea2f79cd6 := rfl
         have c2 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
         have c3 : BitVec.toNat (0x1000000000000000 : BitVec 64) = 0x1000000000000000 := rfl
         have hbEq : ∀ x y : BitVec 64, (x = y) ↔ (x.toNat = y.toNat) :=
           fun _ _ => ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
         try simp only [hbEq] at *
         by_cases k3 : leBytesToNat ((s32.drop 24).take 8) ≠ 0x1000000000000000
         · rw [ite_eq_left k3] at hs
           exact hQ' _ (by first | exact Or.inl rfl | exact Or.inr rfl)
             (by constructor <;> intro h <;>
               first | rfl | exact absurd h (by decide) |
                 exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega))
         · rw [ite_eq_right k3] at hs
           by_cases k2 : leBytesToNat ((s32.drop 16).take 8) ≠ 0
           · rw [ite_eq_left k2] at hs
             exact hQ' _ (by first | exact Or.inl rfl | exact Or.inr rfl)
               (by constructor <;> intro h <;>
                 first | rfl | exact absurd h (by decide) |
                   exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega))
           · rw [ite_eq_right k2] at hs
             by_cases k1 : leBytesToNat ((s32.drop 8).take 8) ≠ 0x14def9dea2f79cd6
             · rw [ite_eq_left k1] at hs
               exact hQ' _ (by first | exact Or.inl rfl | exact Or.inr rfl)
                 (by constructor <;> intro h <;>
                   first | rfl | exact absurd h (by decide) |
                     exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega))
             · rw [ite_eq_right k1] at hs
               exact hQ' _ (by first | exact Or.inl rfl | exact Or.inr rfl)
                 (by constructor <;> intro h <;>
                   first | rfl | exact absurd h (by decide) |
                     exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega)))

#assert_std3 bssl_ed25519_scalar_is_canonical_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
