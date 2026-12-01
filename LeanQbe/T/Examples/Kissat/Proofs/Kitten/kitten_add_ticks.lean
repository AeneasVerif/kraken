/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof for `kitten_add_ticks` (`Proofs.Kitten.kitten_add_ticks`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k1_ticks_rem_toNat (t : BitVec 32) :
    (4294967295 - BitVec.setWidth 64 t).toNat = 0xFFFFFFFF - t.toNat := by
  have ht := t.isLt
  have h42 : (4294967295 : BitVec 64).toNat = 0xFFFFFFFF := by decide
  have hlt64 : t.toNat < 2 ^ 64 := Nat.lt_trans ht (by decide)
  have hsw : (BitVec.setWidth 64 t).toNat = t.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
  have hle : BitVec.setWidth 64 t ≤ (4294967295 : BitVec 64) := by
    rw [BitVec.le_def, hsw, h42]; omega
  rw [BitVec.toNat_sub_of_le hle, h42, hsw]

private theorem k1_ticks_add_bv (t : BitVec 32) (delta : BitVec 64)
    (hlt : ¬ 0xFFFFFFFF - t.toNat ≤ delta.toNat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 t + delta) =
      BitVec.ofNat 32 (t.toNat + delta.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have ht := t.isLt
  have hlt64 : t.toNat < 2 ^ 64 := Nat.lt_trans ht (by decide)
  have hsum : t.toNat + delta.toNat < 2 ^ 64 := by omega
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hsum]

private theorem k1_hdr_set_ticks (ks : KittenState) (tk : BitVec 32) :
    (kittenHdrWords ks).set (44 / 4) tk = kittenHdrWords { ks with ticks := tk } := rfl

/-- FrameCalc `Func.wp` proof for `kitten_add_ticks`. -/
public theorem kitten_add_ticks_wp (Γ : Env) :
    ∀ args m Q X, kittenAddTicksSpec args m Q X →
      Func.wp Γ kitten_add_ticks_body args m Q X := by
  rintro ⟨kPtr, delta, ⟨⟩⟩ m Q X ⟨E, ks, R, _hE, hsh, hm, hQ⟩
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h11 : (kittenHdrWords ks)[44 / 4]'(by omega) = ks.ticks := rfl
  unfold Func.wp kitten_add_ticks_body
  rw [kittenMem_eq_hdr_tail, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine k1_wp_val_group (kittenAddTicksVal ks.ticks delta, ()) ?_ ?_
      · intro J
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk pk_h _ hm'
            have htail_eq : kittenTailMem E kPtr
                  { ks with ticks := kittenAddTicksVal ks.ticks delta } =
                kittenTailMem E kPtr ks := rfl
            have hhd : pk = kittenHdrWords
                { ks with ticks := kittenAddTicksVal ks.ticks delta } := by
              rw [pk_h, k1_hdr_set_ticks]
            refine hQ (kittenAddTicksVal ks.ticks delta) _ ?_
            rw [kittenMem_eq_hdr_tail, sep_assoc, htail_eq, ← hhd]
            exact hm'
      · intro J hJ
        rw [h11]
        t_wp_unfold
        by_cases hcond : 0xFFFFFFFF - ks.ticks.toNat ≤ delta.toNat
        · have hval : (4294967295 : BitVec 32) = kittenAddTicksVal ks.ticks delta := by
            unfold kittenAddTicksVal; simp only [ge_iff_le, hcond, ↓reduceIte]; rfl
          refine ⟨fun _ => by rw [hval]; exact hJ, fun hc => ?_⟩
          exfalso
          have : (4294967295 - BitVec.setWidth 64 ks.ticks).ule delta = true := by
            simp only [BitVec.ule, decide_eq_true_eq, k1_ticks_rem_toNat]; exact hcond
          rw [this] at hc; cases hc
        · have hval : BitVec.setWidth 32 (BitVec.setWidth 64 ks.ticks + delta) =
              kittenAddTicksVal ks.ticks delta := by
            rw [k1_ticks_add_bv ks.ticks delta hcond]
            unfold kittenAddTicksVal; simp only [ge_iff_le, hcond, ↓reduceIte]
          refine ⟨fun hc => ?_, fun _ => by rw [hval]; exact hJ⟩
          exfalso
          simp only [BitVec.ule, decide_eq_true_eq, k1_ticks_rem_toNat] at hc
          exact hcond hc

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
