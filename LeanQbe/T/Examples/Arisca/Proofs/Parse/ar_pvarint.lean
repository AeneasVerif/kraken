/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pvarint
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `ar_pvarint` (`Arisca.Proofs.Parse.ar_pvarint`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse

private theorem pvarGo_step_cont {β : Type} {fail : β} {k : Nat → List Nat → β}
    {bs : List UInt8} {p : Nat} (hp : p < bs.length) (hc : 128 ≤ bs[p].toNat) (acc sh : Nat) :
    pvarGo fail k ((toNatBytes bs).drop p) acc sh =
      pvarGo fail k ((toNatBytes bs).drop (p + 1))
        (Nat.lor acc (Nat.shiftLeft (Nat.land bs[p].toNat 127) sh)) (sh + 7) := by
  rw [drop_toNatBytes_cons hp]
  unfold pvarGo
  have hble : Nat.ble 128 bs[p].toNat = true := Nat.ble_eq.mpr hc
  simp only [hble]

private theorem pvarGo_step_done {β : Type} {fail : β} {k : Nat → List Nat → β}
    {bs : List UInt8} {p : Nat} (hp : p < bs.length) (hc : bs[p].toNat < 128) (acc sh : Nat) :
    pvarGo fail k ((toNatBytes bs).drop p) acc sh =
      k (Nat.lor acc (Nat.shiftLeft (Nat.land bs[p].toNat 127) sh))
        ((toNatBytes bs).drop (p + 1)) := by
  rw [drop_toNatBytes_cons hp]
  unfold pvarGo
  have hble : Nat.ble 128 bs[p].toNat = false := by
    cases hb : Nat.ble 128 bs[p].toNat
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  simp only [hble]

private theorem nat_lor_shl_disj (acc v sh : Nat) (hacc : acc < 2 ^ sh) :
    Nat.lor acc (Nat.shiftLeft v sh) = acc + v * 2 ^ sh := by
  show acc ||| (v <<< sh) = acc + v * 2 ^ sh
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < sh
  · have hpow : 2 ^ sh = (2 * 2 ^ (sh - i - 1)) * 2 ^ i := by
      have h1 : 2 * 2 ^ (sh - i - 1) = 2 ^ (sh - i) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, show sh - i - 1 + 1 = sh - i by omega]
      rw [h1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmul : v * 2 ^ sh = (2 * (v * 2 ^ (sh - i - 1))) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hpowPos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h0 : (v * 2 ^ sh).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_left _ hpowPos,
        Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]; decide
    have ha1 : (acc + v * 2 ^ sh) / 2 ^ i % 2 = acc / 2 ^ i % 2 := by
      rw [hmul, Nat.add_mul_div_right _ _ hpowPos, Nat.mul_comm 2, Nat.add_mul_mod_self_right]
    rw [h0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, ha1]
  · have hge : sh ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ sh * 2 ^ (i - sh) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : acc.testBit i = false := by
      have hlti : acc < 2 ^ i := Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]; decide
    have hv1 : (acc + v * 2 ^ sh) / 2 ^ i = v / 2 ^ (i - sh) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hacc, Nat.zero_add]
    have hv2 : (v * 2 ^ sh) / 2 ^ i = v / 2 ^ (i - sh) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_left v (Nat.pow_pos (by decide))]
    rw [ha0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hv1, hv2]

private theorem pvar_bv_step (x : BitVec 64) (c : BitVec 8) (i : BitVec 32)
    (hi : i.toNat < 5) (hx : x.toNat < 2 ^ (7 * i.toNat)) :
    let x' := x ||| (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))
    x'.toNat = Nat.lor x.toNat (Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat)) ∧
    x'.toNat < 2 ^ (7 * (i.toNat + 1)) := by
  have hi7 : (7#32 * i).toNat = 7 * i.toNat := by c0_bv_omega [hi]
  have hc7 : (c.setWidth 32 &&& 0x7F#32).toNat = Nat.land c.toNat 127 := by
    have hlt256 := c.isLt
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]
    rfl
  have hc_lt : Nat.land c.toNat 127 < 128 := by
    rw [← hc7, BitVec.toNat_and, show (0x7F#32 : BitVec 32).toNat = 127 from rfl]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  have hmsb : (c.setWidth 32 &&& 0x7F#32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hc7]; omega
  have hsext : (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32)).toNat = Nat.land c.toNat 127 := by
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [bv_c0_toNat_setWidth_of_le (c.setWidth 32 &&& 0x7F#32) (by decide), hc7]
  have hsh_lt : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) < 2 ^ (7 * (i.toNat + 1)) := by
    have hpow : 2 ^ (7 * (i.toNat + 1)) = 128 * 2 ^ (7 * i.toNat) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide))
  have hsh_lt64 : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) < 2 ^ 64 := by
    have hpow : 2 ^ (7 * (i.toNat + 1)) ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsh_lt64' : Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat) < 2 ^ 64 := by
    show (Nat.land c.toNat 127) <<< (7 * i.toNat) < 2 ^ 64
    rw [Nat.shiftLeft_eq]; exact hsh_lt64
  have himod : (BitVec.setWidth 64 (7#32 * i)).toNat % 64 = 7 * i.toNat := by
    rw [bv_c0_toNat_setWidth_of_le _ (by decide), hi7, Nat.mod_eq_of_lt (by omega)]
  have hsh : (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64)).toNat =
      Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat) := by
    rw [bv_c0_toNat_shiftLeft_nat, hsext, himod,
      show Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) =
        Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat) from
        (Nat.shiftLeft_eq (Nat.land c.toNat 127) (7 * i.toNat)).symm,
      Nat.mod_eq_of_lt hsh_lt64']
  have hlor : (x ||| (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))).toNat =
      Nat.lor x.toNat (Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat)) := by
    rw [BitVec.toNat_or, hsh]; rfl
  refine ⟨hlor, ?_⟩
  change (x ||| BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64)).toNat < 2 ^ (7 * (i.toNat + 1))
  rw [hlor, nat_lor_shl_disj _ _ _ hx]
  have hpow : 2 ^ (7 * (i.toNat + 1)) = 2 ^ (7 * i.toNat) + 127 * 2 ^ (7 * i.toNat) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show 2 ^ 7 = 1 + 127 by decide, Nat.mul_add,
      Nat.mul_one]
    omega
  have hle : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) ≤ 127 * 2 ^ (7 * i.toNat) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem u8_and_128_eq_zero (b : UInt8) (h : b.toNat &&& 128 = 0) : b.toNat < 128 := by
  have hb := b.toNat_lt
  have htb : b.toNat.testBit 7 = false := by
    have ht := Nat.testBit_and b.toNat 128 7
    rw [h, Nat.zero_testBit] at ht
    simpa [show (128 : Nat).testBit 7 = true by decide] using ht
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 7 : Nat) = 128 from rfl] at htb
  have hdiv : b.toNat / 128 = 0 ∨ b.toNat / 128 = 1 := by omega
  rcases hdiv with h0 | h1
  · omega
  · rw [h1] at htb; cases htb

private theorem u8_and_128_ne_zero (b : UInt8) (h : b.toNat &&& 128 ≠ 0) : 128 ≤ b.toNat := by
  by_cases hlt : b.toNat < 128
  · exfalso; apply h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j = 7
    · subst hj
      have hdiv : b.toNat / 128 = 0 := Nat.div_eq_of_lt hlt
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have h128 : (128 : Nat).testBit j = false := by
        have : j < 7 ∨ 7 < j := by omega
        rcases this with hjlt | hjgt
        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 128 = 2 ^ j * (2 * 2 ^ (6 - j)) := by
            rw [← Nat.pow_succ', ← Nat.pow_add, show j + (6 - j + 1) = 7 by omega]
          rw [hpow, Nat.mul_div_right _ (Nat.pow_pos (by decide)), Nat.and_comm 1,
            Nat.and_one_is_mod, Nat.mul_mod_right]; decide
        · have hdiv : 128 / 2 ^ j = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; decide
      rw [h128, Bool.and_false]
  · omega

private structure PvarSt where
  p : BitVec 64
  x : BitVec 64
  i : BitVec 32

/-- WP soundness proof for `ar_pvarint` against `arPvarintSpec`. -/
public theorem ar_pvarint_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arPvarintSpec xs m Q X → Func.wp Γ ar_pvarint_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  unfold Func.wp ar_pvarint_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine c0_while_state (α := PvarSt)
        (fun st => (st.p, st.x, st.i, ()))
        (fun st => 5 - st.i.toNat)
        (fun st m' => m' = m ∧ st.i.toNat ≤ 5 ∧
          st.p.toNat = pos.toNat + st.i.toNat ∧
          (st.i.toNat > 0 → st.p.toNat ≤ n.toNat) ∧
          st.x.toNat < 2 ^ (7 * st.i.toNat) ∧
          ∀ {β : Type} (fail : β) (k : Nat → List Nat → β),
            pvar fail ((toNatBytes bs).drop pos.toNat) k =
              pvarGo fail k ((toNatBytes bs).drop st.p.toNat) st.x.toNat (7 * st.i.toNat))
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              exact hJ ⟨pos, 0#64, 0#32⟩ m ⟨rfl, by simp, by simp, fun h => by simp at h,
                by simp, fun fail k => rfl⟩)
        (fun J st m' ⟨hm', hi, hp, hp_le, hx, hfn⟩ hJ => by
          subst hm'
          sym =>
            fsteps
            · tactic => exact fun h => absurd h (by decide)
            · tactic => exact fun h => absurd h (by decide)
            · tactic =>
                have hi5 : st.i.toNat < 5 := ‹st.i.toNat < (5#32).toNat›
                have hlt_pn : st.p.toNat < n.toNat := by omega
                have hlt_bs : st.p.toNat < bs.length := by omega
                let c8 : BitVec 8 := (bs.getD st.p.toNat 0).toBitVec
                let x' := st.x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64))
                obtain ⟨hx'_eq, _⟩ := pvar_bv_step st.x c8 st.i hi5 hx
                have hc8_toNat : c8.toNat = (bs[st.p.toNat]'hlt_bs).toNat := by
                  simp [c8, List.getD_eq_getElem?_getD, hlt_bs]
                have hc_lt128 : (bs[st.p.toNat]'hlt_bs).toNat < 128 := by
                  have h := ‹BitVec.setWidth 32 _ &&& 128#32 = 0#32›
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                  have hc8_and : (c8.setWidth 32 &&& 0x80#32).toNat = 0 := by
                    dsimp only [c8]; rw [h, BitVec.toNat_zero]
                  have hlt256 := (bs[st.p.toNat]'hlt_bs).toNat_lt
                  rw [BitVec.toNat_and, BitVec.toNat_setWidth, hc8_toNat,
                    Nat.mod_eq_of_lt (by omega : (bs[st.p.toNat]'hlt_bs).toNat < 2 ^ 32),
                    show (0x80#32 : BitVec 32).toNat = 128 from rfl] at hc8_and
                  exact u8_and_128_eq_zero _ hc8_and
                have hx'_le : x'.toNat ≤ 0xFFFFFFFF := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hsh_eq : ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64) =
                      ((7#32 : BitVec 32).toNat * st.i.toNat % 2 ^ 32 % 64) := by
                    c0_bv_omega [hi5]
                  have : ¬ 0xFFFFFFFF < x'.toNat := by
                    dsimp only [x', c8]; rw [hsh_eq]; exact hc
                  omega
                have hp'_eq : (st.p + 1#64).toNat = st.p.toNat + 1 := by c0_bv_omega [hlt_pn]
                have hv32 : (x'.setWidth 32).toNat = x'.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                intro _
                refine ⟨by rw [show st.p + 1 = st.p + 1#64 from rfl, hp'_eq]; omega,
                  by rw [show st.p + 1 = st.p + 1#64 from rfl, hp'_eq]; omega,
                  fun {β} fail k => ?_⟩
                change pvar fail ((toNatBytes bs).drop pos.toNat) k =
                  k (x'.setWidth 32).toNat ((toNatBytes bs).drop (st.p + 1#64).toNat)
                rw [hfn fail k, pvarGo_step_done hlt_bs hc_lt128 st.x.toNat (7 * st.i.toNat),
                  hv32, hx'_eq, hc8_toNat, hp'_eq]
            · tactic =>
                have hi5 : st.i.toNat < 5 := ‹st.i.toNat < (5#32).toNat›
                have hlt_pn : st.p.toNat < n.toNat := by omega
                have hlt_bs : st.p.toNat < bs.length := by omega
                let c8 : BitVec 8 := (bs.getD st.p.toNat 0).toBitVec
                let x' := st.x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64))
                obtain ⟨hx'_eq, hx'_lt⟩ := pvar_bv_step st.x c8 st.i hi5 hx
                have hc8_toNat : c8.toNat = (bs[st.p.toNat]'hlt_bs).toNat := by
                  simp [c8, List.getD_eq_getElem?_getD, hlt_bs]
                have hc_ge128 : 128 ≤ (bs[st.p.toNat]'hlt_bs).toNat := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hc8_ne : (c8.setWidth 32 &&& 0x80#32).toNat ≠ 0 := by
                    intro h0; apply hc; apply BitVec.eq_of_toNat_eq
                    dsimp only [c8] at h0; rw [h0, BitVec.toNat_zero]
                  have hlt256 := (bs[st.p.toNat]'hlt_bs).toNat_lt
                  rw [BitVec.toNat_and, BitVec.toNat_setWidth, hc8_toNat,
                    Nat.mod_eq_of_lt (by omega : (bs[st.p.toNat]'hlt_bs).toNat < 2 ^ 32),
                    show (0x80#32 : BitVec 32).toNat = 128 from rfl] at hc8_ne
                  exact u8_and_128_ne_zero _ hc8_ne
                have hp'_eq : (st.p + 1#64).toNat = st.p.toNat + 1 := by c0_bv_omega [hlt_pn]
                have hi'_eq : (st.i + 1#32).toNat = st.i.toNat + 1 := by c0_bv_omega [hi5]
                simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                refine hJ ⟨st.p + 1#64, x', st.i + 1#32⟩ m' (by rw [hi'_eq]; omega)
                  ⟨rfl, by rw [hi'_eq]; omega, by rw [hp'_eq, hi'_eq]; omega,
                    fun _ => by rw [hp'_eq]; omega, by rw [hi'_eq]; exact hx'_lt,
                    fun fail k => ?_⟩
                rw [hfn fail k, pvarGo_step_cont hlt_bs hc_ge128 st.x.toNat (7 * st.i.toNat),
                  hx'_eq, hc8_toNat, hp'_eq, hi'_eq, Nat.mul_add, Nat.mul_one]
            · tactic => exact fun h => absurd h (by decide))

end LeanQbe.T.Examples.Arisca.Proofs.Parse
