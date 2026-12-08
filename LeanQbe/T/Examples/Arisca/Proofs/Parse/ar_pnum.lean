/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pnum
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_pnum` (`Arisca.Proofs.Parse.ar_pnum`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse

private theorem isDigit_iff (b : Nat) : isDigit b = true ↔ 48 ≤ b ∧ b ≤ 57 := by
  unfold isDigit
  cases h1 : Nat.ble 48 b <;> cases h2 : Nat.ble b 57
  · have hn1 : ¬ 48 ≤ b := fun h => by rw [Nat.ble_eq.mpr h] at h1; cases h1
    simp [hn1]
  · have hn1 : ¬ 48 ≤ b := fun h => by rw [Nat.ble_eq.mpr h] at h1; cases h1
    simp [hn1]
  · have hn2 : ¬ b ≤ 57 := fun h => by rw [Nat.ble_eq.mpr h] at h2; cases h2
    simp [hn2]
  · simp [Nat.ble_eq.mp h1, Nat.ble_eq.mp h2]

private theorem isDigit_false_iff (b : Nat) : isDigit b = false ↔ b < 48 ∨ 57 < b := by
  have h := isDigit_iff b
  cases hd : isDigit b <;> simp [hd] at h ⊢ <;> omega

private theorem pnum_eq_pnumGo {term : Nat} {β : Type} {fail : β} {k : Nat → List Nat → β}
    {bs : List UInt8} {pos : Nat} (hpos : pos < bs.length)
    (hdig : isDigit bs[pos].toNat = true) :
    pnum term fail ((toNatBytes bs).drop pos) k =
      pnumGo term fail k ((toNatBytes bs).drop pos) 0 := by
  rw [drop_toNatBytes_cons hpos]
  unfold pnum rd
  simp only [hdig, ← drop_toNatBytes_cons hpos]

private theorem pnumGo_step_digit {term : Nat} {β : Type} {fail : β} {k : Nat → List Nat → β}
    {bs : List UInt8} {p : Nat} (hp : p < bs.length) (hdig : isDigit bs[p].toNat = true)
    (acc : Nat) :
    pnumGo term fail k ((toNatBytes bs).drop p) acc =
      pnumGo term fail k ((toNatBytes bs).drop (p + 1)) (acc * 10 + (bs[p].toNat - 48)) := by
  rw [drop_toNatBytes_cons hp]
  unfold pnumGo
  simp only [hdig]
  rfl

private theorem pnumGo_stop_term {term : Nat} {β : Type} {fail : β} {k : Nat → List Nat → β}
    {bs : List UInt8} {p : Nat} (hp : p < bs.length) (hnd : isDigit bs[p].toNat = false)
    (hterm : bs[p].toNat = term) (acc : Nat) :
    pnumGo term fail k ((toNatBytes bs).drop p) acc = k acc ((toNatBytes bs).drop (p + 1)) := by
  rw [drop_toNatBytes_cons hp]
  unfold pnumGo
  have hbeq : Nat.beq bs[p].toNat term = true := Nat.beq_eq.mpr hterm
  simp only [hnd, hbeq]

private theorem bv32_toInt_of_lt (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).toInt = (x : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]
  have h : 2 * x < 2 ^ 32 := by omega
  simp only [h, ↓reduceIte]

private theorem bv32_setWidth_u8_toInt (b : UInt8) :
    (b.toBitVec.setWidth 32).toInt = (b.toNat : Int) := by
  have hb := b.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  have h : 2 * b.toNat < 2 ^ 32 := by omega
  simp only [h, ↓reduceIte]

private theorem u8_sle_lo (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (BitVec.ofNat 32 k).sle (b.toBitVec.setWidth 32) = true) : k ≤ b.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, bv32_toInt_of_lt k hk, bv32_setWidth_u8_toInt] at h
  omega

private theorem u8_sle_lo_false (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (BitVec.ofNat 32 k).sle (b.toBitVec.setWidth 32) = false) : b.toNat < k := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, bv32_toInt_of_lt k hk,
    bv32_setWidth_u8_toInt] at h
  omega

private theorem u8_sle_hi (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (b.toBitVec.setWidth 32).sle (BitVec.ofNat 32 k) = true) : b.toNat ≤ k := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, bv32_toInt_of_lt k hk, bv32_setWidth_u8_toInt] at h
  omega

private theorem u8_sle_hi_false (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (b.toBitVec.setWidth 32).sle (BitVec.ofNat 32 k) = false) : k < b.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, bv32_toInt_of_lt k hk,
    bv32_setWidth_u8_toInt] at h
  omega

private structure PnumSt where
  p : BitVec 64
  v : BitVec 64
  nd : BitVec 32

/-- WP soundness proof for `ar_pnum` against `arPnumSpec`. -/
public theorem ar_pnum_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arPnumSpec xs m Q X → Func.wp Γ ar_pnum_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  unfold Func.wp ar_pnum_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_record_mem (α := PnumSt)
        (fun st => (st.p, st.v, st.nd, ()))
        (fun st => 11 - st.nd.toNat)
        (fun st m' => m' = m ∧ st.nd.toNat ≤ 10 ∧ st.v.toNat ≤ 0xFFFFFFFF ∧
          st.p.toNat = pos.toNat + st.nd.toNat ∧
          (st.nd.toNat = 0 → st.v = 0#64) ∧
          (st.nd.toNat > 0 →
            pos.toNat < n.toNat ∧ st.p.toNat ≤ n.toNat ∧
            isDigit (bs.getD pos.toNat 0).toNat = true ∧
            ∀ (term : Nat) {β : Type} (fail : β) (k : Nat → List Nat → β),
              pnum term fail ((toNatBytes bs).drop pos.toNat) k =
                pnumGo term fail k ((toNatBytes bs).drop st.p.toNat) st.v.toNat))
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              exact hJ ⟨pos, 0#64, 0#32⟩ m ⟨rfl, by simp, by simp, by simp, fun _ => rfl,
                fun h => by simp at h⟩)
        (fun J_lp st m' ⟨hm', hnd, hv, hp, hv0, hinv⟩ hJ_lp => by
          subst hm'
          refine wp_join_group (fun _ mExit => mExit = m' ∧
            (st.p.toNat < n.toNat → isDigit (bs.getD st.p.toNat 0).toNat = false)) ?_ ?_
          · intro _ _ mExit ⟨hmE, hstop⟩
            subst hmE
            sym =>
              fsteps
              · tactic => exact fun h => absurd h (by decide)
              · tactic =>
                  have hnd_pos : 0 < st.nd.toNat :=
                    Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
                  obtain ⟨_, hp_le, _, hfn⟩ := hinv hnd_pos
                  intro _
                  have hv32 : (st.v.setWidth 32).toNat = st.v.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                  refine ⟨by omega, hp_le, hstop, fun term β fail k hpn hterm => ?_⟩
                  rw [hfn term fail k, hv32]
                  have hlt_bs : st.p.toNat < bs.length := by omega
                  have hterm' : (bs[st.p.toNat]'hlt_bs).toNat = term := by
                    simpa [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hlt_bs] using hterm
                  have hnd_p' : isDigit (bs[st.p.toNat]'hlt_bs).toNat = false := by
                    simpa [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hlt_bs] using hstop hpn
                  exact pnumGo_stop_term hlt_bs hnd_p' hterm' st.v.toNat
          · intro K hK
            sym =>
              fsteps
              · tactic => exact fun h => absurd h (by decide)
              · tactic => exact fun h => absurd h (by decide)
              · tactic =>
                  have hlt_pn : st.p.toNat < n.toNat := by omega
                  have hlt_bs : st.p.toNat < bs.length := by omega
                  have hge48 : 48 ≤ (bs.getD st.p.toNat 0).toNat := by
                    have h := ‹BitVec.sle 48#32 (BitVec.setWidth 32 _) = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_lo 48 (by decide) _ h
                  have hle57 : (bs.getD st.p.toNat 0).toNat ≤ 57 := by
                    have h := ‹BitVec.sle (BitVec.setWidth 32 _) 57#32 = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_hi 57 (by decide) _ h
                  have hnd' : (st.nd + 1#32).toNat ≤ 10 := by
                    have h := ‹¬ (10#32 : BitVec 32).toNat < (st.nd + 1#32).toNat›
                    bv_omega
                  have hget : bs.getD st.p.toNat 0 = bs[st.p.toNat]'hlt_bs := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_bs]
                  have hdig_p : isDigit (bs[st.p.toNat]'hlt_bs).toNat = true :=
                    (isDigit_iff _).mpr ⟨hget ▸ hge48, hget ▸ hle57⟩
                  have hb_lt256 := (bs.getD st.p.toNat 0).toNat_lt
                  have hsext_eq :
                      (BitVec.signExtend 64
                        (BitVec.setWidth 32 (bs.getD st.p.toNat 0).toBitVec - 48#32)).toNat =
                        (bs.getD st.p.toNat 0).toNat - 48 := by
                    let d32 := BitVec.setWidth 32 (bs.getD st.p.toNat 0).toBitVec - 48#32
                    have hsub32 : d32.toNat = (bs.getD st.p.toNat 0).toNat - 48 := by
                      dsimp only [d32]
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                        rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
                          Nat.mod_eq_of_lt (by omega : (bs.getD st.p.toNat 0).toNat < 2 ^ 32)]
                        show 48 ≤ _; omega)),
                        BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
                        Nat.mod_eq_of_lt (by omega : (bs.getD st.p.toNat 0).toNat < 2 ^ 32)]
                      rfl
                    have hmsb : d32.msb = false := by
                      rw [BitVec.msb_eq_false_iff_two_mul_lt, hsub32]; omega
                    rw [BitVec.toNat_signExtend, hmsb]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                    rw [FC.Ext.bv64_setWidth32_toNat, hsub32]
                  have hv_lt : st.v.toNat * 10 + ((bs.getD st.p.toNat 0).toNat - 48) < 2 ^ 64 := by
                    omega
                  have hv'_eq :
                      (st.v * 10#64 + BitVec.signExtend 64
                        (BitVec.setWidth 32 (bs.getD st.p.toNat 0).toBitVec - 48#32)).toNat =
                        st.v.toNat * 10 + ((bs.getD st.p.toNat 0).toNat - 48) := by
                    rw [BitVec.toNat_add, BitVec.toNat_mul,
                      show (10#64 : BitVec 64).toNat = 10 from rfl, hsext_eq,
                      Nat.mod_eq_of_lt (by omega : st.v.toNat * 10 < 2 ^ 64),
                      Nat.mod_eq_of_lt hv_lt]
                  have hv'_le :
                      (st.v * 10#64 + BitVec.signExtend 64
                        (BitVec.setWidth 32 (bs.getD st.p.toNat 0).toBitVec - 48#32)).toNat ≤
                        0xFFFFFFFF := by
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                    have hc' : ¬ 0xFFFFFFFF <
                        (st.v * 10#64 + BitVec.signExtend 64
                          (BitVec.setWidth 32 (bs.getD st.p.toNat 0).toBitVec - 48#32)).toNat := by
                      simpa [BitVec.toNat_add, BitVec.toNat_mul] using hc
                    omega
                  have hp'_eq : (st.p + 1#64).toNat = st.p.toNat + 1 := by bv_omega
                  have hnd'_eq : (st.nd + 1#32).toNat = st.nd.toNat + 1 := by bv_omega
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                  refine hJ_lp
                    ⟨st.p + 1#64, st.v * 10#64 + BitVec.signExtend 64
                      (BitVec.setWidth 32 (bs.getD st.p.toNat 0).toBitVec - 48#32), st.nd + 1#32⟩
                    m' (by dsimp only; rw [hnd'_eq]; omega)
                    ⟨rfl, by dsimp only; rw [hnd'_eq]; omega,
                      by dsimp only; exact hv'_le,
                      by dsimp only; rw [hp'_eq, hnd'_eq]; omega,
                      fun h => by dsimp only at h; rw [hnd'_eq] at h; omega,
                      fun _ => ?_⟩
                  dsimp only
                  by_cases hnd0 : st.nd.toNat = 0
                  · have hp0 : st.p.toNat = pos.toNat := by omega
                    have hpos_lt : pos.toNat < n.toNat := by omega
                    have hdig_pos : isDigit (bs.getD pos.toNat 0).toNat = true := by
                      simp only [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega : pos.toNat < bs.length),
                        Option.getD_some]
                      simpa [hp0] using hdig_p
                    have hst_v : st.v.toNat = 0 := by rw [hv0 hnd0]; rfl
                    refine ⟨hpos_lt, by rw [hp'_eq]; omega, hdig_pos, fun term β fail k => ?_⟩
                    rw [pnum_eq_pnumGo (by omega) (by simpa [hp0] using hdig_p), ← hp0,
                      pnumGo_step_digit hlt_bs hdig_p 0, hp'_eq, hv'_eq, hget, hst_v]
                  · obtain ⟨hpos_lt, _, hdig_pos, hfn⟩ := hinv (by omega)
                    refine ⟨hpos_lt, by rw [hp'_eq]; omega, hdig_pos, fun term β fail k => ?_⟩
                    rw [hfn term fail k, pnumGo_step_digit hlt_bs hdig_p st.v.toNat,
                      hp'_eq, hv'_eq, hget]
              · tactic =>
                  exact ⟨rfl, fun _ => by
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                    have hgt57 := u8_sle_hi_false 57 (by decide) _ (by simpa using hc)
                    exact (isDigit_false_iff _).mpr (Or.inr hgt57)⟩
              · tactic =>
                  exact ⟨rfl, fun _ => by
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                    have hlt48 := u8_sle_lo_false 48 (by decide) _ (by simpa using hc)
                    exact (isDigit_false_iff _).mpr (Or.inl hlt48)⟩
              · tactic =>
                  exact ⟨rfl, fun h => by omega⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Parse
