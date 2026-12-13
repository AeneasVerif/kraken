/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pnum
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.CircuitLib.ByteParse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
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
open LeanQbe.T.Examples.CircuitLib.ByteParse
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
  simp only [hnd, Nat.beq_eq.mpr hterm]

/-- WP soundness proof for `ar_pnum` against `arPnumSpec`. -/
public theorem ar_pnum_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arPnumSpec xs m Q X → Func.wp Γ ar_pnum_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  unfold Func.wp ar_pnum_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_record_mem (α := BitVec 64 × BitVec 64 × BitVec 32)
        (fun st => (st.1, st.2.1, st.2.2, ()))
        (fun st => 11 - st.2.2.toNat)
        (fun st m' => m' = m ∧ st.2.2.toNat ≤ 10 ∧ st.2.1.toNat ≤ 0xFFFFFFFF ∧
          st.1.toNat = pos.toNat + st.2.2.toNat ∧
          (st.2.2.toNat = 0 → st.2.1 = 0#64) ∧
          (st.2.2.toNat > 0 →
            pos.toNat < n.toNat ∧ st.1.toNat ≤ n.toNat ∧
            isDigit (bs.getD pos.toNat 0).toNat = true ∧
            ∀ (term : Nat) {β : Type} (fail : β) (k : Nat → List Nat → β),
              pnum term fail ((toNatBytes bs).drop pos.toNat) k =
                pnumGo term fail k ((toNatBytes bs).drop st.1.toNat) st.2.1.toNat))
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              exact hJ (pos, 0#64, 0#32) m ⟨rfl, by simp, by simp, by simp, fun _ => rfl,
                fun h => by simp at h⟩)
        (fun J_lp ⟨p, v, nd⟩ m' ⟨hm', hnd, hv, hp, hv0, hinv⟩ hJ_lp => by
          subst hm'
          dsimp only at hnd hv hp hv0 hinv hJ_lp ⊢
          refine wp_join_group (fun _ mExit => mExit = m' ∧
            (p.toNat < n.toNat → isDigit (bs.getD p.toNat 0).toNat = false)) ?_ ?_
          · intro _ _ mExit ⟨hmE, hstop⟩
            subst hmE
            sym =>
              fsteps
              · tactic => exact fun h => absurd h (by decide)
              · tactic =>
                  have hnd_pos : 0 < nd.toNat :=
                    Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
                  obtain ⟨_, hp_le, _, hfn⟩ := hinv hnd_pos
                  intro _
                  have hv32 : (v.setWidth 32).toNat = v.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                  refine ⟨by omega, hp_le, hstop, fun term β fail k hpn hterm => ?_⟩
                  rw [hfn term fail k, hv32]
                  have hlt_bs : p.toNat < bs.length := by omega
                  have hterm' : (bs[p.toNat]'hlt_bs).toNat = term := by
                    simpa [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hlt_bs] using hterm
                  have hnd_p' : isDigit (bs[p.toNat]'hlt_bs).toNat = false := by
                    simpa [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hlt_bs] using hstop hpn
                  exact pnumGo_stop_term hlt_bs hnd_p' hterm' v.toNat
          · intro K hK
            sym =>
              fsteps
              · tactic => exact fun h => absurd h (by decide)
              · tactic => exact fun h => absurd h (by decide)
              · tactic =>
                  have hlt_pn : p.toNat < n.toNat := by omega
                  have hlt_bs : p.toNat < bs.length := by omega
                  have hge48 : 48 ≤ (bs.getD p.toNat 0).toNat := by
                    have h := ‹BitVec.sle 48#32 (BitVec.setWidth 32 _) = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_lo 48 (by decide) _ h
                  have hle57 : (bs.getD p.toNat 0).toNat ≤ 57 := by
                    have h := ‹BitVec.sle (BitVec.setWidth 32 _) 57#32 = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_hi 57 (by decide) _ h
                  have hget : bs.getD p.toNat 0 = bs[p.toNat]'hlt_bs := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_bs]
                  have hdig_p : isDigit (bs[p.toNat]'hlt_bs).toNat = true :=
                    (isDigit_iff _).mpr ⟨hget ▸ hge48, hget ▸ hle57⟩
                  have hv'_eq := pnum_bv_step v (bs.getD p.toNat 0) hv hge48 hle57
                  have hv'_le :
                      (v * 10#64 + BitVec.signExtend 64
                        (BitVec.setWidth 32 (bs.getD p.toNat 0).toBitVec - 48#32)).toNat ≤
                        0xFFFFFFFF := by
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                    have hc' : ¬ 0xFFFFFFFF <
                        (v * 10#64 + BitVec.signExtend 64
                          (BitVec.setWidth 32 (bs.getD p.toNat 0).toBitVec - 48#32)).toNat := by
                      simpa [BitVec.toNat_add, BitVec.toNat_mul] using hc
                    omega
                  have hp'_eq : (p + 1#64).toNat = p.toNat + 1 := by wnf_omega
                  have hnd'_eq : (nd + 1#32).toNat = nd.toNat + 1 := by wnf_omega
                  have hnd' : (nd + 1#32).toNat ≤ 10 := by
                    have := ‹¬ (10#32 : BitVec 32).toNat < (nd + 1#32).toNat›; wnf_omega
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                  refine hJ_lp
                    (p + 1#64, v * 10#64 + BitVec.signExtend 64
                      (BitVec.setWidth 32 (bs.getD p.toNat 0).toBitVec - 48#32), nd + 1#32)
                    m' (by dsimp only; rw [hnd'_eq]; omega)
                    ⟨rfl, hnd', hv'_le,
                      by dsimp only; rw [hp'_eq, hnd'_eq]; omega,
                      fun h => by dsimp only at h; rw [hnd'_eq] at h; omega,
                      fun _ => ?_⟩
                  dsimp only
                  by_cases hnd0 : nd.toNat = 0
                  · have hp0 : p.toNat = pos.toNat := by omega
                    have hdig_pos : isDigit (bs.getD pos.toNat 0).toNat = true := by
                      simp only [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega : pos.toNat < bs.length),
                        Option.getD_some]
                      simpa [hp0] using hdig_p
                    have hst_v : v.toNat = 0 := by rw [hv0 hnd0]; rfl
                    refine ⟨by omega, by rw [hp'_eq]; omega, hdig_pos, fun term β fail k => ?_⟩
                    rw [pnum_eq_pnumGo (by omega) (by simpa [hp0] using hdig_p), ← hp0,
                      pnumGo_step_digit hlt_bs hdig_p 0, hp'_eq, hv'_eq, hget, hst_v]
                  · obtain ⟨hpos_lt, _, hdig_pos, hfn⟩ := hinv (by omega)
                    refine ⟨hpos_lt, by rw [hp'_eq]; omega, hdig_pos, fun term β fail k => ?_⟩
                    rw [hfn term fail k, pnumGo_step_digit hlt_bs hdig_p v.toNat,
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
