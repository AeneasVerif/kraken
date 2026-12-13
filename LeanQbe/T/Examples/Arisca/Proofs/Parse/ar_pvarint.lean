/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pvarint
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.CircuitLib.ByteParse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_pvarint` (`Arisca.Proofs.Parse.ar_pvarint`)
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

private theorem pvarGo_step_cont {β : Type} {fail : β} {k : Nat → List Nat → β}
    {bs : List UInt8} {p : Nat} (hp : p < bs.length) (hc : 128 ≤ bs[p].toNat) (acc sh : Nat) :
    pvarGo fail k ((toNatBytes bs).drop p) acc sh =
      pvarGo fail k ((toNatBytes bs).drop (p + 1))
        (Nat.lor acc (Nat.shiftLeft (Nat.land bs[p].toNat 127) sh)) (sh + 7) := by
  rw [drop_toNatBytes_cons hp]
  unfold pvarGo
  simp only [Nat.ble_eq.mpr hc]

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

/-- WP soundness proof for `ar_pvarint` against `arPvarintSpec`. -/
public theorem ar_pvarint_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arPvarintSpec xs m Q X → Func.wp Γ ar_pvarint_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  unfold Func.wp ar_pvarint_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_record_mem (α := BitVec 64 × BitVec 64 × BitVec 32)
        (fun st => (st.1, st.2.1, st.2.2, ()))
        (fun st => 5 - st.2.2.toNat)
        (fun st m' => m' = m ∧ st.2.2.toNat ≤ 5 ∧
          st.1.toNat = pos.toNat + st.2.2.toNat ∧
          (st.2.2.toNat > 0 → st.1.toNat ≤ n.toNat) ∧
          st.2.1.toNat < 2 ^ (7 * st.2.2.toNat) ∧
          ∀ {β : Type} (fail : β) (k : Nat → List Nat → β),
            pvar fail ((toNatBytes bs).drop pos.toNat) k =
              pvarGo fail k ((toNatBytes bs).drop st.1.toNat) st.2.1.toNat (7 * st.2.2.toNat))
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              exact hJ (pos, 0#64, 0#32) m ⟨rfl, by simp, by simp, fun h => by simp at h,
                by simp, fun fail k => rfl⟩)
        (fun J ⟨p, x, i⟩ m' ⟨hm', hi, hp, hp_le, hx, hfn⟩ hJ => by
          subst hm'
          dsimp only at hi hp hp_le hx hfn hJ ⊢
          sym =>
            fsteps
            · tactic => exact fun h => absurd h (by decide)
            · tactic => exact fun h => absurd h (by decide)
            · tactic =>
                have hi5 : i.toNat < 5 := ‹i.toNat < (5#32).toNat›
                have hlt_pn : p.toNat < n.toNat := by omega
                have hlt_bs : p.toNat < bs.length := by omega
                let c8 : BitVec 8 := (bs.getD p.toNat 0).toBitVec
                let x' := x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))
                obtain ⟨hx'_eq, _⟩ := pvar_bv_step x c8 i hi5 hx
                have hget : bs.getD p.toNat 0 = bs[p.toNat]'hlt_bs := by
                  simp [List.getD_eq_getElem?_getD, hlt_bs]
                have hc_lt128 : (bs[p.toNat]'hlt_bs).toNat < 128 := by
                  have h := ‹BitVec.setWidth 32 _ &&& 128#32 = 0#32›
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD, hget] at h
                  exact u8_bv32_and_128_lt _ h
                have hx'_le : x'.toNat ≤ 0xFFFFFFFF := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hsh_eq : ((BitVec.setWidth 64 (7#32 * i)).toNat % 64) =
                      ((7 : BitVec 32).toNat * i.toNat % 2 ^ 32 % 2 ^ 64 % 64) := by wnf_omega
                  rw [show BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 127) = 0x7F#32 from rfl,
                    ← hsh_eq,
                    show BitVec.toNat (4294967295 : BitVec 64) = 0xFFFFFFFF from rfl] at hc
                  dsimp only [x', c8]; omega
                have hp'_eq : (p + 1#64).toNat = p.toNat + 1 := by wnf_omega
                have hv32 : (x'.setWidth 32).toNat = x'.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                intro _
                refine ⟨by rw [show p + 1 = p + 1#64 from rfl, hp'_eq]; omega,
                  by rw [show p + 1 = p + 1#64 from rfl, hp'_eq]; omega,
                  fun {β} fail k => ?_⟩
                change pvar fail ((toNatBytes bs).drop pos.toNat) k =
                  k (x'.setWidth 32).toNat ((toNatBytes bs).drop (p + 1#64).toNat)
                have hc8_toNat : c8.toNat = (bs[p.toNat]'hlt_bs).toNat := by
                  simp [c8, List.getD_eq_getElem?_getD, hlt_bs]
                rw [hfn fail k, pvarGo_step_done hlt_bs hc_lt128 x.toNat (7 * i.toNat),
                  hv32, hx'_eq, hc8_toNat, hp'_eq]
            · tactic =>
                have hi5 : i.toNat < 5 := ‹i.toNat < (5#32).toNat›
                have hlt_pn : p.toNat < n.toNat := by omega
                have hlt_bs : p.toNat < bs.length := by omega
                let c8 : BitVec 8 := (bs.getD p.toNat 0).toBitVec
                let x' := x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))
                obtain ⟨hx'_eq, hx'_lt⟩ := pvar_bv_step x c8 i hi5 hx
                have hget : bs.getD p.toNat 0 = bs[p.toNat]'hlt_bs := by
                  simp [List.getD_eq_getElem?_getD, hlt_bs]
                have hc_ge128 : 128 ≤ (bs[p.toNat]'hlt_bs).toNat := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD, hget] at hc
                  exact u8_bv32_and_128_ge _ hc
                have hp'_eq : (p + 1#64).toNat = p.toNat + 1 := by wnf_omega
                have hi'_eq : (i + 1#32).toNat = i.toNat + 1 := by wnf_omega
                simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                refine hJ (p + 1#64, x', i + 1#32) m' (by dsimp only; rw [hi'_eq]; omega)
                  ⟨rfl, by dsimp only; rw [hi'_eq]; omega,
                    by dsimp only; rw [hp'_eq, hi'_eq]; omega,
                    fun _ => by dsimp only; rw [hp'_eq]; omega,
                    by dsimp only; rw [hi'_eq]; exact hx'_lt,
                    fun fail k => ?_⟩
                dsimp only
                have hc8_toNat : c8.toNat = (bs[p.toNat]'hlt_bs).toNat := by
                  simp [c8, List.getD_eq_getElem?_getD, hlt_bs]
                rw [hfn fail k, pvarGo_step_cont hlt_bs hc_ge128 x.toNat (7 * i.toNat),
                  hx'_eq, hc8_toNat, hp'_eq, hi'_eq, Nat.mul_add, Nat.mul_one]
            · tactic => exact fun h => absurd h (by decide))

end LeanQbe.T.Examples.Arisca.Proofs.Parse
