/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fill_gate_lits
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_fill_gate_lits` (`Cec.Proofs.ConeSat.cec_fill_gate_lits`)

Proves `cec_fill_gate_lits_wp` (`Γ`-parametric `Func.wp` soundness for `cec_fill_gate_lits`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat

/-! ## Pure BitVec / `decodeGate64` / `mapLocalLit` Helpers -/

private theorem bv32_ofNat_oLoc_xor1 {v : BitVec 32} (hv : v.toNat < 0x80000000) :
    (v <<< 1#32) ^^^ 1#32 = BitVec.ofNat 32 (v.toNat * 2 ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (v <<< 1#32).toNat = v.toNat * 2 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
    change (v.toNat <<< (1#32 : BitVec 32).toNat) % 2 ^ 32 = v.toNat * 2
    rw [show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt_xor : v.toNat * 2 ^^^ 1 < 2 ^ 32 :=
    Nat.xor_lt_two_pow (by omega : v.toNat * 2 < 2 ^ 32) (by decide : 1 < 2 ^ 32)
  rw [BitVec.toNat_xor, hsh, show (1#32 : BitVec 32).toNat = 1 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_xor]

private theorem mapLocalLit_eq_bv {n2l : List (BitVec 32)} {l : UInt32}
    (hl : l.toNat / 2 < n2l.length) :
    BitVec.ofNat 32 (mapLocalLit n2l l).toNat =
      ((n2l[l.toNat / 2]'hl <<< 1#32) ||| (l.toBitVec &&& 1#32)) := by
  have hget : n2l[l.toNat / 2]?.getD cecNone32 = n2l[l.toNat / 2]'hl := by
    simp [List.getElem?_eq_getElem hl]
  unfold mapLocalLit
  simp only [hget]
  apply BitVec.eq_of_toNat_eq
  have hor : (((n2l[l.toNat / 2]'hl <<< 1#32) ||| (l.toBitVec &&& 1#32))).toNat < 2 ^ 32 :=
    BitVec.isLt _
  change _ = _
  rw [BitVec.toNat_ofNat]
  rw [show (UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat =
      ((n2l[l.toNat / 2]'hl <<< 1#32) ||| (l.toBitVec &&& 1#32)).toNat from rfl]
  exact Nat.mod_eq_of_lt hor

private theorem list_set_0_1_2_len4 (xs : List (BitVec 32)) (hlen : xs.length = 4)
    (a b c : BitVec 32) :
    (((xs.set 0 a).set 1 b).set 2 c) = [a, b, c, xs[3]?.getD 0#32] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen ⊢

private theorem setWidth32_and_ffff (w : BitVec 64) :
    BitVec.setWidth 32 (w &&& 4294967295#64) = BitVec.setWidth 32 w := by
  have hff : ∀ i < 32, (4294967295#32).getLsbD i = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, hff i hi]

/-! ## `cec_fill_gate_lits_wp` -/

/-- WP soundness proof for `cec_fill_gate_lits` against `cecFillGateLitsSpec`. -/
public theorem cec_fill_gate_lits_wp (Γ : Env) :
    ∀ xs m Q X, cecFillGateLitsSpec xs m Q X → Func.wp Γ cec_fill_gate_lits_body xs m Q X := by
  rintro ⟨aigPtr, n2lPtr, nd, litsPtr, ⟨⟩⟩ m Q X
    ⟨newW, n2l, lits, R, hnd_w, hnd_n, hl0_n, hl1_n, hnd_lt, hl0_lt, hl1_lt, hlits_len, hm, hpost⟩
  dsimp only at *
  have hdec0 : (decodeGate64 (newW[nd.toNat]?.getD 0#64)).1.toBitVec =
      BitVec.truncate 32 (newW[nd.toNat]'hnd_w) := by
    simp [decodeGate64, List.getElem?_eq_getElem hnd_w]
  have hdec1 : (decodeGate64 (newW[nd.toNat]?.getD 0#64)).2.toBitVec =
      BitVec.truncate 32 (newW[nd.toNat]'hnd_w >>> 32#64) := by
    simp [decodeGate64, List.getElem?_eq_getElem hnd_w]
  have hl0_idx : (BitVec.truncate 32 (newW[nd.toNat]'hnd_w) >>> 1#32).toNat < n2l.length := by
    rw [← hdec0]; exact hl0_n
  have hl1_idx :
      (BitVec.truncate 32 (newW[nd.toNat]'hnd_w >>> 32#64) >>> 1#32).toNat < n2l.length := by
    rw [← hdec1]; exact hl1_n
  unfold Func.wp cec_fill_gate_lits_body
  sym =>
    fsteps
    tactic =>
      subst_vars
      have hnd_get : n2l[nd.toNat]?.getD 0#32 = n2l[nd.toNat]'hnd_n := by
        simp [List.getElem?_eq_getElem hnd_n]
      rw [hnd_get] at hnd_lt
      have ho_eq : (n2l[nd.toNat]'hnd_n <<< 1#32) ^^^ 1#32 =
          BitVec.ofNat 32 ((n2l[nd.toNat]?.getD 0#32).toNat * 2 ^^^ 1) := by
        rw [hnd_get]; exact bv32_ofNat_oLoc_xor1 hnd_lt
      have h1 : UInt32.ofBitVec (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64)) =
          UInt32.ofBitVec (BitVec.truncate 32 (newW[nd.toNat]'hnd_w)) := by
        apply UInt32.eq_of_toBitVec_eq; simp [List.getElem?_eq_getElem hnd_w]
      have h2 : UInt32.ofBitVec (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64 >>> 32)) =
          UInt32.ofBitVec (BitVec.truncate 32 (newW[nd.toNat]'hnd_w >>> 32#64)) := by
        apply UInt32.eq_of_toBitVec_eq; simp [List.getElem?_eq_getElem hnd_w]
      have hl0_n' : (UInt32.ofBitVec (BitVec.truncate 32 (newW[nd.toNat]'hnd_w))).toNat / 2 <
          n2l.length := by
        rw [← h1]; exact hl0_n
      have hl1_n' :
          (UInt32.ofBitVec (BitVec.truncate 32 (newW[nd.toNat]'hnd_w >>> 32#64))).toNat / 2 <
            n2l.length := by
        rw [← h2]; exact hl1_n
      have ha_eq := mapLocalLit_eq_bv hl0_n'
      have hb_eq := mapLocalLit_eq_bv hl1_n'
      have hmask : BitVec.setWidth 32 (newW[nd.toNat]'hnd_w &&& 4294967295#64) =
          BitVec.setWidth 32 (newW[nd.toNat]'hnd_w) :=
        setWidth32_and_ffff _
      have hl0_m : (BitVec.setWidth 32 (newW[nd.toNat]'hnd_w &&& 4294967295#64) >>> 1).toNat <
          n2l.length := by
        rw [hmask]; exact hl0_idx
      have hset : (((lits.set (0 / 4) ((n2l[nd.toNat]'hnd_n <<< 1) ^^^ 1#32)).set (4 / 4)
          ((n2l[(BitVec.setWidth 32 (newW[nd.toNat]'hnd_w &&& 4294967295#64) >>> 1).toNat]'hl0_m <<<
              1) |||
            (BitVec.setWidth 32 (newW[nd.toNat]'hnd_w &&& 4294967295#64) &&& 1#32))).set (8 / 4)
          ((n2l[(BitVec.setWidth 32 (newW[nd.toNat]'hnd_w >>> 32) >>> 1).toNat] <<< 1) |||
            (BitVec.setWidth 32 (newW[nd.toNat]'hnd_w >>> 32) &&& 1#32))) =
          [BitVec.ofNat 32 ((n2l[nd.toNat]?.getD 0#32).toNat * 2 ^^^ 1),
            BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec
              (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64)))).toNat,
            BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec
              (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64 >>> 32)))).toNat,
            lits[3]?.getD 0#32] := by
        rw [show (0 / 4 : Nat) = 0 by decide, show (4 / 4 : Nat) = 1 by decide,
          show (8 / 4 : Nat) = 2 by decide, list_set_0_1_2_len4 lits hlits_len]
        refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr
          ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩
        · simpa [BitVec.shiftLeft_eq', show (1 : BitVec 32) = 1#32 from rfl] using ho_eq
        · simp only [setWidth32_and_ffff]; rw [h1, ha_eq]; rfl
        · rw [h2, hb_eq]; rfl
      rw [← hset]
      framecalc

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
