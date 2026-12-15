/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_write_dec` (`Proofs.Tseitin.bv_write_dec`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

open scoped LeanQbe.T.C0Grind

private theorem digit_u8_eq (vc : Nat) (hvc : vc < 2 ^ 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 ((48 : BitVec 32) + BitVec.ofNat 32 vc % (10 : BitVec 32))) =
      (48 + vc % 10).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((48#32 + BitVec.ofNat 32 vc % 10#32).setWidth 8).toNat =
    (48 + vc % 10).toUInt8.toNat
  rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by c0_grind)]
  wnf_omega

private theorem ptr_sub1_eq (p : BitVec 64) (k : Nat) (hk : 1 ≤ k) (hfit : p.toNat + k < 2 ^ 64) :
    p + BitVec.ofNat 64 k - (1 : BitVec 64) = p + BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

/-- WP soundness proof for `bv_write_dec` against `bvWriteDecSpec`. -/
public theorem bv_write_dec_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec) :
    ∀ xs m Q X, bvWriteDecSpec xs m Q X → Func.wp Γ bv_write_dec_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  by_cases hv0 : v = 0#32
  · subst hv0
    have hbs : natToBytes (0#32 : BitVec 32).toNat = [48] := rfl
    have h48 : Int.toBytes 1 (48#8 : BitVec 8).toInt = [48] := rfl
    rw [hbs] at hfit hm hQ
    sym =>
      fsteps
      fcall! hDecLen
      fsteps
      ftactic => rw [← h48]; fperm!
  · have hv_pos : 0 < v.toNat := by c0_grind
    let len := (natToBytes v.toNat).length
    have hlen_le : len ≤ 10 := natToBytes_length_le_10 v.isLt
    sym =>
      fsteps_nogrp
      fcall! hDecLen
      fsteps_nogrp
      ftactic =>
        refine wp_while_state (ts := [i32, i64]) (α := Nat × List UInt8)
          (fun st => (BitVec.ofNat 32 st.1, p + BitVec.ofNat 64 (len - st.2.length), ()))
          (fun st => st.1)
          (fun st ml => st.1 < 2 ^ 32 ∧ st.2.length ≤ len ∧
            (if st.1 = 0 then st.2 = natToBytes v.toNat
             else natToBytes st.1 ++ st.2 = natToBytes v.toNat) ∧
            (region p (len - st.2.length) ⋆
              (bytes (p + BitVec.ofNat 64 (len - st.2.length)) st.2 ⋆ R)) ml)
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              have hv_of : BitVec.ofNat 32 v.toNat = v := BitVec.eq_of_toNat_eq (by simp)
              have h0 := hJ (v.toNat, []) m
                ⟨v.isLt, Nat.zero_le _, by simp [Nat.ne_of_gt hv_pos],
                  by rw [List.length_nil, Nat.sub_zero, bytes_nil]; fperm hm⟩
              simpa [hv_of, len] using h0
        · rintro J ⟨vc, suf⟩ ml ⟨hvc32, hsuf_le, hinv, hml⟩ ih
          dsimp only at hvc32 hsuf_le hinv hml
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpos : 0 < vc := by rw [Nat.mod_eq_of_lt hvc32] at hc; c0_grind
                simp only [Nat.ne_of_gt hpos, ↓reduceIte] at hinv
                have hk_pos : 1 ≤ len - suf.length := by
                  have h1 := congrArg List.length hinv
                  have := natToBytes_length_pos vc
                  rw [List.length_append] at h1; c0_grind
                have hk64 : len - suf.length ≤ 2 ^ 64 := by c0_grind
                have hptr := ptr_sub1_eq p (len - suf.length) hk_pos (by c0_grind)
                rw [← region_merge_eq (a := p) (n1 := len - suf.length - 1) (n2 := 1)
                  (n := len - suf.length) (by c0_grind) hk64, ← hptr] at hml
              fsteps
              ftactic =>
                let dig : UInt8 := (48 + vc % 10).toUInt8
                have hdig : UInt8.ofBitVec
                    (BitVec.setWidth 8 ((48 : BitVec 32) + BitVec.ofNat 32 vc % (10 : BitVec 32))) =
                    dig := digit_u8_eq vc hvc32
                have hsub_eq : len - (dig :: suf).length = len - suf.length - 1 := by
                  change len - (suf.length + 1) = _; c0_grind
                have heq_v : BitVec.ofNat 32 vc / (10 : BitVec 32) = BitVec.ofNat 32 (vc / 10) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_udiv]
                  change vc % 2 ^ 32 / 10 = vc / 10 % 2 ^ 32
                  rw [Nat.mod_eq_of_lt hvc32, Nat.mod_eq_of_lt (by c0_grind)]
                have hinv' : (if vc / 10 = 0 then dig :: suf = natToBytes v.toNat
                    else natToBytes (vc / 10) ++ (dig :: suf) = natToBytes v.toNat) := by
                  by_cases h10 : vc < 10
                  · rw [natToBytes_lt_10 h10, List.singleton_append] at hinv
                    simp only [Nat.div_eq_of_lt h10, ↓reduceIte, dig, Nat.mod_eq_of_lt h10]
                    exact hinv
                  · rw [natToBytes_ge_10 (by c0_grind), List.append_assoc,
                      List.singleton_append] at hinv
                    simp only [show vc / 10 ≠ 0 by c0_grind, ↓reduceIte, dig]; exact hinv
                rw [heq_v, hptr, ← hsub_eq]
                refine ih (vc / 10, dig :: suf) _ (Nat.div_lt_self hpos (by decide))
                  ⟨by c0_grind, by change suf.length + 1 ≤ len; c0_grind, hinv', ?_⟩
                dsimp only; rw [hsub_eq, ← List.singleton_append]
                rw [bytes_append_split _ [dig] suf 1 rfl (by c0_grind), ← hptr]
                rw [show p + BitVec.ofNat 64 (len - suf.length) - 1 + BitVec.ofNat 64 1 =
                  p + BitVec.ofNat 64 (len - suf.length) by
                    rw [hptr, ptr_add_ofNat]; congr 2; c0_grind]
                rw [← hdig, ← int_toBytes1_bv8]
                fperm!
            · ftactic =>
                have hvc0 : vc = 0 := by rw [Nat.mod_eq_of_lt hvc32] at hc; c0_grind
                subst hvc0; simp only [↓reduceIte] at hinv; subst hinv
                rw [Nat.sub_self, region_zero, BitVec.add_zero] at hml
                fperm hml

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
