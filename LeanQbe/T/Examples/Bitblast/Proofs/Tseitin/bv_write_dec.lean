/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dec
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_write_dec` (`Proofs.Tseitin.bv_write_dec`)

Proves `bv_write_dec_wp` (`Γ`-parametric `Func.wp` soundness for `bv_write_dec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

/-- WP soundness proof for `bv_write_dec` against `bvWriteDecSpec`. -/
public theorem bv_write_dec_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec) :
    ∀ xs m Q X, bvWriteDecSpec xs m Q X → Func.wp Γ bv_write_dec_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  c0_hstraight
  c0_call hDecLen
  unfold bvDecLenSpec
  dsimp only
  c0_hsteps_nogrp
  · have hv0 : v = 0#32 := by c0_bv_omega [hc]
    subst hv0
    have hbs : natToBytes (0#32 : BitVec 32).toNat = [48] := rfl
    have h48 : Int.toBytes 1 (48#8 : BitVec 8).toInt = [48] := rfl
    rw [hbs] at hfit hm hQ
    sym =>
      fsteps
      framecalc
  · have hv_ne : v ≠ 0#32 := by c0_bv_omega [hc]
    have hv_pos : 0 < v.toNat := by c0_bv_omega [hv_ne]
    clear hc
    let len := (natToBytes v.toNat).length
    have hlen_le : len ≤ 10 := natToBytes_length_le_10 v.isLt
    have hlen_pos : 0 < len := natToBytes_length_pos v.toNat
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
      c0_hsteps
      have hv_of : BitVec.ofNat 32 v.toNat = v := BitVec.eq_of_toNat_eq (by simp)
      have h0 := hJ (v.toNat, []) m ⟨v.isLt, Nat.zero_le _, by simp [Nat.ne_of_gt hv_pos],
        by framecalc⟩
      simpa [hv_of, len] using h0
    · intro J ⟨vc, suf⟩ ml ⟨hvc32, hsuf_le, hinv, hml⟩ ih
      c0_hsteps_nogrp
      · have hpos : 0 < vc := by c0_bv_omega [hc, hvc32]
        clear hc
        simp only [Nat.ne_of_gt hpos, ↓reduceIte] at hinv
        have hk_eq : len - suf.length = (natToBytes vc).length := by
          have := congrArg List.length hinv
          simp only [List.length_append] at this
          omega
        have hk_pos : 1 ≤ len - suf.length := by
          rw [hk_eq]; exact natToBytes_length_pos vc
        have hk64 : len - suf.length ≤ 2 ^ 64 := by omega
        let dig : UInt8 := (48 + vc % 10).toUInt8
        let dv : BitVec 8 := (48 + BitVec.ofNat 32 vc % 10#32).setWidth 8
        have hdv_eq : UInt8.ofBitVec dv = dig := by
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change dv.toNat = dig.toNat
          have h10_32 : (10#32 : BitVec 32).toNat = 10 := rfl
          have h48_32 : (48 : BitVec 32).toNat = 48 := rfl
          have hdv_lt : 48 + vc % 10 < 2 ^ 8 := by omega
          have hdv_32 : 48 + vc % 10 < 2 ^ 32 := by omega
          dsimp only [dv, dig, Nat.toUInt8]
          rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_umod,
            h48_32, h10_32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc32,
            Nat.mod_eq_of_lt hdv_32, Nat.mod_eq_of_lt hdv_lt,
            UInt8.toNat_ofNat', Nat.mod_eq_of_lt hdv_lt]
        have h1_64 : (1 : BitVec 64).toNat = 1 := rfl
        have hptr_sub : p + BitVec.ofNat 64 (len - suf.length) - 1 =
            p + BitVec.ofNat 64 (len - suf.length - 1) := by
          rw [bv64_sub_eq_ofNat]
          · apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : len - suf.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : p.toNat + (len - suf.length) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : len - suf.length - 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : p.toNat + (len - suf.length - 1) < 2 ^ 64)]
            omega
          · rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1_64,
              Nat.mod_eq_of_lt (by omega : len - suf.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : p.toNat + (len - suf.length) < 2 ^ 64)]
            omega
        have hst := store_region_tail_byte hk_pos hk64 dv (by omega) hml
        rw [← hptr_sub] at hst
        refine head_wp_store rfl rfl hst (fun ml' hml' => ?_)
        · rw [hdv_eq] at hml'
          c0_hsteps_nogrp
          have hlen_suf' : (dig :: suf).length = suf.length + 1 := rfl
          have hsuf'_le : (dig :: suf).length ≤ len := by omega
          have hsub_eq : len - (dig :: suf).length = len - suf.length - 1 := by omega
          have hinv' : (if vc / 10 = 0 then dig :: suf = natToBytes v.toNat
              else natToBytes (vc / 10) ++ (dig :: suf) = natToBytes v.toNat) := by
            by_cases h10 : vc < 10
            · have hdiv0 : vc / 10 = 0 := Nat.div_eq_of_lt h10
              rw [natToBytes_lt_10 h10, List.singleton_append] at hinv
              simp only [hdiv0, ↓reduceIte, dig, Nat.mod_eq_of_lt h10]; exact hinv
            · have hge10 : 10 ≤ vc := by omega
              have hdiv0 : vc / 10 ≠ 0 := by omega
              rw [natToBytes_ge_10 hge10, List.append_assoc, List.singleton_append] at hinv
              simp only [hdiv0, ↓reduceIte, dig]; exact hinv
          have heq_v : BitVec.ofNat 32 vc / 10 = BitVec.ofNat 32 (vc / 10) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_udiv]
          rw [hptr_sub, ← hsub_eq] at hml'
          have hstep := ih (vc / 10, dig :: suf) ml' (Nat.div_lt_self hpos (by decide))
            ⟨by omega, hsuf'_le, hinv', hml'⟩
          dsimp only at hstep ⊢
          rw [hptr_sub, ← hsub_eq, heq_v]
          exact hstep
      · have hvc0 : vc = 0 := by c0_bv_omega [hc, hvc32]
        subst hvc0
        simp only [↓reduceIte] at hinv
        subst hinv
        exact hQ ml (by framecalc using hml)

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
