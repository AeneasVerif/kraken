/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadOpRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proofs for `u64` / `i64` Rational Path (`GrindCheckers.Field.Proofs.I64Proofs`)

Proves `frat_u64_gcd_wp`, `frat_i64_add_wp`, `frat_i64_mul_wp`, `frat_i64_pow_wp`,
`frat_i64_eval_expr_wp`, and `frat_eval_i64_wp` with `framecalc.check true` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.C0HeadStep
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

public theorem frat_u64_gcd_wp (Γ : Env) :
    ∀ xs m Q X, fratU64GcdSpec xs m Q X →
      Func.wp Γ frat_u64_gcd.body xs m Q X := by
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, frat_u64_gcd, frat_u64_gcd_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_while_record_pure
        (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p => p.2.toNat)
        (fun p => Nat.gcd p.1.toNat p.2.toNat = Nat.gcd a0.toNat b0.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            ftactic => exact hJ (a0, b0) rfl)
        (fun J st hinv ih => by
          simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hbnz : st.2 ≠ 0#64 := by bv_omega
                have hrem_lt : (st.1.umod st.2).toNat < st.2.toNat := by
                  change (st.1 % st.2).toNat < st.2.toNat
                  rw [BitVec.toNat_umod]
                  exact Nat.mod_lt _ (bv64_toNat_pos_of_ne hbnz)
                have hgcd : Nat.gcd st.2.toNat (st.1.umod st.2).toNat =
                    Nat.gcd a0.toNat b0.toNat := by
                  change Nat.gcd st.2.toNat (st.1 % st.2).toNat = _
                  rw [BitVec.toNat_umod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
                  exact hinv
                exact ih (st.2, st.1.umod st.2) hrem_lt hgcd
            · ftactic =>
                have hb0 : st.2 = 0#64 := by bv_omega
                rw [hb0, BitVec.toNat_zero, Nat.gcd_zero_right] at hinv
                dsimp only [fratU64GcdSpec] at hQ
                rw [← hinv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
                exact hQ)

private theorem u64_gcd_ne_zero_left (a b : BitVec 64) (ha : a ≠ 0#64) :
    BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) ≠ 0#64 := by
  have haPos : 0 < a.toNat := bv64_toNat_pos_of_ne ha
  have hgPos : 0 < Nat.gcd a.toNat b.toNat := Nat.gcd_pos_of_pos_left _ haPos
  have hgLt : Nat.gcd a.toNat b.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ haPos) a.isLt
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt, BitVec.toNat_zero] at this
  omega

private theorem u64_gcd_ne_zero_right (a b : BitVec 64) (hb : b ≠ 0#64) :
    BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) ≠ 0#64 := by
  rw [Nat.gcd_comm]
  exact u64_gcd_ne_zero_left b a hb

private theorem umulw_hi_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hhi : BitVec.ofNat 64 (a * b / 2 ^ 64) = 0#64) :
    a * b < 2 ^ 64 := by
  have hprod : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hq_lt : a * b / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hq0 : a * b / 2 ^ 64 = 0 := by
    have := congrArg BitVec.toNat hhi
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, BitVec.toNat_zero] at this
  exact (Nat.div_eq_zero_iff.mp hq0).resolve_left (by decide)

private theorem umulw_hi_eq_zero {x y : BitVec 64}
    (hhi : BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) = 0#64) :
    x.toNat * y.toNat < 2 ^ 64 ∧ (x * y).toNat = x.toNat * y.toNat := by
  have hlt := umulw_hi_lt x.isLt y.isLt hhi
  exact ⟨hlt, by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]⟩

private theorem udiv_gcd_toNat {a g : BitVec 64} {gd : Nat} (hg : g = BitVec.ofNat 64 gd)
    (hgd : gd ≤ a.toNat) (hgPos : 0 < gd) :
    (a / g).toNat = a.toNat / gd ∧ 0 < (a / g).toNat := by
  have hgLt : gd < 2 ^ 64 := Nat.lt_of_le_of_lt hgd a.isLt
  have hgNat : g.toNat = gd := by rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt]
  have hdiv : (a / g).toNat = a.toNat / gd := by rw [BitVec.toNat_udiv, hgNat]
  exact ⟨hdiv, hdiv ▸ Nat.div_pos hgd hgPos⟩

private theorem u64_gcd_div_slot {rs rn rd : BitVec 64} {q : Rat}
    (hrs : rs = 0#64 ∨ rs = 1#64) (hrn : rn ≠ 0#64) (hrd : rd ≠ 0#64)
    (hq : q = ratOfSigned (rs == 1#64) rn.toNat rd.toNat) :
    let g := BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat)
    I64SlotInv rs (rn / g) (rd / g) q := by
  intro g
  have hrnPos : 0 < rn.toNat := bv64_toNat_pos_of_ne hrn
  have hrdPos : 0 < rd.toNat := bv64_toNat_pos_of_ne hrd
  have hgPos : 0 < Nat.gcd rn.toNat rd.toNat := Nat.gcd_pos_of_pos_left _ hrnPos
  have hgn := udiv_gcd_toNat (a := rn) (g := g) rfl (Nat.gcd_le_left _ hrnPos) hgPos
  have hgd := udiv_gcd_toNat (a := rd) (g := g) rfl (Nat.gcd_le_right _ hrdPos) hgPos
  have hrn'nz : rn / g ≠ 0#64 := bv64_ne_of_toNat_ne (Nat.ne_of_gt hgn.2)
  have hrd'nz : rd / g ≠ 0#64 := bv64_ne_of_toNat_ne (Nat.ne_of_gt hgd.2)
  refine ⟨hrd'nz, hrs.elim (fun h => Or.inl h) (fun h => Or.inr ⟨h, hrn'nz⟩), ?_⟩
  rw [hq, hgn.1, hgd.1]
  exact (ratOfSigned_div_gcd (rs == 1#64) hrdPos hgPos
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm

private theorem i64StackInv_pop2_replace {xs xs' : List (BitVec 64)} {sp : Nat}
    {b a : Rat} {rest : List Rat} {q' : Rat}
    (hsp : 2 ≤ sp) (hinv : I64StackInv xs sp (b :: a :: rest)) (hlen : xs'.length = xs.length)
    (hpres : ∀ j, j < 3 * (sp - 2) → xs'[j]! = xs[j]!)
    (htop : I64SlotInv xs'[3 * (sp - 2)]! xs'[3 * (sp - 2) + 1]! xs'[3 * (sp - 2) + 2]! q') :
    I64StackInv xs' (sp - 1) (q' :: rest) := by
  have hlen0 := hinv.1
  have hrlen := hinv.2.1
  refine ⟨by omega, by simp at hrlen; simp; omega, ?_⟩
  intro i hi
  by_cases heq : i = sp - 2
  · subst heq
    have hidx : sp - 1 - 1 - (sp - 2) = 0 := by omega
    simpa [hidx] using htop
  · have hlt : i < sp - 2 := by omega
    have hj0 : 3 * i < 3 * (sp - 2) := by omega
    have hj1 : 3 * i + 1 < 3 * (sp - 2) := by omega
    have hj2 : 3 * i + 2 < 3 * (sp - 2) := by omega
    rw [hpres _ hj0, hpres _ hj1, hpres _ hj2]
    have h := hinv.2.2 i (by omega)
    have hidx : sp - 1 - 1 - i = (sp - 1 - i) - 1 := by omega
    have hge : 2 ≤ sp - 1 - i := by omega
    have hp : (b :: a :: rest)[sp - 1 - i]! = (q' :: rest)[sp - 1 - 1 - i]! := by
      rw [hidx]
      cases hd : sp - 1 - i with
      | zero => omega
      | succ d =>
        cases d with
        | zero => omega
        | succ d2 => rfl
    rwa [← hp]

private theorem i64_set3_pop2 {xs pk0 pk1 pk2 : List (BitVec 64)} {sp : BitVec 64}
    {b a q' : Rat} {rest : List Rat} {i0 i1 i2 : Nat} {s' n' d' : BitVec 64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hi0 : i0 = 3 * (sp.toNat - 2))
    (hi1 : i1 = 3 * (sp.toNat - 2) + 1)
    (hi2 : i2 = 3 * (sp.toNat - 2) + 2)
    (hpk0 : pk0 = xs.set i0 s')
    (hpk1 : pk1 = pk0.set i1 n')
    (hpk2 : pk2 = pk1.set i2 d')
    (hslot : I64SlotInv s' n' d' q') :
    I64StackInv pk2 (sp.toNat - 1) (q' :: rest) := by
  let idx := 3 * (sp.toNat - 2)
  have hxs' : pk2 = ((xs.set idx s').set (idx + 1) n').set (idx + 2) d' := by
    rw [hpk2, hpk1, hpk0, hi0, hi1, hi2]
  rw [hxs']
  have hlen' : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d').length = xs.length := by
    simp
  refine i64StackInv_pop2_replace hsp2 hinv hlen' ?_ ?_
  · intro j hj
    have hj0 : j ≠ idx := by omega
    have hj1 : j ≠ idx + 1 := by omega
    have hj2 : j ≠ idx + 2 := by omega
    have hjl : j < (((xs.set idx s').set (idx + 1) n').set (idx + 2) d').length := by
      rw [hlen']; omega
    rw [getElem!_pos _ j hjl, getElem!_pos xs j (by omega)]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]
  · have hl0 : idx < (((xs.set idx s').set (idx + 1) n').set (idx + 2) d').length := by
      rw [hlen']; omega
    have hl1 : idx + 1 < (((xs.set idx s').set (idx + 1) n').set (idx + 2) d').length := by
      rw [hlen']; omega
    have hl2 : idx + 2 < (((xs.set idx s').set (idx + 1) n').set (idx + 2) d').length := by
      rw [hlen']; omega
    rw [getElem!_pos _ idx hl0, getElem!_pos _ (idx + 1) hl1, getElem!_pos _ (idx + 2) hl2]
    have hsl0 : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx] = s' := by
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_self (by simp; omega)]
    have hsl1 : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx + 1] = n' := by
      rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)]
    have hsl2 : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx + 2] = d' :=
      List.getElem_set_self (by simp; omega)
    change I64SlotInv (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx]
      (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx + 1]
      (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx + 2] q'
    rwa [hsl0, hsl1, hsl2]

private theorem sign_beq_false {s1 s2 : BitVec 64} (hne : s1 ≠ s2)
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) :
    ((s1 == 1#64) == (s2 == 1#64)) = false := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · rfl
  · exact absurd rfl hne

private theorem frat_i64_add_cross
    {s1 n1 d1 s2 n2 d2 : BitVec 64} {a b : Rat}
    (ha : I64SlotInv s1 n1 d1 a) (hb : I64SlotInv s2 n2 d2 b)
    (hh1 : BitVec.ofNat 64
      (n1.toNat * (d2.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) / 2 ^ 64) = 0#64)
    (hh2 : BitVec.ofNat 64
      (n2.toNat * (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) / 2 ^ 64) = 0#64)
    (hhd : BitVec.ofNat 64
      (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64) * d2.toNat / 2 ^ 64) = 0#64) :
    let g := BitVec.ofNat 64 (Nat.gcd d1.toNat d2.toNat)
    let d1p := d1 / g
    let d2p := d2 / g
    let p1 := n1 * d2p
    let p2 := n2 * d1p
    let rd := d1p * d2
    0 < d1p.toNat ∧ 0 < d2p.toNat ∧ 0 < rd.toNat ∧ rd ≠ 0#64 ∧
    (s1 = 0#64 ∨ s1 = 1#64) ∧ (s2 = 0#64 ∨ s2 = 1#64) ∧
    (n1.toNat * (d2.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) < 2 ^ 64 ∧
     n2.toNat * (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) < 2 ^ 64) ∧
    (s1 = s2 →
      n1.toNat * (d2.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) +
        n2.toNat * (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) < 2 ^ 64 →
      (p1 + p2).toNat = n1.toNat * d2p.toNat + n2.toNat * d1p.toNat ∧
      a + b = ratOfSigned (s1 == 1#64) (p1 + p2).toNat rd.toNat) ∧
    (s1 ≠ s2 →
      n2.toNat * (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) ≤
        n1.toNat * (d2.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) →
      (p1 - p2).toNat = n1.toNat * d2p.toNat - n2.toNat * d1p.toNat ∧
      a + b = if p1 = p2 then 0
        else ratOfSigned (s1 == 1#64) (p1 - p2).toNat rd.toNat) ∧
    (s1 ≠ s2 →
      n1.toNat * (d2.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) <
        n2.toNat * (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) →
      (p2 - p1).toNat = n2.toNat * d1p.toNat - n1.toNat * d2p.toNat ∧
      a + b = ratOfSigned (s2 == 1#64) (p2 - p1).toNat rd.toNat) := by
  intro g d1p d2p p1 p2 rd
  have hd1p : 0 < d1.toNat := bv64_toNat_pos_of_ne ha.1
  have hd2p : 0 < d2.toNat := bv64_toNat_pos_of_ne hb.1
  have hgPos : 0 < Nat.gcd d1.toNat d2.toNat := Nat.gcd_pos_of_pos_left _ hd1p
  have hgLt : Nat.gcd d1.toNat d2.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ hd1p) d1.isLt
  have hgMod : d1.toNat.gcd d2.toNat % 2 ^ 64 = d1.toNat.gcd d2.toNat := Nat.mod_eq_of_lt hgLt
  have hd1p_info := udiv_gcd_toNat (a := d1) (g := g) rfl (Nat.gcd_le_left _ hd1p) hgPos
  have hd2p_info := udiv_gcd_toNat (a := d2) (g := g) rfl (Nat.gcd_le_right _ hd2p) hgPos
  have hh1' : BitVec.ofNat 64 (n1.toNat * d2p.toNat / 2 ^ 64) = 0#64 := by
    rw [hd2p_info.1]; simpa only [hgMod] using hh1
  have hh2' : BitVec.ofNat 64 (n2.toNat * d1p.toNat / 2 ^ 64) = 0#64 := by
    rw [hd1p_info.1]; simpa only [hgMod] using hh2
  have hhd' : BitVec.ofNat 64 (d1p.toNat * d2.toNat / 2 ^ 64) = 0#64 := by
    rw [hd1p_info.1]; simpa only [hgMod] using hhd
  have hp1_info := umulw_hi_eq_zero hh1'
  have hp2_info := umulw_hi_eq_zero hh2'
  have hrd_info := umulw_hi_eq_zero hhd'
  have hp1_lt_sym : n1.toNat * (d2.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) < 2 ^ 64 := by
    rw [hgMod, ← hd2p_info.1]; exact hp1_info.1
  have hp2_lt_sym : n2.toNat * (d1.toNat / (d1.toNat.gcd d2.toNat % 2 ^ 64)) < 2 ^ 64 := by
    rw [hgMod, ← hd1p_info.1]; exact hp2_info.1
  have hrd_pos : 0 < rd.toNat := by rw [hrd_info.2]; exact Nat.mul_pos hd1p_info.2 hd2p
  have hrd_nz : rd ≠ 0#64 := bv64_ne_of_toNat_ne (Nat.ne_of_gt hrd_pos)
  have hs1 : s1 = 0#64 ∨ s1 = 1#64 := ha.2.1.elim Or.inl (fun h => Or.inr h.1)
  have hs2 : s2 = 0#64 ∨ s2 = 1#64 := hb.2.1.elim Or.inl (fun h => Or.inr h.1)
  have hadd := ratOfSigned_add_gcd (isNeg1 := s1 == 1#64) (isNeg2 := s2 == 1#64)
    (n1 := n1.toNat) (n2 := n2.toNat) hd1p hd2p rfl
  dsimp only at hadd
  rw [← ha.2.2, ← hb.2.2] at hadd
  rw [← hd1p_info.1, ← hd2p_info.1, ← hp1_info.2, ← hp2_info.2, ← hrd_info.2] at hadd
  refine ⟨hd1p_info.2, hd2p_info.2, hrd_pos, hrd_nz, hs1, hs2,
    ⟨hp1_lt_sym, hp2_lt_sym⟩, ?_, ?_, ?_⟩
  · intro hs hltSym
    have hlt : p1.toNat + p2.toNat < 2 ^ 64 := by
      rw [hp1_info.2, hp2_info.2, hd2p_info.1, hd1p_info.1, ← hgMod]; exact hltSym
    have hsum : (p1 + p2).toNat = p1.toNat + p2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    refine ⟨by rw [hsum, hp1_info.2, hp2_info.2], ?_⟩
    rw [hsum, hadd, hs, beq_self_eq_true]
    rfl
  · intro hs hleSym
    have hle' : (n2 * d1p).toNat ≤ (n1 * d2p).toNat := by
      change p2.toNat ≤ p1.toNat
      rw [hp1_info.2, hp2_info.2, hd2p_info.1, hd1p_info.1, ← hgMod]; exact hleSym
    have hle : p2 ≤ p1 := BitVec.le_def.mpr hle'
    have hsub : (p1 - p2).toNat = p1.toNat - p2.toNat := BitVec.toNat_sub_of_le hle
    have hbeqF := sign_beq_false hs hs1 hs2
    refine ⟨by rw [hsub, hp1_info.2, hp2_info.2], ?_⟩
    rw [hadd, hbeqF]
    simp only [Bool.false_eq_true, ↓reduceIte, hle']
    by_cases heq : p1 = p2
    · have heqn : (n1 * d2p).toNat = (n2 * d1p).toNat := congrArg BitVec.toNat heq
      simp only [heq, ↓reduceIte, heqn, Nat.sub_self, ratOfSigned_zero_num]
    · have hne : (n1 * d2p).toNat ≠ (n2 * d1p).toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hb : ((n1 * d2p).toNat == (n2 * d1p).toNat) = false := beq_false_of_ne hne
      simp only [heq, hb, Bool.false_eq_true, ↓reduceIte]
      change ratOfSigned (s1 == 1#64) (p1.toNat - p2.toNat) rd.toNat =
        ratOfSigned (s1 == 1#64) (p1 - p2).toNat rd.toNat
      rw [hsub]
  · intro hs hltSym
    have hlt' : p1.toNat < p2.toNat := by
      rw [hp1_info.2, hp2_info.2, hd2p_info.1, hd1p_info.1, ← hgMod]; exact hltSym
    have hlt : p1 < p2 := BitVec.lt_def.mpr hlt'
    have hnle : ¬ (n2 * d1p).toNat ≤ (n1 * d2p).toNat := by
      change ¬ p2.toNat ≤ p1.toNat; omega
    have hsub : (p2 - p1).toNat = p2.toNat - p1.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_of_lt hlt)
    have hbeqF := sign_beq_false hs hs1 hs2
    refine ⟨by rw [hsub, hp1_info.2, hp2_info.2], ?_⟩
    rw [hadd, hbeqF]
    simp only [Bool.false_eq_true, ↓reduceIte, hnle]
    rw [hsub]

private theorem stk_off24_add {sp : BitVec 64} {k off maxLen : Nat}
    (hk : k ≤ sp.toNat) (_ho : off ≤ 2)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61) :
    ((24#64 * (sp - BitVec.ofNat 64 k)).toNat + 8 * off) / 8 =
      3 * (sp.toNat - k) + off := by
  have hk_le : BitVec.ofNat 64 k ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub_of_le hk_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hsub, show (24#64 : BitVec 64).toNat = 24 by rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stk_off24_nat {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61) :
    24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 =
      24 * (sp.toNat - k) := by
  have hk64 : k < 2 ^ 64 := by omega
  have h24 : 24 % 2 ^ 64 = 24 := by omega
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hk64
  have hsum : 2 ^ 64 - k + sp.toNat = (sp.toNat - k) + 2 ^ 64 := by omega
  have hsp_lt : sp.toNat - k < 2 ^ 64 := by omega
  rw [h24, hkMod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsp_lt,
    Nat.mod_eq_of_lt (by omega)]

private theorem xs_bv24_0 {xs : List (BitVec 64)} {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (h : 24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 / 8 < xs.length) :
    xs[24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 / 8]'h =
      xs[3 * (sp.toNat - k)]! := by
  have he : 24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 / 8 =
      3 * (sp.toNat - k) := by
    rw [stk_off24_nat hk hle h61]; omega
  rw [← getElem!_pos xs _ h, he]

private theorem xs_bv24_1 {xs : List (BitVec 64)} {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (h : (24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 + 8) / 8 <
      xs.length) :
    xs[(24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 + 8) / 8]'h =
      xs[3 * (sp.toNat - k) + 1]! := by
  have he : (24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 + 8) / 8 =
      3 * (sp.toNat - k) + 1 := by
    rw [stk_off24_nat hk hle h61]; omega
  rw [← getElem!_pos xs _ h, he]

private theorem xs_bv24_2 {xs : List (BitVec 64)} {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (h : (24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 + 16) / 8 <
      xs.length) :
    xs[(24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 + 16) / 8]'h =
      xs[3 * (sp.toNat - k) + 2]! := by
  have he : (24 % 2 ^ 64 * ((2 ^ 64 - k % 2 ^ 64 + sp.toNat) % 2 ^ 64) % 2 ^ 64 + 16) / 8 =
      3 * (sp.toNat - k) + 2 := by
    rw [stk_off24_nat hk hle h61]; omega
  rw [← getElem!_pos xs _ h, he]

private theorem sym_no_ovf {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : ¬ (2 ^ 64 - y % 2 ^ 64 + BitVec.toNat (18446744073709551615#64)) % 2 ^ 64 < x % 2 ^ 64) :
    x + y < 2 ^ 64 := by
  have hmax : BitVec.toNat (18446744073709551615#64) = 2 ^ 64 - 1 := by decide
  rw [hmax, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  omega

private theorem sym_mod_le {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : y % 2 ^ 64 ≤ x % 2 ^ 64) : y ≤ x := by
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

private theorem sym_mod_lt {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : ¬ y % 2 ^ 64 ≤ x % 2 ^ 64) : x < y := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  omega

private theorem bv_ne_of_sub_ne_zero {x y : BitVec 64} (h : x - y ≠ 0#64) : x ≠ y :=
  fun he => h (by rw [he, BitVec.sub_self])

private theorem bv_eq_of_sub_eq_zero {x y : BitVec 64} (h : x - y = 0#64) : x = y :=
  BitVec.eq_of_toNat_eq (by
    have h0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub, BitVec.toNat_zero] at h0
    omega)

private theorem i64_zero_finish {stkPtr sp : BitVec 64} {xs pk1 pk2 pk3 : List (BitVec 64)}
    {mPost : Mem 64} {b a q' : Rat} {rest : List Rat} {R : Mem 64 → Prop}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop} {maxLen : Nat}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hpk1 : pk1 = xs.set ((24#64 * (sp - 2#64)).toNat / 8) 0#64)
    (hpk2 : pk2 = pk1.set (((24#64 * (sp - 2#64)).toNat + 8) / 8) 0#64)
    (hpk3 : pk3 = pk2.set (((24#64 * (sp - 2#64)).toNat + 16) / 8) 1#64)
    (hmPost : (array64 stkPtr pk3 ⋆ R) mPost)
    (hq0 : q' = 0)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) (q' :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    Q (1#64, ()) mPost := by
  have hi0 := stk_off24_add (sp := sp) (k := 2) (off := 0) hsp2 (by omega) hle h61
  simp only [Nat.mul_zero, Nat.add_zero] at hi0
  have hi1 := stk_off24_add (sp := sp) (k := 2) (off := 1) hsp2 (by omega) hle h61
  have hi2 := stk_off24_add (sp := sp) (k := 2) (off := 2) hsp2 (by omega) hle h61
  have hslot : I64SlotInv 0#64 0#64 1#64 q' := by
    refine ⟨by simp, Or.inl rfl, ?_⟩
    rw [hq0, show (0#64 : BitVec 64).toNat = 0 by rfl, ratOfSigned_zero_num]
  exact hQ 1#64 pk3 mPost (Or.inl rfl)
    (fun _ => i64_set3_pop2 hsp2 hspLen hinv hi0 hi1 hi2 hpk1 hpk2 hpk3 hslot) hmPost

private theorem i64_gcd_finish {stkPtr sp rs rn rd : BitVec 64}
    {xs pk1 pk2 pk3 : List (BitVec 64)}
    {mPost : Mem 64} {b a q' : Rat} {rest : List Rat} {R : Mem 64 → Prop}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop} {maxLen : Nat}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hrs : rs = 0#64 ∨ rs = 1#64) (hrn : rn ≠ 0#64) (hrd : rd ≠ 0#64)
    (hq : q' = ratOfSigned (rs == 1#64) rn.toNat rd.toNat)
    (hpk1 : pk1 = xs.set ((24#64 * (sp - 2#64)).toNat / 8) rs)
    (hpk2 : pk2 = pk1.set (((24#64 * (sp - 2#64)).toNat + 8) / 8)
      (rn / BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat)))
    (hpk3 : pk3 = pk2.set (((24#64 * (sp - 2#64)).toNat + 16) / 8)
      (rd / BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat)))
    (hmPost : (array64 stkPtr pk3 ⋆ R) mPost)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) (q' :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    Q (1#64, ()) mPost := by
  have hi0 := stk_off24_add (sp := sp) (k := 2) (off := 0) hsp2 (by omega) hle h61
  simp only [Nat.mul_zero, Nat.add_zero] at hi0
  have hi1 := stk_off24_add (sp := sp) (k := 2) (off := 1) hsp2 (by omega) hle h61
  have hi2 := stk_off24_add (sp := sp) (k := 2) (off := 2) hsp2 (by omega) hle h61
  have hslot := u64_gcd_div_slot hrs hrn hrd hq
  exact hQ 1#64 pk3 mPost (Or.inl rfl)
    (fun _ => i64_set3_pop2 hsp2 hspLen hinv hi0 hi1 hi2 hpk1 hpk2 hpk3 hslot) hmPost

private theorem xs_stk24_0 {xs : List (BitVec 64)} {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (h : (24#64 * (sp - BitVec.ofNat 64 k)).toNat / 8 < xs.length) :
    xs[(24#64 * (sp - BitVec.ofNat 64 k)).toNat / 8]'h = xs[3 * (sp.toNat - k)]! := by
  have he := stk_off24_add (sp := sp) (k := k) (off := 0) hk (by omega) hle h61
  simp only [Nat.mul_zero, Nat.add_zero] at he
  rw [← getElem!_pos xs _ h, he]

private theorem xs_stk24_1 {xs : List (BitVec 64)} {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (h : ((24#64 * (sp - BitVec.ofNat 64 k)).toNat + 8) / 8 < xs.length) :
    xs[((24#64 * (sp - BitVec.ofNat 64 k)).toNat + 8) / 8]'h =
      xs[3 * (sp.toNat - k) + 1]! := by
  have he := stk_off24_add (sp := sp) (k := k) (off := 1) hk (by omega) hle h61
  rw [← getElem!_pos xs _ h, he]

private theorem xs_stk24_2 {xs : List (BitVec 64)} {sp : BitVec 64} {k maxLen : Nat}
    (hk : k ≤ sp.toNat) (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (h : ((24#64 * (sp - BitVec.ofNat 64 k)).toNat + 16) / 8 < xs.length) :
    xs[((24#64 * (sp - BitVec.ofNat 64 k)).toNat + 16) / 8]'h =
      xs[3 * (sp.toNat - k) + 2]! := by
  have he := stk_off24_add (sp := sp) (k := k) (off := 2) hk (by omega) hle h61
  rw [← getElem!_pos xs _ h, he]

local macro "norm_s0!" hsp2:ident hspLen:ident hxsLen61:ident h:ident : tactic =>
  `(tactic| rw [xs_bv24_0 (k := 2) $hsp2 $hspLen $hxsLen61,
    xs_bv24_0 (k := 1) (by omega) $hspLen $hxsLen61] at $h:ident)

local macro "norm_nd!" hsp2:ident hspLen:ident hxsLen61:ident h:ident : tactic =>
  `(tactic| rw [xs_bv24_1 (k := 2) $hsp2 $hspLen $hxsLen61,
    xs_bv24_1 (k := 1) (by omega) $hspLen $hxsLen61,
    xs_bv24_2 (k := 2) $hsp2 $hspLen $hxsLen61,
    xs_bv24_2 (k := 1) (by omega) $hspLen $hxsLen61] at $h:ident)

local macro "add_cross!" haSlot:ident hbSlot:ident hsp2:ident hspLen:ident hxsLen61:ident
    hh1:ident hh2:ident hhd:ident out:ident : tactic =>
  `(tactic| (
    rw [xs_bv24_1 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_bv24_2 (k := 1) (by omega) $hspLen $hxsLen61,
      xs_bv24_2 (k := 2) $hsp2 $hspLen $hxsLen61] at $hh1:ident
    rw [xs_bv24_1 (k := 1) (by omega) $hspLen $hxsLen61,
      xs_bv24_2 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_bv24_2 (k := 1) (by omega) $hspLen $hxsLen61] at $hh2:ident
    rw [xs_bv24_2 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_bv24_2 (k := 1) (by omega) $hspLen $hxsLen61] at $hhd:ident
    have $out:ident := frat_i64_add_cross $haSlot $hbSlot $hh1 $hh2 $hhd))

local macro "norm_pk23!" hsp2:ident hspLen:ident hxsLen61:ident hpk2:ident hpk3:ident : tactic =>
  `(tactic| (
    rw [xs_stk24_1 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_stk24_1 (k := 1) (by omega) $hspLen $hxsLen61,
      xs_stk24_2 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_stk24_2 (k := 1) (by omega) $hspLen $hxsLen61] at $hpk2:ident $hpk3:ident))

local macro "udiv1_nz!" hsp2:ident hspLen:ident hxsLen61:ident hc:ident : tactic =>
  `(tactic| (
    rw [xs_stk24_1 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_stk24_1 (k := 1) (by omega) $hspLen $hxsLen61,
      xs_stk24_2 (k := 2) $hsp2 $hspLen $hxsLen61,
      xs_stk24_2 (k := 1) (by omega) $hspLen $hxsLen61]
    norm_nd! $hsp2 $hspLen $hxsLen61 $hc
    exact u64_gcd_ne_zero_left _ _ $hc))

private theorem stk_addr24_add {stkPtr sp : BitVec 64} {k off maxLen : Nat}
    (hk1 : 1 ≤ k) (hk : k ≤ sp.toNat) (hoff : off < 3)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61) :
    (stkPtr + 24#64 * (sp - BitVec.ofNat 64 k)) + BitVec.ofNat 64 off * 8#64 =
      stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - k) + off)) := by
  have hk_le : BitVec.ofNat 64 k ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub_of_le hk_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h24 : (24#64 * (sp - BitVec.ofNat 64 k)).toNat = 24 * (sp.toNat - k) := by
    rw [BitVec.toNat_mul, hsub, show (24#64 : BitVec 64).toNat = 24 by rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h8 : (BitVec.ofNat 64 off * 8#64).toNat = 8 * off := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 by rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h24, h8, Nat.mod_eq_of_lt (by omega),
    show 24 * (sp.toNat - k) + 8 * off = 8 * (3 * (sp.toNat - k) + off) by omega,
    Nat.mod_eq_of_lt (by omega)]

private theorem finish_pop2_store3 {stkPtr sp rsVal rnVal rdVal : BitVec 64}
    {xs pk1 pk2 pk3 : List (BitVec 64)} {mPost : Mem 64} {b a q' : Rat} {rest : List Rat}
    {R : Mem 64 → Prop} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hslot : I64SlotInv rsVal rnVal rdVal q')
    (hpk1 : pk1 = xs.set (3 * (sp.toNat - 2)) rsVal)
    (hpk2 : pk2 = pk1.set (3 * (sp.toNat - 2) + 1) rnVal)
    (hpk3 : pk3 = pk2.set (3 * (sp.toNat - 2) + 2) rdVal)
    (hmPost : (array64 stkPtr pk3 ⋆ R) mPost)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) (q' :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    Q (1#64, ()) mPost :=
  hQ 1#64 pk3 mPost (by simp [hpk3, hpk2, hpk1]) (Or.inl rfl)
    (fun _ => i64_set3_pop2 hsp2 hspLen hinv rfl rfl rfl hpk1 hpk2 hpk3 hslot) hmPost

private theorem wp_store3_i64_slot {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stkPtr sp : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLen : Nat} {v0 v1 v2 : Arg Val i64} {a0 : Arg Val i64}
    (ha0 : a0.val = (stkPtr + 24#64 * (sp - 2#64)) + 0#64 * 8#64)
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hk : ∀ (pk1 pk2 pk3 : List (BitVec 64)) (mPost : Mem 64),
      pk1 = xs.set (3 * (sp.toNat - 2)) v0.val →
      pk2 = pk1.set (3 * (sp.toNat - 2) + 1) v1.val →
      pk3 = pk2.set (3 * (sp.toNat - 2) + 2) v2.val →
      (array64 stkPtr pk3 ⋆ R) mPost →
      Q (1#64, ()) mPost) :
    wp Γ Q X
      (Expr.store v0 a0
        (Expr.let_ (op2 (.mul i64) (.imm 1#64) (.imm 8#64)) fun p =>
          Expr.let_ (op2 (.add i64) (.var (stkPtr + 24#64 * (sp - 2#64))) (.var p.fst)) fun p =>
            Expr.store v1 (Arg.var p.fst)
              (Expr.let_ (op2 (.mul i64) (.imm 2#64) (.imm 8#64)) fun p =>
                Expr.let_ (op2 (.add i64) (.var (stkPtr + 24#64 * (sp - 2#64))) (.var p.fst))
                  fun p => Expr.store v2 (Arg.var p.fst) (Expr.ret (.imm 1#64, ())))))
      m := by
  have ha0' : a0.val = stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 2))) := by
    rw [ha0]; simpa [Nat.add_zero] using stk_addr24_add (stkPtr := stkPtr) (sp := sp)
      (k := 2) (off := 0) (by omega) hsp2 (by omega) hle h61
  refine wp_store_array64 ha0' (by omega) hm ?_
  intro m1 hm1
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  have ha1 : (Arg.var (lift2 (fun {n} => (· + ·)) (fun a b => a || b) i64
      (stkPtr + 24#64 * (sp - 2#64)) (lift2 (fun {n} => (· * ·)) (fun a b => a && b) i64
        1#64 8#64, ()).fst, ()).fst).val =
      stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 2) + 1)) :=
    stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
      (by omega) hsp2 (by omega) hle h61
  refine wp_store_array64 ha1 (by simp; omega) hm1 ?_
  intro m2 hm2
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  have ha2 : (Arg.var (lift2 (fun {n} => (· + ·)) (fun a b => a || b) i64
      (stkPtr + 24#64 * (sp - 2#64)) (lift2 (fun {n} => (· * ·)) (fun a b => a && b) i64
        2#64 8#64, ()).fst, ()).fst).val =
      stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 2) + 2)) :=
    stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
      (by omega) hsp2 (by omega) hle h61
  refine wp_store_array64 ha2 (by simp; omega) hm2 ?_
  intro m3 hm3
  rw [wp_ret]
  exact hk _ _ _ m3 rfl rfl rfl hm3

private theorem wp_gcd_store3_i64 {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {stkPtr sp rn rs rd : Val i64} {xs : List (BitVec 64)}
    {b a : Rat} {rest : List Rat} {R : Mem 64 → Prop} {m : Mem 64} {maxLen : Nat}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hrn : rn ≠ 0#64) (hrd : rd ≠ 0#64) (hrs : rs = 0#64 ∨ rs = 1#64)
    (hq : a + b = ratOfSigned (rs == 1#64) rn.toNat rd.toNat)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
        (Arg.var rn, Arg.var rd, ()) fun (p_2 : Tup Val [i64]) =>
        Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun (p_3 : Tup Val [i64]) =>
          Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_3.fst))
            fun (p_4 : Tup Val [i64]) =>
            Expr.store (Arg.var rs) (Arg.var p_4.fst)
              (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p_5 : Tup Val [i64]) =>
                Expr.let_
                  (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_5.fst))
                  fun (p_6 : Tup Val [i64]) =>
                  Expr.let_ (op2 (.udiv 64) (Arg.var rn) (Arg.var p_2.fst))
                    fun (p : Tup Val [i64]) =>
                    Expr.store (Arg.var p.fst) (Arg.var p_6.fst)
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                        fun (p : Tup Val [i64]) =>
                        Expr.let_
                          (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
                          fun (p : Tup Val [i64]) =>
                          Expr.let_ (op2 (.udiv 64) (Arg.var rd) (Arg.var p_2.fst))
                            fun (p_7 : Tup Val [i64]) =>
                            Expr.store (Arg.var p_7.fst) (Arg.var p.fst)
                              (Expr.ret (Arg.imm 1#64, ())))))
      m := by
  refine ⟨fun p m' => m' = m ∧ p.1 = BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat), X,
    hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
  rintro ⟨g, ⟨⟩⟩ m' ⟨rfl, rfl⟩
  have hgnz_n := u64_gcd_ne_zero_left rn rd hrn
  have hgnz_d := u64_gcd_ne_zero_right rn rd hrd
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  have ha0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 0)
    (by omega) hsp2 (by omega) hle h61
  rw [Nat.add_zero] at ha0
  refine wp_store_array64 ha0 (by omega) hm ?_
  intro m1 hm1
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  refine ⟨hgnz_n, ?_⟩
  have ha1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
    (by omega) hsp2 (by omega) hle h61
  refine wp_store_array64 ha1 (by simp; omega) hm1 ?_
  intro m2 hm2
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  refine ⟨hgnz_d, ?_⟩
  have ha2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
    (by omega) hsp2 (by omega) hle h61
  refine wp_store_array64 ha2 (by simp; omega) hm2 ?_
  intro m3 hm3
  rw [wp_ret]
  have hslot := u64_gcd_div_slot hrs hrn hrd hq
  exact finish_pop2_store3 hsp2 hspLen hinv hslot rfl rfl rfl hm3 hQ

private def fratAddPostExpr (stkPtr sp s1 s2 p1 p2 rd : Val i64) : Expr Val Cont [i64] :=
  Expr.group
    (fun (Js : Tup Cont [[i64, i64]]) =>
      Blocks.cons
        (fun (p : Tup Val [i64, i64]) =>
          Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64))
            fun (p_1 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                fun (p : Tup Val [i64]) =>
                Expr.let_
                  (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
                  fun (p : Tup Val [i64]) =>
                  Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
                    (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                      fun (p : Tup Val [i64]) =>
                      Expr.let_
                        (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64)))
                          (Arg.var p.fst))
                        fun (p : Tup Val [i64]) =>
                        Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
                          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                            fun (p : Tup Val [i64]) =>
                            Expr.let_
                              (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64)))
                                (Arg.var p.fst))
                              fun (p : Tup Val [i64]) =>
                              Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p.fst)
                                (Expr.ret (Arg.imm 1#64, ())))))
              (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                (Arg.var p.fst, Arg.var rd, ()) fun (p_2 : Tup Val [i64]) =>
                Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                  fun (p_3 : Tup Val [i64]) =>
                  Expr.let_
                    (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_3.fst))
                    fun (p_4 : Tup Val [i64]) =>
                    Expr.store (Arg.var p.snd.fst) (Arg.var p_4.fst)
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                        fun (p_5 : Tup Val [i64]) =>
                        Expr.let_
                          (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64)))
                            (Arg.var p_5.fst))
                          fun (p_6 : Tup Val [i64]) =>
                          Expr.let_ (op2 (.udiv 64) (Arg.var p.fst) (Arg.var p_2.fst))
                            fun (p : Tup Val [i64]) =>
                            Expr.store (Arg.var p.fst) (Arg.var p_6.fst)
                              (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                                fun (p : Tup Val [i64]) =>
                                Expr.let_
                                  (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64)))
                                    (Arg.var p.fst))
                                  fun (p : Tup Val [i64]) =>
                                  Expr.let_ (op2 (.udiv 64) (Arg.var rd) (Arg.var p_2.fst))
                                    fun (p_7 : Tup Val [i64]) =>
                                    Expr.store (Arg.var p_7.fst) (Arg.var p.fst)
                                      (Expr.ret (Arg.imm 1#64, ()))))))
        Blocks.nil)
    fun (Js : Tup Cont [[i64, i64]]) =>
    Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var s1) (Arg.var s2))
      fun (p : Tup Val [Ty.bool]) =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (op2 (.sub i64) (Arg.imm 18446744073709551615#64) (Arg.var p2))
          fun (p : Tup Val [i64]) =>
          Expr.let_ (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p1) (Arg.var p.fst))
            fun (p : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 2#64, ()))
              (Expr.let_ (op2 (.add i64) (Arg.var p1) (Arg.var p2)) fun (p : Tup Val [i64]) =>
                Expr.jump Js.fst (Arg.var p.fst, Arg.var s1, ())))
        (Expr.group
          (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
            Blocks.cons
              (fun (p : Tup Val [i64, i64]) =>
                Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
              Blocks.nil)
          fun (Js : Tup Cont [[i64, i64]]) =>
          Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var p1) (Arg.var p2))
            fun (p : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ (op2 (.sub i64) (Arg.var p1) (Arg.var p2)) fun (p : Tup Val [i64]) =>
                Expr.jump Js.fst (Arg.var p.fst, Arg.var s1, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var p2) (Arg.var p1)) fun (p : Tup Val [i64]) =>
                Expr.jump Js.fst (Arg.var p.fst, Arg.var s2, ())))

private theorem frat_i64_add_after_gcd_wp {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {stkPtr sp s1 s2 p1 p2 rd : Val i64} {xs : List (BitVec 64)}
    {b a : Rat} {rest : List Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hxsLen61 : xs.length ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) (hrd : rd ≠ 0#64)
    (hsame : s1 = s2 → p1.toNat + p2.toNat < 2 ^ 64 →
      a + b = ratOfSigned (s1 == 1#64) (p1 + p2).toNat rd.toNat)
    (hge : s1 ≠ s2 → p2 ≤ p1 →
      a + b = if p1 = p2 then 0 else ratOfSigned (s1 == 1#64) (p1 - p2).toNat rd.toNat)
    (hlt : s1 ≠ s2 → p1 < p2 →
      a + b = ratOfSigned (s2 == 1#64) (p2 - p1).toNat rd.toNat)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (fratAddPostExpr stkPtr sp s1 s2 p1 p2 rd) m := by
  dsimp only [fratAddPostExpr]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hJoin : ∀ rn rs : BitVec 64,
      (rn = 0#64 → a + b = 0) →
      (rn ≠ 0#64 → (rs = 0#64 ∨ rs = 1#64) ∧
        a + b = ratOfSigned (rs == 1#64) rn.toNat rd.toNat) →
      J (rn, rs, ()) m := by
    intro rn rs hz hnz
    apply hJ (rn, rs, ()) m
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    constructor
    · intro heq
      have hrn0 : rn = 0#64 := by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, decide_eq_true_eq] at heq; exact heq
      have hslot0 : I64SlotInv 0#64 0#64 1#64 (a + b) := by
        refine ⟨by simp, Or.inl rfl, ?_⟩
        rw [hz hrn0, BitVec.toNat_zero, ratOfSigned_zero_num]
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      refine wp_store3_i64_slot (R := R) (maxLen := xs.length)
        (v0 := Arg.imm 0#64) (v1 := Arg.imm 0#64) (v2 := Arg.imm 1#64)
        rfl hsp2 hspLen hspLen hxsLen61 hm ?_
      intro pk1 pk2 pk3 mPost hpk1 hpk2 hpk3 hmPost
      exact finish_pop2_store3 hsp2 hspLen hinv hslot0 hpk1 hpk2 hpk3 hmPost hQ
    · intro hne0
      have hrn0 : rn ≠ 0#64 := by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, decide_eq_false_iff_not] at hne0; exact hne0
      obtain ⟨hrs, hq⟩ := hnz hrn0
      exact wp_gcd_store3_i64 hGcd hsp2 hspLen hspLen hxsLen61 hinv hrn0 hrd hrs hq hm hQ
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  constructor
  · intro hsEqB
    have hsEq : s1 = s2 := by
      simp only [liftCmp, CmpOp.evalBits, Arg.val, decide_eq_true_eq] at hsEqB; exact hsEqB
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    constructor
    · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
    · intro hnoOvfB
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2, BitVec.ult] at hnoOvfB
      have hnoOvf := of_decide_eq_false hnoOvfB
      have hltSum : p1.toNat + p2.toNat < 2 ^ 64 := by
        have hmax : (18446744073709551615#64).toNat = 2 ^ 64 - 1 := rfl
        have hsub : (18446744073709551615#64 - p2).toNat = 2 ^ 64 - 1 - p2.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by have := p2.isLt; omega)), hmax]
        omega
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      exact hJoin (p1 + p2) s1
        (fun hz => by rw [hsame hsEq hltSum, hz, BitVec.toNat_zero, ratOfSigned_zero_num])
        (fun _ => ⟨hs1, hsame hsEq hltSum⟩)
  · intro hsNeB
    have hsNe : s1 ≠ s2 := by
      simp only [liftCmp, CmpOp.evalBits, Arg.val, decide_eq_false_iff_not] at hsNeB; exact hsNeB
    intro ⟨J1, ⟨⟩⟩ ⟨hJ1, _⟩
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    constructor
    · intro hgeB
      have hge' : p2 ≤ p1 := by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, BitVec.ule, decide_eq_true_eq] at hgeB
        exact BitVec.le_def.mpr hgeB
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      apply hJ1 (p1 - p2, s1, ()) m
      exact hJoin (p1 - p2) s1
        (fun hz => by
          have hpEq : p1 = p2 := bv_eq_of_sub_eq_zero hz
          simp [hge hsNe hge', hpEq])
        (fun hnz => ⟨hs1, by
          have hpNe : p1 ≠ p2 := fun h => hnz (by rw [h, BitVec.sub_self])
          simp [hge hsNe hge', hpNe]⟩)
    · intro hltB
      have hlt' : p1 < p2 := by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, BitVec.ule, decide_eq_false_iff_not] at hltB
        exact BitVec.lt_def.mpr (Nat.lt_of_not_le hltB)
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      apply hJ1 (p2 - p1, s2, ()) m
      exact hJoin (p2 - p1) s2
        (fun hz => by
          exfalso
          have hEq : p2 = p1 := bv_eq_of_sub_eq_zero hz
          have := BitVec.lt_def.mp hlt'
          have := congrArg BitVec.toNat hEq
          omega)
        (fun _ => ⟨hs2, hlt hsNe hlt'⟩)

public theorem frat_i64_add_wp (Γ : Env) (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratI64AddSpec xs m Q X →
      Func.wp Γ frat_i64_add.body xs m Q X := by
  rintro ⟨stkPtr, sp, ⟨⟩⟩ m Q X ⟨xs, rstk, b, a, rest, R, hsp2, hrstk, hinv, hm, hQ⟩
  subst hrstk
  have hxsLen61 : xs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  have hspLen : 3 * sp.toNat ≤ xs.length := hinv.1
  have haSlot := i64StackInv_get hinv (idx := sp.toNat - 2) (by omega)
  have hbSlot := i64StackInv_get hinv (idx := sp.toNat - 1) (by omega)
  have hidxA : sp.toNat - 1 - (sp.toNat - 2) = 1 := by omega
  have hidxB : sp.toNat - 1 - (sp.toNat - 1) = 0 := by omega
  rw [hidxA, show (b :: a :: rest)[1]! = a from rfl] at haSlot
  rw [hidxB, show (b :: a :: rest)[0]! = b from rfl] at hbSlot
  dsimp only [Func.wp, frat_i64_add, frat_i64_add_body]
  sym =>
    fsteps_nogrp
    · fcall hGcd
      · fsteps_nogrp
        · ftactic =>
            rw [xs_stk24_2 (k := 2) hsp2 hspLen hxsLen61]
            exact u64_gcd_ne_zero_left _ _ haSlot.1
        · ftactic =>
            rw [xs_stk24_2 (k := 2) hsp2 hspLen hxsLen61,
              xs_stk24_2 (k := 1) (by omega) hspLen hxsLen61]
            exact u64_gcd_ne_zero_right _ _ hbSlot.1
        · ftactic => exact hQ 2#64 xs m rfl (Or.inr rfl) (by intro h; cases h) hm
        · ftactic => exact hQ 2#64 xs m rfl (Or.inr rfl) (by intro h; cases h) hm
        · ftactic => exact hQ 2#64 xs m rfl (Or.inr rfl) (by intro h; cases h) hm
        · ftactic =>
            rename_i hh1 hh2
            add_cross! haSlot hbSlot hsp2 hspLen hxsLen61 hh1 hh2 hc hcross
            have hd1Pos : 0 < xs[3 * (sp.toNat - 2) + 2]!.toNat :=
              bv64_toNat_pos_of_ne haSlot.1
            have hd2Pos : 0 < xs[3 * (sp.toNat - 1) + 2]!.toNat :=
              bv64_toNat_pos_of_ne hbSlot.1
            have hgPos : 0 < xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                xs[3 * (sp.toNat - 1) + 2]!.toNat :=
              Nat.gcd_pos_of_pos_left _ hd1Pos
            have hgLt : xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                xs[3 * (sp.toNat - 1) + 2]!.toNat < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.gcd_le_left _ hd1Pos)
                (xs[3 * (sp.toNat - 2) + 2]!).isLt
            have hgMod : xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                xs[3 * (sp.toNat - 1) + 2]!.toNat % 2 ^ 64 =
                xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                  xs[3 * (sp.toNat - 1) + 2]!.toNat :=
              Nat.mod_eq_of_lt hgLt
            have hd2p := udiv_gcd_toNat (a := xs[3 * (sp.toNat - 1) + 2]!)
              (g := BitVec.ofNat 64 (xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                xs[3 * (sp.toNat - 1) + 2]!.toNat))
              rfl (Nat.gcd_le_right _ hd2Pos) hgPos
            have hd1p := udiv_gcd_toNat (a := xs[3 * (sp.toNat - 2) + 2]!)
              (g := BitVec.ofNat 64 (xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                xs[3 * (sp.toNat - 1) + 2]!.toNat))
              rfl (Nat.gcd_le_left _ hd1Pos) hgPos
            have hh1' : BitVec.ofNat 64 (xs[3 * (sp.toNat - 2) + 1]!.toNat *
                (xs[3 * (sp.toNat - 1) + 2]! / BitVec.ofNat 64
                  (xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                    xs[3 * (sp.toNat - 1) + 2]!.toNat)).toNat / 2 ^ 64) = 0#64 := by
              rw [hd2p.1, ← hgMod]; exact hh1
            have hh2' : BitVec.ofNat 64 (xs[3 * (sp.toNat - 1) + 1]!.toNat *
                (xs[3 * (sp.toNat - 2) + 2]! / BitVec.ofNat 64
                  (xs[3 * (sp.toNat - 2) + 2]!.toNat.gcd
                    xs[3 * (sp.toNat - 1) + 2]!.toNat)).toNat / 2 ^ 64) = 0#64 := by
              rw [hd1p.1, ← hgMod]; exact hh2
            have hp1 := umulw_hi_eq_zero hh1'
            have hp2 := umulw_hi_eq_zero hh2'
            refine frat_i64_add_after_gcd_wp hGcd hsp2 hspLen hxsLen61 hinv
              ?_ ?_ ?_ ?_ ?_ ?_ hm hQ
            · rw [xs_stk24_0 (k := 2) hsp2 hspLen hxsLen61]; exact hcross.2.2.2.2.1
            · rw [xs_stk24_0 (k := 1) (by omega) hspLen hxsLen61]; exact hcross.2.2.2.2.2.1
            · rw [xs_stk24_2 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_2 (k := 1) (by omega) hspLen hxsLen61]
              exact hcross.2.2.2.1
            · intro hs hsum
              simp only [xs_stk24_0 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_0 (k := 1) (by omega) hspLen hxsLen61,
                xs_stk24_1 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_1 (k := 1) (by omega) hspLen hxsLen61,
                xs_stk24_2 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_2 (k := 1) (by omega) hspLen hxsLen61] at hs hsum ⊢
              rw [hp1.2, hp2.2, hd2p.1, hd1p.1, ← hgMod] at hsum
              exact (hcross.2.2.2.2.2.2.2.1 hs hsum).2
            · intro hs hle
              simp only [xs_stk24_0 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_0 (k := 1) (by omega) hspLen hxsLen61,
                xs_stk24_1 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_1 (k := 1) (by omega) hspLen hxsLen61,
                xs_stk24_2 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_2 (k := 1) (by omega) hspLen hxsLen61] at hs hle ⊢
              rw [BitVec.le_def, hp1.2, hp2.2, hd2p.1, hd1p.1, ← hgMod] at hle
              exact (hcross.2.2.2.2.2.2.2.2.1 hs hle).2
            · intro hs hlt
              simp only [xs_stk24_0 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_0 (k := 1) (by omega) hspLen hxsLen61,
                xs_stk24_1 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_1 (k := 1) (by omega) hspLen hxsLen61,
                xs_stk24_2 (k := 2) hsp2 hspLen hxsLen61,
                xs_stk24_2 (k := 1) (by omega) hspLen hxsLen61] at hs hlt ⊢
              rw [BitVec.lt_def, hp1.2, hp2.2, hd2p.1, hd1p.1, ← hgMod] at hlt
              exact (hcross.2.2.2.2.2.2.2.2.2 hs hlt).2


private theorem xor_sign_is_neq {s1 s2 : BitVec 64}
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) :
    (s1 ^^^ s2 = 0#64 ∨ s1 ^^^ s2 = 1#64) ∧
      ((s1 ^^^ s2 == 1#64) = ((s1 == 1#64) != (s2 == 1#64))) := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide

private theorem rat_div_mul_nat (a b c d : Nat) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) =
      (((a * c : Nat) : Rat) / ((b * d : Nat) : Rat)) := by
  have h1 : (a : Rat) / (b : Rat) = Rat.divInt (a : Int) (b : Int) := (Rat.divInt_eq_div a b).symm
  have h2 : (c : Rat) / (d : Rat) = Rat.divInt (c : Int) (d : Int) := (Rat.divInt_eq_div c d).symm
  rw [h1, h2, Rat.divInt_mul_divInt, Rat.divInt_eq_div, ← Int.natCast_mul, ← Int.natCast_mul]
  rfl

private theorem rat_neg_div (a b : Rat) : -a / b = -(a / b) := by
  rw [Rat.div_def, Rat.neg_mul, ← Rat.div_def]

private theorem rat_one_div_one : (1 : Rat) / (1 : Rat) = 1 := by
  rw [Rat.div_def]
  exact Rat.mul_inv_cancel 1 (by decide)

private theorem rat_div_pow (a b k : Nat) :
    ((a : Rat) / (b : Rat)) ^ k = ((a ^ k : Nat) : Rat) / ((b ^ k : Nat) : Rat) := by
  induction k with
  | zero => rw [Rat.pow_zero, Nat.pow_zero, Nat.pow_zero]; exact rat_one_div_one.symm
  | succ k ih => rw [Rat.pow_succ, ih, rat_div_mul_nat, Nat.pow_succ, Nat.pow_succ]

private theorem ratOfSigned_mul_gcd {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 g1 g2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hg1 : g1 = n1.gcd d2) (hg2 : g2 = n2.gcd d1)
    (hn1 : 0 < n1) (hn2 : 0 < n2) :
    ratOfSigned isNeg1 n1 d1 * ratOfSigned isNeg2 n2 d2 =
      ratOfSigned (isNeg1 != isNeg2) ((n1 / g1) * (n2 / g2)) ((d1 / g2) * (d2 / g1)) := by
  have hg1_pos : 0 < g1 := hg1 ▸ Nat.gcd_pos_of_pos_left _ hn1
  have hg2_pos : 0 < g2 := hg2 ▸ Nat.gcd_pos_of_pos_left _ hn2
  have hd1' : 0 < d1 / g2 := Nat.div_pos (hg2 ▸ Nat.gcd_le_right _ hd1) hg2_pos
  have hd2' : 0 < d2 / g1 := Nat.div_pos (hg1 ▸ Nat.gcd_le_right _ hd2) hg1_pos
  have hn1_eq : n1 = (n1 / g1) * g1 := (Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_left _ _)).symm
  have hd2_eq : d2 = (d2 / g1) * g1 := (Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_right _ _)).symm
  have hn2_eq : n2 = (n2 / g2) * g2 := (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_left _ _)).symm
  have hd1_eq : d1 = (d1 / g2) * g2 := (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_right _ _)).symm
  have hd12 : 0 < (d1 / g2) * (d2 / g1) := Nat.mul_pos hd1' hd2'
  have hg12_pos : 0 < g1 * g2 := Nat.mul_pos hg1_pos hg2_pos
  have hn_mul : n1 * n2 = ((n1 / g1) * (n2 / g2)) * (g1 * g2) := by
    calc n1 * n2 = (n1 / g1 * g1) * (n2 / g2 * g2) :=
          congr (congrArg (· * ·) hn1_eq) hn2_eq
      _ = ((n1 / g1) * (n2 / g2)) * (g1 * g2) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc g1 (n2 / g2) g2,
            Nat.mul_comm g1 (n2 / g2), Nat.mul_assoc (n2 / g2) g1 g2, ← Nat.mul_assoc]
  have hd_mul : d1 * d2 = ((d1 / g2) * (d2 / g1)) * (g1 * g2) := by
    calc d1 * d2 = (d1 / g2 * g2) * (d2 / g1 * g1) :=
          congr (congrArg (· * ·) hd1_eq) hd2_eq
      _ = ((d1 / g2) * (d2 / g1)) * (g1 * g2) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc g2 (d2 / g1) g1,
            Nat.mul_comm g2 (d2 / g1), Nat.mul_assoc (d2 / g1) g2 g1, ← Nat.mul_assoc,
            Nat.mul_comm g2 g1]
  have hdvd_n : g1 * g2 ∣ n1 * n2 := ⟨(n1 / g1) * (n2 / g2), by rw [hn_mul, Nat.mul_comm]⟩
  have hdvd_d : g1 * g2 ∣ d1 * d2 := ⟨(d1 / g2) * (d2 / g1), by rw [hd_mul, Nat.mul_comm]⟩
  have hdiv_n : (n1 * n2) / (g1 * g2) = (n1 / g1) * (n2 / g2) := by
    rw [hn_mul]; exact Nat.mul_div_cancel _ hg12_pos
  have hdiv_d : (d1 * d2) / (g1 * g2) = (d1 / g2) * (d2 / g1) := by
    rw [hd_mul]; exact Nat.mul_div_cancel _ hg12_pos
  have hpos : ((n1 : Rat) / d1) * ((n2 : Rat) / d2) =
      ratOfSigned false ((n1 / g1) * (n2 / g2)) ((d1 / g2) * (d2 / g1)) := by
    rw [rat_div_mul_nat]
    have hmul : (((n1 * n2 : Nat) : Rat) / ((d1 * d2 : Nat) : Rat)) =
        ratOfSigned false (n1 * n2) (d1 * d2) := by
      unfold ratOfSigned
      have hd12p : d1 * d2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hd1 hd2)
      simp [hd12p]; rfl
    rw [hmul, ← ratOfSigned_div_gcd false (Nat.mul_pos hd1 hd2) hg12_pos hdvd_n hdvd_d,
      hdiv_n, hdiv_d]
  unfold ratOfSigned at hpos ⊢
  have hd12nz : (d1 / g2) * (d2 / g1) ≠ 0 := Nat.ne_of_gt hd12
  simp only [Nat.ne_of_gt hd1, Nat.ne_of_gt hd2, hd12nz, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
  cases isNeg1 <;> cases isNeg2 <;>
    simp only [Bool.false_eq_true, bne_self_eq_false, Bool.bne_false, Bool.false_bne,
      ↓reduceIte, rat_neg_div, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at *
  · exact hpos
  · exact congrArg Neg.neg hpos
  · exact congrArg Neg.neg hpos
  · exact hpos

private theorem frat_i64_mul_core_wp {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {stkPtr sp p3 s1 n1 d1 s2 n2 d2 : Val i64} {xs : List (BitVec 64)}
    {b a : Rat} {rest : List Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hp3 : p3 = stkPtr + 24#64 * (sp - 2#64))
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hxsLen61 : xs.length ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (ha : I64SlotInv s1 n1 d1 a) (hb : I64SlotInv s2 n2 d2 b)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a * b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun (_Js : Tup Cont [[]]) =>
          Blocks.cons
            (fun (_ : Tup Val []) =>
              Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun (p : Tup Val [i64]) =>
                Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p.fst)) fun (p : Tup Val [i64]) =>
                  Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
                    (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                      fun (p : Tup Val [i64]) =>
                      Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p.fst))
                        fun (p : Tup Val [i64]) =>
                        Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
                          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                            fun (p : Tup Val [i64]) =>
                            Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p.fst))
                              fun (p : Tup Val [i64]) =>
                              Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p.fst)
                                (Expr.ret (Arg.imm 1#64, ())))))
            Blocks.nil)
        fun (Js : Tup Cont [[]]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var n1) (Arg.imm 0#64))
          fun (p : Tup Val [Ty.bool]) =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
            (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var n2) (Arg.imm 0#64))
              fun (p : Tup Val [Ty.bool]) =>
              Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
                (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                  (Arg.var n1, Arg.var d2, ()) fun (p : Tup Val [i64]) =>
                  Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                    (Arg.var n2, Arg.var d1, ()) fun (p_17 : Tup Val [i64]) =>
                    Expr.let_ (op2 (.udiv 64) (Arg.var n1) (Arg.var p.fst))
                      fun (p_18 : Tup Val [i64]) =>
                      Expr.let_ (op2 (.udiv 64) (Arg.var d2) (Arg.var p.fst))
                        fun (p : Tup Val [i64]) =>
                        Expr.let_ (op2 (.udiv 64) (Arg.var n2) (Arg.var p_17.fst))
                          fun (p_19 : Tup Val [i64]) =>
                          Expr.let_ (op2 (.udiv 64) (Arg.var d1) (Arg.var p_17.fst))
                            fun (p_20 : Tup Val [i64]) =>
                            Expr.let_ (op2 (.umulw 64) (Arg.var p_18.fst) (Arg.var p_19.fst))
                              fun (p_21 : Tup Val [i64, i64]) =>
                              Expr.let_
                                (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p_21.snd.fst)
                                  (Arg.imm 0#64))
                                fun (p_22 : Tup Val [Ty.bool]) =>
                                Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm 2#64, ()))
                                  (Expr.let_ (op2 (.umulw 64) (Arg.var p_20.fst) (Arg.var p.fst))
                                    fun (p : Tup Val [i64, i64]) =>
                                    Expr.let_
                                      (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.snd.fst)
                                        (Arg.imm 0#64))
                                      fun (p_23 : Tup Val [Ty.bool]) =>
                                      Expr.jnz (Arg.var p_23.fst) (Expr.ret (Arg.imm 2#64, ()))
                                        (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                                          fun (p_24 : Tup Val [i64]) =>
                                          Expr.let_
                                            (op2 (.add i64) (Arg.var p3) (Arg.var p_24.fst))
                                            fun (p_25 : Tup Val [i64]) =>
                                            Expr.let_ (op2 (.xor i64) (Arg.var s1) (Arg.var s2))
                                              fun (p_26 : Tup Val [i64]) =>
                                              Expr.store (Arg.var p_26.fst) (Arg.var p_25.fst)
                                                (Expr.let_
                                                  (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                                                  fun (p_27 : Tup Val [i64]) =>
                                                  Expr.let_
                                                    (op2 (.add i64) (Arg.var p3)
                                                      (Arg.var p_27.fst))
                                                    fun (p_28 : Tup Val [i64]) =>
                                                    Expr.store (Arg.var p_21.fst) (Arg.var p_28.fst)
                                                      (Expr.let_
                                                        (op2 (.mul i64) (Arg.imm 2#64)
                                                          (Arg.imm 8#64))
                                                        fun (p_29 : Tup Val [i64]) =>
                                                        Expr.let_
                                                          (op2 (.add i64) (Arg.var p3)
                                                            (Arg.var p_29.fst))
                                                          fun (p_30 : Tup Val [i64]) =>
                                                          Expr.store (Arg.var p.fst)
                                                            (Arg.var p_30.fst)
                                                            (Expr.ret (Arg.imm 1#64, ())))))))))
      m := by
  subst hp3
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hZero : a * b = 0 → J () m := by
    intro hz
    apply hJ () m
    have hslot0 : I64SlotInv 0#64 0#64 1#64 (a * b) := by
      refine ⟨by simp, Or.inl rfl, ?_⟩
      rw [hz, BitVec.toNat_zero, ratOfSigned_zero_num]
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    refine wp_store3_i64_slot (R := R) (maxLen := xs.length)
      (v0 := Arg.imm 0#64) (v1 := Arg.imm 0#64) (v2 := Arg.imm 1#64)
      rfl hsp2 hspLen hspLen hxsLen61 hm ?_
    intro pk1 pk2 pk3 mPost hpk1 hpk2 hpk3 hmPost
    exact finish_pop2_store3 hsp2 hspLen hinv hslot0 hpk1 hpk2 hpk3 hmPost hQ
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  constructor
  · intro hn1zB
    have hn1z : n1 = 0#64 := by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hn1zB; exact of_decide_eq_true hn1zB
    apply hZero
    have ha0 : a = 0 := by rw [ha.2.2, hn1z, BitVec.toNat_zero, ratOfSigned_zero_num]
    rw [ha0, Rat.zero_mul]
  · intro hn1nzB
    have hn1nz : n1 ≠ 0#64 := by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hn1nzB
      exact of_decide_eq_false hn1nzB
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    constructor
    · intro hn2zB
      have hn2z : n2 = 0#64 := by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hn2zB; exact of_decide_eq_true hn2zB
      apply hZero
      have hb0 : b = 0 := by rw [hb.2.2, hn2z, BitVec.toNat_zero, ratOfSigned_zero_num]
      rw [hb0, Rat.mul_zero]
    · intro hn2nzB
      have hn2nz : n2 ≠ 0#64 := by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hn2nzB
        exact of_decide_eq_false hn2nzB
      refine ⟨fun p m1 => m = m1 ∧ p.1 = BitVec.ofNat 64 (Nat.gcd n1.toNat d2.toNat), X,
        hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨g1, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      refine ⟨fun p m2 => m = m2 ∧ p.1 = BitVec.ofNat 64 (Nat.gcd n2.toNat d1.toNat), X,
        hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨g2, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      have hg1_nz := u64_gcd_ne_zero_left n1 d2 hn1nz
      have hg2_nz := u64_gcd_ne_zero_left n2 d1 hn2nz
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]; refine ⟨hg1_nz, ?_⟩
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]; refine ⟨hg1_nz, ?_⟩
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]; refine ⟨hg2_nz, ?_⟩
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]; refine ⟨hg2_nz, ?_⟩
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      constructor
      · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
      · intro hhi1B
        have hhi1 : BitVec.ofNat 64
            ((n1 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat)).toNat *
              (n2 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat)).toNat / 2 ^ 64) = 0#64 := by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hhi1B
          exact Classical.not_not.mp (of_decide_eq_false hhi1B)
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        constructor
        · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
        · intro hhi2B
          have hhi2 : BitVec.ofNat 64
              ((d1 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat)).toNat *
                (d2 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat)).toNat / 2 ^ 64) = 0#64 := by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hhi2B
            exact Classical.not_not.mp (of_decide_eq_false hhi2B)
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          have ha0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 0)
            (by omega) hsp2 (by omega) hspLen hxsLen61
          rw [Nat.add_zero] at ha0
          refine wp_store_array64 ha0 (by omega) hm ?_
          intro m1 hm1
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          have ha1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
            (by omega) hsp2 (by omega) hspLen hxsLen61
          refine wp_store_array64 ha1 (by simp; omega) hm1 ?_
          intro m2 hm2
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          have ha2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
            (by omega) hsp2 (by omega) hspLen hxsLen61
          refine wp_store_array64 ha2 (by simp; omega) hm2 ?_
          intro m3 hm3
          rw [wp_ret]
          have hn1Pos := bv64_toNat_pos_of_ne hn1nz
          have hn2Pos := bv64_toNat_pos_of_ne hn2nz
          have hd1Pos := bv64_toNat_pos_of_ne ha.1
          have hd2Pos := bv64_toNat_pos_of_ne hb.1
          have hg1Pos : 0 < Nat.gcd n1.toNat d2.toNat := Nat.gcd_pos_of_pos_left _ hn1Pos
          have hg2Pos : 0 < Nat.gcd n2.toNat d1.toNat := Nat.gcd_pos_of_pos_left _ hn2Pos
          have hn1p := udiv_gcd_toNat (a := n1) (g := BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))
            rfl (Nat.gcd_le_left _ hn1Pos) hg1Pos
          have hd2p := udiv_gcd_toNat (a := d2) (g := BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))
            rfl (Nat.gcd_le_right _ hd2Pos) hg1Pos
          have hn2p := udiv_gcd_toNat (a := n2) (g := BitVec.ofNat 64 (n2.toNat.gcd d1.toNat))
            rfl (Nat.gcd_le_left _ hn2Pos) hg2Pos
          have hd1p := udiv_gcd_toNat (a := d1) (g := BitVec.ofNat 64 (n2.toNat.gcd d1.toNat))
            rfl (Nat.gcd_le_right _ hd1Pos) hg2Pos
          have hpn := umulw_hi_eq_zero hhi1
          have hpd := umulw_hi_eq_zero hhi2
          have hs1_01 : s1 = 0#64 ∨ s1 = 1#64 := ha.2.1.elim Or.inl (fun h => Or.inr h.1)
          have hs2_01 : s2 = 0#64 ∨ s2 = 1#64 := hb.2.1.elim Or.inl (fun h => Or.inr h.1)
          have hxs := xor_sign_is_neq hs1_01 hs2_01
          have hpn_pos : 0 < (n1 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat) *
              (n2 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat))).toNat := by
            rw [hpn.2]; exact Nat.mul_pos hn1p.2 hn2p.2
          have hpd_pos : 0 < (d1 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat) *
              (d2 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))).toNat := by
            rw [hpd.2]; exact Nat.mul_pos hd1p.2 hd2p.2
          have hpn_nz := bv64_ne_of_toNat_ne (Nat.ne_of_gt hpn_pos)
          have hpd_nz := bv64_ne_of_toNat_ne (Nat.ne_of_gt hpd_pos)
          have hslot : I64SlotInv (s1 ^^^ s2)
              (n1 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat) *
                (n2 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat)))
              (d1 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat) *
                (d2 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))) (a * b) := by
            refine ⟨hpd_nz, hxs.1.elim Or.inl (fun h => Or.inr ⟨h, hpn_nz⟩), ?_⟩
            rw [ha.2.2, hb.2.2, ratOfSigned_mul_gcd hd1Pos hd2Pos rfl rfl hn1Pos hn2Pos,
              ← hn1p.1, ← hn2p.1, ← hd1p.1, ← hd2p.1, ← hpn.2, ← hpd.2, hxs.2]
          exact finish_pop2_store3 hsp2 hspLen hinv hslot rfl rfl rfl hm3 hQ

public theorem frat_i64_mul_wp (Γ : Env) (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratI64MulSpec xs m Q X →
      Func.wp Γ frat_i64_mul.body xs m Q X := by
  rintro ⟨stkPtr, sp, ⟨⟩⟩ m Q X ⟨xs, rstk, b, a, rest, R, hsp2, hrstk, hinv, hm, hQ⟩
  subst hrstk
  have hxsLen61 : xs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  have hspLen : 3 * sp.toNat ≤ xs.length := hinv.1
  have haSlot := i64StackInv_get hinv (idx := sp.toNat - 2) (by omega)
  have hbSlot := i64StackInv_get hinv (idx := sp.toNat - 1) (by omega)
  have hidxA : sp.toNat - 1 - (sp.toNat - 2) = 1 := by omega
  have hidxB : sp.toNat - 1 - (sp.toNat - 1) = 0 := by omega
  rw [hidxA, show (b :: a :: rest)[1]! = a from rfl] at haSlot
  rw [hidxB, show (b :: a :: rest)[0]! = b from rfl] at hbSlot
  dsimp only [Func.wp, frat_i64_mul, frat_i64_mul_body]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  have ha0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 0)
    (by omega) hsp2 (by omega) hspLen hxsLen61
  have ha1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
    (by omega) hsp2 (by omega) hspLen hxsLen61
  have ha2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
    (by omega) hsp2 (by omega) hspLen hxsLen61
  have hb0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 1) (off := 0)
    (by omega) (by omega) (by omega) hspLen hxsLen61
  have hb1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 1) (off := 1)
    (by omega) (by omega) (by omega) hspLen hxsLen61
  have hb2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 1) (off := 2)
    (by omega) (by omega) (by omega) hspLen hxsLen61
  rw [Nat.add_zero] at ha0 hb0
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  refine wp_load_array64 ha0 (by omega) hm ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  refine wp_load_array64 ha1 (by omega) hm ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  refine wp_load_array64 ha2 (by omega) hm ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  refine wp_load_array64 hb0 (by omega) hm ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  refine wp_load_array64 hb1 (by omega) hm ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  refine wp_load_array64 hb2 (by omega) hm ?_
  rw [getElem!_pos xs _ (by omega), getElem!_pos xs _ (by omega),
    getElem!_pos xs _ (by omega)] at haSlot
  rw [getElem!_pos xs _ (by omega), getElem!_pos xs _ (by omega),
    getElem!_pos xs _ (by omega)] at hbSlot
  exact frat_i64_mul_core_wp hGcd rfl hsp2 hspLen hxsLen61 hinv haSlot hbSlot hm hQ


private theorem wp_store3_slot0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {slotPtr : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {v0 v1 v2 : Arg Val i64}
    (hlen3 : 3 ≤ xs.length) (hm : (array64 slotPtr xs ⋆ R) m)
    (hk : ∀ m3, (array64 slotPtr (((xs.set 0 v0.val).set 1 v1.val).set 2 v2.val) ⋆ R) m3 →
      Q (1#64, ()) m3) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun (p : Tup Val [i64]) =>
        Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p.fst)) fun (p : Tup Val [i64]) =>
          Expr.store v0 (Arg.var p.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p : Tup Val [i64]) =>
              Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p.fst))
                fun (p : Tup Val [i64]) =>
                Expr.store v1 (Arg.var p.fst)
                  (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                    fun (p : Tup Val [i64]) =>
                    Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p.fst))
                      fun (p : Tup Val [i64]) =>
                      Expr.store v2 (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ())))))
      m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  refine wp_store_array64 (i := 0) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
  intro m1 hm1
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  refine wp_store_array64 (i := 1) (by dsimp only [lift2, Arg.val]; simp) (by simp; omega) hm1 ?_
  intro m2 hm2
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  refine wp_store_array64 (i := 2) (by dsimp only [lift2, Arg.val]; simp) (by simp; omega) hm2 ?_
  intro m3 hm3
  rw [wp_ret]
  exact hk m3 hm3

private theorem set3_slot0_inv {xs : List (BitVec 64)} {v0 v1 v2 : BitVec 64} {q : Rat}
    (hlen3 : 3 ≤ xs.length) (hslot : I64SlotInv v0 v1 v2 q) :
    let xs' := ((xs.set 0 v0).set 1 v1).set 2 v2
    xs'.length = xs.length ∧ I64SlotInv xs'[0]! xs'[1]! xs'[2]! q := by
  have hlen1 : (xs.set 0 v0).length = xs.length := List.length_set
  have hlen2 : ((xs.set 0 v0).set 1 v1).length = xs.length := by rw [List.length_set, hlen1]
  have hlen3' : (((xs.set 0 v0).set 1 v1).set 2 v2).length = xs.length := by
    rw [List.length_set, hlen2]
  refine ⟨hlen3', ?_⟩
  have h0 : (((xs.set 0 v0).set 1 v1).set 2 v2)[0]! = v0 := by
    rw [getElem!_pos _ 0 (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_self (by omega)]
  have h1 : (((xs.set 0 v0).set 1 v1).set 2 v2)[1]! = v1 := by
    rw [getElem!_pos _ 1 (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_self (by omega)]
  have h2 : (((xs.set 0 v0).set 1 v1).set 2 v2)[2]! = v2 := by
    rw [getElem!_pos _ 2 (by omega), List.getElem_set_self (by omega)]
  rwa [h0, h1, h2]

private theorem rat_pow_sq_pow (q : Rat) (k : Nat) : (q * q) ^ k = q ^ (2 * k) := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Rat.pow_succ, Rat.pow_succ, ← Rat.mul_assoc]

private theorem pow_step_odd_rat {rn rd bn bd : Nat} {k : Nat} :
    (((rn * bn : Nat) : Rat) / ((rd * bd : Nat) : Rat)) *
      ((((bn * bn : Nat) : Rat) / ((bd * bd : Nat) : Rat)) ^ k) =
      ((rn : Rat) / rd) * ((bn : Rat) / bd) ^ (2 * k + 1) := by
  rw [← rat_div_mul_nat rn rd bn bd, ← rat_div_mul_nat bn bd bn bd, rat_pow_sq_pow,
    Rat.mul_assoc, Rat.mul_comm ((bn : Rat) / bd) _, ← Rat.pow_succ]

private theorem pow_step_even_rat {rn rd bn bd : Nat} {k : Nat} :
    ((rn : Rat) / rd) * ((((bn * bn : Nat) : Rat) / ((bd * bd : Nat) : Rat)) ^ k) =
      ((rn : Rat) / rd) * ((bn : Rat) / bd) ^ (2 * k) := by
  rw [← rat_div_mul_nat bn bd bn bd, rat_pow_sq_pow]

private theorem frat_i64_pow_core_wp {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {slotPtr exp s0 n0 d0 : Val i64} {xs : List (BitVec 64)}
    {a : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen3 : 3 ≤ xs.length) (hexp_nz : exp ≠ 0#64) (hn0nz : n0 ≠ 0#64)
    (ha : I64SlotInv s0 n0 d0 a) (hm : (array64 slotPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length → rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64SlotInv xs'[0]! xs'[1]! xs'[2]! (a ^ BitVec.toNat exp)) →
      (array64 slotPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun (_Js : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun (p_9 : Tup Val [i64]) =>
              Expr.group
                (fun (Js : Tup Cont [[i64, i64, i64, i64, i64]]) =>
                  Blocks.cons
                    (fun (p_10 : Tup Val [i64, i64, i64, i64, i64]) =>
                      Expr.let_ (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_10.fst) (Arg.imm 0#64))
                        fun (p_11 : Tup Val [Ty.bool]) =>
                        Expr.jnz (Arg.var p_11.fst)
                          (Expr.group
                            (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
                              Blocks.cons
                                (fun (p : Tup Val [i64, i64]) =>
                                  Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 1#32))
                                    fun (p_12 : Tup Val [i64]) =>
                                    Expr.let_
                                      (op2 (.lshr i64) (Arg.var p_10.fst) (Arg.var p_12.fst))
                                      fun (p_13 : Tup Val [i64]) =>
                                      Expr.group
                                        (fun (_Js_2 : Tup Cont [[i64, i64]]) =>
                                          Blocks.cons
                                            (fun (p_14 : Tup Val [i64, i64]) =>
                                              Expr.jump Js.fst
                                                (Arg.var p_13.fst, Arg.var p_14.fst,
                                                  Arg.var p_14.snd.fst, Arg.var p.fst,
                                                  Arg.var p.snd.fst, ()))
                                            Blocks.nil)
                                        fun (Js : Tup Cont [[i64, i64]]) =>
                                        Expr.let_
                                          (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_13.fst)
                                            (Arg.imm 0#64))
                                          fun (p : Tup Val [Ty.bool]) =>
                                          Expr.jnz (Arg.var p.fst)
                                            (Expr.let_
                                              (op2 (.umulw 64) (Arg.var p_10.snd.fst)
                                                (Arg.var p_10.snd.fst))
                                              fun (p : Tup Val [i64, i64]) =>
                                              Expr.let_
                                                (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.snd.fst)
                                                  (Arg.imm 0#64))
                                                fun (p_14 : Tup Val [Ty.bool]) =>
                                                Expr.jnz (Arg.var p_14.fst)
                                                  (Expr.ret (Arg.imm 2#64, ()))
                                                  (Expr.let_
                                                    (op2 (.umulw 64) (Arg.var p_10.snd.snd.fst)
                                                      (Arg.var p_10.snd.snd.fst))
                                                    fun (p_15 : Tup Val [i64, i64]) =>
                                                    Expr.let_
                                                      (op2 (.cmp CmpOp.ne i64 Ty.bool)
                                                        (Arg.var p_15.snd.fst) (Arg.imm 0#64))
                                                      fun (p_16 : Tup Val [Ty.bool]) =>
                                                      Expr.jnz (Arg.var p_16.fst)
                                                        (Expr.ret (Arg.imm 2#64, ()))
                                                        (Expr.jump Js.fst
                                                          (Arg.var p.fst, Arg.var p_15.fst, ()))))
                                            (Expr.jump Js.fst
                                              (Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
                                                ())))
                                Blocks.nil)
                            fun (Js : Tup Cont [[i64, i64]]) =>
                            Expr.let_ (op2 (.and i64) (Arg.var p_10.fst) (Arg.imm 1#64))
                              fun (p : Tup Val [i64]) =>
                              Expr.let_
                                (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64))
                                fun (p : Tup Val [Ty.bool]) =>
                                Expr.jnz (Arg.var p.fst)
                                  (Expr.let_
                                    (op2 (.umulw 64) (Arg.var p_10.snd.snd.snd.fst)
                                      (Arg.var p_10.snd.fst))
                                    fun (p : Tup Val [i64, i64]) =>
                                    Expr.let_
                                      (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.snd.fst)
                                        (Arg.imm 0#64))
                                      fun (p_12 : Tup Val [Ty.bool]) =>
                                      Expr.jnz (Arg.var p_12.fst) (Expr.ret (Arg.imm 2#64, ()))
                                        (Expr.let_
                                          (op2 (.umulw 64) (Arg.var p_10.snd.snd.snd.snd.fst)
                                            (Arg.var p_10.snd.snd.fst))
                                          fun (p_13 : Tup Val [i64, i64]) =>
                                          Expr.let_
                                            (op2 (.cmp CmpOp.ne i64 Ty.bool)
                                              (Arg.var p_13.snd.fst) (Arg.imm 0#64))
                                            fun (p_14 : Tup Val [Ty.bool]) =>
                                            Expr.jnz (Arg.var p_14.fst)
                                              (Expr.ret (Arg.imm 2#64, ()))
                                              (Expr.jump Js.fst
                                                (Arg.var p.fst, Arg.var p_13.fst, ()))))
                                  (Expr.jump Js.fst
                                    (Arg.var p_10.snd.snd.snd.fst,
                                      Arg.var p_10.snd.snd.snd.snd.fst, ())))
                          (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                            (Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst, ())
                            fun (p_12 : Tup Val [i64]) =>
                            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                              fun (p_13 : Tup Val [i64]) =>
                              Expr.let_
                                (op2 (.add i64) (Arg.var slotPtr) (Arg.var p_13.fst))
                                fun (p_14 : Tup Val [i64]) =>
                                Expr.store (Arg.var p_9.fst) (Arg.var p_14.fst)
                                  (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                                    fun (p_15 : Tup Val [i64]) =>
                                    Expr.let_
                                      (op2 (.add i64) (Arg.var slotPtr) (Arg.var p_15.fst))
                                      fun (p_16 : Tup Val [i64]) =>
                                      Expr.let_
                                        (op2 (.udiv 64) (Arg.var p_10.snd.snd.snd.fst)
                                          (Arg.var p_12.fst))
                                        fun (p_17 : Tup Val [i64]) =>
                                        Expr.store (Arg.var p_17.fst) (Arg.var p_16.fst)
                                          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                                            fun (p_18 : Tup Val [i64]) =>
                                            Expr.let_
                                              (op2 (.add i64) (Arg.var slotPtr)
                                                (Arg.var p_18.fst))
                                              fun (p : Tup Val [i64]) =>
                                              Expr.let_
                                                (op2 (.udiv 64) (Arg.var p_10.snd.snd.snd.snd.fst)
                                                  (Arg.var p_12.fst))
                                                fun (p_19 : Tup Val [i64]) =>
                                                Expr.store (Arg.var p_19.fst) (Arg.var p.fst)
                                                  (Expr.ret (Arg.imm 1#64, ()))))))
                    Blocks.nil)
                fun (Js : Tup Cont [[i64, i64, i64, i64, i64]]) =>
                Expr.jump Js.fst
                  (Arg.var exp, Arg.var n0, Arg.var d0, Arg.imm 1#64, Arg.imm 1#64, ()))
            Blocks.nil)
        fun (Js : Tup Cont [[i64]]) =>
        Expr.let_ (op2 (.and i64) (Arg.var exp) (Arg.imm 1#64)) fun (p : Tup Val [i64]) =>
          Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64))
            fun (p : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var s0, ()))
              (Expr.jump Js.fst (Arg.imm 0#64, ())))
      m := by
  intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
  have hSignOk : ∀ rs : BitVec 64, (rs = 0#64 ∨ rs = 1#64) →
      ((rs == 1#64) = ((s0 == 1#64) && decide (exp.toNat % 2 = 1))) → Jsign (rs, ()) m := by
    intro rs hrs hrsBool
    apply hJsign (rs, ()) m
    refine wp_while_record_pure
      (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 =>
        (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
      (fun st => st.1.toNat)
      (fun st =>
        st.2.1 ≠ 0#64 ∧ st.2.2.1 ≠ 0#64 ∧ st.2.2.2.1 ≠ 0#64 ∧ st.2.2.2.2 ≠ 0#64 ∧
        ((st.2.2.2.1.toNat : Rat) / st.2.2.2.2.toNat) *
          ((st.2.1.toNat : Rat) / st.2.2.1.toNat) ^ st.1.toNat =
          ((n0.toNat : Rat) / d0.toNat) ^ exp.toNat)
      ?_ ?_
    · intro J hJ
      exact hJ (exp, n0, d0, 1#64, 1#64)
        ⟨hn0nz, ha.1, show (1#64 : BitVec 64) ≠ 0#64 from by decide,
          show (1#64 : BitVec 64) ≠ 0#64 from by decide, by
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl, show ((1 : Nat) : Rat) = 1 from rfl,
            rat_one_div_one, Rat.one_mul]⟩
    · intro J ⟨e, bn, bd, rn, rd⟩ ⟨hbn, hbd, hrn, hrd, hpowEq⟩ ih
      simp only [Blocks.get]
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      constructor
      · intro hePosB
        have hePos : 0 < e.toNat := by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, BitVec.ult] at hePosB
          exact of_decide_eq_true hePosB
        intro ⟨J1, ⟨⟩⟩ ⟨hJ1, _⟩
        have hJ1Ok : ∀ rn' rd' : BitVec 64, rn' ≠ 0#64 → rd' ≠ 0#64 →
            ((rn'.toNat : Rat) / rd'.toNat) *
              ((bn.toNat : Rat) / bd.toNat) ^ (2 * (e.toNat / 2)) =
              ((n0.toNat : Rat) / d0.toNat) ^ exp.toNat →
            J1 (rn', rd', ()) m := by
          intro rn' rd' hrn' hrd' hpow'
          apply hJ1 (rn', rd', ()) m
          rw [wp_let_op1]; dsimp only [OpCode.wp, Arg.val]
          refine ⟨by omega, ?_⟩
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          dsimp only [Ty.hasFloat, i64, lift2]
          have hsh : e >>> ((BitVec.signExtend 64 1#32).toNat % 64) = e >>> 1 := rfl
          have he'Lt : (e >>> 1).toNat < e.toNat := by bv_omega
          have he'Eq : (e >>> 1).toNat = e.toNat / 2 := by bv_omega
          rw [hsh]
          intro ⟨J2, ⟨⟩⟩ ⟨hJ2, _⟩
          have hJ2Ok : ∀ bn' bd' : BitVec 64, bn' ≠ 0#64 → bd' ≠ 0#64 →
              ((rn'.toNat : Rat) / rd'.toNat) * ((bn'.toNat : Rat) / bd'.toNat) ^ (e >>> 1).toNat =
                ((n0.toNat : Rat) / d0.toNat) ^ exp.toNat →
              J2 (bn', bd', ()) m := by
            intro bn' bd' hbn' hbd' hpow''
            apply hJ2 (bn', bd', ()) m
            exact ih (e >>> 1, bn', bd', rn', rd') he'Lt ⟨hbn', hbd', hrn', hrd', hpow''⟩
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          constructor
          · intro he'PosB
            rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
            rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
            constructor
            · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
            · intro hhiB
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hhiB
              have hhi := Classical.not_not.mp (of_decide_eq_false hhiB)
              have hbn2 := umulw_hi_eq_zero hhi
              rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
              rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
              constructor
              · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
              · intro hhi2B
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hhi2B
                have hhi2 := Classical.not_not.mp (of_decide_eq_false hhi2B)
                have hbd2 := umulw_hi_eq_zero hhi2
                have hbnPos := bv64_toNat_pos_of_ne hbn
                have hbdPos := bv64_toNat_pos_of_ne hbd
                have hbn'Nz := bv64_ne_of_toNat_ne
                  (by rw [hbn2.2]; exact Nat.ne_of_gt (Nat.mul_pos hbnPos hbnPos))
                have hbd'Nz := bv64_ne_of_toNat_ne
                  (by rw [hbd2.2]; exact Nat.ne_of_gt (Nat.mul_pos hbdPos hbdPos))
                apply hJ2Ok (bn * bn) (bd * bd) hbn'Nz hbd'Nz
                rw [hbn2.2, hbd2.2, he'Eq, pow_step_even_rat]
                exact hpow'
          · intro he'ZeroB
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, BitVec.ult] at he'ZeroB
            have he'Zero : (e >>> 1).toNat = 0 := by
              have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
              have := of_decide_eq_false he'ZeroB
              rw [h0] at this; omega
            apply hJ2Ok bn bd hbn hbd
            rw [he'Zero]
            have hz : e.toNat / 2 = 0 := by rw [← he'Eq, he'Zero]
            rw [hz, Nat.mul_zero] at hpow'
            exact hpow'
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        have hand : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 by rfl, Nat.and_one_is_mod]
        constructor
        · intro hoddB
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2] at hoddB
          have hodd : e.toNat % 2 = 1 := by
            have hne := of_decide_eq_true hoddB
            have hneN : (e &&& 1#64).toNat ≠ 0 := fun h =>
              hne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_zero] using h))
            rw [hand] at hneN; omega
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          constructor
          · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
          · intro hhi1B
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hhi1B
            have hhi1 := Classical.not_not.mp (of_decide_eq_false hhi1B)
            have hrn' := umulw_hi_eq_zero hhi1
            rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
            rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
            constructor
            · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
            · intro hhi2B
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hhi2B
              have hhi2 := Classical.not_not.mp (of_decide_eq_false hhi2B)
              have hrd' := umulw_hi_eq_zero hhi2
              have hrnPos := bv64_toNat_pos_of_ne hrn
              have hrdPos := bv64_toNat_pos_of_ne hrd
              have hbnPos := bv64_toNat_pos_of_ne hbn
              have hbdPos := bv64_toNat_pos_of_ne hbd
              have hrn'Nz := bv64_ne_of_toNat_ne
                (by rw [hrn'.2]; exact Nat.ne_of_gt (Nat.mul_pos hrnPos hbnPos))
              have hrd'Nz := bv64_ne_of_toNat_ne
                (by rw [hrd'.2]; exact Nat.ne_of_gt (Nat.mul_pos hrdPos hbdPos))
              apply hJ1Ok (rn * bn) (rd * bd) hrn'Nz hrd'Nz
              rw [hrn'.2, hrd'.2, ← rat_div_mul_nat rn.toNat rd.toNat bn.toNat bd.toNat,
                Rat.mul_assoc, Rat.mul_comm ((bn.toNat : Rat) / bd.toNat) _,
                ← Rat.pow_succ, show 2 * (e.toNat / 2) + 1 = e.toNat by omega]
              exact hpowEq
        · intro hevenB
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2] at hevenB
          have heven : e.toNat % 2 = 0 := by
            have heq := Classical.not_not.mp (of_decide_eq_false hevenB)
            have := congrArg BitVec.toNat heq
            simpa [hand] using this
          apply hJ1Ok rn rd hrn hrd
          rw [show 2 * (e.toNat / 2) = e.toNat by omega]
          exact hpowEq
      · intro he0B
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, BitVec.ult] at he0B
        have he0 : e.toNat = 0 := by
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          have := of_decide_eq_false he0B; rw [h0] at this; omega
        rw [he0, Rat.pow_zero, Rat.mul_one] at hpowEq
        refine ⟨fun p m' => m = m' ∧ p.1 = BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat), X,
          hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
        rintro ⟨g, ⟨⟩⟩ m' ⟨rfl, rfl⟩
        have hg_nz := u64_gcd_ne_zero_left rn rd hrn
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        refine wp_store_array64 (i := 0) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
        intro m1 hm1
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        refine ⟨hg_nz, ?_⟩
        refine wp_store_array64 (i := 1) (by dsimp only [lift2, Arg.val]; simp)
          (by simp; omega) hm1 ?_
        intro m2 hm2
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        refine ⟨hg_nz, ?_⟩
        refine wp_store_array64 (i := 2) (by dsimp only [lift2, Arg.val]; simp)
          (by simp; omega) hm2 ?_
        intro m3 hm3
        rw [wp_ret]
        have haExp : a ^ exp.toNat = ratOfSigned (rs == 1#64) rn.toNat rd.toNat := by
          have hd0Pos := bv64_toNat_pos_of_ne ha.1
          have hexpPos := bv64_toNat_pos_of_ne hexp_nz
          rw [ha.2.2, ratOfSigned_pow (s0 == 1#64) hd0Pos exp.toNat]
          simp only [Nat.ne_of_gt hexpPos, ↓reduceIte]
          have hd_pos : 0 < d0.toNat ^ exp.toNat := Nat.pow_pos hd0Pos
          have hr_pos : 0 < rd.toNat := bv64_toNat_pos_of_ne hrd
          have hmag : ((n0.toNat ^ exp.toNat : Nat) : Rat) /
              ((d0.toNat ^ exp.toNat : Nat) : Rat) = ((rn.toNat : Rat) / rd.toNat) := by
            rw [← rat_div_pow]; exact hpowEq.symm
          unfold ratOfSigned
          simp only [Nat.ne_of_gt hd_pos, Nat.ne_of_gt hr_pos, ↓reduceIte, hrsBool]
          cases (s0 == 1#64) <;> cases decide (exp.toNat % 2 = 1) <;>
            simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte,
              rat_neg_div]
          · exact hmag
          · exact hmag
          · exact hmag
          · exact congrArg Neg.neg hmag
        have hslot := u64_gcd_div_slot hrs hrn hrd haExp
        have hset := set3_slot0_inv hlen3 hslot
        exact hQ 1#64 _ m3 hset.1 (Or.inl rfl) (fun _ => hset.2) hm3
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  have hs0_01 : s0 = 0#64 ∨ s0 = 1#64 := ha.2.1.elim Or.inl (fun h => Or.inr h.1)
  have hand : (exp &&& 1#64).toNat = exp.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 by rfl, Nat.and_one_is_mod]
  constructor
  · intro hoddB
    dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2] at hoddB
    have hodd : exp.toNat % 2 = 1 := by
      have hne := of_decide_eq_true hoddB
      have hneN : (exp &&& 1#64).toNat ≠ 0 := fun h =>
        hne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_zero] using h))
      rw [hand] at hneN; omega
    exact hSignOk s0 hs0_01 (by simp [hodd])
  · intro hevenB
    dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2] at hevenB
    have heven : exp.toNat % 2 = 0 := by
      have heq := Classical.not_not.mp (of_decide_eq_false hevenB)
      have := congrArg BitVec.toNat heq
      simpa [hand] using this
    exact hSignOk 0#64 (Or.inl rfl) (by simp [heven])

public theorem frat_i64_pow_wp (Γ : Env) (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratI64PowSpec xs m Q X →
      Func.wp Γ frat_i64_pow.body xs m Q X := by
  rintro ⟨slotPtr, exp, ⟨⟩⟩ m Q X ⟨xs, a, R, hlen3, haSlot, hm, hQ⟩
  dsimp only [Func.wp, frat_i64_pow, frat_i64_pow_body]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
  constructor
  · intro hexp0B
    have hexp0 : exp = 0#64 := by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hexp0B
      exact of_decide_eq_true hexp0B
    rw [hexp0, BitVec.toNat_zero, Rat.pow_zero] at hQ
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    refine wp_store_array64 (i := 0) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
    intro m1 hm1
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    refine wp_store_array64 (i := 1) (by dsimp only [lift2, Arg.val]; simp) (by simp; omega) hm1 ?_
    intro m2 hm2
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    refine wp_store_array64 (i := 2) (by dsimp only [lift2, Arg.val]; simp) (by simp; omega) hm2 ?_
    intro m3 hm3
    rw [wp_ret]
    have hslot1 : I64SlotInv 0#64 1#64 1#64 1 := by
      refine ⟨by decide, Or.inl rfl, by simp [ratOfSigned, rat_one_div_one]⟩
    have hset := set3_slot0_inv hlen3 hslot1
    exact hQ 1#64 _ m3 hset.1 (Or.inl rfl) (fun _ => hset.2) hm3
  · intro hexpNzB
    have hexpNz : exp ≠ 0#64 := by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hexpNzB
      exact of_decide_eq_false hexpNzB
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    refine wp_load_array64 (i := 0) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    refine wp_load_array64 (i := 1) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    refine wp_load_array64 (i := 2) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
    rw [getElem!_pos xs 0 (by omega), getElem!_pos xs 1 (by omega),
      getElem!_pos xs 2 (by omega)] at haSlot
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
    constructor
    · intro hn0zB
      have hn0z : xs[1] = 0#64 := by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hn0zB
        exact of_decide_eq_true hn0zB
      have ha0 : a = 0 := by rw [haSlot.2.2, hn0z, BitVec.toNat_zero, ratOfSigned_zero_num]
      have hexpPos := bv64_toNat_pos_of_ne hexpNz
      have hapow : a ^ exp.toNat = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hexpPos)
        rw [ha0, hk, Rat.pow_succ, Rat.mul_zero]
      rw [hapow] at hQ
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
      refine wp_store_array64 (i := 0) (by dsimp only [lift2, Arg.val]; simp) (by omega) hm ?_
      intro m1 hm1
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
      refine wp_store_array64 (i := 1) (by dsimp only [lift2, Arg.val]; simp)
        (by simp; omega) hm1 ?_
      intro m2 hm2
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
      refine wp_store_array64 (i := 2) (by dsimp only [lift2, Arg.val]; simp)
        (by simp; omega) hm2 ?_
      intro m3 hm3
      rw [wp_ret]
      have hslot0 : I64SlotInv 0#64 0#64 1#64 0 := by
        refine ⟨by decide, Or.inl rfl, by simp [ratOfSigned_zero_num]⟩
      have hset := set3_slot0_inv hlen3 hslot0
      exact hQ 1#64 _ m3 hset.1 (Or.inl rfl) (fun _ => hset.2) hm3
    · intro hn0nzB
      have hn0nz : xs[1] ≠ 0#64 := by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val] at hn0nzB
        exact of_decide_eq_false hn0nzB
      exact frat_i64_pow_core_wp hGcd hlen3 hexpNz hn0nz haSlot hm hQ

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
