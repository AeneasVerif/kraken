/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0BioLift

/-!
# Shared IO Helpers & Pure Arithmetic/Bit-Stream Specs (`MlKem3Prod.Core0IoMath`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Shared BitVec, Register-Preservation & Halfword Helpers -/

theorem bv32_sshiftRight31_and (x mask : BitVec 32) :
    (x.sshiftRight 31 &&& mask) = if x.toNat < 2 ^ 31 then 0#32 else mask := by
  have hmsb : x.msb = !decide (x.toNat < 2 ^ 31) := by
    rw [BitVec.msb_eq_decide]
    by_cases h : x.toNat < 2 ^ 31 <;> simp [h] <;> omega
  have h31 : x.getLsbD 31 = x.msb := (BitVec.msb_eq_getLsbD_last (x := x)).symm
  by_cases h : x.toNat < 2 ^ 31 <;>
    · simp only [h, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
      by_cases hi0 : i = 0
      · subst hi0
        rw [ite_eq_left (by decide : 31 + 0 < 32), show 31 + 0 = 31 from rfl, h31, hmsb]
        simp [h]
      · simp [show ¬(31 + i < 32) by omega, hmsb, h, hi]

theorem reg_ne_of_toNat_ne {r r' : Reg} (h : r.toNat ≠ r'.toNat) : r ≠ r' :=
  fun heq => h (congrArg Reg.toNat heq)

theorem core0RegInv_of_pres {r r' : BioRegs} {clob : List Nat} (hinv : Core0RegInv r)
    (hpres : ∀ reg : Reg, reg.toNat < 16 → reg.toNat ∉ clob → r'.get reg = r.get reg)
    (h2 : 2 ∉ clob) (h3 : 3 ∉ clob) (h4 : 4 ∉ clob) (h8 : 8 ∉ clob) (h9 : 9 ∉ clob) :
    Core0RegInv r' :=
  ⟨(hpres .x2 (by decide) h2).trans hinv.1,
   (hpres .x3 (by decide) h3).trans hinv.2.1,
   (hpres .x4 (by decide) h4).trans hinv.2.2.1,
   (hpres .x8 (by decide) h8).trans hinv.2.2.2.1,
   (hpres .x9 (by decide) h9).trans hinv.2.2.2.2⟩

theorem words32SetHalf_length (ws : List (BitVec 32)) (j : Nat) (v : BitVec 16) :
    (words32SetHalf ws j v).length = ws.length := by
  simp [words32SetHalf]

theorem c0PolyA_half_al (idx : Nat) (h : idx < 256) :
    isAligned .W16 (c0PolyABase + BitVec.ofNat 32 (2 * idx)) = true := by
  apply isAligned_W16_of_mod2
  rw [BitVec.toNat_add, show c0PolyABase.toNat = 0xc00 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0xc00 + 2 * idx < 2 ^ 32)]
  omega

theorem c0PolyA_half_add2 (idx : Nat) :
    c0PolyABase + BitVec.ofNat 32 (2 * idx) + 2#32 =
      c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-! ## 2. Pure Specs & Soundness for `.L_cbd2_poly_a` -/

/-- Branchless 2-bit popcount pairs `(w &&& 0x55555555) + ((w >>> 1) &&& 0x55555555)`. -/
def cbd2WordPop (w : BitVec 32) : BitVec 32 :=
  (w &&& c0CbdMask) + ((w >>> 1) &&& c0CbdMask)

/-- Single `CBD_2` lane update matching `0x1a0..0x1dc` of `.L_cbd2_poly_a`. -/
def cbd2LaneStep (mode : Bool) (old : BitVec 16) (t : BitVec 32) : BitVec 16 :=
  let a := t &&& 3#32
  let b := (t >>> 2) &&& 3#32
  let d := a - b
  if !mode then (d + c0Q).setWidth 16
  else
    let s := d + old.zeroExtend 32
    let s1 := s + (s.sshiftRight 31 &&& c0Q)
    let s2 := s1 - c0Q
    let s3 := s2 + (s2.sshiftRight 31 &&& c0Q)
    s3.setWidth 16

private theorem cbd2_mask_bit (x : BitVec 32) (m : Nat) (hm : m < 16) :
    ((x &&& c0CbdMask).toNat / 2 ^ (2 * m)) % 4 = (x.toNat / 2 ^ (2 * m)) % 2 := by
  have hm0 : (c0CbdMask.toNat / 2 ^ (2 * m)) % 4 = 1 :=
    (by decide +kernel : ∀ t : Fin 16, ((0x55555555#32).toNat / 2 ^ (2 * t.val)) % 4 = 1) ⟨m, hm⟩
  rw [BitVec.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.and_two_pow_sub_one_eq_mod,
    show ∀ a b c : Nat, (a &&& b) &&& c = (a &&& c) &&& (b &&& c) from fun a b c =>
      Nat.eq_of_testBit_eq fun i => by simp [Bool.and_assoc, Bool.and_left_comm],
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hm0,
    show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem cbd2WordPop_nibble (w : BitVec 32) (j : Nat) (hj : j < 8) :
    ((cbd2WordPop w >>> (4 * j)) &&& 3#32).toNat =
      ((w.toNat / 2 ^ (4 * j)) % 2) + ((w.toNat / 2 ^ (4 * j + 1)) % 2) ∧
    ((cbd2WordPop w >>> (4 * j + 2)) &&& 3#32).toNat =
      ((w.toNat / 2 ^ (4 * j + 2)) % 2) + ((w.toNat / 2 ^ (4 * j + 3)) % 2) := by
  have hbit : ∀ k < 16,
      ((cbd2WordPop w >>> (2 * k)) &&& 3#32).toNat =
        ((w.toNat / 2 ^ (2 * k)) % 2) + ((w.toNat / 2 ^ (2 * k + 1)) % 2) := by
    intro k hk
    have hpair : ∀ m ≤ 16,
        ((w &&& c0CbdMask).toNat % 2 ^ (2 * m)) +
        (((w >>> 1) &&& c0CbdMask).toNat % 2 ^ (2 * m)) < 2 ^ (2 * m) := by
      intro m hm
      induction m with
      | zero => simp [Nat.mod_one]
      | succ m ih =>
        have hlo' := ih (by omega)
        have hb1 := cbd2_mask_bit w m (by omega)
        have hb2 := cbd2_mask_bit (w >>> 1) m (by omega)
        rw [show 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 by
            rw [Nat.mul_add, Nat.mul_one, Nat.pow_add],
          Nat.mod_mul, Nat.mod_mul]
        have hm2 := Nat.mul_le_mul_left (2 ^ (2 * m))
          (show ((w &&& c0CbdMask).toNat / 2 ^ (2 * m)) % 4 +
              (((w >>> 1) &&& c0CbdMask).toNat / 2 ^ (2 * m)) % 4 ≤ 2 by omega)
        rw [Nat.mul_add] at hm2
        omega
    have hnoc := hpair k (by omega)
    have htot := hpair 16 (Nat.le_refl 16)
    have hadd : (cbd2WordPop w).toNat =
        (w &&& c0CbdMask).toNat + ((w >>> 1) &&& c0CbdMask).toNat := by
      unfold cbd2WordPop
      rw [BitVec.toNat_add]
      rw [Nat.mod_eq_of_lt (w &&& c0CbdMask).isLt,
        Nat.mod_eq_of_lt ((w >>> 1) &&& c0CbdMask).isLt] at htot
      exact Nat.mod_eq_of_lt htot
    have hdm1 := Nat.div_add_mod (w &&& c0CbdMask).toNat (2 ^ (2 * k))
    have hdm2 := Nat.div_add_mod ((w >>> 1) &&& c0CbdMask).toNat (2 ^ (2 * k))
    have hdiv : (cbd2WordPop w).toNat / 2 ^ (2 * k) =
        (w &&& c0CbdMask).toNat / 2 ^ (2 * k) +
        ((w >>> 1) &&& c0CbdMask).toNat / 2 ^ (2 * k) := by
      rw [hadd, show (w &&& c0CbdMask).toNat + ((w >>> 1) &&& c0CbdMask).toNat =
          ((w &&& c0CbdMask).toNat % 2 ^ (2 * k) +
            ((w >>> 1) &&& c0CbdMask).toNat % 2 ^ (2 * k)) +
          ((w &&& c0CbdMask).toNat / 2 ^ (2 * k) +
            ((w >>> 1) &&& c0CbdMask).toNat / 2 ^ (2 * k)) * 2 ^ (2 * k) by
        rw [Nat.add_mul, Nat.mul_comm (_ / _), Nat.mul_comm (_ / _)]
        omega,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * k)), Nat.div_eq_of_lt hnoc, Nat.zero_add]
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      hdiv, Nat.add_mod, cbd2_mask_bit w k hk, cbd2_mask_bit (w >>> 1) k hk,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      show 2 ^ 1 * 2 ^ (2 * k) = 2 ^ (2 * k + 1) by rw [← Nat.pow_add, Nat.add_comm]]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by simpa [show 2 * (2 * j) = 4 * j by omega] using hbit (2 * j) (by omega),
         by simpa [show 2 * (2 * j + 1) = 4 * j + 2 by omega] using hbit (2 * j + 1) (by omega)⟩

/-- Exact functional soundness of `cbd2LaneStep`. -/
theorem cbd2LaneStep_sound (mode : Bool) (old : BitVec 16) (w : BitVec 32) (j : Nat) (hj : j < 8)
    (hold : mode = true → old.toNat < mlkemQ) :
    let nib := BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)
    let out := cbd2LaneStep mode old (cbd2WordPop w >>> (4 * j))
    if !mode then
      mlkemQ - 2 ≤ out.toNat ∧ out.toNat ≤ mlkemQ + 2 ∧ out.toNat % mlkemQ = cbd2RefNibble nib
    else
      out.toNat < mlkemQ ∧ out.toNat = (old.toNat + cbd2RefNibble nib) % mlkemQ := by
  dsimp only
  have ⟨ha, hb⟩ := cbd2WordPop_nibble w j hj
  have hsh : ((cbd2WordPop w >>> (4 * j)) >>> 2) = cbd2WordPop w >>> (4 * j + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add]
  have haVal : ((cbd2WordPop w >>> (4 * j)) &&& 3#32).toNat ≤ 2 := by omega
  have hbVal : (((cbd2WordPop w >>> (4 * j)) >>> 2) &&& 3#32).toNat ≤ 2 := by
    rw [hsh]
    omega
  have hnib : cbd2RefNibble (BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)) =
      ((((cbd2WordPop w >>> (4 * j)) &&& 3#32).toNat) + mlkemQ -
       (((cbd2WordPop w >>> (4 * j)) >>> 2) &&& 3#32).toNat) % mlkemQ := by
    unfold cbd2RefNibble
    rw [ha, hsh, hb,
      show (BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)).toNat =
        (w.toNat / 2 ^ (4 * j)) % 16 by simp [BitVec.toNat_ofNat],
      show w.toNat / 2 ^ (4 * j + 1) = (w.toNat / 2 ^ (4 * j)) / 2 by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul],
      show w.toNat / 2 ^ (4 * j + 2) = (w.toNat / 2 ^ (4 * j)) / 4 by
        rw [show 2 ^ (4 * j + 2) = 2 ^ (4 * j) * 4 by rw [Nat.pow_add], ← Nat.div_div_eq_div_mul],
      show w.toNat / 2 ^ (4 * j + 3) = (w.toNat / 2 ^ (4 * j)) / 8 by
        rw [show 2 ^ (4 * j + 3) = 2 ^ (4 * j) * 8 by rw [Nat.pow_add], ← Nat.div_div_eq_div_mul],
      show mlkemQ = 3329 from rfl]
    exact congrArg (· % 3329) ((fun y : Nat => by omega : ∀ y : Nat,
      (y % 16 % 2 + y % 16 / 2 % 2) + 3329 - (y % 16 / 4 % 2 + y % 16 / 8 % 2) =
      (y % 2 + y / 2 % 2) + 3329 - (y / 4 % 2 + y / 8 % 2)) (w.toNat / 2 ^ (4 * j)))
  generalize ha_bv : ((cbd2WordPop w >>> (4 * j)) &&& 3#32) = av at haVal hnib ⊢
  generalize hb_bv : (((cbd2WordPop w >>> (4 * j)) >>> 2) &&& 3#32) = bv at hbVal hnib ⊢
  cases mode
  · simp only [Bool.not_false, ↓reduceIte, cbd2LaneStep, ha_bv, hb_bv]
    have htoNat : ((av - bv + c0Q).setWidth 16).toNat = av.toNat + mlkemQ - bv.toNat := by
      unfold c0Q mlkemQ
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub,
        show (3329#32 : BitVec 32).toNat = 3329 from rfl]
      omega
    rw [htoNat, hnib]
    unfold mlkemQ at *
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, cbd2LaneStep, ha_bv, hb_bv]
    have holdLt : old.toNat < 3329 := hold rfl
    have htoNat :
        let s := av - bv + old.zeroExtend 32
        let s1 := s + (s.sshiftRight 31 &&& c0Q)
        let s2 := s1 - c0Q
        let s3 := s2 + (s2.sshiftRight 31 &&& c0Q)
        (s3.setWidth 16).toNat = (old.toNat + av.toNat + mlkemQ - bv.toNat) % mlkemQ := by
      dsimp only
      unfold c0Q mlkemQ
      have hze : (old.zeroExtend 32).toNat = old.toNat := by
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : old.toNat < 2 ^ 32)]
      let s := av - bv + old.zeroExtend 32
      have hsBv : s.toNat =
          if bv.toNat ≤ av.toNat + old.toNat then av.toNat + old.toNat - bv.toNat
          else 2 ^ 32 + av.toNat + old.toNat - bv.toNat := by
        dsimp only [s]
        rw [BitVec.toNat_add, BitVec.toNat_sub, hze]
        split <;> omega
      let s1 := s + (s.sshiftRight 31 &&& 3329#32)
      have hs1 : s1.toNat =
          if bv.toNat ≤ av.toNat + old.toNat then av.toNat + old.toNat - bv.toNat
          else av.toNat + old.toNat + 3329 - bv.toNat := by
        dsimp only [s1]
        rw [bv32_sshiftRight31_and]
        by_cases h : bv.toNat ≤ av.toNat + old.toNat
        · rw [ite_eq_left (by rw [hsBv, ite_eq_left h]; omega), ite_eq_left h, BitVec.add_zero,
            hsBv, ite_eq_left h]
        · rw [ite_eq_right (by rw [hsBv, ite_eq_right h]; omega), ite_eq_right h, BitVec.toNat_add,
            hsBv, ite_eq_right h, show (3329#32 : BitVec 32).toNat = 3329 from rfl]
          omega
      have hs1Bnd : s1.toNat ≤ 3330 := by
        rw [hs1]
        split <;> omega
      have hs2 : (s1 - 3329#32).toNat =
          if 3329 ≤ s1.toNat then s1.toNat - 3329 else 2 ^ 32 + s1.toNat - 3329 := by
        rw [BitVec.toNat_sub, show (3329#32 : BitVec 32).toNat = 3329 from rfl]
        split <;> omega
      have hs3 : ((s1 - 3329#32) + ((s1 - 3329#32).sshiftRight 31 &&& 3329#32)).toNat =
          s1.toNat % 3329 := by
        rw [bv32_sshiftRight31_and]
        by_cases h : 3329 ≤ s1.toNat
        · rw [ite_eq_left (by rw [hs2, ite_eq_left h]; omega), BitVec.add_zero, hs2, ite_eq_left h]
          omega
        · rw [ite_eq_right (by rw [hs2, ite_eq_right h]; omega), BitVec.toNat_add, hs2,
            ite_eq_right h, show (3329#32 : BitVec 32).toNat = 3329 from rfl]
          omega
      change (((s1 - 3329#32) +
        ((s1 - 3329#32).sshiftRight 31 &&& 3329#32)).setWidth 16).toNat = _
      simp only [BitVec.toNat_setWidth, hs3,
        Nat.mod_eq_of_lt (by omega : s1.toNat % 3329 < 2 ^ 16)]
      rw [hs1]
      split <;> omega
    rw [htoNat, hnib]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [show mlkemQ = 3329 from rfl]
    omega

/-- Apply 8 `CBD_2` lanes from 1 word `w` starting at halfword index `base = 8 * wIdx`. -/
def cbd2ApplyWord (mode : Bool) (polyA : List (BitVec 32)) (base : Nat) (w : BitVec 32) :
    List (BitVec 32) :=
  (List.range 8).foldl
    (fun acc j =>
      let old := if h : base + j < 2 * acc.length then words32GetHalf acc (base + j) h else 0#16
      words32SetHalf acc (base + j) (cbd2LaneStep mode old (cbd2WordPop w >>> (4 * j))))
    polyA

/-- Apply 32 words of `CBD_2` into `polyA` (exact functional model of `.L_cbd2_poly_a`). -/
def cbd2ApplyWords (mode : Bool) (polyA : List (BitVec 32)) (ws : List (BitVec 32)) :
    List (BitVec 32) :=
  (List.range ws.length).foldl
    (fun acc k => cbd2ApplyWord mode acc (8 * k) (ws.getD k 0#32))
    polyA

theorem cbd2ApplyWord_length (mode : Bool) (polyA : List (BitVec 32)) (base : Nat)
    (w : BitVec 32) : (cbd2ApplyWord mode polyA base w).length = polyA.length := by
  unfold cbd2ApplyWord
  have haux : ∀ (l : List Nat) (acc : List (BitVec 32)),
      (l.foldl (fun a j =>
        let old := if h : base + j < 2 * a.length then words32GetHalf a (base + j) h else 0#16
        words32SetHalf a (base + j) (cbd2LaneStep mode old (cbd2WordPop w >>> (4 * j))))
        acc).length = acc.length := fun l => by
    induction l with
    | nil =>
      intro _
      rfl
    | cons _ _ ih =>
      intro _
      simp only [List.foldl_cons, ih, words32SetHalf_length]
  exact haux _ _

theorem cbd2ApplyWords_length (mode : Bool) (polyA ws : List (BitVec 32)) :
    (cbd2ApplyWords mode polyA ws).length = polyA.length := by
  unfold cbd2ApplyWords
  have haux : ∀ (l : List Nat) (acc : List (BitVec 32)),
      (l.foldl (fun a k => cbd2ApplyWord mode a (8 * k) (ws.getD k 0#32)) acc).length =
        acc.length := fun l => by
    induction l with
    | nil =>
      intro _
      rfl
    | cons _ _ ih =>
      intro _
      simp only [List.foldl_cons, ih, cbd2ApplyWord_length]
  exact haux _ _

/-! ## 3. Pure Specs & Soundness for `.L_decomp_d` -/

/-- Pure 1-coefficient decompression step matching `0x144..0x170` of `.L_decomp_d`. -/
def decompDLaneStep (d : Nat) (mode : Bool) (old : BitVec 16) (raw : BitVec 32) : BitVec 16 :=
  let mask := (1#32 <<< d) - 1#32
  let half := (1#32 <<< d) >>> 1
  let v := ((raw &&& mask) * c0Q + half) >>> d
  if !mode then v.setWidth 16
  else
    let diff := v - old.zeroExtend 32
    let res := diff + (diff.sshiftRight 31 &&& c0Q)
    res.setWidth 16

/-- Exact FIPS 203 `Decompress_d` soundness of `decompDLaneStep` for `d ∈ {4, 10}`. -/
theorem decompDLaneStep_sound (d : Nat) (mode : Bool) (old : BitVec 16) (raw : BitVec 32)
    (hd : d = 4 ∨ d = 10) (hold : mode = true → old.toNat < mlkemQ) :
    let y := raw.toNat % 2 ^ d
    let out := decompDLaneStep d mode old raw
    out.toNat < mlkemQ ∧
    if !mode then out.toNat = decompress d y
    else out.toNat = (decompress d y + mlkemQ - old.toNat) % mlkemQ := by
  dsimp only
  have hdMem : d ∈ [1, 4, 5, 10, 11] := by rcases hd with rfl | rfl <;> simp
  have hyLt : raw.toNat % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have ⟨hdecEq, hdecLt⟩ := decompress_shift_exact d (raw.toNat % 2 ^ d) hdMem hyLt
  have hvEq : (((raw &&& ((1#32 <<< d) - 1#32)) * c0Q + ((1#32 <<< d) >>> 1)) >>> d).toNat =
      decompress d (raw.toNat % 2 ^ d) := by
    rw [← hdecEq]
    have hmask : ((1#32 <<< d) - 1#32).toNat = 2 ^ d - 1 := by rcases hd with rfl | rfl <;> decide
    have hhalf : ((1#32 <<< d) >>> 1).toNat = 2 ^ (d - 1) := by rcases hd with rfl | rfl <;> decide
    have hand : (raw &&& ((1#32 <<< d) - 1#32)).toNat = raw.toNat % 2 ^ d := by
      rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
    have hmulLt : (raw.toNat % 2 ^ d) * mlkemQ < 2 ^ 32 := by
      unfold mlkemQ
      rcases hd with rfl | rfl <;> omega
    have haddLt : (raw.toNat % 2 ^ d) * mlkemQ + 2 ^ (d - 1) < 2 ^ 32 := by
      unfold mlkemQ
      rcases hd with rfl | rfl <;> omega
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_mul,
      hand, show c0Q.toNat = mlkemQ from rfl, hhalf, Nat.mod_eq_of_lt hmulLt,
      Nat.mod_eq_of_lt haddLt]
  cases mode
  · have h16 : decompress d (raw.toNat % 2 ^ d) < 2 ^ 16 := by
      unfold mlkemQ at hdecLt
      omega
    unfold decompDLaneStep
    simp only [Bool.not_false, ↓reduceIte, BitVec.toNat_setWidth, hvEq, Nat.mod_eq_of_lt h16]
    exact ⟨hdecLt, trivial⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decompDLaneStep]
    have holdLt : old.toNat < mlkemQ := hold rfl
    let v := ((raw &&& ((1#32 <<< d) - 1#32)) * c0Q + ((1#32 <<< d) >>> 1)) >>> d
    have hze : (old.zeroExtend 32).toNat = old.toNat := by
      have ho16 := old.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : old.toNat < 2 ^ 32)]
    have hdiff : (v - old.zeroExtend 32).toNat =
        if old.toNat ≤ v.toNat then v.toNat - old.toNat else 2 ^ 32 + v.toNat - old.toNat := by
      have hv16 := v.isLt
      have ho16 := old.isLt
      rw [BitVec.toNat_sub, hze]
      split <;> omega
    have hres :
        ((v - old.zeroExtend 32) + ((v - old.zeroExtend 32).sshiftRight 31 &&& c0Q)).toNat =
          (decompress d (raw.toNat % 2 ^ d) + mlkemQ - old.toNat) % mlkemQ := by
      rw [bv32_sshiftRight31_and]
      have hv3 : v.toNat = decompress d (raw.toNat % 2 ^ d) := hvEq
      unfold mlkemQ at hdecLt holdLt ⊢
      by_cases h : old.toNat ≤ v.toNat
      · rw [ite_eq_left (by rw [hdiff, ite_eq_left h]; omega), BitVec.add_zero, hdiff,
          ite_eq_left h, hv3]
        omega
      · rw [ite_eq_right (by rw [hdiff, ite_eq_right h]; omega), BitVec.toNat_add, hdiff,
          ite_eq_right h, hv3, show c0Q.toNat = 3329 from rfl]
        omega
    change (((v - old.zeroExtend 32) +
        ((v - old.zeroExtend 32).sshiftRight 31 &&& c0Q)).setWidth 16).toNat < mlkemQ ∧ _
    have hmodLt : (decompress d (raw.toNat % 2 ^ d) + mlkemQ - old.toNat) % mlkemQ < 2 ^ 16 := by
      have := Nat.mod_lt (decompress d (raw.toNat % 2 ^ d) + mlkemQ - old.toNat)
        (by decide : 0 < mlkemQ)
      unfold mlkemQ at this ⊢
      omega
    rw [BitVec.toNat_setWidth, hres, Nat.mod_eq_of_lt hmodLt]
    exact ⟨Nat.mod_lt _ (by decide), rfl⟩

/-- Exact state-transition recurrence of `.L_decomp_d` over `n` remaining coefficients. -/
def decompDLoop (d : Nat) (mode : Bool) :
    Nat → Nat → List (BitVec 32) → BitVec 32 → Nat → List (BitVec 32) →
    List (BitVec 32) × BitVec 32 × Nat × List (BitVec 32) × List (BitVec 32)
  | 0, _, polyA, bb, nb, ws => (polyA, bb, nb, ws, [])
  | n + 1, idx, polyA, bb, nb, ws =>
    let old := if h : idx < 2 * polyA.length then words32GetHalf polyA idx h else 0#16
    if nb < d then
      match ws with
      | [] => (polyA, bb, nb, [], [])
      | w :: ws' =>
        let raw := bb ||| (w <<< nb)
        let bb' := w >>> (d - nb)
        let nb' := 32 - (d - nb)
        let polyA' := words32SetHalf polyA idx (decompDLaneStep d mode old raw)
        let (pF, bF, nF, wF, pop) := decompDLoop d mode n (idx + 1) polyA' bb' nb' ws'
        (pF, bF, nF, wF, w :: pop)
    else
      let raw := bb
      let bb' := bb >>> d
      let nb' := nb - d
      let polyA' := words32SetHalf polyA idx (decompDLaneStep d mode old raw)
      decompDLoop d mode n (idx + 1) polyA' bb' nb' ws

/-- Number of FIFO0 words needed by `n` iterations of `.L_decomp_d` from bit-count `nb`. -/
def decompDWordCount (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, nb =>
    if nb < d then 1 + decompDWordCount d n (32 - (d - nb)) else decompDWordCount d n (nb - d)

theorem decompDWordCount_4 : decompDWordCount 4 256 0 = 32 := by decide +kernel

theorem decompDWordCount_10 : decompDWordCount 10 256 0 = 80 := by decide +kernel

theorem decompDLoop_length (d : Nat) (mode : Bool) :
    ∀ n idx polyA bb nb ws, (decompDLoop d mode n idx polyA bb nb ws).1.length = polyA.length
  | 0, _, _, _, _, _ => rfl
  | n + 1, idx, polyA, bb, nb, ws => by
    unfold decompDLoop
    dsimp only
    split
    · cases ws with
      | nil => rfl
      | cons _ _ =>
        dsimp only
        rw [decompDLoop_length d mode n, words32SetHalf_length]
    · rw [decompDLoop_length d mode n, words32SetHalf_length]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
