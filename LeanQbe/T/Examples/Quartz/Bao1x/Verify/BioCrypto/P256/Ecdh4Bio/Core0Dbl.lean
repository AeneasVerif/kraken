/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0CallKit

/-!
# Core 0 `do_dbl_n_c0` & `do_madd_2y_c0` Drivers (`Ecdh4Bio.Core0DblMadd`)
# Core 0 `do_dbl_n_c0` Driver (`Ecdh4Bio.Core0Dbl`)

Proves `c0_do_dbl4_exec` and `c0_do_dbl1_exec` (`0x0214..0x0314`, including Booth 5-bit
window extraction and constant-time `c0TblX` table scan).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Decode & Branch Cert Extractors -/

private theorem c0_dbl0_parts :
    decodeSLBlock4 0 0x0214 2 = some c0B_0214 ∧
    decodeSLBlock4 0 0x021a 3 = some c0B_021a ∧
    decodeSLBlock4 0 0x0224 2 = some c0B_0224 ∧
    decodeSLBlock4 0 0x022c 8 = some c0B_022c ∧
    decodeSLBlock4 0 0x0246 5 = some c0B_0246 ∧
    decodeSLBlock4 0 0x025a 9 = some c0B_025a ∧
    decodeSLBlock4 0 0x0278 9 = some c0B_0278 ∧
    decodeSLBlock4 0 0x0290 2 = some c0B_0290 ∧
    decodeSLBlock4 0 0x0298 3 = some c0B_0298 ∧
    decodeSLBlock4 0 0x029e 5 = some c0B_029e ∧
    decodeSLBlock4 0 0x02b0 3 = some c0B_02b0 ∧
    decodeSLBlock4 0 0x02be 1 = some c0B_02be ∧
    decodeSLBlock4 0 0x02c4 1 = some c0B_02c4 ∧
    decodeSLBlock4 0 0x02c8 2 = some c0B_02c8 ∧
    decodeSLBlock4 0 0x02ce 1 = some c0B_02ce ∧
    decodeSLBlock4 0 0x02d2 3 = some c0B_02d2 ∧
    decodeSLBlock4 0 0x02dc 2 = some c0B_02dc ∧
    decodeSLBlock4 0 0x02e2 3 = some c0B_02e2 ∧
    decodeSLBlock4 0 0x02ea 1 = some c0B_02ea ∧
    decodeSLBlock4 0 0x02ee 1 = some c0B_02ee ∧
    decodeSLBlock4 0 0x02f2 3 = some c0B_02f2 ∧
    decodeSLBlock4 0 0x02fa 3 = some c0B_02fa ∧
    decodeSLBlock4 0 0x0304 1 = some c0B_0304 ∧
    decodeSLBlock4 0 0x030a 3 = some c0B_030a ∧
    decodeSLBlock4 0 0x0312 1 = some c0B_0312 := by
  have h := c0_cert_dbl0
  simp only [c0Chk_dbl0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c0_dbl1_parts :
    checkBranchAt 0 0x0218 0 .a1 .x0 166 2 = true ∧
    checkBranchAt 0 0x0220 3 .a0 .x0 12 4 = true ∧
    checkJalAt 0 0x022a .x0 48 2 = true ∧
    checkBranchAt 0 0x0242 3 .t0 .a5 24 4 = true ∧
    checkJalAt 0 0x028e .ra 358 2 = true ∧
    checkJalAt 0 0x0294 .ra 2704 4 = true ∧
    checkJalAt 0 0x02ae .ra 472 2 = true ∧
    checkBranchAt 0 0x02b8 2 .s0 .a3 (-26) 4 = true ∧
    checkJalAt 0 0x02bc .x0 6 2 = true ∧
    checkJalAt 0 0x02c0 .ra 308 2 = true ∧
    checkJalAt 0 0x02c2 .ra 418 2 = true ∧
    checkJalAt 0 0x02c6 .ra 342 2 = true ∧
    checkJalAt 0 0x02cc .ra 1564 2 = true ∧
    checkJalAt 0 0x02d0 .ra 332 2 = true ∧
    checkJalAt 0 0x02d8 .ra 2176 4 = true ∧
    checkJalAt 0 0x02e0 .ra 804 2 = true ∧
    checkJalAt 0 0x02e8 .ra 604 2 = true ∧
    checkJalAt 0 0x02ec .ra 364 2 = true ∧
    checkJalAt 0 0x02f0 .ra 260 2 = true ∧
    checkJalAt 0 0x02f8 .ra 588 2 = true ∧
    checkJalAt 0 0x0300 .ra 2136 4 = true ∧
    checkJalAt 0 0x0306 .ra 218 2 = true ∧
    checkJalAt 0 0x0308 .ra 348 2 = true ∧
    checkBranchAt 0 0x0310 1 .a0 .x0 (-76) 2 = true := by
  have h := c0_cert_dbl1
  simp only [c0Chk_dbl1, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

/-! ## 2. Closed Negative-`Int64`, Framing & Bit-Twiddling Helper Lemmas -/

theorem c0_readFe8_of_range {im₀ im₁ : Imem} {p : BitVec 32}
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (h : ∀ j < 8, im₁.readWord (BitVec.ofNat 10 (p.toNat / 4 + j)) =
      im₀.readWord (BitVec.ofNat 10 (p.toNat / 4 + j))) :
    (imemReadFe8 im₁ p).val = (imemReadFe8 im₀ p).val := by
  have hrw : ∀ k < 8,
      im₁.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
      im₀.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
    intro k hk
    have hidx : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
      rw [bv32_add_const_toNat (by omega)]; omega
    rw [hidx]
    exact h k hk
  have hfe : imemReadFe8 im₁ p = imemReadFe8 im₀ p := by
    unfold imemReadFe8
    have h0 := hrw 0 (by decide)
    have h1 := hrw 1 (by decide)
    have h2 := hrw 2 (by decide)
    have h3 := hrw 3 (by decide)
    have h4 := hrw 4 (by decide)
    have h5 := hrw 5 (by decide)
    have h6 := hrw 6 (by decide)
    have h7 := hrw 7 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact congrArg Fe8.val hfe

private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel

private theorem bv32_neg26_i64 :
    (0x02b8#32 + BitVec.setWidth 32 (-26 : Int64).toBitVec) &&& ~~~1#32 = 0x029e#32 := by
  decide +kernel

private theorem bv32_neg76_i64 :
    (0x0310#32 + BitVec.setWidth 32 (-76 : Int64).toBitVec) &&& ~~~1#32 = 0x02c4#32 := by
  decide +kernel

private theorem c0_scan_mask (s0 mag : Nat) (hs : s0 < 9) (hm : mag < 9) :
    0#32 - (if ((BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag).ult 1#32 = true) then 1#32 else 0#32) =
      if s0 = mag then 0xffffffff#32 else 0#32 := by
  by_cases h : s0 = mag
  · subst h
    simp only [BitVec.xor_self, ↓reduceIte]
    decide
  · have hne : BitVec.ofNat 32 s0 ≠ BitVec.ofNat 32 mag := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    have hnz : (BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag) ≠ 0#32 := by
      intro hz
      apply hne
      have h1 := congrArg (· ^^^ BitVec.ofNat 32 mag) hz
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
      exact h1
    have hge : (BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag).ult 1#32 = false := by
      rw [Bool.eq_false_iff]
      intro hlt
      have hlt' : (BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag).toNat < 1 := by
        simpa [BitVec.ult] using hlt
      apply hnz
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    simp [h, hge]

private theorem c0_readWord_k {im : Imem} {k : Nat}
    (hk : (imemReadFe8 im c0K).val = k) (j : Nat) (hj : j < 8) :
    im.readWord (BitVec.ofNat 10 (960 + j)) = limb32 k j := by
  have hkLt : k < 2 ^ 256 := hk ▸ (imemReadFe8 im c0K).val_lt
  have hfe : imemReadFe8 im c0K = fe8OfNat k :=
    fe8_eq_of_val_eq (hk.trans (fe8OfNat_val k hkLt).symm)
  have h0 : (imemReadFe8 im c0K).l0 = limb32 k 0 := congrArg Fe8.l0 hfe
  have h1 : (imemReadFe8 im c0K).l1 = limb32 k 1 := congrArg Fe8.l1 hfe
  have h2 : (imemReadFe8 im c0K).l2 = limb32 k 2 := congrArg Fe8.l2 hfe
  have h3 : (imemReadFe8 im c0K).l3 = limb32 k 3 := congrArg Fe8.l3 hfe
  have h4 : (imemReadFe8 im c0K).l4 = limb32 k 4 := congrArg Fe8.l4 hfe
  have h5 : (imemReadFe8 im c0K).l5 = limb32 k 5 := congrArg Fe8.l5 hfe
  have h6 : (imemReadFe8 im c0K).l6 = limb32 k 6 := congrArg Fe8.l6 hfe
  have h7 : (imemReadFe8 im c0K).l7 = limb32 k 7 := congrArg Fe8.l7 hfe
  unfold imemReadFe8 c0K at h0 h1 h2 h3 h4 h5 h6 h7
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

private theorem c0_booth_win0_bits (k : Nat) :
    ((limb32 k 0 <<< 1) &&& 31#32) = BitVec.ofNat 32 (boothWin5 k 0) := by
  unfold boothWin5 limb32
  simp only [↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5]
  have h1 : (k % 2 ^ 32 * 2) % 2 ^ 32 % 32 = (2 * k) % 32 := by omega
  have h2 : (2 * k) % 32 % 2 ^ 32 = (2 * k) % 32 := Nat.mod_eq_of_lt (by omega)
  simpa using h1.trans h2.symm

private theorem c0_booth_le27_bits (k win : Nat) (hw : 1 ≤ win) (hb : (4 * win - 1) % 32 ≤ 27) :
    let pos := 4 * win - 1
    let wIdx := pos / 32
    let bOff := pos % 32
    ((limb32 k wIdx >>> bOff) &&& 31#32) = BitVec.ofNat 32 (boothWin5 k win) := by
  dsimp only
  unfold boothWin5 limb32
  have hne : win ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  let pos := 4 * win - 1
  let wIdx := pos / 32
  let bOff := pos % 32
  have hpos : 32 * wIdx + bOff = pos := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 32 = 2 ^ bOff * (32 * 2 ^ (27 - bOff)) := by
    have hsum : bOff + (5 + (27 - bOff)) = 32 := by omega
    calc 2 ^ 32 = 2 ^ (bOff + (5 + (27 - bOff))) := by rw [hsum]
      _ = 2 ^ bOff * (2 ^ 5 * 2 ^ (27 - bOff)) := by rw [Nat.pow_add, Nat.pow_add]
      _ = 2 ^ bOff * (32 * 2 ^ (27 - bOff)) := rfl
  have hmod : (k / 2 ^ (32 * wIdx)) % 2 ^ 32 / 2 ^ bOff % 32 =
      (k / 2 ^ (32 * wIdx)) / 2 ^ bOff % 32 := by
    let x := k / 2 ^ (32 * wIdx)
    have hq : x = 2 ^ 32 * (x / 2 ^ 32) + x % 2 ^ 32 := (Nat.div_add_mod x (2 ^ 32)).symm
    have hdiv : x / 2 ^ bOff = 32 * 2 ^ (27 - bOff) * (x / 2 ^ 32) + x % 2 ^ 32 / 2 ^ bOff := by
      calc x / 2 ^ bOff
          = (x % 2 ^ 32 + 2 ^ bOff * (32 * 2 ^ (27 - bOff) * (x / 2 ^ 32))) / 2 ^ bOff := by
            rw [Nat.add_comm, ← Nat.mul_assoc, ← hpow, ← hq]
        _ = x % 2 ^ 32 / 2 ^ bOff + 32 * 2 ^ (27 - bOff) * (x / 2 ^ 32) :=
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))
        _ = 32 * 2 ^ (27 - bOff) * (x / 2 ^ 32) + x % 2 ^ 32 / 2 ^ bOff := Nat.add_comm _ _
    change x % 2 ^ 32 / 2 ^ bOff % 32 = x / 2 ^ bOff % 32
    rw [hdiv, Nat.mul_assoc, Nat.mul_add_mod]
  rw [hmod, Nat.div_div_eq_div_mul, ← Nat.pow_add, hpos,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 32 < 2 ^ 32))]

private theorem c0_booth_gt27_bits (k win : Nat) (hw : 1 ≤ win) (hb : (4 * win - 1) % 32 > 27) :
    let pos := 4 * win - 1
    let wIdx := pos / 32
    let bOff := pos % 32
    (((limb32 k wIdx >>> bOff) ||| (limb32 k (wIdx + 1) <<< (32 - bOff))) &&& 31#32) =
      BitVec.ofNat 32 (boothWin5 k win) := by
  dsimp only
  unfold boothWin5 limb32
  have hne : win ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  let pos := 4 * win - 1
  let wIdx := pos / 32
  let bOff := pos % 32
  have hb31 : bOff = 31 := by omega
  have hpos : 32 * wIdx + 31 = pos := by omega
  have hpos1 : 32 * (wIdx + 1) = pos + 1 := by omega
  change (((BitVec.ofNat 32 (k / 2 ^ (32 * wIdx)) >>> bOff) |||
    (BitVec.ofNat 32 (k / 2 ^ (32 * (wIdx + 1))) <<< (32 - bOff))) &&& 31#32) =
    BitVec.ofNat 32 ((k / 2 ^ pos) % 32)
  rw [hb31]
  have hsub : 32 - 31 = 1 := rfl
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5]
  let lo := (k / 2 ^ (32 * wIdx)) % 2 ^ 32 / 2 ^ 31
  let hi := (k / 2 ^ (32 * (wIdx + 1))) % 2 ^ 32 * 2 % 2 ^ 32
  have hlo : lo = (k / 2 ^ pos) % 2 := by
    dsimp only [lo]
    have hpow : 2 ^ 32 = 2 ^ 31 * 2 := by decide
    have hq : k / 2 ^ (32 * wIdx) = 2 ^ 32 * (k / 2 ^ (32 * wIdx) / 2 ^ 32) +
        (k / 2 ^ (32 * wIdx)) % 2 ^ 32 := (Nat.div_add_mod _ _).symm
    have hd : k / 2 ^ (32 * wIdx) / 2 ^ 31 =
        2 * (k / 2 ^ (32 * wIdx) / 2 ^ 32) + (k / 2 ^ (32 * wIdx)) % 2 ^ 32 / 2 ^ 31 := by
      calc k / 2 ^ (32 * wIdx) / 2 ^ 31
          = ((k / 2 ^ (32 * wIdx)) % 2 ^ 32 +
              2 ^ 31 * (2 * (k / 2 ^ (32 * wIdx) / 2 ^ 32))) / 2 ^ 31 := by
            rw [Nat.add_comm, ← Nat.mul_assoc, ← hpow, ← hq]
        _ = (k / 2 ^ (32 * wIdx)) % 2 ^ 32 / 2 ^ 31 + 2 * (k / 2 ^ (32 * wIdx) / 2 ^ 32) :=
            Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 31)
        _ = 2 * (k / 2 ^ (32 * wIdx) / 2 ^ 32) + (k / 2 ^ (32 * wIdx)) % 2 ^ 32 / 2 ^ 31 :=
            Nat.add_comm _ _
    have hlt : (k / 2 ^ (32 * wIdx)) % 2 ^ 32 / 2 ^ 31 < 2 := by
      have := Nat.mod_lt (k / 2 ^ (32 * wIdx)) (by decide : 0 < 2 ^ 32); omega
    rw [← hpos, Nat.pow_add, ← Nat.div_div_eq_div_mul, hd, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hlt]
  have hhi : hi % 32 = 2 * ((k / 2 ^ (pos + 1)) % 16) := by
    dsimp only [hi]
    rw [hpos1]
    omega
  have hor : (lo ||| hi) % 32 = lo + hi % 32 := by
    have hloLt : lo < 2 := by omega
    have heven : (hi % 32) % 2 = 0 := by dsimp only [hi]; omega
    have hfin : ∀ a b : Fin 32, a.val < 2 → b.val % 2 = 0 → (a.val ||| b.val) = a.val + b.val := by
      decide
    have hmod5 : (lo ||| hi) % 32 = lo % 32 ||| hi % 32 := by
      simpa using (Nat.or_mod_two_pow (a := lo) (b := hi) (n := 5))
    rw [hmod5, Nat.mod_eq_of_lt (by omega : lo < 32)]
    exact hfin ⟨lo, by omega⟩ ⟨hi % 32, Nat.mod_lt _ (by decide)⟩ hloLt heven
  change (lo ||| hi) % 32 = (k / 2 ^ pos) % 32 % 2 ^ 32
  rw [hor, hlo, hhi]
  have hsplit : (k / 2 ^ pos) % 32 = (k / 2 ^ pos) % 2 + 2 * ((k / 2 ^ (pos + 1)) % 16) := by
    have : k / 2 ^ (pos + 1) = (k / 2 ^ pos) / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [this]; omega
  rw [← hsplit,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 32 < 2 ^ 32))]

private theorem c0_booth_recode_bits (w5 : Nat) (hw : w5 < 32) :
    let a3 := BitVec.ofNat 32 w5
    let a4 := a3 >>> 4
    let a5 := 0#32 - a4
    let t0 := (((31#32 - a3) ^^^ a3) &&& a5)
    let a3' := ((a3 ^^^ t0) + 1#32) >>> 1
    let zq := 0#32 - (if a3'.ult 1#32 = true then 1#32 else 0#32)
    a4 = BitVec.ofNat 32 (boothSign w5) ∧
    a3' = BitVec.ofNat 32 (boothMag w5) ∧
    zq = (if boothMag w5 = 0 then 0xffffffff#32 else 0#32) := by
  have hfin : ∀ i : Fin 32,
      let a3 := BitVec.ofNat 32 i.val
      let a4 := a3 >>> 4
      let a5 := 0#32 - a4
      let t0 := (((31#32 - a3) ^^^ a3) &&& a5)
      let a3' := ((a3 ^^^ t0) + 1#32) >>> 1
      let zq := 0#32 - (if a3'.ult 1#32 = true then 1#32 else 0#32)
      a4 = BitVec.ofNat 32 (boothSign i.val) ∧
      a3' = BitVec.ofNat 32 (boothMag i.val) ∧
      zq = (if boothMag i.val = 0 then 0xffffffff#32 else 0#32) := by decide
  exact hfin ⟨w5, hw⟩

/-! ## 3. Booth Window Extraction (`0x021a..0x025a`) & Table Scan (`0x029e..0x02bc`) -/

private theorem bv32_toInt_ofNat_lt (n : Nat) (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hn : (BitVec.ofNat 32 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  rw [hn]
  simp only [show 2 * n < 2 ^ 32 by omega, ↓reduceIte]

private theorem c0_bv32_dec_eq (cnt : Nat) (h1 : 1 ≤ cnt) (h4 : cnt ≤ 4) :
    BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) := by
  have hc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem c0_bv32_pos_eq (win : Nat) (h1 : 1 ≤ win) (h64 : win < 64) :
    (BitVec.ofNat 32 win <<< 2) + 0xffffffff#32 = BitVec.ofNat 32 (4 * win - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : win < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : win * 2 ^ 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 4 * win - 1 < 2 ^ 32)]
  have hff : (4294967295 : Nat) % 2 ^ 32 = 2 ^ 32 - 1 := by decide +kernel
  rw [hff, show win * 2 ^ 2 + (2 ^ 32 - 1) = (4 * win - 1) + 2 ^ 32 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 4 * win - 1 < 2 ^ 32)]

private theorem c0_bv32_div32_eq (pos : Nat) (h : pos < 256) :
    (BitVec.ofNat 32 pos).ushiftRight 5 = BitVec.ofNat 32 (pos / 32) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 32 pos >>> 5).toNat = (BitVec.ofNat 32 (pos / 32)).toNat
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem c0_bv32_mod32_eq (pos : Nat) (h : pos < 256) :
    BitVec.ofNat 32 pos &&& 31#32 = BitVec.ofNat 32 (pos % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5]; omega

private theorem c0_bv32_mul4_eq (wIdx : Nat) (h : wIdx < 8) :
    (BitVec.ofNat 32 wIdx <<< 2) = BitVec.ofNat 32 (4 * wIdx) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : wIdx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : wIdx * 2 ^ 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 4 * wIdx < 2 ^ 32)]
  omega

private theorem c0_bv32_kaddr_nat (wIdx : Nat) (h : wIdx < 8) :
    (c0K + BitVec.ofNat 32 (4 * wIdx)).toNat = 0x0f00 + 4 * wIdx := by
  unfold c0K
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (by omega : 4 * wIdx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0f00 + 4 * wIdx < 2 ^ 32)]

private theorem c0_bv32_kaddr_ex (wIdx : Nat) (h : wIdx < 8) :
    BitVec.extractLsb' 2 10 (c0K + BitVec.ofNat 32 (4 * wIdx)) = BitVec.ofNat 10 (960 + wIdx) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, c0_bv32_kaddr_nat wIdx h,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem c0_bv32_kaddr4_nat (wIdx : Nat) (h : wIdx < 7) :
    (c0K + BitVec.ofNat 32 (4 * wIdx) + 4#32).toNat = 0x0f00 + 4 * wIdx + 4 := by
  rw [BitVec.toNat_add, c0_bv32_kaddr_nat wIdx (by omega), BitVec.toNat_ofNat]; omega

private theorem c0_bv32_kaddr4_ex (wIdx : Nat) (h : wIdx < 7) :
    BitVec.extractLsb' 2 10 (c0K + BitVec.ofNat 32 (4 * wIdx) + 4#32) =
      BitVec.ofNat 10 (960 + (wIdx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, c0_bv32_kaddr4_nat wIdx h,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem c0_booth_win0_exec (k : Nat) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0220#32) (hsp : c₀.regs.get .sp = c0Sp) (ha0 : c₀.regs.get .a0 = 0xffffffff#32)
    (hk : (imemReadFe8 im₀ c0K).val = k) :
    CoreObsIoExec 0
      [(0x0220#32, none, .pure), (0x0224#32, some (false, c0K, 4), .pure),
       (0x0228#32, none, .pure), (0x022a#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = 0x025a#32 ∧ c'.regs.get .sp = c0Sp ∧
        (c'.regs.get .a3 &&& 31#32) = BitVec.ofNat 32 (boothWin5 k 0)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0220#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have ha00 : r₀.a0 = 0xffffffff#32 := ha0
  have hbr := branchS_exec c0_dbl1_parts.2.1 r₀ im₀
    (coreImemLoaded_of_imemMatchesImage 0 him) (taken := false) (nextPc := 0x0224)
    (by dsimp only [SRegs.get]; rw [ha00]; decide +kernel) (by decide +kernel)
  change CoreObsIoExec 0 ([(0x0220#32, none, .pure)] ++
    [(0x0224#32, some (false, c0K, 4), .pure), (0x0228#32, none, .pure),
     (0x022a#32, none, .pure)]) _ _
  refine (hbr.conseq (fun c im (h : c = c₀ ∧ im = im₀) => ⟨h.1.trans hc0.symm, h.2⟩)
    fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2 him2
  change CoreObsIoExec 0 ([(0x0224#32, some (false, c0K, 4), .pure),
    (0x0228#32, none, .pure)] ++ [(0x022a#32, none, .pure)]) _ _
  have hb2 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.1 r₀ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0224, Mini4PreS, SRegs.get, hsp0, isLocalWordAddr]
      decide +kernel)).1
  have h1s : (1 : Int64).toBitVec.toNat = 1 := by decide +kernel
  have h288 : c0Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c0K := by decide +kernel
  dsimp only [evalSLBlock4S, c0B_0224, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp0, h288, show BitVec.extractLsb' 2 10 c0K = BitVec.ofNat 10 960 by decide +kernel,
    c0_readWord_k hk 0 (by decide), h1s] at hb2
  refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  have hj := jal0S_exec c0_dbl1_parts.2.2.1 { r₀ with sp := c0Sp, a3 := limb32 k 0 <<< 1 } im₃
    (coreImemLoaded_of_imemMatchesImage 0 him) (tgtPc := 0x025a) (by decide +kernel)
  refine hj.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨rfl, him, rfl, rfl, rfl, rfl, c0_booth_win0_bits k⟩

private theorem c0_booth_gt27_exec (win k : Nat) (hwin1 : 1 ≤ win) (hwin : win < 64)
    (hgt : (4 * win - 1) % 32 > 27) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0242#32) (hsp : c₀.regs.get .sp = c0Sp)
    (ha3 : c₀.regs.get .a3 = limb32 k ((4 * win - 1) / 32) >>> ((4 * win - 1) % 32))
    (ha4 : c₀.regs.get .a4 = c0K + BitVec.ofNat 32 (4 * ((4 * win - 1) / 32)))
    (ha5 : c₀.regs.get .a5 = BitVec.ofNat 32 ((4 * win - 1) % 32))
    (ht0 : c₀.regs.get .t0 = 27#32) (hk : (imemReadFe8 im₀ c0K).val = k) :
    let wIdx := (4 * win - 1) / 32
    CoreObsIoExec 0
      [(0x0242#32, none, .pure),
       (0x0246#32, some (false, c0K + BitVec.ofNat 32 (4 * wIdx) + 4#32, 4), .pure),
       (0x024a#32, none, .pure), (0x024e#32, none, .pure),
       (0x0252#32, none, .pure), (0x0256#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = 0x025a#32 ∧ c'.regs.get .sp = c0Sp ∧
        (c'.regs.get .a3 &&& 31#32) = BitVec.ofNat 32 (boothWin5 k win)) := by
  let wIdx := (4 * win - 1) / 32
  let bOff := (4 * win - 1) % 32
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0242#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have ha30 : r₀.a3 = limb32 k wIdx >>> bOff := ha3
  have ha40 : r₀.a4 = c0K + BitVec.ofNat 32 (4 * wIdx) := ha4
  have ha50 : r₀.a5 = BitVec.ofNat 32 bOff := ha5
  have ht00 : r₀.t0 = 27#32 := ht0
  have hb31 : bOff = 31 := by omega
  have hntk : evalBrCond 3 27#32 (BitVec.ofNat 32 bOff) = false := by rw [hb31]; decide +kernel
  have hbr2 := branchS_exec c0_dbl1_parts.2.2.2.1 r₀ im₀
    (coreImemLoaded_of_imemMatchesImage 0 him) (taken := false) (nextPc := 0x0246)
    (by dsimp only [SRegs.get]; rw [ht00, ha50]; exact hntk) (by decide +kernel)
  change CoreObsIoExec 0 ([(0x0242#32, none, .pure)] ++
    [(0x0246#32, some (false, c0K + BitVec.ofNat 32 (4 * wIdx) + 4#32, 4), .pure),
     (0x024a#32, none, .pure), (0x024e#32, none, .pure),
     (0x0252#32, none, .pure), (0x0256#32, none, .pure)]) _ _
  refine (hbr2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4 him4
  have hw1Lt : wIdx + 1 < 8 := by omega
  have h4i : BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 := by decide +kernel
  have h32i : 0#32 + BitVec.setWidth 32 (32 : Int64).toBitVec = 32#32 := by decide +kernel
  have haddr4Nat : (c0K + BitVec.ofNat 32 (4 * wIdx) + 4#32).toNat = 0x0f00 + 4 * wIdx + 4 :=
    c0_bv32_kaddr4_nat wIdx (by omega)
  have hsh : (32#32 - BitVec.ofNat 32 bOff).toNat % 32 = 32 - bOff := by
    rw [hb31]; decide +kernel
  have hsllEq : ∀ (x : BitVec 32), x <<< ((32#32 - BitVec.ofNat 32 bOff).toNat % 32) =
      x <<< (32 - bOff) := fun x => by rw [hsh]
  have hb4 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.1 r₀ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0246, Mini4PreS, SRegs.get, ha40, h4i,
        isLocalWordAddr, and_true]
      rw [haddr4Nat]
      exact ⟨by omega, by omega⟩)).1
  have haddr4Ex : BitVec.extractLsb' 2 10 (c0K + BitVec.ofNat 32 (4 * wIdx) + 4#32) =
      BitVec.ofNat 10 (960 + (wIdx + 1)) :=
    c0_bv32_kaddr4_ex wIdx (by omega)
  dsimp only [evalSLBlock4S, c0B_0246, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb4
  rw [ha40, ha50, ha30, h4i, h32i, haddr4Ex, c0_readWord_k hk (wIdx + 1) hw1Lt, hsllEq] at hb4
  refine hb4.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨rfl, him, rfl, rfl, rfl, hsp0, c0_booth_gt27_bits k win hwin1 hgt⟩

private theorem c0_booth_extract_exec (win k : Nat) (hwin : win < 64)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x021a#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 win)
    (hk : (imemReadFe8 im₀ c0K).val = k) :
    CoreObsIoExec 0 (c0BoothExtractTrace win)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = 0x025a#32 ∧ c'.regs.get .sp = c0Sp ∧
        (c'.regs.get .a3 &&& 31#32) = BitVec.ofNat 32 (boothWin5 k win)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x021a#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_021a, Mini4PreS, SRegs.get, hsp0, isLocalWordAddr]
      decide +kernel)).1
  have h2s : (2 : Int64).toBitVec.toNat = 2 := by decide +kernel
  have h8a : c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr := by decide +kernel
  dsimp only [evalSLBlock4S, c0B_021a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, h8a, show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel,
    hiter, h2s, bv32_neg1_i64] at hb0
  unfold c0BoothExtractTrace
  by_cases hw0 : win = 0
  · subst hw0
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    have hneg : (BitVec.ofNat 32 0 <<< 2) + 0xffffffff#32 = 0xffffffff#32 := by decide +kernel
    rw [hneg] at hb0
    refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
    subst hc1 him1
    exact c0_booth_win0_exec k
      (c₀ :=
        { r₀ with
          sp := c0Sp,
          a0 := 0xffffffff#32 }.toCore (BitVec.ofNat 32 (0x021a + 2 + 2 + 2)))
      him rfl rfl (by change BitVec.ofNat 32 (0x021a + 2 + 2 + 2) = 0x0220#32; decide +kernel)
      rfl rfl hk
  · simp only [hw0, ↓reduceIte, List.cons_append, List.nil_append]
    let pos := 4 * win - 1
    let wIdx := pos / 32
    let bOff := pos % 32
    have hposEq : (BitVec.ofNat 32 win <<< 2) + 0xffffffff#32 = BitVec.ofNat 32 pos :=
      c0_bv32_pos_eq win (by omega) hwin
    rw [hposEq] at hb0
    have hge0 : evalBrCond 3 (BitVec.ofNat 32 pos) 0#32 = true := by
      simp only [evalBrCond, BitVec.slt, bv32_toInt_ofNat_lt pos (by omega),
        bv32_toInt_ofNat_lt 0 (by decide +kernel), Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
    subst hc1 him1
    have hbr := branchS_exec c0_dbl1_parts.2.1 { r₀ with sp := c0Sp, a0 := BitVec.ofNat 32 pos } im₁
      (coreImemLoaded_of_imemMatchesImage 0 him) (taken := true) (nextPc := 0x022c)
      hge0 (by decide +kernel)
    refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2 him2
    have h5s : (5 : Int64).toBitVec.toNat = 5 := by decide +kernel
    have h31i : BitVec.setWidth 32 (31 : Int64).toBitVec = 31#32 := by decide +kernel
    have h288 : c0Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c0K := by decide +kernel
    have h27 : 0#32 + BitVec.setWidth 32 (27 : Int64).toBitVec = 27#32 := by decide +kernel
    have hdiv : (BitVec.ofNat 32 pos).ushiftRight 5 = BitVec.ofNat 32 wIdx :=
      c0_bv32_div32_eq pos (by omega)
    have hmod : BitVec.ofNat 32 pos &&& 31#32 = BitVec.ofNat 32 bOff :=
      c0_bv32_mod32_eq pos (by omega)
    have hsh2 : (BitVec.ofNat 32 wIdx <<< 2) = BitVec.ofNat 32 (4 * wIdx) :=
      c0_bv32_mul4_eq wIdx (by omega)
    have haddr : (BitVec.ofNat 32 wIdx <<< 2) + c0K = c0K + BitVec.ofNat 32 (4 * wIdx) := by
      rw [hsh2, BitVec.add_comm]
    have haddrNat : (c0K + BitVec.ofNat 32 (4 * wIdx)).toNat = 0x0f00 + 4 * wIdx :=
      c0_bv32_kaddr_nat wIdx (by omega)
    have haddrEx : BitVec.extractLsb' 2 10 (c0K + BitVec.ofNat 32 (4 * wIdx)) =
        BitVec.ofNat 10 (960 + wIdx) :=
      c0_bv32_kaddr_ex wIdx (by omega)
    have hwIdxLt : wIdx < 8 := by omega
    have h0i : BitVec.setWidth 32 (0 : Int64).toBitVec = 0#32 := by decide +kernel
    have hb2 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.1
      { r₀ with sp := c0Sp, a0 := BitVec.ofNat 32 pos } im₂ []
      (coreImemLoaded_of_imemMatchesImage 0 him) (by
        simp only [SLBlock4PreS, c0B_022c, Mini4PreS, execMini4S, evalImmOp4, evalBinOp4,
          SRegs.get, SRegs.set, h5s, h2s, h288, h0i, hdiv, haddr, BitVec.add_zero,
          isLocalWordAddr, and_true, true_and]
        rw [haddrNat]
        exact ⟨by omega, by omega⟩)).1
    have hbOffShift : (BitVec.ofNat 32 bOff).toNat % 32 = bOff := by
      simp only [BitVec.toNat_ofNat]; omega
    have hsrlEq : ∀ (x : BitVec 32), x.ushiftRight ((BitVec.ofNat 32 bOff).toNat % 32) =
        x >>> bOff := fun x => by rw [hbOffShift]; rfl
    dsimp only [evalSLBlock4S, c0B_022c, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb2
    rw [h5s, h2s, h31i, h288, h27, h0i, hdiv, hmod, haddr, BitVec.add_zero,
      haddrEx, c0_readWord_k hk wIdx hwIdxLt, hsrlEq] at hb2
    refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3 him3
    let r₃ : SRegs :=
      { r₀ with sp := c0Sp, a0 := BitVec.ofNat 32 pos, a2 := c0K,
                a3 := limb32 k wIdx >>> bOff, a4 := c0K + BitVec.ofNat 32 (4 * wIdx),
                a5 := BitVec.ofNat 32 bOff, t0 := 27#32 }
    by_cases hgt : bOff > 27
    · simp only [bOff, pos] at hgt
      simp only [hgt, ↓reduceIte]
      exact c0_booth_gt27_exec win k (by omega) hwin hgt (c₀ := r₃.toCore 0x0242#32)
        him rfl rfl rfl rfl rfl rfl rfl rfl hk
    · simp only [bOff, pos] at hgt
      simp only [hgt, ↓reduceIte]
      have htk : evalBrCond 3 27#32 (BitVec.ofNat 32 bOff) = true := by
        simp only [evalBrCond, BitVec.slt, bv32_toInt_ofNat_lt 27 (by decide +kernel),
          bv32_toInt_ofNat_lt bOff (by omega), Bool.not_eq_true', decide_eq_false_iff_not]
        omega
      have hbr2 := branchS_exec c0_dbl1_parts.2.2.2.1 r₃ im₃
        (coreImemLoaded_of_imemMatchesImage 0 him) (taken := true) (nextPc := 0x025a)
        htk (by decide +kernel)
      refine hbr2.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
      subst hc' him'
      exact ⟨rfl, him, rfl, rfl, rfl, rfl, c0_booth_le27_bits k win (by omega) (by omega)⟩

private theorem c0_tbl_scan_loop_exec (mag : Nat) (tblX : Nat → Nat) (hmag : mag ≤ 8) :
    ∀ (rem j accVal : Nat) {c₀ : BioCoreState} {im₀ : Imem},
      j + rem = 8 → rem > 0 →
      ImemMatchesImage im₀ (imgOfCore 0) →
      c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0x029e#32 →
      c₀.regs.get .sp = c0Sp →
      c₀.regs.get .s0 = BitVec.ofNat 32 (j + 1) →
      c₀.regs.get .s1 = c0TblX j →
      c₀.regs.get .gp = BitVec.ofNat 32 mag →
      (∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = tblX i) →
      (imemReadFe8 im₀ c0Qx).val = accVal →
      CoreObsIoExec 0 (c0TblScanLoopTrace rem)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x02bc#32 ∧ c'.regs.get .sp = c0Sp ∧
          (imemReadFe8 im' c0Qx).val =
            (if j < mag ∧ mag ≤ 8 then tblX (mag - 1) else accVal) ∧
          imemAgreeOutside im₀ im' 1008 1016)
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, j, accVal, c₀, im₀, hsum, _, him, hnt, hnp, hpc, hsp, hs0, hs1, hgp, htbl, hacc => by
    let r₀ := SRegs.ofCore c₀
    have hc0 : r₀.toCore 0x029e#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
    have hsp0 : r₀.sp = c0Sp := hsp
    have hs00 : r₀.s0 = BitVec.ofNat 32 (j + 1) := hs0
    have hs10 : r₀.s1 = c0TblX j := hs1
    have hgp0 : r₀.gp = BitVec.ofNat 32 mag := hgp
    have hb0 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
      (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_029e, Mini4PreS])).1
    have h1i : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide +kernel
    have h480 : c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx := by decide
    have hmask := c0_scan_mask (j + 1) mag (by omega) (by omega)
    dsimp only [evalSLBlock4S, c0B_029e, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb0
    rw [hsp0, hs00, hs10, hgp0, h1i, h480, BitVec.zero_add, hmask] at hb0
    have hjEq : 7 - rem = j := by omega
    unfold c0TblScanLoopTrace
    simp only [hjEq, List.cons_append, List.nil_append, List.append_assoc]
    refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
    subst hc1 him1
    refine (c0_call_cmov8 c0_dbl1_parts.2.2.2.2.2.2.1 (by decide) (by decide)
      (dst := c0Qx) (src := c0TblX j) (mask := if j + 1 = mag then 0xffffffff#32 else 0#32)
      him rfl rfl rfl rfl rfl rfl rfl
      (by by_cases heq : j + 1 = mag <;> simp [heq])
      c0_stack_qx (by decide)
      ⟨c0_local_of_stack (c0_stack_tblX (by omega)).1, (c0_stack_tblX (by omega)).2⟩
      (.inr (by have := c0_tblX_toNat (i := j) (by omega); change _ ≤ 1008; omega))).trans
      (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hpr2, hval2, hag2⟩ => ?_)
    have hqx2 : (imemReadFe8 im₂ c0Qx).val = if j + 1 = mag then tblX j else accVal := by
      rw [hval2, hacc, htbl j (by omega)]
      by_cases heq : j + 1 = mag <;> simp [heq]
    have hs0_2 : c₂.regs.get .s0 = BitVec.ofNat 32 (j + 1) := hpr2 .s0 (by decide) (by simp)
    have hs1_2 : c₂.regs.get .s1 = c0TblX j := hpr2 .s1 (by decide) (by simp)
    have hgp_2 : c₂.regs.get .gp = BitVec.ofNat 32 mag := hpr2 .gp (by decide) (by simp)
    let r₂ := SRegs.ofCore c₂
    have hc2 : r₂.toCore 0x02b0#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
    have hb2 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
      (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_02b0, Mini4PreS])).1
    have hs1Next : c0TblX j + BitVec.setWidth 32 (32 : Int64).toBitVec = c0TblX (j + 1) := by
      unfold c0TblX
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have h32 : (BitVec.setWidth 32 (32 : Int64).toBitVec).toNat = 32 := by decide +kernel
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h32]; omega
    have hs0Next : BitVec.ofNat 32 (j + 1) + 1#32 = BitVec.ofNat 32 (j + 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h9 : 0#32 + BitVec.setWidth 32 (9 : Int64).toBitVec = 9#32 := by decide
    have hs02' : r₂.s0 = BitVec.ofNat 32 (j + 1) := hs0_2
    have hs12' : r₂.s1 = c0TblX j := hs1_2
    dsimp only [evalSLBlock4S, c0B_02b0, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb2
    rw [hs02', hs12', h1i, hs1Next, hs0Next, h9] at hb2
    refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3; rw [him3]
    cases rem with
    | zero =>
      have hj7 : j = 7 := by omega
      subst hj7
      have hbr := branchS_exec c0_dbl1_parts.2.2.2.2.2.2.2.1
        { r₂ with s1 := c0TblX (7 + 1), s0 := BitVec.ofNat 32 (7 + 2), a3 := 9#32 } im₂
        (coreImemLoaded_of_imemMatchesImage 0 him2) (taken := false) (nextPc := 0x02bc)
        (by dsimp only [SRegs.get]; decide) (by decide)
      refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
      subst hc' him'
      refine ⟨him2, rfl, rfl, rfl, hsp2, ?_, hag2⟩
      rw [hqx2]
      by_cases hm8 : mag = 8
      · subst hm8; simp
      · have hne8 : 7 + 1 ≠ mag := by omega
        have hnot : ¬ (7 < mag ∧ mag ≤ 8) := by omega
        simp [hne8, hnot]
    | succ rem' =>
      have htk : evalBrCond 2 (BitVec.ofNat 32 (j + 2)) 9#32 = true := by
        simp only [evalBrCond, BitVec.slt, bv32_toInt_ofNat_lt (j + 2) (by omega),
          bv32_toInt_ofNat_lt 9 (by decide), decide_eq_true_eq]
        omega
      have hbr := branchS_exec c0_dbl1_parts.2.2.2.2.2.2.2.1
        { r₂ with s1 := c0TblX (j + 1), s0 := BitVec.ofNat 32 (j + 2), a3 := 9#32 } im₂
        (coreImemLoaded_of_imemMatchesImage 0 him2) (taken := true) (nextPc := 0x029e)
        htk bv32_neg26_i64
      refine hbr.trans (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
      subst hc4; rw [him4]
      have htbl2 : ∀ i < 8, (imemReadFe8 im₂ (c0TblX i)).val = tblX i := fun i hi => by
        rw [c0_readFe8_of_agree hag2 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
          (.inl (by have := c0_tblX_toNat hi; change (c0TblX i).toNat / 4 + 8 ≤ 1008; omega))]
        exact htbl i hi
      change CoreObsIoExec 0 (c0TblScanLoopTrace (rem' + 1)) _ _
      let r₄ : SRegs :=
        { r₂ with s1 := c0TblX (j + 1), s0 := BitVec.ofNat 32 (j + 2), a3 := 9#32 }
      have hsp4 : (r₄.toCore 0x029e#32).regs.get .sp = c0Sp := hsp2
      have hgp4 : (r₄.toCore 0x029e#32).regs.get .gp = BitVec.ofNat 32 mag := hgp_2
      refine (c0_tbl_scan_loop_exec mag tblX hmag (rem' + 1) (j + 1)
        (if j + 1 = mag then tblX j else accVal) (by omega) (by omega) him2 rfl rfl rfl
        hsp4 rfl rfl hgp4 htbl2 hqx2).conseq (fun _ _ h => h)
        fun c' im' ⟨him', hnt', hnp', hpc', hsp', hqx', hag'⟩ => ?_
      refine ⟨him', hnt', hnp', hpc', hsp', ?_, fun w hw hout =>
        (hag' w hw hout).trans (hag2 w hw hout)⟩
      rw [hqx']
      by_cases h1 : j + 1 = mag
      · subst h1
        have hlt2 : j < j + 1 ∧ j + 1 ≤ 8 := by omega
        simp [hlt2]
      · by_cases h2 : j + 1 < mag ∧ mag ≤ 8
        · have hlt2 : j < mag ∧ mag ≤ 8 := by omega
          simp [h2, hlt2]
        · have hlt2 : ¬ (j < mag ∧ mag ≤ 8) := by omega
          simp [h1, h2, hlt2]

/-! ## 4. `do_dbl_n_c0` Pre-Loop (`0x0214..0x02c4`) & Loop (`0x02c4..0x0314`) -/

private def c0DblPres (im₀ im₁ : Imem) : Prop :=
  ∀ w : Nat, w < 1024 →
    (w = 889 ∨ w = 890 ∨ w = 891 ∨ w = 892 ∨ w = 893 ∨
     (896 ≤ w ∧ w < 968) ∨ (1008 ≤ w ∧ w < 1024)) →
    im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)

private theorem c0DblPres_trans {a b c : Imem} (h1 : c0DblPres a b) (h2 : c0DblPres b c) :
    c0DblPres a c := fun w hw h => (h2 w hw h).trans (h1 w hw h)

private theorem c0_dbl_iter_part1_exec (s : Ecdh4DblStep)
    (haIn : s.aIn < 2 ^ 256) (hdVal : s.dVal < 2 ^ 256)
    (ha2Eq : s.a2 = ecdh4Sqr s.aIn) (hspEq : s.spVal = ecdh4Mul s.dVal s.xIn)
    (hxNew : s.xNew = ecdh4Sub s.a2 (ecdh4Dbl s.spVal))
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02c4#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hx : (imemReadFe8 im₀ c0CurX).val = s.xIn) :
    CoreObsIoExec 0
      ([(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0A (w8OfNat s.aIn) ++
       [(0x02c8#32, none, .pure), (0x02ca#32, none, .pure), (0x02cc#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 c0A 0x02ce#32 ++
       [(0x02ce#32, none, .pure), (0x02d0#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T1 (w8OfNat s.dVal) ++
       [(0x02d2#32, none, .pure), (0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
        (0x02d8#32, none, .pure)] ++
       c0Mul2Trace c0T1 c0T1 c0CurX 0x02dc#32 s.dVal s.xIn ++
       [(0x02dc#32, none, .pure), (0x02de#32, none, .pure), (0x02e0#32, none, .pure)] ++
       feDblTrace 0x0604 c0T2 c0T1 ++
       [(0x02e2#32, none, .pure), (0x02e4#32, none, .pure), (0x02e6#32, none, .pure),
        (0x02e8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T0 c0T2 0x02ea#32)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02ea#32 ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0A).val = s.aIn ∧ (imemReadFe8 im' c0T1).val = s.spVal ∧
        (imemReadFe8 im' c0CurX).val = s.xNew ∧
        (∀ w : Nat, w < 1024 → (w < 868 ∨ (888 ≤ w ∧ w < 968) ∨ 1008 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x02c4#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_02c4, Mini4PreS])).1
  have hsp0 : r₀.sp = c0Sp := hsp
  dsimp only [evalSLBlock4S, c0B_02c4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c0_call_pop8 c0_pop8_f1_cert c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0A) (ws :=
      w8OfNat s.aIn) him rfl rfl rfl rfl rfl (w8_len s.aIn) c0_stack_a (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, haW, hag2⟩ => ?_)
  have ha2 : (imemReadFe8 im₂ c0A).val = s.aIn := c0_readFe8_of_words haW haIn
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x02c8#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_02c8, Mini4PreS])).1
  have hsp2' : r₂.sp = c0Sp := hsp2
  dsimp only [evalSLBlock4S, c0B_02c8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  refine (c0_call_feSqr c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T0) (xPtr := c0A) him2 rfl rfl rfl rfl rfl rfl c0_stack_t0 (by decide)
    ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, ht0_4, hag4⟩ => ?_)
  rw [ha2, ← ha2Eq] at ht0_4
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x02ce#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_02ce, Mini4PreS])).1
  have hsp4' : r₄.sp = c0Sp := hsp4
  dsimp only [evalSLBlock4S, c0B_02ce, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_pop8 c0_pop8_f1_cert c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0T1) (ws := w8OfNat s.dVal)
    him4 rfl rfl rfl rfl rfl (w8_len s.dVal) c0_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hdW, hag6⟩ => ?_)
  have hd6 : (imemReadFe8 im₆ c0T1).val = s.dVal := c0_readFe8_of_words hdW hdVal
  have hx6 : (imemReadFe8 im₆ c0CurX).val = s.xIn := by
    rw [c0_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_two hag4 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)),
      c0_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)), hx]
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x02d2#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_02d2, Mini4PreS])).1
  have hsp6' : r₆.sp = c0Sp := hsp6
  dsimp only [evalSLBlock4S, c0B_02d2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c0_call_feMul2 c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T1) (aPtr := c0T1) (bPtr := c0CurX)
    him6 rfl rfl rfl rfl rfl rfl rfl hd6 hx6 c0_stack_t1 (by decide)
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩
    (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hs8, hag8⟩ => ?_)
  rw [← hspEq] at hs8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x02dc#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_02dc, Mini4PreS])).1
  have hsp8' : r₈.sp = c0Sp := hsp8
  dsimp only [evalSLBlock4S, c0B_02dc, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  refine (c0_call_feDbl c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T2) (xPtr := c0T1) him8 rfl rfl rfl rfl rfl rfl c0_stack_t2 (by decide)
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩ (.inr (.inr (by decide)))).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, h2s10, hag10⟩ => ?_)
  rw [hs8] at h2s10
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x02e2#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r10 im10 [] (coreImemLoaded_of_imemMatchesImage 0 him10)
    (by simp [SLBlock4PreS, c0B_02e2, Mini4PreS])).1
  have hsp10' : r10.sp = c0Sp := hsp10
  dsimp only [evalSLBlock4S, c0B_02e2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  refine (c0_call_feSub c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0CurX) (xPtr := c0T0) (yPtr := c0T2)
    him10 rfl rfl rfl rfl rfl rfl rfl c0_stack_curX (by decide) c0_stack_t0 c0_stack_t2).conseq
    (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hx', hag'⟩ => ?_
  have ht0_10 : (imemReadFe8 im10 c0T0).val = s.a2 := by
    rw [c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_two hag8 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)),
      c0_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)), ht0_4]
  rw [ht0_10, h2s10, ← hxNew] at hx'
  have ha' : (imemReadFe8 im' c0A).val = s.aIn := by
    rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_two hag8 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)),
      c0_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_two hag4 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)), ha2]
  have hs' : (imemReadFe8 im' c0T1).val = s.spVal := by
    rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)), hs8]
  refine ⟨him', hnt', hnp', hpc', hsp', ha', hs', hx', fun w hw hout => ?_⟩
  have h1 := hag' w hw (by change w < 968 ∨ 976 ≤ w; omega)
  have h2 := hag10 w hw (by change w < 1000 ∨ 1008 ≤ w; omega)
  have h3 := hag8 w hw (by omega) (by change w < 992 ∨ 1000 ≤ w; omega)
  have h4 := hag6 w hw (by change w < 992 ∨ 1000 ≤ w; omega)
  have h5 := hag4 w hw (by omega) (by change w < 984 ∨ 992 ≤ w; omega)
  have h6 := hag2 w hw (by change w < 976 ∨ 984 ≤ w; omega)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

private theorem c0_dbl_iter_part2a_exec (b : Fin 3) (s : Ecdh4DblStep)
    (hxNew : s.xNew < 2 ^ 256) (hdX : s.dX = ecdh4Sub s.spVal s.xNew)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02ea#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hs : (imemReadFe8 im₀ c0T1).val = s.spVal) (hx : (imemReadFe8 im₀ c0CurX).val = s.xNew) :
    CoreObsIoExec 0
      ([(0x02ea#32, none, .pure), (0x02ec#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (16#32 <<< bankSh b) ++
       [(0x02ee#32, none, .pure), (0x02f0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat s.xNew) ++
       [(0x02f2#32, none, .pure), (0x02f4#32, none, .pure), (0x02f6#32, none, .pure),
        (0x02f8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x02fa#32)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02fa#32 ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0T2).val = s.dX ∧ imemAgreeOutside im₀ im' 1000 1008) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x02ea#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₀ im₀ [] (coreImemLoaded_of_imemMatchesImage 0 him)
    (by simp [SLBlock4PreS, c0B_02ea, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_02ea, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show 0#32 + BitVec.setWidth 32 (16 : Int64).toBitVec = 16#32 by decide] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c0_call_evWait c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    16#32 b (c0_ev_nz 16#32 b (.inr (.inr (.inl rfl)))) him rfl rfl rfl
      (by exact hsp) rfl hsh).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2Eq, him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  rw [him2Eq]
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x02ee#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂ im₀ [] (coreImemLoaded_of_imemMatchesImage 0 him)
    (by simp [SLBlock4PreS, c0B_02ee, Mini4PreS])).1
  have hsp2' : r₂.sp = c0Sp := hsp2
  dsimp only [evalSLBlock4S, c0B_02ee, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  have hxW : imemReadWords im₀ c0CurX 8 = w8OfNat s.xNew := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hx.trans (fe8OfNat_val s.xNew hxNew).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0CurX) him rfl rfl rfl rfl rfl hxW
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  rw [him4Eq]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x02f2#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₄ im₀ [] (coreImemLoaded_of_imemMatchesImage 0 him)
    (by simp [SLBlock4PreS, c0B_02f2, Mini4PreS])).1
  have hsp4' : r₄.sp = c0Sp := hsp4
  dsimp only [evalSLBlock4S, c0B_02f2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5; rw [him5]
  refine (c0_call_feSub c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (outPtr := c0T2) (xPtr := c0T1) (yPtr := c0CurX)
    him rfl rfl rfl rfl rfl rfl rfl c0_stack_t2 (by decide +kernel)
    c0_stack_t1 c0_stack_curX).conseq (fun _ _ h => h)
    fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hdx6, hag6⟩ => ?_
  rw [hs, hx, ← hdX] at hdx6
  have hag6' : imemAgreeOutside im₀ im₆ 1000 1008 := by
    have ht2 : c0T2.toNat / 4 = 1000 := by decide +kernel
    rw [ht2] at hag6
    exact hag6
  exact ⟨him6, hnt6, hnp6, hpc6, hsp6, hdx6, hag6'⟩

private theorem c0_dbl_iter_part2b_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 4) (hpVal : s.pVal < 2 ^ 256) (hpEq : s.pVal = ecdh4Mul s.aIn s.dX)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02fa#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 cnt)
    (ha : (imemReadFe8 im₀ c0A).val = s.aIn) (hdx : (imemReadFe8 im₀ c0T2).val = s.dX)
    (hx : (imemReadFe8 im₀ c0CurX).val = s.xNew) :
    CoreObsIoExec 0
      ([(0x02fa#32, none, .pure), (0x02fc#32, none, .pure), (0x02fe#32, none, .pure),
        (0x0300#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0A c0T2 0x0304#32 s.aIn s.dX ++
       [(0x0304#32, none, .pure), (0x0306#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat s.pVal) ++
       [(0x0308#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x030a#32, some (false, c0CntAddr, 4), .pure), (0x030c#32, none, .pure),
        (0x030e#32, some (true, c0CntAddr, 4), .pure), (0x0310#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x0312#32 else 0x02c4#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c0CurX).val = s.xNew ∧ c0DblPres im₀ im') := by
  let r₆ := SRegs.ofCore c₀
  have hc6 : r₆.toCore 0x02fa#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb6 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₆ im₀ [] (coreImemLoaded_of_imemMatchesImage 0 him)
    (by simp [SLBlock4PreS, c0B_02fa, Mini4PreS])).1
  have hsp6' : r₆.sp = c0Sp := hsp
  dsimp only [evalSLBlock4S, c0B_02fa, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel] at hb6
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c0_call_feMul2 c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (outPtr := c0T0) (aPtr := c0A) (bPtr := c0T2)
    him rfl rfl rfl rfl rfl rfl rfl ha hdx c0_stack_t0 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩
    ⟨c0_local_of_stack c0_stack_t2.1, c0_stack_t2.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hp8, hag8⟩ => ?_)
  have ht0w : c0T0.toNat / 4 = 984 := by decide +kernel
  rw [ht0w] at hag8
  rw [← hpEq] at hp8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0304#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hb8 :=
    (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₈ im₈ [] (coreImemLoaded_of_imemMatchesImage 0 him8)
    (by simp [SLBlock4PreS, c0B_0304, Mini4PreS])).1
  have hsp8' : r₈.sp = c0Sp := hsp8
  dsimp only [evalSLBlock4S, c0B_0304, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  have hpW : imemReadWords im₈ c0T0 8 = w8OfNat s.pVal := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hp8.trans (fe8OfNat_val s.pVal hpVal).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f0_cert c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T0) him8 rfl rfl rfl rfl rfl hpW
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst him10Eq
  have hsh10 : im10.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag8 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel)), hsh]
  refine (c0_call_evAdv c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) b him10 hnt10 hnp10 hpc10 hsp10 hsh10).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨him11, hnt11, hnp11, hpc11, hsp11, hsh11, hag11⟩ => ?_)
  have hcnt11 : im11.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 cnt := by
    rw [hag11 894 (by decide +kernel) (.inr (by decide +kernel)),
      hag8 894 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel)), hcntW]
  let r11 := SRegs.ofCore c11
  have hc11 : r11.toCore 0x030a#32 = c11 := by rw [← hpc11]; exact SRegs.toCore_ofCore hnt11 hnp11
  have hsp11' : r11.sp = c0Sp := hsp11
  have hcntDec : BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) :=
    c0_bv32_dec_eq cnt hcnt.1 hcnt.2
  have hb11 := (coreObsIoExec_of_slBlock4S
    c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r11 im11 []
    (coreImemLoaded_of_imemMatchesImage 0 him11) (by
      simp only [SLBlock4PreS, c0B_030a, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp11',
        isLocalWordAddr, isCoreStackAddr, coreStackBase]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_030a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb11
  rw [hsp11', show c0Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c0CntAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0CntAddr = BitVec.ofNat 10 894 by decide +kernel,
    hcnt11, bv32_neg1_i64, hcntDec] at hb11
  refine (hb11.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc11.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨hc12, him12⟩ => ?_)
  subst hc12; rw [him12]
  have hag12 := c0_writeWord_agree im11 894 (BitVec.ofNat 32 (cnt - 1)) (by decide +kernel)
  have him12' : ImemMatchesImage (im11.writeWord (BitVec.ofNat 10 894) (BitVec.ofNat 32 (cnt - 1)))
      (imgOfCore 0) := c0_imem_preserve him11 hag12 (by decide +kernel)
  have hsh12 : (im11.writeWord (BitVec.ofNat 10 894) (BitVec.ofNat 32 (cnt - 1))).readWord
      (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hag12 888 (by decide +kernel) (.inl (by decide +kernel)), hsh11]
  have hcnt12 : (im11.writeWord (BitVec.ofNat 10 894) (BitVec.ofNat 32 (cnt - 1))).readWord
      (BitVec.ofNat 10 894) = BitVec.ofNat 32 (cnt - 1) := WordMem.readWord_writeWord_same ..
  have hx12 : (imemReadFe8 (im11.writeWord (BitVec.ofNat 10 894) (BitVec.ofNat 32 (cnt - 1)))
      c0CurX).val = s.xNew := by
    rw [c0_readFe8_of_agree hag12 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag11 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_two hag8 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inl (by decide +kernel)), hx]
  have hpres : c0DblPres im₀ (im11.writeWord (BitVec.ofNat 10 894) (BitVec.ofNat 32 (cnt -
    1))) := by
    intro w hw h
    have h1 := hag12 w hw (by omega)
    have h2 := hag11 w hw (by omega)
    have h3 := hag8 w hw (by omega) (by change w < 984 ∨ 992 ≤ w; omega)
    exact h1.trans (h2.trans h3)
  by_cases h1 : cnt = 1
  · subst h1
    have hbr := branchS_exec c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      { r11 with sp := c0Sp, a0 := BitVec.ofNat 32 (1 - 1) } _
      (coreImemLoaded_of_imemMatchesImage 0 him12') (taken := false) (nextPc := 0x0312)
      (by dsimp only [SRegs.get]; decide +kernel) (by decide +kernel)
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨him12', rfl, rfl, rfl, rfl, hsh12, hcnt12, hx12, hpres⟩
  · have htk : evalBrCond 1 (BitVec.ofNat 32 (cnt - 1)) 0#32 = true := by
      simp only [evalBrCond, bne_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this; omega
    have hbr := branchS_exec c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      { r11 with sp := c0Sp, a0 := BitVec.ofNat 32 (cnt - 1) } _
      (coreImemLoaded_of_imemMatchesImage 0 him12') (taken := true) (nextPc := 0x02c4)
      htk bv32_neg76_i64
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [h1, ↓reduceIte]
    exact ⟨him12', rfl, rfl, rfl, rfl, hsh12, hcnt12, hx12, hpres⟩

private theorem c0_dbl_iter_part2_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (_haIn : s.aIn < 2 ^ 256) (hxNew : s.xNew < 2 ^ 256) (hpVal : s.pVal < 2 ^ 256)
    (hdX : s.dX = ecdh4Sub s.spVal s.xNew) (hpEq : s.pVal = ecdh4Mul s.aIn s.dX)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02ea#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 cnt)
    (ha : (imemReadFe8 im₀ c0A).val = s.aIn) (hs : (imemReadFe8 im₀ c0T1).val = s.spVal)
    (hx : (imemReadFe8 im₀ c0CurX).val = s.xNew) :
    CoreObsIoExec 0
      ([(0x02ea#32, none, .pure), (0x02ec#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (16#32 <<< bankSh b) ++
       [(0x02ee#32, none, .pure), (0x02f0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat s.xNew) ++
       [(0x02f2#32, none, .pure), (0x02f4#32, none, .pure), (0x02f6#32, none, .pure),
        (0x02f8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x02fa#32 ++
       [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure), (0x02fe#32, none, .pure),
        (0x0300#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0A c0T2 0x0304#32 s.aIn s.dX ++
       [(0x0304#32, none, .pure), (0x0306#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat s.pVal) ++
       [(0x0308#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x030a#32, some (false, c0CntAddr, 4), .pure), (0x030c#32, none, .pure),
        (0x030e#32, some (true, c0CntAddr, 4), .pure), (0x0310#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x0312#32 else 0x02c4#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c0CurX).val = s.xNew ∧ c0DblPres im₀ im') := by
  have hspTr :
      ([(0x02ea#32, none, .pure), (0x02ec#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (16#32 <<< bankSh b) ++
       [(0x02ee#32, none, .pure), (0x02f0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat s.xNew) ++
       [(0x02f2#32, none, .pure), (0x02f4#32, none, .pure), (0x02f6#32, none, .pure),
        (0x02f8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x02fa#32 ++
       [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure), (0x02fe#32, none, .pure),
        (0x0300#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0A c0T2 0x0304#32 s.aIn s.dX ++
       [(0x0304#32, none, .pure), (0x0306#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat s.pVal) ++
       [(0x0308#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x030a#32, some (false, c0CntAddr, 4), .pure), (0x030c#32, none, .pure),
        (0x030e#32, some (true, c0CntAddr, 4), .pure), (0x0310#32, none, .pure)]) =
      ([(0x02ea#32, none, .pure), (0x02ec#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (16#32 <<< bankSh b) ++
       [(0x02ee#32, none, .pure), (0x02f0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat s.xNew) ++
       [(0x02f2#32, none, .pure), (0x02f4#32, none, .pure), (0x02f6#32, none, .pure),
        (0x02f8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x02fa#32) ++
      ([(0x02fa#32, none, .pure), (0x02fc#32, none, .pure), (0x02fe#32, none, .pure),
        (0x0300#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0A c0T2 0x0304#32 s.aIn s.dX ++
       [(0x0304#32, none, .pure), (0x0306#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat s.pVal) ++
       [(0x0308#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x030a#32, some (false, c0CntAddr, 4), .pure), (0x030c#32, none, .pure),
        (0x030e#32, some (true, c0CntAddr, 4), .pure), (0x0310#32, none, .pure)]) := by
    simp only [List.append_assoc]
  rw [hspTr]
  refine (c0_dbl_iter_part2a_exec b s hxNew hdX him hnt hnp hpc hsp hsh hs hx).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hdx1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 888 (by decide) (.inl (by decide))).trans hsh
  have hcnt1 : im₁.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 cnt :=
    (hag1 894 (by decide) (.inl (by decide))).trans hcntW
  have ha1 : (imemReadFe8 im₁ c0A).val = s.aIn := by
    rw [c0_readFe8_of_agree hag1 (by decide) (by decide) (.inl (by decide)), ha]
  have hx1 : (imemReadFe8 im₁ c0CurX).val = s.xNew := by
    rw [c0_readFe8_of_agree hag1 (by decide) (by decide) (.inl (by decide)), hx]
  refine (c0_dbl_iter_part2b_exec b s cnt hcnt hpVal hpEq him1 hnt1 hnp1 hpc1 hsp1
    hsh1 hcnt1 ha1 hdx1 hx1).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hcnt', hx', hpr'⟩ =>
    ⟨him', hnt', hnp', hpc', hsp', hsh', hcnt', hx',
      c0DblPres_trans (fun w hw h => hag1 w hw (by omega)) hpr'⟩

private theorem c0_dbl_iter_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (haIn : s.aIn < 2 ^ 256) (hdVal : s.dVal < 2 ^ 256)
    (hxNew : s.xNew < 2 ^ 256) (hpVal : s.pVal < 2 ^ 256)
    (ha2Eq : s.a2 = ecdh4Sqr s.aIn) (hspEq : s.spVal = ecdh4Mul s.dVal s.xIn)
    (hxNewEq : s.xNew = ecdh4Sub s.a2 (ecdh4Dbl s.spVal))
    (hdX : s.dX = ecdh4Sub s.spVal s.xNew) (hpEq : s.pVal = ecdh4Mul s.aIn s.dX)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02c4#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 cnt)
    (hx : (imemReadFe8 im₀ c0CurX).val = s.xIn) :
    CoreObsIoExec 0 (c0DblIterTrace b s)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x0312#32 else 0x02c4#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c0CurX).val = s.xNew ∧ c0DblPres im₀ im') := by
  have htr : c0DblIterTrace b s =
      ([(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0A (w8OfNat s.aIn) ++
       [(0x02c8#32, none, .pure), (0x02ca#32, none, .pure), (0x02cc#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 c0A 0x02ce#32 ++
       [(0x02ce#32, none, .pure), (0x02d0#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T1 (w8OfNat s.dVal) ++
       [(0x02d2#32, none, .pure), (0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
        (0x02d8#32, none, .pure)] ++
       c0Mul2Trace c0T1 c0T1 c0CurX 0x02dc#32 s.dVal s.xIn ++
       [(0x02dc#32, none, .pure), (0x02de#32, none, .pure), (0x02e0#32, none, .pure)] ++
       feDblTrace 0x0604 c0T2 c0T1 ++
       [(0x02e2#32, none, .pure), (0x02e4#32, none, .pure), (0x02e6#32, none, .pure),
        (0x02e8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T0 c0T2 0x02ea#32) ++
      ([(0x02ea#32, none, .pure), (0x02ec#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (16#32 <<< bankSh b) ++
       [(0x02ee#32, none, .pure), (0x02f0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat s.xNew) ++
       [(0x02f2#32, none, .pure), (0x02f4#32, none, .pure), (0x02f6#32, none, .pure),
        (0x02f8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x02fa#32 ++
       [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure), (0x02fe#32, none, .pure),
        (0x0300#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0A c0T2 0x0304#32 s.aIn s.dX ++
       [(0x0304#32, none, .pure), (0x0306#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat s.pVal) ++
       [(0x0308#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x030a#32, some (false, c0CntAddr, 4), .pure), (0x030c#32, none, .pure),
        (0x030e#32, some (true, c0CntAddr, 4), .pure), (0x0310#32, none, .pure)]) := by
    unfold c0DblIterTrace
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c0_dbl_iter_part1_exec s haIn hdVal ha2Eq hspEq hxNewEq
    him hnt hnp hpc hsp hx).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, ha1, hs1, hx1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 888 (by decide) (.inr (.inl (by decide)))).trans hsh
  have hcnt1 : im₁.readWord (BitVec.ofNat 10 894) = BitVec.ofNat 32 cnt :=
    (hag1 894 (by decide) (.inr (.inl (by decide)))).trans hcntW
  refine (c0_dbl_iter_part2_exec b s cnt hcnt haIn hxNew hpVal hdX hpEq
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hcnt1 ha1 hs1 hx1).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hcnt', hx', hpr'⟩ =>
      ⟨him', hnt', hnp', hpc', hsp', hsh', hcnt', hx',
        c0DblPres_trans (fun w hw h => hag1 w hw (by omega)) hpr'⟩

private theorem c0_dbl_pre_scan_exec (b : Fin 3) (win k xIn : Nat) (tblX : Nat → Nat)
    (hwin : win < 64) (hxIn : xIn < 2 ^ 256) (ra : BitVec 32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0214#32) (hsp : c₀.regs.get .sp = c0Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = 4#32) (ha1 : c₀.regs.get .a1 = 1#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 win)
    (hk : (imemReadFe8 im₀ c0K).val = k)
    (htbl : ∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = tblX i)
    (hx : (imemReadFe8 im₀ c0CurX).val = xIn) :
    let w5 := boothWin5 k win
    let mag := boothMag w5
    let sgn := boothSign w5
    let zeroQ := decide (mag = 0)
    let zqW : BitVec 32 := if zeroQ then 0xffffffff#32 else 0#32
    CoreObsIoExec 0
      ([(0x0214#32, some (true, c0RaAddr, 4), .pure),
        (0x0216#32, some (true, c0CntAddr, 4), .pure),
        (0x0218#32, none, .pure)] ++
       c0BoothExtractTrace win ++
       [(0x025a#32, none, .pure), (0x025c#32, none, .pure), (0x0260#32, none, .pure),
        (0x0264#32, none, .pure), (0x0266#32, none, .pure), (0x026a#32, none, .pure),
        (0x026e#32, none, .pure), (0x0272#32, none, .pure), (0x0276#32, none, .pure),
        (0x0278#32, none, .pure), (0x027a#32, none, .pure), (0x027e#32, none, .pure),
        (0x0282#32, some (true, c0ZeroQAddr, 4), .pure),
        (0x0284#32, none, .fifoPush 0 (BitVec.ofNat 32 mag)),
        (0x0286#32, none, .fifoPush 0 (BitVec.ofNat 32 sgn)),
        (0x0288#32, none, .fifoPush 0 zqW),
        (0x028a#32, some (true, c0ZeroPAddr, 4), .pure),
        (0x028c#32, none, .pure), (0x028e#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat xIn) ++
       [(0x0290#32, none, .pure), (0x0292#32, none, .pure), (0x0294#32, none, .pure)] ++
       zeroWTrace 0x0d24#32 c0Qx 0x0298#32 8 ++
       [(0x0298#32, none, .pure), (0x029a#32, none, .pure),
        (0x029c#32, some (false, c0ZeroPAddr, 4), .pure)] ++
       c0TblScanLoopTrace 8 ++
       [(0x02bc#32, none, .pure), (0x02c2#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02c4#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 891) = zqW ∧
        im'.readWord (BitVec.ofNat 10 893) = ra ∧
        im'.readWord (BitVec.ofNat 10 894) = 4#32 ∧
        (imemReadFe8 im' c0CurX).val = xIn ∧
        (imemReadFe8 im' c0Qx).val = (if mag = 0 then 0 else tblX (mag - 1)) ∧
        (∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ (896 ≤ w ∧ w < 968)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let w5 := boothWin5 k win
  let mag := boothMag w5
  let sgn := boothSign w5
  have hw5 : w5 < 32 := by unfold w5 boothWin5; split <;> exact Nat.mod_lt _ (by decide)
  have hmagLe : mag ≤ 8 := boothMag_le_8 w5 hw5
  have hrec := c0_booth_recode_bits w5 hw5
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0214#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have ha00 : r₀.a0 = 4#32 := ha0
  have ha10 : r₀.a1 = 1#32 := ha1
  have hb0 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0214, Mini4PreS, execMini4S, SRegs.get, hsp0,
        isCoreStackAddr, coreStackBase]
      decide)).1
  let im1 := (im₀.writeWord (BitVec.ofNat 10 893) ra).writeWord (BitVec.ofNat 10 894) 4#32
  dsimp only [evalSLBlock4S, c0B_0214, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0, ha00,
    show c0Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c0RaAddr by decide,
    show c0Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c0CntAddr by decide,
    show BitVec.extractLsb' 2 10 c0RaAddr = BitVec.ofNat 10 893 by decide,
    show BitVec.extractLsb' 2 10 c0CntAddr = BitVec.ofNat 10 894 by decide] at hb0
  have hag1 : imemAgreeOutside im₀ im1 893 895 := fun w hw hout =>
    ((c0_writeWord_agree _ 894 4#32 (by decide)) w hw (by omega)).trans
      ((c0_writeWord_agree im₀ 893 ra (by decide)) w hw (by omega))
  have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by decide)
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1 him1Eq
  have hbr := branchS_exec c0_dbl1_parts.1 r₀ im1 (coreImemLoaded_of_imemMatchesImage 0 him1)
    (taken := false) (nextPc := 0x021a) (by simp only [SRegs.get, ha10]; decide) (by decide)
  refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2Eq⟩ => ?_)
  subst hc2 him2Eq
  have hiter1 : im1.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 win :=
    (hag1 890 (by decide) (.inl (by decide))).trans hiter
  have hk1 : (imemReadFe8 im1 c0K).val = k := by
    rw [c0_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hk]
  refine (c0_booth_extract_exec win k hwin him1 rfl rfl rfl (by exact hsp) hiter1 hk1).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3Eq, him3, hnt3, hnp3, hpc3, hsp3, ha3_3⟩ => ?_)
  subst him3Eq
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x025a#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hb3 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.1 r₃ im1 []
    (coreImemLoaded_of_imemMatchesImage 0 him3) (by simp [SLBlock4PreS, c0B_025a, Mini4PreS])).1
  have h31 : BitVec.setWidth 32 (31 : Int64).toBitVec = 31#32 := by decide +kernel
  have h4s : (4 : Int64).toBitVec.toNat = 4 := by decide +kernel
  have h1i : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide +kernel
  have h31z : 0#32 + 31#32 = 31#32 := by decide
  have ha3' : r₃.a3 &&& 31#32 = BitVec.ofNat 32 w5 := ha3_3
  dsimp only [evalSLBlock4S, c0B_025a, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb3
  have hsp3' : r₃.sp = c0Sp := hsp3
  rw [h31, h4s, h1i, h31z, ha3'] at hb3
  refine (hb3.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc3.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4Eq⟩ => ?_)
  subst hc4; rw [him4Eq]
  let a4v := (BitVec.ofNat 32 w5).ushiftRight 4
  let a5v := 0#32 - a4v
  let t0v := ((31#32 - BitVec.ofNat 32 w5) ^^^ BitVec.ofNat 32 w5) &&& a5v
  let a3v := (BitVec.ofNat 32 w5 ^^^ t0v) + 1#32
  have hb4 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.1
    { r₃ with a3 := a3v, a4 := a4v, a5 := a5v, t0 := t0v } im1 []
    (coreImemLoaded_of_imemMatchesImage 0 him3) (by
      simp only [SLBlock4PreS, c0B_0278, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp3',
        isCoreStackAddr, coreStackBase]
      refine ⟨trivial, trivial, trivial, by decide, trivial, trivial, trivial, by decide,
        trivial, trivial⟩)).1
  let zqW : BitVec 32 := if decide (mag = 0) then 0xffffffff#32 else 0#32
  have h1s : (1 : Int64).toBitVec.toNat = 1 := by decide +kernel
  have ha4Eq : a4v = BitVec.ofNat 32 sgn := hrec.1
  have ha3Eq : a3v.ushiftRight 1 = BitVec.ofNat 32 mag := hrec.2.1
  have hzqEq : (0#32 - if (a3v.ushiftRight 1).ult 1#32 = true then 1#32 else 0#32) = zqW :=
    hrec.2.2.trans (by by_cases hm0 : mag = 0 <;> simp [zqW, mag, hm0])
  dsimp only [evalSLBlock4S, c0B_0278, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp3', h1s, h1i, hzqEq, ha4Eq, ha3Eq,
    show c0Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c0ZeroQAddr by decide,
    show c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c0ZeroPAddr by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show BitVec.extractLsb' 2 10 c0ZeroQAddr = BitVec.ofNat 10 891 by decide,
    show BitVec.extractLsb' 2 10 c0ZeroPAddr = BitVec.ofNat 10 892 by decide] at hb4
  let im5 := (im1.writeWord (BitVec.ofNat 10 891) zqW).writeWord (BitVec.ofNat 10 892)
    (BitVec.ofNat 32 mag)
  have hag5 : imemAgreeOutside im1 im5 891 893 := fun w hw hout =>
    ((c0_writeWord_agree _ 892 (BitVec.ofNat 32 mag) (by decide)) w hw (by omega)).trans
      ((c0_writeWord_agree im1 891 zqW (by decide)) w hw (by omega))
  have him5 : ImemMatchesImage im5 (imgOfCore 0) := c0_imem_preserve him3 hag5 (by decide)
  change CoreObsIoExec 0
    ([(0x0278#32, none, .pure), (0x027a#32, none, .pure), (0x027e#32, none, .pure),
      (0x0282#32, some (true, c0ZeroQAddr, 4), .pure),
      (0x0284#32, none, .fifoPush 0 (BitVec.ofNat 32 mag)),
      (0x0286#32, none, .fifoPush 0 (BitVec.ofNat 32 sgn)),
      (0x0288#32, none, .fifoPush 0 zqW),
      (0x028a#32, some (true, c0ZeroPAddr, 4), .pure), (0x028c#32, none, .pure)] ++ _) _ _
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ =>
    ⟨hc.trans (by
      rw [hsp3']
      change { r₃ with sp := c0Sp, a3 := a3v, a4 := a4v, a5 := a5v, t0 := t0v }.toCore 0x0278#32 = _
      rw [ha4Eq]), hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5Eq⟩ => ?_)
  subst hc5 him5Eq
  have hx5 : (imemReadFe8 im5 c0CurX).val = xIn := by
    rw [c0_readFe8_of_agree hag5 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hx]
  have hxW : imemReadWords im5 c0CurX 8 = w8OfNat xIn := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hx5.trans (fe8OfNat_val xIn hxIn).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_dbl1_parts.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0CurX) him5 rfl rfl rfl rfl rfl hxW
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  subst him6Eq
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0290#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.1 r₆ im5 []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_0290, Mini4PreS])).1
  have hsp6' : r₆.sp = c0Sp := hsp6
  dsimp only [evalSLBlock4S, c0B_0290, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide,
    show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c0_call_zeroW c0_dbl1_parts.2.2.2.2.2.1 (by decide) (by decide)
    (dstPtr := c0Qx) him6 rfl rfl rfl rfl rfl rfl c0_stack_qx (by decide)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hqx8, hag8⟩ => ?_)
  have hmag8 : im₈.readWord (BitVec.ofNat 10 892) = BitVec.ofNat 32 mag := by
    rw [hag8 892 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0298#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by
      simp only [SLBlock4PreS, c0B_0298, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp8',
        isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c0B_0298, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show 0#32 + BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 by decide,
    show c0Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c0TblX 0 by decide,
    show c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c0ZeroPAddr by decide,
    show BitVec.extractLsb' 2 10 c0ZeroPAddr = BitVec.ofNat 10 892 by decide, hmag8] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  have hqxw : c0Qx.toNat / 4 = 1008 := by decide +kernel
  rw [hqxw] at hag8
  have htbl8 : ∀ i < 8, (imemReadFe8 im₉ (c0TblX i)).val = tblX i := fun i hi => by
    have hiT := c0_tblX_toNat hi
    rw [c0_readFe8_of_agree hag8 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 (.inl (by omega)),
      c0_readFe8_of_agree hag5 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 (.inr (by omega)),
      c0_readFe8_of_agree hag1 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 (.inr (by omega)),
      htbl i hi]
  refine (c0_tbl_scan_loop_exec mag tblX hmagLe 8 0 0 rfl (by decide) him8 rfl rfl rfl rfl
    rfl rfl rfl htbl8 hqx8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hqx10, hag10⟩ => ?_)
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x02bc#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  refine ((jal0S_exec c0_dbl1_parts.2.2.2.2.2.2.2.2.1 r10 im10
    (coreImemLoaded_of_imemMatchesImage 0 him10) (tgtPc := 0x02c2) (by decide)).conseq
    (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  have hsh10 : im11.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag10 888 (by decide) (.inl (by decide)), hag8 888 (by decide) (.inl (by decide)),
      hag5 888 (by decide) (.inl (by decide)), hag1 888 (by decide) (.inl (by decide)), hsh]
  refine (c0_call_evAdv c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) b
    him10 rfl rfl rfl (by exact hsp10) hsh10).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hag' 891 (by decide) (.inr (by decide)), hag10 891 (by decide) (.inl (by decide)),
      hag8 891 (by decide) (.inl (by decide)),
      (c0_writeWord_agree _ 892 _ (by decide)) 891 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [hag' 893 (by decide) (.inr (by decide)), hag10 893 (by decide) (.inl (by decide)),
      hag8 893 (by decide) (.inl (by decide)), hag5 893 (by decide) (.inr (by decide)),
      (c0_writeWord_agree _ 894 _ (by decide)) 893 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [hag' 894 (by decide) (.inr (by decide)), hag10 894 (by decide) (.inl (by decide)),
      hag8 894 (by decide) (.inl (by decide)), hag5 894 (by decide) (.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)), hx5]
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)), hqx10]
    dsimp only [mag, w5] at hmagLe ⊢
    by_cases hm0 : boothMag (boothWin5 k win) = 0
    · simp [hm0]
    · have : 0 < boothMag (boothWin5 k win) ∧ boothMag (boothWin5 k win) ≤ 8 := by omega
      simp [hm0, this]
  · intro w hw h
    exact (hag' w hw (by omega)).trans ((hag10 w hw (by omega)).trans
      ((hag8 w hw (by omega)).trans ((hag5 w hw (by omega)).trans (hag1 w hw (by omega)))))

private theorem c0_dbl_pre_noscan_exec (b : Fin 3) (xIn : Nat) (hxIn : xIn < 2 ^ 256)
    (ra : BitVec 32) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0214#32) (hsp : c₀.regs.get .sp = c0Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = 1#32) (ha1 : c₀.regs.get .a1 = 0#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hx : (imemReadFe8 im₀ c0CurX).val = xIn) :
    CoreObsIoExec 0
      ([(0x0214#32, some (true, c0RaAddr, 4), .pure),
        (0x0216#32, some (true, c0CntAddr, 4), .pure),
        (0x0218#32, none, .pure),
        (0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat xIn) ++
       [(0x02c2#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02c4#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 893) = ra ∧
        im'.readWord (BitVec.ofNat 10 894) = 1#32 ∧
        (imemReadFe8 im' c0CurX).val = xIn ∧
        (∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ w = 892 ∨
          (896 ≤ w ∧ w < 968) ∨ (1008 ≤ w ∧ w < 1016)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0214#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have ha00 : r₀.a0 = 1#32 := ha0
  have ha10 : r₀.a1 = 0#32 := ha1
  have hb0 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0214, Mini4PreS, execMini4S, SRegs.get, hsp0,
        isCoreStackAddr, coreStackBase]
      decide)).1
  let im1 := (im₀.writeWord (BitVec.ofNat 10 893) ra).writeWord (BitVec.ofNat 10 894) 1#32
  dsimp only [evalSLBlock4S, c0B_0214, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0, ha00,
    show c0Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c0RaAddr by decide,
    show c0Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c0CntAddr by decide,
    show BitVec.extractLsb' 2 10 c0RaAddr = BitVec.ofNat 10 893 by decide,
    show BitVec.extractLsb' 2 10 c0CntAddr = BitVec.ofNat 10 894 by decide] at hb0
  have hag1 : imemAgreeOutside im₀ im1 893 895 := fun w hw hout =>
    ((c0_writeWord_agree _ 894 1#32 (by decide)) w hw (by omega)).trans
      ((c0_writeWord_agree im₀ 893 ra (by decide)) w hw (by omega))
  have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by decide)
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1 him1Eq
  have hbr := branchS_exec c0_dbl1_parts.1 r₀ im1 (coreImemLoaded_of_imemMatchesImage 0 him1)
    (taken := true) (nextPc := 0x02be) (by simp only [SRegs.get, ha10]; decide) (by decide)
  refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2Eq⟩ => ?_)
  subst hc2 him2Eq
  have hb2 := (coreObsIoExec_of_slBlock4S c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im1 []
    (coreImemLoaded_of_imemMatchesImage 0 him1) (by simp [SLBlock4PreS, c0B_02be, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_02be, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb2
  refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  have hx1 : (imemReadFe8 im1 c0CurX).val = xIn := by
    rw [c0_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hx]
  have hxW : imemReadWords im1 c0CurX 8 = w8OfNat xIn := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hx1.trans (fe8OfNat_val xIn hxIn).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_dbl1_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0CurX) him1 rfl rfl rfl rfl rfl hxW
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst him4Eq
  have hsh1 : im1.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 888 (by decide) (.inl (by decide))).trans hsh
  refine (c0_call_evAdv c0_dbl1_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) b
    him4 hnt4 hnp4 hpc4 hsp4 hsh1).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, ?_, ?_, fun w hw h => ?_⟩
  · rw [hag' 893 (by decide) (.inr (by decide)),
      (c0_writeWord_agree _ 894 _ (by decide)) 893 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [hag' 894 (by decide) (.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)), hx1]
  · exact (hag' w hw (by omega)).trans (hag1 w hw (by omega))

private theorem c0_dbl_epilogue_exec (ra : BitVec 32) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0312#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hraW : im₀.readWord (BitVec.ofNat 10 893) = ra) :
    CoreObsIoExec 0
      [(0x0312#32, some (false, c0RaAddr, 4), .pure), (0x0314#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c0Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0312#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S
    c0_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0312, Mini4PreS, SRegs.get, hsp0, isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c0B_0312, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c0RaAddr by decide,
    show BitVec.extractLsb' 2 10 c0RaAddr = BitVec.ofNat 10 893 by decide, hraW] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (retS_exec c0_cert_dbl2 { r₀ with sp := c0Sp, ra := ra } im₀
    (coreImemLoaded_of_imemMatchesImage 0 him)).conseq (fun _ _ h => h)
    fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨rfl, him, rfl, rfl, rfl, rfl⟩

/-- **Core 0 `do_dbl_n_c0` (`scan = true`, `n = 4`)**: extracts 5-bit Booth window `win`, scans
`c0TblX`, executes 4 doubling iterations, and returns to `ra &&& ~~~1#32` at bank `next2Bank3 b`. -/
theorem c0_do_dbl4_exec (b : Fin 3) (win k : Nat) (tblX tblY : Nat → Nat)
    (acc : Ecdh4Acc) (hwin : win < 64) (hacc : AccLt acc) (ra : BitVec 32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0214#32) (hsp : c₀.regs.get .sp = c0Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = 4#32) (ha1 : c₀.regs.get .a1 = 1#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 win)
    (hk : (imemReadFe8 im₀ c0K).val = k)
    (htbl : ∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = tblX i)
    (hx : (imemReadFe8 im₀ c0CurX).val = acc.x) :
    let d4 := mkDbl4 k win tblX tblY acc
    CoreObsIoExec 0
      (c0DblNTrace b true win acc.x d4.mag d4.sgn d4.zeroQ [d4.s0, d4.s1, d4.s2, d4.s3])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 891) = (if d4.zeroQ then 0xffffffff#32 else 0#32) ∧
        (imemReadFe8 im' c0CurX).val = d4.accOut.x ∧
        (imemReadFe8 im' c0Qx).val = d4.qx ∧
        (∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ (896 ≤ w ∧ w < 968)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let d4 := mkDbl4 k win tblX tblY acc
  have hs0 := mkDblStep_lt acc (ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2)
    true hacc (ecdh4Mul_lt _ _)
  have ha0Lt : AccLt (dblStepAcc d4.s0) ∧ d4.s0.aNext < 2 ^ 256 :=
    ⟨⟨hs0.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.2.2.2.1,
      hs0.2.2.2.2.2.1, hs0.2.2.2.2.2.2.1⟩, hs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs1 := mkDblStep_lt (dblStepAcc d4.s0) d4.s0.aNext true ha0Lt.1 ha0Lt.2
  have ha1Lt : AccLt (dblStepAcc d4.s1) ∧ d4.s1.aNext < 2 ^ 256 :=
    ⟨⟨hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.2.2.1,
      hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1⟩, hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs2 := mkDblStep_lt (dblStepAcc d4.s1) d4.s1.aNext true ha1Lt.1 ha1Lt.2
  have ha2Lt : AccLt (dblStepAcc d4.s2) ∧ d4.s2.aNext < 2 ^ 256 :=
    ⟨⟨hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1⟩, hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs3 := mkDblStep_lt (dblStepAcc d4.s2) d4.s2.aNext false ha2Lt.1 ha2Lt.2
  have hnb1 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2 : nextBank3 (next2Bank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have htr : c0DblNTrace b true win acc.x d4.mag d4.sgn d4.zeroQ [d4.s0, d4.s1, d4.s2, d4.s3] =
      ([(0x0214#32, some (true, c0RaAddr, 4), .pure),
        (0x0216#32, some (true, c0CntAddr, 4), .pure),
        (0x0218#32, none, .pure)] ++
       c0BoothExtractTrace win ++
       [(0x025a#32, none, .pure), (0x025c#32, none, .pure), (0x0260#32, none, .pure),
        (0x0264#32, none, .pure), (0x0266#32, none, .pure), (0x026a#32, none, .pure),
        (0x026e#32, none, .pure), (0x0272#32, none, .pure), (0x0276#32, none, .pure),
        (0x0278#32, none, .pure), (0x027a#32, none, .pure), (0x027e#32, none, .pure),
        (0x0282#32, some (true, c0ZeroQAddr, 4), .pure),
        (0x0284#32, none, .fifoPush 0 (BitVec.ofNat 32 d4.mag)),
        (0x0286#32, none, .fifoPush 0 (BitVec.ofNat 32 d4.sgn)),
        (0x0288#32, none, .fifoPush 0 (if d4.zeroQ then 0xffffffff#32 else 0#32)),
        (0x028a#32, some (true, c0ZeroPAddr, 4), .pure),
        (0x028c#32, none, .pure), (0x028e#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat acc.x) ++
       [(0x0290#32, none, .pure), (0x0292#32, none, .pure), (0x0294#32, none, .pure)] ++
       zeroWTrace 0x0d24#32 c0Qx 0x0298#32 8 ++
       [(0x0298#32, none, .pure), (0x029a#32, none, .pure),
        (0x029c#32, some (false, c0ZeroPAddr, 4), .pure)] ++
       c0TblScanLoopTrace 8 ++
       [(0x02bc#32, none, .pure), (0x02c2#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b)) ++
      (c0DblIterTrace (nextBank3 b) d4.s0 ++
       (c0DblIterTrace (next2Bank3 b) d4.s1 ++
        (c0DblIterTrace b d4.s2 ++
         (c0DblIterTrace (nextBank3 b) d4.s3 ++
          [(0x0312#32, some (false, c0RaAddr, 4), .pure), (0x0314#32, none, .pure)])))) := by
    unfold c0DblNTrace
    simp only [c0DblLoopTrace, ↓reduceIte, hnb1, hnb2, List.flatten_cons, List.flatten_nil,
      List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c0_dbl_pre_scan_exec b win k acc.x tblX hwin hacc.1 ra
    him hnt hnp hpc hsp hra ha0 ha1 hsh hiter hk htbl hx).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hzq1, hra1, hcnt1,
      hx1, hqx1, hpr1⟩ => ?_)
  refine (c0_dbl_iter_exec (nextBank3 b) d4.s0 4 (by decide) hs0.2.2.2.1 hs0.2.2.2.2.1
    hs0.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hcnt1 hx1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hcnt2, hx2,
      hpr2⟩ => ?_)
  rw [hnb1] at hsh2
  refine (c0_dbl_iter_exec (next2Bank3 b) d4.s1 3 (by decide) hs1.2.2.2.1 hs1.2.2.2.2.1
    hs1.2.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl
    him2 hnt2 hnp2 hpc2 hsp2 hsh2 hcnt2 hx2).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hcnt3, hx3,
      hpr3⟩ => ?_)
  rw [hnb2] at hsh3
  refine (c0_dbl_iter_exec b d4.s2 2 (by decide) hs2.2.2.2.1 hs2.2.2.2.2.1
    hs2.2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl
    him3 hnt3 hnp3 hpc3 hsp3 hsh3 hcnt3 hx3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hcnt4, hx4,
      hpr4⟩ => ?_)
  refine (c0_dbl_iter_exec (nextBank3 b) d4.s3 1 (by decide) hs3.2.2.2.1 hs3.2.2.2.2.1
    hs3.2.2.2.2.2.2.2.1 hs3.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl
    him4 hnt4 hnp4 hpc4 hsp4 hsh4 hcnt4 hx4).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, _, hx5, hpr5⟩ => ?_)
  rw [hnb1] at hsh5
  have hprAll : c0DblPres im₁ im₅ :=
    c0DblPres_trans hpr2 (c0DblPres_trans hpr3 (c0DblPres_trans hpr4 hpr5))
  have hra5 : im₅.readWord (BitVec.ofNat 10 893) = ra :=
    (hprAll 893 (by decide) (by omega)).trans hra1
  refine (c0_dbl_epilogue_exec ra him5 hnt5 hnp5 hpc5 hsp5 hra5).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  refine ⟨him', hnt', hnp', hpc', hsp', hsh5,
    (hprAll 891 (by decide) (by omega)).trans hzq1, hx5, ?_, fun w hw h =>
      (hprAll w hw (by omega)).trans (hpr1 w hw h)⟩
  rw [c0_readFe8_of_range (p := c0Qx) (by decide) (by decide) (fun j hj =>
    hprAll (c0Qx.toNat / 4 + j) (by change 1008 + j < 1024; omega)
      (by change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (1008 ≤ 1008 + j ∧ 1008 + j < 1024); omega)), hqx1]
  rfl

/-- **Core 0 `do_dbl_n_c0` (`scan = false`, `n = 1`)**: Stage 8 single doubling, preserving
`c0ZeroPAddr` (`892`) and `c0Qx` (`1008..1015`)! -/
theorem c0_do_dbl1_exec (b : Fin 3) (acc : Ecdh4Acc) (a0 : Nat)
    (hacc : AccLt acc) (ha0Lt : a0 < 2 ^ 256) (ra : BitVec 32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0214#32) (hsp : c₀.regs.get .sp = c0Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = 1#32) (ha1 : c₀.regs.get .a1 = 0#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hx : (imemReadFe8 im₀ c0CurX).val = acc.x) :
    let s := mkDblStep acc a0 false
    CoreObsIoExec 0 (c0DblNTrace b false 0 acc.x 0 0 false [s])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        (imemReadFe8 im' c0CurX).val = s.xNew ∧
        (∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ w = 892 ∨
          (896 ≤ w ∧ w < 968) ∨ (1008 ≤ w ∧ w < 1016)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let s := mkDblStep acc a0 false
  have hs := mkDblStep_lt acc a0 false hacc ha0Lt
  have hnb1 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have htr : c0DblNTrace b false 0 acc.x 0 0 false [s] =
      ([(0x0214#32, some (true, c0RaAddr, 4), .pure),
        (0x0216#32, some (true, c0CntAddr, 4), .pure),
        (0x0218#32, none, .pure),
        (0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat acc.x) ++
       [(0x02c2#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b)) ++
      (c0DblIterTrace (nextBank3 b) s ++
       [(0x0312#32, some (false, c0RaAddr, 4), .pure), (0x0314#32, none, .pure)]) := by
    unfold c0DblNTrace
    simp only [c0DblLoopTrace, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c0_dbl_pre_noscan_exec b acc.x hacc.1 ra him hnt hnp hpc hsp hra ha0 ha1 hsh hx).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hra1, hcnt1,
      hx1, hpr1⟩ => ?_)
  refine (c0_dbl_iter_exec (nextBank3 b) s 1 (by decide) hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hcnt1 hx1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, _, hx2, hpr2⟩ => ?_)
  rw [hnb1] at hsh2
  have hra2 : im₂.readWord (BitVec.ofNat 10 893) = ra :=
    (hpr2 893 (by decide) (by omega)).trans hra1
  refine (c0_dbl_epilogue_exec ra him2 hnt2 hnp2 hpc2 hsp2 hra2).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  exact ⟨him', hnt', hnp', hpc', hsp', hsh2, hx2, fun w hw h =>
    (hpr2 w hw (by omega)).trans (hpr1 w hw h)⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
