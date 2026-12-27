/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0Subroutines
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Core 2 FIFO Helpers & Canonical Reduction `fe_freeze` (`X25519_3Bio.Core2Freeze`)

Zero-Kraken-TCB `CoreExec` specifications for Core 2 (`x25519_3core_c2`):
- `.Lc2_pop_x18` (`0x0e26`): pop 8 words from FIFO 2 (`x18`) into `0..28(sp)`.
- `.Lc2_push_x16` (`0x0e3a`): push 8 words from `0..28(sp)` to FIFO 0 (`x16`).
- `fe_freeze` (`0x0e4e`) & `.Lfrz_add` (`0x0e9a`): canonical constant-time reduction modulo
  `p25519 = 2^255 - 19`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Common Core 2 Helpers & BitVec Arithmetic -/

private theorem c2_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c2Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c2Img 2 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 2 ops c im inVals
    CoreExec c2Img 2 evs c im c' im' ∧ c2Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c2Img.decodeSLBlock pc n).isSome = true := by
    rw [hdec]
    rfl
  have hg : (c2Img.decodeSLBlock pc n).get hs = ops := by
    simp [hdec]
  have h := coreExec_of_sl c2Img 2 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h
  exact h

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 :=
  heq ▸ h

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_sub_toNat {a : BitVec 32} {k : Nat} (hk0 : 0 < k) (hk : k ≤ a.toNat)
    (hk32 : k < 2 ^ 32) :
    (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 32)]
  rw [show a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  rw [show n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem bv32_srli31_toNat (x : BitVec 32) :
    (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_strip_top_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : ((x <<< 1).ushiftRight 1).toNat = (x <<< 1).toNat / 2 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h2, h1]
  omega

private theorem bv32_srai31_eq (x : BitVec 32) :
    x.sshiftRight 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have hx := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond]
  split
  · have hlt : x.toNat < 2 ^ 31 := by omega
    simp only [hlt, ↓reduceIte, Int.shiftRight_eq_div_pow]
    rw [show (0#32 : BitVec 32).toInt = 0 from rfl]
    omega
  · have hge : ¬(x.toNat < 2 ^ 31) := by omega
    simp only [hge, ↓reduceIte, Int.shiftRight_eq_div_pow]
    rw [show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]
    omega

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private theorem xor_cmov_sel (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    (a ^^^ ((b ^^^ a) &&& m)) = (if m = 0#32 then a else b) := by
  rcases hm with rfl | rfl <;> grind

private theorem bv32_add_carry_nat (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hadd : (a + b).toNat = a.toNat + b.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
    have hult : (a + b).ult b = false := by
      simp only [BitVec.ult, hadd, decide_eq_false_iff_not]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, hadd]
    omega
  · have hadd : (a + b).toNat = a.toNat + b.toNat - 2 ^ 32 := by
      rw [BitVec.toNat_add]
      omega
    have hult : (a + b).ult b = true := by
      simp only [BitVec.ult, hadd, decide_eq_true_eq]
      omega
    simp only [hult, ↓reduceIte, hadd]
    omega

private theorem readWords_writeWordsList (im : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (hHi : base.toNat + 4 * ws.length ≤ 0x1000) (hAl : base.toNat % 4 = 0) :
    readWords (writeWordsList im base ws) base ws.length = ws ∧
    imemAgreeOutside im (writeWordsList im base ws) (base.toNat / 4) (base.toNat / 4 +
      ws.length) := by
  induction ws generalizing im base with
  | nil =>
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons w rest ih =>
    simp only [List.length_cons] at hHi ⊢
    let im1 := im.writeWord (base.extractLsb' 2 10) w
    have h4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat (by omega)
    have ⟨hR, hA⟩ := ih im1 (base + 4#32) (by rw [h4]; omega) (by rw [h4]; omega)
    have hHead : (writeWordsList im1 (base + 4#32) rest).readWord (base.extractLsb' 2 10) = w := by
      have hOut : (base.extractLsb' 2 10).toNat < (base + 4#32).toNat / 4 ∨
          (base + 4#32).toNat / 4 + rest.length ≤ (base.extractLsb' 2 10).toNat :=
        Or.inl (by rw [addr_wordIdx_toNat (by omega), h4]; omega)
      rw [hA (base.extractLsb' 2 10) hOut]
      exact WordMem.readWord_writeWord_same im _ w
    constructor
    · change (writeWordsList im1 (base + 4#32) rest).readWord (base.extractLsb' 2 10) ::
          readWords (writeWordsList im1 (base + 4#32) rest) (base + 4#32) rest.length = w :: rest
      rw [hHead, hR]
    · intro idx hOut
      have hOut' : idx.toNat < (base + 4#32).toNat / 4 ∨
          (base + 4#32).toNat / 4 + rest.length ≤ idx.toNat := by
        rw [h4]
        omega
      change (writeWordsList im1 (base + 4#32) rest).readWord idx = im.readWord idx
      rw [hA idx hOut']
      apply WordMem.readWord_writeWord_ne
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega)] at h1
      omega

private theorem readWords_congr {im1 im2 : Imem} {base : BitVec 32} {n : Nat}
    (hHi : base.toNat + 4 * n ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (hEq : ∀ idx : BitVec 10, base.toNat / 4 ≤ idx.toNat → idx.toNat < base.toNat / 4 + n →
      im1.readWord idx = im2.readWord idx) :
    readWords im1 base n = readWords im2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : im1.readWord (base.extractLsb' 2 10) = im2.readWord (base.extractLsb' 2 10) :=
      hEq _ (by rw [addr_wordIdx_toNat (by omega)]; omega)
        (by rw [addr_wordIdx_toNat (by omega)]; omega)
    have h4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat (by omega)
    rw [h0, ih (by rw [h4]; omega) (by rw [h4]; omega) (fun idx h1 h2 =>
      hEq idx (by rw [h4] at h1; omega) (by rw [h4] at h2; omega))]

private theorem readWords8_eq (m : Imem) (base : BitVec 32) :
    readWords m base 8 =
      [m.readWord (base.extractLsb' 2 10), m.readWord ((base + 4#32).extractLsb' 2 10),
       m.readWord ((base + 8#32).extractLsb' 2 10), m.readWord ((base + 12#32).extractLsb' 2 10),
       m.readWord ((base + 16#32).extractLsb' 2 10), m.readWord ((base + 20#32).extractLsb' 2 10),
       m.readWord ((base + 24#32).extractLsb' 2 10),
       m.readWord ((base + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem writeWord_ne28 {base : BitVec 32} (hbHi : base.toNat + 32 ≤ 0x1000)
    (hbAl : base.toNat % 4 = 0) (m : Imem) (k v : BitVec 32)
    (hk : k.toNat ≤ 24 ∧ k.toNat % 4 = 0) :
    (m.writeWord ((base + 28#32).extractLsb' 2 10) v).readWord ((base + k).extractLsb' 2 10) =
      m.readWord ((base + k).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h1 := congrArg BitVec.toNat heq
  have hA : (base + 28#32).toNat = base.toNat + 28 := addr_add_toNat (by omega)
  have hB : (base + k).toNat = base.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
  rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hA, hB] at h1
  omega

private theorem stripTop_readWords8_arith (im : Imem) (base : BitVec 32)
    (hbHi : base.toNat + 32 ≤ 0x1000) (hbAl : base.toNat % 4 = 0) :
    let w7 := im.readWord ((base + 28#32).extractLsb' 2 10)
    let im' := im.writeWord ((base + 28#32).extractLsb' 2 10) ((w7 <<< 1).ushiftRight 1)
    limbs32Val (readWords im base 8) =
      limbs32Val (readWords im' base 8) + (w7.ushiftRight 31).toNat * 2 ^ 255 ∧
    limbs32Val (readWords im' base 8) < 2 ^ 255 ∧
    ((limbs32Val (readWords im base 8) < 2 ^ 255) ↔ w7.toNat < 2 ^ 31) := by
  dsimp only
  let w7 := im.readWord ((base + 28#32).extractLsb' 2 10)
  let w7s := (w7 <<< 1).ushiftRight 1
  let im' := im.writeWord ((base + 28#32).extractLsb' 2 10) w7s
  have hIm'W : readWords im' base 8 =
      [im.readWord (base.extractLsb' 2 10), im.readWord ((base + 4#32).extractLsb' 2 10),
       im.readWord ((base + 8#32).extractLsb' 2 10), im.readWord ((base + 12#32).extractLsb' 2 10),
       im.readWord ((base + 16#32).extractLsb' 2 10), im.readWord ((base + 20#32).extractLsb' 2 10),
       im.readWord ((base + 24#32).extractLsb' 2 10), w7s] := by
    rw [readWords8_eq im' base]
    have h0 := writeWord_ne28 hbHi hbAl im 0#32 w7s (by decide)
    rw [BitVec.add_zero] at h0
    simp (disch := decide) only [im', WordMem.readWord_writeWord_same, h0, writeWord_ne28 hbHi hbAl]
  rw [readWords8_eq im base, hIm'W]
  dsimp only [limbs32Val]
  simp only [Nat.mul_zero, Nat.add_zero]
  have hhi := bv32_srli31_toNat w7
  have hlo := bv32_strip_top_toNat w7
  have hw0 := (im.readWord (base.extractLsb' 2 10)).isLt
  have hw1 := (im.readWord ((base + 4#32).extractLsb' 2 10)).isLt
  have hw2 := (im.readWord ((base + 8#32).extractLsb' 2 10)).isLt
  have hw3 := (im.readWord ((base + 12#32).extractLsb' 2 10)).isLt
  have hw4 := (im.readWord ((base + 16#32).extractLsb' 2 10)).isLt
  have hw5 := (im.readWord ((base + 20#32).extractLsb' 2 10)).isLt
  have hw6 := (im.readWord ((base + 24#32).extractLsb' 2 10)).isLt
  have hw7 := w7.isLt
  have hRem : w7.toNat = w7s.toNat + 2 ^ 31 * (w7.ushiftRight 31).toNat := by
    dsimp only [w7s]
    omega
  have hStep : ∀ {a b B : Nat}, a < 2 ^ 32 → b < B → a + 2 ^ 32 * b < 2 ^ 32 * B := by omega
  let lo7 := (im.readWord (base.extractLsb' 2 10)).toNat +
    2 ^ 32 * ((im.readWord ((base + 4#32).extractLsb' 2 10)).toNat +
    2 ^ 32 * ((im.readWord ((base + 8#32).extractLsb' 2 10)).toNat +
    2 ^ 32 * ((im.readWord ((base + 12#32).extractLsb' 2 10)).toNat +
    2 ^ 32 * ((im.readWord ((base + 16#32).extractLsb' 2 10)).toNat +
    2 ^ 32 * ((im.readWord ((base + 20#32).extractLsb' 2 10)).toNat +
    2 ^ 32 * (im.readWord ((base + 24#32).extractLsb' 2 10)).toNat)))))
  have hLo7Lt : lo7 < 2 ^ 224 := by
    have h6 := hStep hw5 hw6
    have h5 := hStep hw4 h6
    have h4 := hStep hw3 h5
    have h3 := hStep hw2 h4
    have h2 := hStep hw1 h3
    have h1 := hStep hw0 h2
    simpa only [lo7, ← Nat.pow_add] using h1
  have hFlat : ∀ (x : Nat),
      (im.readWord (base.extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((base + 4#32).extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((base + 8#32).extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((base + 12#32).extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((base + 16#32).extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((base + 20#32).extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((base + 24#32).extractLsb' 2 10)).toNat + 2 ^ 32 * x)))))) =
      lo7 + 2 ^ 224 * x := by
    intro x
    have hMul : ∀ (c a b : Nat), c * (a + b) = c * a + c * b := Nat.mul_add
    simp only [lo7, hMul, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.pow_add]
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by simp only [← Nat.pow_add]
  rw [hFlat w7.toNat, hFlat w7s.toNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [hRem, Nat.mul_add, ← Nat.mul_assoc, h255, Nat.mul_comm (2 ^ 255), ← Nat.add_assoc]
  · have hLt7 : w7s.toNat < 2 ^ 31 := by
      dsimp only [w7s]
      omega
    have h1 : 2 ^ 224 * w7s.toNat + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 31 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [h255] at h1
    omega
  · constructor
    · intro hlt
      match Nat.lt_or_ge w7.toNat (2 ^ 31) with
      | .inl h => exact h
      | .inr hge =>
        have h1 : 2 ^ 255 ≤ 2 ^ 224 * w7.toNat := by
          rw [← h255]
          exact Nat.mul_le_mul_left _ hge
        omega
    · intro hlt
      change w7.toNat < 2 ^ 31 at hlt
      have h1 : 2 ^ 224 * w7.toNat + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 31 := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [h255] at h1
      omega

@[expose] public section

def c2LocEvs (pcs : List Nat) : List (BitVec 32 × CommEvent) :=
  pcs.map fun pc => (BitVec.ofNat 32 pc, .local)

end

/-! ## 2. Cold-Path FIFO Helpers: `.Lc2_pop_x18` (`0x0e26`) & `.Lc2_push_x16` (`0x0e3a`) -/

private noncomputable def c2PopX18ProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e26, .bin .add .x3 .x0 .x2, 2), (0x0e28, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2PopX18BodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e2a, .fifoPop .x14 2, 2), (0x0e2c, .sw .x14 .x3 0, 4),
   (0x0e30, .imm .addi .x3 .x3 4, 2), (0x0e32, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2PushX16ProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e3a, .bin .add .x3 .x0 .x2, 2), (0x0e3c, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2PushX16BodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e3e, .lw .x14 .x3 0, 4), (0x0e42, .fifoPush 0 .x14, 2),
   (0x0e44, .imm .addi .x3 .x3 4, 2), (0x0e46, .imm .addi .x6 .x6 (-1), 2)]

private theorem c2PopX18Pro_chk : c2Img.decodeSLBlock 0x0e26 2 = some c2PopX18ProOps := by decide
private theorem c2PopX18Body_chk : c2Img.decodeSLBlock 0x0e2a 4 = some c2PopX18BodyOps := by decide
private theorem c2PopX18Br_chk : c2Img.checkBranchAt 0x0e34 1 .x6 .x0 (-10) 4 = true := by decide
private theorem c2PopX18Ret_chk : c2Img.checkRetAt 0x0e38 = true := by decide
private theorem c2PushX16Pro_chk : c2Img.decodeSLBlock 0x0e3a 2 = some c2PushX16ProOps := by decide
private theorem c2PushX16Body_chk : c2Img.decodeSLBlock 0x0e3e 4 = some c2PushX16BodyOps := by
  decide
private theorem c2PushX16Br_chk : c2Img.checkBranchAt 0x0e48 1 .x6 .x0 (-10) 4 = true := by decide
private theorem c2PushX16Ret_chk : c2Img.checkRetAt 0x0e4c = true := by decide

@[expose] public section

def c2PopX18LoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0e2a#32, .pop 2 w), (0x0e2c#32, .local), (0x0e30#32, .local),
     (0x0e32#32, .local), (0x0e34#32, .local)] ++ c2PopX18LoopEvs ws

def c2PopX18Evs (ws : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0e26#32, .local), (0x0e28#32, .local)] ++ c2PopX18LoopEvs ws ++ [(0x0e38#32, .local)]

def c2PushX16LoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0e3e#32, .local), (0x0e42#32, .push 0 w), (0x0e44#32, .local),
     (0x0e46#32, .local), (0x0e48#32, .local)] ++ c2PushX16LoopEvs ws

def c2PushX16Evs (ws : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0e3a#32, .local), (0x0e3c#32, .local)] ++ c2PushX16LoopEvs ws ++ [(0x0e4c#32, .local)]

end

private theorem c2_pop_x18_loop_exec {ra sp x4 x5 x7 x8 x9 x10 x11 x12 x13 x15 x26 x27 : BitVec
    32} :
    ∀ (ws : List (BitVec 32)) (_hne : ws ≠ []) (_hLen : ws.length < 2 ^ 32)
      (im : Imem) (ptr x14 : BitVec 32)
      (_hload : c2Img.Loaded im)
      (_hLo : 0x0F3C ≤ ptr.toNat) (_hHi : ptr.toNat + 4 * ws.length ≤ 0x1000)
      (_hAl : ptr.toNat % 4 = 0),
    ∃ x14',
      CoreExec c2Img 2 (c2PopX18LoopEvs ws)
        ⟨0x0e2a#32, ⟨ra, sp, ptr, x4, x5, BitVec.ofNat 32 ws.length, x7, x8, x9, x10, x11, x12,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0e38#32, ⟨ra, sp, ptr + BitVec.ofNat 32 (4 * ws.length), x4, x5, 0#32, x7, x8, x9,
          x10, x11, x12, x13, x14', x15⟩, x26, x27, false, none⟩
        (writeWordsList im ptr ws) ∧ c2Img.Loaded (writeWordsList im ptr ws) := by
  intro ws
  induction ws with
  | nil => intro hne; exact absurd rfl hne
  | cons w rest ih =>
    intro _ hLen im ptr x14 hload hLo hHi hAl
    simp only [List.length_cons] at hLen hHi ⊢
    have hStk : c2Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp [c2Img]; omega, by omega, hAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0e2a 4 c2PopX18BodyOps c2PopX18Body_chk
      (c := ⟨0x0e2a#32, ⟨ra, sp, ptr, x4, x5, BitVec.ofNat 32 (rest.length + 1), x7, x8, x9,
        x10, x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩)
      (im := im) (inVals := [w]) hload rfl rfl rfl
      (by dsimp only [c2PopX18BodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            BioRegs.set, BioRegs.get]
          exact ⟨List.cons_ne_nil _ _, hStk, trivial, trivial, trivial⟩)
    dsimp only [c2PopX18BodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at heB hld1
    simp only [
      show (0x0e2a#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 = 0x0e34#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos _) hLen] at heB hld1
    let im1 := im.writeWord (ptr.extractLsb' 2 10) w
    have hBr := coreExec_branch_tgt c2Img 2 (c := ⟨0x0e34#32,
      ⟨ra, sp, ptr + 4#32, x4, x5, BitVec.ofNat 32 rest.length, x7, x8, x9, x10, x11, x12,
        x13, w, x15⟩, x26, x27, false, none⟩) (im := im1)
      0x0e34 1 .x6 .x0 (-10) 4 0x0e2a#32 0x0e38#32 c2PopX18Br_chk (by decide) (by decide)
      hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨w, coreExec_castEvs (heB.trans hBr) rfl, hld1⟩
    | cons w2 rest2 =>
      simp only [List.length_cons] at hBr hLen hHi ih ⊢
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos rest2.length) (by omega), ↓reduceIte] at hBr
      have h4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨x14', heRest, hld2⟩ := ih (List.cons_ne_nil _ _) (by omega) im1 (ptr + 4#32) w hld1
        (by rw [h4]; omega) (by rw [h4]; omega) (by rw [h4]; omega)
      have hPtrEq : ptr + 4#32 + BitVec.ofNat 32 (4 * (rest2.length + 1)) =
          ptr + BitVec.ofNat 32 (4 * (rest2.length + 1 + 1)) := by
        rw [bv32_add_assoc_const]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrEq] at heRest
      refine ⟨x14', coreExec_castEvs ((heB.trans hBr).trans heRest) ?_, hld2⟩
      simp only [c2PopX18LoopEvs, List.cons_append, List.nil_append]

private theorem c2_push_x16_loop_exec {im : Imem} {ra sp x4 x5 x7 x8 x9 x10 x11 x12 x13 x15 x26
    x27 : BitVec 32} (hload : c2Img.Loaded im) :
    ∀ (n : Nat) (_hn : 1 ≤ n) (_hnLt : n < 2 ^ 32) (ptr x14 : BitVec 32)
      (_hHi : ptr.toNat + 4 * n ≤ 0x1000) (_hAl : ptr.toNat % 4 = 0),
    ∃ x14',
      CoreExec c2Img 2 (c2PushX16LoopEvs (readWords im ptr n))
        ⟨0x0e3e#32, ⟨ra, sp, ptr, x4, x5, BitVec.ofNat 32 n, x7, x8, x9, x10, x11, x12,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0e4c#32, ⟨ra, sp, ptr + BitVec.ofNat 32 (4 * n), x4, x5, 0#32, x7, x8, x9,
          x10, x11, x12, x13, x14', x15⟩, x26, x27, false, none⟩ im := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hnLt ptr x14 hHi hAl
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    obtain ⟨heB, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0e3e 4 c2PushX16BodyOps c2PushX16Body_chk
      (c := ⟨0x0e3e#32, ⟨ra, sp, ptr, x4, x5, BitVec.ofNat 32 (k + 1), x7, x8, x9, x10, x11, x12,
        x13, x14, x15⟩, x26, x27, false, none⟩)
      (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [c2PushX16BodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            BioRegs.set, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [c2PushX16BodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB
    simp only [
      show (0x0e3e#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 = 0x0e48#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos k) hnLt] at heB
    let w := im.readWord (ptr.extractLsb' 2 10)
    have hBr := coreExec_branch_tgt c2Img 2 (c := ⟨0x0e48#32,
      ⟨ra, sp, ptr + 4#32, x4, x5, BitVec.ofNat 32 k, x7, x8, x9, x10, x11, x12,
        x13, w, x15⟩, x26, x27, false, none⟩) (im := im)
      0x0e48 1 .x6 .x0 (-10) 4 0x0e3e#32 0x0e4c#32 c2PushX16Br_chk (by decide) (by decide)
      hload rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨w, coreExec_castEvs (heB.trans hBr) ?_⟩
      simp only [readWords, c2PushX16LoopEvs, List.append_nil, List.cons_append, List.nil_append]
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have h4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨x14', heRest⟩ := ih (Nat.succ_pos k') (by omega) (ptr + 4#32) w
        (by rw [h4]; omega) (by rw [h4]; omega)
      have hPtrEq : ptr + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          ptr + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        rw [bv32_add_assoc_const]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrEq] at heRest
      refine ⟨x14', coreExec_castEvs ((heB.trans hBr).trans heRest) ?_⟩
      simp only [readWords, c2PushX16LoopEvs, List.cons_append, List.nil_append]

public section

/-- Core 2 `.Lc2_pop_x18` (`0x0e26`): pops 8 words from FIFO 2 (`x18`) into `0..28(sp)`. -/
theorem c2_pop_x18_spec {c : BioCoreState} {im : Imem} {sp : BitVec 32} {ws : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e26#32) (hsp : c.regs.X2 = sp) (hLen : ws.length = 8)
    (hspLo : 0x0F3C ≤ sp.toNat) (hspHi : sp.toNat + 32 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c2Img 2 (c2PopX18Evs ws) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      readWords im' sp 8 = ws ∧
      imemAgreeOutside im im' (sp.toNat / 4) (sp.toNat / 4 + 8) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl
  rcases hnp with rfl
  rcases hpc with rfl
  rcases hsp.symm with rfl
  obtain ⟨heP, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0e26 2 c2PopX18ProOps c2PopX18Pro_chk
    (c := ⟨0x0e26#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c2PopX18ProOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  dsimp only [c2PopX18ProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0e26#32 : BitVec 32) + 2#32 + 2#32 = 0x0e2a#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 ws.length by rw [hLen]; rfl,
    BitVec.zero_add] at heP
  have hne : ws ≠ [] := fun h => by simp [h] at hLen
  obtain ⟨x14', heL, hld'⟩ := c2_pop_x18_loop_exec ws hne (by omega) im sp x14 hload hspLo
    (by omega) hspAl
  have heR := coreExec_ret_at c2Img 2 (c := ⟨0x0e38#32,
    ⟨ra, sp, sp + BitVec.ofNat 32 (4 * ws.length), x4, x5, 0#32, x7, x8, x9, x10, x11, x12,
      x13, x14', x15⟩, x26, x27, false, none⟩) 0x0e38 c2PopX18Ret_chk hld' rfl rfl rfl
  have ⟨hRw, hAg⟩ := readWords_writeWordsList im sp ws (by omega) hspAl
  rw [hLen] at hRw hAg
  refine ⟨_, writeWordsList im sp ws, coreExec_castEvs ((heP.trans heL).trans heR) ?_,
    hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRw, hAg⟩
  simp only [c2PopX18Evs, List.cons_append, List.nil_append]

/-- Core 2 `.Lc2_push_x16` (`0x0e3a`): pushes 8 words from `0..28(sp)` to FIFO 0 (`x16`). -/
theorem c2_push_x16_spec {c : BioCoreState} {im : Imem} {sp : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e3a#32) (hsp : c.regs.X2 = sp)
    (hspHi : sp.toNat + 32 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0) :
    ∃ c',
      CoreExec c2Img 2 (c2PushX16Evs (readWords im sp 8)) c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl
  rcases hnp with rfl
  rcases hpc with rfl
  rcases hsp.symm with rfl
  obtain ⟨heP, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0e3a 2 c2PushX16ProOps c2PushX16Pro_chk
    (c := ⟨0x0e3a#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c2PushX16ProOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  dsimp only [c2PushX16ProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0e3a#32 : BitVec 32) + 2#32 + 2#32 = 0x0e3e#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl, BitVec.zero_add] at heP
  obtain ⟨x14', heL⟩ := c2_push_x16_loop_exec hload 8 (by decide) (by decide) sp x14 hspHi hspAl
  have heR := coreExec_ret_at c2Img 2 (c := ⟨0x0e4c#32,
    ⟨ra, sp, sp + BitVec.ofNat 32 (4 * 8), x4, x5, 0#32, x7, x8, x9, x10, x11, x12,
      x13, x14', x15⟩, x26, x27, false, none⟩) 0x0e4c c2PushX16Ret_chk hload rfl rfl rfl
  refine ⟨_, coreExec_castEvs ((heP.trans heL).trans heR) ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [c2PushX16Evs, List.cons_append, List.nil_append]

end

/-! ## 3. Canonical Reduction `fe_freeze` (`0x0e4e`) & `.Lfrz_add` (`0x0e9a`) -/

private noncomputable def frzAddProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e9a, .bin .add .x8 .x0 .x10, 2), (0x0e9c, .imm .addi .x12 .x0 8, 2)]

private noncomputable def frzAddBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e9e, .lw .x13 .x8 0, 2), (0x0ea0, .bin .add .x14 .x13 .x5, 4),
   (0x0ea4, .bin .sltu .x5 .x14 .x5, 4), (0x0ea8, .sw .x14 .x11 0, 2),
   (0x0eaa, .imm .addi .x8 .x8 4, 2), (0x0eac, .imm .addi .x11 .x11 4, 2),
   (0x0eae, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def frzProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e4e, .imm .addi .x2 .x2 (-32), 2), (0x0e50, .bin .add .x26 .x0 .x1, 2),
   (0x0e52, .lw .x15 .x10 28, 2), (0x0e54, .imm .srli .x5 .x15 31, 4),
   (0x0e58, .imm .slli .x15 .x15 1, 2), (0x0e5a, .imm .srli .x15 .x15 1, 2),
   (0x0e5c, .sw .x15 .x10 28, 2), (0x0e5e, .imm .addi .x6 .x0 19, 2),
   (0x0e60, .bin .mul .x5 .x5 .x6, 4), (0x0e64, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def frzMid1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e68, .imm .addi .x5 .x0 19, 2), (0x0e6a, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def frzMid2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e6e, .imm .srai .x5 .x14 31, 4), (0x0e72, .imm .slli .x14 .x14 1, 2),
   (0x0e74, .imm .srli .x14 .x14 1, 2), (0x0e76, .sw .x14 .x2 28, 2),
   (0x0e78, .bin .add .x8 .x0 .x10, 2), (0x0e7a, .bin .add .x11 .x0 .x2, 2),
   (0x0e7c, .imm .addi .x12 .x0 8, 2)]

private noncomputable def frzSelBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e7e, .lw .x13 .x8 0, 2), (0x0e80, .lw .x14 .x11 0, 2),
   (0x0e82, .bin .xor .x14 .x14 .x13, 2), (0x0e84, .bin .and .x14 .x14 .x5, 4),
   (0x0e88, .bin .xor .x13 .x13 .x14, 2), (0x0e8a, .sw .x13 .x8 0, 2),
   (0x0e8c, .imm .addi .x8 .x8 4, 2), (0x0e8e, .imm .addi .x11 .x11 4, 2),
   (0x0e90, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def frzEpiOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e94, .bin .add .x1 .x0 .x26, 2), (0x0e96, .imm .addi .x2 .x2 32, 2)]

private theorem frzAddPro_chk : c2Img.decodeSLBlock 0x0e9a 2 = some frzAddProOps := by decide
private theorem frzAddBody_chk : c2Img.decodeSLBlock 0x0e9e 7 = some frzAddBodyOps := by decide
private theorem frzAddBr_chk : c2Img.checkBranchAt 0x0eb0 1 .x12 .x0 (-18) 2 = true := by decide
private theorem frzAddRet_chk : c2Img.checkRetAt 0x0eb2 = true := by decide
private theorem frzPro_chk : c2Img.decodeSLBlock 0x0e4e 10 = some frzProOps := by decide
private theorem frzJal1_chk : c2Img.checkJalAt 0x0e66 .x1 52 2 = true := by decide
private theorem frzMid1_chk : c2Img.decodeSLBlock 0x0e68 2 = some frzMid1Ops := by decide
private theorem frzJal2_chk : c2Img.checkJalAt 0x0e6c .x1 46 2 = true := by decide
private theorem frzMid2_chk : c2Img.decodeSLBlock 0x0e6e 7 = some frzMid2Ops := by decide
private theorem frzSelBody_chk : c2Img.decodeSLBlock 0x0e7e 9 = some frzSelBodyOps := by decide
private theorem frzSelBr_chk : c2Img.checkBranchAt 0x0e92 1 .x12 .x0 (-20) 2 = true := by decide
private theorem frzEpi_chk : c2Img.decodeSLBlock 0x0e94 2 = some frzEpiOps := by decide
private theorem frzRet_chk : c2Img.checkRetAt 0x0e98 = true := by decide

@[expose] public section

def frzAddStepEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0e9e, 0x0ea0, 0x0ea4, 0x0ea8, 0x0eaa, 0x0eac, 0x0eae, 0x0eb0]

def frzAddLoopEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => []
  | k + 1 => frzAddStepEvs ++ frzAddLoopEvs k

def c2FrzAddEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0e9a, 0x0e9c] ++ frzAddLoopEvs 8 ++ c2LocEvs [0x0eb2]

def frzSelStepEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0e7e, 0x0e80, 0x0e82, 0x0e84, 0x0e88, 0x0e8a, 0x0e8c, 0x0e8e, 0x0e90, 0x0e92]

def frzSelLoopEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => []
  | k + 1 => frzSelStepEvs ++ frzSelLoopEvs k

def c2FeFreezeEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0e4e, 0x0e50, 0x0e52, 0x0e54, 0x0e58, 0x0e5a, 0x0e5c, 0x0e5e, 0x0e60, 0x0e64,
    0x0e66] ++ c2FrzAddEvs ++ c2LocEvs [0x0e68, 0x0e6a, 0x0e6c] ++ c2FrzAddEvs ++
  c2LocEvs [0x0e6e, 0x0e72, 0x0e74, 0x0e76, 0x0e78, 0x0e7a, 0x0e7c] ++ frzSelLoopEvs 8 ++
  c2LocEvs [0x0e94, 0x0e96, 0x0e98]

end

private def addCarryList (cin : BitVec 32) : List (BitVec 32) →
    List (BitVec 32) × BitVec 32 × BitVec 32
  | [] => ([], cin, 0#32)
  | [w] =>
    let s := w + cin
    let c := if s.ult cin then 1#32 else 0#32
    ([s], c, s)
  | w :: rest =>
    let s := w + cin
    let c := if s.ult cin then 1#32 else 0#32
    let (out, cout, last) := addCarryList c rest
    (s :: out, cout, last)

private theorem addCarryList_length (cin : BitVec 32) (ws : List (BitVec 32)) :
    (addCarryList cin ws).1.length = ws.length := by
  induction ws generalizing cin with
  | nil => rfl
  | cons w rest ih =>
    cases rest with
    | nil => rfl
    | cons w2 r2 => simp only [addCarryList, List.length_cons, ih]

private theorem addCarryList_cons_nonempty (cin w : BitVec 32) {rest : List (BitVec 32)}
    (hne : rest ≠ []) :
    addCarryList cin (w :: rest) =
      let s := w + cin
      let c := if s.ult cin then 1#32 else 0#32
      let r := addCarryList c rest
      (s :: r.1, r.2.1, r.2.2) := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem addCarryList_val (cin : BitVec 32) (ws : List (BitVec 32)) :
    let r := addCarryList cin ws
    limbs32Val r.1 + 2 ^ (32 * ws.length) * r.2.1.toNat = limbs32Val ws + cin.toNat := by
  induction ws generalizing cin with
  | nil => simp [addCarryList, limbs32Val]
  | cons w rest ih =>
    cases rest with
    | nil =>
      simp only [addCarryList, limbs32Val, List.length_singleton, Nat.mul_one, Nat.mul_zero,
        Nat.add_zero, ite_bv1_toNat]
      exact bv32_add_carry_nat w cin
    | cons w2 r2 =>
      have h1 := bv32_add_carry_nat w cin
      have h2 := ih (if (w + cin).ult cin then 1#32 else 0#32)
      simp only [addCarryList, limbs32Val, List.length_cons] at h2 ⊢
      rw [ite_bv1_toNat] at h2
      rcases hRec : addCarryList (if (w + cin).ult cin then 1#32 else 0#32) (w2 :: r2) with
        ⟨o, cout, last⟩
      rw [hRec] at h2
      dsimp only at h2 ⊢
      have hpow : 2 ^ (32 * (r2.length + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (r2.length + 1)) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hpow, Nat.mul_assoc]
      have hM : 2 ^ 32 * limbs32Val o + 2 ^ 32 * (2 ^ (32 * (r2.length + 1)) * cout.toNat) =
          2 ^ 32 * (w2.toNat + 2 ^ 32 * limbs32Val r2) +
          2 ^ 32 * (if (w + cin).ult cin then 1 else 0) := by
        rw [← Nat.mul_add, ← Nat.mul_add, h2]
      omega

private theorem addCarryList_last (cin : BitVec 32) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    let r := addCarryList cin [w0, w1, w2, w3, w4, w5, w6, w7]
    ∃ o0 o1 o2 o3 o4 o5 o6, r.1 = [o0, o1, o2, o3, o4, o5, o6, r.2.2] := by
  simp only [addCarryList]
  exact ⟨_, _, _, _, _, _, _, rfl⟩

private theorem addCarryList8_noCarry (cin : BitVec 32) (ws : List (BitVec 32))
    (hLen : ws.length = 8) (hBound : limbs32Val ws + cin.toNat < 2 ^ 256) :
    limbs32Val (addCarryList cin ws).1 = limbs32Val ws + cin.toNat := by
  have hv := addCarryList_val cin ws
  rw [hLen] at hv
  have hc0 : (addCarryList cin ws).2.1.toNat = 0 := by
    match Nat.eq_zero_or_pos (addCarryList cin ws).2.1.toNat with
    | .inl h => exact h
    | .inr hge1 =>
      have hMul : 2 ^ (32 * 8) * 1 ≤ 2 ^ (32 * 8) * (addCarryList cin ws).2.1.toNat :=
        Nat.mul_le_mul_left _ hge1
      rw [show 32 * 8 = 256 from rfl] at hMul
      omega
  dsimp only at hv
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hv
  exact hv

private theorem frz_add_loop_exec {ra sp x3 x4 x6 x7 x9 a0 x15 x26 x27 : BitVec 32} :
    ∀ (n : Nat) (_hn : 1 ≤ n) (_hnLt : n < 2 ^ 32)
      (im : Imem) (src dst cin x13 x14 : BitVec 32)
      (_hload : c2Img.Loaded im)
      (_hsHi : src.toNat + 4 * n ≤ 0x1000) (_hsAl : src.toNat % 4 = 0)
      (_hdLo : 0x0F3C ≤ dst.toNat) (_hdHi : dst.toNat + 4 * n ≤ 0x1000) (_hdAl : dst.toNat % 4 = 0)
      (_hRel : dst = src ∨ dst.toNat + 4 * n ≤ src.toNat ∨ src.toNat + 4 * n ≤ dst.toNat),
    let r := addCarryList cin (readWords im src n)
    ∃ x13',
      CoreExec c2Img 2 (frzAddLoopEvs n)
        ⟨0x0e9e#32, ⟨ra, sp, x3, x4, cin, x6, x7, src, x9, a0, dst, BitVec.ofNat 32 n,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0eb2#32, ⟨ra, sp, x3, x4, r.2.1, x6, x7, src + BitVec.ofNat 32 (4 * n), x9, a0,
          dst + BitVec.ofNat 32 (4 * n), 0#32, x13', r.2.2, x15⟩, x26, x27, false, none⟩
        (writeWordsList im dst r.1) ∧ c2Img.Loaded (writeWordsList im dst r.1) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hnLt im src dst cin x13 x14 hload hsHi hsAl hdLo hdHi hdAl hRel
    have hLoc : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hsAl⟩
    have hStk : c2Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp [c2Img]; omega, by omega, hdAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0e9e 7 frzAddBodyOps frzAddBody_chk
      (c := ⟨0x0e9e#32, ⟨ra, sp, x3, x4, cin, x6, x7, src, x9, a0, dst, BitVec.ofNat 32 (k + 1),
        x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [frzAddBodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            evalBinOp, BioRegs.set, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, hStk, trivial, trivial, trivial, trivial⟩)
    dsimp only [frzAddBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    simp only [
      show (0x0e9e#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0eb0#32
        from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos k) hnLt] at heB hld1
    let w := im.readWord (src.extractLsb' 2 10)
    let s := w + cin
    let c' : BitVec 32 := if s.ult cin then 1#32 else 0#32
    let im1 := im.writeWord (dst.extractLsb' 2 10) s
    have hBr := coreExec_branch_tgt c2Img 2 (c := ⟨0x0eb0#32,
      ⟨ra, sp, x3, x4, c', x6, x7, src + 4#32, x9, a0, dst + 4#32, BitVec.ofNat 32 k,
        w, s, x15⟩, x26, x27, false, none⟩) (im := im1)
      0x0eb0 1 .x12 .x0 (-18) 2 0x0e9e#32 0x0eb2#32 frzAddBr_chk (by decide) (by decide)
      hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨w, coreExec_castEvs (heB.trans hBr) ?_, hld1⟩
      simp only [frzAddLoopEvs, frzAddStepEvs, c2LocEvs, List.map, List.append_nil,
        List.cons_append, List.nil_append]
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hs4 : (src + 4#32).toNat = src.toNat + 4 := addr_add_toNat (by omega)
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
      have hRel' : dst + 4#32 = src + 4#32 ∨
          (dst + 4#32).toNat + 4 * (k' + 1) ≤ (src + 4#32).toNat ∨
          (src + 4#32).toNat + 4 * (k' + 1) ≤ (dst + 4#32).toNat := by
        rcases hRel with rfl | hL | hR
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by rw [hs4, hd4]; omega))
        · exact Or.inr (Or.inr (by rw [hs4, hd4]; omega))
      obtain ⟨x13', heRest, hld2⟩ := ih (Nat.succ_pos k') (by omega) im1 (src + 4#32) (dst + 4#32)
        c' w s hld1 (by rw [hs4]; omega) (by rw [hs4]; omega) (by rw [hd4]; omega)
        (by rw [hd4]; omega) (by rw [hd4]; omega) hRel'
      have hRwEq : readWords im1 (src + 4#32) (k' + 1) = readWords im (src + 4#32) (k' + 1) := by
        apply readWords_congr (by rw [hs4]; omega) (by rw [hs4]; omega)
        intro idx h1 h2
        apply WordMem.readWord_writeWord_ne
        intro heq
        have hEq := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at hEq
        rw [hs4] at h1 h2
        rcases hRel with rfl | hL | hR <;> omega
      rw [hRwEq] at heRest hld2
      have hPtrAdd : ∀ (p : BitVec 32), p + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          p + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        intro p
        rw [bv32_add_assoc_const]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrAdd src, hPtrAdd dst] at heRest
      have hne : readWords im (src + 4#32) (k' + 1) ≠ [] := by
        intro h
        have := readWords_length im (src + 4#32) (k' + 1)
        rw [h] at this
        cases this
      have hAcl : addCarryList cin (readWords im src (k' + 1 + 1)) =
          (s :: (addCarryList c' (readWords im (src + 4#32) (k' + 1))).1,
           (addCarryList c' (readWords im (src + 4#32) (k' + 1))).2.1,
           (addCarryList c' (readWords im (src + 4#32) (k' + 1))).2.2) := by
        rw [readWords, addCarryList_cons_nonempty cin w hne]
      rw [hAcl]
      refine ⟨x13', coreExec_castEvs ((heB.trans hBr).trans heRest) ?_, hld2⟩
      simp only [frzAddLoopEvs, frzAddStepEvs, c2LocEvs, List.map, List.cons_append,
        List.nil_append]

private theorem c2_frz_add_spec {c : BioCoreState} {im : Imem} {src dst cin : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e9a#32) (ha0 : c.regs.X10 = src) (ha1 : c.regs.X11 = dst)
    (ht0 : c.regs.X5 = cin)
    (hsHi : src.toNat + 32 ≤ 0x1000) (hsAl : src.toNat % 4 = 0)
    (hdLo : 0x0F3C ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hRel : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat) :
    let r := addCarryList cin (readWords im src 8)
    ∃ c' im',
      CoreExec c2Img 2 c2FrzAddEvs c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X10 = src ∧ c'.regs.X14 = r.2.2 ∧ c'.regs.X5 = r.2.1 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      readWords im' dst 8 = r.1 ∧
      imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + 8) := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, ct0, x6, x7, x8, x9, ca0, ca1, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ha0 ha1 ht0 ⊢
  rcases hnt with rfl
  rcases hnp with rfl
  rcases hpc with rfl
  rcases ha0.symm with rfl
  rcases ha1.symm with rfl
  rcases ht0.symm with rfl
  obtain ⟨heP, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0e9a 2 frzAddProOps frzAddPro_chk
    (c := ⟨0x0e9a#32, ⟨ra, sp, x3, x4, cin, x6, x7, x8, x9, src, dst, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [frzAddProOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  dsimp only [frzAddProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0e9a#32 : BitVec 32) + 2#32 + 2#32 = 0x0e9e#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl, BitVec.zero_add] at heP
  obtain ⟨x13', heL, hld'⟩ := frz_add_loop_exec 8 (by decide) (by decide) im src dst cin x13 x14
    hload hsHi hsAl hdLo hdHi hdAl hRel
  have hLenR : (addCarryList cin (readWords im src 8)).1.length = 8 := by
    rw [addCarryList_length, readWords_length]
  generalize addCarryList cin (readWords im src 8) = r at heL hld' hLenR ⊢
  rcases r with ⟨rOut, rCout, rLast⟩
  have heR := coreExec_ret_at c2Img 2 (c := ⟨0x0eb2#32,
    ⟨ra, sp, x3, x4, rCout, x6, x7, src + BitVec.ofNat 32 (4 * 8), x9, src,
      dst + BitVec.ofNat 32 (4 * 8), 0#32, x13', rLast, x15⟩, x26, x27, false, none⟩)
    0x0eb2 frzAddRet_chk hld' rfl rfl rfl
  have ⟨hRw, hAg⟩ := readWords_writeWordsList im dst rOut (by rw [hLenR]; exact hdHi) hdAl
  rw [hLenR] at hRw hAg
  refine ⟨_, writeWordsList im dst rOut, coreExec_castEvs ((heP.trans heL).trans heR) ?_,
    hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRw, hAg⟩
  simp only [c2FrzAddEvs, c2LocEvs, List.map, List.cons_append, List.nil_append]

private theorem frz_sel_loop_exec {ra sp x3 x4 mask x6 x7 x9 a0 x15 x26 x27 : BitVec 32}
    (hMask : mask = 0#32 ∨ mask = 0xffffffff#32) :
    ∀ (n : Nat) (_hn : 1 ≤ n) (_hnLt : n < 2 ^ 32)
      (im : Imem) (dst src x13 x14 : BitVec 32)
      (_hload : c2Img.Loaded im)
      (_hdLo : 0x0F3C ≤ dst.toNat) (_hdHi : dst.toNat + 4 * n ≤ 0x1000) (_hdAl : dst.toNat % 4 = 0)
      (_hsHi : src.toNat + 4 * n ≤ 0x1000) (_hsAl : src.toNat % 4 = 0)
      (_hDisj : dst.toNat + 4 * n ≤ src.toNat ∨ src.toNat + 4 * n ≤ dst.toNat),
    let sel := if mask = 0#32 then readWords im dst n else readWords im src n
    ∃ x13' x14',
      CoreExec c2Img 2 (frzSelLoopEvs n)
        ⟨0x0e7e#32, ⟨ra, sp, x3, x4, mask, x6, x7, dst, x9, a0, src, BitVec.ofNat 32 n,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0e94#32, ⟨ra, sp, x3, x4, mask, x6, x7, dst + BitVec.ofNat 32 (4 * n), x9, a0,
          src + BitVec.ofNat 32 (4 * n), 0#32, x13', x14', x15⟩, x26, x27, false, none⟩
        (writeWordsList im dst sel) ∧ c2Img.Loaded (writeWordsList im dst sel) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hnLt im dst src x13 x14 hload hdLo hdHi hdAl hsHi hsAl hDisj
    have hLocD : isLocalWordAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hdAl⟩
    have hLocS : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hsAl⟩
    have hStkD : c2Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp [c2Img]; omega, by omega, hdAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0e7e 9 frzSelBodyOps frzSelBody_chk
      (c := ⟨0x0e7e#32, ⟨ra, sp, x3, x4, mask, x6, x7, dst, x9, a0, src, BitVec.ofNat 32 (k + 1),
        x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [frzSelBodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            evalBinOp, BioRegs.set, BioRegs.get]
          exact ⟨hLocD, hLocS, trivial, trivial, trivial, hStkD, trivial, trivial, trivial,
            trivial⟩)
    dsimp only [frzSelBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    simp only [
      show (0x0e7e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        2#32 = 0x0e92#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos k) hnLt] at heB hld1
    let wd := im.readWord (dst.extractLsb' 2 10)
    let ws := im.readWord (src.extractLsb' 2 10)
    let wSel := if mask = 0#32 then wd else ws
    have hSelEq : wd ^^^ ((ws ^^^ wd) &&& mask) = wSel := xor_cmov_sel wd ws mask hMask
    rw [hSelEq] at heB hld1
    let im1 := im.writeWord (dst.extractLsb' 2 10) wSel
    have hBr := coreExec_branch_tgt c2Img 2 (c := ⟨0x0e92#32,
      ⟨ra, sp, x3, x4, mask, x6, x7, dst + 4#32, x9, a0, src + 4#32, BitVec.ofNat 32 k,
        wSel, (ws ^^^ wd) &&& mask, x15⟩, x26, x27, false, none⟩) (im := im1)
      0x0e92 1 .x12 .x0 (-20) 2 0x0e7e#32 0x0e94#32 frzSelBr_chk (by decide) (by decide)
      hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      have hList : (if mask = 0#32 then readWords im dst 1 else readWords im src 1) = [wSel] := by
        dsimp only [wSel, wd, ws]
        by_cases hm : mask = 0#32 <;> simp [hm, readWords]
      rw [hList]
      refine ⟨wSel, (ws ^^^ wd) &&& mask, coreExec_castEvs (heB.trans hBr) ?_, hld1⟩
      simp only [frzSelLoopEvs, frzSelStepEvs, c2LocEvs, List.map, List.append_nil,
        List.cons_append, List.nil_append]
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
      have hs4 : (src + 4#32).toNat = src.toNat + 4 := addr_add_toNat (by omega)
      have hDisj' : (dst + 4#32).toNat + 4 * (k' + 1) ≤ (src + 4#32).toNat ∨
          (src + 4#32).toNat + 4 * (k' + 1) ≤ (dst + 4#32).toNat := by
        rcases hDisj with hL | hR
        · exact Or.inl (by rw [hd4, hs4]; omega)
        · exact Or.inr (by rw [hd4, hs4]; omega)
      obtain ⟨x13', x14', heRest, hld2⟩ := ih (Nat.succ_pos k') (by omega) im1 (dst + 4#32)
        (src + 4#32) wSel ((ws ^^^ wd) &&& mask) hld1 (by rw [hd4]; omega) (by rw [hd4]; omega)
        (by rw [hd4]; omega) (by rw [hs4]; omega) (by rw [hs4]; omega) hDisj'
      have hRwD : readWords im1 (dst + 4#32) (k' + 1) = readWords im (dst + 4#32) (k' + 1) := by
        apply readWords_congr (by rw [hd4]; omega) (by rw [hd4]; omega)
        intro idx h1 h2
        apply WordMem.readWord_writeWord_ne
        intro heq
        have hEq := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at hEq
        rw [hd4] at h1
        omega
      have hRwS : readWords im1 (src + 4#32) (k' + 1) = readWords im (src + 4#32) (k' + 1) := by
        apply readWords_congr (by rw [hs4]; omega) (by rw [hs4]; omega)
        intro idx h1 h2
        apply WordMem.readWord_writeWord_ne
        intro heq
        have hEq := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at hEq
        rw [hs4] at h1 h2
        rcases hDisj with hL | hR <;> omega
      rw [hRwD, hRwS] at heRest hld2
      have hPtrAdd : ∀ (p : BitVec 32), p + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          p + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        intro p
        rw [bv32_add_assoc_const]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrAdd dst, hPtrAdd src] at heRest
      have hList : (if mask = 0#32 then readWords im dst (k' + 1 + 1)
          else readWords im src (k' + 1 + 1)) =
          wSel :: (if mask = 0#32 then readWords im (dst + 4#32) (k' + 1)
            else readWords im (src + 4#32) (k' + 1)) := by
        dsimp only [wSel, wd, ws]
        by_cases hm : mask = 0#32 <;> simp [hm, readWords]
      rw [hList]
      refine ⟨x13', x14', coreExec_castEvs ((heB.trans hBr).trans heRest) ?_, hld2⟩
      simp only [frzSelLoopEvs, frzSelStepEvs, c2LocEvs, List.map, List.cons_append,
        List.nil_append]

private theorem freeze_math (v0 v1 v2 v3 b7 : Nat)
    (hb7 : b7 < 2) (hv0 : v0 = v1 + b7 * 2 ^ 255) (hv1 : v1 < 2 ^ 255)
    (hv2 : v2 = v1 + b7 * 19) (hv3 : v3 = v2 + 19) :
    (if v3 < 2 ^ 255 then v2 else v3 - 2 ^ 255) = v0 % p25519 := by
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  have h19 : 19 < 2 ^ 255 :=
    Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 255))
  have h255 : 2 ^ 255 = p25519 + 19 := by omega
  have hMod1 : v0 % p25519 = v2 % p25519 := by
    rw [hv0, h255, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm v1 (b7 * p25519),
      Nat.add_mul_mod_self_right, ← hv2]
  rw [hMod1]
  split
  · exact (Nat.mod_eq_of_lt (by omega : v2 < p25519)).symm
  · have hge : p25519 ≤ v2 := by omega
    have hlt2 : v2 - p25519 < p25519 := by omega
    rw [show v3 - 2 ^ 255 = v2 - p25519 by omega, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]

private theorem addCarryList8_last_eq {imOut : Imem} {base cin last : BitVec 32}
    {ws : List (BitVec 32)} (hLen : ws.length = 8)
    (hRw : readWords imOut base 8 = (addCarryList cin ws).1)
    (hLast : last = (addCarryList cin ws).2.2) :
    imOut.readWord ((base + 28#32).extractLsb' 2 10) = last := by
  rcases hW : ws with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hW] at hLen
  · simp [hW] at hLen
  · simp [hW] at hLen
  · simp [hW] at hLen
  · simp [hW] at hLen
  · simp [hW] at hLen
  · simp [hW] at hLen
  · simp [hW] at hLen
  · obtain ⟨o0, o1, o2, o3, o4, o5, o6, ho⟩ := addCarryList_last cin x0 x1 x2 x3 x4 x5 x6 x7
    rw [hW] at hRw hLast
    rw [ho, readWords8_eq imOut base] at hRw
    simp only [List.cons.injEq] at hRw
    exact hRw.2.2.2.2.2.2.2.1.trans hLast.symm
  · simp [hW] at hLen

public section

/-- Core 2 `fe_freeze` (`0x0e4e`): canonical constant-time reduction modulo `p25519` in-place
at `a0` using 32 B stack below `sp` (`sp - 32 ≥ 0x0F3C`, disjoint from `a0`). -/
theorem c2_fe_freeze_spec {c : BioCoreState} {im : Imem} {sp a0 : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e4e#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = a0)
    (hspLo : 0x0F3C + 32 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (haLo : 0x0F3C ≤ a0.toNat) (haHi : a0.toNat + 32 ≤ 0x1000) (haAl : a0.toNat % 4 = 0)
    (hDisj : sp.toNat ≤ a0.toNat ∨ a0.toNat + 32 ≤ sp.toNat - 32) :
    ∃ c' im',
      CoreExec c2Img 2 c2FeFreezeEvs c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = a0 ∧ c'.eventMask = c.eventMask ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 32) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < a0.toNat / 4 ∨ a0.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' a0 8) = limbs32Val (readWords im a0 8) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, ca0, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ha0 ⊢
  rcases hnt with rfl
  rcases hnp with rfl
  rcases hpc with rfl
  rcases hsp.symm with rfl
  rcases ha0.symm with rfl
  have hSp'Nat : (sp + (-32 : Int64).toBitVec.setWidth 32).toNat = sp.toNat - 32 := by
    simpa only [show (-32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 32) from rfl]
      using addr_sub_toNat (by decide) (by omega) (by decide)
  have ha28Nat : (a0 + 28#32).toNat = a0.toNat + 28 := addr_add_toNat (by omega)
  have hLocA28 : isLocalWordAddr (a0 + (28 : Int64).toBitVec.setWidth 32) := by
    simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
    exact ⟨by omega, by omega⟩
  have hStkA28 : c2Img.isStackAddr (a0 + (28 : Int64).toBitVec.setWidth 32) := by
    simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
    exact ⟨by dsimp [c2Img]; omega, by omega, by omega⟩
  -- Prologue
  obtain ⟨heP, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0e4e 10 frzProOps frzPro_chk
    (c := ⟨0x0e4e#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, a0, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [frzProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, hLocA28, trivial, trivial, trivial, hStkA28, trivial, trivial,
          trivial, trivial⟩)
  dsimp only [frzProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP hld1
  simp only [
    show (0x0e4e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      4#32 + 2#32 = 0x0e66#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl, BitVec.zero_add] at heP hld1
  let sp' := sp + (-32 : Int64).toBitVec.setWidth 32
  let w7 := im.readWord ((a0 + 28#32).extractLsb' 2 10)
  let w7s := (w7 <<< 1).ushiftRight 1
  let cin1 := w7.ushiftRight 31 * 19#32
  let im1 := im.writeWord ((a0 + 28#32).extractLsb' 2 10) w7s
  -- Call 1: .Lfrz_add (a0 -> a0, cin = cin1)
  have heJ1 := coreExec_jal_tgt c2Img 2 (c := ⟨0x0e66#32,
    ⟨ra, sp', x3, x4, cin1, 19#32, x7, x8, x9, a0, a0, x12, x13, x14, w7s⟩,
    ra, x27, false, none⟩) (im := im1) 0x0e66 .x1 52 2 0x0e68#32 0x0e9a#32 frzJal1_chk
    (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [setSReg, BioRegs.set] at heJ1
  obtain ⟨c1, im2, heA1, hld2, hnt1, hnp1, hpc1, _, hsp1, ha0_1, _, _, hx26_1, hx27_1, hRw2,
    hAg2⟩ := c2_frz_add_spec (c := ⟨0x0e9a#32,
      ⟨0x0e68#32, sp', x3, x4, cin1, 19#32, x7, x8, x9, a0, a0, x12, x13, x14, w7s⟩,
      ra, x27, false, none⟩) (im := im1)
    hld1 rfl rfl rfl rfl rfl rfl haHi haAl haLo haHi haAl (Or.inl rfl)
  simp only [show (0x0e68#32 : BitVec 32) &&& ~~~1#32 = 0x0e68#32 from rfl] at hpc1
  dsimp only at hRw2 hAg2
  -- Mid 1 + Call 2: .Lfrz_add (a0 -> sp', cin = 19)
  obtain ⟨heM1, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0e68 2 frzMid1Ops frzMid1_chk
    (c := c1) (im := im2) (inVals := []) hld2 hnt1 hnp1 hpc1
    (by dsimp only [frzMid1Ops, SLBlockPre3, MiniPre3, execMini3]; trivial)
  rcases c1 with ⟨c1pc, ⟨c1ra, c1sp, c1x3, c1x4, c1x5, c1x6, c1x7, c1x8, c1x9, c1a0, c1x11, c1x12,
    c1x13, c1x14, c1x15⟩, c1x26, c1x27, c1tr, c1pw⟩
  dsimp only at hnt1 hnp1 hpc1 hsp1 ha0_1 hx26_1 hx27_1 heM1
  rcases hnt1 with rfl
  rcases hnp1 with rfl
  rcases hpc1 with rfl
  rcases hsp1.symm with rfl
  rcases ha0_1.symm with rfl
  rcases hx26_1.symm with rfl
  rcases hx27_1.symm with rfl
  dsimp only [frzMid1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heM1
  simp only [show (0x0e68#32 : BitVec 32) + 2#32 + 2#32 = 0x0e6c#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl, BitVec.zero_add] at heM1
  have heJ2 := coreExec_jal_tgt c2Img 2 (c := ⟨0x0e6c#32,
    ⟨c1ra, sp', c1x3, c1x4, 19#32, c1x6, c1x7, c1x8, c1x9, a0, sp', c1x12, c1x13, c1x14, c1x15⟩,
    ra, x27, false, none⟩) (im := im2) 0x0e6c .x1 46 2 0x0e6e#32 0x0e9a#32 frzJal2_chk
    (by decide) (by decide) hld2 rfl rfl rfl
  dsimp only [setSReg, BioRegs.set] at heJ2
  have hDisjSp' : sp'.toNat + 32 ≤ a0.toNat ∨ a0.toNat + 32 ≤ sp'.toNat := by rw [hSp'Nat]; omega
  obtain ⟨c2, im3, heA2, hld3, hnt2, hnp2, hpc2, _, hsp2, ha0_2, ha4_2, _, hx26_2, hx27_2, hRw3,
    hAg3⟩ := c2_frz_add_spec (c := ⟨0x0e9a#32,
      ⟨0x0e6e#32, sp', c1x3, c1x4, 19#32, c1x6, c1x7, c1x8, c1x9, a0, sp', c1x12, c1x13, c1x14,
        c1x15⟩,
      ra, x27, false, none⟩) (im := im2)
    hld2 rfl rfl rfl rfl rfl rfl haHi haAl (by rw [hSp'Nat]; omega) (by rw [hSp'Nat]; omega)
    (by rw [hSp'Nat]; omega) (Or.inr hDisjSp')
  simp only [show (0x0e6e#32 : BitVec 32) &&& ~~~1#32 = 0x0e6e#32 from rfl] at hpc2
  dsimp only at hRw3 hAg3 ha4_2
  -- Mid 2: mask + strip bit 31 of sp'[7]
  have hStkSp'28 : c2Img.isStackAddr (sp' + (28 : Int64).toBitVec.setWidth 32) := by
    simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
    have h28 : (sp' + 28#32).toNat = sp'.toNat + 28 := addr_add_toNat (by rw [hSp'Nat]; omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [c2Img]
      rw [h28, hSp'Nat]
      omega
    · rw [h28, hSp'Nat]
      omega
    · rw [h28, hSp'Nat]
      omega
  obtain ⟨heM2, hld4, _, _⟩ := c2_coreExec_of_sl_eq 0x0e6e 7 frzMid2Ops frzMid2_chk
    (c := c2) (im := im3) (inVals := []) hld3 hnt2 hnp2 hpc2
    (by dsimp only [frzMid2Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        rw [hsp2]
        exact ⟨trivial, trivial, trivial, hStkSp'28, trivial, trivial, trivial, trivial⟩)
  rcases c2 with ⟨c2pc, ⟨c2ra, c2sp, c2x3, c2x4, c2x5, c2x6, c2x7, c2x8, c2x9, c2a0, c2x11, c2x12,
    c2x13, c2a4, c2x15⟩, c2x26, c2x27, c2tr, c2pw⟩
  dsimp only at hnt2 hnp2 hpc2 hsp2 ha0_2 ha4_2 hx26_2 hx27_2 heM2 hld4
  rcases hnt2 with rfl
  rcases hnp2 with rfl
  rcases hpc2 with rfl
  rcases hsp2.symm with rfl
  rcases ha0_2.symm with rfl
  rcases hx26_2.symm with rfl
  rcases hx27_2.symm with rfl
  dsimp only [frzMid2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heM2 hld4
  simp only [
    show (0x0e6e#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e7e#32
      from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl, BitVec.zero_add] at heM2 hld4
  let mask := c2a4.sshiftRight 31
  let c2a4s := (c2a4 <<< 1).ushiftRight 1
  let im4 := im3.writeWord ((sp' + 28#32).extractLsb' 2 10) c2a4s
  have hMask : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    dsimp only [mask]
    rw [bv32_srai31_eq]
    split <;> simp
  -- Sel loop + Epilogue + Ret
  obtain ⟨x13', x14', heSel, hld5⟩ := frz_sel_loop_exec hMask 8 (by decide) (by decide) im4 a0 sp'
    c2x13 c2a4s hld4 haLo haHi haAl (by rw [hSp'Nat]; omega) (by rw [hSp'Nat]; omega) hDisjSp'.symm
  let sel := if mask = 0#32 then readWords im4 a0 8 else readWords im4 sp' 8
  let im5 := writeWordsList im4 a0 sel
  obtain ⟨heE, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0e94 2 frzEpiOps frzEpi_chk
    (c := ⟨0x0e94#32, ⟨c2ra, sp', c2x3, c2x4, mask, c2x6, c2x7, a0 + BitVec.ofNat 32 (4 * 8),
      c2x9, a0, sp' + BitVec.ofNat 32 (4 * 8), 0#32, x13', x14', c2x15⟩,
      ra, x27, false, none⟩) (im := im5) (inVals := []) hld5 rfl rfl rfl
    (by dsimp only [frzEpiOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  dsimp only [frzEpiOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heE
  have hSpBack : sp' + (32 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp']; rw [bv32_add_assoc_const]; simp
  simp only [show (0x0e94#32 : BitVec 32) + 2#32 + 2#32 = 0x0e98#32 from rfl,
    hSpBack, BitVec.zero_add] at heE
  have heR := coreExec_ret_at c2Img 2 (c := ⟨0x0e98#32,
    ⟨ra, sp, c2x3, c2x4, mask, c2x6, c2x7, a0 + BitVec.ofNat 32 (4 * 8),
      c2x9, a0, sp' + BitVec.ofNat 32 (4 * 8), 0#32, x13', x14', c2x15⟩,
    ra, x27, false, none⟩) 0x0e98 frzRet_chk hld5 rfl rfl rfl
  -- Frame + arithmetic verification
  have hSelLen : sel.length = 8 := by dsimp only [sel]; split <;> exact readWords_length _ _ _
  have ⟨hRw5, hAg5⟩ := readWords_writeWordsList im4 a0 sel (by rw [hSelLen]; exact haHi) haAl
  rw [hSelLen] at hRw5 hAg5
  have hFrame : ∀ idx : BitVec 10,
      (idx.toNat < (sp.toNat - 32) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < a0.toNat / 4 ∨ a0.toNat / 4 + 8 ≤ idx.toNat) →
      im5.readWord idx = im.readWord idx := by
    intro idx hOutSp hOutA
    rw [hAg5 idx hOutA]
    dsimp only [im4]
    rw [WordMem.readWord_writeWord_ne _ (by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      have h28 : (sp' + 28#32).toNat = sp.toNat - 4 := by
        rw [addr_add_toNat (by rw [hSp'Nat]; omega), hSp'Nat]; omega
      rw [addr_wordIdx_toNat (by omega), h28] at h1; omega)]
    rw [hAg3 idx (by rw [hSp'Nat]; omega), hAg2 idx hOutA]
    dsimp only [im1]
    apply WordMem.readWord_writeWord_ne
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), ha28Nat] at h1; omega
  have hS1 := stripTop_readWords8_arith im a0 haHi haAl
  dsimp only at hS1
  have h256 : 2 ^ 256 = 2 ^ 255 + 2 ^ 255 := by
    rw [Nat.pow_succ, Nat.mul_two]
  have h38 : 38 < 2 ^ 255 := Nat.lt_of_lt_of_le (by decide : 38 < 2 ^ 6)
    (Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 255))
  have hb7 : (w7.ushiftRight 31).toNat < 2 := by
    rw [bv32_srli31_toNat]
    have := w7.isLt
    omega
  have hCin1 : cin1.toNat = (w7.ushiftRight 31).toNat * 19 := by
    dsimp only [cin1]
    simp only [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    omega
  have hVal2 : limbs32Val (readWords im2 a0 8) =
      limbs32Val (readWords im1 a0 8) + (w7.ushiftRight 31).toNat * 19 := by
    have hLt1 : limbs32Val (readWords im1 a0 8) < 2 ^ 255 := hS1.2.1
    rw [hRw2, addCarryList8_noCarry cin1 _ (readWords_length _ _ _) (by rw [hCin1, h256]; omega),
      hCin1]
  have hVal3 : limbs32Val (readWords im3 sp' 8) = limbs32Val (readWords im2 a0 8) + 19 := by
    have hLt1 : limbs32Val (readWords im1 a0 8) < 2 ^ 255 := hS1.2.1
    rw [hRw3, addCarryList8_noCarry 19#32 _ (readWords_length _ _ _)
      (by rw [show (19#32 : BitVec 32).toNat = 19 from rfl, hVal2, h256]; omega),
      show (19#32 : BitVec 32).toNat = 19 from rfl]
  have hIm4A0 : readWords im4 a0 8 = readWords im2 a0 8 := by
    apply readWords_congr haHi haAl
    intro idx h1 h2
    dsimp only [im4]
    rw [WordMem.readWord_writeWord_ne _ (by
      intro heq
      have hEq := congrArg BitVec.toNat heq
      have h28 : (sp' + 28#32).toNat = sp'.toNat + 28 := addr_add_toNat (by rw [hSp'Nat]; omega)
      rw [addr_wordIdx_toNat (by rw [h28, hSp'Nat]; omega), h28] at hEq
      rcases hDisjSp' with hL | hR <;> omega)]
    exact hAg3 idx (by
      rcases hDisjSp' with hL | hR
      · rw [hSp'Nat] at hL ⊢
        omega
      · rw [hSp'Nat] at hR ⊢
        omega)
  have hC2a4Eq : im3.readWord ((sp' + 28#32).extractLsb' 2 10) = c2a4 :=
    addCarryList8_last_eq (readWords_length _ _ _) hRw3 ha4_2
  have hS3 := stripTop_readWords8_arith im3 sp' (by rw [hSp'Nat]; omega) (by rw [hSp'Nat]; omega)
  dsimp only at hS3
  rw [hC2a4Eq] at hS3
  have hFinal : limbs32Val (readWords im5 a0 8) = limbs32Val (readWords im a0 8) % p25519 := by
    rw [hRw5, ← freeze_math _ _ _ _ _ hb7 hS1.1 hS1.2.1 hVal2 hVal3]
    dsimp only [sel, mask]
    simp only [bv32_srai31_eq]
    by_cases hlt : c2a4.toNat < 2 ^ 31
    · simp only [hlt, hS3.2.2.mpr hlt, ↓reduceIte, hIm4A0]
    · have hge3 : ¬(limbs32Val (readWords im3 sp' 8) < 2 ^ 255) := fun h => hlt (hS3.2.2.mp h)
      have hhi1 : (c2a4.ushiftRight 31).toNat = 1 := by
        rw [bv32_srli31_toNat]
        have := c2a4.isLt
        omega
      have hSub : limbs32Val (readWords im4 sp' 8) = limbs32Val (readWords im3 sp' 8) - 2 ^ 255 :=
        by
        dsimp only [im4, c2a4s]
        have hEq := hS3.1
        rw [hhi1, Nat.one_mul] at hEq
        omega
      simp only [hlt, hge3, ↓reduceIte, show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, hSub]
  refine ⟨_, im5,
    coreExec_castEvs (((((((heP.trans heJ1).trans heA1).trans heM1).trans heJ2).trans heA2).trans
      heM2).trans ((heSel.trans heE).trans heR)) ?_,
    hld5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hFrame, hFinal⟩
  simp only [c2FeFreezeEvs, c2LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
