/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldMul

/-!
# Core 0 Subroutines (`X25519_3Bio.Core0Subroutines`)

Machine-code specifications over `CoreExec c0Img 0` for all Core 0 helper routines in
`x25519_3core_c0`:
- `c0_fe_e_t2_spec` (`0x0008`): fused `E ≡ AA - BB (mod p25519)` (streamed to FIFO 3) and
  `t2 ≡ AA + 121665 * E (mod p25519)` (streamed to FIFO 1),
- `c0_sg_limb0_spec` (`0x0ab4`): low 32-bit limb of `(u * f + v * g) >>> 30`,
- `c0_sg_update_fg_spec` (`0x0aec`): 9-limb signed `(u * f + v * g) >>> 30`,
- `c0_pop_f0_spec` (`0x0f0c`): pop `n` words from FIFO 0 into `[dst .. dst + 4n)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Common Helpers & `c0_pop_f0` (`0x0f0c`) -/

private theorem isStackAddr_of_bounds {ci : CoreImg} {a : BitVec 32}
    (h1 : 4 * ci.stackBaseWord ≤ a.toNat) (h2 : a.toNat < 0x1000) (h3 : a.toNat % 4 = 0) :
    ci.isStackAddr a := ⟨h1, h2, h3⟩

private theorem c0_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hdec : c0Img.decodeSLBlock pc n = some ops)
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 c0Img 0 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 0 ops c im inVals
    CoreExec c0Img 0 evs c im c' im' ∧ c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb =
      none := by
  have hs : (c0Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c0Img.decodeSLBlock pc n).get hs = ops := by simp only [hdec, Option.get_some]
  have h := coreExec_of_sl c0Img 0 pc n hload hnt hnp hpc hs (hg.symm ▸ hpre)
  simpa only [hg] using h

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {evs1 evs2 : List (BitVec 32 × CommEvent)} {c1 c2 : BioCoreState} {im1 im2 : Imem}
    (h : CoreExec ci cid evs1 c1 im1 c2 im2) (heq : evs1 = evs2) :
    CoreExec ci cid evs2 c1 im1 c2 im2 := heq ▸ h

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]; intro h
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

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
  rw [h2, h1]; omega

private theorem bv32_or_hi31_toNat (x : BitVec 32) :
    (0x80000000#32 ||| x).toNat = 2 ^ 31 + x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl]
  have h1 : 2 ^ 31 ||| x.toNat = 2 ^ 31 ||| (x.toNat % 2 ^ 31) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : i < 31
    · simp [h, show 31 ≠ i by omega]
    · by_cases h31 : i = 31
      · subst h31; simp
      · have h2 : x.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow h2, show ¬(i < 31) by omega, show 31 ≠ i by omega]
  rw [h1]
  simpa [Nat.mul_one] using
    (Nat.two_pow_add_eq_or_of_lt (i := 31) (b := x.toNat % 2 ^ 31)
      (Nat.mod_lt x.toNat (by decide)) 1).symm

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

/-! ### `c0_pop_f0` (`0x0efc..0x0f0a`) -/

private noncomputable def c0PopF0PreOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0efc, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def c0PopF0BodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0efe, .fifoPop .x14 0, 2), (0x0f00, .sw .x14 .x11 0, 2),
   (0x0f02, .imm .addi .x11 .x11 4, 2), (0x0f04, .imm .addi .x6 .x6 (-1), 2)]

private theorem c0PopF0Pre_chk : c0Img.decodeSLBlock 0x0efc 1 = some c0PopF0PreOps := by decide
private theorem c0PopF0Body_chk : c0Img.decodeSLBlock 0x0efe 4 = some c0PopF0BodyOps := by decide
private theorem c0PopF0Br_chk : c0Img.checkBranchAt 0x0f06 1 .x6 .x0 (-8) 4 = true := by decide
private theorem c0PopF0Ret_chk : c0Img.checkRetAt 0x0f0a = true := by decide

@[expose] public section

def c0PopF0LoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0efe#32, .pop 0 w), (0x0f00#32, .local), (0x0f02#32, .local), (0x0f04#32, .local),
     (0x0f06#32, .local)] ++ c0PopF0LoopEvs ws

def c0PopF0Evs (ws : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0efc#32, .local)] ++ c0PopF0LoopEvs ws ++ [(0x0f0a#32, .local)]

def writeWordsList (im : Imem) (base : BitVec 32) : List (BitVec 32) → Imem
  | [] => im
  | w :: ws => writeWordsList (im.writeWord (base.extractLsb' 2 10) w) (base + 4#32) ws

end

private theorem readWords_writeWordsList (im : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (hHi : base.toNat + 4 * ws.length ≤ 0x1000) (hAl : base.toNat % 4 = 0) :
    readWords (writeWordsList im base ws) base ws.length = ws ∧
    (∀ idx : BitVec 10, (idx.toNat < base.toNat / 4 ∨ base.toNat / 4 + ws.length ≤ idx.toNat) →
      (writeWordsList im base ws).readWord idx = im.readWord idx) := by
  induction ws generalizing im base with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons w ws ih =>
    simp only [List.length_cons] at hHi
    simp only [List.length_cons, writeWordsList, readWords]
    have hb4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat (by omega)
    obtain ⟨hR, hAg⟩ := ih (im.writeWord (base.extractLsb' 2 10) w) (base + 4#32)
      (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hAg (base.extractLsb' 2 10) (Or.inl (by rw [addr_wordIdx_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same, hR]
    · intro idx hOut
      rw [hAg idx (by omega)]
      apply WordMem.readWord_writeWord_ne
      intro heq; have h1 := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega)] at h1; omega

private theorem c0_pop_f0_loop_exec {im : Imem} {ra sp x3 x4 x5 x7 x8 x9 a0 ptr x12 x13 x14 x15
    x26 x27 : BitVec 32} (ws : List (BitVec 32)) (hne : ws ≠ [])
    (hload : c0Img.Loaded im)
    (hpLo : 0x0F30 ≤ ptr.toNat) (hpHi : ptr.toNat + 4 * ws.length ≤ 0x1000)
    (hpAl : ptr.toNat % 4 = 0) :
    ∃ x14' : BitVec 32,
      CoreExec c0Img 0 (c0PopF0LoopEvs ws)
        ⟨0x0efe#32,
          ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 ws.length, x7, x8, x9, a0, ptr, x12, x13, x14, x15⟩,
          x26, x27, false, none⟩ im
        ⟨0x0f0a#32,
          ⟨ra, sp, x3, x4, x5, 0#32, x7, x8, x9, a0, ptr + BitVec.ofNat 32 (4 * ws.length),
            x12, x13, x14', x15⟩,
          x26, x27, false, none⟩ (writeWordsList im ptr ws) ∧
      c0Img.Loaded (writeWordsList im ptr ws) := by
  induction ws generalizing im ptr x14 with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    have hpStk : c0Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact isStackAddr_of_bounds (by change 4 * 972 ≤ _; omega)
        (by simp only [List.length_cons] at hpHi; omega) hpAl
    let cIn : BioCoreState :=
      ⟨0x0efe#32,
        ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 (w :: ws).length, x7, x8, x9, a0, ptr, x12, x13, x14,
          x15⟩, x26, x27, false, none⟩
    have hpB : SLBlockPre3 c0Img 0 c0PopF0BodyOps cIn im [w] := by
      dsimp only [c0PopF0BodyOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg,
        getSReg, evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨by simp, hpStk, trivial, trivial, trivial⟩
    obtain ⟨heB, hldB, _, _⟩ := c0_coreExec_of_sl_eq 0x0efe 4 c0PopF0BodyOps c0PopF0Body_chk
      hload rfl rfl rfl hpB
    dsimp only [c0PopF0BodyOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get, List.length_cons, List.headD_cons,
        List.tail_cons] at heB hldB
    simp only [show (0x0efe#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f06#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (by omega : 0 < ws.length + 1)
        (by simp only [List.length_cons] at hpHi; omega : ws.length + 1 < 2 ^ 32)] at heB hldB
    have heBr := coreExec_branch_tgt c0Img 0 0x0f06 1 .x6 .x0 (-8) 4 0x0efe#32 0x0f0a#32
      c0PopF0Br_chk rfl rfl hldB (c := ⟨0x0f06#32,
        ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 ws.length, x7, x8, x9, a0, ptr + 4#32, x12, x13, w,
          x15⟩, x26, x27, false, none⟩) rfl rfl rfl
    have heStep := heB.trans heBr
    dsimp only [getSReg, BioRegs.get] at heStep
    cases ws with
    | nil =>
      simp only [List.length_nil,
        show branchTaken 1 0#32 0#32 = false from rfl, Bool.false_eq_true, ↓reduceIte,
        writeWordsList, c0PopF0LoopEvs, List.append_nil] at heStep hldB ⊢
      exact ⟨w, heStep, hldB⟩
    | cons w2 ws2 =>
      have hne2 : (w2 :: ws2) ≠ [] := by simp
      have hbt : branchTaken 1 (BitVec.ofNat 32 (w2 :: ws2).length) 0#32 = true := by
        change (BitVec.ofNat 32 (w2 :: ws2).length != 0#32) = true
        exact bv32_ofNat_bne_zero (by simp) (by simp only [List.length_cons] at hpHi ⊢; omega)
      simp only [hbt, ↓reduceIte] at heStep
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by simp at hpHi; omega)
      obtain ⟨x14', heRest, hldRest⟩ := ih (im := im.writeWord (ptr.extractLsb' 2 10) w)
        (ptr := ptr + 4#32) (x14 := w) hne2 hldB (by omega)
        (by simp only [List.length_cons] at hpHi ⊢; omega) (by omega)
      have hpSum : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: ws2).length) =
          ptr + BitVec.ofNat 32 (4 * (w :: w2 :: ws2).length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons] at hpHi ⊢; omega
      rw [hpSum] at heRest
      refine ⟨x14', coreExec_castEvs (heStep.trans heRest) ?_, hldRest⟩
      simp only [c0PopF0LoopEvs, List.cons_append, List.nil_append]

public theorem c0_pop_f0_spec {c : BioCoreState} {im : Imem} {dst : BitVec 32}
    (ws : List (BitVec 32)) (hne : ws ≠ [])
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0efc#32) (ha0 : c.regs.X10 = dst) (ht1 : c.regs.X6 = BitVec.ofNat 32 ws.length)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat + 4 * ws.length ≤ 0x1000)
    (hdAl : dst.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c0Img 0 (c0PopF0Evs ws) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X3 = c.regs.X3 ∧ c'.regs.X4 = c.regs.X4 ∧ c'.regs.X5 = c.regs.X5 ∧
      c'.regs.X6 = 0#32 ∧ c'.regs.X7 = c.regs.X7 ∧ c'.regs.X8 = c.regs.X8 ∧
      c'.regs.X9 = c.regs.X9 ∧ c'.regs.X10 = dst ∧ c'.regs.X12 = c.regs.X12 ∧
      c'.regs.X13 = c.regs.X13 ∧ c'.regs.X15 = c.regs.X15 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      readWords im' dst ws.length = ws ∧
      imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + ws.length) := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, t1, x7, x8, x9, a0, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ha0 ht1 ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases ha0.symm with rfl
  rcases ht1 with rfl
  obtain ⟨heP, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0efc 1 c0PopF0PreOps c0PopF0Pre_chk
    (c := ⟨0x0efc#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 ws.length, x7, x8, x9, dst, x11, x12,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c0PopF0PreOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial⟩)
  dsimp only [c0PopF0PreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0efc#32 : BitVec 32) + 2#32 = 0x0efe#32 from rfl, BitVec.zero_add] at heP
  obtain ⟨x14', heL, hldL⟩ := c0_pop_f0_loop_exec ws hne hload hdLo hdHi hdAl
  have heRet := coreExec_ret_at c0Img 0 0x0f0a c0PopF0Ret_chk hldL (c := ⟨0x0f0a#32,
    ⟨ra, sp, x3, x4, x5, 0#32, x7, x8, x9, dst, dst + BitVec.ofNat 32 (4 * ws.length), x12, x13,
      x14', x15⟩, x26, x27, false, none⟩) rfl rfl rfl
  obtain ⟨hRd, hAg⟩ := readWords_writeWordsList im dst ws hdHi hdAl
  refine ⟨_, writeWordsList im dst ws, coreExec_castEvs (heP.trans (heL.trans heRet)) ?_,
    hldL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, hRd, hAg⟩
  simp only [c0PopF0Evs, List.cons_append, List.nil_append]

/-! ## 2. Fused `fe_e_t2` (`0x0008..0x0104`) -/

private theorem et2_prefold_sub (a7 b7 : BitVec 32) :
    let brw : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let qE := (brw <<< 1) - d7.ushiftRight 31 + 1#32
    let s0 := qE * 19#32
    let gp := 0x80000000#32 ||| d7
    qE.toNat ≤ 3 ∧ s0.toNat = 19 * qE.toNat ∧ 2 ^ 31 ≤ gp.toNat ∧
    (gp.toNat : Int) - 2 ^ 31 * (qE.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) := by
  dsimp only
  have hbrw := bv32_sub_borrow_eq a7 b7
  have hd7 := (a7 - b7).isLt
  have hgp := bv32_or_hi31_toNat (a7 - b7)
  have hsr := bv32_srli31_toNat (a7 - b7)
  have hsl : ((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1).toNat =
      2 * (if a7.ult b7 then (1#32 : BitVec 32) else 0#32).toNat := by split <;> decide
  have hbrwLt : (if a7.ult b7 then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by split <;> decide
  have hsrLe : ((a7 - b7).ushiftRight 31).toNat ≤ 1 := by omega
  have hqE : (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32).toNat =
      2 * (if a7.ult b7 then (1#32 : BitVec 32) else 0#32).toNat + 1 -
        ((a7 - b7).ushiftRight 31).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, hsl, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
  have hs0 : ((((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32) * 19#32).toNat =
      19 * (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
        (a7 - b7).ushiftRight 31 + 1#32).toNat := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl, hqE]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨by omega, hs0, by omega, ?_⟩
  have hdiv : (a7 - b7).toNat =
      (a7 - b7).toNat % 2 ^ 31 + 2 ^ 31 * ((a7 - b7).toNat / 2 ^ 31) := by omega
  rw [hqE, hgp, hsr, ite_bv1_toNat]
  cases h : a7.ult b7 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hbrw ⊢ <;> omega

private theorem et2_step_arith (a b brw c : BitVec 32) (_hbrw : brw.toNat ≤ 57)
    (_hc : c.toNat ≤ 121666) :
    let u1 : BitVec 32 := if a.ult brw then 1#32 else 0#32
    let d1 := a - brw
    let u2 : BitVec 32 := if d1.ult b then 1#32 else 0#32
    let ei := d1 - b
    let brw' := u2 + u1
    let lo := ei * 121665#32
    let hi := Kraken.RISCV.rvMulhu ei 121665#32
    let s1 := lo + c
    let k1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let ti := a + s1
    let k2 : BitVec 32 := if ti.ult s1 then 1#32 else 0#32
    let c' := k2 + k1 + hi
    brw'.toNat ≤ 2 ∧ c'.toNat ≤ 121666 ∧
    ei.toNat + b.toNat + brw.toNat = a.toNat + 2 ^ 32 * brw'.toNat ∧
    ti.toNat + 2 ^ 32 * c'.toNat = a.toNat + 121665 * ei.toNat + c.toNat := by
  dsimp only
  have h1 := bv32_sub_borrow_eq a brw
  have h2 := bv32_sub_borrow_eq (a - brw) b
  have hm := bv32_mul_mulhu_eq (a - brw - b) 121665#32
  have ha1 := bv32_add_carry_eq ((a - brw - b) * 121665#32) c
  have ha2 := bv32_add_carry_eq a ((a - brw - b) * 121665#32 + c)
  have h121 : (121665#32 : BitVec 32).toNat = 121665 := rfl
  rw [h121] at hm
  have hhiLe : (Kraken.RISCV.rvMulhu (a - brw - b) 121665#32).toNat ≤ 121664 := by
    have he := (a - brw - b).isLt; omega
  have hbrw' : ((if (a - brw).ult b then (1#32 : BitVec 32) else 0#32) +
      (if a.ult brw then 1#32 else 0#32)).toNat =
      (if (a - brw).ult b then 1 else 0) + (if a.ult brw then 1 else 0) := by
    rw [BitVec.toNat_add, ite_bv1_toNat, ite_bv1_toNat]
    generalize (a - brw).ult b = b1; generalize a.ult brw = b2
    cases b1 <;> cases b2 <;> decide
  have hc' : ((if (a + ((a - brw - b) * 121665#32 + c)).ult ((a - brw - b) * 121665#32 + c) then
      (1#32 : BitVec 32) else 0#32) +
      (if ((a - brw - b) * 121665#32 + c).ult c then 1#32 else 0#32) +
      Kraken.RISCV.rvMulhu (a - brw - b) 121665#32).toNat =
      (if (a + ((a - brw - b) * 121665#32 + c)).ult ((a - brw - b) * 121665#32 + c) then 1 else 0) +
      (if ((a - brw - b) * 121665#32 + c).ult c then 1 else 0) +
      (Kraken.RISCV.rvMulhu (a - brw - b) 121665#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, ite_bv1_toNat, ite_bv1_toNat]
    generalize (a + ((a - brw - b) * 121665#32 + c)).ult ((a - brw - b) * 121665#32 + c) = k2
    generalize ((a - brw - b) * 121665#32 + c).ult c = k1
    clear h1 h2 hm ha1 ha2 hbrw' _hbrw _hc h121
    cases k2 <;> cases k1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbrw']; generalize (a - brw).ult b = b1; generalize a.ult brw = b2
    cases b1 <;> cases b2 <;> decide
  · rw [hc']
    generalize (a + ((a - brw - b) * 121665#32 + c)).ult ((a - brw - b) * 121665#32 + c) = k2
    generalize ((a - brw - b) * 121665#32 + c).ult c = k1
    clear h1 h2 hm ha1 ha2 hbrw' _hbrw _hc h121 hc'
    cases k2 <;> cases k1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  · rw [hbrw']; clear hm ha1 ha2 hhiLe hc' hbrw' _hc h121
    cases hb1 : (a - brw).ult b <;> cases hb2 : a.ult brw <;>
      simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢ <;> omega
  · rw [hc']; clear h1 h2 hbrw' _hbrw hhiLe hc' h121
    cases hk1 : ((a - brw - b) * 121665#32 + c).ult c <;>
      cases hk2 : (a + ((a - brw - b) * 121665#32 + c)).ult ((a - brw - b) * 121665#32 + c) <;>
      simp only [hk1, hk2, ↓reduceIte, Bool.false_eq_true] at ha1 ha2 ⊢ <;> omega

private noncomputable def et2ProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0008, .lw .x13 .x10 60, 2), (0x000a, .lw .x14 .x10 92, 2),
   (0x000c, .bin .sltu .x8 .x13 .x14, 4), (0x0010, .bin .sub .x13 .x13 .x14, 2),
   (0x0012, .imm .slli .x8 .x8 1, 2), (0x0014, .imm .srli .x9 .x13 31, 4),
   (0x0018, .bin .sub .x8 .x8 .x9, 2), (0x001a, .imm .addi .x8 .x8 1, 2),
   (0x001c, .imm .addi .x9 .x0 19, 2), (0x001e, .bin .add .x4 .x0 .x10, 2),
   (0x0020, .bin .mul .x8 .x8 .x9, 4), (0x0024, .imm .lui .x3 .x0 524288, 4),
   (0x0028, .imm .lui .x26 .x0 30, 2), (0x002a, .imm .addi .x26 .x26 (-1215), 4),
   (0x002e, .imm .addi .x5 .x0 0, 2), (0x0030, .bin .or .x3 .x3 .x13, 4),
   (0x0034, .imm .addi .x6 .x0 7, 4)]

private noncomputable def et2LoopOpsA : List (Nat × MiniOp3 × Nat) :=
  [(0x0038, .lw .x13 .x10 32, 2), (0x003a, .lw .x14 .x10 64, 2),
   (0x003c, .bin .sltu .x9 .x13 .x8, 4), (0x0040, .bin .sub .x15 .x13 .x8, 4),
   (0x0044, .bin .sltu .x8 .x15 .x14, 4), (0x0048, .bin .sub .x15 .x15 .x14, 2),
   (0x004a, .fifoPush 3 .x15, 2)]

private noncomputable def et2LoopOpsB : List (Nat × MiniOp3 × Nat) :=
  [(0x004c, .bin .mul .x14 .x15 .x26, 4),
   (0x0050, .bin .mulhu .x15 .x15 .x26, 4), (0x0054, .bin .add .x8 .x8 .x9, 2),
   (0x0056, .bin .add .x14 .x14 .x5, 2), (0x0058, .bin .sltu .x7 .x14 .x5, 4),
   (0x005c, .bin .add .x13 .x13 .x14, 2), (0x005e, .sw .x13 .x10 0, 2),
   (0x0060, .bin .sltu .x5 .x13 .x14, 4), (0x0064, .bin .add .x5 .x5 .x7, 2),
   (0x0066, .bin .add .x5 .x5 .x15, 2), (0x0068, .imm .addi .x10 .x10 4, 2),
   (0x006a, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def et2TailOps1 : List (Nat × MiniOp3 × Nat) :=
  [(0x0070, .bin .sub .x15 .x3 .x8, 4), (0x0074, .fifoPush 3 .x15, 2),
   (0x0076, .lw .x13 .x10 32, 2), (0x0078, .bin .mul .x14 .x15 .x26, 4),
   (0x007c, .bin .mulhu .x15 .x15 .x26, 4), (0x0080, .bin .add .x14 .x14 .x5, 4),
   (0x0084, .bin .sltu .x7 .x14 .x5, 4), (0x0088, .bin .add .x13 .x13 .x14, 4),
   (0x008c, .bin .sltu .x5 .x13 .x14, 4), (0x0090, .bin .add .x5 .x5 .x7, 2),
   (0x0092, .bin .add .x5 .x5 .x15, 2), (0x0094, .imm .slli .x5 .x5 1, 2),
   (0x0096, .bin .add .x10 .x0 .x4, 2), (0x0098, .imm .slli .x14 .x13 1, 4),
   (0x009c, .imm .srli .x6 .x13 31, 4), (0x00a0, .bin .or .x5 .x5 .x6, 4),
   (0x00a4, .imm .srli .x14 .x14 1, 2), (0x00a6, .imm .addi .x9 .x0 19, 2),
   (0x00a8, .bin .mul .x5 .x5 .x9, 4)]

private noncomputable def et2FoldStepOps (pc off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .lw .x13 .x10 (Int64.ofNat off), 2), (pc + 2, .bin .add .x13 .x13 .x5, 2),
   (pc + 4, .bin .sltu .x5 .x13 .x5, 4), (pc + 8, .fifoPush 1 .x13, 4)]

private noncomputable def et2TailOps2 : List (Nat × MiniOp3 × Nat) :=
  [(0x0100, .bin .add .x14 .x14 .x5, 2), (0x0102, .fifoPush 1 .x14, 2)]

private theorem et2Pro_chk : c0Img.decodeSLBlock 0x0008 17 = some et2ProOps := by decide
private theorem et2LoopA_chk : c0Img.decodeSLBlock 0x0038 7 = some et2LoopOpsA := by decide
private theorem et2LoopB_chk : c0Img.decodeSLBlock 0x004c 12 = some et2LoopOpsB := by decide
private theorem et2Br_chk : c0Img.checkBranchAt 0x006c 1 .x6 .x0 (-52) 4 = true := by decide
private theorem et2Tail1_chk : c0Img.decodeSLBlock 0x0070 19 = some et2TailOps1 := by decide
private theorem et2F0_chk : c0Img.decodeSLBlock 0x00ac 4 = some (et2FoldStepOps 0x00ac 0) := by
    decide
private theorem et2F1_chk : c0Img.decodeSLBlock 0x00b8 4 = some (et2FoldStepOps 0x00b8 4) := by
    decide
private theorem et2F2_chk : c0Img.decodeSLBlock 0x00c4 4 = some (et2FoldStepOps 0x00c4 8) := by
    decide
private theorem et2F3_chk : c0Img.decodeSLBlock 0x00d0 4 = some (et2FoldStepOps 0x00d0 12) := by
    decide
private theorem et2F4_chk : c0Img.decodeSLBlock 0x00dc 4 = some (et2FoldStepOps 0x00dc 16) := by
    decide
private theorem et2F5_chk : c0Img.decodeSLBlock 0x00e8 4 = some (et2FoldStepOps 0x00e8 20) := by
    decide
private theorem et2F6_chk : c0Img.decodeSLBlock 0x00f4 4 = some (et2FoldStepOps 0x00f4 24) := by
    decide
private theorem et2Tail2_chk : c0Img.decodeSLBlock 0x0100 2 = some et2TailOps2 := by decide
private theorem et2Ret_chk : c0Img.checkRetAt 0x0104 = true := by decide

@[expose] public section

def c0LocEvs (pcs : List Nat) : List (BitVec 32 × CommEvent) :=
  pcs.map fun p => (BitVec.ofNat 32 p, .local)

def et2LoopStepEvs (ei : BitVec 32) : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0038, 0x003a, 0x003c, 0x0040, 0x0044, 0x0048] ++ [(0x004a#32, .push 3 ei)] ++
  c0LocEvs [0x004c, 0x0050, 0x0054, 0x0056, 0x0058, 0x005c, 0x005e, 0x0060, 0x0064, 0x0066,
    0x0068, 0x006a, 0x006c]

def et2FoldEvs (pc : Nat) (ri : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(BitVec.ofNat 32 pc, .local), (BitVec.ofNat 32 (pc + 2), .local),
   (BitVec.ofNat 32 (pc + 4), .local), (BitVec.ofNat 32 (pc + 8), .push 1 ri)]

def c0FeET2Evs (e0 e1 e2 e3 e4 e5 e6 e7 r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 32) :
    List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0008, 0x000a, 0x000c, 0x0010, 0x0012, 0x0014, 0x0018, 0x001a, 0x001c, 0x001e,
    0x0020, 0x0024, 0x0028, 0x002a, 0x002e, 0x0030, 0x0034] ++
  et2LoopStepEvs e0 ++ et2LoopStepEvs e1 ++ et2LoopStepEvs e2 ++ et2LoopStepEvs e3 ++
  et2LoopStepEvs e4 ++ et2LoopStepEvs e5 ++ et2LoopStepEvs e6 ++
  [(0x0070#32, .local), (0x0074#32, .push 3 e7)] ++
  c0LocEvs [0x0076, 0x0078, 0x007c, 0x0080, 0x0084, 0x0088, 0x008c, 0x0090, 0x0092, 0x0094,
    0x0096, 0x0098, 0x009c, 0x00a0, 0x00a4, 0x00a6, 0x00a8] ++
  et2FoldEvs 0x00ac r0 ++ et2FoldEvs 0x00b8 r1 ++ et2FoldEvs 0x00c4 r2 ++
  et2FoldEvs 0x00d0 r3 ++ et2FoldEvs 0x00dc r4 ++ et2FoldEvs 0x00e8 r5 ++
  et2FoldEvs 0x00f4 r6 ++
  [(0x0100#32, .local), (0x0102#32, .push 1 r7), (0x0104#32, .local)]

end

private theorem et2_loop_step_exec {im : Imem} {ra sp gp base c x6 x7 brw x9 ptr x11 x12 x13 x14 x15
    x27 : BitVec 32} {k : Nat} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hx6 : x6 = BitVec.ofNat 32 k)
    (hload : c0Img.Loaded im)
    (hpLo : 0x0F30 ≤ ptr.toNat) (hpHi : ptr.toNat + 68 ≤ 0x1000) (hpAl : ptr.toNat % 4 = 0)
    (hbrw : brw.toNat ≤ 57) (hc : c.toNat ≤ 121666) :
    let ai := im.readWord ((ptr + 32#32).extractLsb' 2 10)
    let bi := im.readWord ((ptr + 64#32).extractLsb' 2 10)
    ∃ ei ti brw' c' x7' x9' x14' x15' : BitVec 32,
      let im' := im.writeWord (ptr.extractLsb' 2 10) ti
      CoreExec c0Img 0 (et2LoopStepEvs ei)
        ⟨0x0038#32, ⟨ra, sp, gp, base, c, x6, x7, brw, x9, ptr, x11, x12, x13, x14, x15⟩,
          121665#32, x27, false, none⟩ im
        ⟨if k = 1 then 0x0070#32 else 0x0038#32,
          ⟨ra, sp, gp, base, c', BitVec.ofNat 32 (k - 1), x7', brw', x9', ptr + 4#32, x11, x12,
            ti, x14', x15'⟩,
          121665#32, x27, false, none⟩ im' ∧
      c0Img.Loaded im' ∧ brw'.toNat ≤ 2 ∧ c'.toNat ≤ 121666 ∧
      ei.toNat + bi.toNat + brw.toNat = ai.toNat + 2 ^ 32 * brw'.toNat ∧
      ti.toNat + 2 ^ 32 * c'.toNat = ai.toNat + 121665 * ei.toNat + c.toNat := by
  subst hx6
  have hp0 : c0Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact isStackAddr_of_bounds (by change 4 * 972 ≤ _; omega) (by omega) hpAl
  have hp32 : isLocalWordAddr (ptr + (32 : Int64).toBitVec.setWidth 32) := by
    simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl]
    exact ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have hp64 : isLocalWordAddr (ptr + (64 : Int64).toBitVec.setWidth 32) := by
    simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl]
    exact ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  let cIn : BioCoreState :=
    ⟨0x0038#32, ⟨ra, sp, gp, base, c, BitVec.ofNat 32 k, x7, brw, x9, ptr, x11, x12, x13, x14,
      x15⟩, 121665#32, x27, false, none⟩
  have hpLA : SLBlockPre3 c0Img 0 et2LoopOpsA cIn im [] := by
    dsimp only [et2LoopOpsA, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨hp32, hp64, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨heLA, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0038 7 et2LoopOpsA et2LoopA_chk
    hload rfl rfl rfl hpLA
  dsimp only [et2LoopOpsA, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heLA
  simp only [show (0x0038#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      0x004c#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl] at heLA
  generalize hai : im.readWord ((ptr + 32#32).extractLsb' 2 10) = ai at heLA ⊢
  generalize hbi : im.readWord ((ptr + 64#32).extractLsb' 2 10) = bi at heLA ⊢
  generalize hbw1 : (if ai.ult brw then (1#32 : BitVec 32) else 0#32) = bw1 at heLA
  generalize hbw2 : (if (ai - brw).ult bi then (1#32 : BitVec 32) else 0#32) = bw2 at heLA
  generalize hei : ai - brw - bi = ei at heLA
  let cMid : BioCoreState :=
    ⟨0x004c#32, ⟨ra, sp, gp, base, c, BitVec.ofNat 32 k, x7, bw2, bw1, ptr, x11, x12, ai, bi,
      ei⟩, 121665#32, x27, false, none⟩
  have hpLB : SLBlockPre3 c0Img 0 et2LoopOpsB cMid im [] := by
    dsimp only [et2LoopOpsB, cMid, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hp0, trivial, trivial, trivial,
      trivial, trivial, trivial⟩
  obtain ⟨heLB, hldL, _, _⟩ := c0_coreExec_of_sl_eq 0x004c 12 et2LoopOpsB et2LoopB_chk
    hload rfl rfl rfl hpLB
  dsimp only [et2LoopOpsB, cMid, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heLB hldL
  simp only [show (0x004c#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 + 2#32 + 2#32 = 0x006c#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
    bv32_sub_one_eq_ofNat (by omega : 0 < k) (by omega : k < 2 ^ 32)] at heLB hldL
  have heL := heLA.trans heLB
  generalize hlo : ei * 121665#32 = lo at heL hldL
  generalize hhi : Kraken.RISCV.rvMulhu ei 121665#32 = hi at heL
  generalize hk1 : (if (lo + c).ult c then (1#32 : BitVec 32) else 0#32) = k1 at heL
  generalize hti : ai + (lo + c) = ti at heL hldL
  generalize hk2 : (if ti.ult (lo + c) then (1#32 : BitVec 32) else 0#32) = k2 at heL
  have heBr := coreExec_branch_tgt c0Img 0 0x006c 1 .x6 .x0 (-52) 4 0x0038#32 0x0070#32
    et2Br_chk rfl rfl hldL (c := ⟨0x006c#32,
      ⟨ra, sp, gp, base, k2 + k1 + hi, BitVec.ofNat 32 (k - 1), k1, bw2 + bw1, bw1,
        ptr + 4#32, x11, x12, ti, lo + c, hi⟩, 121665#32, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get] at heBr
  have heBr' : CoreExec c0Img 0 [(0x006c#32, .local)]
      ⟨0x006c#32, ⟨ra, sp, gp, base, k2 + k1 + hi, BitVec.ofNat 32 (k - 1), k1, bw2 + bw1, bw1,
        ptr + 4#32, x11, x12, ti, lo + c, hi⟩, 121665#32, x27, false, none⟩
      (im.writeWord (ptr.extractLsb' 2 10) ti)
      ⟨if k = 1 then 0x0070#32 else 0x0038#32,
        ⟨ra, sp, gp, base, k2 + k1 + hi, BitVec.ofNat 32 (k - 1), k1, bw2 + bw1, bw1,
          ptr + 4#32, x11, x12, ti, lo + c, hi⟩, 121665#32, x27, false, none⟩
      (im.writeWord (ptr.extractLsb' 2 10) ti) := by
    by_cases hk : k = 1
    · subst hk
      simpa only [show branchTaken 1 (BitVec.ofNat 32 (1 - 1)) 0#32 = false from rfl,
        Bool.false_eq_true, ↓reduceIte] using heBr
    · have hbt : branchTaken 1 (BitVec.ofNat 32 (k - 1)) 0#32 = true := by
        change (BitVec.ofNat 32 (k - 1) != 0#32) = true
        exact bv32_ofNat_bne_zero (by omega) (by omega)
      simpa only [hk, hbt, ↓reduceIte] using heBr
  have har := et2_step_arith ai bi brw c hbrw hc
  dsimp only at har
  rw [hbw1, hbw2, hei, hlo, hhi, hk1, hti, hk2] at har
  refine ⟨ei, ti, bw2 + bw1, k2 + k1 + hi, k1, bw1, lo + c, hi,
    coreExec_castEvs (heL.trans heBr') ?_, hldL, har.1, har.2.1, har.2.2.1, har.2.2.2⟩
  simp only [et2LoopStepEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]

private theorem et2_fold_step_exec {im : Imem} {pc off : Nat}
    (hdec : c0Img.decodeSLBlock pc 4 = some (et2FoldStepOps pc off))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    {ra sp x3 x4 carry x6 x7 x8 x9 base x11 x12 x13 x14 x15 x26 x27 : BitVec 32}
    (hload : c0Img.Loaded im)
    (hLoc : isLocalWordAddr (base + BitVec.ofNat 32 off)) :
    let ti := im.readWord ((base + BitVec.ofNat 32 off).extractLsb' 2 10)
    ∃ ri carry' : BitVec 32,
      CoreExec c0Img 0 (et2FoldEvs pc ri)
        ⟨BitVec.ofNat 32 pc,
          ⟨ra, sp, x3, x4, carry, x6, x7, x8, x9, base, x11, x12, x13, x14, x15⟩,
          x26, x27, false, none⟩ im
        ⟨BitVec.ofNat 32 (pc + 12),
          ⟨ra, sp, x3, x4, carry', x6, x7, x8, x9, base, x11, x12, ri, x14, x15⟩,
          x26, x27, false, none⟩ im ∧
      carry'.toNat ≤ 1 ∧
      ri.toNat + 2 ^ 32 * carry'.toNat = ti.toNat + carry.toNat := by
  have hp : SLBlockPre3 c0Img 0 (et2FoldStepOps pc off)
      ⟨BitVec.ofNat 32 pc,
        ⟨ra, sp, x3, x4, carry, x6, x7, x8, x9, base, x11, x12, x13, x14, x15⟩,
        x26, x27, false, none⟩ im [] := by
    dsimp only [et2FoldStepOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [hoff]; exact ⟨hLoc, trivial, trivial, trivial, trivial⟩
  obtain ⟨he, _, _, _⟩ := c0_coreExec_of_sl_eq pc 4 (et2FoldStepOps pc off) hdec
    hload rfl rfl rfl hp
  dsimp only [et2FoldStepOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at he
  have hpcN : BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 12) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hoff, hpcN] at he
  have har := bv32_add_carry_eq (im.readWord ((base + BitVec.ofNat 32 off).extractLsb' 2 10)) carry
  refine ⟨_, _, he, ?_, ?_⟩
  · rw [ite_bv1_toNat]; split <;> omega
  · rw [ite_bv1_toNat]; exact har

private def et2Write7 (im : Imem) (base t0 t1 t2 t3 t4 t5 t6 : BitVec 32) : Imem :=
  ((((((im.writeWord (base.extractLsb' 2 10) t0).writeWord
    ((base + 4#32).extractLsb' 2 10) t1).writeWord
    ((base + 8#32).extractLsb' 2 10) t2).writeWord
    ((base + 12#32).extractLsb' 2 10) t3).writeWord
    ((base + 16#32).extractLsb' 2 10) t4).writeWord
    ((base + 20#32).extractLsb' 2 10) t5).writeWord
    ((base + 24#32).extractLsb' 2 10) t6

private theorem et2Write7_readA7 (im : Imem) (base t0 t1 t2 t3 t4 t5 t6 : BitVec 32)
    (hbHi : base.toNat + 96 ≤ 0x1000) (hbAl : base.toNat % 4 = 0) :
    (et2Write7 im base t0 t1 t2 t3 t4 t5 t6).readWord ((base + 28#32 + 32#32).extractLsb' 2 10) =
      im.readWord ((base + 60#32).extractLsb' 2 10) := by
  have hBase0 : base.extractLsb' 2 10 = (base + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  rw [bv32_add_assoc_const, show (28#32 : BitVec 32) + 32#32 = 60#32 from rfl]
  dsimp only [et2Write7]; rw [hBase0]
  simp (disch := decide) only [rw_writeWord_ne_sameBase hbHi hbAl]

private theorem et2Write7_reads (im : Imem) (base t0 t1 t2 t3 t4 t5 t6 : BitVec 32)
    (hbHi : base.toNat + 96 ≤ 0x1000) (hbAl : base.toNat % 4 = 0) :
    let m := et2Write7 im base t0 t1 t2 t3 t4 t5 t6
    m.readWord ((base + 0#32).extractLsb' 2 10) = t0 ∧
    m.readWord ((base + 4#32).extractLsb' 2 10) = t1 ∧
    m.readWord ((base + 8#32).extractLsb' 2 10) = t2 ∧
    m.readWord ((base + 12#32).extractLsb' 2 10) = t3 ∧
    m.readWord ((base + 16#32).extractLsb' 2 10) = t4 ∧
    m.readWord ((base + 20#32).extractLsb' 2 10) = t5 ∧
    m.readWord ((base + 24#32).extractLsb' 2 10) = t6 := by
  have hBase0 : base.extractLsb' 2 10 = (base + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  dsimp only [et2Write7]; rw [hBase0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [WordMem.readWord_writeWord_same,
      rw_writeWord_ne_sameBase hbHi hbAl]

private theorem et2Write7_outside (im : Imem) (base t0 t1 t2 t3 t4 t5 t6 : BitVec 32)
    (hbHi : base.toNat + 96 ≤ 0x1000) (hbAl : base.toNat % 4 = 0)
    (idx : BitVec 10) (hOut : idx.toNat < base.toNat / 4 ∨ base.toNat / 4 + 7 ≤ idx.toNat) :
    (et2Write7 im base t0 t1 t2 t3 t4 t5 t6).readWord idx = im.readWord idx := by
  have hBase0 : base.extractLsb' 2 10 = (base + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  have hNe : ∀ (m : Imem) (k v : BitVec 32), (k.toNat ≤ 24 ∧ k.toNat % 4 = 0) →
      (m.writeWord ((base + k).extractLsb' 2 10) v).readWord idx = m.readWord idx := by
    intro m k v ⟨hk, hm⟩
    apply WordMem.readWord_writeWord_ne; intro heq
    have h1 := congrArg BitVec.toNat heq
    have hadd : (base + k).toNat = base.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
    rw [addr_wordIdx_toNat (by omega), hadd] at h1; omega
  dsimp only [et2Write7]; rw [hBase0]; repeat rw [hNe _ _ _ (by decide)]

private theorem et2_recombine_E
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 e2 e3 e4 e5 e6 e7
     qE s0 gp bw1 bw2 bw3 bw4 bw5 bw6 bw7 : Nat)
    (hs0 : s0 = 19 * qE)
    (hgp : (gp : Int) - 2 ^ 31 * (qE : Int) = (a7 : Int) - (b7 : Int))
    (h0 : e0 + b0 + s0 = a0 + 2 ^ 32 * bw1)
    (h1 : e1 + b1 + bw1 = a1 + 2 ^ 32 * bw2)
    (h2 : e2 + b2 + bw2 = a2 + 2 ^ 32 * bw3)
    (h3 : e3 + b3 + bw3 = a3 + 2 ^ 32 * bw4)
    (h4 : e4 + b4 + bw4 = a4 + 2 ^ 32 * bw5)
    (h5 : e5 + b5 + bw5 = a5 + 2 ^ 32 * bw6)
    (h6 : e6 + b6 + bw6 = a6 + 2 ^ 32 * bw7)
    (h7 : e7 = gp - bw7) (hge : bw7 ≤ gp) :
    (e0 + 2 ^ 32 * (e1 + 2 ^ 32 * (e2 + 2 ^ 32 * (e3 + 2 ^ 32 * (e4 + 2 ^ 32 *
      (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * (e7 + 2 ^ 32 * 0)))))))) +
    (b0 + 2 ^ 32 * (b1 + 2 ^ 32 * (b2 + 2 ^ 32 * (b3 + 2 ^ 32 * (b4 + 2 ^ 32 *
      (b5 + 2 ^ 32 * (b6 + 2 ^ 32 * (b7 + 2 ^ 32 * 0)))))))) =
    (a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 *
      (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * (a7 + 2 ^ 32 * 0)))))))) + qE * p25519 := by
  have hS : ∀ {e b bw a B E Bb A Q : Nat},
      e + b + bw = a + 2 ^ 32 * B → E + Bb + B = A + Q →
      (e + 2 ^ 32 * E) + (b + 2 ^ 32 * Bb) + bw = (a + 2 ^ 32 * A) + 2 ^ 32 * Q := by
    intro e b bw a B E Bb A Q hx hy
    have hM := congrArg (2 ^ 32 * ·) hy
    simp only [Nat.mul_add] at hM
    omega
  have h7' : e7 + b7 + bw7 = a7 + 2 ^ 31 * qE := by omega
  have h07 := hS h0 (hS h1 (hS h2 (hS h3 (hS h4 (hS h5 (hS h6 h7'))))))
  have hPow : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
      (2 ^ 31 * qE))))))) = qE * 2 ^ 255 := by
    simp only [← Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.mul_comm _ _
  have hp : qE * p25519 + 19 * qE = qE * 2 ^ 255 := by
    have h19 : 19 ≤ 2 ^ 255 :=
      Nat.le_trans (by decide : 19 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
    have : p25519 + 19 = 2 ^ 255 := Nat.sub_add_cancel h19
    rw [Nat.mul_comm 19 qE, ← Nat.mul_add, this]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [hPow, hs0, ← hp, ← Nat.add_assoc _ (qE * p25519) (19 * qE)] at h07
  exact Nat.add_right_cancel h07

private theorem et2_recombine_T
    (a0 a1 a2 a3 a4 a5 a6 a7 e0 e1 e2 e3 e4 e5 e6 e7
     t0 t1 t2 t3 t4 t5 t6 t7 r0 r1 r2 r3 r4 r5 r6 r7
     c1 c2 c3 c4 c5 c6 c7 c8 top fold t7' k0 k1 k2 k3 k4 k5 k6 : Nat)
    (ht0 : t0 + 2 ^ 32 * c1 = a0 + 121665 * e0 + 0)
    (ht1 : t1 + 2 ^ 32 * c2 = a1 + 121665 * e1 + c1)
    (ht2 : t2 + 2 ^ 32 * c3 = a2 + 121665 * e2 + c2)
    (ht3 : t3 + 2 ^ 32 * c4 = a3 + 121665 * e3 + c3)
    (ht4 : t4 + 2 ^ 32 * c5 = a4 + 121665 * e4 + c4)
    (ht5 : t5 + 2 ^ 32 * c6 = a5 + 121665 * e5 + c5)
    (ht6 : t6 + 2 ^ 32 * c7 = a6 + 121665 * e6 + c6)
    (ht7 : t7 + 2 ^ 32 * c8 = a7 + 121665 * e7 + c7)
    (htop : top = 2 * c8 + t7 / 2 ^ 31) (hfold : fold = 19 * top)
    (ht7' : t7' = t7 % 2 ^ 31) (hr7 : r7 = t7' + k6)
    (hf0 : r0 + 2 ^ 32 * k0 = t0 + fold)
    (hf1 : r1 + 2 ^ 32 * k1 = t1 + k0)
    (hf2 : r2 + 2 ^ 32 * k2 = t2 + k1)
    (hf3 : r3 + 2 ^ 32 * k3 = t3 + k2)
    (hf4 : r4 + 2 ^ 32 * k4 = t4 + k3)
    (hf5 : r5 + 2 ^ 32 * k5 = t5 + k4)
    (hf6 : r6 + 2 ^ 32 * k6 = t6 + k5) :
    (r0 + 2 ^ 32 * (r1 + 2 ^ 32 * (r2 + 2 ^ 32 * (r3 + 2 ^ 32 * (r4 + 2 ^ 32 *
      (r5 + 2 ^ 32 * (r6 + 2 ^ 32 * (r7 + 2 ^ 32 * 0)))))))) + top * p25519 =
    (a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 *
      (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * (a7 + 2 ^ 32 * 0)))))))) +
    121665 * (e0 + 2 ^ 32 * (e1 + 2 ^ 32 * (e2 + 2 ^ 32 * (e3 + 2 ^ 32 * (e4 + 2 ^ 32 *
      (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * (e7 + 2 ^ 32 * 0)))))))) := by
  have hdiv : t7 = t7' + 2 ^ 31 * (t7 / 2 ^ 31) := by omega
  have hT7 : t7' + 2 ^ 31 * top = a7 + 121665 * e7 + c7 := by omega
  have hT6 : (t6 + 2 ^ 32 * t7') + 2 ^ 32 * (2 ^ 31 * top) =
      (a6 + 2 ^ 32 * a7) + 121665 * (e6 + 2 ^ 32 * e7) + c6 := by omega
  have hT5 : (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7')) + 2 ^ 64 * (2 ^ 31 * top) =
      (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7)) + 121665 * (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * e7)) + c5 := by
    clear ht6 ht7 hT7; omega
  have hT4 : (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7'))) + 2 ^ 96 * (2 ^ 31 * top) =
      (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7))) +
        121665 * (e4 + 2 ^ 32 * (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * e7))) + c4 := by
    clear ht5 ht6 ht7 hT7 hT6; omega
  have hT3 : (t3 + 2 ^ 32 * (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7')))) +
      2 ^ 128 * (2 ^ 31 * top) =
      (a3 + 2 ^ 32 * (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7)))) +
        121665 * (e3 + 2 ^ 32 * (e4 + 2 ^ 32 * (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * e7)))) + c3 := by
    clear ht4 ht5 ht6 ht7 hT7 hT6 hT5; omega
  have hT2 : (t2 + 2 ^ 32 * (t3 + 2 ^ 32 * (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7'))))) +
      2 ^ 160 * (2 ^ 31 * top) =
      (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7))))) +
        121665 * (e2 + 2 ^ 32 * (e3 + 2 ^ 32 * (e4 + 2 ^ 32 * (e5 + 2 ^ 32 *
          (e6 + 2 ^ 32 * e7))))) + c2 := by
    clear ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4; omega
  have hT1 : (t1 + 2 ^ 32 * (t2 + 2 ^ 32 * (t3 + 2 ^ 32 * (t4 + 2 ^ 32 * (t5 + 2 ^ 32 *
      (t6 + 2 ^ 32 * t7')))))) + 2 ^ 192 * (2 ^ 31 * top) =
      (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 * (a5 + 2 ^ 32 *
        (a6 + 2 ^ 32 * a7)))))) + 121665 * (e1 + 2 ^ 32 * (e2 + 2 ^ 32 * (e3 + 2 ^ 32 *
        (e4 + 2 ^ 32 * (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * e7)))))) + c1 := by
    clear ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3; omega
  have hT0 : (t0 + 2 ^ 32 * (t1 + 2 ^ 32 * (t2 + 2 ^ 32 * (t3 + 2 ^ 32 * (t4 + 2 ^ 32 *
      (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7'))))))) + top * 2 ^ 255 =
      (a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 *
        (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7))))))) + 121665 * (e0 + 2 ^ 32 * (e1 + 2 ^ 32 *
        (e2 + 2 ^ 32 * (e3 + 2 ^ 32 * (e4 + 2 ^ 32 * (e5 + 2 ^ 32 * (e6 + 2 ^ 32 * e7))))))) := by
    have hPow : 2 ^ 32 * (2 ^ 192 * (2 ^ 31 * top)) = top * 2 ^ 255 := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        show 32 + 192 + 31 = 255 from rfl, Nat.mul_comm]
    have hM := congrArg (2 ^ 32 * ·) hT1
    simp only [Nat.mul_add] at hM
    rw [hPow, Nat.mul_left_comm (2 ^ 32) 121665] at hM
    rw [Nat.mul_add 121665 e0]
    clear ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hPow
    omega
  have hF6 : r6 + 2 ^ 32 * r7 = (t6 + 2 ^ 32 * t7') + k5 := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0; omega
  have hF5 : r5 + 2 ^ 32 * (r6 + 2 ^ 32 * r7) = (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7')) + k4 := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0 hf6 hr7; omega
  have hF4 : r4 + 2 ^ 32 * (r5 + 2 ^ 32 * (r6 + 2 ^ 32 * r7)) =
      (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7'))) + k3 := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0 hf5 hf6 hr7 hF6; omega
  have hF3 : r3 + 2 ^ 32 * (r4 + 2 ^ 32 * (r5 + 2 ^ 32 * (r6 + 2 ^ 32 * r7))) =
      (t3 + 2 ^ 32 * (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7')))) + k2 := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0 hf4 hf5 hf6 hr7 hF6 hF5
    omega
  have hF2 : r2 + 2 ^ 32 * (r3 + 2 ^ 32 * (r4 + 2 ^ 32 * (r5 + 2 ^ 32 * (r6 + 2 ^ 32 * r7)))) =
      (t2 + 2 ^ 32 * (t3 + 2 ^ 32 * (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7'))))) + k1 := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0 hf3 hf4 hf5 hf6 hr7 hF6
      hF5 hF4; omega
  have hF1 : r1 + 2 ^ 32 * (r2 + 2 ^ 32 * (r3 + 2 ^ 32 * (r4 + 2 ^ 32 * (r5 + 2 ^ 32 *
      (r6 + 2 ^ 32 * r7))))) = (t1 + 2 ^ 32 * (t2 + 2 ^ 32 * (t3 + 2 ^ 32 * (t4 + 2 ^ 32 *
      (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7')))))) + k0 := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0 hf2 hf3 hf4 hf5 hf6 hr7
      hF6 hF5 hF4 hF3; omega
  have hF0 : r0 + 2 ^ 32 * (r1 + 2 ^ 32 * (r2 + 2 ^ 32 * (r3 + 2 ^ 32 * (r4 + 2 ^ 32 *
      (r5 + 2 ^ 32 * (r6 + 2 ^ 32 * r7)))))) = (t0 + 2 ^ 32 * (t1 + 2 ^ 32 * (t2 + 2 ^ 32 *
      (t3 + 2 ^ 32 * (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7'))))))) + 19 * top := by
    clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hT7 hT6 hT5 hT4 hT3 hT2 hT1 hT0 hf1 hf2 hf3 hf4 hf5 hf6
      hr7 hF6 hF5 hF4 hF3 hF2; omega
  have hp : top * p25519 + 19 * top = top * 2 ^ 255 := by
    have : p25519 + 19 = 2 ^ 255 := by unfold p25519; omega
    rw [Nat.mul_comm 19 top, ← Nat.mul_add, this]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [← hp, ← Nat.add_assoc] at hT0
  rw [hF0, ← hT0]
  rw [Nat.add_right_comm]

private theorem et2_tail_arith (a7 gp bw7 c7 k6 : BitVec 32)
    (hgp : 2 ^ 31 ≤ gp.toNat) (hbw7 : bw7.toNat ≤ 2) (_hc7 : c7.toNat ≤ 121666)
    (hk6 : k6.toNat ≤ 1) :
    let e7 := gp - bw7
    let lo7 := e7 * 121665#32
    let hi7 := Kraken.RISCV.rvMulhu e7 121665#32
    let s7 := lo7 + c7
    let k7a : BitVec 32 := if s7.ult c7 then 1#32 else 0#32
    let t7 := a7 + s7
    let k7b : BitVec 32 := if t7.ult s7 then 1#32 else 0#32
    let c8 := k7b + k7a + hi7
    let top := (c8 <<< 1) ||| t7.ushiftRight 31
    let fold := top * 19#32
    let t7' := (t7 <<< 1).ushiftRight 1
    e7.toNat = gp.toNat - bw7.toNat ∧
    t7.toNat + 2 ^ 32 * c8.toNat = a7.toNat + 121665 * e7.toNat + c7.toNat ∧
    top.toNat = 2 * c8.toNat + t7.toNat / 2 ^ 31 ∧
    fold.toNat = 19 * top.toNat ∧
    t7'.toNat = t7.toNat % 2 ^ 31 ∧
    (t7' + k6).toNat = t7'.toNat + k6.toNat := by
  dsimp only
  have he7Nat : (gp - bw7).toNat = gp.toNat - bw7.toNat := by rw [BitVec.toNat_sub]; omega
  generalize he7 : gp - bw7 = e7 at he7Nat ⊢
  have hm7 := bv32_mul_mulhu_eq e7 121665#32
  have h121 : (121665#32 : BitVec 32).toNat = 121665 := rfl
  rw [h121] at hm7
  generalize hlo7 : e7 * 121665#32 = lo7 at hm7 ⊢
  generalize hhi7 : Kraken.RISCV.rvMulhu e7 121665#32 = hi7 at hm7 ⊢
  have ha7a := bv32_add_carry_eq lo7 c7
  generalize hs7 : lo7 + c7 = s7 at ha7a ⊢
  have ha7b := bv32_add_carry_eq a7 s7
  generalize ht7 : a7 + s7 = t7 at ha7b ⊢
  have hhi7Le : hi7.toNat ≤ 121664 := by have := e7.isLt; omega
  have hc8Nat : ((if t7.ult s7 then (1#32 : BitVec 32) else 0#32) +
      (if s7.ult c7 then 1#32 else 0#32) + hi7).toNat =
      (if t7.ult s7 then 1 else 0) + (if s7.ult c7 then 1 else 0) + hi7.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, ite_bv1_toNat, ite_bv1_toNat]
    generalize t7.ult s7 = b2; generalize s7.ult c7 = b1
    cases b2 <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  generalize hc8 : (if t7.ult s7 then (1#32 : BitVec 32) else 0#32) +
      (if s7.ult c7 then 1#32 else 0#32) + hi7 = c8 at hc8Nat ⊢
  have hT7Eq : t7.toNat + 2 ^ 32 * c8.toNat = a7.toNat + 121665 * e7.toNat + c7.toNat := by
    rw [hc8Nat]
    cases hb1 : s7.ult c7 <;> cases hb2 : t7.ult s7 <;>
      simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at ha7a ha7b ⊢ <;> omega
  have hc8Le : c8.toNat ≤ 121666 := by
    rw [hc8Nat]; generalize t7.ult s7 = b2; generalize s7.ult c7 = b1
    cases b2 <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hTopNat : ((c8 <<< 1) ||| t7.ushiftRight 31).toNat = 2 * c8.toNat + t7.toNat / 2 ^ 31 := by
    have hsh : (c8 <<< 1).toNat = 2 * c8.toNat := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hsr : (t7.ushiftRight 31).toNat = t7.toNat / 2 ^ 31 := bv32_srli31_toNat t7
    have hbit : t7.toNat / 2 ^ 31 < 2 := by have := t7.isLt; omega
    have hor : ((c8 <<< 1) ||| t7.ushiftRight 31).toNat =
        (c8 <<< 1).toNat + (t7.ushiftRight 31).toNat := by
      rw [BitVec.toNat_or, hsh, hsr]
      simpa [Nat.mul_comm] using
        (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := t7.toNat / 2 ^ 31) hbit c8.toNat).symm
    rw [hor, hsh, hsr]
  have hFoldNat : (((c8 <<< 1) ||| t7.ushiftRight 31) * 19#32).toNat =
      19 * ((c8 <<< 1) ||| t7.ushiftRight 31).toNat := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    have : ((c8 <<< 1) ||| t7.ushiftRight 31).toNat ≤ 243333 := by have := t7.isLt; omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ht7'Nat : ((t7 <<< 1).ushiftRight 1).toNat = t7.toNat % 2 ^ 31 := bv32_strip_top_toNat t7
  have hr7Nat : ((t7 <<< 1).ushiftRight 1 + k6).toNat = ((t7 <<< 1).ushiftRight 1).toNat +
    k6.toNat := by
    rw [BitVec.toNat_add, ht7'Nat]; omega
  exact ⟨he7Nat, hT7Eq, hTopNat, hFoldNat, ht7'Nat, hr7Nat⟩

public theorem c0_fe_e_t2_spec {c : BioCoreState} {im : Imem} {base : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0008#32) (ha0 : c.regs.X10 = base)
    (hbLo : 0x0F30 ≤ base.toNat) (hbHi : base.toNat + 96 ≤ 0x1000) (hbAl : base.toNat % 4 = 0) :
    let AA := readWords im (base + 32#32) 8
    let BB := readWords im (base + 64#32) 8
    ∃ e0 e1 e2 e3 e4 e5 e6 e7 r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 32,
      ∃ c' im',
        CoreExec c0Img 0 (c0FeET2Evs e0 e1 e2 e3 e4 e5 e6 e7 r0 r1 r2 r3 r4 r5 r6 r7) c im c' im' ∧
        c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
        c'.regs.X10 = base ∧ c'.regs.X11 = c.regs.X11 ∧ c'.regs.X12 = c.regs.X12 ∧
        c'.eventMask = c.eventMask ∧
        imemAgreeOutside im im' (base.toNat / 4) (base.toNat / 4 + 7) ∧
        (limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7] + limbs32Val BB) % p25519 =
          limbs32Val AA % p25519 ∧
        limbs32Val [r0, r1, r2, r3, r4, r5, r6, r7] % p25519 =
          (limbs32Val AA + 121665 * limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7]) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, a0, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ha0 ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases ha0.symm with rfl
  have hLocOff : ∀ off : Nat, off + 4 ≤ 96 → off % 4 = 0 →
      isLocalWordAddr (base + BitVec.ofNat 32 off) := fun off ho hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have hOffNat : ∀ off : Nat, off ≤ 96 → (base + BitVec.ofNat 32 off).toNat = base.toNat + off :=
    fun off ho => addr_add_toNat (by omega)
  -- 1. Prologue
  let cIn : BioCoreState :=
    ⟨0x0008#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, base, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩
  have hpP : SLBlockPre3 c0Img 0 et2ProOps cIn im [] := by
    dsimp only [et2ProOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨hLocOff 60 (by omega) (by omega), hLocOff 92 (by omega) (by omega), trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩
  obtain ⟨heP, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0008 17 et2ProOps et2Pro_chk
    hload rfl rfl rfl hpP
  dsimp only [et2ProOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0008#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 4#32 + 2#32 + 4#32 + 4#32 = 0x0038#32 from rfl,
    show (60 : Int64).toBitVec.setWidth 32 = 60#32 from rfl,
    show (92 : Int64).toBitVec.setWidth 32 = 92#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show ((524288 : Int64).toBitVec.setWidth 32) <<< 12 = 0x80000000#32 from rfl,
    show (((30 : Int64).toBitVec.setWidth 32) <<< 12) + (-1215 : Int64).toBitVec.setWidth 32 =
      121665#32 from rfl, BitVec.zero_add] at heP
  have heP' := coreExec_castEvs heP (evs2 := c0LocEvs [0x0008, 0x000a, 0x000c, 0x0010, 0x0012,
    0x0014, 0x0018, 0x001a, 0x001c, 0x001e, 0x0020, 0x0024, 0x0028, 0x002a, 0x002e, 0x0030,
    0x0034]) (by decide)
  let a7 := im.readWord ((base + 60#32).extractLsb' 2 10)
  let b7 := im.readWord ((base + 92#32).extractLsb' 2 10)
  have hPre := et2_prefold_sub a7 b7
  let qE := ((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) - (a7 - b7).ushiftRight 31 +
    1#32
  let s0 := qE * 19#32
  let gp := 0x80000000#32 ||| (a7 - b7)
  have hs0Le : s0.toNat ≤ 57 := by
    have h1 := hPre.1; have h2 := hPre.2.1; dsimp only [s0, qE] at h1 h2 ⊢; omega
  -- 2. Seven loop iterations i = 0..6
  obtain ⟨e0, t0, bw1, c1, x7_0, x9_0, x14_0, x15_0, he0, hld0, hbw1, hc1, hE0, hT0⟩ :=
    et2_loop_step_exec (im := im) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := 0#32)
      (x6 := 7#32) (x7 := x7) (brw := s0) (x9 := 19#32) (ptr := base) (x11 := x11) (x12 := x12)
      (x13 := a7 - b7) (x14 := b7) (x15 := x15) (x27 := x27) (k := 7) (by omega) (by omega) rfl
      hload hbLo (by omega) hbAl hs0Le (by simp only [BitVec.toNat_zero]; omega)
  simp only [show (7 : Nat) ≠ 1 by decide, ↓reduceIte, show (7 - 1 : Nat) = 6 from rfl] at he0
  let im0 := im.writeWord (base.extractLsb' 2 10) t0
  obtain ⟨e1, t1, bw2, c2, x7_1, x9_1, x14_1, x15_1, he1, hld1, hbw2, hc2, hE1, hT1⟩ :=
    et2_loop_step_exec (im := im0) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := c1)
      (x6 := 6#32) (x7 := x7_0) (brw := bw1) (x9 := x9_0) (ptr := base + 4#32) (x11 := x11)
      (x12 := x12) (x13 := t0) (x14 := x14_0) (x15 := x15_0) (x27 := x27) (k := 6) (by omega)
      (by omega) rfl hld0
      (by rw [hOffNat 4 (by omega)]; omega) (by rw [hOffNat 4 (by omega)]; omega)
      (by rw [hOffNat 4 (by omega)]; omega) (by omega) hc1
  simp only [show (6 : Nat) ≠ 1 by decide, ↓reduceIte, show (6 - 1 : Nat) = 5 from rfl,
    bv32_add_assoc_const, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl] at he1 hld1 hE1 hT1
  let im1 := im0.writeWord ((base + 4#32).extractLsb' 2 10) t1
  obtain ⟨e2, t2, bw3, c3, x7_2, x9_2, x14_2, x15_2, he2, hld2, hbw3, hc3, hE2, hT2⟩ :=
    et2_loop_step_exec (im := im1) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := c2)
      (x6 := 5#32) (x7 := x7_1) (brw := bw2) (x9 := x9_1) (ptr := base + 8#32) (x11 := x11)
      (x12 := x12) (x13 := t1) (x14 := x14_1) (x15 := x15_1) (x27 := x27) (k := 5) (by omega)
      (by omega) rfl hld1
      (by rw [hOffNat 8 (by omega)]; omega) (by rw [hOffNat 8 (by omega)]; omega)
      (by rw [hOffNat 8 (by omega)]; omega) (by omega) hc2
  simp only [show (5 : Nat) ≠ 1 by decide, ↓reduceIte, show (5 - 1 : Nat) = 4 from rfl,
    bv32_add_assoc_const, show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl] at he2 hld2 hE2 hT2
  let im2 := im1.writeWord ((base + 8#32).extractLsb' 2 10) t2
  obtain ⟨e3, t3, bw4, c4, x7_3, x9_3, x14_3, x15_3, he3, hld3, hbw4, hc4, hE3, hT3⟩ :=
    et2_loop_step_exec (im := im2) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := c3)
      (x6 := 4#32) (x7 := x7_2) (brw := bw3) (x9 := x9_2) (ptr := base + 12#32) (x11 := x11)
      (x12 := x12) (x13 := t2) (x14 := x14_2) (x15 := x15_2) (x27 := x27) (k := 4) (by omega)
      (by omega) rfl hld2
      (by rw [hOffNat 12 (by omega)]; omega) (by rw [hOffNat 12 (by omega)]; omega)
      (by rw [hOffNat 12 (by omega)]; omega) (by omega) hc3
  simp only [show (4 : Nat) ≠ 1 by decide, ↓reduceIte, show (4 - 1 : Nat) = 3 from rfl,
    bv32_add_assoc_const, show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl] at he3 hld3 hE3 hT3
  let im3 := im2.writeWord ((base + 12#32).extractLsb' 2 10) t3
  obtain ⟨e4, t4, bw5, c5, x7_4, x9_4, x14_4, x15_4, he4, hld4, hbw5, hc5, hE4, hT4⟩ :=
    et2_loop_step_exec (im := im3) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := c4)
      (x6 := 3#32) (x7 := x7_3) (brw := bw4) (x9 := x9_3) (ptr := base + 16#32) (x11 := x11)
      (x12 := x12) (x13 := t3) (x14 := x14_3) (x15 := x15_3) (x27 := x27) (k := 3) (by omega)
      (by omega) rfl hld3
      (by rw [hOffNat 16 (by omega)]; omega) (by rw [hOffNat 16 (by omega)]; omega)
      (by rw [hOffNat 16 (by omega)]; omega) (by omega) hc4
  simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte, show (3 - 1 : Nat) = 2 from rfl,
    bv32_add_assoc_const, show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl] at he4 hld4 hE4 hT4
  let im4 := im3.writeWord ((base + 16#32).extractLsb' 2 10) t4
  obtain ⟨e5, t5, bw6, c6, x7_5, x9_5, x14_5, x15_5, he5, hld5, hbw6, hc6, hE5, hT5⟩ :=
    et2_loop_step_exec (im := im4) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := c5)
      (x6 := 2#32) (x7 := x7_4) (brw := bw5) (x9 := x9_4) (ptr := base + 20#32) (x11 := x11)
      (x12 := x12) (x13 := t4) (x14 := x14_4) (x15 := x15_4) (x27 := x27) (k := 2) (by omega)
      (by omega) rfl hld4
      (by rw [hOffNat 20 (by omega)]; omega) (by rw [hOffNat 20 (by omega)]; omega)
      (by rw [hOffNat 20 (by omega)]; omega) (by omega) hc5
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, show (2 - 1 : Nat) = 1 from rfl,
    bv32_add_assoc_const, show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl] at he5 hld5 hE5 hT5
  let im5 := im4.writeWord ((base + 20#32).extractLsb' 2 10) t5
  obtain ⟨e6, t6, bw7, c7, x7_6, x9_6, x14_6, x15_6, he6, hld6, hbw7, hc7, hE6, hT6⟩ :=
    et2_loop_step_exec (im := im5) (ra := ra) (sp := sp) (gp := gp) (base := base) (c := c6)
      (x6 := 1#32) (x7 := x7_5) (brw := bw6) (x9 := x9_5) (ptr := base + 24#32) (x11 := x11)
      (x12 := x12) (x13 := t5) (x14 := x14_5) (x15 := x15_5) (x27 := x27) (k := 1) (by omega)
      (by omega) rfl hld5
      (by rw [hOffNat 24 (by omega)]; omega) (by rw [hOffNat 24 (by omega)]; omega)
      (by rw [hOffNat 24 (by omega)]; omega) (by omega) hc6
  simp only [↓reduceIte, show (1 - 1 : Nat) = 0 from rfl, bv32_add_assoc_const,
    show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl] at he6 hld6 hE6 hT6
  let im6 := et2Write7 im base t0 t1 t2 t3 t4 t5 t6
  have hIm6Eq : im5.writeWord ((base + 24#32).extractLsb' 2 10) t6 = im6 := rfl
  rw [hIm6Eq] at he6 hld6
  have heL := heP'.trans (he0.trans (he1.trans (he2.trans (he3.trans (he4.trans (he5.trans he6))))))
  -- Simplify reads of AA/BB through writes to [base+0..24]
  have hBase0 : base.extractLsb' 2 10 = (base + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  simp only [show (4#32 : BitVec 32) + 32#32 = 36#32 from rfl,
    show (8#32 : BitVec 32) + 32#32 = 40#32 from rfl,
    show (12#32 : BitVec 32) + 32#32 = 44#32 from rfl,
    show (16#32 : BitVec 32) + 32#32 = 48#32 from rfl,
    show (20#32 : BitVec 32) + 32#32 = 52#32 from rfl,
    show (24#32 : BitVec 32) + 32#32 = 56#32 from rfl,
    show (4#32 : BitVec 32) + 64#32 = 68#32 from rfl,
    show (8#32 : BitVec 32) + 64#32 = 72#32 from rfl,
    show (12#32 : BitVec 32) + 64#32 = 76#32 from rfl,
    show (16#32 : BitVec 32) + 64#32 = 80#32 from rfl,
    show (20#32 : BitVec 32) + 64#32 = 84#32 from rfl,
    show (24#32 : BitVec 32) + 64#32 = 88#32 from rfl] at hE1 hE2 hE3 hE4 hE5 hE6
  simp only [show (4#32 : BitVec 32) + 32#32 = 36#32 from rfl,
    show (8#32 : BitVec 32) + 32#32 = 40#32 from rfl,
    show (12#32 : BitVec 32) + 32#32 = 44#32 from rfl,
    show (16#32 : BitVec 32) + 32#32 = 48#32 from rfl,
    show (20#32 : BitVec 32) + 32#32 = 52#32 from rfl,
    show (24#32 : BitVec 32) + 32#32 = 56#32 from rfl] at hT1 hT2 hT3 hT4 hT5 hT6
  dsimp only [im0, im1, im2, im3, im4, im5] at hE1 hE2 hE3 hE4 hE5 hE6
  dsimp only [im0, im1, im2, im3, im4, im5] at hT1 hT2 hT3 hT4 hT5 hT6
  simp only [hBase0] at hE1 hE2 hE3 hE4 hE5 hE6
  simp only [hBase0] at hT1 hT2 hT3 hT4 hT5 hT6
  simp (disch := decide) only [rw_writeWord_ne_sameBase hbHi hbAl] at hE1 hE2 hE3 hE4 hE5 hE6
  simp (disch := decide) only [rw_writeWord_ne_sameBase hbHi hbAl] at hT1 hT2 hT3 hT4 hT5 hT6
  -- 3. Tail 1 (limb 7 + fold)
  let cT1 : BioCoreState :=
    ⟨0x0070#32, ⟨ra, sp, gp, base, c7, 0#32, x7_6, bw7, x9_6, base + 28#32, x11, x12, t6,
      x14_6, x15_6⟩, 121665#32, x27, false, none⟩
  have hpT1 : SLBlockPre3 c0Img 0 et2TailOps1 cT1 im6 [] := by
    dsimp only [et2TailOps1, cT1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    refine ⟨trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    simpa only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl, bv32_add_assoc_const,
      show (28#32 : BitVec 32) + 32#32 = 60#32 from rfl] using hLocOff 60 (by omega) (by omega)
  obtain ⟨heT1, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0070 19 et2TailOps1 et2Tail1_chk
    hld6 rfl rfl rfl hpT1
  dsimp only [et2TailOps1, cT1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT1
  have hA7Rd : im6.readWord ((base + 28#32 + 32#32).extractLsb' 2 10) = a7 :=
    et2Write7_readA7 im base t0 t1 t2 t3 t4 t5 t6 hbHi hbAl
  simp only [show (0x0070#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x00ac#32
      from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add, hA7Rd] at heT1
  let e7 := gp - bw7
  have heT1' := coreExec_castEvs heT1 (evs2 := [(0x0070#32, .local), (0x0074#32, .push 3 e7)] ++
    c0LocEvs [0x0076, 0x0078, 0x007c, 0x0080, 0x0084, 0x0088, 0x008c, 0x0090, 0x0092, 0x0094,
      0x0096, 0x0098, 0x009c, 0x00a0, 0x00a4, 0x00a6, 0x00a8]) rfl
  let lo7 := e7 * 121665#32
  let hi7 := Kraken.RISCV.rvMulhu e7 121665#32
  let s7 := lo7 + c7
  let k7a : BitVec 32 := if s7.ult c7 then 1#32 else 0#32
  let t7 := a7 + s7
  let k7b : BitVec 32 := if t7.ult s7 then 1#32 else 0#32
  let c8 := k7b + k7a + hi7
  let top := (c8 <<< 1) ||| t7.ushiftRight 31
  let fold := top * 19#32
  let t7' := (t7 <<< 1).ushiftRight 1
  -- 4. Seven fold-and-push steps (0x00ac .. 0x0100) + final limb 7 + ret
  obtain ⟨r0, k0, heF0, hk0, hR0⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := fold) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := t7) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F0_chk rfl hld6 (hLocOff 0 (by omega) (by omega))
  obtain ⟨r1, k1, heF1, hk1, hR1⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := k0) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := r0) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F1_chk rfl hld6 (hLocOff 4 (by omega) (by omega))
  obtain ⟨r2, k2, heF2, hk2, hR2⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := k1) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := r1) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F2_chk rfl hld6 (hLocOff 8 (by omega) (by omega))
  obtain ⟨r3, k3, heF3, hk3, hR3⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := k2) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := r2) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F3_chk rfl hld6 (hLocOff 12 (by omega) (by omega))
  obtain ⟨r4, k4, heF4, hk4, hR4⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := k3) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := r3) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F4_chk rfl hld6 (hLocOff 16 (by omega) (by omega))
  obtain ⟨r5, k5, heF5, hk5, hR5⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := k4) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := r4) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F5_chk rfl hld6 (hLocOff 20 (by omega) (by omega))
  obtain ⟨r6, k6, heF6, hk6, hR6⟩ := et2_fold_step_exec (im := im6) (ra := ra) (sp := sp) (x3 := gp)
    (x4 := base) (carry := k5) (x6 := t7.ushiftRight 31) (x7 := k7a) (x8 := bw7) (x9 := 19#32)
    (base := base) (x11 := x11) (x12 := x12) (x13 := r5) (x14 := t7') (x15 := hi7) (x26 :=
      121665#32)
    (x27 := x27) et2F6_chk rfl hld6 (hLocOff 24 (by omega) (by omega))
  obtain ⟨heT2, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0100 2 et2TailOps2 et2Tail2_chk
    (c := ⟨0x0100#32, ⟨ra, sp, gp, base, k6, t7.ushiftRight 31, k7a, bw7, 19#32, base, x11, x12,
      r6, t7', hi7⟩, 121665#32, x27, false, none⟩) (im := im6) (inVals := []) hld6 rfl rfl rfl
    (by dsimp only [et2TailOps2, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial,
      trivial⟩)
  dsimp only [et2TailOps2, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT2
  simp only [show (0x0100#32 : BitVec 32) + 2#32 + 2#32 = 0x0104#32 from rfl] at heT2
  have heRet := coreExec_ret_at c0Img 0 0x0104 et2Ret_chk hld6 (c := ⟨0x0104#32,
    ⟨ra, sp, gp, base, k6, t7.ushiftRight 31, k7a, bw7, 19#32, base, x11, x12, r6, t7' + k6, hi7⟩,
    121665#32, x27, false, none⟩) rfl rfl rfl
  have heAll := heL.trans (heT1'.trans (heF0.trans (heF1.trans (heF2.trans (heF3.trans
    (heF4.trans (heF5.trans (heF6.trans (heT2.trans heRet)))))))))
  -- Simplify reads of t0..t6 from im6
  have ⟨hT0R, hT1R, hT2R, hT3R, hT4R, hT5R, hT6R⟩ :=
    et2Write7_reads im base t0 t1 t2 t3 t4 t5 t6 hbHi hbAl
  rw [hT0R] at hR0; rw [hT1R] at hR1; rw [hT2R] at hR2; rw [hT3R] at hR3
  rw [hT4R] at hR4; rw [hT5R] at hR5; rw [hT6R] at hR6
  -- Exact arithmetic for limb 7, fold, and r7
  have ⟨he7Nat, hT7Eq, hTopNat, hFoldNat, ht7'Nat, hr7Nat⟩ :=
    et2_tail_arith a7 gp bw7 c7 k6 hPre.2.2.1 hbw7 hc7 hk6
  refine ⟨e0, e1, e2, e3, e4, e5, e6, e7, r0, r1, r2, r3, r4, r5, r6, t7' + k6, _, im6,
    coreExec_castEvs heAll ?_, hld6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [c0FeET2Evs, List.cons_append, List.nil_append, List.append_assoc]
  · intro idx hOut
    exact et2Write7_outside im base t0 t1 t2 t3 t4 t5 t6 hbHi hbAl idx hOut
  · -- Prove (limbs32Val E + limbs32Val BB) % p25519 = limbs32Val AA % p25519
    have hAA : readWords im (base + 32#32) 8 =
        [im.readWord ((base + 32#32).extractLsb' 2 10),
         im.readWord ((base + 36#32).extractLsb' 2 10),
         im.readWord ((base + 40#32).extractLsb' 2 10),
         im.readWord ((base + 44#32).extractLsb' 2 10),
         im.readWord ((base + 48#32).extractLsb' 2 10),
         im.readWord ((base + 52#32).extractLsb' 2 10),
         im.readWord ((base + 56#32).extractLsb' 2 10), a7] := by
      simp only [readWords, bv32_add_assoc_const]; rfl
    have hBB : readWords im (base + 64#32) 8 =
        [im.readWord ((base + 64#32).extractLsb' 2 10),
         im.readWord ((base + 68#32).extractLsb' 2 10),
         im.readWord ((base + 72#32).extractLsb' 2 10),
         im.readWord ((base + 76#32).extractLsb' 2 10),
         im.readWord ((base + 80#32).extractLsb' 2 10),
         im.readWord ((base + 84#32).extractLsb' 2 10),
         im.readWord ((base + 88#32).extractLsb' 2 10), b7] := by
      simp only [readWords, bv32_add_assoc_const]; rfl
    rw [hAA, hBB]
    have hEqE : limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7] +
        limbs32Val [im.readWord ((base + 64#32).extractLsb' 2 10),
          im.readWord ((base + 68#32).extractLsb' 2 10),
          im.readWord ((base + 72#32).extractLsb' 2 10),
          im.readWord ((base + 76#32).extractLsb' 2 10),
          im.readWord ((base + 80#32).extractLsb' 2 10),
          im.readWord ((base + 84#32).extractLsb' 2 10),
          im.readWord ((base + 88#32).extractLsb' 2 10), b7] =
        limbs32Val [im.readWord ((base + 32#32).extractLsb' 2 10),
          im.readWord ((base + 36#32).extractLsb' 2 10),
          im.readWord ((base + 40#32).extractLsb' 2 10),
          im.readWord ((base + 44#32).extractLsb' 2 10),
          im.readWord ((base + 48#32).extractLsb' 2 10),
          im.readWord ((base + 52#32).extractLsb' 2 10),
          im.readWord ((base + 56#32).extractLsb' 2 10), a7] + qE.toNat * p25519 := by
      dsimp only [limbs32Val]
      exact et2_recombine_E _ _ _ _ _ _ _ a7.toNat _ _ _ _ _ _ _ b7.toNat
        e0.toNat e1.toNat e2.toNat e3.toNat e4.toNat e5.toNat e6.toNat e7.toNat
        qE.toNat s0.toNat gp.toNat bw1.toNat bw2.toNat bw3.toNat bw4.toNat bw5.toNat bw6.toNat
        bw7.toNat hPre.2.1 hPre.2.2.2 hE0 hE1 hE2 hE3 hE4 hE5 hE6 he7Nat
        (Nat.le_trans hbw7 (Nat.le_trans (by decide : 2 ≤ 2 ^ 31) hPre.2.2.1))
    rw [hEqE, Nat.add_mul_mod_self_right]
  · -- Prove limbs32Val R % p25519 = (limbs32Val AA + 121665 * limbs32Val E) % p25519
    have hAA : readWords im (base + 32#32) 8 =
        [im.readWord ((base + 32#32).extractLsb' 2 10),
         im.readWord ((base + 36#32).extractLsb' 2 10),
         im.readWord ((base + 40#32).extractLsb' 2 10),
         im.readWord ((base + 44#32).extractLsb' 2 10),
         im.readWord ((base + 48#32).extractLsb' 2 10),
         im.readWord ((base + 52#32).extractLsb' 2 10),
         im.readWord ((base + 56#32).extractLsb' 2 10), a7] := by
      simp only [readWords, bv32_add_assoc_const]; rfl
    rw [hAA]
    have hEqT : limbs32Val [r0, r1, r2, r3, r4, r5, r6, t7' + k6] + top.toNat * p25519 =
        limbs32Val [im.readWord ((base + 32#32).extractLsb' 2 10),
          im.readWord ((base + 36#32).extractLsb' 2 10),
          im.readWord ((base + 40#32).extractLsb' 2 10),
          im.readWord ((base + 44#32).extractLsb' 2 10),
          im.readWord ((base + 48#32).extractLsb' 2 10),
          im.readWord ((base + 52#32).extractLsb' 2 10),
          im.readWord ((base + 56#32).extractLsb' 2 10), a7] +
        121665 * limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7] := by
      dsimp only [limbs32Val]
      simp only [BitVec.toNat_zero] at hT0
      exact et2_recombine_T _ _ _ _ _ _ _ a7.toNat e0.toNat e1.toNat e2.toNat e3.toNat e4.toNat
        e5.toNat e6.toNat e7.toNat t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat t5.toNat t6.toNat
        t7.toNat r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat r5.toNat r6.toNat (t7' + k6).toNat
        c1.toNat c2.toNat c3.toNat c4.toNat c5.toNat c6.toNat c7.toNat c8.toNat top.toNat
        fold.toNat t7'.toNat k0.toNat k1.toNat k2.toNat k3.toNat k4.toNat k5.toNat k6.toNat
        hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7Eq hTopNat hFoldNat ht7'Nat hr7Nat
        hR0 hR1 hR2 hR3 hR4 hR5 hR6
    rw [← hEqT, Nat.add_mul_mod_self_right]

/-! ## 3. Signed-by-Unsigned / Signed MAC Arithmetic & `c0_sg_limb0` (`0x0ab4`) -/

private theorem bv32_srai31_toInt (x : BitVec 32) :
    (x.sshiftRight 31).toInt = if x.toInt < 0 then -1 else 0 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo := x.le_toInt; have hhi := x.toInt_lt; split <;> omega

private theorem bv32_toInt_eq_toNat_add_srai31 (x : BitVec 32) :
    x.toInt = (x.toNat : Int) + 2 ^ 32 * (x.sshiftRight 31).toInt := by
  rw [bv32_srai31_toInt, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt; split <;> split <;> omega

private theorem int_mul_nonneg_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : 0 ≤ b) (hb2 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : (-A) * b ≤ a * b := Int.mul_le_mul_of_nonneg_right ha1 hb1
  have h2 : a * b ≤ A * b := Int.mul_le_mul_of_nonneg_right ha2 hb1
  have h3 : A * b ≤ A * B := Int.mul_le_mul_of_nonneg_left hb2 (by omega)
  have h4 : -(A * B) ≤ (-A) * b := by rw [Int.neg_mul]; omega
  exact ⟨Int.le_trans h4 h1, Int.le_trans h2 h3⟩

private theorem int_mul_sym_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  by_cases hb : 0 ≤ b
  · exact int_mul_nonneg_bound ha1 ha2 hb hb2
  · have hnb : 0 ≤ -b := by omega
    have h := int_mul_nonneg_bound ha1 ha2 hnb (by omega : -b ≤ B)
    rw [Int.mul_neg] at h
    exact ⟨by omega, by omega⟩

private theorem bv32_mul_mulhsu_eq (s u : BitVec 32) :
    ((s * u).toNat : Int) + 2 ^ 32 * (Kraken.RISCV.rvMulhsu s u).toInt =
      s.toInt * (u.toNat : Int) := by
  have hlo : ((s * u).toNat : Int) = (s.toInt * (u.toNat : Int)) % (2 ^ 32 : Int) := by
    have hs := s.le_toInt; have hs2 := s.toInt_lt; have hu := u.isLt
    have hmod : (s.toNat : Int) % (2 ^ 32 : Int) = (s.toInt % (2 ^ 32 : Int)) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmul : ((s * u).toNat : Int) = ((s.toNat : Int) * (u.toNat : Int)) % (2 ^ 32 : Int) := by
      simp [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hmul, Int.mul_emod, hmod, ← Int.mul_emod]
  have hhi : (Kraken.RISCV.rvMulhsu s u).toInt = (s.toInt * (u.toNat : Int)) / (2 ^ 32 : Int) := by
    have hs := s.le_toInt; have hs2 := s.toInt_lt; have hu := u.isLt
    have ⟨hprod_lo', hprod_hi'⟩ := int_mul_nonneg_bound (a := s.toInt) (b := (u.toNat : Int))
      (A := 2 ^ 31) (B := 2 ^ 32 - 1) (by omega) (by omega) (by omega) (by omega)
    have hprod_lo : (-2 ^ 63 : Int) ≤ s.toInt * (u.toNat : Int) := by omega
    have hprod_hi : s.toInt * (u.toNat : Int) < 2 ^ 63 := by omega
    simp only [Kraken.RISCV.rvMulhsu]
    have hse : (s.signExtend 64).toInt = s.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hze : (u.zeroExtend 64).toInt = (u.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]
      split <;> omega
    have hpm : (s.signExtend (32 + 32) * u.zeroExtend (32 + 32)).toInt = s.toInt *
      (u.toNat : Int) := by
      rw [BitVec.toInt_mul, hse, hze, Int.bmod_eq_of_le (by omega) (by omega)]
    let P := s.signExtend (32 + 32) * u.zeroExtend (32 + 32)
    have hPNat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := P.isLt; exact Nat.mod_eq_of_lt (by omega)
    have hPI : P.toInt = s.toInt * (u.toNat : Int) := hpm
    rw [BitVec.toInt_eq_toNat_cond, hPNat]
    rw [BitVec.toInt_eq_toNat_cond] at hPI
    have hPLt := P.isLt
    split at hPI <;> split <;> omega
  rw [hlo, hhi]; omega

private theorem bv32_mul_mulh_eq (s t : BitVec 32) :
    ((s * t).toNat : Int) + 2 ^ 32 * (Kraken.RISCV.rvMulh s t).toInt = s.toInt * t.toInt := by
  have hs := s.le_toInt; have hs2 := s.toInt_lt; have ht := t.le_toInt; have ht2 := t.toInt_lt
  have hlo : ((s * t).toNat : Int) = (s.toInt * t.toInt) % (2 ^ 32 : Int) := by
    have hms : (s.toNat : Int) % (2 ^ 32 : Int) = s.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmt : (t.toNat : Int) % (2 ^ 32 : Int) = t.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmul : ((s * t).toNat : Int) = ((s.toNat : Int) * (t.toNat : Int)) % (2 ^ 32 : Int) := by
      simp [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hmul, Int.mul_emod, hms, hmt, ← Int.mul_emod]
  have hhi : (Kraken.RISCV.rvMulh s t).toInt = (s.toInt * t.toInt) / (2 ^ 32 : Int) := by
    have ⟨hprod_lo', hprod_hi'⟩ := int_mul_sym_bound (a := s.toInt) (b := t.toInt)
      (A := 2 ^ 31) (B := 2 ^ 31) (by omega) (by omega) (by omega) (by omega)
    have hprod_lo : (-2 ^ 63 : Int) ≤ s.toInt * t.toInt := by omega
    have hprod_hi : s.toInt * t.toInt < 2 ^ 63 := by omega
    simp only [Kraken.RISCV.rvMulh]
    have hse1 : (s.signExtend 64).toInt = s.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hse2 : (t.signExtend 64).toInt = t.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hpm : (s.signExtend (32 + 32) * t.signExtend (32 + 32)).toInt = s.toInt * t.toInt := by
      rw [BitVec.toInt_mul, hse1, hse2, Int.bmod_eq_of_le (by omega) (by omega)]
    let P := s.signExtend (32 + 32) * t.signExtend (32 + 32)
    have hPNat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := P.isLt; exact Nat.mod_eq_of_lt (by omega)
    have hPI : P.toInt = s.toInt * t.toInt := hpm
    rw [BitVec.toInt_eq_toNat_cond, hPNat]
    rw [BitVec.toInt_eq_toNat_cond] at hPI
    have hPLt := P.isLt
    split at hPI <;> split <;> omega
  rw [hlo, hhi]; omega

private theorem bv32_srli30_toNat (x : BitVec 32) :
    (x.ushiftRight 30).toNat = x.toNat / 2 ^ 30 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_srli30_lt4 (x : BitVec 32) : (x.ushiftRight 30).toNat < 4 := by
  rw [bv32_srli30_toNat]; have := x.isLt; omega

private theorem bv32_srli30_nonneg (x : BitVec 32) : 0 ≤ (x.ushiftRight 30).toInt := by
  have h := bv32_srli30_lt4 x; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem bv32_splice30_toNat (hi lo2 : BitVec 32) (hlo : lo2.toNat < 4) :
    ((hi <<< 2) ||| lo2).toNat + 2 ^ 32 * (hi.ushiftRight 30).toNat =
      4 * hi.toNat + lo2.toNat := by
  have hhi := hi.isLt
  have hsh : (hi <<< 2).toNat = (hi.toNat % 2 ^ 30) * 4 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hsr := bv32_srli30_toNat hi
  have hor : ((hi <<< 2) ||| lo2).toNat = (hi <<< 2).toNat + lo2.toNat := by
    rw [BitVec.toNat_or, hsh, Nat.mul_comm _ 4]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 2) (b := lo2.toNat) hlo (hi.toNat % 2 ^ 30)).symm
  rw [hor, hsh, hsr]; omega

private theorem bv32_splice30_top_toInt (lo hi : BitVec 32)
    (hhi : -2 ^ 29 ≤ hi.toInt ∧ hi.toInt < 2 ^ 29) :
    (lo.ushiftRight 30 ||| (hi <<< 2)).toInt = 4 * hi.toInt + (lo.ushiftRight 30).toNat := by
  have hlo4 := bv32_srli30_lt4 lo
  have hhiSh : (hi <<< 2).toInt = 4 * hi.toInt := by
    have h1 : hi <<< 2 = (hi + hi) + (hi + hi) := by grind
    have h2 : (hi + hi).toInt = 2 * hi.toInt := by
      rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]; omega
    rw [h1, BitVec.toInt_add, h2, Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hdisj : (lo.ushiftRight 30 ||| (hi <<< 2)) = (hi <<< 2) + lo.ushiftRight 30 := by
    apply BitVec.eq_of_toNat_eq
    have hsh0 : (hi <<< 2).toNat % 4 = 0 := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hshLt := (hi <<< 2).isLt
    rw [BitVec.toNat_or, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.or_comm]
    have hq : (hi <<< 2).toNat = 2 ^ 2 * ((hi <<< 2).toNat / 4) := by omega
    rw [hq]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 2) (b := (lo.ushiftRight 30).toNat) hlo4 _).symm
  rw [hdisj, BitVec.toInt_add, hhiSh]
  have hloI : (lo.ushiftRight 30).toInt = (lo.ushiftRight 30).toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [hloI, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem sg_mac_u_arith (u v f g c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let p1 := u * f
    let h1 := Kraken.RISCV.rvMulhsu u f
    let p2 := v * g
    let h2 := Kraken.RISCV.rvMulhsu v g
    let s1 := p1 + p2
    let k1 : BitVec 32 := if s1.ult p2 then 1#32 else 0#32
    let s2 := s1 + c
    let k2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
    let c' := c.sshiftRight 31 + (h1 + h2) + k1 + k2
    c'.toInt.natAbs ≤ 2 ^ 30 ∧
    (s2.toNat : Int) + 2 ^ 32 * c'.toInt = u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) +
      c.toInt := by
  dsimp only
  have hm1 := bv32_mul_mulhsu_eq u f
  have hm2 := bv32_mul_mulhsu_eq v g
  have ha1 := bv32_add_carry_eq (u * f) (v * g)
  have ha2 := bv32_add_carry_eq (u * f + v * g) c
  have hcEq := bv32_toInt_eq_toNat_add_srai31 c
  have hsr := bv32_srai31_toInt c
  have hf := f.isLt; have hg := g.isLt
  have hufB := int_mul_nonneg_bound (A := (u.toInt.natAbs : Int)) (B := 2 ^ 32 - 1)
    (by omega) (by omega) (by omega) (by omega) (a := u.toInt) (b := (f.toNat : Int))
  have hvgB := int_mul_nonneg_bound (A := (v.toInt.natAbs : Int)) (B := 2 ^ 32 - 1)
    (by omega) (by omega) (by omega) (by omega) (a := v.toInt) (b := (g.toNat : Int))
  have h1B : (-2 ^ 30 : Int) ≤ (Kraken.RISCV.rvMulhsu u f).toInt ∧
      (Kraken.RISCV.rvMulhsu u f).toInt ≤ 2 ^ 30 := by
    have : (u * f).toNat < 2 ^ 32 := (u * f).isLt; omega
  have h2B : (-2 ^ 30 : Int) ≤ (Kraken.RISCV.rvMulhsu v g).toInt ∧
      (Kraken.RISCV.rvMulhsu v g).toInt ≤ 2 ^ 30 := by
    have : (v * g).toNat < 2 ^ 32 := (v * g).isLt; omega
  have h12B : (-2 ^ 30 - 1 : Int) ≤
      (Kraken.RISCV.rvMulhsu u f).toInt + (Kraken.RISCV.rvMulhsu v g).toInt ∧
      (Kraken.RISCV.rvMulhsu u f).toInt + (Kraken.RISCV.rvMulhsu v g).toInt ≤ 2 ^ 30 := by
    have huf : (u * f).toNat < 2 ^ 32 := (u * f).isLt
    have hvg : (v * g).toNat < 2 ^ 32 := (v * g).isLt
    omega
  have hk1 : (if (u * f + v * g).ult (v * g) then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g).ult (v * g) then 1 else 0 := by split <;> rfl
  have hk2 : (if (u * f + v * g + c).ult c then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g + c).ult c then 1 else 0 := by split <;> rfl
  have h12 : (Kraken.RISCV.rvMulhsu u f + Kraken.RISCV.rvMulhsu v g).toInt =
      (Kraken.RISCV.rvMulhsu u f).toInt + (Kraken.RISCV.rvMulhsu v g).toInt := by
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  have hA : (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u f + Kraken.RISCV.rvMulhsu v g)).toInt =
      (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulhsu u f).toInt +
      (Kraken.RISCV.rvMulhsu v g).toInt := by
    rw [BitVec.toInt_add, h12, Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hB : (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u f + Kraken.RISCV.rvMulhsu v g) +
      (if (u * f + v * g).ult (v * g) then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulhsu u f).toInt +
      (Kraken.RISCV.rvMulhsu v g).toInt + (if (u * f + v * g).ult (v * g) then 1 else 0) := by
    rw [BitVec.toInt_add, hA, hk1]
    generalize (u * f + v * g).ult (v * g) = b1
    clear hm1 hm2 ha1 ha2 hcEq hufB hvgB hk1 hk2 h12 hA
    rw [Int.bmod_eq_of_le (by cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (by cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)]
  have hC : (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u f + Kraken.RISCV.rvMulhsu v g) +
      (if (u * f + v * g).ult (v * g) then 1#32 else 0#32) +
      (if (u * f + v * g + c).ult c then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulhsu u f).toInt +
      (Kraken.RISCV.rvMulhsu v g).toInt + (if (u * f + v * g).ult (v * g) then 1 else 0) +
      (if (u * f + v * g + c).ult c then 1 else 0) := by
    rw [BitVec.toInt_add, hB, hk2]
    generalize (u * f + v * g).ult (v * g) = b1
    generalize (u * f + v * g + c).ult c = b2
    clear hm1 hm2 ha1 ha2 hcEq hufB hvgB hk1 hk2 h12 hA hB
    rw [Int.bmod_eq_of_le
      (by cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (by cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)]
  have hEq : ((u * f + v * g + c).toNat : Int) + 2 ^ 32 *
      (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u f + Kraken.RISCV.rvMulhsu v g) +
        (if (u * f + v * g).ult (v * g) then 1#32 else 0#32) +
        (if (u * f + v * g + c).ult c then 1#32 else 0#32)).toInt =
      u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) + c.toInt := by
    rw [hC]; clear hufB hvgB h1B h2B h12B hk1 hk2 h12 hA hB hC hsr hf hg huv hc
    cases hb1 : (u * f + v * g).ult (v * g) <;> cases hb2 : (u * f + v * g + c).ult c <;>
      simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at ha1 ha2 ⊢ <;> omega
  refine ⟨?_, hEq⟩
  have hs2 := (u * f + v * g + c).isLt
  clear hm1 hm2 ha1 ha2 hcEq hsr h1B h2B h12B hk1 hk2 h12 hA hB hC
  omega

private theorem sg_mac_s_arith (u v f g c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let p1 := u * f
    let h1 := Kraken.RISCV.rvMulh u f
    let p2 := v * g
    let h2 := Kraken.RISCV.rvMulh v g
    let s1 := p1 + p2
    let k1 : BitVec 32 := if s1.ult p2 then 1#32 else 0#32
    let s2 := s1 + c
    let k2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
    let c' := c.sshiftRight 31 + (h1 + h2) + k1 + k2
    c'.toInt.natAbs ≤ 2 ^ 30 ∧
    (s2.toNat : Int) + 2 ^ 32 * c'.toInt = u.toInt * f.toInt + v.toInt * g.toInt + c.toInt := by
  dsimp only
  have hm1 := bv32_mul_mulh_eq u f
  have hm2 := bv32_mul_mulh_eq v g
  have ha1 := bv32_add_carry_eq (u * f) (v * g)
  have ha2 := bv32_add_carry_eq (u * f + v * g) c
  have hcEq := bv32_toInt_eq_toNat_add_srai31 c
  have hsr := bv32_srai31_toInt c
  have hf1 := f.le_toInt; have hf2 := f.toInt_lt; have hg1 := g.le_toInt; have hg2 := g.toInt_lt
  have hufB := int_mul_sym_bound (A := (u.toInt.natAbs : Int)) (B := 2 ^ 31)
    (by omega) (by omega) (by omega) (by omega) (a := u.toInt) (b := f.toInt)
  have hvgB := int_mul_sym_bound (A := (v.toInt.natAbs : Int)) (B := 2 ^ 31)
    (by omega) (by omega) (by omega) (by omega) (a := v.toInt) (b := g.toInt)
  have h1B : (-2 ^ 29 - 1 : Int) ≤ (Kraken.RISCV.rvMulh u f).toInt ∧
      (Kraken.RISCV.rvMulh u f).toInt ≤ 2 ^ 29 := by
    have : (u * f).toNat < 2 ^ 32 := (u * f).isLt; omega
  have h2B : (-2 ^ 29 - 1 : Int) ≤ (Kraken.RISCV.rvMulh v g).toInt ∧
      (Kraken.RISCV.rvMulh v g).toInt ≤ 2 ^ 29 := by
    have : (v * g).toNat < 2 ^ 32 := (v * g).isLt; omega
  have hk1 : (if (u * f + v * g).ult (v * g) then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g).ult (v * g) then 1 else 0 := by split <;> rfl
  have hk2 : (if (u * f + v * g + c).ult c then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g + c).ult c then 1 else 0 := by split <;> rfl
  have h12 : (Kraken.RISCV.rvMulh u f + Kraken.RISCV.rvMulh v g).toInt =
      (Kraken.RISCV.rvMulh u f).toInt + (Kraken.RISCV.rvMulh v g).toInt := by
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  have hA : (c.sshiftRight 31 + (Kraken.RISCV.rvMulh u f + Kraken.RISCV.rvMulh v g)).toInt =
      (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulh u f).toInt +
      (Kraken.RISCV.rvMulh v g).toInt := by
    rw [BitVec.toInt_add, h12, Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hB : (c.sshiftRight 31 + (Kraken.RISCV.rvMulh u f + Kraken.RISCV.rvMulh v g) +
      (if (u * f + v * g).ult (v * g) then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulh u f).toInt +
      (Kraken.RISCV.rvMulh v g).toInt + (if (u * f + v * g).ult (v * g) then 1 else 0) := by
    rw [BitVec.toInt_add, hA, hk1]
    generalize (u * f + v * g).ult (v * g) = b1
    clear hm1 hm2 ha1 ha2 hcEq hufB hvgB hk1 hk2 h12 hA
    rw [Int.bmod_eq_of_le (by cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (by cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)]
  have hC : (c.sshiftRight 31 + (Kraken.RISCV.rvMulh u f + Kraken.RISCV.rvMulh v g) +
      (if (u * f + v * g).ult (v * g) then 1#32 else 0#32) +
      (if (u * f + v * g + c).ult c then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulh u f).toInt +
      (Kraken.RISCV.rvMulh v g).toInt + (if (u * f + v * g).ult (v * g) then 1 else 0) +
      (if (u * f + v * g + c).ult c then 1 else 0) := by
    rw [BitVec.toInt_add, hB, hk2]
    generalize (u * f + v * g).ult (v * g) = b1
    generalize (u * f + v * g + c).ult c = b2
    clear hm1 hm2 ha1 ha2 hcEq hufB hvgB hk1 hk2 h12 hA hB
    rw [Int.bmod_eq_of_le
      (by cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (by cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)]
  have hEq : ((u * f + v * g + c).toNat : Int) + 2 ^ 32 *
      (c.sshiftRight 31 + (Kraken.RISCV.rvMulh u f + Kraken.RISCV.rvMulh v g) +
        (if (u * f + v * g).ult (v * g) then 1#32 else 0#32) +
        (if (u * f + v * g + c).ult c then 1#32 else 0#32)).toInt =
      u.toInt * f.toInt + v.toInt * g.toInt + c.toInt := by
    rw [hC]; clear hufB hvgB h1B h2B hk1 hk2 h12 hA hB hC hsr hf1 hf2 hg1 hg2 huv hc
    cases hb1 : (u * f + v * g).ult (v * g) <;> cases hb2 : (u * f + v * g + c).ult c <;>
      simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at ha1 ha2 ⊢ <;> omega
  refine ⟨?_, hEq⟩
  have hs2 := (u * f + v * g + c).isLt
  clear hm1 hm2 ha1 ha2 hcEq hsr h1B h2B hk1 hk2 h12 hA hB hC
  omega

/-! ### `c0_sg_limb0` (`0x0ab4..0x0ae8`) -/

private noncomputable def sgLimb0Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0ab4, .lw .x13 .x11 0, 2), (0x0ab6, .lw .x14 .x12 0, 2),
   (0x0ab8, .bin .mul .x15 .x8 .x13, 4), (0x0abc, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x0ac0, .bin .mul .x13 .x9 .x14, 4), (0x0ac4, .bin .mulhsu .x4 .x9 .x14, 4),
   (0x0ac8, .bin .add .x15 .x15 .x13, 2), (0x0aca, .bin .sltu .x13 .x15 .x13, 4),
   (0x0ace, .bin .add .x3 .x3 .x4, 2), (0x0ad0, .bin .add .x3 .x3 .x13, 2),
   (0x0ad2, .imm .srli .x15 .x15 30, 2), (0x0ad4, .lw .x13 .x11 4, 2),
   (0x0ad6, .lw .x14 .x12 4, 2), (0x0ad8, .bin .mul .x13 .x8 .x13, 4),
   (0x0adc, .bin .mul .x14 .x9 .x14, 4), (0x0ae0, .bin .add .x13 .x13 .x14, 2),
   (0x0ae2, .bin .add .x13 .x13 .x3, 2), (0x0ae4, .imm .slli .x13 .x13 2, 2),
   (0x0ae6, .bin .or .x13 .x13 .x15, 2)]

private theorem sgLimb0_chk : c0Img.decodeSLBlock 0x0ab4 19 = some sgLimb0Ops := by decide
private theorem sgLimb0Ret_chk : c0Img.checkRetAt 0x0ae8 = true := by decide

@[expose] public section

def c0SgLimb0Evs : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0ab4, 0x0ab6, 0x0ab8, 0x0abc, 0x0ac0, 0x0ac4, 0x0ac8, 0x0aca, 0x0ace, 0x0ad0,
    0x0ad2, 0x0ad4, 0x0ad6, 0x0ad8, 0x0adc, 0x0ae0, 0x0ae2, 0x0ae4, 0x0ae6, 0x0ae8]

/-- Signed 9-limb (288-bit two's-complement) integer value, matching `X25519_1Bio`. -/
def limbs9Signed3 (ws : List (BitVec 32)) : Int :=
  match ws with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8] =>
    (limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] : Int) + 2 ^ 256 * w8.toInt
  | _ => 0

end

public theorem c0_sg_limb0_spec {c : BioCoreState} {im : Imem} {fPtr gPtr u v : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0ab4#32) (hu : c.regs.X8 = u) (hv : c.regs.X9 = v)
    (hf : c.regs.X11 = fPtr) (hg : c.regs.X12 = gPtr)
    (hfHi : fPtr.toNat + 8 ≤ 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat + 8 ≤ 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let f0 := im.readWord (fPtr.extractLsb' 2 10)
    let f1 := im.readWord ((fPtr + 4#32).extractLsb' 2 10)
    let g0 := im.readWord (gPtr.extractLsb' 2 10)
    let g1 := im.readWord ((gPtr + 4#32).extractLsb' 2 10)
    ∃ c',
      CoreExec c0Img 0 c0SgLimb0Evs c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X5 = c.regs.X5 ∧ c'.regs.X6 = c.regs.X6 ∧ c'.regs.X7 = c.regs.X7 ∧
      c'.regs.X8 = u ∧ c'.regs.X9 = v ∧ c'.regs.X10 = c.regs.X10 ∧
      c'.regs.X11 = fPtr ∧ c'.regs.X12 = gPtr ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      (∀ F G : Int,
        F % (2 ^ 64 : Int) = ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) % (2 ^ 64 : Int) →
        G % (2 ^ 64 : Int) = ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) % (2 ^ 64 : Int) →
        (c'.regs.X13.toNat : Int) = ((u.toInt * F + v.toInt * G) / 2 ^ 30) % (2 ^ 32 : Int)) := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, x6, x7, cx8, cx9, x10, cx11, cx12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hu hv hf hg ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hu.symm with rfl
  rcases hv.symm with rfl; rcases hf.symm with rfl; rcases hg.symm with rfl
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨by omega, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨by omega, hgAl⟩
  have hf4 : isLocalWordAddr (fPtr + (4 : Int64).toBitVec.setWidth 32) := by
    simp only [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl]
    exact ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have hg4 : isLocalWordAddr (gPtr + (4 : Int64).toBitVec.setWidth 32) := by
    simp only [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl]
    exact ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  let cIn : BioCoreState :=
    ⟨0x0ab4#32, ⟨ra, sp, x3, x4, x5, x6, x7, u, v, x10, fPtr, gPtr, x13, x14, x15⟩,
      x26, x27, false, none⟩
  have hp : SLBlockPre3 c0Img 0 sgLimb0Ops cIn im [] := by
    dsimp only [sgLimb0Ops, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨hf0, hg0, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, hf4, hg4, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨he, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0ab4 19 sgLimb0Ops sgLimb0_chk
    hload rfl rfl rfl hp
  dsimp only [sgLimb0Ops, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at he
  simp only [show (0x0ab4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 4#32 +
      2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0ae8#32
      from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl, BitVec.add_zero] at he
  let f0 := im.readWord (fPtr.extractLsb' 2 10)
  let g0 := im.readWord (gPtr.extractLsb' 2 10)
  let f1 := im.readWord ((fPtr + 4#32).extractLsb' 2 10)
  let g1 := im.readWord ((gPtr + 4#32).extractLsb' 2 10)
  let lo0 := u * f0 + v * g0
  let hi0 := Kraken.RISCV.rvMulhsu u f0 + Kraken.RISCV.rvMulhsu v g0 +
    (if lo0.ult (v * g0) then 1#32 else 0#32)
  let lo1 := u * f1 + v * g1 + hi0
  have heRet := coreExec_ret_at c0Img 0 0x0ae8 sgLimb0Ret_chk hload (c := ⟨0x0ae8#32,
    ⟨ra, sp, hi0, Kraken.RISCV.rvMulhsu v g0, x5, x6, x7, u, v, x10, fPtr, gPtr,
      (lo1 <<< 2) ||| lo0.ushiftRight 30, v * g1, lo0.ushiftRight 30⟩,
    x26, x27, false, none⟩) rfl rfl rfl
  refine ⟨_, coreExec_castEvs (he.trans heRet) ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [c0SgLimb0Evs, c0LocEvs, List.map, List.cons_append, List.nil_append]
  · intro F G hF hG
    have hmac := sg_mac_u_arith u v f0 g0 0#32 huv (by simp)
    dsimp only at hmac
    have hUlt0 : (u * f0 + v * g0).ult 0#32 = false := by
      rw [BitVec.ult]; simp
    simp only [BitVec.add_zero, show (0#32 : BitVec 32).sshiftRight 31 = 0#32 from rfl,
      BitVec.zero_add, hUlt0, Bool.false_eq_true, ↓reduceIte,
      show (0#32 : BitVec 32).toInt = 0 from rfl] at hmac
    have hlo1Mod : (lo1.toNat : Int) % (2 ^ 32 : Int) =
        (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) + hi0.toInt) % (2 ^ 32 : Int) := by
      have hm1 := bv32_mul_mulhsu_eq u f1
      have hm2 := bv32_mul_mulhsu_eq v g1
      have hhi0 := bv32_toInt_eq_toNat_add_srai31 hi0
      have hNat : (lo1.toNat : Int) =
          ((((u * f1).toNat : Int) + ((v * g1).toNat : Int)) % (2 ^ 32 : Int) +
            (hi0.toNat : Int)) % (2 ^ 32 : Int) := by
        dsimp only [lo1]
        rw [BitVec.toNat_add, BitVec.toNat_add]
        simp only [Int.natCast_emod, Int.natCast_add]; rfl
      rw [hNat]; omega
    have hMod64 : (u.toInt * F + v.toInt * G) % (2 ^ 64 : Int) =
        ((lo0.toNat : Int) + 2 ^ 32 * (lo1.toNat : Int)) % (2 ^ 64 : Int) := by
      have h1 : (u.toInt * F + v.toInt * G) % (2 ^ 64 : Int) =
          (u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) +
           v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))) % (2 ^ 64 : Int) := by
        have huF : (u.toInt * F) % (2 ^ 64 : Int) =
            (u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int))) % (2 ^ 64 : Int) := by
          rw [Int.mul_emod, hF, ← Int.mul_emod]
        have hvG : (v.toInt * G) % (2 ^ 64 : Int) =
            (v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))) % (2 ^ 64 : Int) := by
          rw [Int.mul_emod, hG, ← Int.mul_emod]
        rw [Int.add_emod, huF, hvG, ← Int.add_emod]
      rw [h1]
      have h2 : u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) +
          v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) =
          (lo0.toNat : Int) + 2 ^ 32 * (u.toInt * (f1.toNat : Int) +
            v.toInt * (g1.toNat : Int) + hi0.toInt) := by
        have hEq : (lo0.toNat : Int) + 2 ^ 32 * hi0.toInt =
            u.toInt * (f0.toNat : Int) + v.toInt * (g0.toNat : Int) := by
          simpa [lo0, hi0] using hmac.2
        rw [Int.mul_add, Int.mul_add, Int.mul_left_comm u.toInt (2 ^ 32 : Int),
          Int.mul_left_comm v.toInt (2 ^ 32 : Int), Int.mul_add, Int.mul_add]
        omega
      rw [h2]
      have h3 : (2 ^ 32 * (lo1.toNat : Int)) % (2 ^ 64 : Int) =
          (2 ^ 32 * (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) + hi0.toInt)) %
            (2 ^ 64 : Int) := by
        have := congrArg (fun x => (2 ^ 32 : Int) * x) hlo1Mod
        have hmul : ∀ a : Int, (2 ^ 32 * (a % (2 ^ 32 : Int))) = (2 ^ 32 * a) % (2 ^ 64 : Int) := by
          intro a; omega
        omega
      omega
    have hsp := bv32_splice30_toNat lo1 (lo0.ushiftRight 30) (bv32_srli30_lt4 lo0)
    have hsr := bv32_srli30_toNat lo0
    have hlo0Lt := lo0.isLt; have hlo1Lt := lo1.isLt
    have hResLt := ((lo1 <<< 2) ||| lo0.ushiftRight 30).isLt
    have hDivMod : ∀ x y : Int, x % (2 ^ 64 : Int) = y % (2 ^ 64 : Int) →
        (x / 2 ^ 30) % (2 ^ 32 : Int) = (y / 2 ^ 30) % (2 ^ 32 : Int) := by
      intro x y hxy; omega
    rw [hDivMod _ _ hMod64]
    have hDivEq : ((lo0.toNat : Int) + 2 ^ 32 * (lo1.toNat : Int)) / (2 ^ 30 : Int) =
        ((lo0.ushiftRight 30).toNat : Int) + 4 * (lo1.toNat : Int) := by
      rw [hsr]; omega
    have hspI : (((lo1 <<< 2) ||| lo0.ushiftRight 30).toNat : Int) +
        2 ^ 32 * ((lo1.ushiftRight 30).toNat : Int) =
        4 * (lo1.toNat : Int) + ((lo0.ushiftRight 30).toNat : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hsp
      simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl] using this
    rw [hDivEq, Int.add_comm ((lo0.ushiftRight 30).toNat : Int), ← hspI,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## 4. `c0_sg_update_fg` (`0x0aec..0x0b56`) -/

private noncomputable def sgFgProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0aec, .imm .addi .x5 .x0 0, 2), (0x0aee, .imm .addi .x7 .x0 (-1), 2)]

private noncomputable def sgFgHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0af0, .lw .x13 .x11 0, 2), (0x0af2, .lw .x14 .x12 0, 2),
   (0x0af4, .bin .mul .x15 .x8 .x13, 4)]

private noncomputable def sgFgUOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0afc, .bin .mulhsu .x3 .x8 .x13, 4), (0x0b00, .bin .mul .x13 .x9 .x14, 4),
   (0x0b04, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgFgSOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b4a, .bin .mulh .x3 .x8 .x13, 4), (0x0b4e, .bin .mul .x13 .x9 .x14, 4),
   (0x0b52, .bin .mulh .x4 .x9 .x14, 4)]

private noncomputable def sgFgAccOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b08, .bin .add .x15 .x15 .x13, 2), (0x0b0a, .imm .addi .x11 .x11 4, 2),
   (0x0b0c, .bin .sltu .x13 .x15 .x13, 4), (0x0b10, .bin .add .x15 .x15 .x5, 2),
   (0x0b12, .imm .addi .x12 .x12 4, 2), (0x0b14, .bin .sltu .x14 .x15 .x5, 4),
   (0x0b18, .imm .srai .x5 .x5 31, 4), (0x0b1c, .bin .add .x3 .x3 .x4, 2),
   (0x0b1e, .bin .add .x5 .x5 .x3, 2), (0x0b20, .bin .add .x5 .x5 .x13, 2),
   (0x0b22, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def sgFgStoreOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b28, .imm .slli .x13 .x15 2, 4), (0x0b2c, .bin .or .x13 .x13 .x7, 4),
   (0x0b30, .sw .x13 .x10 0, 2), (0x0b32, .imm .addi .x10 .x10 4, 2)]

private noncomputable def sgFgFootOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b34, .imm .srli .x7 .x15 30, 4), (0x0b38, .imm .addi .x6 .x6 (-1), 4)]

private noncomputable def sgFgEpiOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b40, .imm .slli .x5 .x5 2, 2), (0x0b42, .bin .or .x15 .x7 .x5, 4),
   (0x0b46, .sw .x15 .x10 0, 2)]

private theorem sgFgPro_chk : c0Img.decodeSLBlock 0x0aec 2 = some sgFgProOps := by decide
private theorem sgFgHead_chk : c0Img.decodeSLBlock 0x0af0 3 = some sgFgHeadOps := by decide
private theorem sgFgBeq_chk : c0Img.checkBranchAt 0x0af8 0 .x6 .x0 82 4 = true := by decide
private theorem sgFgU_chk : c0Img.decodeSLBlock 0x0afc 3 = some sgFgUOps := by decide
private theorem sgFgS_chk : c0Img.decodeSLBlock 0x0b4a 3 = some sgFgSOps := by decide
private theorem sgFgSJal_chk : c0Img.checkJalAt 0x0b56 .x0 (-78) 2 = true := by decide
private theorem sgFgAcc_chk : c0Img.decodeSLBlock 0x0b08 11 = some sgFgAccOps := by decide
private theorem sgFgBlt_chk : c0Img.checkBranchAt 0x0b24 2 .x7 .x0 16 4 = true := by decide
private theorem sgFgStore_chk : c0Img.decodeSLBlock 0x0b28 4 = some sgFgStoreOps := by decide
private theorem sgFgFoot_chk : c0Img.decodeSLBlock 0x0b34 2 = some sgFgFootOps := by decide
private theorem sgFgBge_chk : c0Img.checkBranchAt 0x0b3c 3 .x6 .x0 (-76) 4 = true := by decide
private theorem sgFgEpi_chk : c0Img.decodeSLBlock 0x0b40 3 = some sgFgEpiOps := by decide
private theorem sgFgRet_chk : c0Img.checkRetAt 0x0b48 = true := by decide

@[expose] public section

def sgFgIter0Evs : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0af0, 0x0af2, 0x0af4, 0x0af8, 0x0afc, 0x0b00, 0x0b04,
    0x0b08, 0x0b0a, 0x0b0c, 0x0b10, 0x0b12, 0x0b14, 0x0b18, 0x0b1c, 0x0b1e, 0x0b20, 0x0b22,
    0x0b24, 0x0b34, 0x0b38, 0x0b3c]

def sgFgIterMidEvs : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0af0, 0x0af2, 0x0af4, 0x0af8, 0x0afc, 0x0b00, 0x0b04,
    0x0b08, 0x0b0a, 0x0b0c, 0x0b10, 0x0b12, 0x0b14, 0x0b18, 0x0b1c, 0x0b1e, 0x0b20, 0x0b22,
    0x0b24, 0x0b28, 0x0b2c, 0x0b30, 0x0b32, 0x0b34, 0x0b38, 0x0b3c]

def sgFgIterTopEvs : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0af0, 0x0af2, 0x0af4, 0x0af8, 0x0b4a, 0x0b4e, 0x0b52, 0x0b56,
    0x0b08, 0x0b0a, 0x0b0c, 0x0b10, 0x0b12, 0x0b14, 0x0b18, 0x0b1c, 0x0b1e, 0x0b20, 0x0b22,
    0x0b24, 0x0b28, 0x0b2c, 0x0b30, 0x0b32, 0x0b34, 0x0b38, 0x0b3c,
    0x0b40, 0x0b42, 0x0b46, 0x0b48]

def c0SgUpdateFgEvs : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0aec, 0x0aee] ++ sgFgIter0Evs ++
  sgFgIterMidEvs ++ sgFgIterMidEvs ++ sgFgIterMidEvs ++ sgFgIterMidEvs ++
  sgFgIterMidEvs ++ sgFgIterMidEvs ++ sgFgIterMidEvs ++ sgFgIterTopEvs

end

private theorem sg_fg_iter0_exec {im : Imem} {ra sp x3 x4 u v dst fPtr gPtr x13 x14 x15 x26 x27 :
    BitVec 32} (hload : c0Img.Loaded im)
    (hfHi : fPtr.toNat < 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat < 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let f0 := im.readWord (fPtr.extractLsb' 2 10)
    let g0 := im.readWord (gPtr.extractLsb' 2 10)
    ∃ s0 c1 x3' x4' x13' x14' : BitVec 32,
      CoreExec c0Img 0 sgFgIter0Evs
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, 0#32, 8#32, 0xffffffff#32, u, v, dst, fPtr, gPtr, x13, x14,
          x15⟩, x26, x27, false, none⟩ im
        ⟨0x0af0#32, ⟨ra, sp, x3', x4', c1, 7#32, s0.ushiftRight 30, u, v, dst, fPtr + 4#32,
          gPtr + 4#32, x13', x14', s0⟩, x26, x27, false, none⟩ im ∧
      c1.toInt.natAbs ≤ 2 ^ 30 ∧
      (s0.toNat : Int) + 2 ^ 32 * c1.toInt = u.toInt * (f0.toNat : Int) + v.toInt *
        (g0.toNat : Int) := by
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hfHi, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hgHi, hgAl⟩
  obtain ⟨heH, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0af0 3 sgFgHeadOps sgFgHead_chk
    (c := ⟨0x0af0#32, ⟨ra, sp, x3, x4, 0#32, 8#32, 0xffffffff#32, u, v, dst, fPtr, gPtr, x13, x14,
      x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
        exact ⟨hf0, hg0, trivial, trivial⟩)
  dsimp only [sgFgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH
  simp only [show (0x0af0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0af8#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heH
  let f0 := im.readWord (fPtr.extractLsb' 2 10)
  let g0 := im.readWord (gPtr.extractLsb' 2 10)
  have heBeq := coreExec_branch_tgt c0Img 0 0x0af8 0 .x6 .x0 82 4 0x0b4a#32 0x0afc#32
    sgFgBeq_chk rfl rfl hload (c := ⟨0x0af8#32,
      ⟨ra, sp, x3, x4, 0#32, 8#32, 0xffffffff#32, u, v, dst, fPtr, gPtr, f0, g0, u * f0⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 0 8#32 0#32 = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at heBeq
  obtain ⟨heU, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0afc 3 sgFgUOps sgFgU_chk
    (c := ⟨0x0afc#32,
      ⟨ra, sp, x3, x4, 0#32, 8#32, 0xffffffff#32, u, v, dst, fPtr, gPtr, f0, g0, u * f0⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgUOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial, trivial,
      trivial⟩)
  dsimp only [sgFgUOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heU
  simp only [show (0x0afc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x0b08#32 from rfl] at heU
  let h1 := Kraken.RISCV.rvMulhsu u f0
  let h2 := Kraken.RISCV.rvMulhsu v g0
  obtain ⟨heA, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b08 11 sgFgAccOps sgFgAcc_chk
    (c := ⟨0x0b08#32,
      ⟨ra, sp, h1, h2, 0#32, 8#32, 0xffffffff#32, u, v, dst, fPtr, gPtr, v * g0, g0, u * f0⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgAccOps, SLBlockPre3, MiniPre3, execMini3]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩)
  dsimp only [sgFgAccOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA
  simp only [show (0x0b08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 2#32 + 2#32 = 0x0b24#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at heA
  let s1 := u * f0 + v * g0
  let k1 : BitVec 32 := if s1.ult (v * g0) then 1#32 else 0#32
  let s0 := s1 + 0#32
  let k2 : BitVec 32 := if s0.ult 0#32 then 1#32 else 0#32
  let c1 := (0#32 : BitVec 32).sshiftRight 31 + (h1 + h2) + k1 + k2
  have heBlt := coreExec_branch_tgt c0Img 0 0x0b24 2 .x7 .x0 16 4 0x0b34#32 0x0b28#32
    sgFgBlt_chk rfl rfl hload (c := ⟨0x0b24#32,
      ⟨ra, sp, h1 + h2, h2, c1, 8#32, 0xffffffff#32, u, v, dst, fPtr + 4#32, gPtr + 4#32, k1,
        k2, s0⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 2 0xffffffff#32 0#32 = true from rfl,
    ↓reduceIte] at heBlt
  obtain ⟨heF, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b34 2 sgFgFootOps sgFgFoot_chk
    (c := ⟨0x0b34#32,
      ⟨ra, sp, h1 + h2, h2, c1, 8#32, 0xffffffff#32, u, v, dst, fPtr + 4#32, gPtr + 4#32, k1,
        k2, s0⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgFootOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial,
      trivial⟩)
  dsimp only [sgFgFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heF
  simp only [show (0x0b34#32 : BitVec 32) + 4#32 + 4#32 = 0x0b3c#32 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    show (8#32 : BitVec 32) + 0xffffffff#32 = 7#32 from rfl] at heF
  have heBge := coreExec_branch_tgt c0Img 0 0x0b3c 3 .x6 .x0 (-76) 4 0x0af0#32 0x0b40#32
    sgFgBge_chk rfl rfl hload (c := ⟨0x0b3c#32,
      ⟨ra, sp, h1 + h2, h2, c1, 7#32, s0.ushiftRight 30, u, v, dst, fPtr + 4#32, gPtr + 4#32, k1,
        k2, s0⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 3 7#32 0#32 = true from rfl,
    ↓reduceIte] at heBge
  have heAll := heH.trans (heBeq.trans (heU.trans (heA.trans (heBlt.trans (heF.trans heBge)))))
  have hmac := sg_mac_u_arith u v (im.readWord (fPtr.extractLsb' 2 10))
    (im.readWord (gPtr.extractLsb' 2 10)) 0#32 huv (by simp)
  simp only [show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hmac
  refine ⟨_, _, _, _, _, _, coreExec_castEvs heAll ?_, hmac.1, hmac.2⟩
  simp only [sgFgIter0Evs, c0LocEvs, List.map, List.cons_append, List.nil_append]

private theorem sg_fg_iterMid_exec {im : Imem} {ra sp x3 x4 c prev u v dst fPtr gPtr x13 x14 x15
    x26 x27 : BitVec 32} {k : Nat} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hload : c0Img.Loaded im)
    (hfHi : fPtr.toNat < 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat < 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat < 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hprev : prev.toNat < 4)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let fi := im.readWord (fPtr.extractLsb' 2 10)
    let gi := im.readWord (gPtr.extractLsb' 2 10)
    ∃ si c' outW x3' x4' x14' : BitVec 32,
      let im' := im.writeWord (dst.extractLsb' 2 10) outW
      CoreExec c0Img 0 sgFgIterMidEvs
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 k, prev, u, v, dst, fPtr, gPtr, x13, x14,
          x15⟩, x26, x27, false, none⟩ im
        ⟨0x0af0#32, ⟨ra, sp, x3', x4', c', BitVec.ofNat 32 (k - 1), si.ushiftRight 30, u, v,
          dst + 4#32, fPtr + 4#32, gPtr + 4#32, outW, x14', si⟩, x26, x27, false, none⟩ im' ∧
      c0Img.Loaded im' ∧ c'.toInt.natAbs ≤ 2 ^ 30 ∧
      outW.toNat + 2 ^ 32 * (si.ushiftRight 30).toNat = 4 * si.toNat + prev.toNat ∧
      (si.toNat : Int) + 2 ^ 32 * c'.toInt =
        u.toInt * (fi.toNat : Int) + v.toInt * (gi.toNat : Int) + c.toInt := by
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hfHi, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hgHi, hgAl⟩
  have hd0 : c0Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact isStackAddr_of_bounds hdLo hdHi hdAl
  obtain ⟨heH, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0af0 3 sgFgHeadOps sgFgHead_chk
    (c := ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 k, prev, u, v, dst, fPtr, gPtr, x13,
      x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
        exact ⟨hf0, hg0, trivial, trivial⟩)
  dsimp only [sgFgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH
  simp only [show (0x0af0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0af8#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heH
  let fi := im.readWord (fPtr.extractLsb' 2 10)
  let gi := im.readWord (gPtr.extractLsb' 2 10)
  have heBeq := coreExec_branch_tgt c0Img 0 0x0af8 0 .x6 .x0 82 4 0x0b4a#32 0x0afc#32
    sgFgBeq_chk rfl rfl hload (c := ⟨0x0af8#32,
      ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 k, prev, u, v, dst, fPtr, gPtr, fi, gi, u * fi⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  have hNe0 : branchTaken 0 (BitVec.ofNat 32 k) 0#32 = false := by
    change (BitVec.ofNat 32 k == 0#32) = false
    rw [beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  simp only [getSReg, BioRegs.get, hNe0, Bool.false_eq_true, ↓reduceIte] at heBeq
  obtain ⟨heU, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0afc 3 sgFgUOps sgFgU_chk
    (c := ⟨0x0afc#32,
      ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 k, prev, u, v, dst, fPtr, gPtr, fi, gi, u * fi⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgUOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial, trivial,
      trivial⟩)
  dsimp only [sgFgUOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heU
  simp only [show (0x0afc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x0b08#32 from rfl] at heU
  let h1 := Kraken.RISCV.rvMulhsu u fi
  let h2 := Kraken.RISCV.rvMulhsu v gi
  obtain ⟨heA, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b08 11 sgFgAccOps sgFgAcc_chk
    (c := ⟨0x0b08#32,
      ⟨ra, sp, h1, h2, c, BitVec.ofNat 32 k, prev, u, v, dst, fPtr, gPtr, v * gi, gi, u * fi⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgAccOps, SLBlockPre3, MiniPre3, execMini3]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩)
  dsimp only [sgFgAccOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA
  simp only [show (0x0b08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 2#32 + 2#32 = 0x0b24#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at heA
  let s1 := u * fi + v * gi
  let k1 : BitVec 32 := if s1.ult (v * gi) then 1#32 else 0#32
  let si := s1 + c
  let k2 : BitVec 32 := if si.ult c then 1#32 else 0#32
  let c' := c.sshiftRight 31 + (h1 + h2) + k1 + k2
  have heBlt := coreExec_branch_tgt c0Img 0 0x0b24 2 .x7 .x0 16 4 0x0b34#32 0x0b28#32
    sgFgBlt_chk rfl rfl hload (c := ⟨0x0b24#32,
      ⟨ra, sp, h1 + h2, h2, c', BitVec.ofNat 32 k, prev, u, v, dst, fPtr + 4#32, gPtr + 4#32,
        k1, k2, si⟩, x26, x27, false, none⟩) rfl rfl rfl
  have hNlt : branchTaken 2 prev 0#32 = false := by
    change prev.slt 0#32 = false
    rw [BitVec.slt_eq_decide, show (0#32 : BitVec 32).toInt = 0 from rfl, decide_eq_false_iff_not]
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  simp only [getSReg, BioRegs.get, hNlt, Bool.false_eq_true, ↓reduceIte] at heBlt
  obtain ⟨heS, hldS, _, _⟩ := c0_coreExec_of_sl_eq 0x0b28 4 sgFgStoreOps sgFgStore_chk
    (c := ⟨0x0b28#32,
      ⟨ra, sp, h1 + h2, h2, c', BitVec.ofNat 32 k, prev, u, v, dst, fPtr + 4#32, gPtr + 4#32,
        k1, k2, si⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgStoreOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
        exact ⟨trivial, trivial, hd0, trivial, trivial⟩)
  dsimp only [sgFgStoreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heS hldS
  simp only [show (0x0b28#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x0b34#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl, BitVec.add_zero] at heS hldS
  let outW := (si <<< 2) ||| prev
  obtain ⟨heF, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b34 2 sgFgFootOps sgFgFoot_chk
    (c := ⟨0x0b34#32,
      ⟨ra, sp, h1 + h2, h2, c', BitVec.ofNat 32 k, prev, u, v, dst + 4#32, fPtr + 4#32,
        gPtr + 4#32, outW, k2, si⟩, x26, x27, false, none⟩)
    (im := im.writeWord (dst.extractLsb' 2 10) outW) (inVals := []) hldS rfl rfl rfl
    (by dsimp only [sgFgFootOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial,
      trivial⟩)
  dsimp only [sgFgFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heF
  simp only [show (0x0b34#32 : BitVec 32) + 4#32 + 4#32 = 0x0b3c#32 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    bv32_sub_one_eq_ofNat (by omega : 0 < k) (by omega : k < 2 ^ 32)] at heF
  have heBge := coreExec_branch_tgt c0Img 0 0x0b3c 3 .x6 .x0 (-76) 4 0x0af0#32 0x0b40#32
    sgFgBge_chk rfl rfl hldS (c := ⟨0x0b3c#32,
      ⟨ra, sp, h1 + h2, h2, c', BitVec.ofNat 32 (k - 1), si.ushiftRight 30, u, v, dst + 4#32,
        fPtr + 4#32, gPtr + 4#32, outW, k2, si⟩, x26, x27, false, none⟩) rfl rfl rfl
  have hGe : branchTaken 3 (BitVec.ofNat 32 (k - 1)) 0#32 = true := by
    change !((BitVec.ofNat 32 (k - 1)).slt 0#32) = true
    have hI : (BitVec.ofNat 32 (k - 1)).toInt = ((k - 1 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 32)]
      simp only [show 2 * (k - 1) < 2 ^ 32 by omega, ↓reduceIte]
    rw [Bool.not_eq_true', BitVec.slt_eq_decide, hI, show (0#32 : BitVec 32).toInt = 0 from rfl,
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact Int.not_lt.mpr (Int.natCast_nonneg (k - 1))
  simp only [getSReg, BioRegs.get, hGe, ↓reduceIte] at heBge
  have heAll := heH.trans (heBeq.trans (heU.trans (heA.trans (heBlt.trans (heS.trans
    (heF.trans heBge))))))
  have hmac := sg_mac_u_arith u v (im.readWord (fPtr.extractLsb' 2 10))
    (im.readWord (gPtr.extractLsb' 2 10)) c huv hc
  have hsp := bv32_splice30_toNat (u * im.readWord (fPtr.extractLsb' 2 10) +
    v * im.readWord (gPtr.extractLsb' 2 10) + c) prev hprev
  refine ⟨_, _, _, _, _, _, coreExec_castEvs heAll ?_, hldS, hmac.1, hsp, hmac.2⟩
  simp only [sgFgIterMidEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]

private theorem sg_fg_iterTop_exec {im : Imem} {ra sp x3 x4 c prev u v dst fPtr gPtr x13 x14 x15
    x26 x27 : BitVec 32} (hload : c0Img.Loaded im)
    (hfHi : fPtr.toNat < 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat < 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat + 8 ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hprev : prev.toNat < 4)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let f8 := im.readWord (fPtr.extractLsb' 2 10)
    let g8 := im.readWord (gPtr.extractLsb' 2 10)
    ∃ s8 c9 out7 out8 x3' x4' x14' : BitVec 32,
      let im' := (im.writeWord (dst.extractLsb' 2 10) out7).writeWord
        ((dst + 4#32).extractLsb' 2 10) out8
      CoreExec c0Img 0 sgFgIterTopEvs
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, x13, x14, x15⟩,
          x26, x27, false, none⟩ im
        ⟨ra &&& ~~~1#32, ⟨ra, sp, x3', x4', c9 <<< 2, 0xffffffff#32, s8.ushiftRight 30, u, v,
          dst + 4#32, fPtr + 4#32, gPtr + 4#32, out7, x14', out8⟩, x26, x27, false, none⟩ im' ∧
      c0Img.Loaded im' ∧ out8 = s8.ushiftRight 30 ||| (c9 <<< 2) ∧
      out7.toNat + 2 ^ 32 * (s8.ushiftRight 30).toNat = 4 * s8.toNat + prev.toNat ∧
      (s8.toNat : Int) + 2 ^ 32 * c9.toInt = u.toInt * f8.toInt + v.toInt * g8.toInt + c.toInt := by
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hfHi, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hgHi, hgAl⟩
  have hd0 : c0Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact isStackAddr_of_bounds hdLo (by omega) hdAl
  have hd4 : c0Img.isStackAddr (dst + 4#32 + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact isStackAddr_of_bounds (by rw [addr_add_toNat (by omega)]; change 4 * 972 ≤ _; omega)
      (by rw [addr_add_toNat (by omega)]; omega) (by rw [addr_add_toNat (by omega)]; omega)
  obtain ⟨heH, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0af0 3 sgFgHeadOps sgFgHead_chk
    (c := ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
        exact ⟨hf0, hg0, trivial, trivial⟩)
  dsimp only [sgFgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH
  simp only [show (0x0af0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0af8#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heH
  let f8 := im.readWord (fPtr.extractLsb' 2 10)
  let g8 := im.readWord (gPtr.extractLsb' 2 10)
  have heBeq := coreExec_branch_tgt c0Img 0 0x0af8 0 .x6 .x0 82 4 0x0b4a#32 0x0afc#32
    sgFgBeq_chk rfl rfl hload (c := ⟨0x0af8#32,
      ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, f8, g8, u * f8⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 0 0#32 0#32 = true from rfl,
    ↓reduceIte] at heBeq
  obtain ⟨heS, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b4a 3 sgFgSOps sgFgS_chk
    (c := ⟨0x0b4a#32,
      ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, f8, g8, u * f8⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgSOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial, trivial,
      trivial⟩)
  dsimp only [sgFgSOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heS
  simp only [show (0x0b4a#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x0b56#32 from rfl] at heS
  let h1 := Kraken.RISCV.rvMulh u f8
  let h2 := Kraken.RISCV.rvMulh v g8
  have heJal := coreExec_jal_tgt c0Img 0 0x0b56 .x0 (-78) 2 0x0b58#32 0x0b08#32 sgFgSJal_chk rfl rfl
    hload (c := ⟨0x0b56#32,
      ⟨ra, sp, h1, h2, c, 0#32, prev, u, v, dst, fPtr, gPtr, v * g8, g8, u * f8⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  simp only [setSReg] at heJal
  obtain ⟨heA, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b08 11 sgFgAccOps sgFgAcc_chk
    (c := ⟨0x0b08#32,
      ⟨ra, sp, h1, h2, c, 0#32, prev, u, v, dst, fPtr, gPtr, v * g8, g8, u * f8⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgAccOps, SLBlockPre3, MiniPre3, execMini3]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩)
  dsimp only [sgFgAccOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA
  simp only [show (0x0b08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 2#32 + 2#32 = 0x0b24#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at heA
  let s1 := u * f8 + v * g8
  let k1 : BitVec 32 := if s1.ult (v * g8) then 1#32 else 0#32
  let s8 := s1 + c
  let k2 : BitVec 32 := if s8.ult c then 1#32 else 0#32
  let c9 := c.sshiftRight 31 + (h1 + h2) + k1 + k2
  have heBlt := coreExec_branch_tgt c0Img 0 0x0b24 2 .x7 .x0 16 4 0x0b34#32 0x0b28#32
    sgFgBlt_chk rfl rfl hload (c := ⟨0x0b24#32,
      ⟨ra, sp, h1 + h2, h2, c9, 0#32, prev, u, v, dst, fPtr + 4#32, gPtr + 4#32, k1, k2, s8⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  have hNlt : branchTaken 2 prev 0#32 = false := by
    change prev.slt 0#32 = false
    rw [BitVec.slt_eq_decide, show (0#32 : BitVec 32).toInt = 0 from rfl, decide_eq_false_iff_not]
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  simp only [getSReg, BioRegs.get, hNlt, Bool.false_eq_true, ↓reduceIte] at heBlt
  obtain ⟨heSt, hldSt, _, _⟩ := c0_coreExec_of_sl_eq 0x0b28 4 sgFgStoreOps sgFgStore_chk
    (c := ⟨0x0b28#32,
      ⟨ra, sp, h1 + h2, h2, c9, 0#32, prev, u, v, dst, fPtr + 4#32, gPtr + 4#32, k1, k2, s8⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgStoreOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
        exact ⟨trivial, trivial, hd0, trivial, trivial⟩)
  dsimp only [sgFgStoreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heSt hldSt
  simp only [show (0x0b28#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x0b34#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl, BitVec.add_zero] at heSt hldSt
  let out7 := (s8 <<< 2) ||| prev
  obtain ⟨heF, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b34 2 sgFgFootOps sgFgFoot_chk
    (c := ⟨0x0b34#32,
      ⟨ra, sp, h1 + h2, h2, c9, 0#32, prev, u, v, dst + 4#32, fPtr + 4#32, gPtr + 4#32, out7,
        k2, s8⟩, x26, x27, false, none⟩)
    (im := im.writeWord (dst.extractLsb' 2 10) out7) (inVals := []) hldSt rfl rfl rfl
    (by dsimp only [sgFgFootOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial,
      trivial⟩)
  dsimp only [sgFgFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heF
  simp only [show (0x0b34#32 : BitVec 32) + 4#32 + 4#32 = 0x0b3c#32 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.zero_add] at heF
  have heBge := coreExec_branch_tgt c0Img 0 0x0b3c 3 .x6 .x0 (-76) 4 0x0af0#32 0x0b40#32
    sgFgBge_chk rfl rfl hldSt (c := ⟨0x0b3c#32,
      ⟨ra, sp, h1 + h2, h2, c9, 0xffffffff#32, s8.ushiftRight 30, u, v, dst + 4#32, fPtr + 4#32,
        gPtr + 4#32, out7, k2, s8⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 3 0xffffffff#32 0#32 = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at heBge
  obtain ⟨heE, hldE, _, _⟩ := c0_coreExec_of_sl_eq 0x0b40 3 sgFgEpiOps sgFgEpi_chk
    (c := ⟨0x0b40#32,
      ⟨ra, sp, h1 + h2, h2, c9, 0xffffffff#32, s8.ushiftRight 30, u, v, dst + 4#32, fPtr + 4#32,
        gPtr + 4#32, out7, k2, s8⟩, x26, x27, false, none⟩)
    (im := im.writeWord (dst.extractLsb' 2 10) out7) (inVals := []) hldSt rfl rfl rfl
    (by dsimp only [sgFgEpiOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
        exact ⟨trivial, trivial, hd4, trivial⟩)
  dsimp only [sgFgEpiOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heE hldE
  simp only [show (0x0b40#32 : BitVec 32) + 2#32 + 4#32 + 2#32 = 0x0b48#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl, BitVec.add_zero] at heE hldE
  let out8 := s8.ushiftRight 30 ||| (c9 <<< 2)
  have heRet := coreExec_ret_at c0Img 0 0x0b48 sgFgRet_chk hldE (c := ⟨0x0b48#32,
    ⟨ra, sp, h1 + h2, h2, c9 <<< 2, 0xffffffff#32, s8.ushiftRight 30, u, v, dst + 4#32,
      fPtr + 4#32, gPtr + 4#32, out7, k2, out8⟩, x26, x27, false, none⟩) rfl rfl rfl
  have heAll := heH.trans (heBeq.trans (heS.trans (heJal.trans (heA.trans (heBlt.trans (heSt.trans
    (heF.trans (heBge.trans (heE.trans heRet)))))))))
  have hmac := sg_mac_s_arith u v (im.readWord (fPtr.extractLsb' 2 10))
    (im.readWord (gPtr.extractLsb' 2 10)) c huv hc
  have hsp := bv32_splice30_toNat (u * im.readWord (fPtr.extractLsb' 2 10) +
    v * im.readWord (gPtr.extractLsb' 2 10) + c) prev hprev
  refine ⟨_, _, _, _, _, _, _, coreExec_castEvs heAll ?_, hldE, rfl, hsp, hmac.2⟩
  simp only [sgFgIterTopEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]

private theorem limbs9_mac_step {u v f g s c F G S : Int}
    (h1 : s + 2 ^ 32 * c = u * f + v * g)
    (h2 : S = u * F + v * G + c) :
    s + 2 ^ 32 * S = u * (f + 2 ^ 32 * F) + v * (g + 2 ^ 32 * G) := by
  rw [h2, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
    Int.mul_left_comm u (2 ^ 32 : Int), Int.mul_left_comm v (2 ^ 32 : Int)]
  omega

private theorem limbs9_mac_step_c {u v f g s cIn cOut F G S : Int}
    (h1 : s + 2 ^ 32 * cOut = u * f + v * g + cIn)
    (h2 : S = u * F + v * G + cOut) :
    s + 2 ^ 32 * S = u * (f + 2 ^ 32 * F) + v * (g + 2 ^ 32 * G) + cIn := by
  rw [h2, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
    Int.mul_left_comm u (2 ^ 32 : Int), Int.mul_left_comm v (2 ^ 32 : Int)]
  omega

private theorem limbs9_mac_combine
    (u v f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8
     s0 s1 s2 s3 s4 s5 s6 s7 s8 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (h0 : s0 + 2 ^ 32 * c1 = u * f0 + v * g0)
    (h1 : s1 + 2 ^ 32 * c2 = u * f1 + v * g1 + c1)
    (h2 : s2 + 2 ^ 32 * c3 = u * f2 + v * g2 + c2)
    (h3 : s3 + 2 ^ 32 * c4 = u * f3 + v * g3 + c3)
    (h4 : s4 + 2 ^ 32 * c5 = u * f4 + v * g4 + c4)
    (h5 : s5 + 2 ^ 32 * c6 = u * f5 + v * g5 + c5)
    (h6 : s6 + 2 ^ 32 * c7 = u * f6 + v * g6 + c6)
    (h7 : s7 + 2 ^ 32 * c8 = u * f7 + v * g7 + c7)
    (h8 : s8 + 2 ^ 32 * c9 = u * f8 + v * g8 + c8) :
    u * (f0 + 2 ^ 32 * (f1 + 2 ^ 32 * (f2 + 2 ^ 32 * (f3 + 2 ^ 32 * (f4 + 2 ^ 32 *
        (f5 + 2 ^ 32 * (f6 + 2 ^ 32 * (f7 + 2 ^ 32 * 0))))))) + 2 ^ 256 * f8) +
      v * (g0 + 2 ^ 32 * (g1 + 2 ^ 32 * (g2 + 2 ^ 32 * (g3 + 2 ^ 32 * (g4 + 2 ^ 32 *
        (g5 + 2 ^ 32 * (g6 + 2 ^ 32 * (g7 + 2 ^ 32 * 0))))))) + 2 ^ 256 * g8) =
    s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * (s3 + 2 ^ 32 * (s4 + 2 ^ 32 *
      (s5 + 2 ^ 32 * (s6 + 2 ^ 32 * (s7 + 2 ^ 32 * (s8 + 2 ^ 32 * c9)))))))) := by
  have q7 := limbs9_mac_step_c h7 h8
  have q6 := limbs9_mac_step_c h6 q7
  have q5 := limbs9_mac_step_c h5 q6
  have q4 := limbs9_mac_step_c h4 q5
  have q3 := limbs9_mac_step_c h3 q4
  have q2 := limbs9_mac_step_c h2 q3
  have q1 := limbs9_mac_step_c h1 q2
  have q0 := limbs9_mac_step h0 q1
  have hF : f0 + 2 ^ 32 * (f1 + 2 ^ 32 * (f2 + 2 ^ 32 * (f3 + 2 ^ 32 * (f4 + 2 ^ 32 *
      (f5 + 2 ^ 32 * (f6 + 2 ^ 32 * (f7 + 2 ^ 32 * 0))))))) + 2 ^ 256 * f8 =
      f0 + 2 ^ 32 * (f1 + 2 ^ 32 * (f2 + 2 ^ 32 * (f3 + 2 ^ 32 * (f4 + 2 ^ 32 *
      (f5 + 2 ^ 32 * (f6 + 2 ^ 32 * (f7 + 2 ^ 32 * f8))))))) := by omega
  have hG : g0 + 2 ^ 32 * (g1 + 2 ^ 32 * (g2 + 2 ^ 32 * (g3 + 2 ^ 32 * (g4 + 2 ^ 32 *
      (g5 + 2 ^ 32 * (g6 + 2 ^ 32 * (g7 + 2 ^ 32 * 0))))))) + 2 ^ 256 * g8 =
      g0 + 2 ^ 32 * (g1 + 2 ^ 32 * (g2 + 2 ^ 32 * (g3 + 2 ^ 32 * (g4 + 2 ^ 32 *
      (g5 + 2 ^ 32 * (g6 + 2 ^ 32 * (g7 + 2 ^ 32 * g8))))))) := by omega
  rw [hF, hG, q0]

private theorem limbs9_shift30 (s0 s1 s2 s3 s4 s5 s6 s7 s8 r0 q0 q1 q2 q3 q4 q5 q6 q7 q8
    w0 w1 w2 w3 w4 w5 w6 w7 c9 : Int)
    (hs0 : s0 = r0 + 2 ^ 30 * q0)
    (hp0 : w0 + 2 ^ 32 * q1 = 4 * s1 + q0) (hp1 : w1 + 2 ^ 32 * q2 = 4 * s2 + q1)
    (hp2 : w2 + 2 ^ 32 * q3 = 4 * s3 + q2) (hp3 : w3 + 2 ^ 32 * q4 = 4 * s4 + q3)
    (hp4 : w4 + 2 ^ 32 * q5 = 4 * s5 + q4) (hp5 : w5 + 2 ^ 32 * q6 = 4 * s6 + q5)
    (hp6 : w6 + 2 ^ 32 * q7 = 4 * s7 + q6) (hp7 : w7 + 2 ^ 32 * q8 = 4 * s8 + q7) :
    s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * (s3 + 2 ^ 32 * (s4 + 2 ^ 32 *
      (s5 + 2 ^ 32 * (s6 + 2 ^ 32 * (s7 + 2 ^ 32 * (s8 + 2 ^ 32 * c9)))))))) =
    r0 + 2 ^ 30 * (w0 + 2 ^ 32 * (w1 + 2 ^ 32 * (w2 + 2 ^ 32 * (w3 + 2 ^ 32 * (w4 + 2 ^ 32 *
      (w5 + 2 ^ 32 * (w6 + 2 ^ 32 * (w7 + 2 ^ 32 * 0))))))) + 2 ^ 256 * (4 * c9 + q8)) := by
  omega

/-- Core 0 `sg_update_fg` (`0x0aec`): 9-limb signed `(u * f + v * g) >>> 30` (both disjoint and
    in-place `dst = fPtr` / `dst = gPtr`). -/
public theorem c0_sg_update_fg_spec {c : BioCoreState} {im : Imem} {dst fPtr gPtr u v : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0aec#32) (hx6 : c.regs.X6 = 8#32) (hu : c.regs.X8 = u) (hv : c.regs.X9 = v)
    (hd : c.regs.X10 = dst) (hf : c.regs.X11 = fPtr) (hg : c.regs.X12 = gPtr)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat + 36 ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hfHi : fPtr.toNat + 36 ≤ 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat + 36 ≤ 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (hDF : dst = fPtr ∨ dst.toNat + 36 ≤ fPtr.toNat ∨ fPtr.toNat + 36 ≤ dst.toNat)
    (hDG : dst = gPtr ∨ dst.toNat + 36 ≤ gPtr.toNat ∨ gPtr.toNat + 36 ≤ dst.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hres : -2 ^ 287 ≤ (u.toInt * limbs9Signed3 (readWords im fPtr 9) +
        v.toInt * limbs9Signed3 (readWords im gPtr 9)).fdiv (2 ^ 30) ∧
      (u.toInt * limbs9Signed3 (readWords im fPtr 9) +
        v.toInt * limbs9Signed3 (readWords im gPtr 9)).fdiv (2 ^ 30) < 2 ^ 287) :
    ∃ c' im',
      CoreExec c0Img 0 c0SgUpdateFgEvs c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X8 = u ∧ c'.regs.X9 = v ∧ c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + 9) ∧
      limbs9Signed3 (readWords im' dst 9) =
        (u.toInt * limbs9Signed3 (readWords im fPtr 9) +
         v.toInt * limbs9Signed3 (readWords im gPtr 9)).fdiv (2 ^ 30) := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, cx6, x7, cx8, cx9, cx10, cx11, cx12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hx6 hu hv hd hf hg ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hx6 with rfl
  rcases hu.symm with rfl; rcases hv.symm with rfl; rcases hd.symm with rfl
  rcases hf.symm with rfl; rcases hg.symm with rfl
  -- Helper: reading fPtr+4*i or gPtr+4*i bypasses prior writes to dst+4*j (j < i)
  have hBypass : ∀ (base : BitVec 32), base.toNat + 36 ≤ 0x1000 → base.toNat % 4 = 0 →
      (dst = base ∨ dst.toNat + 36 ≤ base.toNat ∨ base.toNat + 36 ≤ dst.toNat) →
      ∀ (m : Imem) (kb kd v : BitVec 32),
        (kb.toNat ≤ 32 ∧ kb.toNat % 4 = 0 ∧ kd.toNat < kb.toNat ∧ kd.toNat % 4 = 0) →
        (m.writeWord ((dst + kd).extractLsb' 2 10) v).readWord ((base + kb).extractLsb' 2 10) =
          m.readWord ((base + kb).extractLsb' 2 10) := by
    intro base hbHi hbAl hRel m kb kd v ⟨hkb, hkm, hkd, hdm⟩
    apply WordMem.readWord_writeWord_ne; intro heq
    have h1 := congrArg BitVec.toNat heq
    have hA : (dst + kd).toNat = dst.toNat + kd.toNat := by simp only [BitVec.toNat_add]; omega
    have hB : (base + kb).toNat = base.toNat + kb.toNat := by simp only [BitVec.toNat_add]; omega
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hA, hB] at h1
    rcases hRel with rfl | hL | hR <;> omega
  have hBypF := hBypass fPtr hfHi hfAl hDF
  have hBypG := hBypass gPtr hgHi hgAl hDG
  have hD0 : dst.extractLsb' 2 10 = (dst + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  have hOff : ∀ (p : BitVec 32) (k : Nat), p.toNat + k < 2 ^ 32 →
      (p + BitVec.ofNat 32 k).toNat = p.toNat + k := fun p k h => addr_add_toNat h
  -- Prologue
  obtain ⟨heP, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0aec 2 sgFgProOps sgFgPro_chk
    (c := ⟨0x0aec#32, ⟨ra, sp, x3, x4, x5, 8#32, x7, u, v, dst, fPtr, gPtr, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgProOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial,
      trivial⟩)
  dsimp only [sgFgProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0aec#32 : BitVec 32) + 2#32 + 2#32 = 0x0af0#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.zero_add] at heP
  -- Iter 0
  obtain ⟨s0, c1, _, _, _, _, he0, hc1, hM0⟩ :=
    sg_fg_iter0_exec (im := im) (ra := ra) (sp := sp) (x3 := x3) (x4 := x4) (u := u) (v := v)
      (dst := dst) (fPtr := fPtr) (gPtr := gPtr) (x13 := x13) (x14 := x14) (x15 := x15)
      (x26 := x26) (x27 := x27) hload (by omega) hfAl (by omega) hgAl huv
  -- Iter 1 (k = 7)
  obtain ⟨s1, c2, w0, _, _, _, he1, hld1, hc2, hSp0, hM1⟩ :=
    sg_fg_iterMid_exec (k := 7) (by omega) (by omega) hload
      (by rw [hOff fPtr 4 (by omega)]; omega) (by rw [hOff fPtr 4 (by omega)]; omega)
      (by rw [hOff gPtr 4 (by omega)]; omega) (by rw [hOff gPtr 4 (by omega)]; omega)
      hdLo (by omega) hdAl (bv32_srli30_lt4 s0) huv hc1
  simp only [show (7 - 1 : Nat) = 6 from rfl, bv32_add_assoc_const,
    show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl] at he1 hld1 hM1
  -- Iter 2 (k = 6)
  obtain ⟨s2, c3, w1, _, _, _, he2, hld2, hc3, hSp1, hM2⟩ :=
    sg_fg_iterMid_exec (k := 6) (by omega) (by omega) hld1
      (by rw [hOff fPtr 8 (by omega)]; omega) (by rw [hOff fPtr 8 (by omega)]; omega)
      (by rw [hOff gPtr 8 (by omega)]; omega) (by rw [hOff gPtr 8 (by omega)]; omega)
      (by rw [hOff dst 4 (by omega)]; omega) (by rw [hOff dst 4 (by omega)]; omega)
      (by rw [hOff dst 4 (by omega)]; omega) (bv32_srli30_lt4 s1) huv hc2
  simp only [show (6 - 1 : Nat) = 5 from rfl, bv32_add_assoc_const,
    show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl,
    show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl] at he2 hld2 hM2
  -- Iter 3 (k = 5)
  obtain ⟨s3, c4, w2, _, _, _, he3, hld3, hc4, hSp2, hM3⟩ :=
    sg_fg_iterMid_exec (k := 5) (by omega) (by omega) hld2
      (by rw [hOff fPtr 12 (by omega)]; omega) (by rw [hOff fPtr 12 (by omega)]; omega)
      (by rw [hOff gPtr 12 (by omega)]; omega) (by rw [hOff gPtr 12 (by omega)]; omega)
      (by rw [hOff dst 8 (by omega)]; omega) (by rw [hOff dst 8 (by omega)]; omega)
      (by rw [hOff dst 8 (by omega)]; omega) (bv32_srli30_lt4 s2) huv hc3
  simp only [show (5 - 1 : Nat) = 4 from rfl, bv32_add_assoc_const,
    show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl,
    show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl] at he3 hld3 hM3
  -- Iter 4 (k = 4)
  obtain ⟨s4, c5, w3, _, _, _, he4, hld4, hc5, hSp3, hM4⟩ :=
    sg_fg_iterMid_exec (k := 4) (by omega) (by omega) hld3
      (by rw [hOff fPtr 16 (by omega)]; omega) (by rw [hOff fPtr 16 (by omega)]; omega)
      (by rw [hOff gPtr 16 (by omega)]; omega) (by rw [hOff gPtr 16 (by omega)]; omega)
      (by rw [hOff dst 12 (by omega)]; omega) (by rw [hOff dst 12 (by omega)]; omega)
      (by rw [hOff dst 12 (by omega)]; omega) (bv32_srli30_lt4 s3) huv hc4
  simp only [show (4 - 1 : Nat) = 3 from rfl, bv32_add_assoc_const,
    show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
    show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl] at he4 hld4 hM4
  -- Iter 5 (k = 3)
  obtain ⟨s5, c6, w4, _, _, _, he5, hld5, hc6, hSp4, hM5⟩ :=
    sg_fg_iterMid_exec (k := 3) (by omega) (by omega) hld4
      (by rw [hOff fPtr 20 (by omega)]; omega) (by rw [hOff fPtr 20 (by omega)]; omega)
      (by rw [hOff gPtr 20 (by omega)]; omega) (by rw [hOff gPtr 20 (by omega)]; omega)
      (by rw [hOff dst 16 (by omega)]; omega) (by rw [hOff dst 16 (by omega)]; omega)
      (by rw [hOff dst 16 (by omega)]; omega) (bv32_srli30_lt4 s4) huv hc5
  simp only [show (3 - 1 : Nat) = 2 from rfl, bv32_add_assoc_const,
    show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
    show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl] at he5 hld5 hM5
  -- Iter 6 (k = 2)
  obtain ⟨s6, c7, w5, _, _, _, he6, hld6, hc7, hSp5, hM6⟩ :=
    sg_fg_iterMid_exec (k := 2) (by omega) (by omega) hld5
      (by rw [hOff fPtr 24 (by omega)]; omega) (by rw [hOff fPtr 24 (by omega)]; omega)
      (by rw [hOff gPtr 24 (by omega)]; omega) (by rw [hOff gPtr 24 (by omega)]; omega)
      (by rw [hOff dst 20 (by omega)]; omega) (by rw [hOff dst 20 (by omega)]; omega)
      (by rw [hOff dst 20 (by omega)]; omega) (bv32_srli30_lt4 s5) huv hc6
  simp only [show (2 - 1 : Nat) = 1 from rfl, bv32_add_assoc_const,
    show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl,
    show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl] at he6 hld6 hM6
  -- Iter 7 (k = 1)
  obtain ⟨s7, c8, w6, _, _, _, he7, hld7, hc8, hSp6, hM7⟩ :=
    sg_fg_iterMid_exec (k := 1) (by omega) (by omega) hld6
      (by rw [hOff fPtr 28 (by omega)]; omega) (by rw [hOff fPtr 28 (by omega)]; omega)
      (by rw [hOff gPtr 28 (by omega)]; omega) (by rw [hOff gPtr 28 (by omega)]; omega)
      (by rw [hOff dst 24 (by omega)]; omega) (by rw [hOff dst 24 (by omega)]; omega)
      (by rw [hOff dst 24 (by omega)]; omega) (bv32_srli30_lt4 s6) huv hc7
  simp only [show (1 - 1 : Nat) = 0 from rfl, bv32_add_assoc_const,
    show (28#32 : BitVec 32) + 4#32 = 32#32 from rfl,
    show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl] at he7 hld7 hM7
  -- Iter 8 (top signed limb + epilogue + ret)
  obtain ⟨s8, c9, w7, w8, _, _, _, he8, hld8, hw8Eq, hSp7, hM8⟩ :=
    sg_fg_iterTop_exec hld7
      (by rw [hOff fPtr 32 (by omega)]; omega) (by rw [hOff fPtr 32 (by omega)]; omega)
      (by rw [hOff gPtr 32 (by omega)]; omega) (by rw [hOff gPtr 32 (by omega)]; omega)
      (by rw [hOff dst 28 (by omega)]; omega) (by rw [hOff dst 28 (by omega)]; omega)
      (by rw [hOff dst 28 (by omega)]; omega) (bv32_srli30_lt4 s7) huv hc8
  simp only [bv32_add_assoc_const, show (28#32 : BitVec 32) + 4#32 = 32#32 from rfl] at he8 hld8 hM8
  -- Simplify reads of fPtr/gPtr through earlier writes to dst
  rw [hD0] at hM2 hM3 hM4 hM5 hM6 hM7 hM8
  simp (disch := decide) only [hBypF, hBypG] at hM2 hM3 hM4 hM5 hM6 hM7 hM8
  have heAll := heP.trans (he0.trans (he1.trans (he2.trans (he3.trans (he4.trans (he5.trans
    (he6.trans (he7.trans he8))))))))
  refine ⟨_, _, coreExec_castEvs heAll ?_, hld8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    ?_⟩
  · simp only [c0SgUpdateFgEvs, c0LocEvs, List.map, List.cons_append, List.nil_append,
      List.append_assoc]
  · intro idx hOut
    have hNe : ∀ (m : Imem) (k v : BitVec 32), (k.toNat ≤ 32 ∧ k.toNat % 4 = 0) →
        (m.writeWord ((dst + k).extractLsb' 2 10) v).readWord idx = m.readWord idx := by
      intro m k v ⟨hk, hm⟩
      apply WordMem.readWord_writeWord_ne; intro heq
      have h1 := congrArg BitVec.toNat heq
      have hadd : (dst + k).toNat = dst.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
      rw [addr_wordIdx_toNat (by omega), hadd] at h1; omega
    rw [hD0]; simp (disch := decide) only [hNe]
  · have hRwDst : readWords ((((((((im.writeWord (dst.extractLsb' 2 10) w0).writeWord
        ((dst + 4#32).extractLsb' 2 10) w1).writeWord
        ((dst + 8#32).extractLsb' 2 10) w2).writeWord
        ((dst + 12#32).extractLsb' 2 10) w3).writeWord
        ((dst + 16#32).extractLsb' 2 10) w4).writeWord
        ((dst + 20#32).extractLsb' 2 10) w5).writeWord
        ((dst + 24#32).extractLsb' 2 10) w6).writeWord
        ((dst + 28#32).extractLsb' 2 10) w7 |>.writeWord
        ((dst + 32#32).extractLsb' 2 10) w8) dst 9 = [w0, w1, w2, w3, w4, w5, w6, w7, w8] := by
      simp only [readWords, bv32_add_assoc_const]
      simp only [show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
        show (4#32 : BitVec 32) + 8#32 = 12#32 from rfl,
        show (4#32 : BitVec 32) + 12#32 = 16#32 from rfl,
        show (4#32 : BitVec 32) + 16#32 = 20#32 from rfl,
        show (4#32 : BitVec 32) + 20#32 = 24#32 from rfl,
        show (4#32 : BitVec 32) + 24#32 = 28#32 from rfl,
        show (4#32 : BitVec 32) + 28#32 = 32#32 from rfl, hD0]
      simp (disch := decide) only [WordMem.readWord_writeWord_same,
        rw_writeWord_ne_sameBase hdHi hdAl]
    have hRw9 : ∀ (p : BitVec 32), readWords im p 9 =
        [im.readWord (p.extractLsb' 2 10), im.readWord ((p + 4#32).extractLsb' 2 10),
         im.readWord ((p + 8#32).extractLsb' 2 10), im.readWord ((p + 12#32).extractLsb' 2 10),
         im.readWord ((p + 16#32).extractLsb' 2 10), im.readWord ((p + 20#32).extractLsb' 2 10),
         im.readWord ((p + 24#32).extractLsb' 2 10), im.readWord ((p + 28#32).extractLsb' 2 10),
         im.readWord ((p + 32#32).extractLsb' 2 10)] := by
      intro p; simp only [readWords, bv32_add_assoc_const]; rfl
    rw [hRwDst]
    rw [hRw9 fPtr, hRw9 gPtr] at hres ⊢
    -- Combine the 9 MAC equations into total = s0..s8 + 2^288 * c9
    have hTot : u.toInt * limbs9Signed3 [im.readWord (fPtr.extractLsb' 2 10),
          im.readWord ((fPtr + 4#32).extractLsb' 2 10),
          im.readWord ((fPtr + 8#32).extractLsb' 2 10),
          im.readWord ((fPtr + 12#32).extractLsb' 2 10),
          im.readWord ((fPtr + 16#32).extractLsb' 2 10),
          im.readWord ((fPtr + 20#32).extractLsb' 2 10),
          im.readWord ((fPtr + 24#32).extractLsb' 2 10),
          im.readWord ((fPtr + 28#32).extractLsb' 2 10),
          im.readWord ((fPtr + 32#32).extractLsb' 2 10)] +
        v.toInt * limbs9Signed3 [im.readWord (gPtr.extractLsb' 2 10),
          im.readWord ((gPtr + 4#32).extractLsb' 2 10),
          im.readWord ((gPtr + 8#32).extractLsb' 2 10),
          im.readWord ((gPtr + 12#32).extractLsb' 2 10),
          im.readWord ((gPtr + 16#32).extractLsb' 2 10),
          im.readWord ((gPtr + 20#32).extractLsb' 2 10),
          im.readWord ((gPtr + 24#32).extractLsb' 2 10),
          im.readWord ((gPtr + 28#32).extractLsb' 2 10),
          im.readWord ((gPtr + 32#32).extractLsb' 2 10)] =
        (s0.toNat : Int) + 2 ^ 32 * ((s1.toNat : Int) + 2 ^ 32 * ((s2.toNat : Int) +
          2 ^ 32 * ((s3.toNat : Int) + 2 ^ 32 * ((s4.toNat : Int) + 2 ^ 32 * ((s5.toNat : Int) +
          2 ^ 32 * ((s6.toNat : Int) + 2 ^ 32 * ((s7.toNat : Int) +
          2 ^ 32 * ((s8.toNat : Int) + 2 ^ 32 * c9.toInt)))))))) := by
      dsimp only [limbs9Signed3, limbs32Val]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl, show ((0 : Nat) : Int) = 0 from rfl]
      exact limbs9_mac_combine u.toInt v.toInt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM0 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM8
    -- Show c9 fits in [-2^29, 2^29) from hres
    have hc9B : -2 ^ 29 ≤ c9.toInt ∧ c9.toInt < 2 ^ 29 := by
      have hs0 := s0.isLt; have hs1 := s1.isLt; have hs2 := s2.isLt; have hs3 := s3.isLt
      have hs4 := s4.isLt; have hs5 := s5.isLt; have hs6 := s6.isLt; have hs7 := s7.isLt
      have hs8 := s8.isLt
      rw [hTot, Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 2 ^ 30)] at hres
      clear hM0 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM8 hSp0 hSp1 hSp2 hSp3 hSp4 hSp5 hSp6 hSp7 hTot
      omega
    have hw8Int : w8.toInt = 4 * c9.toInt + (s8.ushiftRight 30).toNat := by
      rw [hw8Eq]; exact bv32_splice30_top_toInt s8 c9 hc9B
    have hs0Div : (s0.toNat : Int) = (s0.toNat % 2 ^ 30 : Int) + 2 ^ 30 *
      ((s0.ushiftRight 30).toNat : Int) := by
      rw [bv32_srli30_toNat]; omega
    rw [hTot, Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 2 ^ 30)]
    dsimp only [limbs9Signed3, limbs32Val]
    rw [hw8Int]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, show ((0 : Nat) : Int) = 0 from rfl]
    have hFull := limbs9_shift30 (s0.toNat : Int) (s1.toNat : Int) (s2.toNat : Int) (s3.toNat : Int)
      (s4.toNat : Int) (s5.toNat : Int) (s6.toNat : Int) (s7.toNat : Int) (s8.toNat : Int)
      (s0.toNat % 2 ^ 30 : Int) ((s0.ushiftRight 30).toNat : Int) ((s1.ushiftRight 30).toNat : Int)
      ((s2.ushiftRight 30).toNat : Int) ((s3.ushiftRight 30).toNat : Int)
      ((s4.ushiftRight 30).toNat : Int) ((s5.ushiftRight 30).toNat : Int)
      ((s6.ushiftRight 30).toNat : Int) ((s7.ushiftRight 30).toNat : Int)
      ((s8.ushiftRight 30).toNat : Int) (w0.toNat : Int) (w1.toNat : Int) (w2.toNat : Int)
      (w3.toNat : Int) (w4.toNat : Int) (w5.toNat : Int) (w6.toNat : Int) (w7.toNat : Int)
      c9.toInt hs0Div (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [hFull]
    have hremLt : (s0.toNat % 2 ^ 30 : Int) < 2 ^ 30 := by omega
    have hremGe : (0 : Int) ≤ (s0.toNat % 2 ^ 30 : Int) := by omega
    rw [Int.add_mul_ediv_left _ _ (by decide : (2 ^ 30 : Int) ≠ 0),
      Int.ediv_eq_zero_of_lt hremGe hremLt, Int.zero_add, Int.mul_zero]

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
