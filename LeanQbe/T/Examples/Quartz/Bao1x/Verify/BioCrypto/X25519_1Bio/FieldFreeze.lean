/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Canonical Field Reduction `fe_freeze` & `fe_freeze_cmov` (`X25519_1Bio.FieldFreeze`)

Kernel-verified machine-code specifications over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for:
- `.Lfrz_cmov_call` (`0x0910`): FIFO2-backed constant-time 8-word conditional move
- `fe_freeze` (`0x08c0`): exact canonical reduction `limbs32Val out = limbs32Val inp % p25519`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec, Memory & Block Helpers -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
private theorem i64_19_w32 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
private theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
private theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_m4_w32 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl
private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl
private theorem v4_get2 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 2 = c := rfl
private theorem v4_set2 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 2 v = Vec4.mk a b v d :=
  rfl

private theorem xor_cmov_sel (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    (a ^^^ ((a ^^^ b) &&& m)) = (if m = 0#32 then a else b) := by
  rcases hm with rfl | rfl <;> grind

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

private theorem bv32_srai31_eq (x : BitVec 32) :
    x.sshiftRight 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have hx := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond]
  split
  · have hlt : x.toNat < 2 ^ 31 := by omega
    simp only [hlt, ↓reduceIte, Int.shiftRight_eq_div_pow]
    have : (x.toNat : Int) / (2 ^ 31 : Int) = 0 := by omega
    exact this
  · have hge : ¬(x.toNat < 2 ^ 31) := by omega
    simp only [hge, ↓reduceIte, Int.shiftRight_eq_div_pow]
    have : ((x.toNat : Int) - 2 ^ 32) / (2 ^ 31 : Int) = -1 := by omega
    exact this

private theorem bv32_top_mul19 (x : BitVec 32) :
    (x.ushiftRight 31 * 19#32).toNat = 19 * (x.toNat / 2 ^ 31) := by
  have h1 := bv32_srli31_toNat x
  have hx := x.isLt
  simp only [BitVec.toNat_mul, h1, show (19#32 : BitVec 32).toNat = 19 from rfl]
  omega

private theorem limbs32Val_8_eq (ws : List (BitVec 32)) (h : ws.length = 8) :
    limbs32Val ws = limbs32Val (ws.take 7) + 2 ^ 224 * (ws[7]'(by omega)).toNat := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases h
  simp [limbs32Val]; omega

private theorem fifo_push_list_writable {f : BioFifo} (h : f.entries.length < bioFifoDepth) :
    f.writable = true := by
  simp [BioFifo.writable, h]

private theorem fifo_push_entries (f : BioFifo) (w : BitVec 32)
    (h : f.entries.length < bioFifoDepth) :
    (f.push w).entries = f.entries ++ [w] := by
  simp [BioFifo.push, BioFifo.writable, h]

/-! ### Private Decoded Straight-Line Block Tables -/

private noncomputable def frzCmovProlOps : List (Nat × MiniOp × Nat) :=
  [(2320, .imm .addi .x9 .x0 8, 2)]
private theorem frzCmovProlOps_dec : decodeSLBlock 0x0910 1 = some frzCmovProlOps := by decide

private noncomputable def frzCmovLoopOps : List (Nat × MiniOp × Nat) :=
  [(2322, .lw .x13 .x10 0, 2), (2324, .fifoPop .x14 2, 2),
   (2326, .bin .xor .x15 .x13 .x14, 4), (2330, .bin .and .x15 .x15 .x8, 2),
   (2332, .bin .xor .x13 .x13 .x15, 2), (2334, .sw .x13 .x10 0, 2),
   (2336, .imm .addi .x10 .x10 4, 2), (2338, .imm .addi .x9 .x9 (-1), 2)]
private theorem frzCmovLoopOps_dec : decodeSLBlock 0x0912 8 = some frzCmovLoopOps := by decide

private noncomputable def frzProlOps : List (Nat × MiniOp × Nat) :=
  [(2240, .bin .add .x27 .x0 .x1, 2), (2242, .lw .x13 .x10 28, 2),
   (2244, .imm .srli .x5 .x13 31, 4), (2248, .imm .slli .x13 .x13 1, 2),
   (2250, .imm .srli .x13 .x13 1, 2), (2252, .sw .x13 .x10 28, 2),
   (2254, .imm .addi .x6 .x0 19, 2), (2256, .bin .mul .x5 .x5 .x6, 4),
   (2260, .bin .add .x15 .x0 .x10, 2), (2262, .imm .addi .x9 .x0 8, 2)]
private theorem frzProlOps_dec : decodeSLBlock 0x08c0 10 = some frzProlOps := by decide

private noncomputable def frzP1Ops : List (Nat × MiniOp × Nat) :=
  [(2264, .lw .x13 .x15 0, 2), (2266, .bin .add .x13 .x13 .x5, 2),
   (2268, .sw .x13 .x15 0, 2), (2270, .bin .sltu .x5 .x13 .x5, 4),
   (2274, .imm .addi .x15 .x15 4, 2), (2276, .imm .addi .x9 .x9 (-1), 2)]
private theorem frzP1Ops_dec : decodeSLBlock 0x08d8 6 = some frzP1Ops := by decide

private noncomputable def frzMidOps : List (Nat × MiniOp × Nat) :=
  [(2280, .imm .addi .x5 .x0 19, 2), (2282, .bin .add .x15 .x0 .x10, 2),
   (2284, .imm .addi .x9 .x0 8, 2)]
private theorem frzMidOps_dec : decodeSLBlock 0x08e8 3 = some frzMidOps := by decide

private noncomputable def frzP2Ops : List (Nat × MiniOp × Nat) :=
  [(2286, .lw .x13 .x15 0, 2), (2288, .bin .add .x13 .x13 .x5, 2),
   (2290, .bin .sltu .x5 .x13 .x5, 4), (2294, .fifoPush 2 .x13, 2),
   (2296, .imm .addi .x15 .x15 4, 2), (2298, .imm .addi .x9 .x9 (-1), 2)]
private theorem frzP2Ops_dec : decodeSLBlock 0x08ee 6 = some frzP2Ops := by decide

private noncomputable def frzSignOps : List (Nat × MiniOp × Nat) :=
  [(2302, .imm .srai .x8 .x13 31, 4)]
private theorem frzSignOps_dec : decodeSLBlock 0x08fe 1 = some frzSignOps := by decide

private noncomputable def frzEpiOps : List (Nat × MiniOp × Nat) :=
  [(2308, .imm .slli .x13 .x13 1, 2), (2310, .imm .srli .x13 .x13 1, 2),
   (2312, .sw .x13 .x10 (-4), 4), (2316, .bin .add .x1 .x0 .x27, 2)]
private theorem frzEpiOps_dec : decodeSLBlock 0x0904 4 = some frzEpiOps := by decide

@[expose] public section

/-! ## 1. `.Lfrz_cmov_call` (`0x0910`) -/

def frzCmovLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 =>
    [0x0912#32, 0x0914#32, 0x0916#32, 0x091a#32, 0x091c#32, 0x091e#32, 0x0920#32, 0x0922#32,
     0x0924#32] ++ frzCmovLoopPCs k

def feFreezeCmovPCs : List (BitVec 32) :=
  [0x0910#32] ++ frzCmovLoopPCs 8 ++ [0x0926#32]

theorem fe_freeze_cmov_spec {c : BioCoreState} {sh : BioSharedState}
    {dst mask : BitVec 32} {ys rest : List (BitVec 32)}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0910#32) (ha0 : c.regs.X10 = dst) (hs0 : c.regs.X8 = mask)
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hlo : 0x0F10 ≤ dst.toNat) (hhi : dst.toNat + 32 ≤ 0x1000) (hal : dst.toNat % 4 = 0)
    (hys : ys.length = 8) (hf2 : (sh.fifos.get 2).entries = ys ++ rest) :
    ∃ c' sh',
      BioExecPCs feFreezeCmovPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
      (sh'.fifos.get 2).entries = rest ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X10 = dst + 32#32 ∧
      c'.regs.X13 =
        (if mask = 0#32 then (readWords (sh.imems.get 0) dst 8)[7]'(by simp [readWords_length])
         else ys[7]'(by omega)) ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + 8) ∧
      readWords (sh'.imems.get 0) dst 8 =
        (if mask = 0#32 then readWords (sh.imems.get 0) dst 8 else ys) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  dsimp only at hnt hnp hpc ha0 hs0
  subst tr; subst pw; subst pc0; subst x10; subst x8
  let cIn : BioCoreState := ⟨0x0910#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, mask, x9, dst, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨hex0, hld0, hfr0, _, _⟩ :=
    bioExecPCs_of_slBlock 1 0x0910 frzCmovProlOps cIn sh frzCmovProlOps_dec hload rfl rfl rfl
      ⟨trivial, trivial⟩
  dsimp only [cIn, frzCmovProlOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [i64_8_w32, BitVec.zero_add] at hex0 hld0 hfr0
  have hpc0 : ((0x0910#32 : BitVec 32) + 2#32) = 0x0912#32 := rfl
  rw [hpc0] at hex0
  have hloop : ∀ (k : Nat) (d : BitVec 32) (zs : List (BitVec 32)) (ck : BioCoreState)
    (shk : BioSharedState)
      (hk : 0 < k) (hlen : zs.length = k),
        x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x0912#32 → ck.regs.X10 = d → ck.regs.X8 = mask → ck.regs.X9 = BitVec.ofNat 32 k →
      0x0F10 ≤ d.toNat → d.toNat + 4 * k ≤ 0x1000 → d.toNat % 4 = 0 →
      (shk.fifos.get 2).entries = zs ++ rest →
      ∃ c1 sh1,
        BioExecPCs (frzCmovLoopPCs k) ck shk c1 sh1 ∧
        x25519Loaded sh1 ∧ BioNonFifoFrame shk sh1 ∧
        (∀ fid : FifoId, fid ≠ 2 → sh1.fifos.get fid = shk.fifos.get fid) ∧
        (sh1.fifos.get 2).entries = rest ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0926#32 ∧ c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.regs.X10 = d + BitVec.ofNat 32 (4 * k) ∧
        c1.regs.X13 =
          (if mask = 0#32 then (readWords (shk.imems.get 0) d k)[k -
            1]'(by rw [readWords_length]; omega)
           else zs[k - 1]'(by omega)) ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (d.toNat / 4) (d.toNat / 4 + k) ∧
        readWords (sh1.imems.get 0) d k =
          (if mask = 0#32 then readWords (shk.imems.get 0) d k else zs) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h0; omega
    | succ m ih =>
      intro d zs ck shk _ hlen hldk hntk hnpk hpck ha0k hs0k hs1k hlok hhik halk hf2k
      rcases zs with _ | ⟨z0, zs'⟩; · cases hlen
      rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
        em', tr', pw'⟩
      rcases shk with ⟨⟨f0, f1, f2, f3⟩, gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      rcases f2 with ⟨ent2, lr2⟩
      dsimp only at hntk hnpk hpck ha0k hs0k hs1k hf2k
      rw [v4_get2] at hf2k; dsimp only at hf2k
      subst tr'; subst pw'; subst pc'; subst y10; subst y8; subst y9; subst ent2
      let cL : BioCoreState := ⟨0x0912#32,
        ⟨y1, y2, y3, y4, y5, y6, y7, mask, BitVec.ofNat 32 (m + 1), d, y11, y12, y13, y14, y15⟩,
          gm', em', false, none⟩
      let shL : BioSharedState := ⟨⟨f0, f1, ⟨z0 :: (zs' ++ rest), lr2⟩, f3⟩, gp', ev', fe',
        ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      have hpreL : SLBlockPre frzCmovLoopOps cL shL := by
        dsimp only [cL, shL, frzCmovLoopOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        simp only [v4_get2, i64_0_w32, BitVec.add_zero]
        exact ⟨⟨by omega, halk⟩, rfl, trivial, trivial, trivial, ⟨hlok, by omega, halk⟩, trivial,
          trivial, trivial⟩
      obtain ⟨hexL, hldL, hfrL, _, _⟩ :=
        bioExecPCs_of_slBlock 8 0x0912 frzCmovLoopOps cL shL frzCmovLoopOps_dec hldk rfl rfl rfl
          hpreL
      dsimp only [cL, shL, frzCmovLoopOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
        evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexL hldL hfrL
      simp only [v4_get0, v4_set0, v4_set2, i64_0_w32, BitVec.add_zero, i64_4_w32,
        i64_m1_w32] at hexL hldL hfrL
      have hsel := xor_cmov_sel (jm0.readWord (d.extractLsb' 2 10)) z0 mask hm
      have hpcL : ((0x0912#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        2#32) = 0x0924#32 := rfl
      have hs1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
        bv32_sub_one_eq_ofNat (by omega) (by omega)
      rw [hsel] at hexL hldL hfrL
      rw [hpcL, hs1'] at hexL
      let sel0 := if mask = 0#32 then jm0.readWord (d.extractLsb' 2 10) else z0
      have hdIdx : (d.extractLsb' 2 10).toNat = d.toNat / 4 := addr_wordIdx_toNat (by omega)
      have hag1 : imemAgreeOutside jm0 (jm0.writeWord (d.extractLsb' 2 10) sel0)
          (d.toNat / 4) (d.toNat / 4 + (m + 1)) :=
        imemAgreeOutside_writeWord (by omega) (by omega) sel0
      have hfo1 : ∀ fid : FifoId, fid ≠ 2 →
          (Vec4.mk f0 f1 ⟨zs' ++ rest, z0⟩ f3).get fid = (Vec4.mk f0 f1 ⟨z0 :: (zs' ++ rest),
            lr2⟩ f3).get fid := by
        intro fid hne
        match fid with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => rfl
        | ⟨2, _⟩ => exact absurd rfl hne
      have hexL2 := hexL.trans (bioExecPCs_branch_tgt 0x0924 1 .x9 .x0 (-18) 2 0x0912#32 0x0926#32
        (by decide) (by decide) (by decide) hldL rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        cases zs' with
        | cons _ _ => simp at hlen
        | nil =>
          have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
          simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexL2
          exact ⟨_, _, hexL2, hldL, hfrL, hfo1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by dsimp only [readWords]; split <;> rfl, rfl, rfl, hag1,
            by simp only [readWords, v4_get0, WordMem.readWord_writeWord_same]; split <;> rfl⟩
      | succ m' =>
        have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
          bv32_ofNat_bne_zero (by omega) (by omega)
        simp only [htk, ↓reduceIte] at hexL2
        have hd4 : (d + 4#32).toNat = d.toNat + 4 := addr_add_toNat (by omega)
        let cL2 : BioCoreState := ⟨0x0912#32,
          ⟨y1, y2, y3, y4, y5, y6, y7, mask, BitVec.ofNat 32 (m' + 1), d + 4#32, y11, y12, sel0, z0,
            (jm0.readWord (d.extractLsb' 2 10) ^^^ z0) &&& mask⟩, gm', em', false, none⟩
        let shL2 : BioSharedState := ⟨⟨f0, f1, ⟨zs' ++ rest, z0⟩, f3⟩, gp', ev', fe',
          ⟨jm0.writeWord (d.extractLsb' 2 10) sel0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
        obtain ⟨cR, shR, hexR, hldR, hfrR, hfoR, hf2R, hntR, hnpR, hpcR, hraR, hspR, ha0R, ha3R,
          hgmR, hemR, hagR, hrwR⟩ :=
          ih (d + 4#32) zs' cL2 shL2 (by omega) (by simp at hlen; omega) hldL rfl rfl rfl rfl rfl
            rfl
            (by omega) (by omega) (by omega) rfl
        have hagR' : imemAgreeOutside (jm0.writeWord (d.extractLsb' 2 10) sel0) (shR.imems.get 0)
            (d.toNat / 4 + 1) (d.toNat / 4 + (m' + 2)) := by
          simpa only [shL2, v4_get0, hd4, show (d.toNat + 4) / 4 = d.toNat / 4 + 1 by omega,
            show d.toNat / 4 + 1 + (m' + 1) = d.toNat / 4 + (m' + 2) by omega] using hagR
        have htailEq : readWords (jm0.writeWord (d.extractLsb' 2 10) sel0) (d + 4#32) (m' + 1) =
            readWords jm0 (d + 4#32) (m' + 1) := by
          have hag1' : imemAgreeOutside jm0 (jm0.writeWord (d.extractLsb' 2 10) sel0)
              (d.toNat / 4) (d.toNat / 4 + 1) := imemAgreeOutside_writeWord (by omega) (by omega) _
          exact readWords_eq_of_agreeOutside hag1' (by omega) (by omega) (Or.inr (by omega))
        have ha0Eq : d + 4#32 + BitVec.ofNat 32 (4 * (m' + 1)) =
          d + BitVec.ofNat 32 (4 * (m' + 2)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        refine ⟨cR, shR, hexL2.trans hexR, hldR, hfrL.trans hfrR,
          fun fid hne' => (hfoR fid hne').trans (hfo1 fid hne'), hf2R, hntR, hnpR, hpcR,
          hraR, hspR, ha0R.trans ha0Eq, ?_, hgmR, hemR,
          hag1.trans (hagR'.mono (by omega) (by omega)), ?_⟩
        · rw [ha3R]; dsimp only [shL2, v4_get0]
          simp only [htailEq]
          change (if mask = 0#32 then (readWords jm0 (d + 4#32) (m' + 1))[m']'_ else zs'[m']'_) =
            if mask = 0#32 then (jm0.readWord (d.extractLsb' 2 10) ::
              readWords jm0 (d + 4#32) (m' + 1))[m' + 1]'_
            else (z0 :: zs')[m' + 1]'_
          rfl
        · change (shR.imems.get 0).readWord (d.extractLsb' 2 10) ::
            readWords (shR.imems.get 0) (d + 4#32) (m' + 1) =
            if mask = 0#32 then jm0.readWord (d.extractLsb' 2 10) ::
              readWords jm0 (d + 4#32) (m' + 1) else z0 :: zs'
          rw [hagR' (d.extractLsb' 2 10) (Or.inl (by omega)), WordMem.readWord_writeWord_same, hrwR]
          dsimp only [shL2, v4_get0]; rw [htailEq]
          dsimp only [sel0]; split <;> rfl
  let c0Out : BioCoreState := ⟨0x0912#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, mask, 8#32, dst, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hfo1, hf21, hnt1, hnp1, hpc1, hra1, hsp1, ha01, ha31, hgm1,
    hem1, hag1, hrw1⟩ :=
    hloop 8 dst ys c0Out sh (by decide) hys hld0 rfl rfl rfl rfl rfl rfl hlo hhi hal hf2
  have hpcAll := (hex0.trans hex1).trans (bioExecPCs_ret_at 0x0926 (by decide) hld1 hnt1 hnp1 hpc1)
  rw [show ([0x0910#32] ++ frzCmovLoopPCs 8) ++ [0x0926#32] = feFreezeCmovPCs from rfl] at hpcAll
  exact ⟨_, sh1, hpcAll, hld1, hfr0.trans hfr1, hfo1, hf21, hnt1, hnp1,
    by dsimp only; rw [hra1], hra1, hsp1, ha01, ha31, hgm1, hem1, hag1, hrw1⟩

/-! ## 2. `fe_freeze` (`0x08c0`) -/

def frzP1LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x08d8#32, 0x08da#32, 0x08dc#32, 0x08de#32, 0x08e2#32, 0x08e4#32,
    0x08e6#32] ++ frzP1LoopPCs k

def frzP2LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x08ee#32, 0x08f0#32, 0x08f2#32, 0x08f6#32, 0x08f8#32, 0x08fa#32,
    0x08fc#32] ++ frzP2LoopPCs k

def feFreezePCs : List (BitVec 32) :=
  [0x08c0#32, 0x08c2#32, 0x08c4#32, 0x08c8#32, 0x08ca#32, 0x08cc#32, 0x08ce#32, 0x08d0#32,
   0x08d4#32, 0x08d6#32] ++ frzP1LoopPCs 8 ++
  [0x08e8#32, 0x08ea#32, 0x08ec#32] ++ frzP2LoopPCs 8 ++
  [0x08fe#32, 0x0902#32] ++ feFreezeCmovPCs ++
  [0x0904#32, 0x0906#32, 0x0908#32, 0x090c#32, 0x090e#32]

private theorem frz_p1_loop : ∀ (k : Nat) (p carry : BitVec 32) (ck : BioCoreState)
  (shk : BioSharedState),
    0 < k → carry.toNat ≤ 19 → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
    ck.pc = 0x08d8#32 → ck.regs.X15 = p → ck.regs.X5 = carry → ck.regs.X9 = BitVec.ofNat 32 k →
    0x0F10 ≤ p.toNat → p.toNat + 4 * k ≤ 0x1000 → p.toNat % 4 = 0 →
    ∃ (c1 : BioCoreState) (sh1 : BioSharedState) (cout : BitVec 32),
      BioExecPCs (frzP1LoopPCs k) ck shk c1 sh1 ∧
      x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x08e8#32 ∧ c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
      c1.regs.X10 = ck.regs.X10 ∧ c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
      imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (p.toNat / 4) (p.toNat / 4 + k) ∧
      cout.toNat ≤ 1 ∧
      limbs32Val (readWords (sh1.imems.get 0) p k) + 2 ^ (32 * k) * cout.toNat =
        limbs32Val (readWords (shk.imems.get 0) p k) + carry.toNat := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h0; omega
  | succ m ih =>
    intro p carry ck shk _ hcb hldk hntk hnpk hpck ha5k ht0k hs1k hpl hph hpa
    rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩
    rcases shk with ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
    dsimp only at hntk hnpk hpck ha5k ht0k hs1k
    subst tr'; subst pw'; subst pc'; subst y15; subst y5; subst y9
    let cL : BioCoreState := ⟨0x08d8#32,
      ⟨y1, y2, y3, y4, carry, y6, y7, y8, BitVec.ofNat 32 (m + 1), y10, y11, y12, y13, y14, p⟩, gm',
        em', false, none⟩
    let shL : BioSharedState := ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
    have hpreL : SLBlockPre frzP1Ops cL shL := by
      dsimp only [cL, shL, frzP1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
        evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
      rw [i64_0_w32, BitVec.add_zero]
      exact ⟨⟨by omega, hpa⟩, trivial, ⟨hpl, by omega, hpa⟩, trivial, trivial, trivial, trivial⟩
    obtain ⟨hexL, hldL, hfrL, _, _⟩ :=
      bioExecPCs_of_slBlock 6 0x08d8 frzP1Ops cL shL frzP1Ops_dec hldk rfl rfl rfl hpreL
    dsimp only [cL, shL, frzP1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
      evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexL hldL hfrL
    simp only [v4_get0, v4_set0, i64_0_w32, BitVec.add_zero, i64_4_w32,
      i64_m1_w32] at hexL hldL hfrL
    have hpcL : ((0x08d8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) = 0x08e6#32 :=
      rfl
    have hs1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
      bv32_sub_one_eq_ofNat (by omega) (by omega)
    rw [hpcL, hs1'] at hexL
    let w0 := jm0.readWord (p.extractLsb' 2 10)
    let s0 := w0 + carry
    let c1v : BitVec 32 := if s0.ult carry then 1#32 else 0#32
    have hc1v_eq : c1v.toNat = if s0.ult carry then 1 else 0 := by
      dsimp only [c1v]; split <;> rfl
    have hcarry0 := bv32_add_carry_eq w0 carry
    have hpIdx : (p.extractLsb' 2 10).toNat = p.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hag1 : imemAgreeOutside jm0 (jm0.writeWord (p.extractLsb' 2 10) s0)
        (p.toNat / 4) (p.toNat / 4 + (m + 1)) :=
      imemAgreeOutside_writeWord (by omega) (by omega) s0
    have hexL2 := hexL.trans (bioExecPCs_branch_tgt 0x08e6 1 .x9 .x0 (-14) 2 0x08d8#32 0x08e8#32
      (by decide) (by decide) (by decide) hldL rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexL2
    cases m with
    | zero =>
      have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
      simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexL2
      exact ⟨_, _, c1v, hexL2, hldL, ⟨rfl, hfrL⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag1,
        by rw [hc1v_eq]; split <;> omega,
        by simp only [readWords, limbs32Val, v4_get0, WordMem.readWord_writeWord_same,
          Nat.mul_zero, Nat.add_zero, hc1v_eq]; exact hcarry0⟩
    | succ m' =>
      have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne_zero (by omega) (by omega)
      simp only [htk, ↓reduceIte] at hexL2
      have hp4 : (p + 4#32).toNat = p.toNat + 4 := addr_add_toNat (by omega)
      let cL2 : BioCoreState := ⟨0x08d8#32,
        ⟨y1, y2, y3, y4, c1v, y6, y7, y8, BitVec.ofNat 32 (m' + 1), y10, y11, y12, s0, y14,
          p + 4#32⟩, gm', em', false, none⟩
      let shL2 : BioSharedState := ⟨fs', gp', ev', fe',
        ⟨jm0.writeWord (p.extractLsb' 2 10) s0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      obtain ⟨cR, shR, cout, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, ha0R, hgmR, hemR, hagR,
        hcoLe, hvalR⟩ :=
        ih (p + 4#32) c1v cL2 shL2 (by omega) (by rw [hc1v_eq]; split <;> omega)
          hldL rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
      have hagR' : imemAgreeOutside (jm0.writeWord (p.extractLsb' 2 10) s0) (shR.imems.get 0)
          (p.toNat / 4 + 1) (p.toNat / 4 + (m' + 2)) := by
        simpa only [shL2, v4_get0, hp4, show (p.toNat + 4) / 4 = p.toNat / 4 + 1 by omega,
          show p.toNat / 4 + 1 + (m' + 1) = p.toNat / 4 + (m' + 2) by omega] using hagR
      have htailEq : readWords (jm0.writeWord (p.extractLsb' 2 10) s0) (p + 4#32) (m' + 1) =
          readWords jm0 (p + 4#32) (m' + 1) := by
        have hag1' : imemAgreeOutside jm0 (jm0.writeWord (p.extractLsb' 2 10) s0)
            (p.toNat / 4) (p.toNat / 4 + 1) := imemAgreeOutside_writeWord (by omega) (by omega) _
        exact readWords_eq_of_agreeOutside hag1' (by omega) (by omega) (Or.inr (by omega))
      refine ⟨cR, shR, cout, hexL2.trans hexR, hldR,
        BioFullFrame.trans (⟨rfl, hfrL⟩ : BioFullFrame shL shL2) hfrR,
        hntR, hnpR, hpcR, hraR, hspR, ha0R, hgmR, hemR,
        hag1.trans (hagR'.mono (by omega) (by omega)), hcoLe, ?_⟩
      change limbs32Val ((shR.imems.get 0).readWord (p.extractLsb' 2 10) ::
          readWords (shR.imems.get 0) (p + 4#32) (m' + 1)) + 2 ^ (32 * (m' + 2)) * cout.toNat =
        limbs32Val (w0 :: readWords jm0 (p + 4#32) (m' + 1)) + carry.toNat
      rw [hagR' (p.extractLsb' 2 10) (Or.inl (by omega)), WordMem.readWord_writeWord_same]
      simp only [limbs32Val]
      have hvalR' : limbs32Val (readWords (shR.imems.get 0) (p + 4#32) (m' + 1)) +
          2 ^ (32 * (m' + 1)) * cout.toNat =
          limbs32Val (readWords jm0 (p + 4#32) (m' + 1)) + c1v.toNat := by
        simpa only [shL2, v4_get0, htailEq] using hvalR
      rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Nat.pow_add, Nat.mul_assoc,
        Nat.add_assoc, ← Nat.mul_add, hvalR', Nat.mul_add, hc1v_eq, show s0 = w0 + carry from rfl]
      omega

theorem fe_freeze_spec {c : BioCoreState} {sh : BioSharedState} {dst : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x08c0#32) (ha0 : c.regs.X10 = dst)
    (hlo : 0x0F10 ≤ dst.toNat) (hhi : dst.toNat + 32 ≤ 0x1000) (hal : dst.toNat % 4 = 0)
    (hf2 : (sh.fifos.get 2).entries = []) :
    ∃ c' sh',
      BioExecPCs feFreezePCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
      (sh'.fifos.get 2).entries = [] ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.regs.X1 ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + 8) ∧
      limbs32Val (readWords (sh'.imems.get 0) dst 8) =
        limbs32Val (readWords (sh.imems.get 0) dst 8) % p25519 := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  rcases sh with ⟨⟨f0, f1, f2, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  rcases f2 with ⟨ent2, lr2⟩
  dsimp only at hnt hnp hpc ha0 hf2
  rw [v4_get2] at hf2; dsimp only at hf2
  subst tr; subst pw; subst pc0; subst x10; subst ent2
  let cIn : BioCoreState := ⟨0x08c0#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, dst, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  let shIn : BioSharedState := ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem,
    flt, irq⟩
  have hd28 : (dst + 28#32).toNat = dst.toNat + 28 := addr_add_toNat (by omega)
  have hpre0 : SLBlockPre frzProlOps cIn shIn := by
    dsimp only [cIn, shIn, frzProlOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_28_w32]
    exact ⟨trivial, ⟨by omega, by omega⟩, trivial, trivial, trivial,
      ⟨by omega, by omega, by omega⟩, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hex0, hld0, hfr0, _, _⟩ :=
    bioExecPCs_of_slBlock 10 0x08c0 frzProlOps cIn shIn frzProlOps_dec hload rfl rfl rfl hpre0
  dsimp only [cIn, shIn, frzProlOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [v4_get0, v4_set0, i64_28_w32, i64_19_w32, i64_8_w32, i64_1_nat, i64_31_nat,
    BitVec.zero_add] at hex0 hld0 hfr0
  have hpc0 : ((0x08c0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
    2#32 + 2#32) = 0x08d8#32 := rfl
  rw [hpc0] at hex0
  let w7 := im0.readWord ((dst + 28#32).extractLsb' 2 10)
  let w7Lo := (w7 <<< 1).ushiftRight 1
  let c0Init := w7.ushiftRight 31 * 19#32
  let imP0 := im0.writeWord ((dst + 28#32).extractLsb' 2 10) w7Lo
  have hd28Idx : ((dst + 28#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), hd28]; omega
  have hagP0 : imemAgreeOutside im0 imP0 (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord (by omega) (by omega) w7Lo
  have hXeq : limbs32Val (readWords imP0 dst 8) + 2 ^ 255 * (w7.toNat / 2 ^ 31) =
      limbs32Val (readWords im0 dst 8) ∧ limbs32Val (readWords imP0 dst 8) < 2 ^ 255 := by
    have hsp0 := readWords_append im0 dst 7 1 (by omega)
    have hsp1 := readWords_append imP0 dst 7 1 (by omega)
    have hlo7 : readWords imP0 dst 7 = readWords im0 dst 7 :=
      readWords_eq_of_agreeOutside hagP0 (by omega) hal (Or.inl (by omega))
    have hlt7 : limbs32Val (readWords im0 dst 7) < 2 ^ 224 := by
      have := limbs32Val_lt_pow (readWords im0 dst 7); rwa [readWords_length] at this
    rw [show (8 : Nat) = 7 + 1 from rfl, hsp0, hsp1, hlo7,
      show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
      limbs32Val_append, limbs32Val_append, readWords_length]
    simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero]
    rw [show imP0.readWord ((dst + 28#32).extractLsb' 2 10) =
      w7Lo from WordMem.readWord_writeWord_same _ _ _,
      show im0.readWord ((dst + 28#32).extractLsb' 2 10) = w7 from rfl,
      show w7Lo.toNat = w7.toNat % 2 ^ 31 from bv32_strip_top_toNat w7]
    have hw7lt := w7.isLt
    constructor <;> omega
  -- Pass 1 loop (.Lfrz_p1 at 0x08d8)
  let cP1In : BioCoreState := ⟨0x08d8#32,
    ⟨x1, x2, x3, x4, c0Init, 19#32, x7, x8, 8#32, dst, x11, x12, w7Lo, x14, dst⟩, gm, x1, false,
      none⟩
  let shP1In : BioSharedState := ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp, ev, fe, ⟨imP0, im1, im2, im3⟩, emem,
    flt, irq⟩
  obtain ⟨c1, sh1, cout1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, ha01, hgm1, hem1, hag1,
    hco1, hval1⟩ :=
    frz_p1_loop 8 dst c0Init cP1In shP1In (by decide)
      (by rw [bv32_top_mul19]; have := w7.isLt; omega)
      hld0 rfl rfl rfl rfl rfl rfl hlo hhi hal
  have hYval : limbs32Val (readWords (sh1.imems.get 0) dst 8) + 2 ^ 255 * (w7.toNat / 2 ^ 31) =
      limbs32Val (readWords im0 dst 8) + 19 * (w7.toNat / 2 ^ 31) ∧
      limbs32Val (readWords (sh1.imems.get 0) dst 8) < 2 ^ 255 + 19 := by
    have hc0N : c0Init.toNat = 19 * (w7.toNat / 2 ^ 31) := bv32_top_mul19 w7
    dsimp only [shP1In, v4_get0] at hval1
    rw [hc0N] at hval1
    have hw7lt := w7.isLt
    have hco0 : cout1.toNat = 0 := by omega
    rw [hco0] at hval1
    omega
  -- Mid block (0x08e8, 3 insns)
  rcases c1 with ⟨pc1, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm1, em1,
    tr1, pw1⟩
  rcases sh1 with ⟨fs1, gp1, ev1, fe1, ⟨imP1, jm1, jm2, jm3⟩, emem1, flt1, irq1⟩
  dsimp only [cP1In] at hnt1 hnp1 hpc1 hra1 hsp1 ha01 hgm1 hem1
  simp only [v4_get0] at hYval
  subst tr1; subst pw1; subst pc1; subst y1; subst y2; subst y10; subst gm1; subst em1
  have hfs1 : fs1 = ⟨f0, f1, ⟨[], lr2⟩, f3⟩ := hfr1.1
  subst hfs1
  let cMidIn : BioCoreState := ⟨0x08e8#32,
    ⟨x1, x2, y3, y4, y5, y6, y7, y8, y9, dst, y11, y12, y13, y14, y15⟩, gm, x1, false, none⟩
  let shP1Out : BioSharedState := ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp1, ev1, fe1, ⟨imP1, jm1, jm2, jm3⟩,
    emem1, flt1, irq1⟩
  obtain ⟨hexMid, hldMid, hfrMid, _, _⟩ :=
    bioExecPCs_of_slBlock 3 0x08e8 frzMidOps cMidIn shP1Out frzMidOps_dec hld1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial⟩
  dsimp only [cMidIn, frzMidOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexMid hldMid hfrMid
  simp only [i64_19_w32, i64_8_w32, BitVec.zero_add] at hexMid hldMid hfrMid
  have hpcMid : ((0x08e8#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x08ee#32 := rfl
  rw [hpcMid] at hexMid
  -- Pass 2 loop (.Lfrz_p2 at 0x08ee): pushes zs = Y + 19 into FIFO2
  have hp2 : ∀ (k : Nat) (p carry : BitVec 32) (ck : BioCoreState) (shk : BioSharedState)
      (hk : 0 < k), carry.toNat ≤ 19 → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x08ee#32 → ck.regs.X15 = p → ck.regs.X5 = carry → ck.regs.X9 = BitVec.ofNat 32 k →
      p.toNat + 4 * k ≤ 0x1000 → p.toNat % 4 = 0 →
      (shk.fifos.get 2).entries.length + k ≤ bioFifoDepth →
      ∃ (c2 : BioCoreState) (sh2 : BioSharedState) (zs : List (BitVec 32)) (cout : BitVec 32)
        (hlenZ : zs.length = k),
        BioExecPCs (frzP2LoopPCs k) ck shk c2 sh2 ∧
        x25519Loaded sh2 ∧ BioNonFifoFrame shk sh2 ∧
        sh2.imems = shk.imems ∧
        (∀ fid : FifoId, fid ≠ 2 → sh2.fifos.get fid = shk.fifos.get fid) ∧
        (sh2.fifos.get 2).entries = (shk.fifos.get 2).entries ++ zs ∧
        c2.trapped = false ∧ c2.pendingWb = none ∧
        c2.pc = 0x08fe#32 ∧ c2.regs.X1 = ck.regs.X1 ∧ c2.regs.X2 = ck.regs.X2 ∧
        c2.regs.X10 = ck.regs.X10 ∧ c2.regs.X13 = zs[k - 1]'(by omega) ∧
        c2.gpioMask = ck.gpioMask ∧ c2.eventMask = ck.eventMask ∧
        cout.toNat ≤ 1 ∧
        limbs32Val zs + 2 ^ (32 * k) * cout.toNat =
          limbs32Val (readWords (shk.imems.get 0) p k) + carry.toNat := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h0; omega
    | succ m ih =>
      intro p carry ck shk _ hcb hldk hntk hnpk hpck ha5k ht0k hs1k hph hpa hrm
      rcases ck with ⟨pc', ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gm',
        em', tr', pw'⟩
      rcases shk with ⟨⟨g0, g1, g2, g3⟩, gp', ev', fe', ⟨km0, km1, km2, km3⟩, emem', flt', irq'⟩
      dsimp only at hntk hnpk hpck ha5k ht0k hs1k hrm
      rw [v4_get2] at hrm
      subst tr'; subst pw'; subst pc'; subst z15; subst z5; subst z9
      let cL : BioCoreState := ⟨0x08ee#32,
        ⟨z1, z2, z3, z4, carry, z6, z7, z8, BitVec.ofNat 32 (m + 1), z10, z11, z12, z13, z14, p⟩,
          gm', em', false, none⟩
      let shL : BioSharedState := ⟨⟨g0, g1, g2, g3⟩, gp', ev', fe', ⟨km0, km1, km2, km3⟩, emem',
        flt', irq'⟩
      have hpreL : SLBlockPre frzP2Ops cL shL := by
        dsimp only [cL, shL, frzP2Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        simp only [v4_get2, i64_0_w32, BitVec.add_zero]
        exact ⟨⟨by omega, hpa⟩, trivial, trivial, fifo_push_list_writable (by omega), trivial,
          trivial, trivial⟩
      obtain ⟨hexL, hldL, hfrL, _, _⟩ :=
        bioExecPCs_of_slBlock 6 0x08ee frzP2Ops cL shL frzP2Ops_dec hldk rfl rfl rfl hpreL
      dsimp only [cL, shL, frzP2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
        evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexL hldL hfrL
      simp only [v4_get0, v4_get2, v4_set2, i64_0_w32, BitVec.add_zero, i64_4_w32,
        i64_m1_w32] at hexL hldL hfrL
      have hpcL : ((0x08ee#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32) = 0x08fc#32 :=
        rfl
      have hs1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
        bv32_sub_one_eq_ofNat (by omega) (by omega)
      rw [hpcL, hs1'] at hexL
      let w0 := km0.readWord (p.extractLsb' 2 10)
      let s0 := w0 + carry
      let c1v : BitVec 32 := if s0.ult carry then 1#32 else 0#32
      have hc1v_eq : c1v.toNat = if s0.ult carry then 1 else 0 := by dsimp only [c1v]; split <;> rfl
      have hcarry0 := bv32_add_carry_eq w0 carry
      have hf2P : (g2.push s0).entries = g2.entries ++ [s0] := fifo_push_entries g2 s0 (by omega)
      have hfo1 : ∀ fid : FifoId, fid ≠ 2 →
          (Vec4.mk g0 g1 (g2.push s0) g3).get fid = (Vec4.mk g0 g1 g2 g3).get fid := by
        intro fid hne
        match fid with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => rfl
        | ⟨2, _⟩ => exact absurd rfl hne
      have hexL2 := hexL.trans (bioExecPCs_branch_tgt 0x08fc 1 .x9 .x0 (-14) 2 0x08ee#32 0x08fe#32
        (by decide) (by decide) (by decide) hldL rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
        simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexL2
        exact ⟨_, _, [s0], c1v, rfl, hexL2, hldL, hfrL, rfl, hfo1, hf2P, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, by rw [hc1v_eq]; split <;> omega,
          by simp only [readWords, limbs32Val, v4_get0, Nat.mul_zero, Nat.add_zero,
            hc1v_eq]; exact hcarry0⟩
      | succ m' =>
        have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
          bv32_ofNat_bne_zero (by omega) (by omega)
        simp only [htk, ↓reduceIte] at hexL2
        have hp4 : (p + 4#32).toNat = p.toNat + 4 := addr_add_toNat (by omega)
        have hrmL : (g2.push s0).entries.length + (m' + 1) ≤ bioFifoDepth := by
          rw [hf2P, List.length_append]; simp; omega
        let cL2 : BioCoreState := ⟨0x08ee#32,
          ⟨z1, z2, z3, z4, c1v, z6, z7, z8, BitVec.ofNat 32 (m' + 1), z10, z11, z12, s0, z14,
            p + 4#32⟩, gm', em', false, none⟩
        let shL2 : BioSharedState := ⟨⟨g0, g1, g2.push s0, g3⟩, gp', ev', fe', ⟨km0, km1, km2, km3⟩,
          emem', flt', irq'⟩
        obtain ⟨cR, shR, zs', cout, hlenR, hexR, hldR, hfrR, himR, hfoR, hf2R, hntR, hnpR, hpcR,
          hraR, hspR, ha0R, ha3R, hgmR, hemR, hcoLe, hvalR⟩ :=
          ih (p + 4#32) c1v cL2 shL2 (by omega) (by rw [hc1v_eq]; split <;> omega)
            hldL rfl rfl rfl rfl rfl rfl (by omega) (by omega) hrmL
        refine ⟨cR, shR, s0 :: zs', cout, by simp [hlenR], hexL2.trans hexR, hldR, hfrL.trans hfrR,
          himR,
          fun fid hne' => (hfoR fid hne').trans (hfo1 fid hne'), ?_,
          hntR, hnpR, hpcR, hraR, hspR, ha0R, ?_, hgmR, hemR, hcoLe, ?_⟩
        · rw [hf2R, show (shL2.fifos.get 2).entries = g2.entries ++ [s0] from hf2P,
            List.append_assoc]; rfl
        · exact ha3R
        · change limbs32Val (s0 :: zs') + 2 ^ (32 * (m' + 2)) * cout.toNat =
            limbs32Val (w0 :: readWords km0 (p + 4#32) (m' + 1)) + carry.toNat
          simp only [limbs32Val]
          have hvalR' : limbs32Val zs' + 2 ^ (32 * (m' + 1)) * cout.toNat =
              limbs32Val (readWords km0 (p + 4#32) (m' + 1)) + c1v.toNat := by
            simpa only [shL2, v4_get0] using hvalR
          rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Nat.pow_add, Nat.mul_assoc,
            Nat.add_assoc, ← Nat.mul_add, hvalR', Nat.mul_add, hc1v_eq,
              show s0 = w0 + carry from rfl]
          omega
  let cP2In : BioCoreState := ⟨0x08ee#32,
    ⟨x1, x2, y3, y4, 19#32, y6, y7, y8, 8#32, dst, y11, y12, y13, y14, dst⟩, gm, x1, false, none⟩
  obtain ⟨c2, sh2, zs, cout2, hlenZ, hex2, hld2, hfr2, him2, hfo2, hf22, hnt2, hnp2, hpc2, hra2,
    hsp2, ha02, ha32, hgm2, hem2, hco2, hval2⟩ :=
    hp2 8 dst 19#32 cP2In shP1Out (by decide) (by decide) hldMid rfl rfl rfl rfl rfl rfl hhi hal
      (by simp [shP1Out, v4_get2, bioFifoDepth])
  have hZval : limbs32Val zs = limbs32Val (readWords imP1 dst 8) + 19 := by
    have hval2' : limbs32Val zs + 2 ^ 256 * cout2.toNat =
        limbs32Val (readWords imP1 dst 8) + 19 := by
      simpa only [shP1Out, v4_get0, show (19#32 : BitVec 32).toNat = 19 from rfl] using hval2
    have hYlt := hYval.2
    have hco0 : cout2.toNat = 0 := by omega
    rw [hco0] at hval2'
    omega
  -- Sign mask (0x08fe) + jal .Lfrz_cmov_call (0x0902)
  rcases c2 with ⟨pc2, ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩, gm2, em2,
    tr2, pw2⟩
  dsimp only [cP2In] at hnt2 hnp2 hpc2 hra2 hsp2 ha02 ha32 hgm2 hem2
  subst tr2; subst pw2; subst pc2; subst u1; subst u2; subst u10; subst u13; subst gm2; subst em2
  let z7 := zs[7]'(by omega)
  let mask := z7.sshiftRight 31
  have hmaskEq : mask = if z7.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := bv32_srai31_eq z7
  have hmaskOr : mask = 0#32 ∨ mask = 0xffffffff#32 := by rw [hmaskEq]; split <;> simp
  let cSignIn : BioCoreState := ⟨0x08fe#32,
    ⟨x1, x2, u3, u4, u5, u6, u7, u8, u9, dst, u11, u12, z7, u14, u15⟩, gm, x1, false, none⟩
  obtain ⟨hexSign, hldSign, hfrSign, _, _⟩ :=
    bioExecPCs_of_slBlock 1 0x08fe frzSignOps cSignIn sh2 frzSignOps_dec hld2 rfl rfl rfl ⟨trivial,
      trivial⟩
  dsimp only [cSignIn, frzSignOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexSign hldSign hfrSign
  simp only [i64_31_nat] at hexSign hldSign hfrSign
  have hpcSign : ((0x08fe#32 : BitVec 32) + 4#32) = 0x0902#32 := rfl
  rw [hpcSign] at hexSign
  have hexJal := hexSign.trans (bioExecPCs_jal_tgt 0x0902 .x1 14 2 0x0904#32 0x0910#32
    (by decide) (by decide) (by decide) hldSign rfl rfl rfl)
  dsimp only [setSReg, BioRegs.set] at hexJal
  -- Call fe_freeze_cmov_spec at 0x0910
  let cCmovIn : BioCoreState := ⟨0x0910#32,
    ⟨0x0904#32, x2, u3, u4, u5, u6, u7, mask, u9, dst, u11, u12, z7, u14, u15⟩, gm, x1, false, none⟩
  have hf22' : (sh2.fifos.get 2).entries = zs ++ [] := by
    simpa [shP1Out, v4_get2] using hf22
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hfo3, hf23, hnt3, hnp3, hpc3, hra3, hsp3, ha03, ha33, hgm3,
    hem3, hag3, hrw3⟩ :=
    fe_freeze_cmov_spec (c := cCmovIn) (sh := sh2) (dst := dst) (mask := mask) (ys := zs) (rest :=
      [])
      hldSign rfl rfl rfl rfl rfl hmaskOr hlo hhi hal hlenZ hf22'
  -- Epilogue (0x0904, 4 insns + ret at 0x090e)
  rcases c3 with ⟨pc3, ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩, gm3, em3,
    tr3, pw3⟩
  rcases sh3 with ⟨fs3, gp3, ev3, fe3, ⟨im30, im31, im32, im33⟩, emem3, flt3, irq3⟩
  dsimp only [cCmovIn] at hnt3 hnp3 hpc3 hra3 hsp3 ha03 ha33 hgm3 hem3
  have hpc3' : pc3 = 0x0904#32 := by rw [hpc3]; rfl
  subst tr3; subst pw3; subst pc3; subst v1; subst v2; subst v10; subst v13; subst gm3; subst em3
  let sel7 := if mask =
    0#32 then (readWords (sh2.imems.get 0) dst 8)[7]'(by simp [readWords_length])
    else zs[7]'(by omega)
  have hd32m4 : dst + 32#32 + 0xfffffffc#32 = dst + 28#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      show (32#32 : BitVec 32).toNat = 32 from rfl,
      show (28#32 : BitVec 32).toNat = 28 from rfl,
      show (0xfffffffc#32 : BitVec 32).toNat = 2 ^ 32 - 4 from rfl]
    have hsum : (dst.toNat + 32) % 2 ^ 32 + (2 ^ 32 - 4) = (dst.toNat + 28) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  let cEpiIn : BioCoreState := ⟨0x0904#32,
    ⟨0x0904#32, x2, v3, v4, v5, v6, v7, v8, v9, dst + 32#32, v11, v12, sel7, v14, v15⟩, gm, x1,
      false, none⟩
  let shEpiIn : BioSharedState := ⟨fs3, gp3, ev3, fe3, ⟨im30, im31, im32, im33⟩, emem3, flt3, irq3⟩
  have hpreEpi : SLBlockPre frzEpiOps cEpiIn shEpiIn := by
    dsimp only [cEpiIn, shEpiIn, frzEpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_m4_w32, hd32m4]
    exact ⟨trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial, trivial⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 4 0x0904 frzEpiOps cEpiIn shEpiIn frzEpiOps_dec hld3 rfl rfl rfl hpreEpi
  dsimp only [cEpiIn, shEpiIn, frzEpiOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_1_nat, i64_m4_w32, hd32m4,
    BitVec.zero_add] at hexEpi hldEpi hfrEpi
  have hpcEpi : ((0x0904#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32) = 0x090e#32 := rfl
  rw [hpcEpi] at hexEpi
  have hpcAll := (((((hex0.trans hex1).trans hexMid).trans hex2).trans hexJal).trans hex3).trans
    (hexEpi.trans (bioExecPCs_ret_at 0x090e (by decide) hldEpi rfl rfl rfl))
  rw [show (((((([0x08c0#32, 0x08c2#32, 0x08c4#32, 0x08c8#32, 0x08ca#32, 0x08cc#32, 0x08ce#32,
    0x08d0#32,
      0x08d4#32, 0x08d6#32] ++ frzP1LoopPCs 8) ++ [0x08e8#32, 0x08ea#32,
        0x08ec#32]) ++ frzP2LoopPCs 8) ++
      ([0x08fe#32] ++ [0x0902#32])) ++ feFreezeCmovPCs) ++
      ([0x0904#32, 0x0906#32, 0x0908#32,
        0x090c#32] ++ [0x090e#32])) = feFreezePCs from rfl] at hpcAll
  have hfoAll : ∀ fid : FifoId, fid ≠ 2 → fs3.get fid = (Vec4.mk f0 f1 ⟨[], lr2⟩ f3).get fid :=
    fun fid hne => (hfo3 fid hne).trans (hfo2 fid hne)
  have hfrAll : BioNonFifoFrame shIn ⟨fs3, gp3, ev3, fe3,
      ⟨im30.writeWord ((dst + 28#32).extractLsb' 2 10) ((sel7 <<< 1).ushiftRight 1), im31, im32,
        im33⟩,
      emem3, flt3, irq3⟩ :=
    ((((hfr0.trans hfr1.2).trans hfrMid).trans hfr2).trans (hfrSign.trans hfr3)).trans hfrEpi
  let imFinal := im30.writeWord ((dst + 28#32).extractLsb' 2 10) ((sel7 <<< 1).ushiftRight 1)
  have hagEpi : imemAgreeOutside im30 imFinal (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  have him20 : sh2.imems.get 0 = imP1 := by rw [him2]; rfl
  have hagAll : imemAgreeOutside im0 imFinal (dst.toNat / 4) (dst.toNat / 4 + 8) := by
    have hag1' : imemAgreeOutside imP0 imP1 (dst.toNat / 4) (dst.toNat / 4 + 8) := hag1
    have hag3' : imemAgreeOutside imP1 im30 (dst.toNat / 4) (dst.toNat / 4 + 8) := by
      simpa [him20, v4_get0] using hag3
    exact ((hagP0.mono (by omega) (by omega)).trans hag1').trans
      (hag3'.trans (hagEpi.mono (by omega) (by omega)))
  refine ⟨_, _, hpcAll, hldEpi, hfrAll, hfoAll, hf23, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagAll, ?_⟩
  -- Canonical mod p25519 arithmetic!
  change limbs32Val (readWords imFinal dst 8) = limbs32Val (readWords im0 dst 8) % p25519
  have hspF := readWords_append imFinal dst 7 1 (by omega)
  have hsp3 := readWords_append im30 dst 7 1 (by omega)
  have hlo7 : readWords imFinal dst 7 = readWords im30 dst 7 :=
    readWords_eq_of_agreeOutside hagEpi (by omega) hal (Or.inl (by omega))
  have hrw3' : readWords im30 dst 8 = if mask = 0#32 then readWords imP1 dst 8 else zs := by
    simpa [him20, v4_get0] using hrw3
  have hsel7Eq : sel7 = (readWords im30 dst 8)[7]'(by simp [readWords_length]) := by
    dsimp only [sel7]; rw [him20]; simp only [hrw3']; split <;> rfl
  have hsel7Rd : im30.readWord ((dst + 28#32).extractLsb' 2 10) = sel7 := by
    rw [hsel7Eq, readWords_getElem im30 dst 8 7 (by decide) (by omega)]
  have hvalF : limbs32Val (readWords imFinal dst 8) + 2 ^ 255 * (sel7.toNat / 2 ^ 31) =
      limbs32Val (readWords im30 dst 8) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, hspF, hsp3, hlo7,
      show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
      limbs32Val_append, limbs32Val_append, readWords_length]
    dsimp only [imFinal, readWords, limbs32Val]
    rw [WordMem.readWord_writeWord_same, hsel7Rd, bv32_strip_top_toNat]
    have hlt := sel7.isLt; omega
  have hz7Val : limbs32Val zs = limbs32Val (zs.take 7) + 2 ^ 224 * z7.toNat :=
    limbs32Val_8_eq zs hlenZ
  have hz7lt : limbs32Val (zs.take 7) < 2 ^ 224 := by
    have := limbs32Val_lt_pow (zs.take 7); rw [List.length_take, hlenZ] at this; exact this
  have hY8 := limbs32Val_8_eq (readWords imP1 dst 8) (readWords_length _ _ _)
  have hY7lt : limbs32Val ((readWords imP1 dst 8).take 7) < 2 ^ 224 := by
    have := limbs32Val_lt_pow ((readWords imP1 dst 8).take 7)
    rw [List.length_take, readWords_length] at this; exact this
  have hXmod : limbs32Val (readWords im0 dst 8) % p25519 =
      limbs32Val (readWords imP1 dst 8) % p25519 := by
    have h1 := hYval.1
    have hp : p25519 = 2 ^ 255 - 19 := rfl
    have hw7lt := w7.isLt
    by_cases hb : w7.toNat / 2 ^ 31 = 0
    · rw [hb] at h1; simp at h1; rw [h1]
    · have hb1 : w7.toNat / 2 ^ 31 = 1 := by omega
      rw [hb1] at h1
      have hsub : limbs32Val (readWords im0 dst 8) =
          limbs32Val (readWords imP1 dst 8) + p25519 := by omega
      rw [hsub, Nat.add_mod_right]
  rw [hXmod]
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  have hYlt := hYval.2
  by_cases hltZ : z7.toNat < 2 ^ 31
  · have hm0 : mask = 0#32 := by simp [hmaskEq, hltZ]
    have hZlt : limbs32Val zs < 2 ^ 255 := by omega
    have hYltP : limbs32Val (readWords imP1 dst 8) < p25519 := by omega
    have hsel7_lt : sel7.toNat < 2 ^ 31 := by
      have : sel7 = (readWords imP1 dst 8)[7]'(by simp [readWords_length]) := by
        dsimp only [sel7]; simp [him20, hm0]
      rw [this]; omega
    simp only [hm0, ↓reduceIte] at hrw3'
    rw [hrw3'] at hvalF
    have hdiv0 : sel7.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt hsel7_lt
    rw [hdiv0, Nat.mul_zero, Nat.add_zero] at hvalF
    rw [hvalF, Nat.mod_eq_of_lt hYltP]
  · have hm1 : mask = 0xffffffff#32 := by simp [hmaskEq, hltZ]
    have hmNe : mask ≠ 0#32 := by rw [hm1]; decide
    have hZge : 2 ^ 255 ≤ limbs32Val zs := by omega
    have hYgeP : p25519 ≤ limbs32Val (readWords imP1 dst 8) := by omega
    have hsel7EqZ : sel7 = z7 := by dsimp only [sel7]; simp [hmNe]; rfl
    have hz7lt32 := z7.isLt
    have hdiv1 : sel7.toNat / 2 ^ 31 = 1 := by rw [hsel7EqZ]; omega
    simp only [hmNe, ↓reduceIte] at hrw3'
    rw [hrw3', hdiv1, Nat.mul_one] at hvalF
    have hfinEq : limbs32Val (readWords imFinal dst 8) =
        limbs32Val (readWords imP1 dst 8) - p25519 := by omega
    rw [hfinEq]
    have hYeq : limbs32Val (readWords imP1 dst 8) =
        (limbs32Val (readWords imP1 dst 8) - p25519) + p25519 := by omega
    have hmod : limbs32Val (readWords imP1 dst 8) % p25519 =
        (limbs32Val (readWords imP1 dst 8) - p25519) % p25519 := by
      conv => lhs; rw [hYeq]
      exact Nat.add_mod_right _ _
    rw [hmod]
    exact (Nat.mod_eq_of_lt (by omega)).symm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
