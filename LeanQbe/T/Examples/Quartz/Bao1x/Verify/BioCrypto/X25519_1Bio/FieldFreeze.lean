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
public signature) for `.Lfrz_cmov_call` (`0x0910`) and `fe_freeze` (`0x08c0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec & Block Helpers -/


private theorem xor_cmov_sel (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    (a ^^^ ((a ^^^ b) &&& m)) = (if m = 0#32 then a else b) := by
  rcases hm with rfl | rfl <;> grind

private theorem bv32_srai31_eq (x : BitVec 32) :
    x.sshiftRight 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond]
  split
  · simp only [show x.toNat < 2 ^ 31 by omega, ↓reduceIte, Int.shiftRight_eq_div_pow]
    change (x.toNat : Int) / (2 ^ 31 : Int) = 0
    omega
  · simp only [show ¬(x.toNat < 2 ^ 31) by omega, ↓reduceIte, Int.shiftRight_eq_div_pow]
    change ((x.toNat : Int) - 2 ^ 32) / (2 ^ 31 : Int) = -1
    omega

private theorem bv32_top_mul19 (x : BitVec 32) :
    (x.ushiftRight 31 * 19#32).toNat = 19 * (x.toNat / 2 ^ 31) := by
  have := x.isLt
  have hsr : (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_mul, hsr, show (19#32 : BitVec 32).toNat = 19 from rfl]
  omega

private theorem limbs32Val_8_eq (ws : List (BitVec 32)) (h : ws.length = 8) :
    limbs32Val ws = limbs32Val (ws.take 7) + 2 ^ 224 * (ws[7]'(by omega)).toNat := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases h
  simp [limbs32Val]
  omega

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
  subst tr pw pc0 x10 x8
  obtain ⟨hex0, hld0, hfr0, _, _⟩ := bioExecPCs_of_slBlock 1 0x0910 frzCmovProlOps
    ⟨0x0910#32, ⟨x1, x2, x3, x4, x5, x6, x7, mask, x9, dst, x11, x12, x13, x14, x15⟩, gm, em,
      false, none⟩ sh frzCmovProlOps_dec hload rfl rfl rfl ⟨trivial, trivial⟩
  sl_dsimp [frzCmovProlOps] at hex0 hld0 hfr0
  simp only [i64_8_w32, BitVec.zero_add] at hex0 hld0 hfr0
  rw [show ((0x0910#32 : BitVec 32) + 2#32) = 0x0912#32 from rfl] at hex0
  have hloop : ∀ (k : Nat) (d : BitVec 32) (zs : List (BitVec 32)) (ck : BioCoreState)
      (shk : BioSharedState) (hk : 0 < k) (hlen : zs.length = k),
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
          (if mask = 0#32 then (readWords (shk.imems.get 0) d k)[k - 1]'(by
              rw [readWords_length]; omega)
           else zs[k - 1]'(by omega)) ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (d.toNat / 4) (d.toNat / 4 + k) ∧
        readWords (sh1.imems.get 0) d k =
          (if mask = 0#32 then readWords (shk.imems.get 0) d k else zs) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ h0
      omega
    | succ m ih =>
      intro d zs ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
        em', tr', pw'⟩ ⟨⟨f0, f1, ⟨ent2, lr2⟩, f3⟩, gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt',
        irq'⟩ _ hlen hldk hntk hnpk hpck ha0k hs0k hs1k hlok hhik halk hf2k
      rcases zs with _ | ⟨z0, zs'⟩
      · cases hlen
      dsimp only at hntk hnpk hpck ha0k hs0k hs1k hf2k
      rw [v4_get2] at hf2k
      dsimp only at hf2k
      subst tr' pw' pc' y10 y8 y9 ent2
      obtain ⟨hexL, hldL, hfrL, _, _⟩ := bioExecPCs_of_slBlock 8 0x0912 frzCmovLoopOps
        ⟨0x0912#32, ⟨y1, y2, y3, y4, y5, y6, y7, mask, BitVec.ofNat 32 (m + 1), d, y11, y12, y13,
          y14, y15⟩, gm', em', false, none⟩
        ⟨⟨f0, f1, ⟨z0 :: (zs' ++ rest), lr2⟩, f3⟩, gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem',
          flt', irq'⟩
        frzCmovLoopOps_dec hldk rfl rfl rfl (by
          sl_dsimp [frzCmovLoopOps]
          simp only [v4_get2, i64_0_w32, BitVec.add_zero]
          exact ⟨⟨by omega, halk⟩, rfl, trivial, trivial, trivial, ⟨hlok, by omega, halk⟩, trivial,
            trivial, trivial⟩)
      sl_dsimp [frzCmovLoopOps] at hexL hldL hfrL
      simp only [v4_get0, v4_set0, v4_set2, i64_0_w32, BitVec.add_zero, i64_4_w32,
        i64_m1_w32] at hexL hldL hfrL
      rw [xor_cmov_sel (jm0.readWord (d.extractLsb' 2 10)) z0 mask hm] at hexL hldL hfrL
      rw [show ((0x0912#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
        0x0924#32 from rfl, bv32_sub1] at hexL
      let sel0 := if mask = 0#32 then jm0.readWord (d.extractLsb' 2 10) else z0
      have hdIdx := addr_wordIdx_toNat (a := d) (by omega)
      have hag1 : imemAgreeOutside jm0 (jm0.writeWord (d.extractLsb' 2 10) sel0)
          (d.toNat / 4) (d.toNat / 4 + (m + 1)) := imemAgree_wr _
      have hfo1 : ∀ fid : FifoId, fid ≠ 2 →
          (Vec4.mk f0 f1 ⟨zs' ++ rest, z0⟩ f3).get fid =
            (Vec4.mk f0 f1 ⟨z0 :: (zs' ++ rest), lr2⟩ f3).get fid :=
        fun _ h => vec4_get_set2_ne _ _ _ _ _ h
      have hexL2 :=
        hexL.trans (bioExecPCs_br 0x0924 1 .x9 .x0 (-18) 2 0x0912#32 0x0926#32 hldL rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        cases zs' with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
            ↓reduceIte] at hexL2
          exact ⟨_, _, hexL2, hldL, hfrL, hfo1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by dsimp only [readWords]
               split <;> rfl, rfl, rfl, hag1,
            by simp only [readWords, v4_get0, WordMem.readWord_writeWord_same]
               split <;> rfl⟩
      | succ m' =>
        simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexL2
        have hd4 := addr_add_toNat (a := d) (k := 4) (by omega)
        obtain ⟨cR, shR, hexR, hldR, hfrR, hfoR, hf2R, hntR, hnpR, hpcR, hraR, hspR, ha0R, ha3R,
          hgmR, hemR, hagR, hrwR⟩ := ih (d + 4#32) zs'
            ⟨0x0912#32, ⟨y1, y2, y3, y4, y5, y6, y7, mask, BitVec.ofNat 32 (m' + 1), d + 4#32, y11,
              y12, sel0, z0, (jm0.readWord (d.extractLsb' 2 10) ^^^ z0) &&& mask⟩, gm', em', false,
              none⟩
            ⟨⟨f0, f1, ⟨zs' ++ rest, z0⟩, f3⟩, gp', ev', fe',
              ⟨jm0.writeWord (d.extractLsb' 2 10) sel0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
            (by omega) (by simp at hlen; omega) hldL rfl rfl rfl rfl rfl rfl
            (by omega) (by omega) (by omega) rfl
        have hagR' : imemAgreeOutside (jm0.writeWord (d.extractLsb' 2 10) sel0) (shR.imems.get 0)
            (d.toNat / 4 + 1) (d.toNat / 4 + (m' + 2)) := by
          simpa only [v4_get0, hd4, show (d.toNat + 4) / 4 = d.toNat / 4 + 1 by omega,
            show d.toNat / 4 + 1 + (m' + 1) = d.toNat / 4 + (m' + 2) by omega] using hagR
        have htailEq : readWords (jm0.writeWord (d.extractLsb' 2 10) sel0) (d + 4#32) (m' + 1) =
            readWords jm0 (d + 4#32) (m' + 1) :=
          readWords_eq_of_agreeOutside
            (imemAgreeOutside_writeWord (lo := d.toNat / 4) (hi := d.toNat / 4 + 1)
              (by omega) (by omega) _) (by omega) (by omega) (Or.inr (by omega))
        have ha0Eq : d + 4#32 + BitVec.ofNat 32 (4 * (m' + 1)) =
            d + BitVec.ofNat 32 (4 * (m' + 2)) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]
          omega
        refine ⟨cR, shR, hexL2.trans hexR, hldR, hfrL.trans hfrR,
          fun fid h => (hfoR fid h).trans (hfo1 fid h), hf2R, hntR, hnpR, hpcR,
          hraR, hspR, ha0R.trans ha0Eq, ?_, hgmR, hemR,
          hag1.trans hagR'.widen, ?_⟩
        · rw [ha3R]
          dsimp only [v4_get0]
          simp only [htailEq]
          rfl
        · change (shR.imems.get 0).readWord (d.extractLsb' 2 10) ::
            readWords (shR.imems.get 0) (d + 4#32) (m' + 1) =
            if mask = 0#32 then jm0.readWord (d.extractLsb' 2 10) ::
              readWords jm0 (d + 4#32) (m' + 1) else z0 :: zs'
          rw [hagR' _ (Or.inl (by omega)), WordMem.readWord_writeWord_same, hrwR]
          dsimp only [v4_get0, sel0]
          rw [htailEq]
          split <;> rfl
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hfo1, hf21, hnt1, hnp1, hpc1, hra1, hsp1, ha01, ha31, hgm1,
    hem1, hag1, hrw1⟩ := hloop 8 dst ys
      ⟨0x0912#32, ⟨x1, x2, x3, x4, x5, x6, x7, mask, 8#32, dst, x11, x12, x13, x14, x15⟩, gm, em,
        false, none⟩ sh (by decide) hys hld0 rfl rfl rfl rfl rfl rfl hlo hhi hal hf2
  have hpcAll := (hex0.trans hex1).trans (bioExecPCs_ret0 0x0926 hld1 hnt1 hnp1 hpc1)
  rw [show ([0x0910#32] ++ frzCmovLoopPCs 8) ++ [0x0926#32] = feFreezeCmovPCs from rfl] at hpcAll
  exact ⟨_, sh1, hpcAll, hld1, hfr0.trans hfr1, hfo1, hf21, hnt1, hnp1,
    by dsimp only
       rw [hra1], hra1, hsp1, ha01, ha31, hgm1, hem1, hag1, hrw1⟩

/-! ## 2. `fe_freeze` (`0x08c0`) -/

def frzP1LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 =>
    [0x08d8#32, 0x08da#32, 0x08dc#32, 0x08de#32, 0x08e2#32, 0x08e4#32, 0x08e6#32] ++ frzP1LoopPCs k

def frzP2LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 =>
    [0x08ee#32, 0x08f0#32, 0x08f2#32, 0x08f6#32, 0x08f8#32, 0x08fa#32, 0x08fc#32] ++ frzP2LoopPCs k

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
  | zero =>
    intro _ _ _ _ h0
    omega
  | succ m ih =>
    intro p carry ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩ ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      _ hcb hldk hntk hnpk hpck ha5k ht0k hs1k hpl hph hpa
    dsimp only at hntk hnpk hpck ha5k ht0k hs1k
    subst tr' pw' pc' y15 y5 y9
    obtain ⟨hexL, hldL, hfrL, _, _⟩ := bioExecPCs_of_slBlock 6 0x08d8 frzP1Ops
      ⟨0x08d8#32, ⟨y1, y2, y3, y4, carry, y6, y7, y8, BitVec.ofNat 32 (m + 1), y10, y11, y12, y13,
        y14, p⟩, gm', em', false, none⟩
      ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      frzP1Ops_dec hldk rfl rfl rfl (by
        sl_dsimp [frzP1Ops]
        rw [i64_0_w32, BitVec.add_zero]
        exact ⟨⟨by omega, hpa⟩, trivial, ⟨hpl, by omega, hpa⟩, trivial, trivial, trivial, trivial⟩)
    sl_dsimp [frzP1Ops] at hexL hldL hfrL
    simp only [v4_get0, v4_set0, i64_0_w32, BitVec.add_zero, i64_4_w32,
      i64_m1_w32] at hexL hldL hfrL
    rw [show ((0x08d8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) = 0x08e6#32 from
      rfl, bv32_sub1] at hexL
    let w0 := jm0.readWord (p.extractLsb' 2 10)
    let s0 := w0 + carry
    let c1v : BitVec 32 := if s0.ult carry then 1#32 else 0#32
    have hc1v : c1v.toNat = if s0.ult carry then 1 else 0 := by
      dsimp only [c1v]
      split <;> rfl
    have hcarry0 := bv32_add_carry_eq w0 carry
    have hpIdx := addr_wordIdx_toNat (a := p) (by omega)
    have hag1 : imemAgreeOutside jm0 (jm0.writeWord (p.extractLsb' 2 10) s0)
        (p.toNat / 4) (p.toNat / 4 + (m + 1)) := imemAgree_wr _
    have hexL2 :=
      hexL.trans (bioExecPCs_br 0x08e6 1 .x9 .x0 (-14) 2 0x08d8#32 0x08e8#32 hldL rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexL2
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexL2
      exact ⟨_, _, c1v, hexL2, hldL, ⟨rfl, hfrL⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag1,
        by rw [hc1v]
           split <;> omega,
        by simp only [readWords, limbs32Val, v4_get0, WordMem.readWord_writeWord_same,
          Nat.mul_zero, Nat.add_zero, hc1v]; exact hcarry0⟩
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexL2
      have hp4 := addr_add_toNat (a := p) (k := 4) (by omega)
      obtain ⟨cR, shR, cout, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, ha0R, hgmR, hemR,
        hagR, hcoLe, hvalR⟩ := ih (p + 4#32) c1v
          ⟨0x08d8#32, ⟨y1, y2, y3, y4, c1v, y6, y7, y8, BitVec.ofNat 32 (m' + 1), y10, y11, y12,
            s0, y14, p + 4#32⟩, gm', em', false, none⟩
          ⟨fs', gp', ev', fe', ⟨jm0.writeWord (p.extractLsb' 2 10) s0, jm1, jm2, jm3⟩, emem', flt',
            irq'⟩ (by omega) (by rw [hc1v]; split <;> omega)
          hldL rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
      have hagR' : imemAgreeOutside (jm0.writeWord (p.extractLsb' 2 10) s0) (shR.imems.get 0)
          (p.toNat / 4 + 1) (p.toNat / 4 + (m' + 2)) := by
        simpa only [v4_get0, hp4, show (p.toNat + 4) / 4 = p.toNat / 4 + 1 by omega,
          show p.toNat / 4 + 1 + (m' + 1) = p.toNat / 4 + (m' + 2) by omega] using hagR
      have htailEq : readWords (jm0.writeWord (p.extractLsb' 2 10) s0) (p + 4#32) (m' + 1) =
          readWords jm0 (p + 4#32) (m' + 1) :=
        readWords_eq_of_agreeOutside
          (imemAgreeOutside_writeWord (lo := p.toNat / 4) (hi := p.toNat / 4 + 1)
            (by omega) (by omega) _) (by omega) (by omega) (Or.inr (by omega))
      refine ⟨cR, shR, cout, hexL2.trans hexR, hldR, (BioFullFrame.ofNf hfrL).trans hfrR,
        hntR, hnpR, hpcR, hraR, hspR, ha0R, hgmR, hemR,
        hag1.trans hagR'.widen, hcoLe, ?_⟩
      change limbs32Val ((shR.imems.get 0).readWord (p.extractLsb' 2 10) ::
          readWords (shR.imems.get 0) (p + 4#32) (m' + 1)) + 2 ^ (32 * (m' + 2)) * cout.toNat =
        limbs32Val (w0 :: readWords jm0 (p + 4#32) (m' + 1)) + carry.toNat
      rw [hagR' _ (Or.inl (by omega)), WordMem.readWord_writeWord_same]
      simp only [limbs32Val, v4_get0, htailEq] at hvalR ⊢
      rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Nat.pow_add, Nat.mul_assoc,
        Nat.add_assoc, ← Nat.mul_add, hvalR, Nat.mul_add, hc1v, show s0 = w0 + carry from rfl]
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
  rcases sh with ⟨⟨f0, f1, ⟨ent2, lr2⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc ha0 hf2
  rw [v4_get2] at hf2
  dsimp only at hf2
  subst tr pw pc0 x10 ent2
  have hd28 := addr_add_toNat (a := dst) (k := 28) (by omega)
  obtain ⟨hex0, hld0, hfr0, _, _⟩ := bioExecPCs_of_slBlock 10 0x08c0 frzProlOps
    ⟨0x08c0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, dst, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
    ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    frzProlOps_dec hload rfl rfl rfl (by
      sl_dsimp [frzProlOps]
      rw [i64_28_w32]
      exact ⟨trivial, ⟨by omega, by omega⟩, trivial, trivial, trivial,
        ⟨by omega, by omega, by omega⟩, trivial, trivial, trivial, trivial, trivial⟩)
  sl_dsimp [frzProlOps] at hex0 hld0 hfr0
  simp only [v4_get0, v4_set0, i64_28_w32, i64_19_w32, i64_8_w32, i64_1_nat, i64_31_nat,
    BitVec.zero_add] at hex0 hld0 hfr0
  rw [show ((0x08c0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
    2#32 + 2#32) = 0x08d8#32 from rfl] at hex0
  let w7 := im0.readWord ((dst + 28#32).extractLsb' 2 10)
  let w7Lo := (w7 <<< 1).ushiftRight 1
  let c0Init := w7.ushiftRight 31 * 19#32
  let imP0 := im0.writeWord ((dst + 28#32).extractLsb' 2 10) w7Lo
  have hd28Idx : ((dst + 28#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), hd28]
    omega
  have hagP0 : imemAgreeOutside im0 imP0 (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) :=
    imemAgree_wr _
  have hXeq : limbs32Val (readWords imP0 dst 8) + 2 ^ 255 * (w7.toNat / 2 ^ 31) =
      limbs32Val (readWords im0 dst 8) ∧ limbs32Val (readWords imP0 dst 8) < 2 ^ 255 := by
    have hlo7 : readWords imP0 dst 7 = readWords im0 dst 7 :=
      readWords_eq_of_agreeOutside hagP0 (by omega) hal (Or.inl (by omega))
    have hlt7 : limbs32Val (readWords im0 dst 7) < 2 ^ 224 := by
      simpa [readWords_length] using limbs32Val_lt_pow (readWords im0 dst 7)
    rw [show (8 : Nat) = 7 + 1 from rfl, readWords_append im0 dst 7 1 (by omega),
      readWords_append imP0 dst 7 1 (by omega), hlo7,
      show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
      limbs32Val_append, limbs32Val_append, readWords_length]
    simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero, imP0,
      WordMem.readWord_writeWord_same, w7Lo, bv32_strip_top_toNat]
    have := w7.isLt
    change _ + 2 ^ 224 * (w7.toNat % 2 ^ 31) + 2 ^ 255 * (w7.toNat / 2 ^ 31) =
        _ + 2 ^ 224 * w7.toNat ∧ _ + 2 ^ 224 * (w7.toNat % 2 ^ 31) < 2 ^ 255
    exact ⟨by omega, by omega⟩
  -- Pass 1 loop (.Lfrz_p1 at 0x08d8)
  obtain ⟨c1, sh1, cout1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, ha01, hgm1, hem1, hag1,
    hco1, hval1⟩ := frz_p1_loop 8 dst c0Init
      ⟨0x08d8#32, ⟨x1, x2, x3, x4, c0Init, 19#32, x7, x8, 8#32, dst, x11, x12, w7Lo, x14, dst⟩,
        gm, x1, false, none⟩
      ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp, ev, fe, ⟨imP0, im1, im2, im3⟩, emem, flt, irq⟩ (by decide)
      (by rw [bv32_top_mul19]; have := w7.isLt; omega)
      hld0 rfl rfl rfl rfl rfl rfl hlo hhi hal
  have hYval : limbs32Val (readWords (sh1.imems.get 0) dst 8) + 2 ^ 255 * (w7.toNat / 2 ^ 31) =
      limbs32Val (readWords im0 dst 8) + 19 * (w7.toNat / 2 ^ 31) ∧
      limbs32Val (readWords (sh1.imems.get 0) dst 8) < 2 ^ 255 + 19 := by
    dsimp only [v4_get0] at hval1
    rw [bv32_top_mul19] at hval1
    have := w7.isLt
    have hco0 : cout1.toNat = 0 := by omega
    rw [hco0] at hval1
    omega
  -- Mid block (0x08e8, 3 insns)
  rcases c1 with ⟨pc1, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm1, em1,
    tr1, pw1⟩
  rcases sh1 with ⟨fs1, gp1, ev1, fe1, ⟨imP1, jm1, jm2, jm3⟩, emem1, flt1, irq1⟩
  dsimp only at hnt1 hnp1 hpc1 hra1 hsp1 ha01 hgm1 hem1
  simp only [v4_get0] at hYval
  subst tr1 pw1 pc1 y1 y2 y10 gm1 em1
  have hfs1 : fs1 = ⟨f0, f1, ⟨[], lr2⟩, f3⟩ := hfr1.1
  subst hfs1
  obtain ⟨hexMid, hldMid, hfrMid, _, _⟩ := bioExecPCs_of_slBlock 3 0x08e8 frzMidOps
    ⟨0x08e8#32, ⟨x1, x2, y3, y4, y5, y6, y7, y8, y9, dst, y11, y12, y13, y14, y15⟩, gm, x1, false,
      none⟩
    ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp1, ev1, fe1, ⟨imP1, jm1, jm2, jm3⟩, emem1, flt1, irq1⟩
    frzMidOps_dec hld1 rfl rfl rfl ⟨trivial, trivial, trivial, trivial⟩
  sl_dsimp [frzMidOps] at hexMid hldMid hfrMid
  simp only [i64_19_w32, i64_8_w32, BitVec.zero_add] at hexMid hldMid hfrMid
  rw [show ((0x08e8#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x08ee#32 from rfl] at hexMid
  -- Pass 2 loop (.Lfrz_p2 at 0x08ee)
  have hp2 : ∀ (k : Nat) (p carry : BitVec 32) (ck : BioCoreState) (shk : BioSharedState)
      (hk : 0 < k), carry.toNat ≤ 19 → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x08ee#32 → ck.regs.X15 = p → ck.regs.X5 = carry → ck.regs.X9 = BitVec.ofNat 32 k →
      p.toNat + 4 * k ≤ 0x1000 → p.toNat % 4 = 0 →
      (shk.fifos.get 2).entries.length + k ≤ bioFifoDepth →
      ∃ (c2 : BioCoreState) (sh2 : BioSharedState) (zs : List (BitVec 32)) (cout : BitVec 32)
        (hlenZ : zs.length = k),
        BioExecPCs (frzP2LoopPCs k) ck shk c2 sh2 ∧
        x25519Loaded sh2 ∧ BioNonFifoFrame shk sh2 ∧ sh2.imems = shk.imems ∧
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
    | zero =>
      intro _ _ _ _ h0
      omega
    | succ m ih =>
      intro p carry ⟨pc', ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gm',
        em', tr', pw'⟩ ⟨⟨g0, g1, g2, g3⟩, gp', ev', fe', ⟨km0, km1, km2, km3⟩, emem', flt', irq'⟩
        _ hcb hldk hntk hnpk hpck ha5k ht0k hs1k hph hpa hrm
      dsimp only at hntk hnpk hpck ha5k ht0k hs1k hrm
      rw [v4_get2] at hrm
      subst tr' pw' pc' z15 z5 z9
      obtain ⟨hexL, hldL, hfrL, _, _⟩ := bioExecPCs_of_slBlock 6 0x08ee frzP2Ops
        ⟨0x08ee#32, ⟨z1, z2, z3, z4, carry, z6, z7, z8, BitVec.ofNat 32 (m + 1), z10, z11, z12,
          z13, z14, p⟩, gm', em', false, none⟩
        ⟨⟨g0, g1, g2, g3⟩, gp', ev', fe', ⟨km0, km1, km2, km3⟩, emem', flt', irq'⟩
        frzP2Ops_dec hldk rfl rfl rfl (by
          sl_dsimp [frzP2Ops]
          simp only [v4_get2, i64_0_w32, BitVec.add_zero]
          exact ⟨⟨by omega, hpa⟩, trivial, trivial, by simp [BioFifo.writable]; omega, trivial,
            trivial, trivial⟩)
      sl_dsimp [frzP2Ops] at hexL hldL hfrL
      simp only [v4_get0, v4_get2, v4_set2, i64_0_w32, BitVec.add_zero, i64_4_w32,
        i64_m1_w32] at hexL hldL hfrL
      rw [show ((0x08ee#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32) = 0x08fc#32 from
        rfl, bv32_sub1] at hexL
      let w0 := km0.readWord (p.extractLsb' 2 10)
      let s0 := w0 + carry
      let c1v : BitVec 32 := if s0.ult carry then 1#32 else 0#32
      have hc1v : c1v.toNat = if s0.ult carry then 1 else 0 := by
        dsimp only [c1v]
        split <;> rfl
      have hcarry0 := bv32_add_carry_eq w0 carry
      have hf2P : (g2.push s0).entries = g2.entries ++ [s0] := by
        simp [BioFifo.push, BioFifo.writable, show g2.entries.length < bioFifoDepth by omega]
      have hfo1 : ∀ fid : FifoId, fid ≠ 2 →
          (Vec4.mk g0 g1 (g2.push s0) g3).get fid = (Vec4.mk g0 g1 g2 g3).get fid :=
        fun _ h => vec4_get_set2_ne _ _ _ _ _ h
      have hexL2 :=
        hexL.trans (bioExecPCs_br 0x08fc 1 .x9 .x0 (-14) 2 0x08ee#32 0x08fe#32 hldL rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
          ↓reduceIte] at hexL2
        exact ⟨_, _, [s0], c1v, rfl, hexL2, hldL, hfrL, rfl, hfo1, hf2P, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, by
            rw [hc1v]
            split <;> omega,
          by simp only [readWords, limbs32Val, v4_get0, Nat.mul_zero, Nat.add_zero, hc1v];
             exact hcarry0⟩
      | succ m' =>
        simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexL2
        have hp4 := addr_add_toNat (a := p) (k := 4) (by omega)
        obtain ⟨cR, shR, zs', cout, hlenR, hexR, hldR, hfrR, himR, hfoR, hf2R, hntR, hnpR, hpcR,
          hraR, hspR, ha0R, ha3R, hgmR, hemR, hcoLe, hvalR⟩ := ih (p + 4#32) c1v
            ⟨0x08ee#32, ⟨z1, z2, z3, z4, c1v, z6, z7, z8, BitVec.ofNat 32 (m' + 1), z10, z11, z12,
              s0, z14, p + 4#32⟩, gm', em', false, none⟩
            ⟨⟨g0, g1, g2.push s0, g3⟩, gp', ev', fe', ⟨km0, km1, km2, km3⟩, emem', flt', irq'⟩
            (by omega) (by rw [hc1v]; split <;> omega) hldL rfl rfl rfl rfl
            rfl rfl (by omega) (by omega)
            (by rw [v4_get2, hf2P, List.length_append]; simp; omega)
        refine ⟨cR, shR, s0 :: zs', cout, by simp [hlenR], hexL2.trans hexR, hldR,
          hfrL.trans hfrR, himR, fun fid h => (hfoR fid h).trans (hfo1 fid h),
          by rw [hf2R, v4_get2, hf2P, List.append_assoc]
             rfl,
          hntR, hnpR, hpcR, hraR, hspR, ha0R, ha3R, hgmR, hemR, hcoLe, ?_⟩
        change limbs32Val (s0 :: zs') + 2 ^ (32 * (m' + 2)) * cout.toNat =
          limbs32Val (w0 :: readWords km0 (p + 4#32) (m' + 1)) + carry.toNat
        simp only [limbs32Val, v4_get0] at hvalR ⊢
        rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Nat.pow_add, Nat.mul_assoc,
          Nat.add_assoc, ← Nat.mul_add, hvalR, Nat.mul_add, hc1v, show s0 = w0 + carry from rfl]
        omega
  obtain ⟨c2, sh2, zs, cout2, hlenZ, hex2, hld2, hfr2, him2, hfo2, hf22, hnt2, hnp2, hpc2, hra2,
    hsp2, ha02, ha32, hgm2, hem2, hco2, hval2⟩ := hp2 8 dst 19#32
      ⟨0x08ee#32, ⟨x1, x2, y3, y4, 19#32, y6, y7, y8, 8#32, dst, y11, y12, y13, y14, dst⟩, gm, x1,
        false, none⟩
      ⟨⟨f0, f1, ⟨[], lr2⟩, f3⟩, gp1, ev1, fe1, ⟨imP1, jm1, jm2, jm3⟩, emem1, flt1, irq1⟩
      (by decide) (by decide) hldMid rfl rfl rfl rfl rfl rfl hhi hal
      (by simp [v4_get2, bioFifoDepth])
  have hZval : limbs32Val zs = limbs32Val (readWords imP1 dst 8) + 19 := by
    simp only [v4_get0, show (19#32 : BitVec 32).toNat = 19 from rfl] at hval2
    have hYlt := hYval.2
    have hco0 : cout2.toNat = 0 := by omega
    rw [hco0] at hval2
    omega
  -- Sign mask (0x08fe) + jal .Lfrz_cmov_call (0x0902)
  rcases c2 with ⟨pc2, ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩, gm2, em2,
    tr2, pw2⟩
  dsimp only at hnt2 hnp2 hpc2 hra2 hsp2 ha02 ha32 hgm2 hem2
  subst tr2 pw2 pc2 u1 u2 u10 u13 gm2 em2
  let z7 := zs[7]'(by omega)
  let mask := z7.sshiftRight 31
  have hmaskEq := bv32_srai31_eq z7
  have hmaskOr : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    dsimp [mask]
    rw [hmaskEq]
    split <;> simp
  obtain ⟨hexSign, hldSign, hfrSign, _, _⟩ := bioExecPCs_of_slBlock 1 0x08fe frzSignOps
    ⟨0x08fe#32, ⟨x1, x2, u3, u4, u5, u6, u7, u8, u9, dst, u11, u12, z7, u14, u15⟩, gm, x1, false,
      none⟩ sh2 frzSignOps_dec hld2 rfl rfl rfl ⟨trivial, trivial⟩
  sl_dsimp [frzSignOps] at hexSign hldSign hfrSign
  simp only [i64_31_nat] at hexSign hldSign hfrSign
  rw [show ((0x08fe#32 : BitVec 32) + 4#32) = 0x0902#32 from rfl] at hexSign
  have hexJal :=
    hexSign.trans (bioExecPCs_jal0 0x0902 .x1 14 2 0x0904#32 0x0910#32 hldSign rfl rfl rfl)
  dsimp only [setSReg, BioRegs.set] at hexJal
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hfo3, hf23, hnt3, hnp3, hpc3, hra3, hsp3, ha03, ha33, hgm3,
    hem3, hag3, hrw3⟩ :=
    fe_freeze_cmov_spec
      (c := ⟨0x0910#32, ⟨0x0904#32, x2, u3, u4, u5, u6, u7, mask, u9, dst, u11, u12, z7, u14, u15⟩,
        gm, x1, false, none⟩) (sh := sh2) (dst := dst) (mask := mask) (ys := zs) (rest := [])
      hldSign rfl rfl rfl rfl rfl hmaskOr hlo hhi hal hlenZ (by simpa [v4_get2] using hf22)
  -- Epilogue (0x0904, 4 insns + ret at 0x090e)
  rcases c3 with ⟨pc3, ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩, gm3, em3,
    tr3, pw3⟩
  rcases sh3 with ⟨fs3, gp3, ev3, fe3, ⟨im30, im31, im32, im33⟩, emem3, flt3, irq3⟩
  dsimp only at hnt3 hnp3 hpc3 hra3 hsp3 ha03 ha33 hgm3 hem3
  have hpc3' : pc3 = 0x0904#32 := by
    rw [hpc3]
    rfl
  subst tr3 pw3 pc3 v1 v2 v10 v13 gm3 em3
  have hd32m4 : dst + 32#32 + 0xfffffffc#32 = dst + 28#32 := by grind
  let sel7 := if mask =
    0#32 then (readWords (sh2.imems.get 0) dst 8)[7]'(by simp [readWords_length])
    else zs[7]'(by omega)
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ := bioExecPCs_of_slBlock 4 0x0904 frzEpiOps
    ⟨0x0904#32, ⟨0x0904#32, x2, v3, v4, v5, v6, v7, v8, v9, dst + 32#32, v11, v12, sel7, v14,
      v15⟩, gm, x1, false, none⟩
    ⟨fs3, gp3, ev3, fe3, ⟨im30, im31, im32, im33⟩, emem3, flt3, irq3⟩
    frzEpiOps_dec hld3 rfl rfl rfl (by
      sl_dsimp [frzEpiOps]
      rw [i64_m4_w32, hd32m4]
      exact ⟨trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial, trivial⟩)
  sl_dsimp [frzEpiOps] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_1_nat, i64_m4_w32, hd32m4,
    BitVec.zero_add] at hexEpi hldEpi hfrEpi
  rw [show ((0x0904#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32) = 0x090e#32 from rfl] at hexEpi
  have hpcAll := (((((hex0.trans hex1).trans hexMid).trans hex2).trans hexJal).trans hex3).trans
    (hexEpi.trans (bioExecPCs_ret0 0x090e hldEpi rfl rfl rfl))
  rw [show (((((([0x08c0#32, 0x08c2#32, 0x08c4#32, 0x08c8#32, 0x08ca#32, 0x08cc#32, 0x08ce#32,
    0x08d0#32, 0x08d4#32, 0x08d6#32] ++ frzP1LoopPCs 8) ++ [0x08e8#32, 0x08ea#32, 0x08ec#32]) ++
    frzP2LoopPCs 8) ++ ([0x08fe#32] ++ [0x0902#32])) ++ feFreezeCmovPCs) ++
    ([0x0904#32, 0x0906#32, 0x0908#32, 0x090c#32] ++ [0x090e#32])) = feFreezePCs from rfl] at hpcAll
  let imFinal := im30.writeWord ((dst + 28#32).extractLsb' 2 10) ((sel7 <<< 1).ushiftRight 1)
  have hagEpi : imemAgreeOutside im30 imFinal (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) :=
    imemAgree_wr _
  have him20 : sh2.imems.get 0 = imP1 := by
    rw [him2]
    rfl
  refine ⟨_, _, hpcAll, hldEpi,
    ((((hfr0.trans hfr1.2).trans hfrMid).trans hfr2).trans (hfrSign.trans hfr3)).trans hfrEpi,
    fun fid h => (hfo3 fid h).trans (hfo2 fid h), hf23,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (hagP0.widen.trans hag1).trans
      ((by simpa [him20, v4_get0] using hag3 : imemAgreeOutside imP1 im30 _ _).trans
        hagEpi.widen), ?_⟩
  change limbs32Val (readWords imFinal dst 8) = limbs32Val (readWords im0 dst 8) % p25519
  have hlo7 : readWords imFinal dst 7 = readWords im30 dst 7 :=
    readWords_eq_of_agreeOutside hagEpi (by omega) hal (Or.inl (by omega))
  have hrw3' : readWords im30 dst 8 = if mask = 0#32 then readWords imP1 dst 8 else zs := by
    simpa [him20, v4_get0] using hrw3
  have hsel7Eq : sel7 = (readWords im30 dst 8)[7]'(by simp [readWords_length]) := by
    dsimp only [sel7]
    rw [him20]
    simp only [hrw3']
    split <;> rfl
  have hvalF : limbs32Val (readWords imFinal dst 8) + 2 ^ 255 * (sel7.toNat / 2 ^ 31) =
      limbs32Val (readWords im30 dst 8) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, readWords_append imFinal dst 7 1 (by omega),
      readWords_append im30 dst 7 1 (by omega), hlo7,
      show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
      limbs32Val_append, limbs32Val_append, readWords_length]
    dsimp only [imFinal, readWords, limbs32Val]
    rw [WordMem.readWord_writeWord_same,
      show im30.readWord ((dst + 28#32).extractLsb' 2 10) = sel7 by
        rw [hsel7Eq, readWords_getElem im30 dst 8 7 (by decide) (by omega)],
      bv32_strip_top_toNat]
    have := sel7.isLt
    omega
  have hz7Val := limbs32Val_8_eq zs hlenZ
  have hz7lt : limbs32Val (zs.take 7) < 2 ^ 224 := by
    have := limbs32Val_lt_pow (zs.take 7)
    rw [List.length_take, hlenZ] at this
    exact this
  have hY8 := limbs32Val_8_eq (readWords imP1 dst 8) (readWords_length _ _ _)
  have hY7lt : limbs32Val ((readWords imP1 dst 8).take 7) < 2 ^ 224 := by
    have := limbs32Val_lt_pow ((readWords imP1 dst 8).take 7)
    rw [List.length_take, readWords_length] at this
    exact this
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  have hXmod : limbs32Val (readWords im0 dst 8) % p25519 =
      limbs32Val (readWords imP1 dst 8) % p25519 := by
    have h1 := hYval.1
    have := w7.isLt
    by_cases hb : w7.toNat / 2 ^ 31 = 0
    · rw [hb] at h1
      simp at h1
      rw [h1]
    · rw [show w7.toNat / 2 ^ 31 = 1 by omega] at h1
      rw [show limbs32Val (readWords im0 dst 8) = limbs32Val (readWords imP1 dst 8) + p25519 by
        omega, Nat.add_mod_right]
  rw [hXmod]
  have hYlt := hYval.2
  by_cases hltZ : z7.toNat < 2 ^ 31
  · have hm0 : mask = 0#32 := by simp [mask, hmaskEq, hltZ]
    have hsel7_lt : sel7.toNat < 2 ^ 31 := by
      rw [show sel7 = (readWords imP1 dst 8)[7]'(by simp [readWords_length]) by
        dsimp only [sel7]; simp [him20, hm0]]
      dsimp only [z7] at hltZ
      omega
    simp only [hm0, ↓reduceIte] at hrw3'
    rw [hrw3', Nat.div_eq_of_lt hsel7_lt, Nat.mul_zero, Nat.add_zero] at hvalF
    dsimp only [z7] at hltZ
    rw [hvalF, Nat.mod_eq_of_lt (by omega)]
  · have hm1 : mask = 0xffffffff#32 := by simp [mask, hmaskEq, hltZ]
    have hmNe : mask ≠ 0#32 := by
      rw [hm1]
      decide
    have hsel7EqZ : sel7 = z7 := by
      dsimp only [sel7]
      simp [hmNe]
      rfl
    have := z7.isLt
    simp only [hmNe, ↓reduceIte] at hrw3'
    rw [hrw3', show sel7.toNat / 2 ^ 31 = 1 by rw [hsel7EqZ]; omega, Nat.mul_one] at hvalF
    dsimp only [z7] at hltZ
    rw [show limbs32Val (readWords imFinal dst 8) = limbs32Val (readWords imP1 dst 8) - p25519 by
      omega]
    conv =>
      rhs
      rw [show limbs32Val (readWords imP1 dst 8) =
        (limbs32Val (readWords imP1 dst 8) - p25519) + p25519 by omega, Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt (by omega)).symm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
