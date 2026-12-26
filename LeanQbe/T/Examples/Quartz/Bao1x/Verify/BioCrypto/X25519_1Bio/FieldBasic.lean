/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Basic Field & Memory Subroutines for 1-BIO X25519 (`X25519_1Bio.FieldBasic`)

Kernel-verified machine-code specifications over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for the linked RV32IMC+Zmmul+BIO subroutines of `x25519_tput_1core_sg`:

- `zero_w` (`0x08b4`), `copy_w` (`0x018e`), `init_p` (`0x089e`), `push8_x18` (`0x0dae`)
- `fe_cswap_xz` (`0x0006`)
- `fe_addsub` (`0x00e4`)
- `fe_e_t2` (`0x003c`)
- `fe_freeze_cmov` (`0x0910`) and `fe_freeze` (`0x08c0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec, Memory & Concrete-Block Helpers -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_add_stack {a : BitVec 32} {k : Nat}
    (h1 : 0x0F10 ≤ a.toNat) (h2 : a.toNat + k < 0x1000) (h4 : a.toNat % 4 = 0) (hk4 : k % 4 = 0) :
    isStackAddr (a + BitVec.ofNat 32 k) := by
  have ht := addr_add_toNat (a := a) (k := k) (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem addr_add_local {a : BitVec 32} {k : Nat}
    (h2 : a.toNat + k < 0x1000) (h4 : a.toNat % 4 = 0) (hk4 : k % 4 = 0) :
    isLocalWordAddr (a + BitVec.ofNat 32 k) := by
  have ht := addr_add_toNat (a := a) (k := k) (by omega)
  exact ⟨by omega, by omega⟩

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

private theorem fifo_push_list_writable {f : BioFifo} (h : f.entries.length < bioFifoDepth) :
    f.writable = true := by
  simp [BioFifo.writable, h]

private theorem fifo_push_entries (f : BioFifo) (w : BitVec 32)
    (h : f.entries.length < bioFifoDepth) :
    (f.push w).entries = f.entries ++ [w] := by
  simp [BioFifo.push, BioFifo.writable, h]

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
private theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_m19_w32 : (-19 : Int64).toBitVec.setWidth 32 = 0xffffffed#32 := rfl
private theorem i64_6_w32 : (6 : Int64).toBitVec.setWidth 32 = 6#32 := rfl
private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl
private theorem v4_get2 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 2 = c := rfl
private theorem v4_set2 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 2 v = Vec4.mk a b v d :=
  rfl

/-! ### Private Decoded Straight-Line Block Tables (Kernel-Checked by `decide`) -/

private noncomputable def zeroWBodyOps : List (Nat × MiniOp × Nat) :=
  [(2228, .sw .x0 .x10 0, 4), (2232, .imm .addi .x10 .x10 4, 2),
   (2234, .imm .addi .x11 .x11 (-1), 2)]
private theorem zeroWBodyOps_dec : decodeSLBlock 0x08b4 3 = some zeroWBodyOps := by decide

private noncomputable def copyWBodyOps : List (Nat × MiniOp × Nat) :=
  [(398, .lw .x14 .x10 0, 2), (400, .sw .x14 .x11 0, 2),
   (402, .imm .addi .x10 .x10 4, 2), (404, .imm .addi .x11 .x11 4, 2),
   (406, .imm .addi .x12 .x12 (-1), 2)]
private theorem copyWBodyOps_dec : decodeSLBlock 0x018e 5 = some copyWBodyOps := by decide

private noncomputable def initPProlOps : List (Nat × MiniOp × Nat) :=
  [(2206, .imm .addi .x13 .x0 (-19), 2), (2208, .sw .x13 .x10 0, 2),
   (2210, .imm .addi .x13 .x0 (-1), 2), (2212, .imm .addi .x9 .x0 6, 2)]
private theorem initPProlOps_dec : decodeSLBlock 0x089e 4 = some initPProlOps := by decide

private noncomputable def initPLoopOps : List (Nat × MiniOp × Nat) :=
  [(2214, .imm .addi .x10 .x10 4, 2), (2216, .sw .x13 .x10 0, 2),
   (2218, .imm .addi .x9 .x9 (-1), 2)]
private theorem initPLoopOps_dec : decodeSLBlock 0x08a6 3 = some initPLoopOps := by decide

private noncomputable def initPEpiOps : List (Nat × MiniOp × Nat) :=
  [(2222, .imm .srli .x13 .x13 1, 2), (2224, .sw .x13 .x10 4, 2)]
private theorem initPEpiOps_dec : decodeSLBlock 0x08ae 2 = some initPEpiOps := by decide

private noncomputable def push8ProlOps : List (Nat × MiniOp × Nat) :=
  [(3502, .imm .addi .x9 .x0 8, 2)]
private theorem push8ProlOps_dec : decodeSLBlock 0x0dae 1 = some push8ProlOps := by decide

private noncomputable def push8LoopOps : List (Nat × MiniOp × Nat) :=
  [(3504, .lw .x14 .x10 0, 2), (3506, .fifoPush 2 .x14, 2),
   (3508, .imm .addi .x10 .x10 4, 2), (3510, .imm .addi .x9 .x9 (-1), 2)]
private theorem push8LoopOps_dec : decodeSLBlock 0x0db0 4 = some push8LoopOps := by decide

private noncomputable def cswapProlOps : List (Nat × MiniOp × Nat) :=
  [(6, .bin .sub .x8 .x0 .x12, 4), (10, .imm .addi .x12 .x0 8, 2)]
private theorem cswapProlOps_dec : decodeSLBlock 0x0006 2 = some cswapProlOps := by decide

private noncomputable def cswapW0Ops : List (Nat × MiniOp × Nat) :=
  [(12, .lw .x13 .x10 0, 2), (14, .lw .x14 .x11 0, 2),
   (16, .bin .xor .x15 .x13 .x14, 4), (20, .bin .and .x15 .x15 .x8, 2),
   (22, .bin .xor .x13 .x13 .x15, 2), (24, .bin .xor .x14 .x14 .x15, 2),
   (26, .sw .x13 .x10 0, 2), (28, .sw .x14 .x11 0, 4)]
private theorem cswapW0Ops_dec : decodeSLBlock 0x000c 8 = some cswapW0Ops := by decide

private noncomputable def cswapW1Ops : List (Nat × MiniOp × Nat) :=
  [(32, .lw .x13 .x10 4, 2), (34, .lw .x14 .x11 4, 2),
   (36, .bin .xor .x15 .x13 .x14, 4), (40, .bin .and .x15 .x15 .x8, 2),
   (42, .bin .xor .x13 .x13 .x15, 2), (44, .bin .xor .x14 .x14 .x15, 2),
   (46, .sw .x13 .x10 4, 2), (48, .sw .x14 .x11 4, 2)]
private theorem cswapW1Ops_dec : decodeSLBlock 0x0020 8 = some cswapW1Ops := by decide

private noncomputable def cswapIncOps : List (Nat × MiniOp × Nat) :=
  [(50, .imm .addi .x10 .x10 8, 2), (52, .imm .addi .x11 .x11 8, 2),
   (54, .imm .addi .x12 .x12 (-1), 2)]
private theorem cswapIncOps_dec : decodeSLBlock 0x0032 3 = some cswapIncOps := by decide

@[expose] public section

/-! ## 1. `zero_w` (`0x08b4`) -/

/-- Exact fixed PC trace of `zero_w` (`0x08b4`) zeroing `n` words (`n > 0`). -/
def zeroWLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x08b4#32, 0x08b8#32, 0x08ba#32, 0x08bc#32] ++ zeroWLoopPCs k

def zeroWPCs (n : Nat) : List (BitVec 32) :=
  zeroWLoopPCs n ++ [0x08be#32]

theorem zero_w_spec {c : BioCoreState} {sh : BioSharedState} {dst : BitVec 32} {n : Nat}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x08b4#32) (ha0 : c.regs.X10 = dst) (ha1 : c.regs.X11 = BitVec.ofNat 32 n)
    (hn : 0 < n) (hlo : 0x0F10 ≤ dst.toNat) (hhi : dst.toNat + 4 * n ≤ 0x1000)
    (hal : dst.toNat % 4 = 0) :
    ∃ c' sh',
      BioExecPCs (zeroWPCs n) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + n) ∧
      readWords (sh'.imems.get 0) dst n = List.replicate n 0#32 := by
  suffices hloop : ∀ (k : Nat) (d : BitVec 32) (ck : BioCoreState) (shk : BioSharedState),
      0 < k → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x08b4#32 → ck.regs.X10 = d → ck.regs.X11 = BitVec.ofNat 32 k →
      0x0F10 ≤ d.toNat → d.toNat + 4 * k ≤ 0x1000 → d.toNat % 4 = 0 →
      ∃ c1 sh1,
        BioExecPCs (zeroWLoopPCs k) ck shk c1 sh1 ∧
        x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x08be#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (d.toNat / 4) (d.toNat / 4 + k) ∧
        readWords (sh1.imems.get 0) d k = List.replicate k 0#32 by
    obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1, hag1, hrw1⟩ :=
      hloop n dst c sh hn hload hnt hnp hpc ha0 ha1 hlo hhi hal
    have hret := bioExecPCs_ret_at 0x08be (by decide) hld1 hnt1 hnp1 hpc1
    refine ⟨_, sh1, hex1.trans hret, hld1, hfr1, hnt1, hnp1, by dsimp only; rw [hra1],
      hra1, hsp1, hgm1, hem1, hag1, hrw1⟩
  intro k
  induction k with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro d ck shk _ hldk hntk hnpk hpck ha0k ha1k hlok hhik halk
    rcases ck with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
      tr, pw⟩
    rcases shk with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    dsimp only at hntk hnpk hpck ha0k ha1k
    subst tr; subst pw; subst pc0; subst x10; subst x11
    let cCur : BioCoreState := ⟨0x08b4#32,
      ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, d, BitVec.ofNat 32 (m + 1), x12, x13, x14, x15⟩, gm, em,
        false, none⟩
    let shCur : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    have hpre : SLBlockPre zeroWBodyOps cCur shCur := by
      dsimp only [cCur, shCur, zeroWBodyOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
        evalImmOp, BioRegs.get, BioRegs.set]
      rw [i64_0_w32, BitVec.add_zero]
      exact ⟨⟨hlok, by omega, halk⟩, trivial, trivial, trivial⟩
    obtain ⟨hex1, hld1, hfr1, hnt1, hnp1⟩ :=
      bioExecPCs_of_slBlock 3 0x08b4 zeroWBodyOps cCur shCur zeroWBodyOps_dec hldk rfl rfl rfl hpre
    dsimp only [cCur, shCur, zeroWBodyOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get, List.map] at hex1 hld1 hfr1
    simp only [v4_get0, v4_set0, i64_0_w32, BitVec.add_zero, i64_4_w32,
      i64_m1_w32] at hex1 hld1 hfr1
    have hpc1 : ((0x08b4#32 : BitVec 32) + 4#32 + 2#32 + 2#32) = 0x08bc#32 := rfl
    have ha1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
      bv32_sub_one_eq_ofNat (by omega) (by omega)
    rw [hpc1, ha1'] at hex1
    have hidx : (d.extractLsb' 2 10).toNat = d.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hag1 : imemAgreeOutside im0 (im0.writeWord (d.extractLsb' 2 10) 0#32)
        (d.toNat / 4) (d.toNat / 4 + (m + 1)) :=
      imemAgreeOutside_writeWord (by omega) (by omega) 0#32
    have hex12 := hex1.trans (bioExecPCs_branch_tgt 0x08bc 1 .x11 .x0 (-8) 2 0x08b4#32 0x08be#32
      (by decide) (by decide) (by decide) hld1 rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hex12
    cases m with
    | zero =>
      have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
      simp only [htk, Bool.false_eq_true, ↓reduceIte] at hex12
      exact ⟨_, _, hex12, hld1, ⟨rfl, hfr1⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag1,
        by simp [readWords, v4_get0, WordMem.readWord_writeWord_same]⟩
    | succ m' =>
      have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne_zero (by omega) (by omega)
      simp only [htk, ↓reduceIte] at hex12
      have hd4 : (d + 4#32).toNat = d.toNat + 4 := addr_add_toNat (by omega)
      let c2 : BioCoreState := ⟨0x08b4#32,
        ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, d + 4#32, BitVec.ofNat 32 (m' + 1), x12, x13, x14,
          x15⟩, gm, em, false, none⟩
      let sh2 : BioSharedState := ⟨fs, gp, ev, fe,
        ⟨im0.writeWord (d.extractLsb' 2 10) 0#32, im1, im2, im3⟩, emem, flt, irq⟩
      obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3, hag3, hrw3⟩ :=
        ih (d + 4#32) c2 sh2 (by omega) hld1 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
      have hag3' : imemAgreeOutside (im0.writeWord (d.extractLsb' 2 10) 0#32) (sh3.imems.get 0)
          (d.toNat / 4 + 1) (d.toNat / 4 + (m' + 2)) := by
        simpa only [sh2, v4_get0, hd4, show (d.toNat + 4) / 4 = d.toNat / 4 + 1 by omega,
          show d.toNat / 4 + 1 + (m' + 1) = d.toNat / 4 + (m' + 2) by omega] using hag3
      refine ⟨c3, sh3, hex12.trans hex3, hld3,
        BioFullFrame.trans (⟨rfl, hfr1⟩ : BioFullFrame shCur sh2) hfr3,
        hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3,
        hag1.trans (hag3'.mono (by omega) (by omega)), ?_⟩
      rw [readWords, List.replicate_succ]
      rw [hag3' (d.extractLsb' 2 10) (Or.inl (by omega)), WordMem.readWord_writeWord_same, hrw3]

/-! ## 2. `copy_w` (`0x018e`) -/

def copyWLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x018e#32, 0x0190#32, 0x0192#32, 0x0194#32, 0x0196#32, 0x0198#32] ++ copyWLoopPCs k

def copyWPCs (n : Nat) : List (BitVec 32) :=
  copyWLoopPCs n ++ [0x019a#32]

theorem copy_w_spec {c : BioCoreState} {sh : BioSharedState} {src dst : BitVec 32} {n : Nat}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x018e#32)
    (ha0 : c.regs.X10 = src) (ha1 : c.regs.X11 = dst) (ha2 : c.regs.X12 = BitVec.ofNat 32 n)
    (hn : 0 < n)
    (hsHi : src.toNat + 4 * n ≤ 0x1000) (hsAl : src.toNat % 4 = 0)
    (hdLo : 0x0F10 ≤ dst.toNat) (hdHi : dst.toNat + 4 * n ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hdisj : src.toNat + 4 * n ≤ dst.toNat ∨ dst.toNat + 4 * n ≤ src.toNat) :
    ∃ c' sh',
      BioExecPCs (copyWPCs n) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + n) ∧
      readWords (sh'.imems.get 0) dst n = readWords (sh.imems.get 0) src n := by
  suffices hloop : ∀ (k : Nat) (s d : BitVec 32) (ck : BioCoreState) (shk : BioSharedState),
      0 < k → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x018e#32 → ck.regs.X10 = s → ck.regs.X11 = d → ck.regs.X12 = BitVec.ofNat 32 k →
      s.toNat + 4 * k ≤ 0x1000 → s.toNat % 4 = 0 →
      0x0F10 ≤ d.toNat → d.toNat + 4 * k ≤ 0x1000 → d.toNat % 4 = 0 →
      (s.toNat + 4 * k ≤ d.toNat ∨ d.toNat + 4 * k ≤ s.toNat) →
      ∃ c1 sh1,
        BioExecPCs (copyWLoopPCs k) ck shk c1 sh1 ∧
        x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x019a#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (d.toNat / 4) (d.toNat / 4 + k) ∧
        readWords (sh1.imems.get 0) d k = readWords (shk.imems.get 0) s k by
    obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1, hag1, hrw1⟩ :=
      hloop n src dst c sh hn hload hnt hnp hpc ha0 ha1 ha2 hsHi hsAl hdLo hdHi hdAl hdisj
    have hret := bioExecPCs_ret_at 0x019a (by decide) hld1 hnt1 hnp1 hpc1
    refine ⟨_, sh1, hex1.trans hret, hld1, hfr1, hnt1, hnp1, by dsimp only; rw [hra1],
      hra1, hsp1, hgm1, hem1, hag1, hrw1⟩
  intro k
  induction k with
  | zero => intro _ _ _ _ h0; omega
  | succ m ih =>
    intro s d ck shk _ hldk hntk hnpk hpck ha0k ha1k ha2k hsHik hsAlk hdLok hdHik hdAlk hdj
    rcases ck with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
      tr, pw⟩
    rcases shk with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    dsimp only at hntk hnpk hpck ha0k ha1k ha2k
    subst tr; subst pw; subst pc0; subst x10; subst x11; subst x12
    let cCur : BioCoreState := ⟨0x018e#32,
      ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, s, d, BitVec.ofNat 32 (m + 1), x13, x14, x15⟩, gm, em,
        false, none⟩
    let shCur : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    have hpre : SLBlockPre copyWBodyOps cCur shCur := by
      dsimp only [cCur, shCur, copyWBodyOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
        evalImmOp, BioRegs.get, BioRegs.set]
      rw [i64_0_w32, BitVec.add_zero, BitVec.add_zero]
      exact ⟨⟨by omega, hsAlk⟩, ⟨hdLok, by omega, hdAlk⟩, trivial, trivial, trivial, trivial⟩
    obtain ⟨hex1, hld1, hfr1, hnt1, hnp1⟩ :=
      bioExecPCs_of_slBlock 5 0x018e copyWBodyOps cCur shCur copyWBodyOps_dec hldk rfl rfl rfl hpre
    dsimp only [cCur, shCur, copyWBodyOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get, List.map] at hex1 hld1 hfr1
    simp only [v4_get0, v4_set0, i64_0_w32, BitVec.add_zero, i64_4_w32,
      i64_m1_w32] at hex1 hld1 hfr1
    have hpc1 : ((0x018e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0198#32 := rfl
    have ha2' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
      bv32_sub_one_eq_ofNat (by omega) (by omega)
    rw [hpc1, ha2'] at hex1
    have hdIdx : (d.extractLsb' 2 10).toNat = d.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hag1 : imemAgreeOutside im0
      (im0.writeWord (d.extractLsb' 2 10) (im0.readWord (s.extractLsb' 2 10)))
        (d.toNat / 4) (d.toNat / 4 + (m + 1)) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    have hex12 := hex1.trans (bioExecPCs_branch_tgt 0x0198 1 .x12 .x0 (-10) 2 0x018e#32 0x019a#32
      (by decide) (by decide) (by decide) hld1 rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hex12
    cases m with
    | zero =>
      have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
      simp only [htk, Bool.false_eq_true, ↓reduceIte] at hex12
      exact ⟨_, _, hex12, hld1, ⟨rfl, hfr1⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag1,
        by simp [readWords, v4_get0, WordMem.readWord_writeWord_same]⟩
    | succ m' =>
      have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne_zero (by omega) (by omega)
      simp only [htk, ↓reduceIte] at hex12
      have hs4 : (s + 4#32).toNat = s.toNat + 4 := addr_add_toNat (by omega)
      have hd4 : (d + 4#32).toNat = d.toNat + 4 := addr_add_toNat (by omega)
      let c2 : BioCoreState := ⟨0x018e#32,
        ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, s + 4#32, d + 4#32, BitVec.ofNat 32 (m' + 1), x13,
          im0.readWord (s.extractLsb' 2 10), x15⟩, gm, em, false, none⟩
      let sh2 : BioSharedState := ⟨fs, gp, ev, fe,
        ⟨im0.writeWord (d.extractLsb' 2 10) (im0.readWord (s.extractLsb' 2 10)), im1, im2, im3⟩,
          emem, flt, irq⟩
      obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3, hag3, hrw3⟩ :=
        ih (s + 4#32) (d + 4#32) c2 sh2 (by omega) hld1 rfl rfl rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hag3' : imemAgreeOutside
        (im0.writeWord (d.extractLsb' 2 10) (im0.readWord (s.extractLsb' 2 10)))
          (sh3.imems.get 0) (d.toNat / 4 + 1) (d.toNat / 4 + (m' + 2)) := by
        simpa only [sh2, v4_get0, hd4, show (d.toNat + 4) / 4 = d.toNat / 4 + 1 by omega,
          show d.toNat / 4 + 1 + (m' + 1) = d.toNat / 4 + (m' + 2) by omega] using hag3
      have hsrcEq : readWords
        (im0.writeWord (d.extractLsb' 2 10) (im0.readWord (s.extractLsb' 2 10)))
          (s + 4#32) (m' + 1) = readWords im0 (s + 4#32) (m' + 1) := by
        have hag1' : imemAgreeOutside im0
          (im0.writeWord (d.extractLsb' 2 10) (im0.readWord (s.extractLsb' 2 10)))
            (d.toNat / 4) (d.toNat / 4 + 1) := imemAgreeOutside_writeWord (by omega) (by omega) _
        exact readWords_eq_of_agreeOutside hag1' (by omega) (by omega) (by omega)
      refine ⟨c3, sh3, hex12.trans hex3, hld3,
        BioFullFrame.trans (⟨rfl, hfr1⟩ : BioFullFrame shCur sh2) hfr3,
        hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3,
        hag1.trans (hag3'.mono (by omega) (by omega)), ?_⟩
      change (sh3.imems.get 0).readWord (d.extractLsb' 2 10) ::
        readWords (sh3.imems.get 0) (d + 4#32) (m' + 1) =
        im0.readWord (s.extractLsb' 2 10) :: readWords im0 (s + 4#32) (m' + 1)
      rw [hag3' (d.extractLsb' 2 10) (Or.inl (by omega)), WordMem.readWord_writeWord_same, hrw3]
      exact congrArg (_ :: ·) hsrcEq

/-! ## 3. `init_p` (`0x089e`) -/

def initPLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x08a6#32, 0x08a8#32, 0x08aa#32, 0x08ac#32] ++ initPLoopPCs k

def initPPCs : List (BitVec 32) :=
  [0x089e#32, 0x08a0#32, 0x08a2#32, 0x08a4#32] ++ initPLoopPCs 6 ++ [0x08ae#32, 0x08b0#32,
    0x08b2#32]

theorem init_p_spec {c : BioCoreState} {sh : BioSharedState} {dst : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x089e#32) (ha0 : c.regs.X10 = dst)
    (hlo : 0x0F10 ≤ dst.toNat) (hhi : dst.toNat + 32 ≤ 0x1000) (hal : dst.toNat % 4 = 0) :
    ∃ c' sh',
      BioExecPCs initPPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + 8) ∧
      readWords (sh'.imems.get 0) dst 8 = p25519Words := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  rcases sh with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc ha0
  subst tr; subst pw; subst pc0; subst x10
  let cIn : BioCoreState := ⟨0x089e#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, dst, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre0 : SLBlockPre initPProlOps cIn shIn := by
    dsimp only [cIn, shIn, initPProlOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_0_w32, BitVec.add_zero]
    exact ⟨trivial, ⟨hlo, by omega, hal⟩, trivial, trivial, trivial⟩
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock 4 0x089e initPProlOps cIn shIn initPProlOps_dec hload rfl rfl rfl hpre0
  dsimp only [cIn, shIn, initPProlOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [v4_get0, v4_set0, i64_0_w32, i64_m19_w32, i64_m1_w32, i64_6_w32,
    BitVec.add_zero, BitVec.zero_add] at hex0 hld0 hfr0
  have hpc0 : ((0x089e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x08a6#32 := rfl
  rw [hpc0] at hex0
  have hloop : ∀ (k : Nat) (p : BitVec 32) (ck : BioCoreState) (shk : BioSharedState),
      0 < k → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x08a6#32 → ck.regs.X10 = p → ck.regs.X13 = 0xffffffff#32 →
      ck.regs.X9 = BitVec.ofNat 32 k →
      0x0F10 ≤ p.toNat → p.toNat + 4 * k + 4 ≤ 0x1000 → p.toNat % 4 = 0 →
      ∃ c1 sh1,
        BioExecPCs (initPLoopPCs k) ck shk c1 sh1 ∧
        x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x08ae#32 ∧ c1.regs.X10 = p + BitVec.ofNat 32 (4 * k) ∧
        c1.regs.X13 = 0xffffffff#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (p.toNat / 4 + 1) (p.toNat / 4 + 1 +
          k) ∧
        readWords (sh1.imems.get 0) (p + 4#32) k = List.replicate k 0xffffffff#32 := by
    intro k
    induction k with
    | zero => intro _ _ _ h0; omega
    | succ m ih =>
      intro p ck shk _ hldk hntk hnpk hpck ha0k ha3k hs1k hplok hphik hpalk
      rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
        em', tr', pw'⟩
      rcases shk with ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      dsimp only at hntk hnpk hpck ha0k ha3k hs1k
      subst tr'; subst pw'; subst pc'; subst y10; subst y13; subst y9
      have hp4 : (p + 4#32).toNat = p.toNat + 4 := addr_add_toNat (by omega)
      let cLIn : BioCoreState := ⟨0x08a6#32,
        ⟨y1, y2, y3, y4, y5, y6, y7, y8, BitVec.ofNat 32 (m + 1), p, y11, y12, 0xffffffff#32, y14,
          y15⟩, gm', em', false, none⟩
      let shLIn : BioSharedState := ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      have hpreL : SLBlockPre initPLoopOps cLIn shLIn := by
        dsimp only [cLIn, shLIn, initPLoopOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalImmOp, BioRegs.get, BioRegs.set]
        rw [i64_4_w32, i64_0_w32, BitVec.add_zero]
        exact ⟨trivial, ⟨by omega, by omega, by omega⟩, trivial, trivial⟩
      obtain ⟨hexL, hldL, hfrL, hntL, hnpL⟩ :=
        bioExecPCs_of_slBlock 3 0x08a6 initPLoopOps cLIn shLIn initPLoopOps_dec hldk rfl rfl rfl
          hpreL
      dsimp only [cLIn, shLIn, initPLoopOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
        BioRegs.set, BioRegs.get, List.map] at hexL hldL hfrL
      simp only [v4_get0, v4_set0, i64_4_w32, i64_0_w32, BitVec.add_zero,
        i64_m1_w32] at hexL hldL hfrL
      have hpcL : ((0x08a6#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x08ac#32 := rfl
      have hs1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
        bv32_sub_one_eq_ofNat (by omega) (by omega)
      rw [hpcL, hs1'] at hexL
      have hp4Idx : ((p + 4#32).extractLsb' 2 10).toNat = p.toNat / 4 + 1 := by
        rw [addr_wordIdx_toNat (by omega), hp4]; omega
      have hagL : imemAgreeOutside jm0 (jm0.writeWord ((p + 4#32).extractLsb' 2 10) 0xffffffff#32)
          (p.toNat / 4 + 1) (p.toNat / 4 + 1 + (m + 1)) :=
        imemAgreeOutside_writeWord (by omega) (by omega) _
      have hexL2 := hexL.trans (bioExecPCs_branch_tgt 0x08ac 1 .x9 .x0 (-6) 2 0x08a6#32 0x08ae#32
        (by decide) (by decide) (by decide) hldL rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
        simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexL2
        exact ⟨_, _, hexL2, hldL, ⟨rfl, hfrL⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagL,
          by simp [readWords, v4_get0, WordMem.readWord_writeWord_same]⟩
      | succ m' =>
        have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
          bv32_ofNat_bne_zero (by omega) (by omega)
        simp only [htk, ↓reduceIte] at hexL2
        let cL2 : BioCoreState := ⟨0x08a6#32,
          ⟨y1, y2, y3, y4, y5, y6, y7, y8, BitVec.ofNat 32 (m' + 1), p + 4#32, y11, y12,
            0xffffffff#32, y14, y15⟩, gm', em', false, none⟩
        let shL2 : BioSharedState := ⟨fs', gp', ev', fe',
          ⟨jm0.writeWord ((p + 4#32).extractLsb' 2 10) 0xffffffff#32, jm1, jm2, jm3⟩, emem', flt',
            irq'⟩
        obtain ⟨cR, shR, hexR, hldR, hfrR, hntR, hnpR, hpcR, ha0R, ha3R, hraR, hspR, hgmR, hemR,
          hagR, hrwR⟩ :=
          ih (p + 4#32) cL2 shL2 (by omega) hldL rfl rfl rfl rfl rfl rfl (by omega) (by omega)
            (by omega)
        have hagR' : imemAgreeOutside (jm0.writeWord ((p + 4#32).extractLsb' 2 10) 0xffffffff#32)
            (shR.imems.get 0) (p.toNat / 4 + 2) (p.toNat / 4 + 1 + (m' + 2)) := by
          simpa only [shL2, v4_get0, hp4, show (p.toNat + 4) / 4 + 1 = p.toNat / 4 + 2 by omega,
            show p.toNat / 4 + 2 + (m' + 1) = p.toNat / 4 + 1 + (m' + 2) by omega] using hagR
        have ha0Eq : p + 4#32 + BitVec.ofNat 32 (4 * (m' + 1)) =
          p + BitVec.ofNat 32 (4 * (m' + 2)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        refine ⟨cR, shR, hexL2.trans hexR, hldR,
          BioFullFrame.trans (⟨rfl, hfrL⟩ : BioFullFrame shLIn shL2) hfrR,
          hntR, hnpR, hpcR, ha0R.trans ha0Eq, ha3R, hraR, hspR, hgmR, hemR,
          hagL.trans (hagR'.mono (by omega) (by omega)), ?_⟩
        rw [readWords, List.replicate_succ]
        rw [hagR' ((p + 4#32).extractLsb' 2 10) (Or.inl (by omega)),
          WordMem.readWord_writeWord_same, hrwR]
  let c0Out : BioCoreState := ⟨0x08a6#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, 6#32, dst, x11, x12, 0xffffffff#32, x14, x15⟩, gm, em, false,
      none⟩
  let sh0Out : BioSharedState := ⟨fs, gp, ev, fe,
    ⟨im0.writeWord (dst.extractLsb' 2 10) 0xffffffed#32, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, ha01, ha31, hra1, hsp1, hgm1, hem1, hag1,
    hrw1⟩ :=
    hloop 6 dst c0Out sh0Out (by decide) hld0 rfl rfl rfl rfl rfl rfl hlo (by omega) hal
  rcases c1 with ⟨pc1, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gm1, em1,
    tr1, pw1⟩
  rcases sh1 with ⟨fs1, gp1, ev1, fe1, ⟨km0, km1, km2, km3⟩, emem1, flt1, irq1⟩
  dsimp only [c0Out] at hnt1 hnp1 hpc1 ha01 ha31 hra1 hsp1 hgm1 hem1
  subst tr1; subst pw1; subst pc1; subst z10; subst z13; subst z1; subst z2; subst gm1; subst em1
  have hdst28 : dst + BitVec.ofNat 32 (4 * 6) + 4#32 = dst + 28#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  let cEIn : BioCoreState := ⟨0x08ae#32,
    ⟨x1, x2, z3, z4, z5, z6, z7, z8, z9, dst + BitVec.ofNat 32 (4 * 6), z11, z12, 0xffffffff#32,
      z14, z15⟩, gm, em, false, none⟩
  let shEIn : BioSharedState := ⟨fs1, gp1, ev1, fe1, ⟨km0, km1, km2, km3⟩, emem1, flt1, irq1⟩
  have hpreE : SLBlockPre initPEpiOps cEIn shEIn := by
    dsimp only [cEIn, shEIn, initPEpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_4_w32, hdst28]
    exact ⟨trivial, addr_add_stack hlo (by omega) hal (by decide), trivial⟩
  obtain ⟨hexE, hldE, hfrE, hntE, hnpE⟩ :=
    bioExecPCs_of_slBlock 2 0x08ae initPEpiOps cEIn shEIn initPEpiOps_dec hld1 rfl rfl rfl hpreE
  dsimp only [cEIn, shEIn, initPEpiOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexE hldE hfrE
  simp only [v4_get0, v4_set0, i64_4_w32, hdst28] at hexE hldE hfrE
  have hpcE : ((0x08ae#32 : BitVec 32) + 2#32 + 2#32) = 0x08b2#32 := rfl
  have hsr1 : (0xffffffff#32 : BitVec 32).ushiftRight (1 : Int64).toBitVec.toNat = 0x7fffffff#32 :=
    rfl
  rw [hpcE] at hexE
  rw [hsr1] at hexE hldE hfrE
  have hpcAll :=
    ((hex0.trans hex1).trans hexE).trans (bioExecPCs_ret_at 0x08b2 (by decide) hldE rfl rfl rfl)
  rw [show ([0x089e#32, 0x08a0#32, 0x08a2#32, 0x08a4#32] ++ initPLoopPCs 6 ++ [0x08ae#32,
    0x08b0#32]) ++ [0x08b2#32] = initPPCs from rfl] at hpcAll
  have hd0Idx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := addr_wordIdx_toNat (by omega)
  have hd28To : (dst + 28#32).toNat = dst.toNat + 28 := addr_add_toNat (by omega)
  have hd28Idx : ((dst + 28#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), hd28To]; omega
  have hag0 : imemAgreeOutside im0 (im0.writeWord (dst.extractLsb' 2 10) 0xffffffed#32)
      (dst.toNat / 4) (dst.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  have hagE : imemAgreeOutside km0 (km0.writeWord ((dst + 28#32).extractLsb' 2 10) 0x7fffffff#32)
      (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  have hfrAll : BioFullFrame shIn ⟨fs1, gp1, ev1, fe1,
    ⟨km0.writeWord ((dst + 28#32).extractLsb' 2 10) 0x7fffffff#32, km1, km2, km3⟩, emem1, flt1,
      irq1⟩ :=
    BioFullFrame.trans (BioFullFrame.trans (⟨rfl, hfr0⟩ : BioFullFrame shIn sh0Out) hfr1) ⟨rfl,
      hfrE⟩
  exact ⟨_, _, hpcAll, hldE, hfrAll, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (hag0.trans (hag1.mono (by omega) (by omega))).trans (hagE.mono (by omega) (by omega)), by
    have hmidEq : readWords (km0.writeWord ((dst + 28#32).extractLsb' 2 10) 0x7fffffff#32) (dst +
      4#32) 6 =
        List.replicate 6 0xffffffff#32 := by
      have h4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
      rw [readWords_eq_of_agreeOutside hagE (by omega) (by omega) (Or.inl (by omega))]
      exact hrw1
    have h0Eq : (km0.writeWord ((dst +
      28#32).extractLsb' 2 10) 0x7fffffff#32).readWord (dst.extractLsb' 2 10) =
        0xffffffed#32 := by
      rw [hagE (dst.extractLsb' 2 10) (Or.inl (by omega))]
      have h1 : km0.readWord (dst.extractLsb' 2 10) =
          (im0.writeWord (dst.extractLsb' 2 10) 0xffffffed#32).readWord (dst.extractLsb' 2 10) :=
        hag1 (dst.extractLsb' 2 10) (Or.inl (by omega))
      rw [h1]
      exact WordMem.readWord_writeWord_same _ _ _
    have h7Eq : (km0.writeWord ((dst + 28#32).extractLsb' 2 10) 0x7fffffff#32).readWord ((dst +
      28#32).extractLsb' 2 10) =
        0x7fffffff#32 := WordMem.readWord_writeWord_same _ _ _
    have hsplit :=
      readWords_append (km0.writeWord ((dst +
        28#32).extractLsb' 2 10) 0x7fffffff#32) dst 7 1 (by omega)
    have hsplit2 :=
      readWords_append (km0.writeWord ((dst +
        28#32).extractLsb' 2 10) 0x7fffffff#32) dst 1 6 (by omega)
    change readWords (km0.writeWord ((dst + 28#32).extractLsb' 2 10) 0x7fffffff#32) dst 8 =
      p25519Words
    rw [show (8 : Nat) = 7 + 1 from rfl, hsplit, show (7 : Nat) = 1 + 6 from rfl, hsplit2]
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
      show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl, hmidEq]
    simp only [readWords, h0Eq, h7Eq]
    rfl⟩

/-! ## 4. `push8_x18` (`0x0dae`) -/

def push8LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x0db0#32, 0x0db2#32, 0x0db4#32, 0x0db6#32, 0x0db8#32] ++ push8LoopPCs k

def push8X18PCs : List (BitVec 32) :=
  [0x0dae#32] ++ push8LoopPCs 8 ++ [0x0dba#32]

theorem push8_x18_spec {c : BioCoreState} {sh : BioSharedState} {src : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0dae#32) (ha0 : c.regs.X10 = src)
    (hsHi : src.toNat + 32 ≤ 0x1000) (hsAl : src.toNat % 4 = 0)
    (hfRoom : (sh.fifos.get 2).entries.length + 8 ≤ bioFifoDepth) :
    ∃ c' sh',
      BioExecPCs push8X18PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.imems = sh.imems ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
      (sh'.fifos.get 2).entries = (sh.fifos.get 2).entries ++ readWords (sh.imems.get 0) src 8 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  dsimp only at hnt hnp hpc ha0
  subst tr; subst pw; subst pc0; subst x10
  let cIn : BioCoreState := ⟨0x0dae#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, src, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock 1 0x0dae push8ProlOps cIn sh push8ProlOps_dec hload rfl rfl rfl ⟨trivial,
      trivial⟩
  dsimp only [cIn, push8ProlOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [i64_8_w32, BitVec.zero_add] at hex0 hld0 hfr0
  have hpc0 : ((0x0dae#32 : BitVec 32) + 2#32) = 0x0db0#32 := rfl
  rw [hpc0] at hex0
  have hloop : ∀ (k : Nat) (s : BitVec 32) (ck : BioCoreState) (shk : BioSharedState),
      0 < k → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x0db0#32 → ck.regs.X10 = s → ck.regs.X9 = BitVec.ofNat 32 k →
      s.toNat + 4 * k ≤ 0x1000 → s.toNat % 4 = 0 →
      (shk.fifos.get 2).entries.length + k ≤ bioFifoDepth →
      ∃ c1 sh1,
        BioExecPCs (push8LoopPCs k) ck shk c1 sh1 ∧
        x25519Loaded sh1 ∧ BioNonFifoFrame shk sh1 ∧
        sh1.imems = shk.imems ∧
        (∀ fid : FifoId, fid ≠ 2 → sh1.fifos.get fid = shk.fifos.get fid) ∧
        (sh1.fifos.get 2).entries = (shk.fifos.get 2).entries ++ readWords (shk.imems.get 0) s k ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0dba#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask := by
    intro k
    induction k with
    | zero => intro _ _ _ h0; omega
    | succ m ih =>
      intro s ck shk _ hldk hntk hnpk hpck ha0k hs1k hsHik hsAlk hrm
      rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
        em', tr', pw'⟩
      rcases shk with ⟨⟨f0, f1, f2, f3⟩, gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      dsimp only at hntk hnpk hpck ha0k hs1k hrm
      rw [v4_get2] at hrm
      subst tr'; subst pw'; subst pc'; subst y10; subst y9
      let cLIn : BioCoreState := ⟨0x0db0#32,
        ⟨y1, y2, y3, y4, y5, y6, y7, y8, BitVec.ofNat 32 (m + 1), s, y11, y12, y13, y14, y15⟩, gm',
          em', false, none⟩
      let shLIn : BioSharedState := ⟨⟨f0, f1, f2, f3⟩, gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem',
        flt', irq'⟩
      have hpreL : SLBlockPre push8LoopOps cLIn shLIn := by
        dsimp only [cLIn, shLIn, push8LoopOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalImmOp, BioRegs.get, BioRegs.set]
        simp only [v4_get2, i64_0_w32, BitVec.add_zero]
        exact ⟨⟨by omega, hsAlk⟩, fifo_push_list_writable (by omega), trivial, trivial, trivial⟩
      obtain ⟨hexL, hldL, hfrL, hntL, hnpL⟩ :=
        bioExecPCs_of_slBlock 4 0x0db0 push8LoopOps cLIn shLIn push8LoopOps_dec hldk rfl rfl rfl
          hpreL
      dsimp only [cLIn, shLIn, push8LoopOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
        BioRegs.set, BioRegs.get, List.map] at hexL hldL hfrL
      simp only [v4_get0, v4_get2, v4_set2, i64_0_w32, BitVec.add_zero, i64_4_w32,
        i64_m1_w32] at hexL hldL hfrL
      have hpcL : ((0x0db0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x0db8#32 := rfl
      have hs1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
        bv32_sub_one_eq_ofNat (by omega) (by omega)
      rw [hpcL, hs1'] at hexL
      have hf2Push : (f2.push (jm0.readWord (s.extractLsb' 2 10))).entries =
          f2.entries ++ [jm0.readWord (s.extractLsb' 2 10)] :=
        fifo_push_entries f2 _ (by omega)
      have hfo : ∀ fid : FifoId, fid ≠ 2 →
          (Vec4.mk f0 f1 (f2.push (jm0.readWord (s.extractLsb' 2 10))) f3).get fid =
            (Vec4.mk f0 f1 f2 f3).get fid := fun fid hne => by
        match fid with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => rfl
        | ⟨2, _⟩ => exact absurd rfl hne
      have hexL2 := hexL.trans (bioExecPCs_branch_tgt 0x0db8 1 .x9 .x0 (-8) 2 0x0db0#32 0x0dba#32
        (by decide) (by decide) (by decide) hldL rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
        simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexL2
        exact ⟨_, _, hexL2, hldL, hfrL, rfl, hfo, by simp [readWords, v4_get0, v4_get2, hf2Push],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ m' =>
        have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
          bv32_ofNat_bne_zero (by omega) (by omega)
        simp only [htk, ↓reduceIte] at hexL2
        have hs4 : (s + 4#32).toNat = s.toNat + 4 := addr_add_toNat (by omega)
        have hrmL : (f2.push (jm0.readWord (s.extractLsb' 2 10))).entries.length + (m' + 1) ≤
          bioFifoDepth := by
          rw [hf2Push, List.length_append]; simp; omega
        let cL2 : BioCoreState := ⟨0x0db0#32,
          ⟨y1, y2, y3, y4, y5, y6, y7, y8, BitVec.ofNat 32 (m' + 1), s + 4#32, y11, y12, y13,
            jm0.readWord (s.extractLsb' 2 10), y15⟩, gm', em', false, none⟩
        let shL2 : BioSharedState := ⟨⟨f0, f1, f2.push (jm0.readWord (s.extractLsb' 2 10)), f3⟩,
          gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
        obtain ⟨cR, shR, hexR, hldR, hfrR, himR, hfoR, hf2R, hntR, hnpR, hpcR, hraR, hspR, hgmR,
          hemR⟩ :=
          ih (s + 4#32) cL2 shL2 (by omega) hldL rfl rfl rfl rfl rfl (by omega) (by omega) hrmL
        refine ⟨cR, shR, hexL2.trans hexR, hldR, hfrL.trans hfrR, himR,
          fun fid hne' => (hfoR fid hne').trans (hfo fid hne'), ?_, hntR, hnpR, hpcR,
          hraR, hspR, hgmR, hemR⟩
        rw [hf2R, show (shL2.fifos.get 2).entries = f2.entries ++
          [jm0.readWord (s.extractLsb' 2 10)] from hf2Push,
          List.append_assoc]; rfl
  let c0Out : BioCoreState := ⟨0x0db0#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, 8#32, src, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨c1, sh1, hex1, hld1, hfr1, him1, hfo1, hf21, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1⟩ :=
    hloop 8 src c0Out sh (by decide) hld0 rfl rfl rfl rfl rfl hsHi hsAl hfRoom
  have hpcAll := (hex0.trans hex1).trans (bioExecPCs_ret_at 0x0dba (by decide) hld1 hnt1 hnp1 hpc1)
  rw [show ([0x0dae#32] ++ push8LoopPCs 8) ++ [0x0dba#32] = push8X18PCs from rfl] at hpcAll
  exact ⟨_, sh1, hpcAll, hld1, hfr0.trans hfr1, him1, hfo1, hf21, hnt1, hnp1,
    by dsimp only; rw [hra1], hra1, hsp1, hgm1, hem1⟩

/-! ## 5. `fe_cswap_xz` (`0x0006`) -/

def feCswapLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 =>
    [0x000c#32, 0x000e#32, 0x0010#32, 0x0014#32, 0x0016#32, 0x0018#32, 0x001a#32, 0x001c#32,
     0x0020#32, 0x0022#32, 0x0024#32, 0x0028#32, 0x002a#32, 0x002c#32, 0x002e#32, 0x0030#32,
     0x0032#32, 0x0034#32, 0x0036#32, 0x0038#32] ++ feCswapLoopPCs k

def feCswapPCs : List (BitVec 32) :=
  [0x0006#32, 0x000a#32] ++ feCswapLoopPCs 8 ++ [0x003a#32]

private theorem xor_mask_swap (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    (a ^^^ ((a ^^^ b) &&& m)) = (if m = 0#32 then a else b) ∧
    (b ^^^ ((a ^^^ b) &&& m)) = (if m = 0#32 then b else a) := by
  rcases hm with rfl | rfl <;> grind

theorem fe_cswap_xz_spec {c : BioCoreState} {sh : BioSharedState} {p q swap : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0006#32) (ha0 : c.regs.X10 = p) (ha1 : c.regs.X11 = q) (ha2 : c.regs.X12 = swap)
    (hsw : swap = 0#32 ∨ swap = 1#32)
    (hpLo : 0x0F10 ≤ p.toNat) (hpHi : p.toNat + 64 ≤ 0x1000) (hpAl : p.toNat % 4 = 0)
    (hqLo : 0x0F10 ≤ q.toNat) (hqHi : q.toNat + 64 ≤ 0x1000) (hqAl : q.toNat % 4 = 0)
    (hdisj : p.toNat + 64 ≤ q.toNat ∨ q.toNat + 64 ≤ p.toNat) :
    ∃ c' sh',
      BioExecPCs feCswapPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      (∀ idx : BitVec 10,
        (idx.toNat < p.toNat / 4 ∨ p.toNat / 4 + 16 ≤ idx.toNat) →
        (idx.toNat < q.toNat / 4 ∨ q.toNat / 4 + 16 ≤ idx.toNat) →
        (sh'.imems.get 0).readWord idx = (sh.imems.get 0).readWord idx) ∧
      readWords (sh'.imems.get 0) p 16 =
        (if swap = 0#32 then readWords (sh.imems.get 0) p 16 else readWords (sh.imems.get 0) q 16) ∧
      readWords (sh'.imems.get 0) q 16 =
        (if swap = 0#32 then readWords (sh.imems.get 0) q 16 else readWords (sh.imems.get 0) p
          16) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  dsimp only at hnt hnp hpc ha0 ha1 ha2
  subst tr; subst pw; subst pc0; subst x10; subst x11; subst x12
  let cIn : BioCoreState := ⟨0x0006#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, p, q, swap, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock 2 0x0006 cswapProlOps cIn sh cswapProlOps_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial⟩
  dsimp only [cIn, cswapProlOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [i64_8_w32, BitVec.zero_add] at hex0 hld0 hfr0
  have hpc0 : ((0x0006#32 : BitVec 32) + 4#32 + 2#32) = 0x000c#32 := rfl
  rw [hpc0] at hex0
  let mask : BitVec 32 := 0#32 - swap
  have hmask : mask = 0#32 ∨ mask = 0xffffffff#32 := by rcases hsw with rfl | rfl <;> simp [mask]
  have hmask0 : (mask = 0#32) ↔ (swap = 0#32) := by rcases hsw with rfl | rfl <;> simp [mask]
  have hloop : ∀ (k : Nat) (pa qa : BitVec 32) (ck : BioCoreState) (shk : BioSharedState),
      0 < k → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
      ck.pc = 0x000c#32 → ck.regs.X10 = pa → ck.regs.X11 = qa →
      ck.regs.X12 = BitVec.ofNat 32 k → ck.regs.X8 = mask →
      0x0F10 ≤ pa.toNat → pa.toNat + 8 * k ≤ 0x1000 → pa.toNat % 4 = 0 →
      0x0F10 ≤ qa.toNat → qa.toNat + 8 * k ≤ 0x1000 → qa.toNat % 4 = 0 →
      (pa.toNat + 8 * k ≤ qa.toNat ∨ qa.toNat + 8 * k ≤ pa.toNat) →
      ∃ c1 sh1,
        BioExecPCs (feCswapLoopPCs k) ck shk c1 sh1 ∧
        x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x003a#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        (∀ idx : BitVec 10,
          (idx.toNat < pa.toNat / 4 ∨ pa.toNat / 4 + 2 * k ≤ idx.toNat) →
          (idx.toNat < qa.toNat / 4 ∨ qa.toNat / 4 + 2 * k ≤ idx.toNat) →
          (sh1.imems.get 0).readWord idx = (shk.imems.get 0).readWord idx) ∧
        readWords (sh1.imems.get 0) pa (2 * k) =
          (if mask = 0#32 then readWords (shk.imems.get 0) pa (2 * k)
           else readWords (shk.imems.get 0) qa (2 * k)) ∧
        readWords (sh1.imems.get 0) qa (2 * k) =
          (if mask = 0#32 then readWords (shk.imems.get 0) qa (2 * k)
           else readWords (shk.imems.get 0) pa (2 * k)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h0; omega
    | succ m ih =>
      intro pa qa ck shk _ hldk hntk hnpk hpck ha0k ha1k ha2k hs0k hpaL hpaH hpaA hqaL hqaH hqaA hdj
      rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
        em', tr', pw'⟩
      rcases shk with ⟨fs', gp', ev', fe', ⟨im0, im1, im2, im3⟩, emem', flt', irq'⟩
      dsimp only at hntk hnpk hpck ha0k ha1k ha2k hs0k
      subst tr'; subst pw'; subst pc'; subst y10; subst y11; subst y12; subst y8
      -- Chunk 1: swap word 0 (8 insns)
      let cW0In : BioCoreState := ⟨0x000c#32,
        ⟨y1, y2, y3, y4, y5, y6, y7, mask, y9, pa, qa, BitVec.ofNat 32 (m + 1), y13, y14, y15⟩, gm',
          em', false, none⟩
      let shW0In : BioSharedState := ⟨fs', gp', ev', fe', ⟨im0, im1, im2, im3⟩, emem', flt', irq'⟩
      have hpreW0 : SLBlockPre cswapW0Ops cW0In shW0In := by
        dsimp only [cW0In, shW0In, cswapW0Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        rw [i64_0_w32, BitVec.add_zero, BitVec.add_zero]
        exact ⟨⟨by omega, hpaA⟩, ⟨by omega, hqaA⟩, trivial, trivial, trivial, trivial,
          ⟨hpaL, by omega, hpaA⟩, ⟨hqaL, by omega, hqaA⟩, trivial⟩
      obtain ⟨hexW0, hldW0, hfrW0, hntW0, hnpW0⟩ :=
        bioExecPCs_of_slBlock 8 0x000c cswapW0Ops cW0In shW0In cswapW0Ops_dec hldk rfl rfl rfl
          hpreW0
      dsimp only [cW0In, shW0In, cswapW0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
        evalImmOp,
        BioRegs.set, BioRegs.get, List.map] at hexW0 hldW0 hfrW0
      simp only [v4_get0, v4_set0, i64_0_w32, BitVec.add_zero] at hexW0 hldW0 hfrW0
      let p0 := pa.extractLsb' 2 10
      let q0 := qa.extractLsb' 2 10
      let p1 := (pa + 4#32).extractLsb' 2 10
      let q1 := (qa + 4#32).extractLsb' 2 10
      have hsw0 := xor_mask_swap (im0.readWord p0) (im0.readWord q0) mask hmask
      rw [hsw0.1, hsw0.2] at hexW0 hldW0 hfrW0
      let imW0 := (im0.writeWord p0 (if mask =
        0#32 then im0.readWord p0 else im0.readWord q0)).writeWord
        q0 (if mask = 0#32 then im0.readWord q0 else im0.readWord p0)
      have hpcW0 : ((0x000c#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        4#32) = 0x0020#32 := rfl
      rw [hpcW0] at hexW0
      -- Chunk 2: swap word 1 (8 insns)
      let cW1In : BioCoreState := ⟨0x0020#32,
        ⟨y1, y2, y3, y4, y5, y6, y7, mask, y9, pa, qa, BitVec.ofNat 32 (m + 1),
        (if mask = 0#32 then im0.readWord p0 else im0.readWord q0),
        (if mask = 0#32 then im0.readWord q0 else im0.readWord p0),
        (im0.readWord p0 ^^^ im0.readWord q0) &&& mask⟩, gm', em', false, none⟩
      let shW1In : BioSharedState := ⟨fs', gp', ev', fe', ⟨imW0, im1, im2, im3⟩, emem', flt', irq'⟩
      have hpreW1 : SLBlockPre cswapW1Ops cW1In shW1In := by
        dsimp only [cW1In, shW1In, cswapW1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        rw [i64_4_w32]
        exact ⟨addr_add_local (by omega) hpaA (by decide),
          addr_add_local (by omega) hqaA (by decide),
          trivial, trivial, trivial, trivial,
          addr_add_stack hpaL (by omega) hpaA (by decide),
            addr_add_stack hqaL (by omega) hqaA (by decide),
          trivial⟩
      obtain ⟨hexW1, hldW1, hfrW1, hntW1, hnpW1⟩ :=
        bioExecPCs_of_slBlock 8 0x0020 cswapW1Ops cW1In shW1In cswapW1Ops_dec hldW0 rfl rfl rfl
          hpreW1
      dsimp only [cW1In, shW1In, cswapW1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
        evalImmOp,
        BioRegs.set, BioRegs.get, List.map] at hexW1 hldW1 hfrW1
      simp only [v4_get0, v4_set0, i64_4_w32] at hexW1 hldW1 hfrW1
      have hp4To : (pa + 4#32).toNat = pa.toNat + 4 := addr_add_toNat (by omega)
      have hq4To : (qa + 4#32).toNat = qa.toNat + 4 := addr_add_toNat (by omega)
      have hp0N : p0.toNat = pa.toNat / 4 := addr_wordIdx_toNat (by omega)
      have hq0N : q0.toNat = qa.toNat / 4 := addr_wordIdx_toNat (by omega)
      have hp1N : p1.toNat = pa.toNat / 4 + 1 := by rw [addr_wordIdx_toNat (by omega), hp4To]; omega
      have hq1N : q1.toNat = qa.toNat / 4 + 1 := by rw [addr_wordIdx_toNat (by omega), hq4To]; omega
      have hne_p0q0 : p0 ≠ q0 := fun h => by have := congrArg BitVec.toNat h; omega
      have hne_p0p1 : p0 ≠ p1 := fun h => by have := congrArg BitVec.toNat h; omega
      have hne_p0q1 : p0 ≠ q1 := fun h => by have := congrArg BitVec.toNat h; omega
      have hne_q0p1 : q0 ≠ p1 := fun h => by have := congrArg BitVec.toNat h; omega
      have hne_q0q1 : q0 ≠ q1 := fun h => by have := congrArg BitVec.toNat h; omega
      have hne_p1q1 : p1 ≠ q1 := fun h => by have := congrArg BitVec.toNat h; omega
      have hr_p1 : imW0.readWord p1 = im0.readWord p1 := by
        rw [WordMem.readWord_writeWord_ne _ hne_q0p1, WordMem.readWord_writeWord_ne _ hne_p0p1]
      have hr_q1 : imW0.readWord q1 = im0.readWord q1 := by
        rw [WordMem.readWord_writeWord_ne _ hne_q0q1, WordMem.readWord_writeWord_ne _ hne_p0q1]
      have hsw1 := xor_mask_swap (im0.readWord p1) (im0.readWord q1) mask hmask
      rw [hr_p1, hr_q1, hsw1.1, hsw1.2] at hexW1 hldW1 hfrW1
      let imB := (imW0.writeWord p1 (if mask =
        0#32 then im0.readWord p1 else im0.readWord q1)).writeWord
        q1 (if mask = 0#32 then im0.readWord q1 else im0.readWord p1)
      have hpcW1 : ((0x0020#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        2#32) = 0x0032#32 := rfl
      rw [hpcW1] at hexW1
      -- Chunk 3: increment pointers & counter (3 insns)
      let cIncIn : BioCoreState := ⟨0x0032#32,
        ⟨y1, y2, y3, y4, y5, y6, y7, mask, y9, pa, qa, BitVec.ofNat 32 (m + 1),
        (if mask = 0#32 then im0.readWord p1 else im0.readWord q1),
        (if mask = 0#32 then im0.readWord q1 else im0.readWord p1),
        (im0.readWord p1 ^^^ im0.readWord q1) &&& mask⟩, gm', em', false, none⟩
      let shIncIn : BioSharedState := ⟨fs', gp', ev', fe', ⟨imB, im1, im2, im3⟩, emem', flt', irq'⟩
      obtain ⟨hexInc, hldB, hfrInc, hntB, hnpB⟩ :=
        bioExecPCs_of_slBlock 3 0x0032 cswapIncOps cIncIn shIncIn cswapIncOps_dec hldW1 rfl rfl rfl
          ⟨trivial, trivial, trivial, trivial⟩
      dsimp only [cIncIn, shIncIn, cswapIncOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
        BioRegs.set, BioRegs.get, List.map] at hexInc hldB hfrInc
      simp only [i64_8_w32, i64_m1_w32] at hexInc hldB hfrInc
      have hpcB : ((0x0032#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x0038#32 := rfl
      have ha2' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
        bv32_sub_one_eq_ofNat (by omega) (by omega)
      rw [hpcB, ha2'] at hexInc
      have hfrBim : ∀ idx : BitVec 10,
          idx ≠ p0 → idx ≠ q0 → idx ≠ p1 → idx ≠ q1 →
          imB.readWord idx = im0.readWord idx := fun idx h1 h2 h3 h4 => by
        rw [WordMem.readWord_writeWord_ne _ h4.symm, WordMem.readWord_writeWord_ne _ h3.symm,
          WordMem.readWord_writeWord_ne _ h2.symm, WordMem.readWord_writeWord_ne _ h1.symm]
      have hrBp0 : imB.readWord p0 = if mask = 0#32 then im0.readWord p0 else im0.readWord q0 := by
        rw [WordMem.readWord_writeWord_ne _ hne_p0q1.symm,
          WordMem.readWord_writeWord_ne _ hne_p0p1.symm,
          WordMem.readWord_writeWord_ne _ hne_p0q0.symm, WordMem.readWord_writeWord_same]
      have hrBq0 : imB.readWord q0 = if mask = 0#32 then im0.readWord q0 else im0.readWord p0 := by
        rw [WordMem.readWord_writeWord_ne _ hne_q0q1.symm,
          WordMem.readWord_writeWord_ne _ hne_q0p1.symm,
          WordMem.readWord_writeWord_same]
      have hrBp1 : imB.readWord p1 = if mask = 0#32 then im0.readWord p1 else im0.readWord q1 := by
        rw [WordMem.readWord_writeWord_ne _ hne_p1q1.symm, WordMem.readWord_writeWord_same]
      have hrBq1 : imB.readWord q1 = if mask = 0#32 then im0.readWord q1 else im0.readWord p1 :=
        WordMem.readWord_writeWord_same _ _ _
      have hexB2 := ((hexW0.trans hexW1).trans hexInc).trans
        (bioExecPCs_branch_tgt 0x0038 1 .x12 .x0 (-44) 2 0x000c#32 0x003a#32
          (by decide) (by decide) (by decide) hldB rfl rfl rfl)
      dsimp only [getSReg, BioRegs.get] at hexB2
      have hfrB : BioFullFrame shW0In shIncIn := ⟨rfl, hfrW0.trans hfrW1⟩
      cases m with
      | zero =>
        have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
        simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexB2
        rw [show (([0x000c#32, 0x000e#32, 0x0010#32, 0x0014#32, 0x0016#32, 0x0018#32, 0x001a#32,
          0x001c#32] ++
          [0x0020#32, 0x0022#32, 0x0024#32, 0x0028#32, 0x002a#32, 0x002c#32, 0x002e#32,
            0x0030#32]) ++
          [0x0032#32, 0x0034#32, 0x0036#32]) ++ [0x0038#32] = feCswapLoopPCs 1 from rfl] at hexB2
        exact ⟨_, _, hexB2, hldB, hfrB, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun idx hp' hq' => hfrBim idx (fun h => by subst h; omega) (fun h => by subst h; omega)
            (fun h => by subst h; omega) (fun h => by subst h; omega),
          by simp only [readWords, v4_get0]; split <;> simp_all [p0, p1, q0, q1],
          by simp only [readWords, v4_get0]; split <;> simp_all [p0, p1, q0, q1]⟩
      | succ m' =>
        have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
          bv32_ofNat_bne_zero (by omega) (by omega)
        simp only [htk, ↓reduceIte] at hexB2
        have hp8 : (pa + 8#32).toNat = pa.toNat + 8 := addr_add_toNat (by omega)
        have hq8 : (qa + 8#32).toNat = qa.toNat + 8 := addr_add_toNat (by omega)
        let cB2 : BioCoreState := ⟨0x000c#32,
          ⟨y1, y2, y3, y4, y5, y6, y7, mask, y9, pa + 8#32, qa + 8#32, BitVec.ofNat 32 (m' + 1),
          (if mask = 0#32 then im0.readWord p1 else im0.readWord q1),
          (if mask = 0#32 then im0.readWord q1 else im0.readWord p1),
          (im0.readWord p1 ^^^ im0.readWord q1) &&& mask⟩, gm', em', false, none⟩
        obtain ⟨cR, shR, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, hgmR, hemR, hagR, hrpR,
          hrqR⟩ :=
          ih (pa + 8#32) (qa + 8#32) cB2 shIncIn (by omega) hldB rfl rfl rfl rfl rfl rfl rfl
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hagR' : ∀ idx : BitVec 10,
            (idx.toNat < pa.toNat / 4 + 2 ∨ pa.toNat / 4 + 2 * (m' + 2) ≤ idx.toNat) →
            (idx.toNat < qa.toNat / 4 + 2 ∨ qa.toNat / 4 + 2 * (m' + 2) ≤ idx.toNat) →
            (shR.imems.get 0).readWord idx = imB.readWord idx := fun idx h1 h2 =>
          hagR idx (by omega) (by omega)
        have hrwB_disj : ∀ (j : Nat) (b : BitVec 32), b.toNat + 4 * j ≤ 0x1000 → b.toNat % 4 = 0 →
            (∀ t < j, (b.toNat / 4 + t ≠ pa.toNat / 4 ∧ b.toNat / 4 + t ≠ pa.toNat / 4 + 1 ∧
              b.toNat / 4 + t ≠ qa.toNat / 4 ∧ b.toNat / 4 + t ≠ qa.toNat / 4 + 1)) →
            readWords imB b j = readWords im0 b j := by
          intro j
          induction j with
          | zero => intro _ _ _ _; rfl
          | succ jj ihj =>
            intro b hbH hbA hnt'
            simp only [readWords]
            have hbi : (b.extractLsb' 2 10).toNat = b.toNat / 4 := addr_wordIdx_toNat (by omega)
            have h0 := hnt' 0 (by omega)
            rw [hfrBim _ (fun h => by have := congrArg BitVec.toNat h; omega)
              (fun h => by have := congrArg BitVec.toNat h; omega)
              (fun h => by have := congrArg BitVec.toNat h; omega)
              (fun h => by have := congrArg BitVec.toNat h; omega)]
            congr 1
            have hb4 : (b + 4#32).toNat = b.toNat + 4 := addr_add_toNat (by omega)
            exact ihj (b + 4#32) (by omega) (by omega) (fun t ht => by
              have := hnt' (t + 1) (by omega); omega)
        have hrwB_p :=
          hrwB_disj (2 * (m' + 1)) (pa + 8#32) (by omega) (by omega) (fun t ht => by omega)
        have hrwB_q :=
          hrwB_disj (2 * (m' + 1)) (qa + 8#32) (by omega) (by omega) (fun t ht => by omega)
        have hexBR := hexB2.trans hexR
        rw [show ((([0x000c#32, 0x000e#32, 0x0010#32, 0x0014#32, 0x0016#32, 0x0018#32, 0x001a#32,
          0x001c#32] ++
          [0x0020#32, 0x0022#32, 0x0024#32, 0x0028#32, 0x002a#32, 0x002c#32, 0x002e#32,
            0x0030#32]) ++
          [0x0032#32, 0x0034#32, 0x0036#32]) ++ [0x0038#32]) ++ feCswapLoopPCs (m' + 1) =
          feCswapLoopPCs (m' + 2) from rfl] at hexBR
        refine ⟨cR, shR, hexBR, hldR, hfrB.trans hfrR, hntR, hnpR, hpcR, hraR, hspR, hgmR, hemR, ?_,
          ?_, ?_⟩
        · intro idx hp' hq'
          rw [hagR' idx (by omega) (by omega)]
          exact hfrBim idx (fun h => by subst h; omega) (fun h => by subst h; omega)
            (fun h => by subst h; omega) (fun h => by subst h; omega)
        · have hsp_p := readWords_append (shR.imems.get 0) pa 2 (2 * (m' + 1)) (by omega)
          have hsp_p0 := readWords_append im0 pa 2 (2 * (m' + 1)) (by omega)
          have hsp_q0 := readWords_append im0 qa 2 (2 * (m' + 1)) (by omega)
          change readWords (shR.imems.get 0) pa (2 * (m' + 2)) =
            if mask = 0#32 then readWords im0 pa (2 * (m' + 2)) else readWords im0 qa (2 * (m' + 2))
          rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega, hsp_p, hsp_p0, hsp_q0]
          rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
          rw [readWords, readWords, readWords, readWords, readWords, readWords, readWords,
            readWords, readWords]
          rw [hagR' p0 (by omega) (by omega), hagR' p1 (by omega) (by omega), hrBp0, hrBp1,
            hrpR, show shIncIn.imems.get 0 = imB from rfl, hrwB_p, hrwB_q]
          split <;> rfl
        · have hsp_q := readWords_append (shR.imems.get 0) qa 2 (2 * (m' + 1)) (by omega)
          have hsp_p0 := readWords_append im0 pa 2 (2 * (m' + 1)) (by omega)
          have hsp_q0 := readWords_append im0 qa 2 (2 * (m' + 1)) (by omega)
          change readWords (shR.imems.get 0) qa (2 * (m' + 2)) =
            if mask = 0#32 then readWords im0 qa (2 * (m' + 2)) else readWords im0 pa (2 * (m' + 2))
          rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega, hsp_q, hsp_p0, hsp_q0]
          rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
          rw [readWords, readWords, readWords, readWords, readWords, readWords, readWords,
            readWords, readWords]
          rw [hagR' q0 (by omega) (by omega), hagR' q1 (by omega) (by omega), hrBq0, hrBq1,
            hrqR, show shIncIn.imems.get 0 = imB from rfl, hrwB_p, hrwB_q]
          split <;> rfl
  let c0Out : BioCoreState := ⟨0x000c#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, mask, x9, p, q, 8#32, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1, hag1, hrp1, hrq1⟩ :=
    hloop 8 p q c0Out sh (by decide) hld0 rfl rfl rfl rfl rfl rfl rfl
      hpLo hpHi hpAl hqLo hqHi hqAl hdisj
  have hpcAll := (hex0.trans hex1).trans (bioExecPCs_ret_at 0x003a (by decide) hld1 hnt1 hnp1 hpc1)
  rw [show ([0x0006#32,
    0x000a#32] ++ feCswapLoopPCs 8) ++ [0x003a#32] = feCswapPCs from rfl] at hpcAll
  exact ⟨_, sh1, hpcAll, hld1, BioFullFrame.trans ⟨rfl, hfr0⟩ hfr1, hnt1, hnp1,
    by dsimp only; rw [hra1], hra1, hsp1, hgm1, hem1, hag1,
    by simpa [hmask0] using hrp1, by simpa [hmask0] using hrq1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
