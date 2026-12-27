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
public signature) for `zero_w` (`0x08b4`), `copy_w` (`0x018e`), `init_p` (`0x089e`),
`push8_x18` (`0x0dae`), and `fe_cswap_xz` (`0x0006`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private Concrete-Block Helpers -/

private theorem i64_m19_w32 : (-19 : Int64).toBitVec.setWidth 32 = 0xffffffed#32 := rfl
private theorem i64_6_w32 : (6 : Int64).toBitVec.setWidth 32 = 6#32 := rfl

/-! ### Private Decoded Straight-Line Block Tables -/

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

private noncomputable def cswapWordOps (pc : Nat) (ofs : Int64) (lastSz : Nat) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .lw .x13 .x10 ofs, 2), (pc + 2, .lw .x14 .x11 ofs, 2),
   (pc + 4, .bin .xor .x15 .x13 .x14, 4), (pc + 8, .bin .and .x15 .x15 .x8, 2),
   (pc + 10, .bin .xor .x13 .x13 .x15, 2), (pc + 12, .bin .xor .x14 .x14 .x15, 2),
   (pc + 14, .sw .x13 .x10 ofs, 2), (pc + 16, .sw .x14 .x11 ofs, lastSz)]
private theorem cswapW0Ops_dec : decodeSLBlock 0x000c 8 = some (cswapWordOps 12 0 4) := by decide
private theorem cswapW1Ops_dec : decodeSLBlock 0x0020 8 = some (cswapWordOps 32 4 2) := by decide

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
        c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x08be#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (d.toNat / 4) (d.toNat / 4 + k) ∧
        readWords (sh1.imems.get 0) d k = List.replicate k 0#32 by
    obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1, hag1, hrw1⟩ :=
      hloop n dst c sh hn hload hnt hnp hpc ha0 ha1 hlo hhi hal
    exact ⟨_, sh1, hex1.trans (bioExecPCs_ret0 0x08be hld1 hnt1 hnp1 hpc1),
      hld1, hfr1, hnt1, hnp1, by dsimp only; rw [hra1], hra1, hsp1, hgm1, hem1, hag1, hrw1⟩
  intro k
  induction k with
  | zero =>
    intro _ _ _ h0
    omega
  | succ m ih =>
    intro d ck shk _ hldk hntk hnpk hpck ha0k ha1k hlok hhik halk
    obtain ⟨hex1, hld1, hfr1, hnt1, hnp1⟩ := bioExecPCs_of_slBlock 3 0x08b4 zeroWBodyOps ck shk
      zeroWBodyOps_dec hldk hntk hnpk hpck (by
        sl_dsimp [zeroWBodyOps]
        rw [ha0k, i64_0_w32, BitVec.add_zero]
        exact ⟨⟨hlok, by omega, halk⟩, trivial, trivial, trivial⟩)
    sl_dsimp [zeroWBodyOps] at hex1 hld1 hfr1 hnt1 hnp1
    simp only [hpck, ha0k, ha1k, i64_0_w32, BitVec.add_zero, i64_4_w32,
      i64_m1_w32] at hex1 hld1 hfr1 hnt1 hnp1
    rw [show ((0x08b4#32 : BitVec 32) + 4#32 + 2#32 + 2#32) = 0x08bc#32 from rfl,
      bv32_sub1] at hex1
    have hidx := addr_wordIdx_toNat (a := d) (by omega)
    let im1 := (shk.imems.get 0).writeWord (d.extractLsb' 2 10) 0#32
    have hag1 : imemAgreeOutside (shk.imems.get 0) im1 (d.toNat / 4) (d.toNat / 4 + (m + 1)) :=
      imemAgree_wr _
    have hex12 := hex1.trans (bioExecPCs_br 0x08bc 1 .x11 .x0 (-8) 2 0x08b4#32 0x08be#32
      hld1 (by exact hntk) (by exact hnpk) rfl)
    dsimp only [getSReg, BioRegs.get] at hex12
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hex12
      exact ⟨_, _, hex12, hld1, ⟨rfl, hfr1⟩, hntk, hnpk, rfl, rfl, rfl, rfl, rfl,
        by simpa only [Vec4.get_set_same] using hag1,
        by simp [readWords, Vec4.get_set_same, WordMem.readWord_writeWord_same]⟩
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hex12
      have hd4 := addr_add_toNat (a := d) (k := 4) (by omega)
      obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3, hag3, hrw3⟩ :=
        ih (d + 4#32)
          { ck with pc := 0x08b4#32, regs := { ck.regs with
              X10 := d + 4#32, X11 := BitVec.ofNat 32 (m' + 1) } }
          { shk with imems := shk.imems.set 0 im1 }
          (by omega) hld1 hntk hnpk rfl rfl rfl (by omega) (by omega) (by omega)
      have hag3' : imemAgreeOutside im1 (sh3.imems.get 0)
          (d.toNat / 4 + 1) (d.toNat / 4 + (m' + 2)) := by
        simpa only [Vec4.get_set_same, hd4, show (d.toNat + 4) / 4 = d.toNat / 4 + 1 by omega,
          show d.toNat / 4 + 1 + (m' + 1) = d.toNat / 4 + (m' + 2) by omega] using hag3
      refine ⟨c3, sh3, hex12.trans hex3, hld3, (BioFullFrame.ofNf hfr1).trans hfr3, hnt3, hnp3,
        hpc3, hra3, hsp3, hgm3, hem3, hag1.trans hag3'.widen, ?_⟩
      rw [readWords, List.replicate_succ, hag3' _ (Or.inl (by omega)),
        WordMem.readWord_writeWord_same, hrw3]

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
        c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x019a#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0) (d.toNat / 4) (d.toNat / 4 + k) ∧
        readWords (sh1.imems.get 0) d k = readWords (shk.imems.get 0) s k by
    obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1, hag1, hrw1⟩ :=
      hloop n src dst c sh hn hload hnt hnp hpc ha0 ha1 ha2 hsHi hsAl hdLo hdHi hdAl hdisj
    exact ⟨_, sh1, hex1.trans (bioExecPCs_ret0 0x019a hld1 hnt1 hnp1 hpc1),
      hld1, hfr1, hnt1, hnp1, by dsimp only; rw [hra1], hra1, hsp1, hgm1, hem1, hag1, hrw1⟩
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ h0
    omega
  | succ m ih =>
    intro s d ck shk _ hldk hntk hnpk hpck ha0k ha1k ha2k hsHik hsAlk hdLok hdHik hdAlk hdj
    obtain ⟨hex1, hld1, hfr1, hnt1, hnp1⟩ := bioExecPCs_of_slBlock 5 0x018e copyWBodyOps ck shk
      copyWBodyOps_dec hldk hntk hnpk hpck (by
        sl_dsimp [copyWBodyOps]
        rw [ha0k, ha1k, i64_0_w32, BitVec.add_zero, BitVec.add_zero]
        exact ⟨⟨by omega, hsAlk⟩, ⟨hdLok, by omega, hdAlk⟩, trivial, trivial, trivial, trivial⟩)
    sl_dsimp [copyWBodyOps] at hex1 hld1 hfr1 hnt1 hnp1
    simp only [hpck, ha0k, ha1k, ha2k, i64_0_w32, BitVec.add_zero, i64_4_w32,
      i64_m1_w32] at hex1 hld1 hfr1 hnt1 hnp1
    rw [show ((0x018e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0198#32 from rfl,
      bv32_sub1] at hex1
    have hdIdx := addr_wordIdx_toNat (a := d) (by omega)
    let imW := (shk.imems.get 0).writeWord (d.extractLsb' 2 10)
      ((shk.imems.get 0).readWord (s.extractLsb' 2 10))
    have hag1 : imemAgreeOutside (shk.imems.get 0) imW (d.toNat / 4) (d.toNat / 4 + (m + 1)) :=
      imemAgree_wr _
    have hex12 := hex1.trans (bioExecPCs_br 0x0198 1 .x12 .x0 (-10) 2 0x018e#32 0x019a#32
      hld1 (by exact hntk) (by exact hnpk) rfl)
    dsimp only [getSReg, BioRegs.get] at hex12
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hex12
      exact ⟨_, _, hex12, hld1, ⟨rfl, hfr1⟩, hntk, hnpk, rfl, rfl, rfl, rfl, rfl,
        by simpa only [Vec4.get_set_same] using hag1,
        by simp [readWords, Vec4.get_set_same, WordMem.readWord_writeWord_same]⟩
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hex12
      have hs4 := addr_add_toNat (a := s) (k := 4) (by omega)
      have hd4 := addr_add_toNat (a := d) (k := 4) (by omega)
      obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3, hag3, hrw3⟩ :=
        ih (s + 4#32) (d + 4#32)
          { ck with pc := 0x018e#32, regs := { ck.regs with
              X10 := s + 4#32, X11 := d + 4#32, X12 := BitVec.ofNat 32 (m' + 1),
              X14 := (shk.imems.get 0).readWord (s.extractLsb' 2 10) } }
          { shk with imems := shk.imems.set 0 imW }
          (by omega) hld1 hntk hnpk rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hag3' : imemAgreeOutside imW (sh3.imems.get 0)
          (d.toNat / 4 + 1) (d.toNat / 4 + (m' + 2)) := by
        simpa only [Vec4.get_set_same, hd4, show (d.toNat + 4) / 4 = d.toNat / 4 + 1 by omega,
          show d.toNat / 4 + 1 + (m' + 1) = d.toNat / 4 + (m' + 2) by omega] using hag3
      have hsrcEq : readWords imW (s + 4#32) (m' + 1) =
          readWords (shk.imems.get 0) (s + 4#32) (m' + 1) :=
        readWords_eq_agree (imemAgree_wr (lo := d.toNat / 4) (hi := d.toNat / 4 + 1) _)
      refine ⟨c3, sh3, hex12.trans hex3, hld3, (BioFullFrame.ofNf hfr1).trans hfr3,
        hnt3, hnp3, hpc3, hra3, hsp3, hgm3, hem3, hag1.trans hag3'.widen, ?_⟩
      change (sh3.imems.get 0).readWord (d.extractLsb' 2 10) ::
        readWords (sh3.imems.get 0) (d + 4#32) (m' + 1) =
        (shk.imems.get 0).readWord (s.extractLsb' 2 10) ::
          readWords (shk.imems.get 0) (s + 4#32) (m' + 1)
      rw [hag3' _ (Or.inl (by omega)), WordMem.readWord_writeWord_same, hrw3]
      simp only [Vec4.get_set_same]
      exact congrArg (_ :: ·) hsrcEq

/-! ## 3. `init_p` (`0x089e`) -/

def initPLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x08a6#32, 0x08a8#32, 0x08aa#32, 0x08ac#32] ++ initPLoopPCs k

def initPPCs : List (BitVec 32) :=
  [0x089e#32, 0x08a0#32, 0x08a2#32, 0x08a4#32] ++ initPLoopPCs 6 ++
    [0x08ae#32, 0x08b0#32, 0x08b2#32]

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
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ := bioExecPCs_of_slBlock 4 0x089e initPProlOps c sh
    initPProlOps_dec hload hnt hnp hpc (by
      sl_dsimp [initPProlOps]
      rw [ha0, i64_0_w32, BitVec.add_zero]
      exact ⟨trivial, ⟨hlo, by omega, hal⟩, trivial, trivial, trivial⟩)
  sl_dsimp [initPProlOps] at hex0 hld0 hfr0 hnt0 hnp0
  simp only [hpc, ha0, i64_0_w32, i64_m19_w32, i64_m1_w32, i64_6_w32,
    BitVec.add_zero, BitVec.zero_add] at hex0 hld0 hfr0 hnt0 hnp0
  rw [show ((0x089e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x08a6#32 from rfl] at hex0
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
        imemAgreeOutside (shk.imems.get 0) (sh1.imems.get 0)
          (p.toNat / 4 + 1) (p.toNat / 4 + 1 + k) ∧
        readWords (sh1.imems.get 0) (p + 4#32) k = List.replicate k 0xffffffff#32 := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ h0
      omega
    | succ m ih =>
      intro p ck shk _ hldk hntk hnpk hpck ha0k ha3k hs1k hplok hphik hpalk
      have hp4 := addr_add_toNat (a := p) (k := 4) (by omega)
      obtain ⟨hexL, hldL, hfrL, hntL, hnpL⟩ := bioExecPCs_of_slBlock 3 0x08a6 initPLoopOps ck shk
        initPLoopOps_dec hldk hntk hnpk hpck (by
          sl_dsimp [initPLoopOps]
          rw [ha0k, i64_4_w32, i64_0_w32, BitVec.add_zero]
          exact ⟨trivial, ⟨by omega, by omega, by omega⟩, trivial, trivial⟩)
      sl_dsimp [initPLoopOps] at hexL hldL hfrL hntL hnpL
      simp only [hpck, ha0k, ha3k, hs1k, i64_4_w32, i64_0_w32, BitVec.add_zero,
        i64_m1_w32] at hexL hldL hfrL hntL hnpL
      rw [show ((0x08a6#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x08ac#32 from rfl,
        bv32_sub1] at hexL
      have hp4Idx : ((p + 4#32).extractLsb' 2 10).toNat = p.toNat / 4 + 1 := by
        rw [addr_wordIdx_toNat (by omega), hp4]
        omega
      let jm1 := (shk.imems.get 0).writeWord ((p + 4#32).extractLsb' 2 10) 0xffffffff#32
      have hagL : imemAgreeOutside (shk.imems.get 0) jm1
          (p.toNat / 4 + 1) (p.toNat / 4 + 1 + (m + 1)) := imemAgree_wr _
      have hexL2 := hexL.trans (bioExecPCs_br 0x08ac 1 .x9 .x0 (-6) 2 0x08a6#32 0x08ae#32
        hldL (by exact hntk) (by exact hnpk) rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
          ↓reduceIte] at hexL2
        exact ⟨_, _, hexL2, hldL, ⟨rfl, hfrL⟩, hntk, hnpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          by simpa only [Vec4.get_set_same] using hagL,
          by simp [readWords, Vec4.get_set_same, WordMem.readWord_writeWord_same]⟩
      | succ m' =>
        simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexL2
        obtain ⟨cR, shR, hexR, hldR, hfrR, hntR, hnpR, hpcR, ha0R, ha3R, hraR, hspR, hgmR, hemR,
          hagR, hrwR⟩ := ih (p + 4#32)
            { ck with pc := 0x08a6#32, regs := { ck.regs with
                X9 := BitVec.ofNat 32 (m' + 1), X10 := p + 4#32, X13 := 0xffffffff#32 } }
            { shk with imems := shk.imems.set 0 jm1 }
            (by omega) hldL hntk hnpk rfl rfl rfl rfl (by omega) (by omega) (by omega)
        have hagR' : imemAgreeOutside jm1 (shR.imems.get 0)
            (p.toNat / 4 + 2) (p.toNat / 4 + 1 + (m' + 2)) := by
          simpa only [Vec4.get_set_same, hp4, show (p.toNat + 4) / 4 + 1 = p.toNat / 4 + 2 by omega,
            show p.toNat / 4 + 2 + (m' + 1) = p.toNat / 4 + 1 + (m' + 2) by omega] using hagR
        have ha0Eq : p + 4#32 + BitVec.ofNat 32 (4 * (m' + 1)) =
            p + BitVec.ofNat 32 (4 * (m' + 2)) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]
          omega
        refine ⟨cR, shR, hexL2.trans hexR, hldR, (BioFullFrame.ofNf hfrL).trans hfrR,
          hntR, hnpR, hpcR, ha0R.trans ha0Eq, ha3R, hraR, hspR, hgmR, hemR,
          hagL.trans hagR'.widen, ?_⟩
        rw [readWords, List.replicate_succ, hagR' _ (Or.inl (by omega)),
          WordMem.readWord_writeWord_same, hrwR]
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, ha01, ha31, hra1, hsp1, hgm1, hem1, hag1,
    hrw1⟩ := hloop 6 dst
      { c with
        pc := 0x08a6#32
        regs := { c.regs with X9 := 6#32, X10 := dst, X13 := 0xffffffff#32 } }
      { sh with imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10)
          0xffffffed#32) }
      (by decide) hld0 hnt hnp rfl rfl rfl rfl hlo (by omega) hal
  have hdst28 : dst + BitVec.ofNat 32 (4 * 6) + 4#32 = dst + 28#32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hd28To := addr_add_toNat (a := dst) (k := 28) (by omega)
  obtain ⟨hexE, hldE, hfrE, hntE, hnpE⟩ := bioExecPCs_of_slBlock 2 0x08ae initPEpiOps c1 sh1
    initPEpiOps_dec hld1 hnt1 hnp1 hpc1 (by
      sl_dsimp [initPEpiOps]
      rw [ha01, i64_4_w32, hdst28]
      exact ⟨trivial, ⟨by omega, by omega, by omega⟩, trivial⟩)
  sl_dsimp [initPEpiOps] at hexE hldE hfrE hntE hnpE
  simp only [hpc1, ha01, ha31, i64_4_w32, hdst28,
    show (0xffffffff#32 : BitVec 32).ushiftRight (1 : Int64).toBitVec.toNat = 0x7fffffff#32 from
      rfl] at hexE hldE hfrE hntE hnpE
  rw [show ((0x08ae#32 : BitVec 32) + 2#32 + 2#32) = 0x08b2#32 from rfl] at hexE
  have hpcAll := ((hex0.trans hex1).trans hexE).trans
    (bioExecPCs_ret0 0x08b2 hldE (by exact hnt1) (by exact hnp1) rfl)
  rw [show ([0x089e#32, 0x08a0#32, 0x08a2#32, 0x08a4#32] ++ initPLoopPCs 6 ++
    [0x08ae#32, 0x08b0#32]) ++ [0x08b2#32] = initPPCs from rfl] at hpcAll
  have hd0Idx := addr_wordIdx_toNat (a := dst) (by omega)
  have hd28Idx : ((dst + 28#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), hd28To]
    omega
  let im0 := sh.imems.get 0
  let imF := (sh1.imems.get 0).writeWord ((dst + 28#32).extractLsb' 2 10) 0x7fffffff#32
  have hag0 : imemAgreeOutside im0 (im0.writeWord (dst.extractLsb' 2 10) 0xffffffed#32)
      (dst.toNat / 4) (dst.toNat / 4 + 8) := imemAgree_wr _
  have hagE : imemAgreeOutside (sh1.imems.get 0) imF (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) :=
    imemAgree_wr _
  simp only [Vec4.get_set_same] at hag1
  refine ⟨_, _, hpcAll, hldE, ((BioFullFrame.ofNf hfr0).trans hfr1).trans (BioFullFrame.ofNf hfrE),
    hntE, hnpE, by
      dsimp only
      rw [hra1], hra1, hsp1, hgm1, hem1,
    by simpa only [Vec4.get_set_same] using (hag0.trans hag1.widen).trans hagE.widen, ?_⟩
  have h4 := addr_add_toNat (a := dst) (k := 4) (by omega)
  have hmid : readWords imF (dst + 4#32) 6 = List.replicate 6 0xffffffff#32 := by
    rw [readWords_eq_agree hagE]
    exact hrw1
  have h0Eq : imF.readWord (dst.extractLsb' 2 10) = 0xffffffed#32 := by
    rw [hagE _ (Or.inl (by omega)), hag1 _ (Or.inl (by omega)), WordMem.readWord_writeWord_same]
  change readWords ((sh1.imems.set 0 imF).get 0) dst 8 = p25519Words
  rw [Vec4.get_set_same, show (8 : Nat) = 7 + 1 from rfl, readWords_append imF dst 7 1 (by omega),
    show (7 : Nat) = 1 + 6 from rfl, readWords_append imF dst 1 6 (by omega),
    show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl, show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
    hmid]
  simp only [readWords, h0Eq, imF, WordMem.readWord_writeWord_same]
  rfl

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
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ := bioExecPCs_of_slBlock 1 0x0dae push8ProlOps c sh
    push8ProlOps_dec hload hnt hnp hpc ⟨trivial, trivial⟩
  sl_dsimp [push8ProlOps] at hex0 hld0 hfr0 hnt0 hnp0
  simp only [hpc, i64_8_w32, BitVec.zero_add] at hex0 hld0 hfr0 hnt0 hnp0
  rw [show ((0x0dae#32 : BitVec 32) + 2#32) = 0x0db0#32 from rfl] at hex0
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
        c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0dba#32 ∧
        c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
        c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ h0
      omega
    | succ m ih =>
      intro s ck shk _ hldk hntk hnpk hpck ha0k hs1k hsHik hsAlk hrm
      obtain ⟨hexL, hldL, hfrL, hntL, hnpL⟩ := bioExecPCs_of_slBlock 4 0x0db0 push8LoopOps ck shk
        push8LoopOps_dec hldk hntk hnpk hpck (by
          sl_dsimp [push8LoopOps]
          simp only [ha0k, i64_0_w32, BitVec.add_zero]
          exact ⟨⟨by omega, hsAlk⟩, by simp [BioFifo.writable]; omega, trivial, trivial, trivial⟩)
      sl_dsimp [push8LoopOps] at hexL hldL hfrL hntL hnpL
      simp only [hpck, ha0k, hs1k, i64_0_w32, BitVec.add_zero, i64_4_w32,
        i64_m1_w32] at hexL hldL hfrL hntL hnpL
      rw [show ((0x0db0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x0db8#32 from rfl,
        bv32_sub1] at hexL
      have hf2Push :
        ((shk.fifos.get 2).push ((shk.imems.get 0).readWord (s.extractLsb' 2 10))).entries =
          (shk.fifos.get 2).entries ++ [(shk.imems.get 0).readWord (s.extractLsb' 2 10)] := by
        simp [BioFifo.push, BioFifo.writable,
          show (shk.fifos.get 2).entries.length < bioFifoDepth by omega]
      have hfo : ∀ fid : FifoId, fid ≠ 2 →
          (shk.fifos.set 2 ((shk.fifos.get 2).push
            ((shk.imems.get 0).readWord (s.extractLsb' 2 10)))).get fid = shk.fifos.get fid :=
        fun _ h => Vec4.get_set_of_ne _ (Ne.symm h) _
      have hexL2 := hexL.trans (bioExecPCs_br 0x0db8 1 .x9 .x0 (-8) 2 0x0db0#32 0x0dba#32
        hldL (by exact hntk) (by exact hnpk) rfl)
      dsimp only [getSReg, BioRegs.get] at hexL2
      cases m with
      | zero =>
        simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
          ↓reduceIte] at hexL2
        exact ⟨_, _, hexL2, hldL, hfrL, rfl, hfo,
          by simp [readWords, Vec4.get_set_same, hf2Push], hntk, hnpk, rfl, rfl, rfl, rfl, rfl⟩
      | succ m' =>
        simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexL2
        have hs4 := addr_add_toNat (a := s) (k := 4) (by omega)
        obtain ⟨cR, shR, hexR, hldR, hfrR, himR, hfoR, hf2R, hntR, hnpR, hpcR, hraR, hspR, hgmR,
          hemR⟩ := ih (s + 4#32)
            { ck with pc := 0x0db0#32, regs := { ck.regs with
                X9 := BitVec.ofNat 32 (m' + 1), X10 := s + 4#32,
                X14 := (shk.imems.get 0).readWord (s.extractLsb' 2 10) } }
            { shk with fifos := shk.fifos.set 2 ((shk.fifos.get 2).push
                ((shk.imems.get 0).readWord (s.extractLsb' 2 10))) }
            (by omega) hldL hntk hnpk rfl rfl rfl (by omega) (by omega)
            (by rw [Vec4.get_set_same, hf2Push, List.length_append]; simp; omega)
        refine ⟨cR, shR, hexL2.trans hexR, hldR, hfrL.trans hfrR, himR,
          fun fid h => (hfoR fid h).trans (hfo fid h), ?_, hntR, hnpR, hpcR, hraR, hspR, hgmR,
          hemR⟩
        rw [hf2R, Vec4.get_set_same, hf2Push, List.append_assoc]
        rfl
  obtain ⟨c1, sh1, hex1, hld1, hfr1, him1, hfo1, hf21, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1⟩ :=
    hloop 8 src { c with pc := 0x0db0#32, regs := { c.regs with X9 := 8#32 } } sh
      (by decide) hld0 hnt hnp rfl ha0 rfl hsHi hsAl hfRoom
  have hpcAll := (hex0.trans hex1).trans (bioExecPCs_ret0 0x0dba hld1 hnt1 hnp1 hpc1)
  rw [show ([0x0dae#32] ++ push8LoopPCs 8) ++ [0x0dba#32] = push8X18PCs from rfl] at hpcAll
  exact ⟨_, sh1, hpcAll, hld1, hfr0.trans hfr1, him1, hfo1, hf21, hnt1, hnp1,
    by dsimp only
       rw [hra1], hra1, hsp1, hgm1, hem1⟩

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

private theorem v4_set_set0 {α : Type} (v : Vec4 α) (a b : α) :
    (v.set 0 a).set 0 b = v.set 0 b := by
      rcases v with ⟨_, _, _, _⟩
      rfl

private theorem cswap_word_exec {pc lastSz : Nat} {ofs : Int64} {offB pcNext : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {mask pa qa : BitVec 32}
    (hdec : decodeSLBlock pc 8 = some (cswapWordOps pc ofs lastSz))
    (hofs : ofs.toBitVec.setWidth 32 = offB)
    (hpcN : BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      BitVec.ofNat 32 lastSz = pcNext)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hmE : c.regs.X8 = mask) (hpE : c.regs.X10 = pa) (hqE : c.regs.X11 = qa)
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hpS : isStackAddr (pa + offB)) (hqS : isStackAddr (qa + offB)) :
    let im0 := sh.imems.get 0
    let pi := (pa + offB).extractLsb' 2 10
    let qi := (qa + offB).extractLsb' 2 10
    let vp := if mask = 0#32 then im0.readWord pi else im0.readWord qi
    let vq := if mask = 0#32 then im0.readWord qi else im0.readWord pi
    let im' := (im0.writeWord pi vp).writeWord qi vq
    let sh' := { sh with imems := sh.imems.set 0 im' }
    let c' := { c with pc := pcNext, regs := { c.regs with
      X13 := vp, X14 := vq, X15 := (im0.readWord pi ^^^ im0.readWord qi) &&& mask } }
    BioExecPCs ((cswapWordOps pc ofs lastSz).map fun t => BitVec.ofNat 32 t.1) c sh c' sh' ∧
    x25519Loaded sh' ∧ BioNonFifoFrame sh sh' := by
  subst hmE hpE hqE
  obtain ⟨hex, hld, hfr, _, _⟩ := bioExecPCs_of_slBlock 8 pc (cswapWordOps pc ofs lastSz) c sh
    hdec hload hnt hnp hpc (by
      sl_dsimp [cswapWordOps]
      rw [hofs]
      exact ⟨isStackAddr_to_local hpS, isStackAddr_to_local hqS, trivial, trivial, trivial,
        trivial, hpS, hqS, trivial⟩)
  sl_dsimp [cswapWordOps] at hex hld hfr
  simp only [hpc, hofs, Vec4.get_set_same, v4_set_set0] at hex hld hfr
  have hsw := xor_mask_swap ((sh.imems.get 0).readWord ((c.regs.X10 + offB).extractLsb' 2 10))
    ((sh.imems.get 0).readWord ((c.regs.X11 + offB).extractLsb' 2 10)) c.regs.X8 hm
  rw [hsw.1, hsw.2] at hex hld hfr
  rw [hpcN] at hex
  exact ⟨hex, hld, hfr⟩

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
        (if swap = 0#32 then readWords (sh.imems.get 0) q 16
         else readWords (sh.imems.get 0) p 16) := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ := bioExecPCs_of_slBlock 2 0x0006 cswapProlOps c sh
    cswapProlOps_dec hload hnt hnp hpc ⟨trivial, trivial, trivial⟩
  sl_dsimp [cswapProlOps] at hex0 hld0 hfr0 hnt0 hnp0
  simp only [hpc, ha2, i64_8_w32, BitVec.zero_add] at hex0 hld0 hfr0 hnt0 hnp0
  rw [show ((0x0006#32 : BitVec 32) + 4#32 + 2#32) = 0x000c#32 from rfl] at hex0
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
        c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x003a#32 ∧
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
    | zero =>
      intro _ _ _ _ h0
      omega
    | succ m ih =>
      intro pa qa ck shk _ hldk hntk hnpk hpck ha0k ha1k ha2k hs0k
        hpaL hpaH hpaA hqaL hqaH hqaA hdj
      have hp4 := addr_add_toNat (a := pa) (k := 4) (by omega)
      have hq4 := addr_add_toNat (a := qa) (k := 4) (by omega)
      let im0 := shk.imems.get 0
      let p0 := pa.extractLsb' 2 10
      let q0 := qa.extractLsb' 2 10
      let p1 := (pa + 4#32).extractLsb' 2 10
      let q1 := (qa + 4#32).extractLsb' 2 10
      obtain ⟨hexW0, hldW0, hfrW0⟩ := cswap_word_exec (pc := 12) (lastSz := 4) (ofs := 0)
        (offB := 0#32) (pcNext := 0x0020#32) cswapW0Ops_dec i64_0_w32 rfl
        hldk hntk hnpk hpck hs0k ha0k ha1k hmask
        (by rw [BitVec.add_zero]; exact ⟨hpaL, by omega, hpaA⟩)
        (by rw [BitVec.add_zero]; exact ⟨hqaL, by omega, hqaA⟩)
      simp only [BitVec.add_zero] at hexW0 hldW0 hfrW0
      let imW0 := (im0.writeWord p0 (if mask = 0#32 then im0.readWord p0 else im0.readWord q0)
        ).writeWord q0 (if mask = 0#32 then im0.readWord q0 else im0.readWord p0)
      let cW0 := { ck with pc := 0x0020#32, regs := { ck.regs with
        X13 := if mask = 0#32 then im0.readWord p0 else im0.readWord q0,
        X14 := if mask = 0#32 then im0.readWord q0 else im0.readWord p0,
        X15 := (im0.readWord p0 ^^^ im0.readWord q0) &&& mask } }
      obtain ⟨hexW1, hldW1, hfrW1⟩ := cswap_word_exec (pc := 32) (lastSz := 2) (ofs := 4)
        (offB := 4#32) (pcNext := 0x0032#32) (c := cW0) (sh :=
          { shk with imems := shk.imems.set 0 imW0 })
        (pa := pa) (qa := qa) cswapW1Ops_dec i64_4_w32 rfl
        hldW0 hntk hnpk rfl hs0k ha0k ha1k hmask ⟨by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩
      simp only [Vec4.get_set_same, v4_set_set0] at hexW1 hldW1 hfrW1
      have hp0N : p0.toNat = pa.toNat / 4 := addr_wordIdx_toNat (by omega)
      have hq0N : q0.toNat = qa.toNat / 4 := addr_wordIdx_toNat (by omega)
      have hp1N : p1.toNat = pa.toNat / 4 + 1 := by
        rw [addr_wordIdx_toNat (by omega), hp4]
        omega
      have hq1N : q1.toNat = qa.toNat / 4 + 1 := by
        rw [addr_wordIdx_toNat (by omega), hq4]
        omega
      have hne : p0 ≠ q0 ∧ p0 ≠ p1 ∧ p0 ≠ q1 ∧ q0 ≠ p1 ∧ q0 ≠ q1 ∧ p1 ≠ q1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg BitVec.toNat h <;> omega
      have hr1 : imW0.readWord p1 = im0.readWord p1 ∧ imW0.readWord q1 = im0.readWord q1 :=
        ⟨by rw [WordMem.readWord_writeWord_ne _ hne.2.2.2.1,
            WordMem.readWord_writeWord_ne _ hne.2.1],
         by rw [WordMem.readWord_writeWord_ne _ hne.2.2.2.2.1,
            WordMem.readWord_writeWord_ne _ hne.2.2.1]⟩
      rw [hr1.1, hr1.2] at hexW1 hldW1 hfrW1
      let imB := (imW0.writeWord p1 (if mask = 0#32 then im0.readWord p1 else im0.readWord q1)
        ).writeWord q1 (if mask = 0#32 then im0.readWord q1 else im0.readWord p1)
      let cW1 := { ck with pc := 0x0032#32, regs := { ck.regs with
        X13 := if mask = 0#32 then im0.readWord p1 else im0.readWord q1,
        X14 := if mask = 0#32 then im0.readWord q1 else im0.readWord p1,
        X15 := (im0.readWord p1 ^^^ im0.readWord q1) &&& mask } }
      obtain ⟨hexInc, hldB, _, hntB, hnpB⟩ := bioExecPCs_of_slBlock 3 0x0032 cswapIncOps cW1
        { shk with imems := shk.imems.set 0 imB }
        cswapIncOps_dec hldW1 hntk hnpk rfl ⟨trivial, trivial, trivial, trivial⟩
      sl_dsimp [cswapIncOps, cW1] at hexInc hldB hntB hnpB
      simp only [ha0k, ha1k, ha2k, i64_8_w32, i64_m1_w32] at hexInc hldB hntB hnpB
      rw [show ((0x0032#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x0038#32 from rfl,
        bv32_sub1] at hexInc
      have hfrBim : ∀ idx : BitVec 10, idx ≠ p0 → idx ≠ q0 → idx ≠ p1 → idx ≠ q1 →
          imB.readWord idx = im0.readWord idx := fun idx h1 h2 h3 h4 => by
        rw [WordMem.readWord_writeWord_ne _ h4.symm, WordMem.readWord_writeWord_ne _ h3.symm,
          WordMem.readWord_writeWord_ne _ h2.symm, WordMem.readWord_writeWord_ne _ h1.symm]
      have hrBp0 : imB.readWord p0 = if mask = 0#32 then im0.readWord p0 else im0.readWord q0 := by
        rw [WordMem.readWord_writeWord_ne _ hne.2.2.1.symm,
          WordMem.readWord_writeWord_ne _ hne.2.1.symm,
          WordMem.readWord_writeWord_ne _ hne.1.symm, WordMem.readWord_writeWord_same]
      have hrBq0 : imB.readWord q0 = if mask = 0#32 then im0.readWord q0 else im0.readWord p0 := by
        rw [WordMem.readWord_writeWord_ne _ hne.2.2.2.2.1.symm,
          WordMem.readWord_writeWord_ne _ hne.2.2.2.1.symm, WordMem.readWord_writeWord_same]
      have hrBp1 : imB.readWord p1 = if mask = 0#32 then im0.readWord p1 else im0.readWord q1 := by
        rw [WordMem.readWord_writeWord_ne _ hne.2.2.2.2.2.symm, WordMem.readWord_writeWord_same]
      have hrBq1 : imB.readWord q1 = if mask = 0#32 then im0.readWord q1 else im0.readWord p1 :=
        WordMem.readWord_writeWord_same _ _ _
      dsimp only [cW0, cW1] at hexW0 hexW1 hexInc
      rw [ha0k, ha1k, ha2k] at hexW0 hexW1
      have hexB2 := ((hexW0.trans hexW1).trans hexInc).trans
        (bioExecPCs_br (c := { cW1 with pc := 0x0038#32, regs := { cW1.regs with
            X10 := pa + 8#32, X11 := qa + 8#32, X12 := BitVec.ofNat 32 m } })
          0x0038 1 .x12 .x0 (-44) 2 0x000c#32 0x003a#32 hldB hntk hnpk rfl)
      dsimp only [getSReg, BioRegs.get] at hexB2
      have hfrB : BioFullFrame shk { shk with imems := shk.imems.set 0 imB } :=
        ⟨rfl, hfrW0.trans hfrW1⟩
      cases m with
      | zero =>
        simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
          ↓reduceIte] at hexB2
        exact ⟨_, _, hexB2, hldB, hfrB, hntk, hnpk, rfl, rfl, rfl, rfl, rfl,
          fun idx hp' hq' => by
            rw [Vec4.get_set_same]
            exact hfrBim idx (fun h => by subst h; omega) (fun h => by subst h; omega)
              (fun h => by subst h; omega) (fun h => by subst h; omega),
          by simp only [readWords, Vec4.get_set_same]
             split <;> simp_all [p0, p1, q0, q1, im0],
          by simp only [readWords, Vec4.get_set_same]
             split <;> simp_all [p0, p1, q0, q1, im0]⟩
      | succ m' =>
        simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexB2
        have hp8 := addr_add_toNat (a := pa) (k := 8) (by omega)
        have hq8 := addr_add_toNat (a := qa) (k := 8) (by omega)
        obtain ⟨cR, shR, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, hgmR, hemR, hagR, hrpR,
          hrqR⟩ := ih (pa + 8#32) (qa + 8#32)
            { cW1 with pc := 0x000c#32, regs := { cW1.regs with
                X10 := pa + 8#32, X11 := qa + 8#32, X12 := BitVec.ofNat 32 (m' + 1) } }
            { shk with imems := shk.imems.set 0 imB }
            (by omega) hldB hntk hnpk rfl rfl rfl rfl hs0k
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hagR' : ∀ idx : BitVec 10,
            (idx.toNat < pa.toNat / 4 + 2 ∨ pa.toNat / 4 + 2 * (m' + 2) ≤ idx.toNat) →
            (idx.toNat < qa.toNat / 4 + 2 ∨ qa.toNat / 4 + 2 * (m' + 2) ≤ idx.toNat) →
            (shR.imems.get 0).readWord idx = imB.readWord idx := fun idx h1 h2 => by
          simpa only [Vec4.get_set_same] using hagR idx (by omega) (by omega)
        have hrwB_disj : ∀ (j : Nat) (b : BitVec 32), b.toNat + 4 * j ≤ 0x1000 → b.toNat % 4 = 0 →
            (∀ t < j, b.toNat / 4 + t ≠ pa.toNat / 4 ∧ b.toNat / 4 + t ≠ pa.toNat / 4 + 1 ∧
              b.toNat / 4 + t ≠ qa.toNat / 4 ∧ b.toNat / 4 + t ≠ qa.toNat / 4 + 1) →
            readWords imB b j = readWords im0 b j := by
          intro j
          induction j with
          | zero =>
            intro _ _ _ _
            rfl
          | succ _ ihj =>
            intro b hbH hbA hnt'
            simp only [readWords]
            have hbi := addr_wordIdx_toNat (a := b) (by omega)
            have h0 := hnt' 0 (by omega)
            rw [hfrBim _ (fun h => by have := congrArg BitVec.toNat h; omega)
              (fun h => by have := congrArg BitVec.toNat h; omega)
              (fun h => by have := congrArg BitVec.toNat h; omega)
              (fun h => by have := congrArg BitVec.toNat h; omega)]
            congr 1
            have hb4 := addr_add_toNat (a := b) (k := 4) (by omega)
            exact ihj (b + 4#32) (by omega) (by omega) (fun t ht => by
              have := hnt' (t + 1) (by omega); omega)
        have hrwB_p := hrwB_disj (2 * (m' + 1)) (pa + 8#32) (by omega) (by omega)
          (fun _ _ => by omega)
        have hrwB_q := hrwB_disj (2 * (m' + 1)) (qa + 8#32) (by omega) (by omega)
          (fun _ _ => by omega)
        refine ⟨cR, shR, ?_, hldR, hfrB.trans hfrR, hntR, hnpR, hpcR, hraR, hspR, hgmR, hemR,
          fun idx hp' hq' => (hagR' idx (by omega) (by omega)).trans
            (hfrBim idx (fun h => by subst h; omega) (fun h => by subst h; omega)
              (fun h => by subst h; omega) (fun h => by subst h; omega)), ?_, ?_⟩
        · have hpcEq :
              (((((cswapWordOps 12 0 4).map fun t => BitVec.ofNat 32 t.1) ++
                ((cswapWordOps 32 4 2).map fun t => BitVec.ofNat 32 t.1)) ++
                [0x0032#32, 0x0034#32, 0x0036#32]) ++ [0x0038#32]) ++ feCswapLoopPCs (m' + 1) =
              feCswapLoopPCs (m' + 2) := rfl
          simpa only [hpcEq] using hexB2.trans hexR
        · change readWords (shR.imems.get 0) pa (2 * (m' + 2)) =
            if mask = 0#32 then readWords im0 pa (2 * (m' + 2)) else readWords im0 qa (2 * (m' + 2))
          rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega,
            readWords_append (shR.imems.get 0) pa 2 (2 * (m' + 1)) (by omega),
            readWords_append im0 pa 2 (2 * (m' + 1)) (by omega),
            readWords_append im0 qa 2 (2 * (m' + 1)) (by omega),
            show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
          simp only [readWords]
          rw [hagR' p0 (by omega) (by omega), hagR' p1 (by omega) (by omega), hrBp0, hrBp1, hrpR]
          simp only [Vec4.get_set_same, hrwB_p, hrwB_q]
          split <;> rfl
        · change readWords (shR.imems.get 0) qa (2 * (m' + 2)) =
            if mask = 0#32 then readWords im0 qa (2 * (m' + 2)) else readWords im0 pa (2 * (m' + 2))
          rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega,
            readWords_append (shR.imems.get 0) qa 2 (2 * (m' + 1)) (by omega),
            readWords_append im0 pa 2 (2 * (m' + 1)) (by omega),
            readWords_append im0 qa 2 (2 * (m' + 1)) (by omega),
            show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
          simp only [readWords]
          rw [hagR' q0 (by omega) (by omega), hagR' q1 (by omega) (by omega), hrBq0, hrBq1, hrqR]
          simp only [Vec4.get_set_same, hrwB_p, hrwB_q]
          split <;> rfl
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgm1, hem1, hag1, hrp1, hrq1⟩ :=
    hloop 8 p q { c with pc := 0x000c#32, regs := { c.regs with X8 := mask, X12 := 8#32 } } sh
      (by decide) hld0 hnt hnp rfl ha0 ha1 rfl rfl
      hpLo hpHi hpAl hqLo hqHi hqAl hdisj
  have hpcAll := (hex0.trans hex1).trans (bioExecPCs_ret0 0x003a hld1 hnt1 hnp1 hpc1)
  rw [show ([0x0006#32,
    0x000a#32] ++ feCswapLoopPCs 8) ++ [0x003a#32] = feCswapPCs from rfl] at hpcAll
  exact ⟨_, sh1, hpcAll, hld1, BioFullFrame.trans ⟨rfl, hfr0⟩ hfr1, hnt1, hnp1,
    by dsimp only
       rw [hra1], hra1, hsp1, hgm1, hem1, hag1,
    by simpa [hmask0] using hrp1, by simpa [hmask0] using hrq1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
