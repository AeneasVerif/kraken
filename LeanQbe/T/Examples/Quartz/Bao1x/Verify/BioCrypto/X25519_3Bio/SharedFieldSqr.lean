/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedReduce
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqrHelpers
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Shared Rotating Register-Resident Comba `fe_sqr` for All 3 Cores (`X25519_3Bio.SharedFieldSqr`)

ONE generic `CoreExec` proof (ZERO `Kraken` types in any public signature) covering the exact
100% 4-byte-aligned rotating Comba `fe_sqr_reg` body (`0x500` B, 398 instructions) shared verbatim
across all 3 binaries (`c0 @ 0x05b0`, `c1 @ 0x0648`, `c2 @ 0x04c0`), plus `c0_fe_sqr` (`0x0598`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Pure Address, Rotation & Comba Macro Definitions -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_sub_toNat {a : BitVec 32} {k : Nat} (hk0 : 0 < k) (hk : k ≤ a.toNat)
    (hk32 : k < 2 ^ 32) :
    (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 32)]
  rw [show a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem u2_lt_1 {x : BitVec 32} (h : x.toNat ≤ 2) : x.toNat + 2 < 2 ^ 32 := by omega

private theorem u2_lt_2 {x y : BitVec 32} (h1 : x.toNat ≤ y.toNat + 2) (h2 : y.toNat ≤ 2) :
    x.toNat + 2 < 2 ^ 32 := by omega

private theorem u2_lt_3 {x y z : BitVec 32} (h1 : x.toNat ≤ y.toNat + 2)
    (h2 : y.toNat ≤ z.toNat + 2) (h3 : z.toNat ≤ 2) : x.toNat + 2 < 2 ^ 32 := by omega

private theorem isStackAddr_of_bounds {ci : CoreImg} {a : BitVec 32}
    (h1 : 4 * ci.stackBaseWord ≤ a.toNat) (h2 : a.toNat < 0x1000) (h3 : a.toNat % 4 = 0) :
    ci.isStackAddr a := ⟨h1, h2, h3⟩

private theorem sqr_rw_writeWord_ne {base : BitVec 32} {lim : Nat}
    (hHi : base.toNat + lim ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    {m : Imem} {k1 k2 v : BitVec 32}
    (h : k1.toNat + 4 ≤ lim ∧ k1.toNat % 4 = 0 ∧ k2.toNat + 4 ≤ lim ∧ k2.toNat % 4 = 0 ∧ k1 ≠ k2) :
    (m.writeWord ((base + k2).extractLsb' 2 10) v).readWord ((base + k1).extractLsb' 2 10) =
      m.readWord ((base + k1).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne; intro heq
  have h1 := congrArg BitVec.toNat heq
  have hk1 : (base + k1).toNat = base.toNat + k1.toNat := by simp only [BitVec.toNat_add]; omega
  have hk2 : (base + k2).toNat = base.toNat + k2.toNat := by simp only [BitVec.toNat_add]; omega
  rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hk1, hk2] at h1
  exact h.2.2.2.2 (BitVec.eq_of_toNat_eq (by omega))

private def rot3Regs : Fin 3 → Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | ⟨0, _⟩ => (.x5, .x6, .x7)
  | ⟨1, _⟩ => (.x6, .x7, .x5)
  | ⟨2, _⟩ => (.x7, .x5, .x6)

private def rot3Get (t0 t1 t2 : BitVec 32) : Fin 3 → BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (t0, t1, t2)
  | ⟨1, _⟩ => (t1, t2, t0)
  | ⟨2, _⟩ => (t2, t0, t1)

private def rot3Put (u0 u1 u2 : BitVec 32) : Fin 3 → BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (u0, u1, u2)
  | ⟨1, _⟩ => (u2, u0, u1)
  | ⟨2, _⟩ => (u1, u2, u0)

private noncomputable def cmacOps (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    List (Nat × MiniOp3 × Nat) :=
  let (c0, c1, c2) := rot3Regs rot
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
   (pc + 20, .bin .add c1 c1 .x15, 2), (pc + 22, .bin .add c2 c2 .x13, 2),
   (pc + 24, .bin .sltu .x14 c1 .x15, 4), (pc + 28, .bin .add c2 c2 .x14, 4)]

private noncomputable def cmacFirstOps (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    List (Nat × MiniOp3 × Nat) :=
  let (c0, c1, c2) := rot3Regs rot
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
   (pc + 20, .bin .add c1 c1 .x15, 4), (pc + 24, .bin .sltu .x14 c1 .x15, 4),
   (pc + 28, .bin .add c2 .x13 .x14, 4)]

private noncomputable def cmacNoC2Ops (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    List (Nat × MiniOp3 × Nat) :=
  let (c0, c1, _) := rot3Regs rot
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .add c1 c1 .x15, 4)]

private noncomputable def cmacC1zOps (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    List (Nat × MiniOp3 × Nat) :=
  let (c0, c1, _) := rot3Regs rot
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu c1 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 4), (pc + 12, .bin .sltu .x15 c0 .x13, 4),
   (pc + 16, .bin .add c1 c1 .x15, 4)]

private noncomputable def finOddOps (pc off : Nat) (rot : Fin 3) : List (Nat × MiniOp3 × Nat) :=
  let (c0, _, _) := rot3Regs rot
  [(pc, .imm .srli .x13 c0 31, 4), (pc + 4, .imm .slli c0 c0 1, 2),
   (pc + 6, .bin .add c0 c0 .x10, 2), (pc + 8, .bin .add .x10 .x0 .x13, 2),
   (pc + 10, .bin .add c0 c0 .x1, 2), (pc + 12, .bin .sltu .x1 c0 .x1, 4),
   (pc + 16, .sw c0 .x2 (Int64.ofNat off), 4)]

private noncomputable def finEvenOps (pc off : Nat) (ai : Kraken.RISCV.Reg) (rot : Fin 3) :
    List (Nat × MiniOp3 × Nat) :=
  let (c0, _, _) := rot3Regs rot
  [(pc, .bin .mul .x14 ai ai, 4), (pc + 4, .bin .mulhu .x15 ai ai, 4),
   (pc + 8, .imm .srli .x13 c0 31, 4), (pc + 12, .imm .slli c0 c0 1, 2),
   (pc + 14, .bin .add c0 c0 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
   (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
   (pc + 24, .bin .add .x14 .x14 c0, 2), (pc + 26, .sw .x14 .x2 (Int64.ofNat off), 2),
   (pc + 28, .bin .sltu c0 .x14 c0, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
   (pc + 36, .bin .add .x1 .x1 c0, 4)]

private noncomputable def sqrProOps (basePc : Nat) (frameNeg : Int64) : List (Nat × MiniOp3 ×
    Nat) :=
  [(basePc, .imm .addi .x2 .x2 frameNeg, 4), (basePc + 4, .sw .x1 .x2 48, 2),
   (basePc + 6, .sw .x10 .x2 52, 2), (basePc + 8, .bin .mul .x13 .x11 .x11, 4),
   (basePc + 12, .bin .mulhu .x1 .x11 .x11, 4), (basePc + 16, .sw .x13 .x2 0, 2),
   (basePc + 18, .imm .addi .x10 .x0 0, 2), (basePc + 20, .bin .mul .x5 .x11 .x12, 4),
   (basePc + 24, .bin .mulhu .x6 .x11 .x12, 4), (basePc + 28, .imm .addi .x7 .x0 0, 4)]

private noncomputable def sqrTail12Ops (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .bin .mul .x14 .x26 .x26, 4), (pc + 4, .bin .mulhu .x15 .x26 .x26, 4),
   (pc + 8, .imm .srli .x13 .x7 31, 4), (pc + 12, .imm .slli .x7 .x7 1, 2),
   (pc + 14, .bin .add .x7 .x7 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
   (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
   (pc + 24, .bin .add .x14 .x14 .x7, 2), (pc + 26, .bin .add .x3 .x0 .x14, 2),
   (pc + 28, .bin .sltu .x7 .x14 .x7, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
   (pc + 36, .bin .add .x1 .x1 .x7, 4)]

private noncomputable def sqrTail13Ops (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .imm .srli .x13 .x5 31, 4), (pc + 4, .imm .slli .x5 .x5 1, 2),
   (pc + 6, .bin .add .x5 .x5 .x10, 2), (pc + 8, .bin .add .x10 .x0 .x13, 2),
   (pc + 10, .bin .add .x5 .x5 .x1, 2), (pc + 12, .bin .sltu .x1 .x5 .x1, 4),
   (pc + 16, .imm .addi .x26 .x5 0, 4)]

private noncomputable def sqrTail14Ops (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .bin .mul .x14 .x27 .x27, 4), (pc + 4, .bin .mulhu .x15 .x27 .x27, 4),
   (pc + 8, .imm .srli .x13 .x6 31, 4), (pc + 12, .imm .slli .x6 .x6 1, 2),
   (pc + 14, .bin .add .x6 .x6 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
   (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
   (pc + 24, .bin .add .x14 .x14 .x6, 2), (pc + 26, .bin .add .x8 .x0 .x14, 2),
   (pc + 28, .bin .sltu .x6 .x14 .x6, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
   (pc + 36, .bin .add .x1 .x1 .x6, 4), (pc + 40, .bin .add .x5 .x1 .x10, 4),
   (pc + 44, .bin .add .x6 .x0 .x8, 2), (pc + 46, .bin .add .x27 .x0 .x26, 2),
   (pc + 48, .lw .x10 .x2 52, 2), (pc + 50, .lw .x1 .x2 48, 2)]

/-! ## 2. Generic Comba Macro Executors (`cmac`, `finOdd`, `finEven`) -/

private theorem decodeSLBlock_append (ci : CoreImg) :
    ∀ (ops1 ops2 : List (Nat × MiniOp3 × Nat)) (n2 pc : Nat),
      ci.decodeSLBlock pc (ops1.length + n2) = some (ops1 ++ ops2) →
      ci.decodeSLBlock pc ops1.length = some ops1 ∧
      ci.decodeSLBlock (pc + (ops1.map (·.2.2)).sum) n2 = some ops2
  | [], ops2, n2, pc, h => by simpa [CoreImg.decodeSLBlock] using h
  | (_, _, _) :: rest, ops2, n2, pc, h => by
    simp only [List.length_cons, Nat.succ_add, List.cons_append] at h
    unfold CoreImg.decodeSLBlock at h
    cases hm : ci.decodeMiniAt pc with
    | none => rw [hm] at h; cases h
    | some q =>
      rcases q with ⟨op', sz'⟩; rw [hm] at h; dsimp only at h
      cases hr : ci.decodeSLBlock (pc + sz') (rest.length + n2) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h; simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        have ⟨h1, h2⟩ := decodeSLBlock_append ci rest ops2 n2 (pc + sz') hr
        exact ⟨by
            simp only [List.length_cons]
            unfold CoreImg.decodeSLBlock
            rw [hm]
            dsimp only
            rw [h1],
          by simpa [Nat.add_assoc] using h2⟩

private theorem getSReg_aLimb (c : BioCoreState) (r : Kraken.RISCV.Reg)
    (hr : r = .x11 ∨ r = .x12 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨ r = .x26 ∨ r = .x27) :
    getSReg c r = match r with
      | .x11 => c.regs.X11 | .x12 => c.regs.X12 | .x8 => c.regs.X8 | .x9 => c.regs.X9
      | .x3 => c.regs.X3 | .x4 => c.regs.X4 | .x26 => c.gpioMask | _ => c.eventMask := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem getSReg_setSReg_x13_aLimb (c : BioCoreState) (v : BitVec 32) (r : Kraken.RISCV.Reg)
    (hr : r = .x11 ∨ r = .x12 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨ r = .x26 ∨ r = .x27) :
    getSReg (setSReg c .x13 v) r = getSReg c r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem getSReg_setSReg_x14_aLimb (c : BioCoreState) (v : BitVec 32) (r : Kraken.RISCV.Reg)
    (hr : r = .x11 ∨ r = .x12 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨ r = .x26 ∨ r = .x27) :
    getSReg (setSReg c .x14 v) r = getSReg c r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem setSReg_pc_get (c : BioCoreState) (r : Kraken.RISCV.Reg) (pc : BitVec 32) :
    getSReg { c with pc := pc } r = getSReg c r := by
  cases r <;> rfl

private theorem mulPair1314_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (rx ry : Kraken.RISCV.Reg)
    (hrx : rx = .x11 ∨ rx = .x12 ∨ rx = .x8 ∨ rx = .x9 ∨ rx = .x3 ∨ rx = .x4 ∨ rx = .x26 ∨ rx =
      .x27)
    (hry : ry = .x11 ∨ ry = .x12 ∨ ry = .x8 ∨ ry = .x9 ∨ ry = .x3 ∨ ry = .x4 ∨ ry = .x26 ∨ ry =
      .x27)
    (sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32)
    (hdec : ci.decodeSLBlock pc 2 =
      some [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)])
    (hload : ci.Loaded im) :
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let vx := getSReg cIn rx; let vy := getSReg cIn ry
    CoreExec ci cid [(BitVec.ofNat 32 pc, .local), (BitVec.ofNat 32 (pc + 4), .local)] cIn im
      ⟨BitVec.ofNat 32 (pc + 8),
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, vx * vy, Kraken.RISCV.rvMulhu vx vy,
          x15⟩,
        a6, a7, false, none⟩ im := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have hs : (ci.decodeSLBlock pc 2).isSome = true := by rw [hdec]; rfl
  have hg : (ci.decodeSLBlock pc 2).get hs =
      [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)] := by simp [hdec]
  have hp : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 2).get hs) cIn im [] := by
    rw [hg]; dsimp only [SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial, trivial⟩
  obtain ⟨hex, _, _, _⟩ := coreExec_of_sl ci cid pc 2 hload rfl rfl rfl hs hp
  rw [hg] at hex
  dsimp only [evalSLBlock3, execMini3, evalBinOp] at hex
  simp only [setSReg_pc_get, getSReg_setSReg_x13_aLimb _ _ rx hrx,
    getSReg_setSReg_x13_aLimb _ _ ry hry] at hex
  dsimp only [setSReg, BioRegs.set, cIn] at hex
  have hpc8 : BitVec.ofNat 32 pc + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpc8] at hex
  exact hex

/-- Generic `CMAC` executor (`10` insns, `32` B) preserving all 8 operand limbs `a0..a7` and `sp,
ra, dbl`. -/
private theorem cmac_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (rx ry : Kraken.RISCV.Reg) (rot : Fin 3)
    (hrx : rx = .x11 ∨ rx = .x12 ∨ rx = .x8 ∨ rx = .x9 ∨ rx = .x3 ∨ rx = .x4 ∨ rx = .x26 ∨ rx =
      .x27)
    (hry : ry = .x11 ∨ ry = .x12 ∨ ry = .x8 ∨ ry = .x9 ∨ ry = .x3 ∨ ry = .x4 ∨ ry = .x26 ∨ ry =
      .x27)
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    {evs0 : List (BitVec 32 × CommEvent)} {c0 : BioCoreState} {im0 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im)
    (hdec : ci.decodeSLBlock pc 10 = some (cmacOps pc rx ry rot)) (hload : ci.Loaded im)
    (hc2 : (rot3Get t0 t1 t2 rot).2.2.toNat + 2 < 2 ^ 32)
    {pc' : Nat} (hpc' : pc + 32 = pc' := by rw [Nat.add_assoc]) :
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let (v0, v1, v2) := rot3Get t0 t1 t2 rot
    let vx := getSReg cIn rx
    let vy := getSReg cIn ry
    ∃ u0 u1 u2 x13' x14' x15' : BitVec 32,
      let (nt0, nt1, nt2) := rot3Put u0 u1 u2 rot
      CoreExec ci cid (evs0 ++ ((cmacOps pc rx ry rot).map fun t => (BitVec.ofNat 32 t.1, .local)))
        c0 im0
        ⟨BitVec.ofNat 32 pc',
          ⟨sqC, sp, a4, a5, nt0, nt1, nt2, a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ im ∧
      u2.toNat ≤ v2.toNat + 2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat =
        v0.toNat + 2 ^ 32 * v1.toNat + 2 ^ 64 * v2.toNat + vx.toNat * vy.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have ⟨hd1, hd2⟩ := decodeSLBlock_append ci
    [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)]
    (let (c0, c1, c2) := rot3Regs rot
     [(pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
      (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
      (pc + 20, .bin .add c1 c1 .x15, 2), (pc + 22, .bin .add c2 c2 .x13, 2),
      (pc + 24, .bin .sltu .x14 c1 .x15, 4), (pc + 28, .bin .add c2 c2 .x14, 4)])
    8 pc (by simpa only [cmacOps, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] using hdec)
  have he1 := mulPair1314_exec ci cid rx ry hrx hry sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1
    x13 x14 x15 a6 a7 hd1 hload
  dsimp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero] at hd2
  have hs2 : (ci.decodeSLBlock (pc + 8) 8).isSome = true := by rw [hd2]; rfl
  have hg2 : (ci.decodeSLBlock (pc + 8) 8).get hs2 =
      (let (c0, c1, c2) := rot3Regs rot
       [(pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
        (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
        (pc + 20, .bin .add c1 c1 .x15, 2), (pc + 22, .bin .add c2 c2 .x13, 2),
        (pc + 24, .bin .sltu .x14 c1 .x15, 4), (pc + 28, .bin .add c2 c2 .x14, 4)]) := by simp [hd2]
  have hpcN : BitVec.ofNat 32 (pc + 8) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  change CoreExec ci cid _ cIn im
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1,
        getSReg cIn rx * getSReg cIn ry, Kraken.RISCV.rvMulhu (getSReg cIn rx) (getSReg cIn ry),
          x15⟩,
      a6, a7, false, none⟩ im at he1
  generalize hlo : getSReg cIn rx * getSReg cIn ry = lo at he1
  generalize hhi : Kraken.RISCV.rvMulhu (getSReg cIn rx) (getSReg cIn ry) = hi at he1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, lo, hi, x15⟩,
      a6, a7, false, none⟩
  rcases rot with ⟨_ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hp2 : SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 8) 8).get hs2) cMid im [] := by
      rw [hg2]; dsimp only [rot3Regs, cMid, SLBlockPre3, MiniPre3, execMini3]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    obtain ⟨he2, _, _, _⟩ := coreExec_of_sl ci cid (pc + 8) 8 hload rfl rfl rfl hs2 hp2
    rw [hg2] at he2
    dsimp only [rot3Regs, cMid, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get] at he2
    rw [hpcN, hpc'] at he2
    have hex := he0.trans (he1.trans he2)
    have har := sqr_cmac_arith (getSReg cIn rx) (getSReg cIn ry)
      (rot3Get t0 t1 t2 ⟨_, hn⟩).1 (rot3Get t0 t1 t2 ⟨_, hn⟩).2.1 (rot3Get t0 t1 t2 ⟨_, hn⟩).2.2 hc2
    dsimp only [rot3Get] at har
    rw [hlo, hhi] at har
    exact ⟨_, _, _, _, _, _, hex, har.1, har.2⟩)

/-- Generic `CMAC_FIRST` executor (`9` insns, `32` B): overwrites `c2` directly. -/
private theorem cmacFirst_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (rx ry : Kraken.RISCV.Reg) (rot : Fin 3)
    (hrx : rx = .x11 ∨ rx = .x12 ∨ rx = .x8 ∨ rx = .x9 ∨ rx = .x3 ∨ rx = .x4 ∨ rx = .x26 ∨ rx =
      .x27)
    (hry : ry = .x11 ∨ ry = .x12 ∨ ry = .x8 ∨ ry = .x9 ∨ ry = .x3 ∨ ry = .x4 ∨ ry = .x26 ∨ ry =
      .x27)
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    {evs0 : List (BitVec 32 × CommEvent)} {c0 : BioCoreState} {im0 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im)
    (hdec : ci.decodeSLBlock pc 9 = some (cmacFirstOps pc rx ry rot)) (hload : ci.Loaded im)
    {pc' : Nat} (hpc' : pc + 32 = pc' := by rw [Nat.add_assoc]) :
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let (v0, v1, _) := rot3Get t0 t1 t2 rot
    let vx := getSReg cIn rx
    let vy := getSReg cIn ry
    ∃ u0 u1 u2 x13' x14' x15' : BitVec 32,
      let (nt0, nt1, nt2) := rot3Put u0 u1 u2 rot
      CoreExec ci cid (evs0 ++ ((cmacFirstOps pc rx ry rot).map fun t => (BitVec.ofNat 32 t.1,
        .local)))
        c0 im0
        ⟨BitVec.ofNat 32 pc',
          ⟨sqC, sp, a4, a5, nt0, nt1, nt2, a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ im ∧
      u2.toNat ≤ 2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat =
        v0.toNat + 2 ^ 32 * v1.toNat + vx.toNat * vy.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have ⟨hd1, hd2⟩ := decodeSLBlock_append ci
    [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)]
    (let (c0, c1, c2) := rot3Regs rot
     [(pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
      (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
      (pc + 20, .bin .add c1 c1 .x15, 4), (pc + 24, .bin .sltu .x14 c1 .x15, 4),
      (pc + 28, .bin .add c2 .x13 .x14, 4)])
    7 pc (by simpa only [cmacFirstOps, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] using hdec)
  have he1 := mulPair1314_exec ci cid rx ry hrx hry sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1
    x13 x14 x15 a6 a7 hd1 hload
  dsimp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero] at hd2
  have hs2 : (ci.decodeSLBlock (pc + 8) 7).isSome = true := by rw [hd2]; rfl
  have hg2 : (ci.decodeSLBlock (pc + 8) 7).get hs2 =
      (let (c0, c1, c2) := rot3Regs rot
       [(pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
        (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
        (pc + 20, .bin .add c1 c1 .x15, 4), (pc + 24, .bin .sltu .x14 c1 .x15, 4),
        (pc + 28, .bin .add c2 .x13 .x14, 4)]) := by simp [hd2]
  have hpcN : BitVec.ofNat 32 (pc + 8) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  change CoreExec ci cid _ cIn im
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1,
        getSReg cIn rx * getSReg cIn ry, Kraken.RISCV.rvMulhu (getSReg cIn rx) (getSReg cIn ry),
          x15⟩,
      a6, a7, false, none⟩ im at he1
  generalize hlo : getSReg cIn rx * getSReg cIn ry = lo at he1
  generalize hhi : Kraken.RISCV.rvMulhu (getSReg cIn rx) (getSReg cIn ry) = hi at he1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, lo, hi, x15⟩,
      a6, a7, false, none⟩
  rcases rot with ⟨_ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hp2 : SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 8) 7).get hs2) cMid im [] := by
      rw [hg2]; dsimp only [rot3Regs, cMid, SLBlockPre3, MiniPre3, execMini3]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    obtain ⟨he2, _, _, _⟩ := coreExec_of_sl ci cid (pc + 8) 7 hload rfl rfl rfl hs2 hp2
    rw [hg2] at he2
    dsimp only [rot3Regs, cMid, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get] at he2
    rw [hpcN, hpc'] at he2
    have hex := he0.trans (he1.trans he2)
    have har := sqr_cmac_first_arith (getSReg cIn rx) (getSReg cIn ry)
      (rot3Get t0 t1 t2 ⟨_, hn⟩).1 (rot3Get t0 t1 t2 ⟨_, hn⟩).2.1
    dsimp only [rot3Get] at har
    rw [hlo, hhi] at har
    exact ⟨_, _, _, _, _, _, hex, har.1, har.2⟩)

/-- Generic `CMAC_NOC2` executor (`6` insns, `20` B). -/
private theorem cmacNoC2_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (rx ry : Kraken.RISCV.Reg) (rot : Fin 3)
    (hrx : rx = .x11 ∨ rx = .x12 ∨ rx = .x8 ∨ rx = .x9 ∨ rx = .x3 ∨ rx = .x4 ∨ rx = .x26 ∨ rx =
      .x27)
    (hry : ry = .x11 ∨ ry = .x12 ∨ ry = .x8 ∨ ry = .x9 ∨ ry = .x3 ∨ ry = .x4 ∨ ry = .x26 ∨ ry =
      .x27)
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    {evs0 : List (BitVec 32 × CommEvent)} {c0 : BioCoreState} {im0 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im)
    (hdec : ci.decodeSLBlock pc 6 = some (cmacNoC2Ops pc rx ry rot)) (hload : ci.Loaded im)
    (hlt : (rot3Get t0 t1 t2 rot).1.toNat + 2 ^ 32 * (rot3Get t0 t1 t2 rot).2.1.toNat +
      (getSReg ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ rx).toNat *
      (getSReg ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ry).toNat < 2 ^ 64)
    {pc' : Nat} (hpc' : pc + 20 = pc' := by rw [Nat.add_assoc]) :
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let (v0, v1, v2) := rot3Get t0 t1 t2 rot
    let vx := getSReg cIn rx
    let vy := getSReg cIn ry
    ∃ u0 u1 x13' x14' x15' : BitVec 32,
      let (nt0, nt1, nt2) := rot3Put u0 u1 v2 rot
      CoreExec ci cid (evs0 ++ ((cmacNoC2Ops pc rx ry rot).map fun t => (BitVec.ofNat 32 t.1,
        .local)))
        c0 im0
        ⟨BitVec.ofNat 32 pc',
          ⟨sqC, sp, a4, a5, nt0, nt1, nt2, a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ im ∧
      u0.toNat + 2 ^ 32 * u1.toNat = v0.toNat + 2 ^ 32 * v1.toNat + vx.toNat * vy.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have ⟨hd1, hd2⟩ := decodeSLBlock_append ci
    [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)]
    (let (c0, c1, _) := rot3Regs rot
     [(pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
      (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .add c1 c1 .x15, 4)])
    4 pc (by simpa only [cmacNoC2Ops, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] using hdec)
  have he1 := mulPair1314_exec ci cid rx ry hrx hry sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1
    x13 x14 x15 a6 a7 hd1 hload
  dsimp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero] at hd2
  have hs2 : (ci.decodeSLBlock (pc + 8) 4).isSome = true := by rw [hd2]; rfl
  have hg2 : (ci.decodeSLBlock (pc + 8) 4).get hs2 =
      (let (c0, c1, _) := rot3Regs rot
       [(pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
        (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .add c1 c1 .x15, 4)]) := by simp [hd2]
  have hpcN : BitVec.ofNat 32 (pc + 8) + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 20) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  change CoreExec ci cid _ cIn im
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1,
        getSReg cIn rx * getSReg cIn ry, Kraken.RISCV.rvMulhu (getSReg cIn rx) (getSReg cIn ry),
          x15⟩,
      a6, a7, false, none⟩ im at he1
  generalize hlo : getSReg cIn rx * getSReg cIn ry = lo at he1
  generalize hhi : Kraken.RISCV.rvMulhu (getSReg cIn rx) (getSReg cIn ry) = hi at he1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, lo, hi, x15⟩,
      a6, a7, false, none⟩
  rcases rot with ⟨_ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hp2 : SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 8) 4).get hs2) cMid im [] := by
      rw [hg2]; dsimp only [rot3Regs, cMid, SLBlockPre3, MiniPre3, execMini3]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
    obtain ⟨he2, _, _, _⟩ := coreExec_of_sl ci cid (pc + 8) 4 hload rfl rfl rfl hs2 hp2
    rw [hg2] at he2
    dsimp only [rot3Regs, cMid, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get] at he2
    rw [hpcN, hpc'] at he2
    have hex := he0.trans (he1.trans he2)
    have har := sqr_cmac_noc2_arith (getSReg cIn rx) (getSReg cIn ry)
      (rot3Get t0 t1 t2 ⟨_, hn⟩).1 (rot3Get t0 t1 t2 ⟨_, hn⟩).2.1 hlt
    dsimp only [rot3Get] at har
    rw [hlo, hhi] at har
    exact ⟨_, _, _, _, _, hex, har⟩)

/-- Generic `CMAC_C1Z` executor (`5` insns, `20` B). -/
private theorem cmacC1z_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (rx ry : Kraken.RISCV.Reg) (rot : Fin 3)
    (hrx : rx = .x11 ∨ rx = .x12 ∨ rx = .x8 ∨ rx = .x9 ∨ rx = .x3 ∨ rx = .x4 ∨ rx = .x26 ∨ rx =
      .x27)
    (hry : ry = .x11 ∨ ry = .x12 ∨ ry = .x8 ∨ ry = .x9 ∨ ry = .x3 ∨ ry = .x4 ∨ ry = .x26 ∨ ry =
      .x27)
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    {evs0 : List (BitVec 32 × CommEvent)} {c0 : BioCoreState} {im0 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im)
    (hdec : ci.decodeSLBlock pc 5 = some (cmacC1zOps pc rx ry rot)) (hload : ci.Loaded im)
    {pc' : Nat} (hpc' : pc + 20 = pc' := by rw [Nat.add_assoc]) :
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let (v0, _, v2) := rot3Get t0 t1 t2 rot
    let vx := getSReg cIn rx
    let vy := getSReg cIn ry
    ∃ u0 u1 x13' x14' x15' : BitVec 32,
      let (nt0, nt1, nt2) := rot3Put u0 u1 v2 rot
      CoreExec ci cid (evs0 ++ ((cmacC1zOps pc rx ry rot).map fun t => (BitVec.ofNat 32 t.1,
        .local)))
        c0 im0
        ⟨BitVec.ofNat 32 pc',
          ⟨sqC, sp, a4, a5, nt0, nt1, nt2, a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ im ∧
      u0.toNat + 2 ^ 32 * u1.toNat = v0.toNat + vx.toNat * vy.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have ⟨hd1, hd2⟩ := decodeSLBlock_append ci
    [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu (rot3Regs rot).2.1 rx ry, 4)]
    (let (c0, c1, _) := rot3Regs rot
     [(pc + 8, .bin .add c0 c0 .x13, 4), (pc + 12, .bin .sltu .x15 c0 .x13, 4),
      (pc + 16, .bin .add c1 c1 .x15, 4)])
    3 pc (by simpa only [cmacC1zOps, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] using hdec)
  dsimp only [List.length_cons, List.length_nil] at hd1
  dsimp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero] at hd2
  rw [show pc + (4 + 4) = pc + 8 by omega] at hd2
  have hpc8 : BitVec.ofNat 32 pc + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hpcN : BitVec.ofNat 32 (pc + 8) + 4#32 + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 20) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases rot with ⟨_ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hs1 : (ci.decodeSLBlock pc 2).isSome = true := by rw [hd1]; rfl
    have hg1 : (ci.decodeSLBlock pc 2).get hs1 =
        [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu (rot3Regs ⟨_, hn⟩).2.1 rx ry, 4)] := by
      simp only [hd1, Option.get_some]
    have hp1 : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 2).get hs1) cIn im [] := by
      rw [hg1]; dsimp only [rot3Regs, SLBlockPre3, MiniPre3, execMini3]
      exact ⟨trivial, trivial, trivial⟩
    obtain ⟨he1, _, _, _⟩ := coreExec_of_sl ci cid pc 2 hload rfl rfl rfl hs1 hp1
    rw [hg1] at he1
    dsimp only [rot3Regs, evalSLBlock3, execMini3, evalBinOp] at he1
    simp only [setSReg_pc_get, getSReg_setSReg_x13_aLimb _ _ rx hrx,
      getSReg_setSReg_x13_aLimb _ _ ry hry] at he1
    dsimp only [setSReg, BioRegs.set, cIn] at he1
    rw [hpc8] at he1
    have hs2 : (ci.decodeSLBlock (pc + 8) 3).isSome = true := by rw [hd2]; rfl
    have hg2 : (ci.decodeSLBlock (pc + 8) 3).get hs2 =
        (let (c0, c1, _) := rot3Regs ⟨_, hn⟩
         [(pc + 8, .bin .add c0 c0 .x13, 4), (pc + 12, .bin .sltu .x15 c0 .x13, 4),
          (pc + 16, .bin .add c1 c1 .x15, 4)]) := by simp only [hd2, Option.get_some]
    generalize hlo : getSReg ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ rx * getSReg ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ry = lo at he1
    generalize hhi : Kraken.RISCV.rvMulhu (getSReg ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ rx) (getSReg ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ry) = hi at he1
    have hp2 : ∀ cM, SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 8) 3).get hs2) cM im [] := by
      intro cM; rw [hg2]; dsimp only [rot3Regs, SLBlockPre3, MiniPre3, execMini3]
      exact ⟨trivial, trivial, trivial, trivial⟩
    have hRun2 : ∀ {es cA cM}, CoreExec ci cid es cA im cM im → cM.trapped = false →
        cM.pendingWb = none → cM.pc = BitVec.ofNat 32 (pc + 8) → _ :=
      fun {_ _ cM} _ hnt hnp hpc => coreExec_of_sl ci cid (pc + 8) 3 hload hnt hnp hpc hs2 (hp2 cM)
    obtain ⟨he2, _, _, _⟩ := hRun2 he1 rfl rfl rfl
    rw [hg2] at he2
    dsimp only [rot3Regs, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get] at he2
    rw [hpcN, hpc'] at he2
    have hex := he0.trans (he1.trans he2)
    have har := sqr_cmac_c1z_arith (getSReg cIn rx) (getSReg cIn ry) (rot3Get t0 t1 t2 ⟨_, hn⟩).1
    dsimp only [rot3Get] at har
    rw [hlo, hhi] at har
    exact ⟨_, _, _, _, _, hex, har⟩)

/-- Generic `FIN_ODD` executor (`7` insns, `20` B). -/
private theorem finOdd_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc off : Nat} (rot : Fin 3)
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    {evs0 : List (BitVec 32 × CommEvent)} {c0 : BioCoreState} {im0 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im)
    (hdec : ci.decodeSLBlock pc 7 = some (finOddOps pc off rot))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hload : ci.Loaded im) (hspOff : ci.isStackAddr (sp + BitVec.ofNat 32 off))
    (hdbl : dbl.toNat ≤ 1)
    {pc' : Nat} (hpc' : pc + 20 = pc' := by rw [Nat.add_assoc]) :
    let (v0, v1, v2) := rot3Get t0 t1 t2 rot
    ∃ out sqC' dbl' x13' x14' x15' : BitVec 32,
      let im' := im.writeWord ((sp + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (nt0, nt1, nt2) := rot3Put out v1 v2 rot
      CoreExec ci cid (evs0 ++ ((finOddOps pc off rot).map fun t => (BitVec.ofNat 32 t.1, .local)))
        c0 im0
        ⟨BitVec.ofNat 32 pc',
          ⟨sqC', sp, a4, a5, nt0, nt1, nt2, a2, a3, dbl', a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ im' ∧
      ci.Loaded im' ∧ dbl'.toNat ≤ 1 ∧ sqC'.toNat ≤ 1 ∧
      out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) = 2 * v0.toNat + dbl.toNat + sqC.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have hs : (ci.decodeSLBlock pc 7).isSome = true := by rw [hdec]; rfl
  have hg : (ci.decodeSLBlock pc 7).get hs = finOddOps pc off rot := by simp [hdec]
  have hpcN : BitVec.ofNat 32 pc + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 20) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases rot with ⟨_ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hp : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 7).get hs) cIn im [] := by
      rw [hg]; dsimp only [finOddOps, rot3Regs, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg,
        getSReg, evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hoff]; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hspOff, trivial⟩
    obtain ⟨hex, hld, _, _⟩ := coreExec_of_sl ci cid pc 7 hload rfl rfl rfl hs hp
    rw [hg] at hex hld
    dsimp only [finOddOps, rot3Regs, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at hex hld
    simp only [hoff, show (1 : Int64).toBitVec.toNat = 1 from rfl,
      show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add] at hex hld
    rw [hpcN, hpc'] at hex
    have har := sqr_fin_odd_arith (rot3Get t0 t1 t2 ⟨_, hn⟩).1 dbl sqC hdbl
    dsimp only [rot3Get] at har
    exact ⟨_, _, _, _, _, _, he0.trans hex, hld, har.1, har.2.1, har.2.2⟩)

/-- Generic `FIN_EVEN` executor (`13` insns, `40` B). -/
private theorem finEven_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc off : Nat}
    (ai : Kraken.RISCV.Reg) (rot : Fin 3)
    (hai : ai = .x11 ∨ ai = .x12 ∨ ai = .x8 ∨ ai = .x9 ∨ ai = .x3 ∨ ai = .x4 ∨ ai = .x26 ∨ ai =
      .x27)
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    {evs0 : List (BitVec 32 × CommEvent)} {c0 : BioCoreState} {im0 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im)
    (hdec : ci.decodeSLBlock pc 13 = some (finEvenOps pc off ai rot))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hload : ci.Loaded im) (hspOff : ci.isStackAddr (sp + BitVec.ofNat 32 off))
    (hdbl : dbl.toNat ≤ 1) (hsq : sqC.toNat ≤ 1)
    {pc' : Nat} (hpc' : pc + 40 = pc' := by rw [Nat.add_assoc]) :
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let (v0, v1, v2) := rot3Get t0 t1 t2 rot
    let vai := getSReg cIn ai
    ∃ out sqC' dbl' c0' x13' x14' x15' : BitVec 32,
      let im' := im.writeWord ((sp + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (nt0, nt1, nt2) := rot3Put c0' v1 v2 rot
      CoreExec ci cid (evs0 ++ ((finEvenOps pc off ai rot).map fun t => (BitVec.ofNat 32 t.1,
        .local)))
        c0 im0
        ⟨BitVec.ofNat 32 pc',
          ⟨sqC', sp, a4, a5, nt0, nt1, nt2, a2, a3, dbl', a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ im' ∧
      ci.Loaded im' ∧ dbl'.toNat ≤ 1 ∧
      out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) =
        vai.toNat * vai.toNat + 2 * v0.toNat + dbl.toNat + sqC.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
      a6, a7, false, none⟩
  have ⟨hd1, hd2⟩ := decodeSLBlock_append ci
    [(pc, .bin .mul .x14 ai ai, 4), (pc + 4, .bin .mulhu .x15 ai ai, 4)]
    (let (c0, _, _) := rot3Regs rot
     [(pc + 8, .imm .srli .x13 c0 31, 4), (pc + 12, .imm .slli c0 c0 1, 2),
      (pc + 14, .bin .add c0 c0 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
      (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
      (pc + 24, .bin .add .x14 .x14 c0, 2), (pc + 26, .sw .x14 .x2 (Int64.ofNat off), 2),
      (pc + 28, .bin .sltu c0 .x14 c0, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
      (pc + 36, .bin .add .x1 .x1 c0, 4)])
    11 pc (by simpa only [finEvenOps, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] using hdec)
  dsimp only [List.length_cons, List.length_nil] at hd1
  dsimp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero] at hd2
  rw [show pc + (4 + 4) = pc + 8 by omega] at hd2
  have hs1 : (ci.decodeSLBlock pc 2).isSome = true := by rw [hd1]; rfl
  have hg1 : (ci.decodeSLBlock pc 2).get hs1 =
      [(pc, .bin .mul .x14 ai ai, 4), (pc + 4, .bin .mulhu .x15 ai ai, 4)] := by simp [hd1]
  have hp1 : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 2).get hs1) cIn im [] := by
    rw [hg1]; dsimp only [SLBlockPre3, MiniPre3, execMini3]; exact ⟨trivial, trivial, trivial⟩
  obtain ⟨he1, _, _, _⟩ := coreExec_of_sl ci cid pc 2 hload rfl rfl rfl hs1 hp1
  rw [hg1] at he1
  dsimp only [evalSLBlock3, execMini3, evalBinOp] at he1
  simp only [setSReg_pc_get, getSReg_setSReg_x14_aLimb _ _ ai hai] at he1
  dsimp only [setSReg, BioRegs.set, cIn] at he1
  have hpc8 : BitVec.ofNat 32 pc + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpc8] at he1
  change CoreExec ci cid _ cIn im
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1,
        x13, getSReg cIn ai * getSReg cIn ai,
          Kraken.RISCV.rvMulhu (getSReg cIn ai) (getSReg cIn ai)⟩,
      a6, a7, false, none⟩ im at he1
  generalize hlo : getSReg cIn ai * getSReg cIn ai = lo at he1
  generalize hhi : Kraken.RISCV.rvMulhu (getSReg cIn ai) (getSReg cIn ai) = hi at he1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 8),
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, lo, hi⟩,
      a6, a7, false, none⟩
  have hs2 : (ci.decodeSLBlock (pc + 8) 11).isSome = true := by rw [hd2]; rfl
  have hg2 : (ci.decodeSLBlock (pc + 8) 11).get hs2 =
      (let (c0, _, _) := rot3Regs rot
       [(pc + 8, .imm .srli .x13 c0 31, 4), (pc + 12, .imm .slli c0 c0 1, 2),
        (pc + 14, .bin .add c0 c0 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
        (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
        (pc + 24, .bin .add .x14 .x14 c0, 2), (pc + 26, .sw .x14 .x2 (Int64.ofNat off), 2),
        (pc + 28, .bin .sltu c0 .x14 c0, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
        (pc + 36, .bin .add .x1 .x1 c0, 4)]) := by simp [hd2]
  have hpcN : BitVec.ofNat 32 (pc + 8) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 + 4#32 + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 40) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases rot with ⟨_ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hp2 : SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 8) 11).get hs2) cMid im [] := by
      rw [hg2]; dsimp only [rot3Regs, cMid, SLBlockPre3, MiniPre3, execMini3, setSReg,
        getSReg, evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hoff]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hspOff, trivial,
        trivial, trivial, trivial⟩
    obtain ⟨he2, hld, _, _⟩ := coreExec_of_sl ci cid (pc + 8) 11 hload rfl rfl rfl hs2 hp2
    rw [hg2] at he2 hld
    dsimp only [rot3Regs, cMid, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at he2 hld
    simp only [hoff, show (1 : Int64).toBitVec.toNat = 1 from rfl,
      show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add] at he2 hld
    rw [hpcN, hpc'] at he2
    have hex := he0.trans (he1.trans he2)
    have har := sqr_fin_even_arith (getSReg cIn ai) (rot3Get t0 t1 t2 ⟨_, hn⟩).1 dbl sqC hdbl hsq
    dsimp only [rot3Get] at har
    rw [hlo, hhi] at har
    exact ⟨_, _, _, _, _, _, _, hex, hld, har.1, har.2⟩)

/-! ## 3. Decode Certificates & Event Traces for Generic `fe_sqr_reg` -/

private structure SqrDec0to4 (ci : CoreImg) (pc : Nat) (frameNeg : Int64) : Prop where
  pro : ci.decodeSLBlock pc 10 = some (sqrProOps pc frameNeg)
  c1f : ci.decodeSLBlock (pc + 32) 7 = some (finOddOps (pc + 32) 4 ⟨0, by decide⟩)
  c2m : ci.decodeSLBlock (pc + 52) 6 = some (cmacNoC2Ops (pc + 52) .x11 .x8 ⟨1, by decide⟩)
  c2f : ci.decodeSLBlock (pc + 72) 13 = some (finEvenOps (pc + 72) 8 .x12 ⟨1, by decide⟩)
  c3m0 : ci.decodeSLBlock (pc + 112) 5 = some (cmacC1zOps (pc + 112) .x11 .x9 ⟨2, by decide⟩)
  c3m1 : ci.decodeSLBlock (pc + 132) 9 = some (cmacFirstOps (pc + 132) .x12 .x8 ⟨2, by decide⟩)
  c3f : ci.decodeSLBlock (pc + 164) 7 = some (finOddOps (pc + 164) 12 ⟨2, by decide⟩)
  c4m0 : ci.decodeSLBlock (pc + 184) 9 = some (cmacFirstOps (pc + 184) .x11 .x3 ⟨0, by decide⟩)
  c4m1 : ci.decodeSLBlock (pc + 216) 10 = some (cmacOps (pc + 216) .x12 .x9 ⟨0, by decide⟩)
  c4f : ci.decodeSLBlock (pc + 248) 13 = some (finEvenOps (pc + 248) 16 .x8 ⟨0, by decide⟩)

private structure SqrDec5to9 (ci : CoreImg) (pc : Nat) : Prop where
  c5m0 : ci.decodeSLBlock (pc + 288) 9 = some (cmacFirstOps (pc + 288) .x11 .x4 ⟨1, by decide⟩)
  c5m1 : ci.decodeSLBlock (pc + 320) 10 = some (cmacOps (pc + 320) .x12 .x3 ⟨1, by decide⟩)
  c5m2 : ci.decodeSLBlock (pc + 352) 10 = some (cmacOps (pc + 352) .x8 .x9 ⟨1, by decide⟩)
  c5f : ci.decodeSLBlock (pc + 384) 7 = some (finOddOps (pc + 384) 20 ⟨1, by decide⟩)
  c6m0 : ci.decodeSLBlock (pc + 404) 9 = some (cmacFirstOps (pc + 404) .x11 .x26 ⟨2, by decide⟩)
  c6m1 : ci.decodeSLBlock (pc + 436) 10 = some (cmacOps (pc + 436) .x12 .x4 ⟨2, by decide⟩)
  c6m2 : ci.decodeSLBlock (pc + 468) 10 = some (cmacOps (pc + 468) .x8 .x3 ⟨2, by decide⟩)
  c6f : ci.decodeSLBlock (pc + 500) 13 = some (finEvenOps (pc + 500) 24 .x9 ⟨2, by decide⟩)
  c7m0 : ci.decodeSLBlock (pc + 540) 9 = some (cmacFirstOps (pc + 540) .x11 .x27 ⟨0, by decide⟩)
  c7m1 : ci.decodeSLBlock (pc + 572) 10 = some (cmacOps (pc + 572) .x12 .x26 ⟨0, by decide⟩)
  c7m2 : ci.decodeSLBlock (pc + 604) 10 = some (cmacOps (pc + 604) .x8 .x4 ⟨0, by decide⟩)
  c7m3 : ci.decodeSLBlock (pc + 636) 10 = some (cmacOps (pc + 636) .x9 .x3 ⟨0, by decide⟩)
  c7f : ci.decodeSLBlock (pc + 668) 7 = some (finOddOps (pc + 668) 28 ⟨0, by decide⟩)
  c8m0 : ci.decodeSLBlock (pc + 688) 9 = some (cmacFirstOps (pc + 688) .x12 .x27 ⟨1, by decide⟩)
  c8m1 : ci.decodeSLBlock (pc + 720) 10 = some (cmacOps (pc + 720) .x8 .x26 ⟨1, by decide⟩)
  c8m2 : ci.decodeSLBlock (pc + 752) 10 = some (cmacOps (pc + 752) .x9 .x4 ⟨1, by decide⟩)
  c8f : ci.decodeSLBlock (pc + 784) 13 = some (finEvenOps (pc + 784) 32 .x3 ⟨1, by decide⟩)
  c9m0 : ci.decodeSLBlock (pc + 824) 9 = some (cmacFirstOps (pc + 824) .x8 .x27 ⟨2, by decide⟩)
  c9m1 : ci.decodeSLBlock (pc + 856) 10 = some (cmacOps (pc + 856) .x9 .x26 ⟨2, by decide⟩)
  c9m2 : ci.decodeSLBlock (pc + 888) 10 = some (cmacOps (pc + 888) .x3 .x4 ⟨2, by decide⟩)
  c9f : ci.decodeSLBlock (pc + 920) 7 = some (finOddOps (pc + 920) 36 ⟨2, by decide⟩)

private structure SqrDec10to15 (ci : CoreImg) (pc : Nat) (jalOff : Int64) : Prop where
  c10m0 : ci.decodeSLBlock (pc + 940) 9 = some (cmacFirstOps (pc + 940) .x9 .x27 ⟨0, by decide⟩)
  c10m1 : ci.decodeSLBlock (pc + 972) 10 = some (cmacOps (pc + 972) .x3 .x26 ⟨0, by decide⟩)
  c10f : ci.decodeSLBlock (pc + 1004) 13 = some (finEvenOps (pc + 1004) 40 .x4 ⟨0, by decide⟩)
  c11m0 : ci.decodeSLBlock (pc + 1044) 9 = some (cmacFirstOps (pc + 1044) .x3 .x27 ⟨1, by decide⟩)
  c11m1 : ci.decodeSLBlock (pc + 1076) 10 = some (cmacOps (pc + 1076) .x4 .x26 ⟨1, by decide⟩)
  c11f : ci.decodeSLBlock (pc + 1108) 7 = some (finOddOps (pc + 1108) 44 ⟨1, by decide⟩)
  c12m0 : ci.decodeSLBlock (pc + 1128) 6 = some (cmacNoC2Ops (pc + 1128) .x4 .x27 ⟨2, by decide⟩)
  c12f : ci.decodeSLBlock (pc + 1148) 13 = some (sqrTail12Ops (pc + 1148))
  c13m0 : ci.decodeSLBlock (pc + 1188) 5 = some (cmacC1zOps (pc + 1188) .x26 .x27 ⟨0, by decide⟩)
  c13f : ci.decodeSLBlock (pc + 1208) 7 = some (sqrTail13Ops (pc + 1208))
  c14f : ci.decodeSLBlock (pc + 1228) 18 = some (sqrTail14Ops (pc + 1228))
  jal : ci.checkJalAt (pc + 1280) .x0 jalOff 2 = true

@[expose] public section

def locEvs (pcs : List Nat) : List (BitVec 32 × CommEvent) :=
  pcs.map fun p => (BitVec.ofNat 32 p, .local)

def sqrCols0to4Evs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  locEvs [pc, pc + 4, pc + 6, pc + 8, pc + 12, pc + 16, pc + 18, pc + 20, pc + 24, pc + 28,
    pc + 32, pc + 36, pc + 38, pc + 40, pc + 42, pc + 44, pc + 48,
    pc + 52, pc + 56, pc + 60, pc + 62, pc + 64, pc + 68,
    pc + 72, pc + 76, pc + 80, pc + 84, pc + 86, pc + 88, pc + 90, pc + 92, pc + 96, pc + 98,
    pc + 100, pc + 104, pc + 108,
    pc + 112, pc + 116, pc + 120, pc + 124, pc + 128,
    pc + 132, pc + 136, pc + 140, pc + 142, pc + 144, pc + 148, pc + 152, pc + 156, pc + 160,
    pc + 164, pc + 168, pc + 170, pc + 172, pc + 174, pc + 176, pc + 180,
    pc + 184, pc + 188, pc + 192, pc + 194, pc + 196, pc + 200, pc + 204, pc + 208, pc + 212,
    pc + 216, pc + 220, pc + 224, pc + 226, pc + 228, pc + 232, pc + 236, pc + 238, pc + 240,
    pc + 244,
    pc + 248, pc + 252, pc + 256, pc + 260, pc + 262, pc + 264, pc + 266, pc + 268, pc + 272,
    pc + 274, pc + 276, pc + 280, pc + 284]

def sqrCols5to9Evs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  locEvs [pc + 288, pc + 292, pc + 296, pc + 298, pc + 300, pc + 304, pc + 308, pc + 312, pc + 316,
    pc + 320, pc + 324, pc + 328, pc + 330, pc + 332, pc + 336, pc + 340, pc + 342, pc + 344,
    pc + 348,
    pc + 352, pc + 356, pc + 360, pc + 362, pc + 364, pc + 368, pc + 372, pc + 374, pc + 376,
    pc + 380,
    pc + 384, pc + 388, pc + 390, pc + 392, pc + 394, pc + 396, pc + 400,
    pc + 404, pc + 408, pc + 412, pc + 414, pc + 416, pc + 420, pc + 424, pc + 428, pc + 432,
    pc + 436, pc + 440, pc + 444, pc + 446, pc + 448, pc + 452, pc + 456, pc + 458, pc + 460,
    pc + 464,
    pc + 468, pc + 472, pc + 476, pc + 478, pc + 480, pc + 484, pc + 488, pc + 490, pc + 492,
    pc + 496,
    pc + 500, pc + 504, pc + 508, pc + 512, pc + 514, pc + 516, pc + 518, pc + 520, pc + 524,
    pc + 526, pc + 528, pc + 532, pc + 536,
    pc + 540, pc + 544, pc + 548, pc + 550, pc + 552, pc + 556, pc + 560, pc + 564, pc + 568,
    pc + 572, pc + 576, pc + 580, pc + 582, pc + 584, pc + 588, pc + 592, pc + 594, pc + 596,
    pc + 600,
    pc + 604, pc + 608, pc + 612, pc + 614, pc + 616, pc + 620, pc + 624, pc + 626, pc + 628,
    pc + 632,
    pc + 636, pc + 640, pc + 644, pc + 646, pc + 648, pc + 652, pc + 656, pc + 658, pc + 660,
    pc + 664,
    pc + 668, pc + 672, pc + 674, pc + 676, pc + 678, pc + 680, pc + 684,
    pc + 688, pc + 692, pc + 696, pc + 698, pc + 700, pc + 704, pc + 708, pc + 712, pc + 716,
    pc + 720, pc + 724, pc + 728, pc + 730, pc + 732, pc + 736, pc + 740, pc + 742, pc + 744,
    pc + 748,
    pc + 752, pc + 756, pc + 760, pc + 762, pc + 764, pc + 768, pc + 772, pc + 774, pc + 776,
    pc + 780,
    pc + 784, pc + 788, pc + 792, pc + 796, pc + 798, pc + 800, pc + 802, pc + 804, pc + 808,
    pc + 810, pc + 812, pc + 816, pc + 820,
    pc + 824, pc + 828, pc + 832, pc + 834, pc + 836, pc + 840, pc + 844, pc + 848, pc + 852,
    pc + 856, pc + 860, pc + 864, pc + 866, pc + 868, pc + 872, pc + 876, pc + 878, pc + 880,
    pc + 884,
    pc + 888, pc + 892, pc + 896, pc + 898, pc + 900, pc + 904, pc + 908, pc + 910, pc + 912,
    pc + 916,
    pc + 920, pc + 924, pc + 926, pc + 928, pc + 930, pc + 932, pc + 936]

def sqrCols10to15Evs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  locEvs [pc + 940, pc + 944, pc + 948, pc + 950, pc + 952, pc + 956, pc + 960, pc + 964, pc + 968,
    pc + 972, pc + 976, pc + 980, pc + 982, pc + 984, pc + 988, pc + 992, pc + 994, pc + 996,
    pc + 1000,
    pc + 1004, pc + 1008, pc + 1012, pc + 1016, pc + 1018, pc + 1020, pc + 1022, pc + 1024,
    pc + 1028, pc + 1030, pc + 1032, pc + 1036, pc + 1040,
    pc + 1044, pc + 1048, pc + 1052, pc + 1054, pc + 1056, pc + 1060, pc + 1064, pc + 1068,
    pc + 1072,
    pc + 1076, pc + 1080, pc + 1084, pc + 1086, pc + 1088, pc + 1092, pc + 1096, pc + 1098,
    pc + 1100, pc + 1104,
    pc + 1108, pc + 1112, pc + 1114, pc + 1116, pc + 1118, pc + 1120, pc + 1124,
    pc + 1128, pc + 1132, pc + 1136, pc + 1138, pc + 1140, pc + 1144,
    pc + 1148, pc + 1152, pc + 1156, pc + 1160, pc + 1162, pc + 1164, pc + 1166, pc + 1168,
    pc + 1172, pc + 1174, pc + 1176, pc + 1180, pc + 1184,
    pc + 1188, pc + 1192, pc + 1196, pc + 1200, pc + 1204,
    pc + 1208, pc + 1212, pc + 1214, pc + 1216, pc + 1218, pc + 1220, pc + 1224,
    pc + 1228, pc + 1232, pc + 1236, pc + 1240, pc + 1242, pc + 1244, pc + 1246, pc + 1248,
    pc + 1252, pc + 1254, pc + 1256, pc + 1260, pc + 1264, pc + 1268, pc + 1272, pc + 1274,
    pc + 1276, pc + 1278]

def feSqrRegEvs (pc redPc : Nat) : List (BitVec 32 × CommEvent) :=
  sqrCols0to4Evs pc ++ sqrCols5to9Evs pc ++ sqrCols10to15Evs pc ++
    [(BitVec.ofNat 32 (pc + 1280), .local)] ++ reduce512Evs redPc

def c0FeSqrEvs : List (BitVec 32 × CommEvent) :=
  locEvs [0x0598, 0x059a, 0x059c, 0x059e, 0x05a0, 0x05a4, 0x05a8, 0x05ac, 0x05ae] ++
    feSqrRegEvs 0x05b0 0x0494

end

/-! ## 4. Three-Stage Generic Column Proofs (`Cols 0..4`, `Cols 5..9`, `Cols 10..15`) -/

private theorem locEvs_append (a b : List Nat) :
    locEvs a ++ locEvs b = locEvs (a ++ b) := by
  simp [locEvs]

private theorem locEvs_nil_append (a : List Nat) :
    ([] : List (BitVec 32 × CommEvent)) ++ locEvs a = locEvs a := rfl

private theorem cmacOps_evs (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    (cmacOps pc rx ry rot).map (fun t => (BitVec.ofNat 32 t.1, CommEvent.local)) =
      locEvs [pc, pc + 4, pc + 8, pc + 10, pc + 12, pc + 16, pc + 20, pc + 22, pc + 24, pc + 28] :=
        rfl

private theorem cmacFirstOps_evs (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    (cmacFirstOps pc rx ry rot).map (fun t => (BitVec.ofNat 32 t.1, CommEvent.local)) =
      locEvs [pc, pc + 4, pc + 8, pc + 10, pc + 12, pc + 16, pc + 20, pc + 24, pc + 28] := rfl

private theorem cmacNoC2Ops_evs (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    (cmacNoC2Ops pc rx ry rot).map (fun t => (BitVec.ofNat 32 t.1, CommEvent.local)) =
      locEvs [pc, pc + 4, pc + 8, pc + 10, pc + 12, pc + 16] := rfl

private theorem cmacC1zOps_evs (pc : Nat) (rx ry : Kraken.RISCV.Reg) (rot : Fin 3) :
    (cmacC1zOps pc rx ry rot).map (fun t => (BitVec.ofNat 32 t.1, CommEvent.local)) =
      locEvs [pc, pc + 4, pc + 8, pc + 12, pc + 16] := rfl

private theorem finOddOps_evs (pc off : Nat) (rot : Fin 3) :
    (finOddOps pc off rot).map (fun t => (BitVec.ofNat 32 t.1, CommEvent.local)) =
      locEvs [pc, pc + 4, pc + 6, pc + 8, pc + 10, pc + 12, pc + 16] := rfl

private theorem finEvenOps_evs (pc off : Nat) (ai : Kraken.RISCV.Reg) (rot : Fin 3) :
    (finEvenOps pc off ai rot).map (fun t => (BitVec.ofNat 32 t.1, CommEvent.local)) =
      locEvs [pc, pc + 4, pc + 8, pc + 12, pc + 14, pc + 16, pc + 18, pc + 20, pc + 24,
        pc + 26, pc + 28, pc + 32, pc + 36] := rfl

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {evs1 : List (BitVec 32 × CommEvent)} (evs2 : List (BitVec 32 × CommEvent))
    {c1 c2 : BioCoreState} {im1 im2 : Imem}
    (h : CoreExec ci cid evs1 c1 im1 c2 im2) (heq : evs1 = evs2) :
    CoreExec ci cid evs2 c1 im1 c2 im2 := heq ▸ h

private theorem sqr_coreExec_of_sl_eq (ci : CoreImg) (cid : CoreId) (pc n : Nat)
    (ops : List (Nat × MiniOp3 × Nat))
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hdec : ci.decodeSLBlock pc n = some ops)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 ci cid ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 cid ops c im inVals
    CoreExec ci cid evs c im c' im' ∧ ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (ci.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (ci.decodeSLBlock pc n).get hs = ops := by simp only [hdec, Option.get_some]
  have h := coreExec_of_sl ci cid pc n hload hnt hnp hpc hs (hg.symm ▸ hpre)
  simpa only [hg] using h

private theorem bv32_prod_bound (x y : BitVec 32) :
    x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)

private theorem sqr_cols0to4_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc frameSz : Nat}
    {frameNeg : Int64} (hdec : SqrDec0to4 ci pc frameNeg)
    (hfn : frameNeg.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - frameSz))
    (hfs : 56 ≤ frameSz ∧ frameSz ≤ 60 ∧ frameSz % 4 = 0)
    {ra sp a4 a5 t0 t1 t2 a2 a3 out a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hload : ci.Loaded im)
    (hspLo : 4 * ci.stackBaseWord + frameSz ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0) :
    let sp' := sp + BitVec.ofNat 32 (2 ^ 32 - frameSz)
    ∃ T0 T1 T2 T3 T4 sqC4 dbl4 c1 c2 : BitVec 32,
      let im' := ((((((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
        ((sp' + 52#32).extractLsb' 2 10) out).writeWord (sp'.extractLsb' 2 10) T0).writeWord
        ((sp' + 4#32).extractLsb' 2 10) T1).writeWord
        ((sp' + 8#32).extractLsb' 2 10) T2).writeWord
        ((sp' + 12#32).extractLsb' 2 10) T3).writeWord
        ((sp' + 16#32).extractLsb' 2 10) T4
      ∃ st',
        CoreExec ci cid (sqrCols0to4Evs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a4, a5, t0, t1, t2, a2, a3, out, a0, a1, x13, x14, x15⟩,
            a6, a7, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 288) ∧
        st'.regs.X1 = sqC4 ∧ st'.regs.X2 = sp' ∧ st'.regs.X3 = a4 ∧ st'.regs.X4 = a5 ∧
        st'.regs.X6 = c1 ∧ st'.regs.X7 = c2 ∧ st'.regs.X8 = a2 ∧ st'.regs.X9 = a3 ∧
        st'.regs.X10 = dbl4 ∧ st'.regs.X11 = a0 ∧ st'.regs.X12 = a1 ∧
        st'.gpioMask = a6 ∧ st'.eventMask = a7 ∧
        dbl4.toNat ≤ 1 ∧ c2.toNat ≤ 4 ∧
        ∃ k0 k1 k2 k3 w1 w2 w3,
          T0.toNat + 2 ^ 32 * k0 = a0.toNat * a0.toNat ∧
          T1.toNat + 2 ^ 32 * (k1 + 2 * w1) = 2 * (a0.toNat * a1.toNat) + k0 ∧
          T2.toNat + 2 ^ 32 * (k2 + 2 * w2) = a1.toNat * a1.toNat + 2 * (a0.toNat * a2.toNat) +
            k1 + 2 * w1 ∧
          T3.toNat + 2 ^ 32 * (k3 + 2 * w3) =
            2 * (a0.toNat * a3.toNat + a1.toNat * a2.toNat) + k2 + 2 * w2 ∧
          T4.toNat + 2 ^ 32 * (dbl4.toNat + sqC4.toNat + 2 * (c1.toNat + 2 ^ 32 * c2.toNat)) =
            a2.toNat * a2.toNat + 2 * (a0.toNat * a4.toNat + a1.toNat * a3.toNat) +
            k3 + 2 * w3 := by
  let sp' := sp + BitVec.ofNat 32 (2 ^ 32 - frameSz)
  have hsp'N : sp'.toNat = sp.toNat - frameSz := addr_sub_toNat (by omega) (by omega) (by omega)
  have hStk : ∀ off : Nat, off + 4 ≤ frameSz → off % 4 = 0 →
      ci.isStackAddr (sp' + BitVec.ofNat 32 off) := fun off ho hm =>
    isStackAddr_of_bounds (by rw [addr_add_toNat (by omega), hsp'N]; omega)
      (by rw [addr_add_toNat (by omega), hsp'N]; omega)
      (by rw [addr_add_toNat (by omega), hsp'N]; omega)
  -- Prologue (10 insns, 32 B)
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨ra, sp, a4, a5, t0, t1, t2, a2, a3, out, a0, a1, x13, x14, x15⟩, a6, a7, false, none⟩
  have hsP : (ci.decodeSLBlock pc 10).isSome = true := by rw [hdec.pro]; rfl
  have hgP : (ci.decodeSLBlock pc 10).get hsP = sqrProOps pc frameNeg := by simp [hdec.pro]
  have hpP : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 10).get hsP) cIn im [] := by
    rw [hgP]; dsimp only [sqrProOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [hfn, show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
      show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl]
    exact ⟨trivial, hStk 48 (by omega) (by omega), hStk 52 (by omega) (by omega), trivial,
      trivial, hStk 0 (by omega) (by omega), trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨heP, hldP, _, _⟩ := coreExec_of_sl ci cid pc 10 hload rfl rfl rfl hsP hpP
  rw [hgP] at heP hldP
  dsimp only [sqrProOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP hldP
  rw [hfn] at heP hldP
  have hpcP : BitVec.ofNat 32 pc + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 +
      4#32 = BitVec.ofNat 32 (pc + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl, BitVec.add_zero] at heP hldP
  rw [hpcP] at heP
  have heP' := coreExec_castEvs
    (locEvs [pc, pc + 4, pc + 6, pc + 8, pc + 12, pc + 16, pc + 18, pc + 20, pc + 24, pc + 28])
    heP (by simp only [locEvs, List.map])
  clear heP
  have hmul0 := bv32_mul_mulhu_eq a0 a0
  have hmul01 := bv32_mul_mulhu_eq a0 a1
  -- Col 1: finOdd 4 rot0
  obtain ⟨T1, sqC1, dbl1, _, _, _, he1, hld1, hd1, hsq1, har1⟩ :=
    finOdd_exec ci cid ⟨0, by decide⟩ heP' hdec.c1f rfl hldP (hStk 4 (by omega) (by omega))
      (by simp only [BitVec.toNat_zero]; omega) (pc' := pc + 52)
  clear heP'
  -- Col 2: cmacNoC2 a0 a2 rot1, finEven 8 a1 rot1
  obtain ⟨u0_2, u1_2, _, _, _, he2m, har2m⟩ :=
    cmacNoC2_exec ci cid .x11 .x8 ⟨1, by decide⟩ (by simp) (by simp) he1 hdec.c2m hld1 (by
        dsimp only [rot3Get, getSReg, BioRegs.get]
        have h1 := bv32_prod_bound a0 a2; have h2 := (Kraken.RISCV.rvMulhu a0 a1).isLt
        simp only [BitVec.toNat_zero]; omega) (pc' := pc + 72)
  clear he1
  obtain ⟨T2, sqC2, dbl2, c0_2, _, _, _, he2, hld2, hd2, har2⟩ :=
    finEven_exec ci cid .x12 ⟨1, by decide⟩ (by simp) he2m hdec.c2f rfl hld1
      (hStk 8 (by omega) (by omega)) hd1 hsq1 (pc' := pc + 112)
  clear he2m
  -- Col 3: cmacC1z a0 a3 rot2, cmacFirst a1 a2 rot2, finOdd 12 rot2
  obtain ⟨u0_3a, u1_3a, _, _, _, he3a, har3a⟩ :=
    cmacC1z_exec ci cid .x11 .x9 ⟨2, by decide⟩ (by simp) (by simp) he2 hdec.c3m0 hld2 (pc' := pc +
      132)
  clear he2
  obtain ⟨u0_3b, u1_3b, u2_3b, _, _, _, he3b, hu2_3b, har3b⟩ :=
    cmacFirst_exec ci cid .x12 .x8 ⟨2, by decide⟩ (by simp) (by simp) he3a hdec.c3m1 hld2 (pc' :=
      pc + 164)
  clear he3a
  obtain ⟨T3, sqC3, dbl3, _, _, _, he3, hld3, hd3, hsq3, har3⟩ :=
    finOdd_exec ci cid ⟨2, by decide⟩ he3b hdec.c3f rfl hld2
      (hStk 12 (by omega) (by omega)) hd2 (pc' := pc + 184)
  clear he3b
  -- Col 4: cmacFirst a0 a4 rot0, cmac a1 a3 rot0, finEven 16 a2 rot0
  obtain ⟨u0_4a, u1_4a, u2_4a, _, _, _, he4a, hu2_4a, har4a⟩ :=
    cmacFirst_exec ci cid .x11 .x3 ⟨0, by decide⟩ (by simp) (by simp) he3 hdec.c4m0 hld3 (pc' :=
      pc + 216)
  clear he3
  obtain ⟨u0_4b, u1_4b, u2_4b, _, _, _, he4b, hu2_4b, har4b⟩ :=
    cmac_exec ci cid .x12 .x9 ⟨0, by decide⟩ (by simp) (by simp) he4a hdec.c4m1 hld3
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_4a) (pc' := pc + 248)
  clear he4a
  obtain ⟨T4, sqC4, dbl4, c0_4, x13_4, x14_4, x15_4, he4, hld4, hd4, har4⟩ :=
    finEven_exec ci cid .x8 ⟨0, by decide⟩ (by simp) he4b hdec.c4f rfl hld3
      (hStk 16 (by omega) (by omega)) hd3 hsq3 (pc' := pc + 288)
  clear he4b
  have heFinal := coreExec_castEvs (sqrCols0to4Evs pc) he4 (by
    simp only [cmacOps_evs, cmacFirstOps_evs, cmacNoC2Ops_evs, cmacC1zOps_evs,
      finOddOps_evs, finEvenOps_evs, locEvs_append, sqrCols0to4Evs]
    exact congrArg locEvs (by simp only [Nat.add_assoc]; rfl))
  dsimp only [rot3Get, rot3Put, getSReg,
    BioRegs.get] at har1 har2m har2 har3a har3b har3 har4a har4b har4 heFinal
  have hu2_4 : u2_4b.toNat ≤ 4 := by
    have := hu2_4a; have := hu2_4b
    clear har1 har2m har2 har3a har3b har3 har4a har4b har4 hmul0 hmul01; omega
  refine ⟨a0 * a0, T1, T2, T3, T4, sqC4, dbl4, u1_4b, u2_4b,
    ⟨BitVec.ofNat 32 (pc + 288),
      ⟨sqC4, sp', a4, a5, c0_4, u1_4b, u2_4b, a2, a3, dbl4, a0, a1, x13_4, x14_4, x15_4⟩,
      a6, a7, false, none⟩,
    heFinal, hld4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd4, hu2_4,
    (Kraken.RISCV.rvMulhu a0 a0).toNat, dbl1.toNat + sqC1.toNat, dbl2.toNat + sqC2.toNat,
    dbl3.toNat + sqC3.toNat, (Kraken.RISCV.rvMulhu a0 a1).toNat, u1_2.toNat,
    u1_3b.toNat + 2 ^ 32 * u2_3b.toNat, hmul0, ?_, ?_, ?_, ?_⟩
  · clear har2m har2 har3a har3b har3 har4a har4b har4 hmul0; simp only [BitVec.toNat_zero] at har1
    omega
  · clear har1 har3a har3b har3 har4a har4b har4 hmul0 hmul01
    simp only [BitVec.toNat_zero] at har2m; omega
  · clear har1 har2m har2 har4a har4b har4 hmul0 hmul01; omega
  · clear har1 har2m har2 har3a har3b har3 hmul0 hmul01; omega

private theorem sqr_cols5to9_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : SqrDec5to9 ci pc)
    {sqC4 sp' a4 a5 t0 c1 c2 a2 a3 dbl4 a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hload : ci.Loaded im)
    (hspLo : 4 * ci.stackBaseWord ≤ sp'.toNat) (hspHi : sp'.toNat + 40 ≤ 0x1000)
    (hspAl : sp'.toNat % 4 = 0) (hdbl4 : dbl4.toNat ≤ 1) :
    ∃ T5 T6 T7 T8 T9 sqC9 dbl9 d1 d2 : BitVec 32,
      let im' := ((((im.writeWord ((sp' + 20#32).extractLsb' 2 10) T5).writeWord
        ((sp' + 24#32).extractLsb' 2 10) T6).writeWord
        ((sp' + 28#32).extractLsb' 2 10) T7).writeWord
        ((sp' + 32#32).extractLsb' 2 10) T8).writeWord
        ((sp' + 36#32).extractLsb' 2 10) T9
      ∃ st',
        CoreExec ci cid (sqrCols5to9Evs pc)
          ⟨BitVec.ofNat 32 (pc + 288),
            ⟨sqC4, sp', a4, a5, t0, c1, c2, a2, a3, dbl4, a0, a1, x13, x14, x15⟩,
            a6, a7, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 940) ∧
        st'.regs.X1 = sqC9 ∧ st'.regs.X2 = sp' ∧ st'.regs.X3 = a4 ∧ st'.regs.X4 = a5 ∧
        st'.regs.X5 = d1 ∧ st'.regs.X6 = d2 ∧ st'.regs.X8 = a2 ∧ st'.regs.X9 = a3 ∧
        st'.regs.X10 = dbl9 ∧ st'.regs.X11 = a0 ∧ st'.regs.X12 = a1 ∧
        st'.gpioMask = a6 ∧ st'.eventMask = a7 ∧
        dbl9.toNat ≤ 1 ∧ sqC9.toNat ≤ 1 ∧ d2.toNat ≤ 6 ∧
        ∃ k5 k6 k7 k8 w5 w6 w7 w8,
          T5.toNat + 2 ^ 32 * (k5 + 2 * w5) =
            2 * (a0.toNat * a5.toNat + a1.toNat * a4.toNat + a2.toNat * a3.toNat) +
            (dbl4.toNat + sqC4.toNat) + 2 * (c1.toNat + 2 ^ 32 * c2.toNat) ∧
          T6.toNat + 2 ^ 32 * (k6 + 2 * w6) =
            a3.toNat * a3.toNat + 2 * (a0.toNat * a6.toNat + a1.toNat * a5.toNat +
              a2.toNat * a4.toNat) + k5 + 2 * w5 ∧
          T7.toNat + 2 ^ 32 * (k7 + 2 * w7) =
            2 * (a0.toNat * a7.toNat + a1.toNat * a6.toNat + a2.toNat * a5.toNat +
              a3.toNat * a4.toNat) + k6 + 2 * w6 ∧
          T8.toNat + 2 ^ 32 * (k8 + 2 * w8) =
            a4.toNat * a4.toNat + 2 * (a1.toNat * a7.toNat + a2.toNat * a6.toNat +
              a3.toNat * a5.toNat) + k7 + 2 * w7 ∧
          T9.toNat + 2 ^ 32 * (dbl9.toNat + sqC9.toNat + 2 * (d1.toNat + 2 ^ 32 * d2.toNat)) =
            2 * (a2.toNat * a7.toNat + a3.toNat * a6.toNat + a4.toNat * a5.toNat) +
            k8 + 2 * w8 := by
  have hStk : ∀ off : Nat, off + 4 ≤ 40 → off % 4 = 0 →
      ci.isStackAddr (sp' + BitVec.ofNat 32 off) := fun off ho hm =>
    isStackAddr_of_bounds (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega)]; omega) (by rw [addr_add_toNat (by omega)]; omega)
  have heInit : CoreExec ci cid []
      ⟨BitVec.ofNat 32 (pc + 288),
        ⟨sqC4, sp', a4, a5, t0, c1, c2, a2, a3, dbl4, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im
      ⟨BitVec.ofNat 32 (pc + 288),
        ⟨sqC4, sp', a4, a5, t0, c1, c2, a2, a3, dbl4, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im := .nil _ im
  -- Col 5 (rot 1): a0*a5, a1*a4, a2*a3, finOdd 20
  obtain ⟨u0_5a, u1_5a, u2_5a, _, _, _, he5a, hu2_5a, har5a⟩ :=
    cmacFirst_exec ci cid .x11 .x4 ⟨1, by
      decide⟩ (by simp) (by simp) heInit hdec.c5m0 hload (pc' := pc + 320)
  clear heInit
  obtain ⟨u0_5b, u1_5b, u2_5b, _, _, _, he5b, hu2_5b, har5b⟩ :=
    cmac_exec ci cid .x12 .x3 ⟨1, by decide⟩ (by simp) (by simp) he5a hdec.c5m1 hload
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_5a) (pc' := pc + 352)
  clear he5a
  obtain ⟨u0_5c, u1_5c, u2_5c, _, _, _, he5c, hu2_5c, har5c⟩ :=
    cmac_exec ci cid .x8 .x9 ⟨1, by decide⟩ (by simp) (by simp) he5b hdec.c5m2 hload
      (by dsimp only [rot3Get]; exact u2_lt_2 hu2_5b hu2_5a) (pc' := pc + 384)
  clear he5b
  obtain ⟨T5, sqC5, dbl5, _, _, _, he5, hld5, hd5, hsq5, har5⟩ :=
    finOdd_exec ci cid ⟨1, by decide⟩ he5c hdec.c5f rfl hload
      (hStk 20 (by decide) rfl) hdbl4 (pc' := pc + 404)
  clear he5c
  -- Col 6 (rot 2): a0*a6, a1*a5, a2*a4, finEven 24 a3
  obtain ⟨u0_6a, u1_6a, u2_6a, _, _, _, he6a, hu2_6a, har6a⟩ :=
    cmacFirst_exec ci cid .x11 .x26 ⟨2, by decide⟩ (by simp) (by simp) he5 hdec.c6m0 hld5 (pc' :=
      pc + 436)
  clear he5
  obtain ⟨u0_6b, u1_6b, u2_6b, _, _, _, he6b, hu2_6b, har6b⟩ :=
    cmac_exec ci cid .x12 .x4 ⟨2, by decide⟩ (by simp) (by simp) he6a hdec.c6m1 hld5
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_6a) (pc' := pc + 468)
  clear he6a
  obtain ⟨u0_6c, u1_6c, u2_6c, _, _, _, he6c, hu2_6c, har6c⟩ :=
    cmac_exec ci cid .x8 .x3 ⟨2, by decide⟩ (by simp) (by simp) he6b hdec.c6m2 hld5
      (by dsimp only [rot3Get]; exact u2_lt_2 hu2_6b hu2_6a) (pc' := pc + 500)
  clear he6b
  obtain ⟨T6, sqC6, dbl6, c0_6, _, _, _, he6, hld6, hd6, har6⟩ :=
    finEven_exec ci cid .x9 ⟨2, by decide⟩ (by simp) he6c hdec.c6f rfl hld5
      (hStk 24 (by decide) rfl) hd5 hsq5 (pc' := pc + 540)
  clear he6c
  -- Col 7 (rot 0): a0*a7, a1*a6, a2*a5, a3*a4, finOdd 28
  obtain ⟨u0_7a, u1_7a, u2_7a, _, _, _, he7a, hu2_7a, har7a⟩ :=
    cmacFirst_exec ci cid .x11 .x27 ⟨0, by decide⟩ (by simp) (by simp) he6 hdec.c7m0 hld6 (pc' :=
      pc + 572)
  clear he6
  obtain ⟨u0_7b, u1_7b, u2_7b, _, _, _, he7b, hu2_7b, har7b⟩ :=
    cmac_exec ci cid .x12 .x26 ⟨0, by decide⟩ (by simp) (by simp) he7a hdec.c7m1 hld6
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_7a) (pc' := pc + 604)
  clear he7a
  obtain ⟨u0_7c, u1_7c, u2_7c, _, _, _, he7c, hu2_7c, har7c⟩ :=
    cmac_exec ci cid .x8 .x4 ⟨0, by decide⟩ (by simp) (by simp) he7b hdec.c7m2 hld6
      (by dsimp only [rot3Get]; exact u2_lt_2 hu2_7b hu2_7a) (pc' := pc + 636)
  clear he7b
  obtain ⟨u0_7d, u1_7d, u2_7d, _, _, _, he7d, hu2_7d, har7d⟩ :=
    cmac_exec ci cid .x9 .x3 ⟨0, by decide⟩ (by simp) (by simp) he7c hdec.c7m3 hld6
      (by dsimp only [rot3Get]; exact u2_lt_3 hu2_7c hu2_7b hu2_7a) (pc' := pc + 668)
  clear he7c
  obtain ⟨T7, sqC7, dbl7, _, _, _, he7, hld7, hd7, hsq7, har7⟩ :=
    finOdd_exec ci cid ⟨0, by decide⟩ he7d hdec.c7f rfl hld6
      (hStk 28 (by decide) rfl) hd6 (pc' := pc + 688)
  clear he7d
  let p567 : List Nat :=
    [pc + 288, pc + 292, pc + 296, pc + 298, pc + 300, pc + 304, pc + 308, pc + 312, pc + 316,
     pc + 320, pc + 324, pc + 328, pc + 330, pc + 332, pc + 336, pc + 340, pc + 342, pc + 344, pc +
       348,
     pc + 352, pc + 356, pc + 360, pc + 362, pc + 364, pc + 368, pc + 372, pc + 374, pc + 376, pc +
       380,
     pc + 384, pc + 388, pc + 390, pc + 392, pc + 394, pc + 396, pc + 400,
     pc + 404, pc + 408, pc + 412, pc + 414, pc + 416, pc + 420, pc + 424, pc + 428, pc + 432,
     pc + 436, pc + 440, pc + 444, pc + 446, pc + 448, pc + 452, pc + 456, pc + 458, pc + 460, pc +
       464,
     pc + 468, pc + 472, pc + 476, pc + 478, pc + 480, pc + 484, pc + 488, pc + 490, pc + 492, pc +
       496,
     pc + 500, pc + 504, pc + 508, pc + 512, pc + 514, pc + 516, pc + 518, pc + 520, pc + 524, pc +
       526, pc + 528, pc + 532, pc + 536,
     pc + 540, pc + 544, pc + 548, pc + 550, pc + 552, pc + 556, pc + 560, pc + 564, pc + 568,
     pc + 572, pc + 576, pc + 580, pc + 582, pc + 584, pc + 588, pc + 592, pc + 594, pc + 596, pc +
       600,
     pc + 604, pc + 608, pc + 612, pc + 614, pc + 616, pc + 620, pc + 624, pc + 626, pc + 628, pc +
       632,
     pc + 636, pc + 640, pc + 644, pc + 646, pc + 648, pc + 652, pc + 656, pc + 658, pc + 660, pc +
       664,
     pc + 668, pc + 672, pc + 674, pc + 676, pc + 678, pc + 680, pc + 684]
  have he7' := coreExec_castEvs (locEvs p567) he7 (by
    simp only [cmacFirstOps_evs, cmacOps_evs, finOddOps_evs, finEvenOps_evs,
      locEvs_nil_append, locEvs_append]
    exact congrArg locEvs (by simp only [List.append_assoc, Nat.add_assoc]; rfl))
  clear he7
  -- Col 8 (rot 1): a1*a7, a2*a6, a3*a5, finEven 32 a4
  obtain ⟨u0_8a, u1_8a, u2_8a, _, _, _, he8a, hu2_8a, har8a⟩ :=
    cmacFirst_exec ci cid .x12 .x27 ⟨1, by decide⟩ (by simp) (by simp) he7' hdec.c8m0 hld7 (pc' :=
      pc + 720)
  clear he7'
  obtain ⟨u0_8b, u1_8b, u2_8b, _, _, _, he8b, hu2_8b, har8b⟩ :=
    cmac_exec ci cid .x8 .x26 ⟨1, by decide⟩ (by simp) (by simp) he8a hdec.c8m1 hld7
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_8a) (pc' := pc + 752)
  clear he8a
  obtain ⟨u0_8c, u1_8c, u2_8c, _, _, _, he8c, hu2_8c, har8c⟩ :=
    cmac_exec ci cid .x9 .x4 ⟨1, by decide⟩ (by simp) (by simp) he8b hdec.c8m2 hld7
      (by dsimp only [rot3Get]; exact u2_lt_2 hu2_8b hu2_8a) (pc' := pc + 784)
  clear he8b
  obtain ⟨T8, sqC8, dbl8, c0_8, _, _, _, he8, hld8, hd8, har8⟩ :=
    finEven_exec ci cid .x3 ⟨1, by decide⟩ (by simp) he8c hdec.c8f rfl hld7
      (hStk 32 (by decide) rfl) hd7 hsq7 (pc' := pc + 824)
  clear he8c
  -- Col 9 (rot 2): a2*a7, a3*a6, a4*a5, finOdd 36
  obtain ⟨u0_9a, u1_9a, u2_9a, _, _, _, he9a, hu2_9a, har9a⟩ :=
    cmacFirst_exec ci cid .x8 .x27 ⟨2, by decide⟩ (by simp) (by simp) he8 hdec.c9m0 hld8 (pc' :=
      pc + 856)
  clear he8
  obtain ⟨u0_9b, u1_9b, u2_9b, _, _, _, he9b, hu2_9b, har9b⟩ :=
    cmac_exec ci cid .x9 .x26 ⟨2, by decide⟩ (by simp) (by simp) he9a hdec.c9m1 hld8
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_9a) (pc' := pc + 888)
  clear he9a
  obtain ⟨u0_9c, u1_9c, u2_9c, _, _, _, he9c, hu2_9c, har9c⟩ :=
    cmac_exec ci cid .x3 .x4 ⟨2, by decide⟩ (by simp) (by simp) he9b hdec.c9m2 hld8
      (by dsimp only [rot3Get]; exact u2_lt_2 hu2_9b hu2_9a) (pc' := pc + 920)
  clear he9b
  obtain ⟨T9, sqC9, dbl9, x13_9, x14_9, x15_9, he9, hld9, hd9, hsq9, har9⟩ :=
    finOdd_exec ci cid ⟨2, by decide⟩ he9c hdec.c9f rfl hld8
      (hStk 36 (by decide) rfl) hd8 (pc' := pc + 940)
  clear he9c
  have heFinal := coreExec_castEvs (sqrCols5to9Evs pc) he9 (by
    simp only [cmacFirstOps_evs, cmacOps_evs, finOddOps_evs, finEvenOps_evs,
      locEvs_append, sqrCols5to9Evs]
    apply congrArg locEvs
    simp only [List.append_assoc, Nat.add_assoc]
    have hp89 :
      [pc + 688, pc + 692, pc + 696, pc + 698, pc + 700, pc + 704, pc + 708, pc + 712, pc + 716] ++
      ([pc + 720, pc + 724, pc + 728, pc + 730, pc + 732, pc + 736, pc + 740, pc + 742, pc + 744,
        pc + 748] ++
      ([pc + 752, pc + 756, pc + 760, pc + 762, pc + 764, pc + 768, pc + 772, pc + 774, pc + 776,
        pc + 780] ++
      ([pc + 784, pc + 788, pc + 792, pc + 796, pc + 798, pc + 800, pc + 802, pc + 804, pc + 808,
        pc + 810, pc + 812, pc + 816, pc + 820] ++
      ([pc + 824, pc + 828, pc + 832, pc + 834, pc + 836, pc + 840, pc + 844, pc + 848, pc + 852] ++
      ([pc + 856, pc + 860, pc + 864, pc + 866, pc + 868, pc + 872, pc + 876, pc + 878, pc + 880,
        pc + 884] ++
      ([pc + 888, pc + 892, pc + 896, pc + 898, pc + 900, pc + 904, pc + 908, pc + 910, pc + 912,
        pc + 916] ++
       [pc + 920, pc + 924, pc + 926, pc + 928, pc + 930, pc + 932, pc + 936])))))) =
      [pc + 688, pc + 692, pc + 696, pc + 698, pc + 700, pc + 704, pc + 708, pc + 712, pc + 716,
       pc + 720, pc + 724, pc + 728, pc + 730, pc + 732, pc + 736, pc + 740, pc + 742, pc + 744,
         pc + 748,
       pc + 752, pc + 756, pc + 760, pc + 762, pc + 764, pc + 768, pc + 772, pc + 774, pc + 776,
         pc + 780,
       pc + 784, pc + 788, pc + 792, pc + 796, pc + 798, pc + 800, pc + 802, pc + 804, pc + 808,
         pc + 810, pc + 812, pc + 816, pc + 820,
       pc + 824, pc + 828, pc + 832, pc + 834, pc + 836, pc + 840, pc + 844, pc + 848, pc + 852,
       pc + 856, pc + 860, pc + 864, pc + 866, pc + 868, pc + 872, pc + 876, pc + 878, pc + 880,
         pc + 884,
       pc + 888, pc + 892, pc + 896, pc + 898, pc + 900, pc + 904, pc + 908, pc + 910, pc + 912,
         pc + 916,
       pc + 920, pc + 924, pc + 926, pc + 928, pc + 930, pc + 932, pc + 936] := rfl
    rw [hp89]; rfl)
  dsimp only [rot3Get, rot3Put, getSReg, BioRegs.get] at har5a har5b har5c har5 har6a har6b har6c
  dsimp only [rot3Get, rot3Put, getSReg, BioRegs.get] at har6 har7a har7b har7c har7d har7 har8a
  dsimp only [rot3Get, rot3Put, getSReg,
    BioRegs.get] at har8b har8c har8 har9a har9b har9c har9 heFinal
  have hu2_9 : u2_9c.toNat ≤ 6 := by
    have := hu2_9a; have := hu2_9b; have := hu2_9c
    clear har5a har5b har5c har5 har6a har6b har6c har6 har7a har7b har7c har7d har7 har8a har8b
      har8c har8 har9a har9b har9c har9
    omega
  refine ⟨T5, T6, T7, T8, T9, sqC9, dbl9, u1_9c, u2_9c,
    ⟨BitVec.ofNat 32 (pc + 940),
      ⟨sqC9, sp', a4, a5, u1_9c, u2_9c, T9, a2, a3, dbl9, a0, a1, x13_9, x14_9, x15_9⟩,
      a6, a7, false, none⟩,
    heFinal, hld9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd9, hsq9, hu2_9,
    dbl5.toNat + sqC5.toNat, dbl6.toNat + sqC6.toNat, dbl7.toNat + sqC7.toNat,
    dbl8.toNat + sqC8.toNat, u1_5c.toNat + 2 ^ 32 * u2_5c.toNat,
    u1_6c.toNat + 2 ^ 32 * u2_6c.toNat, u1_7d.toNat + 2 ^ 32 * u2_7d.toNat,
    u1_8c.toNat + 2 ^ 32 * u2_8c.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · clear har6a har6b har6c har6 har7a har7b har7c har7d har7 har8a har8b har8c har8 har9a har9b
      har9c har9; omega
  · clear har5a har5b har5c har5 har7a har7b har7c har7d har7 har8a har8b har8c har8 har9a har9b
      har9c har9; omega
  · clear har5a har5b har5c har5 har6a har6b har6c har6 har8a har8b har8c har8 har9a har9b har9c
      har9; omega
  · clear har5a har5b har5c har5 har6a har6b har6c har6 har7a har7b har7c har7d har7 har9a har9b
      har9c har9; omega
  · clear har5a har5b har5c har5 har6a har6b har6c har6 har7a har7b har7c har7d har7 har8a har8b
      har8c har8; omega

private theorem sqr_cols10to15_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    {jalOff : Int64} (hdec : SqrDec10to15 ci pc jalOff)
    {sqC9 sp' a4 a5 d1 d2 t2 a2 a3 dbl9 a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hload : ci.Loaded im)
    (hspLo : 4 * ci.stackBaseWord ≤ sp'.toNat) (hspHi : sp'.toNat + 56 ≤ 0x1000)
    (hspAl : sp'.toNat % 4 = 0)
    (hdbl9 : dbl9.toNat ≤ 1) (hsq9 : sqC9.toNat ≤ 1) (hd2 : d2.toNat ≤ 6) :
    let out := im.readWord ((sp' + 52#32).extractLsb' 2 10)
    let ra := im.readWord ((sp' + 48#32).extractLsb' 2 10)
    ∃ T10 T11 T12 T13 T14 sqC14 dbl14 : BitVec 32,
      let im' := (im.writeWord ((sp' + 40#32).extractLsb' 2 10) T10).writeWord
        ((sp' + 44#32).extractLsb' 2 10) T11
      ∃ st',
        CoreExec ci cid (sqrCols10to15Evs pc)
          ⟨BitVec.ofNat 32 (pc + 940),
            ⟨sqC9, sp', a4, a5, d1, d2, t2, a2, a3, dbl9, a0, a1, x13, x14, x15⟩,
            a6, a7, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 1280) ∧
        st'.regs.X1 = ra ∧ st'.regs.X2 = sp' ∧ st'.regs.X3 = T12 ∧
        st'.regs.X5 = sqC14 + dbl14 ∧ st'.regs.X6 = T14 ∧ st'.regs.X10 = out ∧
        st'.eventMask = T13 ∧
        ∃ k10 k11 k12 k13 w10 w11 w12 w13,
          T10.toNat + 2 ^ 32 * (k10 + 2 * w10) =
            a5.toNat * a5.toNat + 2 * (a3.toNat * a7.toNat + a4.toNat * a6.toNat) +
            (dbl9.toNat + sqC9.toNat) + 2 * (d1.toNat + 2 ^ 32 * d2.toNat) ∧
          T11.toNat + 2 ^ 32 * (k11 + 2 * w11) =
            2 * (a4.toNat * a7.toNat + a5.toNat * a6.toNat) + k10 + 2 * w10 ∧
          T12.toNat + 2 ^ 32 * (k12 + 2 * w12) =
            a6.toNat * a6.toNat + 2 * (a5.toNat * a7.toNat) + k11 + 2 * w11 ∧
          T13.toNat + 2 ^ 32 * (k13 + 2 * w13) = 2 * (a6.toNat * a7.toNat) + k12 + 2 * w12 ∧
          T14.toNat + 2 ^ 32 * (sqC14.toNat + dbl14.toNat) =
            a7.toNat * a7.toNat + k13 + 2 * w13 := by
  have hStk : ∀ off : Nat, off + 4 ≤ 56 → off % 4 = 0 →
      ci.isStackAddr (sp' + BitVec.ofNat 32 off) := fun off ho hm =>
    isStackAddr_of_bounds (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega)]; omega) (by rw [addr_add_toNat (by omega)]; omega)
  have heInit : CoreExec ci cid []
      ⟨BitVec.ofNat 32 (pc + 940),
        ⟨sqC9, sp', a4, a5, d1, d2, t2, a2, a3, dbl9, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im
      ⟨BitVec.ofNat 32 (pc + 940),
        ⟨sqC9, sp', a4, a5, d1, d2, t2, a2, a3, dbl9, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ im := .nil _ im
  -- Col 10 (rot 0): a3*a7, a4*a6, finEven 40 a5
  obtain ⟨u0_10a, u1_10a, u2_10a, _, _, _, he10a, hu2_10a, har10a⟩ :=
    cmacFirst_exec ci cid .x9 .x27 ⟨0, by
      decide⟩ (by simp) (by simp) heInit hdec.c10m0 hload (pc' := pc + 972)
  clear heInit
  obtain ⟨u0_10b, u1_10b, u2_10b, _, _, _, he10b, hu2_10b, har10b⟩ :=
    cmac_exec ci cid .x3 .x26 ⟨0, by decide⟩ (by simp) (by simp) he10a hdec.c10m1 hload
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_10a) (pc' := pc + 1004)
  clear he10a
  obtain ⟨T10, sqC10, dbl10, c0_10, _, _, _, he10, hld10, hd10, har10⟩ :=
    finEven_exec ci cid .x4 ⟨0, by decide⟩ (by simp) he10b hdec.c10f rfl hload
      (hStk 40 (by decide) rfl) hdbl9 hsq9 (pc' := pc + 1044)
  clear he10b
  -- Col 11 (rot 1): a4*a7, a5*a6, finOdd 44
  obtain ⟨u0_11a, u1_11a, u2_11a, _, _, _, he11a, hu2_11a, har11a⟩ :=
    cmacFirst_exec ci cid .x3 .x27 ⟨1, by decide⟩ (by simp) (by simp) he10 hdec.c11m0 hld10 (pc' :=
      pc + 1076)
  clear he10
  obtain ⟨u0_11b, u1_11b, u2_11b, _, _, _, he11b, hu2_11b, har11b⟩ :=
    cmac_exec ci cid .x4 .x26 ⟨1, by decide⟩ (by simp) (by simp) he11a hdec.c11m1 hld10
      (by dsimp only [rot3Get]; exact u2_lt_1 hu2_11a) (pc' := pc + 1108)
  clear he11a
  obtain ⟨T11, sqC11, dbl11, _, _, _, he11, hld11, hd11, hsq11, har11⟩ :=
    finOdd_exec ci cid ⟨1, by decide⟩ he11b hdec.c11f rfl hld10
      (hStk 44 (by decide) rfl) hd10 (pc' := pc + 1128)
  clear he11b
  -- Col 12 (rot 2): cmacNoC2 a5*a7, sqrTail12
  obtain ⟨u0_12, u1_12, x13_12m, x14_12m, x15_12m, he12m, har12m⟩ :=
    cmacNoC2_exec ci cid .x4 .x27 ⟨2, by decide⟩ (by simp) (by simp) he11 hdec.c12m0 hld11 (by
        dsimp only [rot3Get, getSReg, BioRegs.get] at har10a har10b har11a har11b ⊢
        have hp37 := bv32_prod_bound a3 a7
        have hp46 := bv32_prod_bound a4 a6
        have hp57 := bv32_prod_bound a5 a7
        have hp47 := bv32_prod_bound a4 a7
        have hp56 := bv32_prod_bound a5 a6
        have hd1 := d1.isLt
        omega) (pc' := pc + 1148)
  clear he11
  let im11 := (im.writeWord ((sp' + 40#32).extractLsb' 2 10) T10).writeWord
    ((sp' + 44#32).extractLsb' 2 10) T11
  let c12In : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 1148),
      ⟨sqC11, sp', a4, a5, u1_12, T11, u0_12, a2, a3, dbl11, a0, a1, x13_12m, x14_12m, x15_12m⟩,
      a6, a7, false, none⟩
  obtain ⟨he12, _, _, _⟩ := sqr_coreExec_of_sl_eq ci cid (pc + 1148) 13 (sqrTail12Ops (pc + 1148))
    (c := c12In) (im := im11) (inVals := []) hdec.c12f hld11 rfl rfl rfl (by
      dsimp only [sqrTail12Ops, c12In, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [sqrTail12Ops, c12In, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    evalImmOp3, BioRegs.set, BioRegs.get] at he12
  have hpc12 : BitVec.ofNat 32 (pc + 1148) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 1188) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [hpc12, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add] at he12
  have har12 := sqr_fin_even_arith a6 u0_12 dbl11 sqC11 hd11 hsq11
  let T12 := a6 * a6 + sqC11 + ((u0_12 <<< 1) + dbl11)
  let dbl12 := u0_12.ushiftRight 31
  let sqC12 := Kraken.RISCV.rvMulhu a6 a6 +
    (if (a6 * a6 + sqC11).ult sqC11 then 1#32 else 0#32) +
    (if T12.ult ((u0_12 <<< 1) + dbl11) then 1#32 else 0#32)
  have he12' := coreExec_castEvs
    (locEvs [pc + 1148, pc + 1152, pc + 1156, pc + 1160, pc + 1162, pc + 1164, pc + 1166,
      pc + 1168, pc + 1172, pc + 1174, pc + 1176, pc + 1180, pc + 1184]) he12 (by
      simp only [locEvs, List.map])
  have he12c := he12m.trans he12'
  clear he12m he12 he12'
  -- Col 13 (rot 0): cmacC1z a6*a7, sqrTail13
  obtain ⟨u0_13, u1_13, x13_13m, x14_13m, x15_13m, he13m, har13m⟩ :=
    cmacC1z_exec ci cid .x26 .x27 ⟨0, by decide⟩ (by simp) (by simp) he12c hdec.c13m0 hld11 (pc' :=
      pc + 1208)
  clear he12c
  dsimp only [rot3Get, getSReg,
    BioRegs.get] at har10a har10b har10 har11a har11b har11 har12m har13m
  let c13In : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 1208),
      ⟨sqC12, sp', T12, a5, u0_13, u1_13,
        if T12.ult ((u0_12 <<< 1) + dbl11) then 1#32 else 0#32, a2, a3, dbl12, a0, a1,
        x13_13m, x14_13m, x15_13m⟩,
      a6, a7, false, none⟩
  obtain ⟨he13, _, _, _⟩ := sqr_coreExec_of_sl_eq ci cid (pc + 1208) 7 (sqrTail13Ops (pc + 1208))
    (c := c13In) (im := im11) (inVals := []) hdec.c13f hld11 rfl rfl rfl (by
      dsimp only [sqrTail13Ops, c13In, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [sqrTail13Ops, c13In, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    evalImmOp3, BioRegs.set, BioRegs.get] at he13
  have hpc13 : BitVec.ofNat 32 (pc + 1208) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 1228) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [hpc13, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add, BitVec.add_zero] at he13
  have har13 := sqr_fin_odd_arith u0_13 dbl12 sqC12 har12.1
  let T13 := (u0_13 <<< 1) + dbl12 + sqC12
  let dbl13 := u0_13.ushiftRight 31
  let sqC13 := if T13.ult sqC12 then (1#32 : BitVec 32) else 0#32
  -- Col 14 + epilogue (18 insns, 52 B)
  let c14In : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 1228),
      ⟨sqC13, sp', T12, a5, T13, u1_13,
        if T12.ult ((u0_12 <<< 1) + dbl11) then 1#32 else 0#32, a2, a3, dbl13, a0, a1,
        dbl13, x14_13m, x15_13m⟩,
      T13, a7, false, none⟩
  obtain ⟨he14, _, _, _⟩ := sqr_coreExec_of_sl_eq ci cid (pc + 1228) 18 (sqrTail14Ops (pc + 1228))
    (c := c14In) (im := im11) (inVals := []) hdec.c14f hld11 rfl rfl rfl (by
      dsimp only [sqrTail14Ops, c14In, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
        show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        ci.isStackAddr_to_local (hStk 52 (by decide) rfl),
        ci.isStackAddr_to_local (hStk 48 (by decide) rfl), trivial⟩)
  dsimp only [sqrTail14Ops, c14In, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    evalImmOp3, BioRegs.set, BioRegs.get] at he14
  have hpc14 : BitVec.ofNat 32 (pc + 1228) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc + 1280) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [hpc14, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl, BitVec.zero_add] at he14
  have har14 := sqr_fin_even_arith a7 u1_13 dbl13 sqC13 har13.1 har13.2.1
  dsimp only at har12 har13 har14
  let T14 := a7 * a7 + sqC13 + ((u1_13 <<< 1) + dbl13)
  let dbl14 := u1_13.ushiftRight 31
  let sqC14 := Kraken.RISCV.rvMulhu a7 a7 +
    (if (a7 * a7 + sqC13).ult sqC13 then 1#32 else 0#32) +
    (if T14.ult ((u1_13 <<< 1) + dbl13) then 1#32 else 0#32)
  -- Reads of [sp'+48] and [sp'+52] bypass writes to [sp'+40] and [sp'+44]
  have hRd52 : im11.readWord ((sp' + 52#32).extractLsb' 2 10) =
      im.readWord ((sp' + 52#32).extractLsb' 2 10) := by
    simp (disch := decide) only [im11, sqr_rw_writeWord_ne hspHi hspAl]
  have hRd48 : im11.readWord ((sp' + 48#32).extractLsb' 2 10) =
      im.readWord ((sp' + 48#32).extractLsb' 2 10) := by
    simp (disch := decide) only [im11, sqr_rw_writeWord_ne hspHi hspAl]
  have he13' := coreExec_castEvs
    (locEvs [pc + 1208, pc + 1212, pc + 1214, pc + 1216, pc + 1218, pc + 1220, pc + 1224])
    he13 (by simp only [locEvs, List.map])
  have he14' := coreExec_castEvs
    (locEvs [pc + 1228, pc + 1232, pc + 1236, pc + 1240, pc + 1242, pc + 1244, pc + 1246,
      pc + 1248, pc + 1252, pc + 1254, pc + 1256, pc + 1260, pc + 1264, pc + 1268, pc + 1272,
      pc + 1274, pc + 1276, pc + 1278]) he14 (by simp only [locEvs, List.map])
  have heAll := he13m.trans (he13'.trans he14')
  have heFinal := coreExec_castEvs (sqrCols10to15Evs pc) heAll (by
    simp only [cmacFirstOps_evs, cmacOps_evs, cmacNoC2Ops_evs, cmacC1zOps_evs, finOddOps_evs,
      finEvenOps_evs, locEvs_nil_append, locEvs_append, sqrCols10to15Evs]
    exact congrArg locEvs (by simp only [List.append_assoc, Nat.add_assoc]; rfl))
  refine ⟨T10, T11, T12, T13, T14, sqC14, dbl14, _, heFinal, hld11, rfl, rfl, rfl,
    hRd48, rfl, rfl, rfl, rfl, hRd52, rfl,
    dbl10.toNat + sqC10.toNat, dbl11.toNat + sqC11.toNat, dbl12.toNat + sqC12.toNat,
    dbl13.toNat + sqC13.toNat, u1_10b.toNat + 2 ^ 32 * u2_10b.toNat,
    u1_11b.toNat + 2 ^ 32 * u2_11b.toNat, u1_12.toNat, u1_13.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · clear har11a har11b har11 har12m har12 har13m har13 har14; omega
  · clear har10a har10b har10 har12m har12 har13m har13 har14; omega
  · have h12 := har12.2; dsimp only [T12, dbl12, sqC12] at h12 ⊢
    clear har10a har10b har10 har11a har11b har11 har13m har13 har14; omega
  · have h13 := har13.2.2; dsimp only [T13, dbl13, sqC13] at h13 ⊢
    clear har10a har10b har10 har11a har11b har11 har12m har12 har14; omega
  · have h14 := har14.2; dsimp only [T14, dbl14, sqC14] at h14 ⊢
    clear har10a har10b har10 har11a har11b har11 har12m har12 har13m har13; omega

/-! ## 5. Generic Full `fe_sqr_reg` Theorem & 3-Core Instantiations -/

private def sqrWrite14 (im : Imem) (sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 : BitVec 32) :
    Imem :=
  (((((((((((((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
    ((sp' + 52#32).extractLsb' 2 10) out).writeWord (sp'.extractLsb' 2 10) T0).writeWord
    ((sp' + 4#32).extractLsb' 2 10) T1).writeWord ((sp' + 8#32).extractLsb' 2 10) T2).writeWord
    ((sp' + 12#32).extractLsb' 2 10) T3).writeWord ((sp' + 16#32).extractLsb' 2 10) T4).writeWord
    ((sp' + 20#32).extractLsb' 2 10) T5).writeWord ((sp' + 24#32).extractLsb' 2 10) T6).writeWord
    ((sp' + 28#32).extractLsb' 2 10) T7).writeWord ((sp' + 32#32).extractLsb' 2 10) T8).writeWord
    ((sp' + 36#32).extractLsb' 2 10) T9).writeWord ((sp' + 40#32).extractLsb' 2 10) T10).writeWord
    ((sp' + 44#32).extractLsb' 2 10) T11

private theorem sqrWrite14_read12 (im : Imem)
    (sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 : BitVec 32)
    (hHi : sp'.toNat + 56 ≤ 0x1000) (hAl : sp'.toNat % 4 = 0) :
    readWords (sqrWrite14 im sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11) sp' 12 =
      [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11] := by
  have hSp0 : sp'.extractLsb' 2 10 = (sp' + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  dsimp only [sqrWrite14]
  simp only [readWords, bv32_add_assoc_const]
  simp only [show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
    show (4#32 : BitVec 32) + 8#32 = 12#32 from rfl,
    show (4#32 : BitVec 32) + 12#32 = 16#32 from rfl,
    show (4#32 : BitVec 32) + 16#32 = 20#32 from rfl,
    show (4#32 : BitVec 32) + 20#32 = 24#32 from rfl,
    show (4#32 : BitVec 32) + 24#32 = 28#32 from rfl,
    show (4#32 : BitVec 32) + 28#32 = 32#32 from rfl,
    show (4#32 : BitVec 32) + 32#32 = 36#32 from rfl,
    show (4#32 : BitVec 32) + 36#32 = 40#32 from rfl,
    show (4#32 : BitVec 32) + 40#32 = 44#32 from rfl, hSp0]
  simp (disch := decide) only [WordMem.readWord_writeWord_same, sqr_rw_writeWord_ne hHi hAl]

private theorem sqrWrite14_outside (im : Imem)
    (sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 : BitVec 32)
    (hHi : sp'.toNat + 56 ≤ 0x1000) (hAl : sp'.toNat % 4 = 0)
    (idx : BitVec 10) (hOut : idx.toNat < sp'.toNat / 4 ∨ sp'.toNat / 4 + 14 ≤ idx.toNat) :
    (sqrWrite14 im sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11).readWord idx =
      im.readWord idx := by
  have hSp0 : sp'.extractLsb' 2 10 = (sp' + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  have hNe : ∀ (m : Imem) (k v : BitVec 32), (k.toNat ≤ 52 ∧ k.toNat % 4 = 0) →
      (m.writeWord ((sp' + k).extractLsb' 2 10) v).readWord idx = m.readWord idx := by
    intro m k v ⟨hk, hm⟩
    apply WordMem.readWord_writeWord_ne; intro heq
    have h1 := congrArg BitVec.toNat heq
    have hadd : (sp' + k).toNat = sp'.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
    rw [addr_wordIdx_toNat (by omega), hadd] at h1; omega
  dsimp only [sqrWrite14]; rw [hSp0]; repeat rw [hNe _ _ _ (by decide)]

private theorem fe_sqr_reg_spec_generic (ci : CoreImg) (cid : CoreId)
    {pc frameSz redPc : Nat} {frameNeg jalOff : Int64}
    (h0 : SqrDec0to4 ci pc frameNeg) (h5 : SqrDec5to9 ci pc) (h10 : SqrDec10to15 ci pc jalOff)
    (hfn : frameNeg.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - frameSz))
    (hfs : 56 ≤ frameSz ∧ frameSz ≤ 60 ∧ frameSz % 4 = 0)
    (hjal : (BitVec.ofNat 32 (pc + 1280) + jalOff.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 redPc)
    (hred : ∀ {cR : BioCoreState} {imR : Imem} {spR outR : BitVec 32},
      ci.Loaded imR → cR.trapped = false → cR.pendingWb = none →
      cR.pc = BitVec.ofNat 32 redPc → cR.regs.X2 = spR → cR.regs.X10 = outR →
      4 * ci.stackBaseWord ≤ spR.toNat → spR.toNat + frameSz ≤ 0x1000 → spR.toNat % 4 = 0 →
      4 * ci.stackBaseWord ≤ outR.toNat → outR.toNat + 32 ≤ 0x1000 → outR.toNat % 4 = 0 →
      (spR.toNat + frameSz ≤ outR.toNat ∨ outR.toNat + 32 ≤ spR.toNat) →
      ∃ c' im',
        CoreExec ci cid (reduce512Evs redPc) cR imR c' im' ∧
        ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = cR.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = cR.regs.X1 ∧
        c'.regs.X2 = spR + BitVec.ofNat 32 frameSz ∧ c'.regs.X10 = outR ∧
        c'.regs.X12 = im'.readWord ((outR + 28#32).extractLsb' 2 10) ∧
        imemAgreeOutside imR im' (outR.toNat / 4) (outR.toNat / 4 + 8) ∧
        limbs32Val (readWords im' outR 8) % p25519 =
          limbs32Val (readWords imR spR 12 ++ [cR.regs.X3, cR.eventMask, cR.regs.X6, cR.regs.X5]) %
            p25519)
    {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 4 * ci.stackBaseWord + frameSz ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0)
    (hoLo : 4 * ci.stackBaseWord ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000)
    (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat - frameSz) :
    let aLimbs := [c.regs.X11, c.regs.X12, c.regs.X8, c.regs.X9,
      c.regs.X3, c.regs.X4, c.gpioMask, c.eventMask]
    ∃ c' im',
      CoreExec ci cid (feSqrRegEvs pc redPc) c im c' im' ∧
      ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - frameSz) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val aLimbs * limbs32Val aLimbs) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, a4, a5, t0, t1, t2, a2, a3, cout, a0, a1, x13, x14, x15⟩,
    a6, a7, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ha0 ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp.symm with rfl
  rcases ha0.symm with rfl
  let sp' := sp + BitVec.ofNat 32 (2 ^ 32 - frameSz)
  have hsp'N : sp'.toNat = sp.toNat - frameSz := addr_sub_toNat (by omega) (by omega) (by omega)
  have hsp'Restore : sp' + BitVec.ofNat 32 frameSz = sp := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsp'N]; omega
  -- Stage 1: Cols 0..4
  obtain ⟨T0, T1, T2, T3, T4, sqC4, dbl4, c1_4, c2_4, s4, he04, hld04, htr04, hpw04, hpc04,
    h1_04, h2_04, h3_04, h4_04, h6_04, h7_04, h8_04, h9_04, h10_04, h11_04, h12_04, hgm04, hem04,
    hd4, hc2_4, k0, k1, k2, k3, w1, w2, w3, hcol0, hcol1, hcol2, hcol3, hcol4⟩ :=
    sqr_cols0to4_exec ci cid (im := im) (pc := pc) (frameSz := frameSz) (frameNeg := frameNeg)
      h0 hfn hfs (ra := ra) (sp := sp) (a4 := a4) (a5 := a5) (t0 := t0) (t1 := t1) (t2 := t2)
      (a2 := a2) (a3 := a3) (out := out) (a0 := a0) (a1 := a1) (x13 := x13) (x14 := x14)
      (x15 := x15) (a6 := a6) (a7 := a7) hload hspLo hspHi hspAl
  rcases s4 with ⟨_, ⟨_, _, _, _, t0_4, _, _, _, _, _, _, _, x13_4, x14_4, x15_4⟩, _, _, _, _⟩
  dsimp only at htr04 hpw04 hpc04 h1_04 h2_04 h3_04 h4_04 h6_04 h7_04 h8_04 h9_04 h10_04 h11_04
  dsimp only at h12_04 hgm04 hem04
  rcases htr04 with rfl; rcases hpw04 with rfl; rcases hpc04 with rfl; rcases h1_04.symm with rfl
  rcases h2_04.symm with rfl; rcases h3_04.symm with rfl; rcases h4_04.symm with rfl
  rcases h6_04.symm with rfl; rcases h7_04.symm with rfl; rcases h8_04.symm with rfl
  rcases h9_04.symm with rfl; rcases h10_04.symm with rfl; rcases h11_04.symm with rfl
  rcases h12_04.symm with rfl; rcases hgm04.symm with rfl; rcases hem04.symm with rfl
  -- Stage 2: Cols 5..9
  obtain ⟨T5, T6, T7, T8, T9, sqC9, dbl9, d1_9, d2_9, s9, he59, hld59, htr59, hpw59, hpc59,
    h1_59, h2_59, h3_59, h4_59, h5_59, h6_59, h8_59, h9_59, h10_59, h11_59, h12_59, hgm59, hem59,
    hd9, hsq9, hd2_9, k5, k6, k7, k8, w5, w6, w7, w8, hcol5, hcol6, hcol7, hcol8, hcol9⟩ :=
    sqr_cols5to9_exec ci cid h5 (sqC4 := sqC4) (sp' := sp') (a4 := a4) (a5 := a5) (t0 := t0_4)
      (c1 := c1_4) (c2 := c2_4) (a2 := a2) (a3 := a3) (dbl4 := dbl4) (a0 := a0) (a1 := a1)
      (x13 := x13_4) (x14 := x14_4) (x15 := x15_4) (a6 := a6) (a7 := a7)
      hld04 (by omega) (by omega) (by omega) hd4
  rcases s9 with ⟨_, ⟨_, _, _, _, _, _, t2_9, _, _, _, _, _, x13_9, x14_9, x15_9⟩, _, _, _, _⟩
  dsimp only at htr59 hpw59 hpc59 h1_59 h2_59 h3_59 h4_59 h5_59 h6_59 h8_59 h9_59 h10_59 h11_59
  dsimp only at h12_59 hgm59 hem59
  rcases htr59 with rfl; rcases hpw59 with rfl; rcases hpc59 with rfl; rcases h1_59.symm with rfl
  rcases h2_59.symm with rfl; rcases h3_59.symm with rfl; rcases h4_59.symm with rfl
  rcases h5_59.symm with rfl; rcases h6_59.symm with rfl; rcases h8_59.symm with rfl
  rcases h9_59.symm with rfl; rcases h10_59.symm with rfl; rcases h11_59.symm with rfl
  rcases h12_59.symm with rfl; rcases hgm59.symm with rfl; rcases hem59.symm with rfl
  -- Stage 3: Cols 10..15
  obtain ⟨T10, T11, T12, T13, T14, sqC14, dbl14, s15, he1015, hld15, htr15, hpw15, hpc15,
    h1_15, h2_15, h3_15, h5_15, h6_15, h10_15, hem15,
    k10, k11, k12, k13, w10, w11, w12, w13, hcol10, hcol11, hcol12, hcol13, hcol14⟩ :=
    sqr_cols10to15_exec ci cid h10 (sqC9 := sqC9) (sp' := sp') (a4 := a4) (a5 := a5) (d1 := d1_9)
      (d2 := d2_9) (t2 := t2_9) (a2 := a2) (a3 := a3) (dbl9 := dbl9) (a0 := a0) (a1 := a1)
      (x13 := x13_9) (x14 := x14_9) (x15 := x15_9) (a6 := a6) (a7 := a7)
      hld59 (by omega) (by omega) (by omega) hd9 hsq9 hd2_9
  have hSpDef : sp + BitVec.ofNat 32 (2 ^ 32 - frameSz) = sp' := rfl
  have hsp'Hi56 : sp'.toNat + 56 ≤ 0x1000 := by omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hSp0 : sp'.extractLsb' 2 10 = (sp' + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  have hRaVal : s15.regs.X1 = ra := by
    rw [h1_15, hSpDef, hSp0]
    simp (disch := decide) only [WordMem.readWord_writeWord_same,
      sqr_rw_writeWord_ne hsp'Hi56 hsp'Al]
  have hOutVal : s15.regs.X10 = out := by
    rw [h10_15, hSpDef, hSp0]
    simp (disch := decide) only [WordMem.readWord_writeWord_same,
      sqr_rw_writeWord_ne hsp'Hi56 hsp'Al]
  -- Stage 4: JAL .Lreduce512
  have heJal := coreExec_jal_tgt ci cid (pc + 1280) .x0 jalOff 2
    (BitVec.ofNat 32 (pc + 1280) + 2#32) (BitVec.ofNat 32 redPc)
    h10.jal rfl hjal hld15 htr15 hpw15 hpc15
  -- Stage 5: .Lreduce512
  obtain ⟨c', im', heRed, hld', htr', hpw', hpc', h1', h2', h10', _, hAgOut, hMod⟩ :=
    hred (cR := { setSReg s15 .x0 (BitVec.ofNat 32 (pc + 1280) + 2#32) with
        pc := BitVec.ofNat 32 redPc }) (spR := sp') (outR := out)
      hld15 (by simpa only [setSReg] using htr15) (by simpa only [setSReg] using hpw15) rfl
      (by simpa only [setSReg] using h2_15) (by simpa only [setSReg] using hOutVal)
      (by omega) (by omega) (by omega) hoLo hoHi hoAl (by omega)
  simp only [setSReg] at hpc' h1' hMod
  rw [hRaVal] at hpc' h1'
  rw [hsp'Restore] at h2'
  let im15 := sqrWrite14 im sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11
  have hRead12 : readWords im15 sp' 12 = [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11] :=
    sqrWrite14_read12 im sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 hsp'Hi56 hsp'Al
  have hAgOut' : imemAgreeOutside im15 im' (out.toNat / 4) (out.toNat / 4 + 8) := hAgOut
  have hMod' : limbs32Val (readWords im' out 8) % p25519 =
      limbs32Val (readWords im15 sp' 12 ++
        [s15.regs.X3, s15.eventMask, s15.regs.X6, s15.regs.X5]) % p25519 := hMod
  have heAll := he04.trans (he59.trans (he1015.trans (heJal.trans heRed)))
  have heFinal := coreExec_castEvs (feSqrRegEvs pc redPc) heAll (by simp only [feSqrRegEvs,
    List.append_assoc])
  refine ⟨c', im', heFinal, hld', htr', hpw', hpc', h1', h2', h10', ?_, ?_⟩
  · intro idx hSp hOut
    rw [hAgOut' idx hOut]
    exact sqrWrite14_outside im sp' ra out T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 hsp'Hi56 hsp'Al
      idx (by omega)
  · rw [hRead12, h3_15, hem15, h6_15, h5_15] at hMod'
    rw [hMod']
    have hrec := sqr_comba_recombine
      a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat
      T0.toNat T1.toNat T2.toNat T3.toNat T4.toNat T5.toNat T6.toNat T7.toNat
      T8.toNat T9.toNat T10.toNat T11.toNat T12.toNat T13.toNat T14.toNat
      (sqC14.toNat + dbl14.toNat)
      k0 k1 k2 k3 (dbl4.toNat + sqC4.toNat) k5 k6 k7 k8 (dbl9.toNat + sqC9.toNat)
      k10 k11 k12 k13 w1 w2 w3 (c1_4.toNat + 2 ^ 32 * c2_4.toNat)
      w5 w6 w7 w8 (d1_9.toNat + 2 ^ 32 * d2_9.toNat) w10 w11 w12 w13
      hcol0 hcol1 hcol2 hcol3 hcol4 hcol5 hcol6 hcol7 hcol8 hcol9 hcol10 hcol11 hcol12 hcol13 hcol14
    have hALt : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] < 2 ^ 256 := by
      have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
      have := a4.isLt; have := a5.isLt; have := a6.isLt; have := a7.isLt
      simp only [limbs32Val]; omega
    have hA2Lt : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
        limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] < 2 ^ 256 * 2 ^ 256 :=
      Nat.mul_lt_mul_of_lt_of_lt hALt hALt
    have h15Lt : sqC14.toNat + dbl14.toNat < 2 ^ 32 := by
      have hStep : ∀ (a b c d : Nat), b ≤ d → a * b ≤ c + a * d := fun _ _ _ _ h =>
        Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)
      have hMul : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
          (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
            (sqC14.toNat + dbl14.toNat))))))))))))))) ≤
          limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
            limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] := by
        simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
        rw [← hrec]
        exact hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _
          (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _
          (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _
            (Nat.le_refl _)))))))))))))))
      have h256 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
          2 ^ 32)))))) = 2 ^ 256 := by
        simp only [← Nat.pow_add]
      have hPow : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
          (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
            2 ^ 32)))))))))))))) = 2 ^ 256 * 2 ^ 256 := by
        rw [h256, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
          ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, h256]
      have hLt := Nat.lt_of_le_of_lt hMul hA2Lt
      rw [← hPow] at hLt
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
        (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
        (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
        (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
        (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
          hLt))))))))))))))
    have h15Eq : (sqC14 + dbl14).toNat = sqC14.toNat + dbl14.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt h15Lt]
    exact congrArg (· % p25519)
      (by simpa only [limbs32Val, List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero,
            h15Eq] using hrec)

/-! ## 6. Per-Core Decode Certificates & Public `fe_sqr` / `fe_sqr_reg` Theorems -/

private theorem c0_sqr04_chk : SqrDec0to4 c0Img 0x05b0 (-60) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide⟩

private theorem c0_sqr59_chk : SqrDec5to9 c0Img 0x05b0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
     decide,
   by decide, by decide, by decide⟩

private theorem c0_sqr1015_chk : SqrDec10to15 c0Img 0x05b0 (-1564) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide, by decide, by decide⟩

private theorem c1_sqr04_chk : SqrDec0to4 c1Img 0x0648 (-56) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide⟩

private theorem c1_sqr59_chk : SqrDec5to9 c1Img 0x0648 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
     decide,
   by decide, by decide, by decide⟩

private theorem c1_sqr1015_chk : SqrDec10to15 c1Img 0x0648 (-1540) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide, by decide, by decide⟩

private theorem c2_sqr04_chk : SqrDec0to4 c2Img 0x04c0 (-60) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide⟩

private theorem c2_sqr59_chk : SqrDec5to9 c2Img 0x04c0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
     decide,
   by decide, by decide, by decide⟩

private theorem c2_sqr1015_chk : SqrDec10to15 c2Img 0x04c0 (-1540) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide,
   by decide, by decide, by decide⟩

private noncomputable def c0FeSqrLoadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0598, .lw .x12 .x11 4, 2), (0x059a, .lw .x8 .x11 8, 2), (0x059c, .lw .x9 .x11 12, 2),
   (0x059e, .lw .x13 .x11 20, 2), (0x05a0, .lw .x3 .x11 16, 4), (0x05a4, .lw .x26 .x11 24, 4),
   (0x05a8, .lw .x27 .x11 28, 4), (0x05ac, .bin .add .x4 .x0 .x13, 2),
   (0x05ae, .lw .x11 .x11 0, 2)]

private theorem c0_feSqrLoad_chk : c0Img.decodeSLBlock 0x0598 9 = some c0FeSqrLoadOps := by decide

public section

/-- Core 0 `fe_sqr_reg` (`0x05b0`): squares limbs `(x11,x12,x8,x9,x3,x4,x26,x27)` into `out (x10)`.
-/
theorem c0_fe_sqr_reg_spec {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x05b0#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F30 + 60 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F30 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat - 60) :
    let aLimbs := [c.regs.X11, c.regs.X12, c.regs.X8, c.regs.X9,
      c.regs.X3, c.regs.X4, c.gpioMask, c.eventMask]
    ∃ c' im',
      CoreExec c0Img 0 (feSqrRegEvs 0x05b0 0x0494) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 60) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val aLimbs * limbs32Val aLimbs) % p25519 :=
  fe_sqr_reg_spec_generic c0Img 0 c0_sqr04_chk c0_sqr59_chk c0_sqr1015_chk
    rfl ⟨by omega, by omega, by omega⟩ rfl (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
      obtain ⟨c', im', a, b, c, d, e, f, g, h, _, _, j, k, l⟩ :=
        c0_reduce512_spec h1 h2 h3 h4 h5 h6 h7 (by omega) h9 h10 h11 h12
          (by rcases h13 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      exact ⟨c', im', a, b, c, d, e, f, g, h, k, j, l⟩)
    hload hnt hnp hpc hsp ha0 hspLo hspHi hspAl hoLo hoHi hoAl hdisj

/-- Core 0 `fe_sqr` (`0x0598`): loads `aPtr (x11)` into registers and falls through to `fe_sqr_reg`.
-/
theorem c0_fe_sqr_spec {c : BioCoreState} {im : Imem} {sp out aPtr : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0598#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (ha1 : c.regs.X11 = aPtr)
    (haHi : aPtr.toNat + 32 ≤ 0x1000) (haAl : aPtr.toNat % 4 = 0)
    (hspLo : 0x0F30 + 60 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F30 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat - 60) :
    ∃ c' im',
      CoreExec c0Img 0 c0FeSqrEvs c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 60) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val (readWords im aPtr 8) * limbs32Val (readWords im aPtr 8)) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, cout, ca1, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ha0 ha1 ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp.symm with rfl
  rcases ha0.symm with rfl; rcases ha1.symm with rfl
  have hLoc : ∀ k, k ≤ 28 → k % 4 = 0 → isLocalWordAddr (aPtr + BitVec.ofNat 32 k) := fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have hpL : SLBlockPre3 c0Img 0 c0FeSqrLoadOps
      ⟨0x0598#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, out, aPtr, x12, x13, x14, x15⟩,
        x26, x27, false, none⟩ im [] := by
    dsimp only [c0FeSqrLoadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨hLoc 4 (by omega) rfl, hLoc 8 (by omega) rfl, hLoc 12 (by omega) rfl,
      hLoc 20 (by omega) rfl, hLoc 16 (by omega) rfl, hLoc 24 (by omega) rfl,
      hLoc 28 (by omega) rfl, trivial, hLoc 0 (by omega) rfl, trivial⟩
  obtain ⟨heL, _, _, _⟩ := sqr_coreExec_of_sl_eq c0Img 0 0x0598 9 c0FeSqrLoadOps c0_feSqrLoad_chk
    hload rfl rfl rfl hpL
  dsimp only [c0FeSqrLoadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heL
  simp only [show (0x0598#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 +
      2#32 + 2#32 = 0x05b0#32 from rfl, BitVec.zero_add, BitVec.add_zero,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl] at heL
  obtain ⟨c', im', heS, hld', htr', hpw', hpc', h1', h2', h10', hAg, hMod⟩ :=
    c0_fe_sqr_reg_spec (c := ⟨0x05b0#32,
      ⟨ra, sp, im.readWord ((aPtr + 16#32).extractLsb' 2 10),
        im.readWord ((aPtr + 20#32).extractLsb' 2 10), x5, x6, x7,
        im.readWord ((aPtr + 8#32).extractLsb' 2 10),
        im.readWord ((aPtr + 12#32).extractLsb' 2 10), out,
        im.readWord (aPtr.extractLsb' 2 10),
        im.readWord ((aPtr + 4#32).extractLsb' 2 10),
        im.readWord ((aPtr + 20#32).extractLsb' 2 10), x14, x15⟩,
      im.readWord ((aPtr + 24#32).extractLsb' 2 10),
      im.readWord ((aPtr + 28#32).extractLsb' 2 10), false, none⟩)
      (sp := sp) (out := out) hload rfl rfl rfl rfl rfl hspLo hspHi hspAl hoLo hoHi hoAl hdisj
  have hRw : readWords im aPtr 8 =
      [im.readWord (aPtr.extractLsb' 2 10), im.readWord ((aPtr + 4#32).extractLsb' 2 10),
       im.readWord ((aPtr + 8#32).extractLsb' 2 10), im.readWord ((aPtr + 12#32).extractLsb' 2 10),
       im.readWord ((aPtr + 16#32).extractLsb' 2 10), im.readWord ((aPtr + 20#32).extractLsb' 2 10),
       im.readWord ((aPtr + 24#32).extractLsb' 2 10),
       im.readWord ((aPtr + 28#32).extractLsb' 2 10)] := by
    simp only [readWords, bv32_add_assoc_const]; rfl
  refine ⟨c', im', ?_, hld', htr', hpw', hpc', h1', h2', h10', hAg, ?_⟩
  · simpa only [c0FeSqrEvs, locEvs, c0FeSqrLoadOps, List.map, List.append_assoc] using heL.trans heS
  · simpa only [hRw] using hMod

/-- Core 1 `fe_sqr` / `fe_sqr_reg` (`0x0648`, `frameSz = 56`). -/
theorem c1_fe_sqr_spec {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0648#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F64 + 56 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F64 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat - 56) :
    let aLimbs := [c.regs.X11, c.regs.X12, c.regs.X8, c.regs.X9,
      c.regs.X3, c.regs.X4, c.gpioMask, c.eventMask]
    ∃ c' im',
      CoreExec c1Img 1 (feSqrRegEvs 0x0648 0x0544) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 56) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val aLimbs * limbs32Val aLimbs) % p25519 :=
  fe_sqr_reg_spec_generic c1Img 1 c1_sqr04_chk c1_sqr59_chk c1_sqr1015_chk
    rfl ⟨by omega, by omega, by omega⟩ rfl (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
      obtain ⟨c', im', a, b, c, d, e, f, g, h, _, _, j, k, l⟩ :=
        c1_reduce512_spec h1 h2 h3 h4 h5 h6 h7 (by omega) h9 h10 h11 h12
          (by rcases h13 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      exact ⟨c', im', a, b, c, d, e, f, g, h, k, j, l⟩)
    hload hnt hnp hpc hsp ha0 hspLo hspHi hspAl hoLo hoHi hoAl hdisj

/-- Core 2 `fe_sqr` / `fe_sqr_reg` (`0x04c0`, `frameSz = 60`). -/
theorem c2_fe_sqr_spec {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x04c0#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F3C + 60 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F3C ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat - 60) :
    let aLimbs := [c.regs.X11, c.regs.X12, c.regs.X8, c.regs.X9,
      c.regs.X3, c.regs.X4, c.gpioMask, c.eventMask]
    ∃ c' im',
      CoreExec c2Img 2 (feSqrRegEvs 0x04c0 0x03bc) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 60) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val aLimbs * limbs32Val aLimbs) % p25519 :=
  fe_sqr_reg_spec_generic c2Img 2 c2_sqr04_chk c2_sqr59_chk c2_sqr1015_chk
    rfl ⟨by omega, by omega, by omega⟩ rfl (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
      obtain ⟨c', im', a, b, c, d, e, f, g, h, _, _, j, k, l⟩ :=
        c2_reduce512_spec h1 h2 h3 h4 h5 h6 h7 (by omega) h9 h10 h11 h12
          (by rcases h13 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      exact ⟨c', im', a, b, c, d, e, f, g, h, k, j, l⟩)
    hload hnt hnp hpc hsp ha0 hspLo hspHi hspAl hoLo hoHi hoAl hdisj

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
