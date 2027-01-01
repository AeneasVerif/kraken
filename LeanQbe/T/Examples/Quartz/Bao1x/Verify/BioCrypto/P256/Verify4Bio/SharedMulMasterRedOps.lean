/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs

/-!
# Shared 2-Core Montgomery Reduction (`P256.Verify4Bio.SharedMulMasterRed`)

Exact `CoreIoExec` proof for the 190-instruction straight-line P-256 Montgomery reduction
shared instruction-for-instruction between Core 0 (`0x02f0..0x0570`, `F0`) and Core 2
(`0x03e8..0x0668`, `F1`), combining local low product `L[0..10]` (`0..40(sp)`) with the
13-word slave product `H[0..12]` popped from `DIST_FIFO`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem)
open Kraken.RISCV

@[expose] public section

def masterCid (isC0 : Bool) : CoreId := if isC0 then 0 else 2
def masterFid (isC0 : Bool) : FifoId := if isC0 then 0 else 1
def masterRedBase (isC0 : Bool) : Nat := if isC0 then 0x02f0 else 0x03e8

private theorem w32_add_w32 (a b : Nat) : w32 a + w32 b = w32 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])

private theorem blk_pc {ops : List (Nat × MegaMiniOp × Nat)} {c0 : CSt} {im0 : Imem} {pops : L32}
    {pc n : Nat} (hpc : c0.pc = w32 pc) (hsz : blockBytes ops = n) :
    (evalMegaBlock ops c0 im0 pops).1.pc = w32 (pc + n) := by
  rw [evalMegaBlock_pc, hpc, hsz, w32_add_w32]

private theorem blk_pc2 {ops : List (Nat × MegaMiniOp × Nat)} {c0 : CSt} {im0 : Imem} {pops : L32}
    {b o o' : Nat} (n : Nat) (hpc : c0.pc = w32 (b + o)) (hsz : blockBytes ops = n)
    (hadd : o + n = o') :
    (evalMegaBlock ops c0 im0 pops).1.pc = w32 (b + o') := by
  rw [blk_pc hpc hsz, Nat.add_assoc, hadd]

/-! ## 1. Linear Step Helpers, Carry Arithmetic, & Telescoping Identity -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }

private theorem getSReg_stepC_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true)
    (v : W32) (sz : Nat) : getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]

private theorem getSReg_stepC_ne (c : CSt) {r1 r2 : Reg} (hne : r1 ≠ r2)
    (v : W32) (sz : Nat) : getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v]

private theorem getSReg_stepC_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true)
    (v : W32) (sz : Nat) : getSReg (stepC c r2 v sz) r1 = getSReg c r1 :=
  getSReg_stepC_ne c (reg_bne_ne hne) v sz

private theorem getSReg_stepC_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' :=
  (getSReg_stepC_ne c hne v sz).trans h

private theorem eval_step_bin {pc sz : Nat} {bop : MegaBinOp} {rd rs1 rs2 : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v1 v2 : W32}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) :
    (evalMegaBlock ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops).1 =
      (evalMegaBlock rest (stepC c rd (evalMegaBinOp bop v1 v2) sz) im pops).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := c.pc + w32 sz }
    im pops).1 = _
  rw [h1, h2]

private theorem eval_step_imm {pc sz : Nat} {iop : MegaImmOp} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v1 : W32}
    (h1 : getSReg c rs1 = v1) :
    (evalMegaBlock ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops).1 =
      (evalMegaBlock rest (stepC c rd (evalMegaImmOp c.pc iop v1 imm) sz) im pops).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (evalMegaImmOp c.pc iop (getSReg c rs1) imm) with pc := c.pc + w32 sz }
    im pops).1 = _
  rw [h1]

private theorem eval_step_imm_eq {pc sz : Nat} {iop : MegaImmOp} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v1 v : W32}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v) :
    (evalMegaBlock ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops).1 =
      (evalMegaBlock rest (stepC c rd v sz) im pops).1 := by
  rw [eval_step_imm h1, hv]

private theorem eval_step_lw {pc sz : Nat} {rd base : Reg} {ofs : Int64} {ofs32 : W32}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {bv v : W32}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v) :
    (evalMegaBlock ((pc, .lw rd base ofs, sz) :: rest) c im pops).1 =
      (evalMegaBlock rest (stepC c rd v sz) im pops).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
      with pc := c.pc + w32 sz } im pops).1 = _
  rw [hb, hofs, hv]

private theorem eval_step_popAdd {pc sz : Nat} {rd rs1 : Reg} {f : FifoId}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {h : W32} {tl : L32} {v1 : W32}
    (h1 : getSReg c rs1 = v1) :
    (evalMegaBlock ((pc, .fifoPopAdd rd rs1 f, sz) :: rest) c im (h :: tl)).1 =
      (evalMegaBlock rest (stepC c rd (v1 + h) sz) im tl).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (getSReg c rs1 + h) with pc := c.pc + w32 sz } im tl).1 = _
  rw [h1]

private theorem pre_step_lw {cid : CoreId} {pc sz : Nat} {rd base : Reg} {ofs : Int64}
    {ofs32 : W32} {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    {bv v : W32} (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  refine ⟨?_, ?_⟩
  · change isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
    rw [hb, hofs]
    exact hloc
  · unfold stepC at hrest
    change MegaBlockPre cid rest
      { setSReg c rd (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
        with pc := c.pc + w32 sz } im pops
    rw [hb, hofs, hv]
    exact hrest
private theorem pre_step_bin {cid : CoreId} {pc sz : Nat} {bop : MegaBinOp} {rd rs1 rs2 : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    (hrest : MegaBlockPre cid rest
      (stepC c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) sz) im pops) :
    MegaBlockPre cid ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_step_popAdd {cid : CoreId} {pc sz : Nat} {rd rs1 : Reg} {f : FifoId}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {h : W32} {tl : L32}
    (hrest : MegaBlockPre cid rest (stepC c rd (getSReg c rs1 + h) sz) im tl) :
    MegaBlockPre cid ((pc, .fifoPopAdd rd rs1 f, sz) :: rest) c im (h :: tl) := by
  unfold stepC at hrest
  exact ⟨List.cons_ne_nil h tl, hrest⟩

private def isPureMegaOp : MegaMiniOp → Bool
  | .bin _ _ _ _ | .imm _ _ _ _ | .nop => true
  | _ => false

private theorem pre_of_all_pure {cid : CoreId} {ops : List (Nat × MegaMiniOp × Nat)}
    (h : ops.all (fun p => isPureMegaOp p.2.1) = true) :
    ∀ c im pops, MegaBlockPre cid ops c im pops := by
  induction ops with
  | nil =>
    intro _ _ _
    trivial
  | cons hd tl ih =>
    intro c im pops
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | bin _ _ _ _ | imm _ _ _ _ | nop => exact ⟨trivial, ih h.2 _ _ _⟩
    | _ => cases h.1

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | (apply getSReg_stepC_same; focus (first | rfl | assumption))
    | apply (getSReg_stepC_ne' _ rfl _ _).trans
    | (apply getSReg_stepC_ne_last; focus (first | assumption | (apply Ne.symm; assumption)))
    | assumption)

local macro "sframe" : tactic =>
  `(tactic| (repeat (apply getSReg_stepC_ne_last; focus assumption)) <;> rfl)

local macro "msteps" : tactic =>
  `(tactic| repeat first
    | rw [eval_step_bin (by sreg) (by sreg)]
    | rw [eval_step_imm (by sreg)]
    | rw [eval_step_popAdd (by sreg)])

private theorem bv32_xori_neg1_toNat (x : W32) :
    (x ^^^ (-1 : Int64).toBitVec.setWidth 32).toNat + x.toNat = 2 ^ 32 - 1 := by
  have hnot : x ^^^ (-1 : Int64).toBitVec.setWidth 32 = ~~~x := by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = BitVec.allOnes 32 from by decide]
    exact BitVec.eq_of_getElem_eq fun i hi => by
      simp only [BitVec.getElem_xor, BitVec.getElem_allOnes, BitVec.getElem_not, Bool.xor_true]
  rw [hnot, BitVec.toNat_not]
  have := x.isLt
  lia

private theorem ult_bit_le (a b : W32) :
    (if a.ult b then (1#32 : W32) else 0#32).toNat ≤ 1 := by
  cases a.ult b <;> decide

private theorem add_carry_nat (x y : W32) :
    (x + y).toNat + (if (x + y).ult y then (1#32 : W32) else 0#32).toNat * 2 ^ 32 =
      x.toNat + y.toNat := by
  have h := bv32_add_carry x y
  cases hb : (x + y).ult y <;> simp [hb] at h ⊢ <;> lia

private theorem add_carry_nat_comm (x y : W32) :
    (x + y).toNat + (if (x + y).ult x then (1#32 : W32) else 0#32).toNat * 2 ^ 32 =
      x.toNat + y.toNat := by
  have h := add_carry_nat y x
  rw [BitVec.add_comm y x] at h
  lia

private theorem sub_add_one_nat (x y : W32) :
    (x - y).toNat + (1#32 - if x.ult y then 1#32 else 0#32).toNat * 2 ^ 32 =
      x.toNat + (2 ^ 32 - y.toNat) := by
  have h := bv32_sub_borrow x y
  have hy := y.isLt
  cases hb : x.ult y <;> simp [hb] at h ⊢ <;> lia

private theorem w32_add2_toNat {a b : W32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem w32_add3_toNat {a b c : W32} (h : a.toNat + b.toNat + c.toNat < 2 ^ 32) :
    (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
  rw [w32_add2_toNat (by rw [w32_add2_toNat (by lia)]; lia), w32_add2_toNat (by lia)]

private theorem add2_carry_spec (a b c : W32) :
    let s1 := a + b
    let k1 : W32 := if s1.ult b then 1#32 else 0#32
    let out := s1 + c
    let k2 : W32 := if out.ult c then 1#32 else 0#32
    (k2 + k1).toNat ≤ 2 ∧
    out.toNat + (k2 + k1).toNat * 2 ^ 32 = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have e1 := add_carry_nat a b
  have e2 := add_carry_nat (a + b) c
  have h1 := ult_bit_le (a + b) b
  have h2 := ult_bit_le (a + b + c) c
  have ha := w32_add2_toNat (by lia :
    (if (a + b + c).ult c then (1#32 : W32) else 0#32).toNat +
    (if (a + b).ult b then (1#32 : W32) else 0#32).toNat < 2 ^ 32)
  exact ⟨by lia, by rw [ha]; grind⟩

private theorem add2_carry_comm_spec (a b c : W32) (hb : b.toNat ≤ 1) :
    let s1 := a + b
    let k1 : W32 := if s1.ult b then 1#32 else 0#32
    let out := s1 + c
    let k2 : W32 := if out.ult s1 then 1#32 else 0#32
    (k2 + k1).toNat ≤ 1 ∧
    out.toNat + (k2 + k1).toNat * 2 ^ 32 = a.toNat + c.toNat + b.toNat := by
  dsimp only
  have e1 := add_carry_nat a b
  have e2 := add_carry_nat_comm (a + b) c
  have h1 := ult_bit_le (a + b) b
  have h2 := ult_bit_le (a + b + c) (a + b)
  have := a.isLt
  have := c.isLt
  have := (a + b).isLt
  have := (a + b + c).isLt
  have ha := w32_add2_toNat (by lia :
    (if (a + b + c).ult (a + b) then (1#32 : W32) else 0#32).toNat +
    (if (a + b).ult b then (1#32 : W32) else 0#32).toNat < 2 ^ 32)
  exact ⟨by lia, by rw [ha]; grind⟩

private theorem add2_cin_spec (acc cin bVal dVal : W32) (hcin : cin.toNat ≤ 4) :
    let s1 := acc + bVal
    let k1 : W32 := if s1.ult bVal then 1#32 else 0#32
    let out := dVal + s1
    let k2 : W32 := if out.ult s1 then 1#32 else 0#32
    (cin + k1 + k2).toNat ≤ 6 ∧
    out.toNat + (cin + k1 + k2).toNat * 2 ^ 32 =
      acc.toNat + cin.toNat * 2 ^ 32 + bVal.toNat + dVal.toNat := by
  dsimp only
  have e1 := add_carry_nat acc bVal
  have e2 := add_carry_nat dVal (acc + bVal)
  have h1 := ult_bit_le (acc + bVal) bVal
  have h2 := ult_bit_le (dVal + (acc + bVal)) (acc + bVal)
  have ha := w32_add3_toNat (by lia :
    cin.toNat + (if (acc + bVal).ult bVal then (1#32 : W32) else 0#32).toNat +
    (if (dVal + (acc + bVal)).ult (acc + bVal) then (1#32 : W32) else 0#32).toNat < 2 ^ 32)
  exact ⟨by lia, by rw [ha]; grind⟩

private theorem add3_xori_spec (pVal cin nVal aVal : W32) :
    let nv := nVal ^^^ (-1 : Int64).toBitVec.setWidth 32
    let s1 := pVal + cin
    let k1 : W32 := if s1.ult cin then 1#32 else 0#32
    let s2 := s1 + nv
    let k2 : W32 := if s2.ult nv then 1#32 else 0#32
    let s3 := s2 + aVal
    let k3 : W32 := if s3.ult aVal then 1#32 else 0#32
    (k1 + k2 + k3).toNat ≤ 3 ∧
    s3.toNat + (k1 + k2 + k3).toNat * 2 ^ 32 =
      pVal.toNat + cin.toNat + (2 ^ 32 - 1 - nVal.toNat) + aVal.toNat := by
  dsimp only
  let nv := nVal ^^^ (-1 : Int64).toBitVec.setWidth 32
  have hnv : nv.toNat + nVal.toNat = 2 ^ 32 - 1 := bv32_xori_neg1_toNat nVal
  have e1 := add_carry_nat pVal cin
  have e2 := add_carry_nat (pVal + cin) nv
  have e3 := add_carry_nat (pVal + cin + nv) aVal
  have h1 := ult_bit_le (pVal + cin) cin
  have h2 := ult_bit_le (pVal + cin + nv) nv
  have h3 := ult_bit_le (pVal + cin + nv + aVal) aVal
  have := nVal.isLt
  have ha := w32_add3_toNat (by lia :
    (if (pVal + cin).ult cin then (1#32 : W32) else 0#32).toNat +
    (if (pVal + cin + nv).ult nv then (1#32 : W32) else 0#32).toNat +
    (if (pVal + cin + nv + aVal).ult aVal then (1#32 : W32) else 0#32).toNat < 2 ^ 32)
  exact ⟨by rw [ha]; lia, by rw [ha]; grind⟩

private theorem add2_xori_spec (p14 c13 q7 : W32) :
    let nv := q7 ^^^ (-1 : Int64).toBitVec.setWidth 32
    let s1 := p14 + c13
    let k1 : W32 := if s1.ult c13 then 1#32 else 0#32
    let s2 := s1 + nv
    let k2 : W32 := if s2.ult nv then 1#32 else 0#32
    (k1 + k2).toNat ≤ 2 ∧
    s2.toNat + (k1 + k2).toNat * 2 ^ 32 = p14.toNat + c13.toNat + (2 ^ 32 - 1 - q7.toNat) := by
  dsimp only
  let nv := q7 ^^^ (-1 : Int64).toBitVec.setWidth 32
  have hnv : nv.toNat + q7.toNat = 2 ^ 32 - 1 := bv32_xori_neg1_toNat q7
  have e1 := add_carry_nat p14 c13
  have e2 := add_carry_nat (p14 + c13) nv
  have h1 := ult_bit_le (p14 + c13) c13
  have h2 := ult_bit_le (p14 + c13 + nv) nv
  have := q7.isLt
  have ha := w32_add2_toNat (by lia :
    (if (p14 + c13).ult c13 then (1#32 : W32) else 0#32).toNat +
    (if (p14 + c13 + nv).ult nv then (1#32 : W32) else 0#32).toNat < 2 ^ 32)
  exact ⟨by rw [ha]; lia, by rw [ha]; grind⟩

private theorem int_sub_of_add {a b c : Int} (h : a + b = c) : a = c - b := by lia

private theorem int_sub_of_add_r {a b c : Int} (h : a = b + c) : b = a - c := by lia

theorem tele_montRed8 (B q0 q1 q2 q3 q4 q5 q6 q7 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    u0 u1 u2 u3 u4 u5 u6 u7 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 a4 : Int)
    (e3 : q3 + c3 * B = p3 + q0)
    (e4 : q4 + c4 * B = p4 + q1 + c3)
    (e5 : q5 + c5 * B = p5 + q2 + c4)
    (e6 : q6 + c6 * B = p6 + q3 + q0 + c5)
    (e7 : q7 + c7 * B = p7 + (B - q0) + q4 + q1 + c6)
    (e8 : u0 + c8 * B = p8 + c7 + (B - 1 - q1) + q5 + q2 + q0)
    (e9 : u1 + c9 * B = p9 + c8 + (B - 1 - q2) + q6 + q3 + q1)
    (e10 : u2 + c10 * B = p10 + c9 + (B - 1 - q3) + q7 + q4 + q2)
    (e11 : u3 + c11 * B = p11 + c10 + (B - 1 - q4) + q5 + q3)
    (e12 : u4 + c12 * B = p12 + c11 + (B - 1 - q5) + q6 + q4)
    (e13 : u5 + c13 * B = p13 + c12 + (B - 1 - q6) + q7 + q5)
    (e14 : u6 + c14 * B = p14 + c13 + (B - 1 - q7) + q6)
    (e15 : u7 + a4 * B + 1 = p15 + c14 + q7) :
    let P := q0 + B * (q1 + B * (q2 + B * (p3 + B * (p4 + B * (p5 + B * (p6 + B * (p7 +
      B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B *
        p15))))))))))))))
    let Q := q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))
    let U := u0 + B * (u1 + B * (u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))))))
    P + Q * (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) = (U + a4 * B ^ 8) * B ^ 8 := by
  have hp3 := int_sub_of_add_r e3
  have hp4 := int_sub_of_add (int_sub_of_add_r e4)
  have hp5 := int_sub_of_add (int_sub_of_add_r e5)
  have hp6 := int_sub_of_add (int_sub_of_add (int_sub_of_add_r e6))
  have hp7 := int_sub_of_add (int_sub_of_add (int_sub_of_add (int_sub_of_add_r e7)))
  have hu0 := int_sub_of_add e8
  have hu1 := int_sub_of_add e9
  have hu2 := int_sub_of_add e10
  have hu3 := int_sub_of_add e11
  have hu4 := int_sub_of_add e12
  have hu5 := int_sub_of_add e13
  have hu6 := int_sub_of_add e14
  have hu7 := int_sub_of_add (int_sub_of_add e15)
  clear e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  dsimp only
  rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hp3, hp4, hp5, hp6, hp7]
  clear hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hp3 hp4 hp5 hp6 hp7
  grobner

/-! ## 2. Certified Micro-Block Definitions (`<= 15` Ops Each) -/

noncomputable def popAddLOps (pc : Nat) (f : FifoId) (spOff : Int64) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x14 .x2 spOff, 2), (pc + 0x02, .bin .add .x14 .x14 .x6, 2),
   (pc + 0x04, .bin .sltu .x1 .x14 .x6, 4), (pc + 0x08, .fifoPopAdd .x13 .x14 f, 4),
   (pc + 0x0c, .bin .sltu .x6 .x13 .x14, 4), (pc + 0x10, .bin .add .x6 .x6 .x1, 4)]

noncomputable def redChunk0Ops (b : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x00, .lw .x8 .x2 0, 2), (b + 0x02, .lw .x9 .x2 4, 2),
   (b + 0x04, .lw .x3 .x2 8, 2), (b + 0x06, .lw .x14 .x2 12, 2),
   (b + 0x08, .fifoPopAdd .x13 .x14 f, 4), (b + 0x0c, .bin .sltu .x6 .x13 .x14, 4),
   (b + 0x10, .bin .add .x4 .x13 .x8, 4), (b + 0x14, .bin .sltu .x5 .x4 .x8, 4)]

noncomputable def redCol12Ops (pc : Nat) (dst src : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add dst .x13 src, 4), (pc + 0x04, .bin .sltu .x14 dst src, 4),
   (pc + 0x08, .bin .add dst dst .x5, 4), (pc + 0x0c, .bin .sltu .x5 dst .x5, 4),
   (pc + 0x10, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redCol3Ops (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x11 .x13 .x4, 4), (pc + 0x04, .bin .sltu .x14 .x11 .x4, 4),
   (pc + 0x08, .bin .add .x11 .x11 .x8, 4), (pc + 0x0c, .bin .sltu .x15 .x11 .x8, 4),
   (pc + 0x10, .bin .add .x14 .x14 .x15, 2), (pc + 0x12, .bin .add .x11 .x11 .x5, 2),
   (pc + 0x14, .bin .sltu .x5 .x11 .x5, 4), (pc + 0x18, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redCol4OpsA (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .sub .x12 .x13 .x8, 4), (pc + 0x04, .bin .sltu .x15 .x13 .x8, 4),
   (pc + 0x08, .imm .addi .x14 .x0 1, 4), (pc + 0x0c, .bin .sub .x15 .x14 .x15, 4),
   (pc + 0x10, .bin .add .x12 .x12 .x26, 4), (pc + 0x14, .bin .sltu .x14 .x12 .x26, 4),
   (pc + 0x18, .bin .add .x15 .x15 .x14, 2)]

noncomputable def redCol4OpsB (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x12 .x12 .x9, 2), (pc + 0x02, .bin .sltu .x14 .x12 .x9, 4),
   (pc + 0x06, .bin .add .x15 .x15 .x14, 2), (pc + 0x08, .bin .add .x12 .x12 .x5, 2),
   (pc + 0x0a, .bin .sltu .x5 .x12 .x5, 4), (pc + 0x0e, .bin .add .x5 .x5 .x15, 4)]

noncomputable def redCol8910OpsA (pc : Nat) (notReg rA : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .imm .xori .x15 notReg (-1), 4), (pc + 0x04, .bin .add .x13 .x13 .x5, 4),
   (pc + 0x08, .bin .sltu .x5 .x13 .x5, 4), (pc + 0x0c, .bin .add .x13 .x13 .x15, 4),
   (pc + 0x10, .bin .sltu .x14 .x13 .x15, 4), (pc + 0x14, .bin .add .x5 .x5 .x14, 2),
   (pc + 0x16, .bin .add .x13 .x13 rA, 2), (pc + 0x18, .bin .sltu .x14 .x13 rA, 4),
   (pc + 0x1c, .bin .add .x5 .x5 .x14, 2)]

noncomputable def redCol8910OpsB (pc : Nat) (rB dst : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x13 .x13 rB, 2), (pc + 0x02, .bin .sltu .x14 .x13 rB, 4),
   (pc + 0x06, .bin .add .x5 .x5 .x14, 2), (pc + 0x08, .bin .add dst dst .x13, 2),
   (pc + 0x0a, .bin .sltu .x14 dst .x13, 4), (pc + 0x0e, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redPopAddCOps (pc : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .fifoPopAdd .x13 .x6 f, 4), (pc + 0x04, .bin .sltu .x6 .x13 .x6, 4)]

noncomputable def redAddDstOps (pc : Nat) (dst : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add dst dst .x13, 2), (pc + 0x02, .bin .sltu .x14 dst .x13, 4),
   (pc + 0x06, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redCol14OpsA (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .imm .xori .x15 .x12 (-1), 4), (pc + 0x04, .bin .add .x13 .x13 .x5, 4),
   (pc + 0x08, .bin .sltu .x5 .x13 .x5, 4), (pc + 0x0c, .bin .add .x13 .x13 .x15, 4),
   (pc + 0x10, .bin .sltu .x14 .x13 .x15, 4), (pc + 0x14, .bin .add .x5 .x5 .x14, 2)]

noncomputable def redCol15Ops (pc : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .fifoPopAdd .x13 .x6 f, 4), (pc + 0x04, .bin .add .x13 .x13 .x5, 4),
   (pc + 0x08, .bin .sltu .x5 .x13 .x5, 4), (pc + 0x0c, .bin .add .x12 .x12 .x13, 4),
   (pc + 0x10, .bin .sltu .x14 .x12 .x13, 4), (pc + 0x14, .imm .sltiu .x15 .x12 1, 4),
   (pc + 0x18, .bin .add .x5 .x5 .x14, 2), (pc + 0x1a, .imm .addi .x12 .x12 (-1), 2),
   (pc + 0x1c, .bin .sub .x14 .x5 .x15, 4), (pc + 0x20, .lw .x1 .x2 44, 2),
   (pc + 0x22, .lw .x10 .x2 48, 2)]

/-! ## 3. Compact Decoding Certificates (`by decide` for C0 & C2) -/

theorem cert_red0 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0) 8 =
      some (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) := by cases isC0 <;> decide

theorem cert_popAddL (isC0 : Bool) (i : Fin 7) :
    let (off, spOff) := match i.1 with
      | 0 => (0x18, (16 : Int64)) | 1 => (0x40, 20) | 2 => (0x68, 24)
      | 3 => (0x98, 28) | 4 => (0xd8, 32) | 5 => (0x11c, 36) | _ => (0x160, 40)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 6 =
      some (popAddLOps (masterRedBase isC0 + off) (masterFid isC0) spOff) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    dsimp only
    cases isC0 <;> decide

theorem cert_redCol12 (isC0 : Bool) (i : Fin 2) :
    let (off, dst, src) := match i.1 with
      | 0 => (0x2c, Reg.x26, Reg.x9) | _ => (0x54, Reg.x27, Reg.x3)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 5 =
      some (redCol12Ops (masterRedBase isC0 + off) dst src) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ =>
    dsimp only
    cases isC0 <;> decide

theorem cert_redCol3 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0x7c) 8 =
      some (redCol3Ops (masterRedBase isC0 + 0x7c)) := by cases isC0 <;> decide

theorem cert_redCol4A (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0xac) 7 =
      some (redCol4OpsA (masterRedBase isC0 + 0xac)) := by cases isC0 <;> decide

theorem cert_redCol4B (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0xc6) 6 =
      some (redCol4OpsB (masterRedBase isC0 + 0xc6)) := by cases isC0 <;> decide

theorem cert_redColA (isC0 : Bool) (i : Fin 6) :
    let (off, nr, rA) := match i.1 with
      | 0 => (0xec, Reg.x9, Reg.x27) | 1 => (0x130, Reg.x3, Reg.x11)
      | 2 => (0x174, Reg.x4, Reg.x12) | 3 => (0x1ac, Reg.x26, Reg.x27)
      | 4 => (0x1dc, Reg.x27, Reg.x11) | _ => (0x20c, Reg.x11, Reg.x12)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 9 =
      some (redCol8910OpsA (masterRedBase isC0 + off) nr rA) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    dsimp only
    cases isC0 <;> decide

theorem cert_redCol8910B (isC0 : Bool) (i : Fin 3) :
    let (off, rB, dst) := match i.1 with
      | 0 => (0x10a, Reg.x3, Reg.x8) | 1 => (0x14e, Reg.x4, Reg.x9)
      | _ => (0x192, Reg.x26, Reg.x3)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 6 =
      some (redCol8910OpsB (masterRedBase isC0 + off) rB dst) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ =>
    dsimp only
    cases isC0 <;> decide

theorem cert_redPopAddC (isC0 : Bool) (i : Fin 4) :
    let off := match i.1 with | 0 => 0x1a4 | 1 => 0x1d4 | 2 => 0x204 | _ => 0x234
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 2 =
      some (redPopAddCOps (masterRedBase isC0 + off) (masterFid isC0)) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp only
    cases isC0 <;> decide

theorem cert_redAddDst (isC0 : Bool) (i : Fin 4) :
    let (off, dst) := match i.1 with
      | 0 => (0x1ca, Reg.x4) | 1 => (0x1fa, Reg.x26)
      | 2 => (0x22a, Reg.x27) | _ => (0x252, Reg.x11)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 3 =
      some (redAddDstOps (masterRedBase isC0 + off) dst) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp only
    cases isC0 <;> decide

theorem cert_redCol14A (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0x23c) 6 =
      some (redCol14OpsA (masterRedBase isC0 + 0x23c)) := by cases isC0 <;> decide

theorem cert_redCol15 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0x25c) 11 =
      some (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) := by cases isC0 <;> decide

/-! ## 4. Micro-Block `CoreIoExec` Steps (Each `<= 11` Ops, Opaque Outputs) -/

theorem popAddL_exec (isC0 : Bool) (pc : Nat) (spOff : Int64)
    (hcert : decodeMegaBlock (masterCid isC0) pc 6 = some (popAddLOps pc (masterFid isC0) spOff))
    (c0 : CSt) (im0 : Imem) (sp lVal hVal cPin : W32)
    (hcPin : cPin.toNat ≤ 1)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h2 : getSReg c0 .x2 = sp) (h6 : getSReg c0 .x6 = cPin)
    (hloc : isLocalWordAddr (sp + spOff.toBitVec.setWidth 32))
    (hval : im0.readWord ((sp + spOff.toBitVec.setWidth 32).extractLsb' 2 10) = lVal) :
    ∃ tr c1 pVal cPout,
      commProj tr = [.fifoPop (masterFid isC0) hVal] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = pVal ∧ getSReg c1 .x6 = cPout ∧
      cPout.toNat ≤ 1 ∧ pVal.toNat + cPout.toNat * 2 ^ 32 = lVal.toNat + hVal.toNat + cPin.toNat ∧
      ∀ reg, reg ≠ .x14 → reg ≠ .x1 → reg ≠ .x13 → reg ≠ .x6 →
        getSReg c1 reg = getSReg c0 reg := by
  let s1 := lVal + cPin
  let k1 : W32 := if s1.ult cPin then 1#32 else 0#32
  let pVal := s1 + hVal
  let k2 : W32 := if pVal.ult s1 then 1#32 else 0#32
  obtain ⟨hcLe, hsum⟩ := add2_carry_comm_spec lVal cPin hVal hcPin
  have hpre : MegaBlockPre (masterCid isC0) (popAddLOps pc (masterFid isC0) spOff) c0 im0 [hVal] :=
    pre_step_lw h2 rfl hloc hval (pre_step_bin (pre_step_bin (pre_step_popAdd
      (pre_of_all_pure rfl _ _ _))))
  let r := evalMegaBlock (popAddLOps pc (masterFid isC0) spOff) c0 im0 [hVal]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 6 pc (popAddLOps pc (masterFid isC0) spOff)
    hcert c0 im0 [hVal] hpc hnt hnp hld hpre
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC (stepC c0 .x14 lVal 2) .x14 s1 2) .x1 k1 4)
        .x13 pVal 4) .x6 k2 4) .x6 (k2 + k1) 4 := by
    dsimp only [r, popAddLOps]
    rw [eval_step_lw h2 rfl hval]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, pVal, k2 + k1, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg h14 h1 h13 hr6 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redCol12_exec (isC0 : Bool) (pc : Nat) (dst src : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 5 = some (redCol12Ops pc dst src))
    (c0 : CSt) (im0 : Imem) (pVal srcVal cin : W32)
    (hdst : isWritableSReg dst = true)
    (hne : dst ≠ .x5 ∧ dst ≠ .x13 ∧ dst ≠ .x14 ∧ src ≠ dst ∧ src ≠ .x5 ∧ src ≠ .x13 ∧ src ≠ .x14)
    (hcin : cin.toNat ≤ 5)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = pVal) (hsrc : getSReg c0 src = srcVal) (h5 : getSReg c0 .x5 = cin) :
    ∃ tr c1 out cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 2 ∧ out.toNat + cout.toNat * 2 ^ 32 = pVal.toNat + srcVal.toNat + cin.toNat ∧
      ∀ reg, reg ≠ dst → reg ≠ .x14 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg := by
  let _ := hcin
  rcases hne with ⟨hd5, hd13, hd14, hsd, hs5, hs13, hs14⟩
  let s1 := pVal + srcVal
  let k1 : W32 := if s1.ult srcVal then 1#32 else 0#32
  let out := s1 + cin
  let k2 : W32 := if out.ult cin then 1#32 else 0#32
  obtain ⟨hcLe, hsum⟩ := add2_carry_spec pVal srcVal cin
  let r := evalMegaBlock (redCol12Ops pc dst src) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 5 pc (redCol12Ops pc dst src)
    hcert c0 im0 [] hpc hnt hnp hld (pre_of_all_pure rfl _ _ _)
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC c0 dst s1 4) .x14 k1 4) dst out 4) .x5 k2 4)
        .x5 (k2 + k1) 4 := by
    dsimp only [r, redCol12Ops]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, out, k2 + k1, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg hd h14 hr5 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redColA_exec (isC0 : Bool) (pc : Nat) (notReg rA : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 9 = some (redCol8910OpsA pc notReg rA))
    (c0 : CSt) (im0 : Imem) (pVal cin nVal aVal : W32)
    (hne : notReg ≠ .x13 ∧ notReg ≠ .x14 ∧ notReg ≠ .x15 ∧ notReg ≠ .x5 ∧
      rA ≠ .x13 ∧ rA ≠ .x14 ∧ rA ≠ .x15 ∧ rA ≠ .x5)
    (hcin : cin.toNat ≤ 6)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = pVal) (h5 : getSReg c0 .x5 = cin)
    (hnR : getSReg c0 notReg = nVal) (haR : getSReg c0 rA = aVal) :
    ∃ tr c1 acc cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 30) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = acc ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 3 ∧
      acc.toNat + cout.toNat * 2 ^ 32 =
        pVal.toNat + cin.toNat + (2 ^ 32 - 1 - nVal.toNat) + aVal.toNat ∧
      ∀ reg, reg ≠ .x15 → reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 →
        getSReg c1 reg = getSReg c0 reg := by
  let _ := hcin
  rcases hne with ⟨_, _, _, _, ha13, ha14, ha15, ha5⟩
  let nv := nVal ^^^ (-1 : Int64).toBitVec.setWidth 32
  let s1 := pVal + cin
  let k1 : W32 := if s1.ult cin then 1#32 else 0#32
  let s2 := s1 + nv
  let k2 : W32 := if s2.ult nv then 1#32 else 0#32
  let s3 := s2 + aVal
  let k3 : W32 := if s3.ult aVal then 1#32 else 0#32
  obtain ⟨hcLe, hsum⟩ := add3_xori_spec pVal cin nVal aVal
  let r := evalMegaBlock (redCol8910OpsA pc notReg rA) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 9 pc (redCol8910OpsA pc notReg rA)
    hcert c0 im0 [] hpc hnt hnp hld (pre_of_all_pure rfl _ _ _)
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x15 nv 4)
        .x13 s1 4) .x5 k1 4) .x13 s2 4) .x14 k2 4) .x5 (k1 + k2) 2)
        .x13 s3 2) .x14 k3 4) .x5 (k1 + k2 + k3) 2 := by
    dsimp only [r, redCol8910OpsA]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, s3, k1 + k2 + k3, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg h15 h13' hr5 h14 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redCol8910B_exec (isC0 : Bool) (pc : Nat) (rB dst : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 6 = some (redCol8910OpsB pc rB dst))
    (c0 : CSt) (im0 : Imem) (acc cin bVal dVal : W32)
    (hdst : isWritableSReg dst = true)
    (hne : rB ≠ .x13 ∧ rB ≠ .x14 ∧ rB ≠ .x5 ∧ rB ≠ dst ∧ dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x5)
    (hcin : cin.toNat ≤ 4)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = acc) (h5 : getSReg c0 .x5 = cin)
    (hbR : getSReg c0 rB = bVal) (hdR : getSReg c0 dst = dVal) :
    ∃ tr c1 out cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 18) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 6 ∧
      out.toNat + cout.toNat * 2 ^ 32 = acc.toNat + cin.toNat * 2 ^ 32 + bVal.toNat + dVal.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x5 → reg ≠ dst →
        getSReg c1 reg = getSReg c0 reg := by
  rcases hne with ⟨hb13, hb14, hb5, hbd, hd13, hd14, hd5⟩
  let s1 := acc + bVal
  let k1 : W32 := if s1.ult bVal then 1#32 else 0#32
  let out := dVal + s1
  let k2 : W32 := if out.ult s1 then 1#32 else 0#32
  obtain ⟨hcLe, hsum⟩ := add2_cin_spec acc cin bVal dVal hcin
  let r := evalMegaBlock (redCol8910OpsB pc rB dst) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 6 pc (redCol8910OpsB pc rB dst)
    hcert c0 im0 [] hpc hnt hnp hld (pre_of_all_pure rfl _ _ _)
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC (stepC c0 .x13 s1 2) .x14 k1 4)
        .x5 (cin + k1) 2) dst out 2) .x14 k2 4) .x5 (cin + k1 + k2) 4 := by
    dsimp only [r, redCol8910OpsB]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, out, cin + k1 + k2, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg h13' h14 hr5 hd => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redPopAddC_exec (isC0 : Bool) (pc : Nat)
    (hcert : decodeMegaBlock (masterCid isC0) pc 2 = some (redPopAddCOps pc (masterFid isC0)))
    (c0 : CSt) (im0 : Imem) (hVal cPin : W32) (_hcPin : cPin.toNat ≤ 1)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0) (h6 : getSReg c0 .x6 = cPin) :
    ∃ tr c1 pVal cPout,
      commProj tr = [.fifoPop (masterFid isC0) hVal] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = pVal ∧ getSReg c1 .x6 = cPout ∧
      cPout.toNat ≤ 1 ∧ pVal.toNat + cPout.toNat * 2 ^ 32 = hVal.toNat + cPin.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x6 → getSReg c1 reg = getSReg c0 reg := by
  let pVal := cPin + hVal
  let k1 : W32 := if pVal.ult cPin then 1#32 else 0#32
  have he : pVal.toNat + k1.toNat * 2 ^ 32 = hVal.toNat + cPin.toNat := by
    have h := add_carry_nat_comm cPin hVal
    dsimp only [pVal, k1]
    lia
  let r := evalMegaBlock (redPopAddCOps pc (masterFid isC0)) c0 im0 [hVal]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 2 pc (redPopAddCOps pc (masterFid isC0))
    hcert c0 im0 [hVal] hpc hnt hnp hld (pre_step_popAdd (pre_of_all_pure rfl _ _ _))
  have hr1 : r.1 = stepC (stepC c0 .x13 pVal 4) .x6 k1 4 := by
    dsimp only [r, redPopAddCOps]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, pVal, k1, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    ult_bit_le pVal cPin, he, fun reg h13 hr6 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redAddDst_exec (isC0 : Bool) (pc : Nat) (dst : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 3 = some (redAddDstOps pc dst))
    (c0 : CSt) (im0 : Imem) (acc cin dVal : W32)
    (hdst : isWritableSReg dst = true) (hne : dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x5)
    (hcin : cin.toNat ≤ 5)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = acc) (h5 : getSReg c0 .x5 = cin) (hdR : getSReg c0 dst = dVal) :
    ∃ tr c1 out cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 10) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 6 ∧
      out.toNat + cout.toNat * 2 ^ 32 = acc.toNat + cin.toNat * 2 ^ 32 + dVal.toNat ∧
      ∀ reg, reg ≠ dst → reg ≠ .x14 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg := by
  rcases hne with ⟨hd13, hd14, hd5⟩
  let out := dVal + acc
  let k1 : W32 := if out.ult acc then 1#32 else 0#32
  have he : out.toNat + k1.toNat * 2 ^ 32 = dVal.toNat + acc.toNat := add_carry_nat dVal acc
  have hk1 : k1.toNat ≤ 1 := ult_bit_le out acc
  have hcEq : (cin + k1).toNat = cin.toNat + k1.toNat := w32_add2_toNat (by lia)
  have hcLe : (cin + k1).toNat ≤ 6 := by lia
  have hsum : out.toNat + (cin + k1).toNat * 2 ^ 32 =
      acc.toNat + cin.toNat * 2 ^ 32 + dVal.toNat := by
    rw [hcEq]
    grind
  let r := evalMegaBlock (redAddDstOps pc dst) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 3 pc (redAddDstOps pc dst)
    hcert c0 im0 [] hpc hnt hnp hld (pre_of_all_pure rfl _ _ _)
  have hr1 : r.1 = stepC (stepC (stepC c0 dst out 2) .x14 k1 4) .x5 (cin + k1) 4 := by
    dsimp only [r, redAddDstOps]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, out, cin + k1, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg hd h14 hr5 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

/-! ## 5. Remaining Unique Micro-Block Steps (`Chunk0`, `Col3`, `Col4A/B`, `Col14A`, `Col15`) -/

theorem redChunk0_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (sp l0 l1 l2 l3 h0 : W32)
    (hpc : c0.pc = w32 (masterRedBase isC0)) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (hsp : getSReg c0 .x2 = sp) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hl0 : im0.readWord ((sp + 0#32).extractLsb' 2 10) = l0)
    (hl1 : im0.readWord ((sp + 4#32).extractLsb' 2 10) = l1)
    (hl2 : im0.readWord ((sp + 8#32).extractLsb' 2 10) = l2)
    (hl3 : im0.readWord ((sp + 12#32).extractLsb' 2 10) = l3) :
    ∃ tr c1, ∃ p3 : W32, ∃ cP3 q3 c3,
      commProj tr = [.fifoPop (masterFid isC0) h0] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x18) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x8 = l0 ∧ getSReg c1 .x9 = l1 ∧ getSReg c1 .x3 = l2 ∧
      getSReg c1 .x4 = q3 ∧ getSReg c1 .x6 = cP3 ∧ getSReg c1 .x5 = c3 ∧
      cP3.toNat ≤ 1 ∧ p3.toNat + cP3.toNat * 2 ^ 32 = l3.toNat + h0.toNat ∧
      c3.toNat ≤ 1 ∧ q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + l0.toNat := by
  let p3 := l3 + h0
  let cP3 : W32 := if p3.ult l3 then 1#32 else 0#32
  let q3 := p3 + l0
  let c3 : W32 := if q3.ult l0 then 1#32 else 0#32
  have hloc : ∀ o, o ≤ 12 → o % 4 = 0 → isLocalWordAddr (sp + w32 o) := fun o ho h4 =>
    addr_off_local sp o (by lia) hsp4 h4
  have hpre : MegaBlockPre (masterCid isC0) (redChunk0Ops (masterRedBase isC0) (masterFid isC0))
      c0 im0 [h0] :=
    pre_step_lw hsp (i64w 0 0#32) (hloc 0 (by decide) (by decide)) hl0
      (pre_step_lw (by sreg) (i64w 4 4#32) (hloc 4 (by decide) (by decide)) hl1
        (pre_step_lw (by sreg) (i64w 8 8#32) (hloc 8 (by decide) (by decide)) hl2
          (pre_step_lw (by sreg) (i64w 12 12#32) (hloc 12 (by decide) (by decide)) hl3
            (pre_step_popAdd (pre_of_all_pure rfl _ _ _)))))
  let r := evalMegaBlock (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) c0 im0 [h0]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 8 (masterRedBase isC0)
    (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) (cert_red0 isC0) c0 im0 [h0]
    hpc hnt hnp hld hpre
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x8 l0 2) .x9 l1 2)
        .x3 l2 2) .x14 l3 2) .x13 p3 4) .x6 cP3 4) .x4 q3 4) .x5 c3 4 := by
    dsimp only [r, redChunk0Ops]
    rw [eval_step_lw hsp (i64w 0 0#32) hl0, eval_step_lw (by sreg) (i64w 4 4#32) hl1,
      eval_step_lw (by sreg) (i64w 8 8#32) hl2, eval_step_lw (by sreg) (i64w 12 12#32) hl3]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, p3, cP3, q3, c3, rfl, hblk, blk_pc hpc rfl,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ult_bit_le p3 l3, add_carry_nat_comm l3 h0, ult_bit_le q3 l0, add_carry_nat p3 l0⟩
  all_goals
    rw [hr1]
    sreg

theorem redCol3_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (p6 q3 q0 c5 : W32)
    (hc5 : c5.toNat ≤ 3)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0x7c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = p6) (h4 : getSReg c0 .x4 = q3) (h8 : getSReg c0 .x8 = q0)
    (h5 : getSReg c0 .x5 = c5) :
    ∃ tr c1 q6 c6,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x98) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x11 = q6 ∧ getSReg c1 .x5 = c6 ∧
      c6.toNat ≤ 3 ∧ q6.toNat + c6.toNat * 2 ^ 32 = p6.toNat + q3.toNat + q0.toNat + c5.toNat ∧
      ∀ reg, reg ≠ .x11 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 →
        getSReg c1 reg = getSReg c0 reg := by
  let s1 := p6 + q3
  let k1 : W32 := if s1.ult q3 then 1#32 else 0#32
  let s2 := s1 + q0
  let k2 : W32 := if s2.ult q0 then 1#32 else 0#32
  let q6 := s2 + c5
  let k3 : W32 := if q6.ult c5 then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = p6.toNat + q3.toNat := add_carry_nat p6 q3
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + q0.toNat := add_carry_nat s1 q0
  have he3 : q6.toNat + k3.toNat * 2 ^ 32 = s2.toNat + c5.toNat := add_carry_nat s2 c5
  have hk1 : k1.toNat ≤ 1 := ult_bit_le s1 q3
  have hk2 : k2.toNat ≤ 1 := ult_bit_le s2 q0
  have hk3 : k3.toNat ≤ 1 := ult_bit_le q6 c5
  have hcEq : (k3 + (k1 + k2)).toNat = k3.toNat + k1.toNat + k2.toNat := by
    rw [w32_add2_toNat (by rw [w32_add2_toNat (by lia)]; lia), w32_add2_toNat (by lia)]
    lia
  have hcLe : (k3 + (k1 + k2)).toNat ≤ 3 := by lia
  have hsum : q6.toNat + (k3 + (k1 + k2)).toNat * 2 ^ 32 =
      p6.toNat + q3.toNat + q0.toNat + c5.toNat := by
    rw [hcEq]
    grind
  let r := evalMegaBlock (redCol3Ops (masterRedBase isC0 + 0x7c)) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 8 (masterRedBase isC0 + 0x7c)
    (redCol3Ops (masterRedBase isC0 + 0x7c)) (cert_redCol3 isC0) c0 im0 [] hpc hnt hnp hld
    (pre_of_all_pure rfl _ _ _)
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x11 s1 4) .x14 k1 4)
        .x11 s2 4) .x15 k2 4) .x14 (k1 + k2) 2) .x11 q6 2) .x5 k3 4) .x5 (k3 + (k1 + k2)) 4 := by
    dsimp only [r, redCol3Ops]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, q6, k3 + (k1 + k2), rfl, hblk, blk_pc2 28 hpc rfl (by decide),
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg h11 h14 h15 hr5 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redCol4_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (p7 q0 q4 q1 c6 : W32)
    (hc6 : c6.toNat ≤ 4)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0xac))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = p7) (h8 : getSReg c0 .x8 = q0) (h26 : getSReg c0 .x26 = q4)
    (h9 : getSReg c0 .x9 = q1) (h5 : getSReg c0 .x5 = c6) :
    ∃ tr c1 q7 c7,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0xd8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x12 = q7 ∧ getSReg c1 .x5 = c7 ∧
      c7.toNat ≤ 4 ∧
      q7.toNat + c7.toNat * 2 ^ 32 =
        p7.toNat + (2 ^ 32 - q0.toNat) + q4.toNat + q1.toNat + c6.toNat ∧
      ∀ reg, reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 →
        getSReg c1 reg = getSReg c0 reg := by
  let s1 := p7 - q0
  let k1 : W32 := 1#32 - if p7.ult q0 then 1#32 else 0#32
  let s2 := s1 + q4
  let k2 : W32 := if s2.ult q4 then 1#32 else 0#32
  let s3 := s2 + q1
  let k3 : W32 := if s3.ult q1 then 1#32 else 0#32
  let q7 := s3 + c6
  let k4 : W32 := if q7.ult c6 then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = p7.toNat + (2 ^ 32 - q0.toNat) := sub_add_one_nat p7 q0
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + q4.toNat := add_carry_nat s1 q4
  have he3 : s3.toNat + k3.toNat * 2 ^ 32 = s2.toNat + q1.toNat := add_carry_nat s2 q1
  have he4 : q7.toNat + k4.toNat * 2 ^ 32 = s3.toNat + c6.toNat := add_carry_nat s3 c6
  have hk1le : k1.toNat ≤ 1 := by
    dsimp only [k1]
    cases p7.ult q0 <;> decide
  have hk2le : k2.toNat ≤ 1 := ult_bit_le s2 q4
  have hk3le : k3.toNat ≤ 1 := ult_bit_le s3 q1
  have hk4le : k4.toNat ≤ 1 := ult_bit_le q7 c6
  have hcEq : (k4 + (k1 + k2 + k3)).toNat = k4.toNat + k1.toNat + k2.toNat + k3.toNat := by
    rw [w32_add2_toNat (by rw [w32_add3_toNat (by lia)]; lia), w32_add3_toNat (by lia)]
    lia
  have hcLe : (k4 + (k1 + k2 + k3)).toNat ≤ 4 := by lia
  have hsum : q7.toNat + (k4 + (k1 + k2 + k3)).toNat * 2 ^ 32 =
      p7.toNat + (2 ^ 32 - q0.toNat) + q4.toNat + q1.toNat + c6.toNat := by
    rw [hcEq]
    grind
  let rA := evalMegaBlock (redCol4OpsA (masterRedBase isC0 + 0xac)) c0 im0 []
  have hblkA := coreIoExec_of_megaBlock (masterCid isC0) 7 (masterRedBase isC0 + 0xac)
    (redCol4OpsA (masterRedBase isC0 + 0xac)) (cert_redCol4A isC0) c0 im0 [] hpc hnt hnp hld
    (pre_of_all_pure rfl _ _ _)
  have hrA : rA.1 =
      stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x12 s1 4)
        .x15 (if p7.ult q0 then 1#32 else 0#32) 4) .x14 1#32 4) .x15 k1 4)
        .x12 s2 4) .x14 k2 4) .x15 (k1 + k2) 2 := by
    dsimp only [rA, redCol4OpsA]
    have h1imm : ∀ pc, evalMegaImmOp pc .addi 0#32 1 = 1#32 := fun _ => by
      change 0#32 + (1 : Int64).toBitVec.setWidth 32 = 1#32
      rw [i64w 1 1#32, BitVec.zero_add]
    rw [eval_step_bin h13 h8, eval_step_bin (by sreg) (by sreg),
      eval_step_imm_eq (show getSReg _ .x0 = 0#32 from rfl) (h1imm _)]
    msteps
    rfl
  have hfrA : ∀ reg, reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → getSReg rA.1 reg = getSReg c0 reg :=
    fun reg h12 h14 h15 => by
      rw [hrA]
      sframe
  obtain ⟨cA, trA, hblkA', hpcA', htrA', hnpA', hcmA', h12A', h15A', h9A', h5A', hfrA'⟩ :
      ∃ cA trA,
        CoreIoExec (masterCid isC0) trA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (masterCid isC0) im) ∧
        cA.pc = w32 (masterRedBase isC0 + 0xc6) ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        commProj trA = [] ∧ getSReg cA .x12 = s2 ∧ getSReg cA .x15 = k1 + k2 ∧
        getSReg cA .x9 = q1 ∧ getSReg cA .x5 = c6 ∧
        ∀ reg, reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → getSReg cA reg = getSReg c0 reg :=
    ⟨rA.1, rA.2.2.2, hblkA, blk_pc2 26 hpc rfl (by decide), (evalMegaBlock_trapped ..).trans hnt,
      (evalMegaBlock_pendingWb ..).trans hnp, rfl, by rw [hrA]; sreg, by rw [hrA]; sreg,
      (hfrA .x9 (by decide) (by decide) (by decide)).trans h9,
      (hfrA .x5 (by decide) (by decide) (by decide)).trans h5, hfrA⟩
  let rB := evalMegaBlock (redCol4OpsB (masterRedBase isC0 + 0xc6)) cA im0 []
  have hblkB := coreIoExec_of_megaBlock (masterCid isC0) 6 (masterRedBase isC0 + 0xc6)
    (redCol4OpsB (masterRedBase isC0 + 0xc6)) (cert_redCol4B isC0) cA im0 [] hpcA' htrA' hnpA' hld
    (pre_of_all_pure rfl _ _ _)
  have hrB : rB.1 =
      stepC (stepC (stepC (stepC (stepC (stepC cA .x12 s3 2) .x14 k3 4)
        .x15 (k1 + k2 + k3) 2) .x12 q7 2) .x5 k4 4) .x5 (k4 + (k1 + k2 + k3)) 4 := by
    dsimp only [rB, redCol4OpsB]
    msteps
    rfl
  refine ⟨trA ++ rB.2.2.2, rB.1, q7, k4 + (k1 + k2 + k3),
    by
      rw [commProj_append, hcmA']
      rfl,
    hblkA'.trans (hblkB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    blk_pc2 18 hpcA' rfl (by decide),
    (evalMegaBlock_trapped ..).trans htrA', (evalMegaBlock_pendingWb ..).trans hnpA',
    ?_, ?_, hcLe, hsum, fun reg h12 h14 h15 hr5 =>
      Eq.trans (by rw [hrB]; sframe) (hfrA' reg h12 h14 h15)⟩
  · rw [hrB]
    sreg
  · rw [hrB]
    sreg

theorem redCol14A_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (p14 c13 q7 : W32)
    (hc13 : c13.toNat ≤ 6)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0x23c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = p14) (h5 : getSReg c0 .x5 = c13) (h12 : getSReg c0 .x12 = q7) :
    ∃ tr c1 acc cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x252) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = acc ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 2 ∧
      acc.toNat + cout.toNat * 2 ^ 32 = p14.toNat + c13.toNat + (2 ^ 32 - 1 - q7.toNat) ∧
      ∀ reg, reg ≠ .x15 → reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 →
        getSReg c1 reg = getSReg c0 reg := by
  let nv := q7 ^^^ (-1 : Int64).toBitVec.setWidth 32
  let s1 := p14 + c13
  let k1 : W32 := if s1.ult c13 then 1#32 else 0#32
  let s2 := s1 + nv
  let k2 : W32 := if s2.ult nv then 1#32 else 0#32
  obtain ⟨hcLe, hsum⟩ := add2_xori_spec p14 c13 q7
  let _ := hc13
  let r := evalMegaBlock (redCol14OpsA (masterRedBase isC0 + 0x23c)) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 6 (masterRedBase isC0 + 0x23c)
    (redCol14OpsA (masterRedBase isC0 + 0x23c)) (cert_redCol14A isC0) c0 im0 [] hpc hnt hnp hld
    (pre_of_all_pure rfl _ _ _)
  have hr1 : r.1 =
      stepC (stepC (stepC (stepC (stepC (stepC c0 .x15 nv 4) .x13 s1 4) .x5 k1 4)
        .x13 s2 4) .x14 k2 4) .x5 (k1 + k2) 2 := by
    dsimp only [r, redCol14OpsA]
    msteps
    rfl
  refine ⟨r.2.2.2, r.1, s2, k1 + k2, rfl, hblk, blk_pc2 22 hpc rfl (by decide),
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcLe, hsum, fun reg h15 h13' hr5 h14 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

theorem redCol15_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (sp ra dstPtr h12 cP14 c14 q7 : W32)
    (_hcP14 : cP14.toNat ≤ 1) (_hc14 : c14.toNat ≤ 6)
    (hNoOv : h12.toNat + cP14.toNat < 2 ^ 32)
    (hGe1 : 1 ≤ h12.toNat + cP14.toNat + c14.toNat + q7.toNat)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0x25c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h2 : getSReg c0 .x2 = sp) (h6 : getSReg c0 .x6 = cP14)
    (h5 : getSReg c0 .x5 = c14) (h12r : getSReg c0 .x12 = q7)
    (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hraVal : im0.readWord ((sp + 44#32).extractLsb' 2 10) = ra)
    (hdstVal : im0.readWord ((sp + 48#32).extractLsb' 2 10) = dstPtr) :
    ∃ tr c1 u7 a4,
      commProj tr = [.fifoPop (masterFid isC0) h12] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x280) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x10 = dstPtr ∧ getSReg c1 .x12 = u7 ∧ getSReg c1 .x14 = a4 ∧
      u7.toNat + a4.toNat * 2 ^ 32 + 1 = (h12.toNat + cP14.toNat) + c14.toNat + q7.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x1 →
        reg ≠ .x10 → getSReg c1 reg = getSReg c0 reg := by
  let p15 := cP14 + h12
  have hp15Nat : p15.toNat = h12.toNat + cP14.toNat := by
    rw [w32_add2_toNat (by lia)]
    lia
  let s1 := p15 + c14
  let k1 : W32 := if s1.ult c14 then 1#32 else 0#32
  let s2 := q7 + s1
  let k2 : W32 := if s2.ult s1 then 1#32 else 0#32
  let b0 : W32 := if s2.ult 1#32 then 1#32 else 0#32
  let u7 := s2 + (-1 : Int64).toBitVec.setWidth 32
  let a4 := (k1 + k2) - b0
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = p15.toNat + c14.toNat := add_carry_nat p15 c14
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = q7.toNat + s1.toNat := add_carry_nat q7 s1
  have hk1 : k1.toNat ≤ 1 := ult_bit_le s1 c14
  have hk2 : k2.toNat ≤ 1 := ult_bit_le s2 s1
  have hsub1 : u7.toNat + 1 = s2.toNat + b0.toNat * 2 ^ 32 := by
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = w32 (2 ^ 32 - 1) := by decide
    have := s2.isLt
    dsimp only [u7, b0]
    rw [hm1, BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases hz : s2.toNat = 0
    · have hu : s2.ult 1#32 = true := by
        unfold BitVec.ult
        rw [hz]
        decide
      rw [hz, hu]
      decide
    · have hu : s2.ult 1#32 = false := by
        unfold BitVec.ult
        simp [BitVec.toNat_ofNat]
        lia
      rw [hu]
      simp [BitVec.toNat_ofNat]
      lia
  have ha4Nat : a4.toNat + b0.toNat = k1.toNat + k2.toNat := by
    have hk12 : (k1 + k2).toNat = k1.toNat + k2.toNat := w32_add2_toNat (by lia)
    have hb0le : b0.toNat ≤ k1.toNat + k2.toNat := by
      by_cases hz : s2.toNat = 0
      · have : b0.toNat ≤ 1 := ult_bit_le s2 1#32
        lia
      · have hu : s2.ult 1#32 = false := by
          unfold BitVec.ult
          simp [BitVec.toNat_ofNat]
          lia
        simp [b0, hu]
    dsimp only [a4]
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hk12]; exact hb0le), hk12]
    lia
  have hsum : u7.toNat + a4.toNat * 2 ^ 32 + 1 =
      (h12.toNat + cP14.toNat) + c14.toNat + q7.toNat := by
    dsimp only [s1, s2, k1, k2] at he1 he2 hsub1 ha4Nat ⊢
    rw [hp15Nat] at he1
    lia
  let c9 := stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x13 p15 4)
    .x13 s1 4) .x5 k1 4) .x12 s2 4) .x14 k2 4) .x15 b0 4) .x5 (k1 + k2) 2) .x12 u7 2) .x14 a4 4
  have h9eq : (evalMegaBlock
      ((redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)).take 9) c0 im0 [h12]).1 =
      c9 := by
    dsimp only [redCol15Ops, List.take]
    have hsltiu : ∀ pc, evalMegaImmOp pc .sltiu s2 1 = b0 := fun _ => by
      change (if s2.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32) = b0
      rw [i64w 1 1#32]
    rw [eval_step_popAdd h6, eval_step_bin (by sreg) (by sreg), eval_step_bin (by sreg) (by sreg),
      eval_step_bin (by sreg) (by sreg), eval_step_bin (by sreg) (by sreg),
      eval_step_imm_eq (by sreg) (hsltiu _)]
    msteps
    rfl
  have hsp9 : getSReg c9 .x2 = sp := by sreg
  have hsplit : redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0) =
      (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)).take 9 ++
      [(masterRedBase isC0 + 0x25c + 0x20, .lw .x1 .x2 44, 2),
       (masterRedBase isC0 + 0x25c + 0x22, .lw .x10 .x2 48, 2)] := rfl
  have h9im : (evalMegaBlock
      ((redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)).take 9) c0 im0 [h12]).2.1 =
      im0 := rfl
  have hpre : MegaBlockPre (masterCid isC0)
      (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) c0 im0 [h12] := by
    rw [hsplit, megaBlockPre_append]
    refine ⟨pre_step_popAdd (pre_of_all_pure rfl _ _ _), ?_⟩
    dsimp only
    rw [h9eq, h9im]
    exact pre_step_lw hsp9 (i64w 44 44#32) (addr_off_local sp 44 (by lia) hsp4 (by decide)) hraVal
      (pre_step_lw (by sreg) (i64w 48 48#32)
        (addr_off_local sp 48 (by lia) hsp4 (by decide)) hdstVal trivial)
  let r := evalMegaBlock (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) c0 im0 [h12]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 11 (masterRedBase isC0 + 0x25c)
    (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) (cert_redCol15 isC0) c0 im0 [h12]
    hpc hnt hnp hld hpre
  have hr1 : r.1 = stepC (stepC c9 .x1 ra 2) .x10 dstPtr 2 := by
    dsimp only [r]
    rw [hsplit, evalMegaBlock_append]
    dsimp only
    rw [h9eq, h9im, eval_step_lw hsp9 (i64w 44 44#32) hraVal,
      eval_step_lw (by sreg) (i64w 48 48#32) hdstVal]
    rfl
  refine ⟨r.2.2.2, r.1, u7, a4, rfl, hblk, blk_pc2 36 hpc rfl (by decide),
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    ?_, ?_, ?_, ?_, hsum, fun reg h13 hr5 hr12 h14 h15 h1 h10 => ?_⟩
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sreg
  · rw [hr1]
    sframe

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
