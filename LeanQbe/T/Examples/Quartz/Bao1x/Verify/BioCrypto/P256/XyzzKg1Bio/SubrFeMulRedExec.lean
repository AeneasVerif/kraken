/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeMulRed
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# P-256 Montgomery Reduction Execution (`.Le14_mont_red4`, `0x460..0x55c`)

Exact 84-step `XyzzExec` proof for `.Le14_mont_red4`, staged limb-by-limb for fast elaboration
and composed with `montRed4_limbs_arith` to yield exact `montRed4 (S + 2^256 * w8p)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Small Carry-Chain Arithmetic Lemmas for Limbs 4..11 -/

private theorem adc2_chain (x y c : BitVec 32) (hc : c.toNat ≤ 2) :
    let t := y + x
    let c1 := if BitVec.ult t y then 1#32 else 0#32
    let w := t + c
    let c2 := if BitVec.ult w c then 1#32 else 0#32
    (c2 + c1).toNat ≤ 2 ∧
    w.toNat + 2 ^ 32 * (c2 + c1).toNat = x.toNat + y.toNat + c.toNat := by
  have h1 := adc32_spec x y
  have h2 := adc32_spec (y + x) c
  rw [BitVec.add_comm x y] at h1
  have h1' : (if BitVec.ult (y + x) y then 1#32 else 0#32).toNat ≤ 1 ∧
      (y + x).toNat + 2 ^ 32 * (if BitVec.ult (y + x) y then 1#32 else 0#32).toNat =
        x.toNat + y.toNat := h1
  have hc1 := h1'.1
  have hc2 := h2.1
  have hadd : ((if BitVec.ult (y + x + c) c then 1#32 else 0#32) +
      (if BitVec.ult (y + x) y then 1#32 else 0#32)).toNat =
      (if BitVec.ult (y + x + c) c then 1#32 else 0#32).toNat +
      (if BitVec.ult (y + x) y then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨by rw [hadd]; omega, ?_⟩
  rw [hadd]
  omega

private theorem adc3_chain (x a b c : BitVec 32) (hc : c.toNat ≤ 2) :
    let t1 := a + x
    let k1 := if BitVec.ult t1 a then 1#32 else 0#32
    let t2 := t1 + b
    let k2 := if BitVec.ult t2 b then 1#32 else 0#32
    let w := t2 + c
    let k3 := if BitVec.ult w c then 1#32 else 0#32
    let cout := k3 + (k1 + k2)
    cout.toNat ≤ 3 ∧ w.toNat + 2 ^ 32 * cout.toNat = x.toNat + a.toNat + b.toNat + c.toNat := by
  have h1 := adc32_spec x a
  rw [BitVec.add_comm x a] at h1
  have h2 := adc32_spec (a + x) b
  have h3 := adc32_spec (a + x + b) c
  have hk1 := h1.1
  have hk2 := h2.1
  have hk3 := h3.1
  have hsum : ((if BitVec.ult (a + x + b + c) c then 1#32 else 0#32) +
      ((if BitVec.ult (a + x) a then 1#32 else 0#32) +
       (if BitVec.ult (a + x + b) b then 1#32 else 0#32))).toNat =
      (if BitVec.ult (a + x + b + c) c then 1#32 else 0#32).toNat +
      (if BitVec.ult (a + x) a then 1#32 else 0#32).toNat +
      (if BitVec.ult (a + x + b) b then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  rw [hsum]
  omega

private theorem mr4_l7_arith (s7 s0 s1 c6 w8p : BitVec 32) (hc6 : c6.toNat ≤ 3) (hw8p : w8p.toNat ≤
  2) :
    let d := s7 - s0
    let b0 := (if BitVec.ult s7 s0 then 1#32 else 0#32) ^^^ 1#32
    let t1 := d + s1
    let k1 := if BitVec.ult t1 s1 then 1#32 else 0#32
    let w3 := t1 + c6
    let k2 := if BitVec.ult w3 c6 then 1#32 else 0#32
    let c7 := k2 + (b0 + k1) + w8p
    c7.toNat ≤ 5 ∧
    w3.toNat + 2 ^ 32 * c7.toNat + s0.toNat =
      s7.toNat + 2 ^ 32 + s1.toNat + c6.toNat + 2 ^ 32 * w8p.toNat := by
  have hs := sbb32_spec s7 s0
  have hb0 : ((if BitVec.ult s7 s0 then 1#32 else 0#32) ^^^ 1#32).toNat =
      1 - (if BitVec.ult s7 s0 then 1#32 else 0#32).toNat := by
    by_cases h : BitVec.ult s7 s0 = true <;> simp [h]
  have h1 := adc32_spec (s7 - s0) s1
  have h2 := adc32_spec (s7 - s0 + s1) c6
  have hk1 := h1.1
  have hk2 := h2.1
  have hsb := hs.1
  have hsum : (((if BitVec.ult (s7 - s0 + s1 + c6) c6 then 1#32 else 0#32) +
      (((if BitVec.ult s7 s0 then 1#32 else 0#32) ^^^ 1#32) +
       (if BitVec.ult (s7 - s0 + s1) s1 then 1#32 else 0#32))) + w8p).toNat =
      (if BitVec.ult (s7 - s0 + s1 + c6) c6 then 1#32 else 0#32).toNat +
      (1 - (if BitVec.ult s7 s0 then 1#32 else 0#32).toNat) +
      (if BitVec.ult (s7 - s0 + s1) s1 then 1#32 else 0#32).toNat + w8p.toNat := by
    simp only [BitVec.toNat_add, hb0]
    omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  rw [hsum]
  omega

private theorem bv_xor_neg1_toNat (x : BitVec 32) :
    (x ^^^ (-1 : Int64).toBitVec.setWidth 32).toNat + x.toNat + 1 = 2 ^ 32 := by
  have hneg : (-1 : Int64).toBitVec.setWidth 32 = BitVec.allOnes 32 := by decide
  rw [hneg, BitVec.xor_allOnes, BitVec.toNat_not]
  have := x.isLt
  omega

private theorem mr4_l89_arith (s cIn qNot qA qB : BitVec 32) (hcIn : cIn.toNat ≤ 5) :
    let nq := qNot ^^^ (-1 : Int64).toBitVec.setWidth 32
    let t0 := s + cIn
    let k0 := if BitVec.ult t0 cIn then 1#32 else 0#32
    let t1 := t0 + nq
    let k1 := if BitVec.ult t1 nq then 1#32 else 0#32
    let t2 := t1 + qA
    let k2 := if BitVec.ult t2 qA then 1#32 else 0#32
    let w := t2 + qB
    let k3 := if BitVec.ult w qB then 1#32 else 0#32
    let cout := k0 + k1 + k2 + k3
    cout.toNat ≤ 4 ∧
    w.toNat + 2 ^ 32 * cout.toNat + qNot.toNat + 1 =
      s.toNat + cIn.toNat + 2 ^ 32 + qA.toNat + qB.toNat := by
  dsimp only
  obtain ⟨nq, hnqEq⟩ : ∃ v, qNot ^^^ (-1 : Int64).toBitVec.setWidth 32 = v := ⟨_, rfl⟩
  have hnq : nq.toNat + qNot.toNat + 1 = 2 ^ 32 := hnqEq ▸ bv_xor_neg1_toNat qNot
  rw [hnqEq]
  have h0 := adc32_spec s cIn
  have h1 := adc32_spec (s + cIn) nq
  have h2 := adc32_spec (s + cIn + nq) qA
  have h3 := adc32_spec (s + cIn + nq + qA) qB
  have hk0 := h0.1; have hk1 := h1.1; have hk2 := h2.1; have hk3 := h3.1
  have hsum : ((((if BitVec.ult (s + cIn) cIn then 1#32 else 0#32) +
      (if BitVec.ult (s + cIn + nq) nq then 1#32 else 0#32)) +
      (if BitVec.ult (s + cIn + nq + qA) qA then 1#32 else 0#32)) +
      (if BitVec.ult (s + cIn + nq + qA + qB) qB then 1#32 else 0#32)).toNat =
      (if BitVec.ult (s + cIn) cIn then 1#32 else 0#32).toNat +
      (if BitVec.ult (s + cIn + nq) nq then 1#32 else 0#32).toNat +
      (if BitVec.ult (s + cIn + nq + qA) qA then 1#32 else 0#32).toNat +
      (if BitVec.ult (s + cIn + nq + qA + qB) qB then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  rw [hsum]
  omega

private theorem mr4_l10_arith (s cIn qNot qA : BitVec 32) (hcIn : cIn.toNat ≤ 4) :
    let nq := qNot ^^^ (-1 : Int64).toBitVec.setWidth 32
    let t0 := s + cIn
    let k0 := if BitVec.ult t0 cIn then 1#32 else 0#32
    let t1 := t0 + nq
    let k1 := if BitVec.ult t1 nq then 1#32 else 0#32
    let w := t1 + qA
    let k2 := if BitVec.ult w qA then 1#32 else 0#32
    let cout := k0 + k1 + k2
    cout.toNat ≤ 3 ∧
    w.toNat + 2 ^ 32 * cout.toNat + qNot.toNat + 1 =
      s.toNat + cIn.toNat + 2 ^ 32 + qA.toNat := by
  dsimp only
  obtain ⟨nq, hnqEq⟩ : ∃ v, qNot ^^^ (-1 : Int64).toBitVec.setWidth 32 = v := ⟨_, rfl⟩
  have hnq : nq.toNat + qNot.toNat + 1 = 2 ^ 32 := hnqEq ▸ bv_xor_neg1_toNat qNot
  rw [hnqEq]
  have h0 := adc32_spec s cIn
  have h1 := adc32_spec (s + cIn) nq
  have h2 := adc32_spec (s + cIn + nq) qA
  have hk0 := h0.1; have hk1 := h1.1; have hk2 := h2.1
  have hsum : (((if BitVec.ult (s + cIn) cIn then 1#32 else 0#32) +
      (if BitVec.ult (s + cIn + nq) nq then 1#32 else 0#32)) +
      (if BitVec.ult (s + cIn + nq + qA) qA then 1#32 else 0#32)).toNat =
      (if BitVec.ult (s + cIn) cIn then 1#32 else 0#32).toNat +
      (if BitVec.ult (s + cIn + nq) nq then 1#32 else 0#32).toNat +
      (if BitVec.ult (s + cIn + nq + qA) qA then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  rw [hsum]
  omega

private theorem mr4_l11_arith (s cIn q3 : BitVec 32) (hcIn : cIn.toNat ≤ 3) :
    let t0 := s + cIn
    let k0 := if BitVec.ult t0 cIn then 1#32 else 0#32
    let t1 := t0 + q3
    let k1 := if BitVec.ult t1 q3 then 1#32 else 0#32
    let b11 := if BitVec.ult t1 ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32
    let c11 := k0 + k1
    let w7 := t1 + (-1 : Int64).toBitVec.setWidth 32
    w7.toNat + 2 ^ 32 * c11.toNat + 1 = s.toNat + cIn.toNat + q3.toNat + 2 ^ 32 * b11.toNat ∧
      c11.toNat ≤ 2 ∧ b11.toNat ≤ 1 := by
  have h0 := adc32_spec s cIn
  have h1 := adc32_spec (s + cIn) q3
  have hneg1 : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
  have hone : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have hsub1 : (s + cIn + q3 + -1#32).toNat + 1 =
      (s + cIn + q3).toNat + 2 ^ 32 * (if BitVec.ult (s + cIn +
        q3) 1#32 then 1#32 else 0#32).toNat := by
    have hs := sbb32_spec (s + cIn + q3) 1#32
    have heq : s + cIn + q3 + -1#32 = s + cIn + q3 - 1#32 := by
      rw [BitVec.sub_eq_add_neg]
    rw [heq]
    exact hs.2
  have hk0 := h0.1; have hk1 := h1.1
  have hb11 : (if BitVec.ult (s + cIn + q3) 1#32 then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hc11 : ((if BitVec.ult (s + cIn) cIn then 1#32 else 0#32) +
      (if BitVec.ult (s + cIn + q3) q3 then 1#32 else 0#32)).toNat =
      (if BitVec.ult (s + cIn) cIn then 1#32 else 0#32).toNat +
      (if BitVec.ult (s + cIn + q3) q3 then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  dsimp only
  rw [hneg1, hone]
  refine ⟨?_, by rw [hc11]; omega, hb11⟩
  rw [hc11]
  omega

/-! ## 2. Pure-PC Validity Certificates for `.Le14_mont_red4` -/

private theorem mr4_pure_pcs_1 :
    checkPcsValidPureFast [0x46c] = true ∧
    checkPcsValidPureFast [0x474, 0x478] = true ∧
    checkPcsValidPureFast (blockPcs 0x47c mr4L4PostSpecs) = true ∧
    checkPcsValidPureFast [0x488, 0x48c] = true ∧
    checkPcsValidPureFast (blockPcs 0x490 mr4L4PostSpecs) = true ∧
    checkPcsValidPureFast (blockPcs 0x49c mr4L6PreSpecs) = true ∧
    checkPcsValidPureFast [0x4b2] = true ∧
    checkPcsValidPureFast (blockPcs 0x4b8 mr4L7PreSpecs) = true ∧
    checkPcsValidPureFast (blockPcs 0x4de mr4L8Specs) = true ∧
    checkPcsValidPureFast (blockPcs 0x50a mr4L9Specs) = true ∧
    checkPcsValidPureFast (blockPcs 0x52e mr4L10Specs) = true ∧
    checkPcsValidPureFast (blockPcs 0x546 mr4L11Specs) = true ∧
    checkPcsValidPureFast [0x558] = true := by
  decide +kernel

/-! ## 3. Staged Execution Lemmas (`0x460..0x4de` Low Half, `0x4de..0x55c` High Half) -/

private theorem mr4_stage_lo {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {s0 s1 s2 s3 s4 s5 s6 s7 w8p : BitVec 32}
    (hw8p : w8p.toNat ≤ 2)
    (hrel : XyzzRel c₀ sh₀ regs st 0x460)
    (hx27 : regs.get .x27 = w8p)
    (hf0 : (sh₀.fifos.get 0).entries = [s0, s1, s2, s3, s4, s5, s6, s7]) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (r₁ : RegFile 32)
      (q3 c3 w0 c4 w1 c5 w2 c6 w3 c7 : BitVec 32) (opsLo : List BioIoOp),
      q3 = s0 + s3 ∧ c3 = (if BitVec.ult q3 s0 then 1#32 else 0#32) ∧
      (w0.toNat + 2 ^ 32 * c4.toNat = s4.toNat + s1.toNat + c3.toNat ∧ c4.toNat ≤ 2) ∧
      (w1.toNat + 2 ^ 32 * c5.toNat = s5.toNat + s2.toNat + c4.toNat ∧ c5.toNat ≤ 2) ∧
      (w2.toNat + 2 ^ 32 * c6.toNat = s6.toNat + q3.toNat + s0.toNat + c5.toNat ∧ c6.toNat ≤ 3) ∧
      (w3.toNat + 2 ^ 32 * c7.toNat + s0.toNat =
        s7.toNat + 2 ^ 32 + s1.toNat + c6.toNat + 2 ^ 32 * w8p.toNat ∧ c7.toNat ≤ 5) ∧
      (∀ clks : List (BitVec 30), clks.length = 39 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ opsLo
          ([0x460#32, 0x462#32, 0x464#32, 0x468#32, 0x46c#32,
            0x470#32, 0x474#32, 0x478#32, 0x47a#32, 0x47c#32, 0x480#32,
            0x484#32, 0x488#32, 0x48c#32, 0x48e#32, 0x490#32, 0x494#32,
            0x498#32] ++
           (blockPcs 0x49c mr4L6PreSpecs).map (BitVec.ofNat 32) ++
           [0x4b0#32, 0x4b2#32, 0x4b4#32] ++
           (blockPcs 0x4b8 mr4L7PreSpecs).map (BitVec.ofNat 32) ++
           [0x4dc#32])) ∧
      XyzzRel c₁ sh₁ r₁ st 0x4de ∧
      r₁.get .x8 = s0 ∧ r₁.get .x9 = s1 ∧ r₁.get .x3 = s2 ∧ r₁.get .x4 = q3 ∧
      r₁.get .x13 = s1 ^^^ (-1 : Int64).toBitVec.setWidth 32 ∧ r₁.get .x1 = c7 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x12 ∨ r = .x26 →
        r₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [w0, w1, w2, w3] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := mr4_all_checks
  have hp := mr4_pure_pcs_1
  -- Pops 0..3 (`0x460..0x46c`) + `sltu ra, tp, s0` (`0x46c`)
  obtain ⟨e0, r0, f0_0, o0⟩ := xyzz_step_mv_fifoPop (fid := 0) hc.1 (by decide) (by decide)
    (by decide) hrel hf0
  obtain ⟨e1, r1, f0_1, o1⟩ := xyzz_step_mv_fifoPop (fid := 0) hc.2.1 (by decide) (by decide)
    (by decide) r0 f0_0
  obtain ⟨e2, r2, f0_2, o2⟩ := xyzz_step_addi_fifoPop_chk (fid := 0) hc.2.2.1 (by decide)
    (by decide) (by decide) r1 f0_1
  obtain ⟨e3, r3, f0_3, o3⟩ := xyzz_step_add_fifoPop_chk (fid := 0) hc.2.2.2.1 (by decide)
    (by decide) (by decide) (by decide) r2 f0_2
  obtain ⟨q3, hq3⟩ : ∃ v, s0 + s3 = v := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ v, (if BitVec.ult q3 s0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have hr2_8 : (((regs.set .x8 s0).set .x9 s1).set .x3 s2).get .x8 = s0 := by
    simp [RegFile.get_set_of_ne, RegFile.get_set_same]
  rw [hr2_8, hq3] at e3 r3
  let rg3 := (((regs.set .x8 s0).set .x9 s1).set .x3 s2).set .x4 q3
  have hex46c : execPureBlock rg3 st 0x46c [(4, ⟨.SLTU .x1 .x4 .x8⟩)] =
      some (rg3.set .x1 c3, st, [.fetch 0x46c#32 4]) := by
    simp only [execPureBlock, execPureOp, rg3, RegFile.get_set_same, RegFile.get_set_of_ne,
      hc3, List.append_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x470) r3 (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.1 hp.1 hex46c
  let rgA := rg3.set .x1 c3
  -- Limb 4 (`0x470..0x484`): pop s4, push w0
  obtain ⟨e4p, r4p, f0_4p, o4p⟩ := xyzz_step_add_fifoPop_chk (fid := 0) hc.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) hrelA (by rw [hfifA]; exact f0_3)
  have hrgA_9 : rgA.get .x9 = s1 := by simp [rgA, rg3, RegFile.get_set_of_ne, RegFile.get_set_same]
  obtain ⟨t4, ht4⟩ : ∃ v, s1 + s4 = v := ⟨_, rfl⟩
  obtain ⟨k4a, hk4a⟩ : ∃ v, (if BitVec.ult t4 s1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ v, t4 + c3 = v := ⟨_, rfl⟩
  obtain ⟨k4b, hk4b⟩ : ∃ v, (if BitVec.ult w0 c3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ v, k4b + k4a = v := ⟨_, rfl⟩
  rw [hrgA_9, ht4] at e4p r4p
  let rg4p := rgA.set .x13 t4
  have hex474 : ∃ r4m L, execPureBlock rg4p st 0x474
      [(4, ⟨.SLTU .x14 .x13 .x9⟩), (2, ⟨.ADD .x13 .x13 .x1⟩)] = some (r4m, st, L) ∧
      r4m.get .x13 = w0 ∧ r4m.get .x14 = k4a ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r4m.get r = rgA.get r) := by
    simp only [execPureBlock, execPureOp, rg4p, hrgA_9, RegFile.get_set_same, RegFile.get_set_of_ne,
      hk4a, ne_eq, reduceCtorEq, not_false_eq_true]
    have hc3_get : rgA.get .x1 = c3 := by simp [rgA, RegFile.get_set_same]
    rw [hc3_get, hw0]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], fun r h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rg4m, L4m, hx474, h4m13, h4m14, hp4m⟩ := hex474
  obtain ⟨c4m, sh4m, hEx4m, hrel4m, hfif4m⟩ := xyzz_exec_pureBlock (pcEnd := 0x47a) r4p (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.1 hp.2.1 hx474
  obtain ⟨e4w, r4w, f0_4w, o4w⟩ := xyzz_step_mv_fifoPush (fid := 0) hc.2.2.2.2.2.2.2.1
    (by decide) (by decide) hrel4m (by simp [BioFifo.writable, hfif4m, f0_4p, bioFifoDepth])
  rw [h4m13] at e4w r4w f0_4w o4w
  have hex47c : ∃ r4e L, execPureBlock rg4m st 0x47c mr4L4PostSpecs = some (r4e, st, L) ∧
      r4e.get .x1 = c4 ∧ (∀ r : Reg, r ≠ .x1 → r4e.get r = rg4m.get r) := by
    have h4m1 : rg4m.get .x1 = c3 := by
      rw [hp4m .x1 (by decide) (by decide)]; simp [rgA, RegFile.get_set_same]
    simp only [mr4L4PostSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, h4m13, h4m14, h4m1, hk4b, hc4, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same], fun r h1 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1), RegFile.get_set_of_ne _ (Ne.symm h1)]
  obtain ⟨rg4e, L4e, hx47c, h4e1, hp4e⟩ := hex47c
  obtain ⟨c4e, sh4e, hEx4e, hrel4e, hfif4e⟩ := xyzz_exec_pureBlock (pcEnd := 0x484) r4w (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.1 hp.2.2.1 hx47c
  have hp4all : ∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → rg4e.get r = rgA.get r :=
    fun r h1 h13 h14 => by rw [hp4e r h1, hp4m r h13 h14]
  -- Limb 5 (`0x484..0x498`): pop s5, push w1
  obtain ⟨e5p, r5p, f0_5p, o5p⟩ := xyzz_step_add_fifoPop_chk (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) hrel4e
    (by rw [hfif4e, f0_4w, hfif4m, f0_4p]; rfl)
  have h4e3 : rg4e.get .x3 = s2 := by
    rw [hp4all .x3 (by decide) (by decide) (by decide)]
    simp [rgA, rg3, RegFile.get_set_of_ne, RegFile.get_set_same]
  obtain ⟨t5, ht5⟩ : ∃ v, s2 + s5 = v := ⟨_, rfl⟩
  obtain ⟨k5a, hk5a⟩ : ∃ v, (if BitVec.ult t5 s2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ v, t5 + c4 = v := ⟨_, rfl⟩
  obtain ⟨k5b, hk5b⟩ : ∃ v, (if BitVec.ult w1 c4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ v, k5b + k5a = v := ⟨_, rfl⟩
  rw [h4e3, ht5] at e5p r5p
  let rg5p := rg4e.set .x13 t5
  have hex488 : ∃ r5m L, execPureBlock rg5p st 0x488
      [(4, ⟨.SLTU .x14 .x13 .x3⟩), (2, ⟨.ADD .x13 .x13 .x1⟩)] = some (r5m, st, L) ∧
      r5m.get .x13 = w1 ∧ r5m.get .x14 = k5a ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r5m.get r = rg4e.get r) := by
    simp only [execPureBlock, execPureOp, rg5p, h4e3, h4e1, RegFile.get_set_same,
      RegFile.get_set_of_ne, hk5a, hw1, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], fun r h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rg5m, L5m, hx488, h5m13, h5m14, hp5m⟩ := hex488
  obtain ⟨c5m, sh5m, hEx5m, hrel5m, hfif5m⟩ := xyzz_exec_pureBlock (pcEnd := 0x48e) r5p (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.1 hx488
  obtain ⟨e5w, r5w, f0_5w, o5w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel5m
    (by simp [BioFifo.writable, hfif5m, f0_5p, bioFifoDepth])
  rw [h5m13] at e5w r5w f0_5w o5w
  have hex490 : ∃ r5e L, execPureBlock rg5m st 0x490 mr4L4PostSpecs = some (r5e, st, L) ∧
      r5e.get .x1 = c5 ∧ (∀ r : Reg, r ≠ .x1 → r5e.get r = rg5m.get r) := by
    have h5m1 : rg5m.get .x1 = c4 := by rw [hp5m .x1 (by decide) (by decide), h4e1]
    simp only [mr4L4PostSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, h5m13, h5m14, h5m1, hk5b, hc5, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same], fun r h1 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1), RegFile.get_set_of_ne _ (Ne.symm h1)]
  obtain ⟨rg5e, L5e, hx490, h5e1, hp5e⟩ := hex490
  obtain ⟨c5e, sh5e, hEx5e, hrel5e, hfif5e⟩ := xyzz_exec_pureBlock (pcEnd := 0x498) r5w (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.1 hx490
  have hp5all : ∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → rg5e.get r = rgA.get r :=
    fun r h1 h13 h14 => by rw [hp5e r h1, hp5m r h13 h14, hp4all r h1 h13 h14]
  -- Limb 6 (`0x498..0x4b4`): pop s6, push w2
  obtain ⟨e6p, r6p, f0_6p, o6p⟩ := xyzz_step_add_fifoPop_chk (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) hrel5e
    (by rw [hfif5e, f0_5w, hfif5m, f0_5p]; rfl)
  have h5e4 : rg5e.get .x4 = q3 := by
    rw [hp5all .x4 (by decide) (by decide) (by decide)]
    simp [rgA, rg3, RegFile.get_set_of_ne, RegFile.get_set_same]
  have h5e8 : rg5e.get .x8 = s0 := by
    rw [hp5all .x8 (by decide) (by decide) (by decide)]
    simp [rgA, rg3, RegFile.get_set_of_ne, RegFile.get_set_same]
  obtain ⟨t6a, ht6a⟩ : ∃ v, q3 + s6 = v := ⟨_, rfl⟩
  obtain ⟨k6a, hk6a⟩ : ∃ v, (if BitVec.ult t6a q3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨t6b, ht6b⟩ : ∃ v, t6a + s0 = v := ⟨_, rfl⟩
  obtain ⟨k6b, hk6b⟩ : ∃ v, (if BitVec.ult t6b s0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ v, t6b + c5 = v := ⟨_, rfl⟩
  obtain ⟨k6c, hk6c⟩ : ∃ v, (if BitVec.ult w2 c5 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ v, k6c + (k6a + k6b) = v := ⟨_, rfl⟩
  rw [h5e4, ht6a] at e6p r6p
  let rg6p := rg5e.set .x13 t6a
  have hex49c : ∃ r6m L, execPureBlock rg6p st 0x49c mr4L6PreSpecs = some (r6m, st, L) ∧
      r6m.get .x13 = w2 ∧ r6m.get .x14 = k6a + k6b ∧ r6m.get .x1 = k6c ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r6m.get r = rg5e.get r) := by
    simp only [mr4L6PreSpecs, execPureBlock, execPureOp, rg6p, h5e4, h5e8, h5e1,
      RegFile.get_set_same, RegFile.get_set_of_ne, hk6a, ht6b, hk6b, hw2, hk6c,
      ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      fun r h1 h13 h14 h15 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rg6m, L6m, hx49c, h6m13, h6m14, h6m1, hp6m⟩ := hex49c
  obtain ⟨c6m, sh6m, hEx6m, hrel6m, hfif6m⟩ := xyzz_exec_pureBlock (pcEnd := 0x4b0) r6p (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.1 hx49c
  obtain ⟨e6w, r6w, f0_6w, o6w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel6m
    (by simp [BioFifo.writable, hfif6m, f0_6p, bioFifoDepth])
  rw [h6m13] at e6w r6w f0_6w o6w
  have hex4b2 : execPureBlock rg6m st 0x4b2 [(2, ⟨.ADD .x1 .x1 .x14⟩)] =
      some (rg6m.set .x1 c6, st, [.fetch 0x4b2#32 2]) := by
    simp only [execPureBlock, execPureOp, h6m1, h6m14, hc6, List.append_nil]
  obtain ⟨c6e, sh6e, hEx6e, hrel6e, hfif6e⟩ := xyzz_exec_pureBlock (pcEnd := 0x4b4) r6w (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hex4b2
  let rg6e := rg6m.set .x1 c6
  have hp6all : ∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → rg6e.get r = rgA.get r :=
    fun r h1 h13 h14 h15 => by
      rw [RegFile.get_set_of_ne _ (Ne.symm h1), hp6m r h1 h13 h14 h15, hp5all r h1 h13 h14]
  -- Limb 7 (`0x4b4..0x4de`): pop s7, push w3
  obtain ⟨e7p, r7p, f0_7p, o7p⟩ := xyzz_step_addi_fifoPop_chk (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) hrel6e
    (by rw [hfif6e, f0_6w, hfif6m, f0_6p]; rfl)
  have h6e8 : rg6e.get .x8 = s0 := by
    rw [hp6all .x8 (by decide) (by decide) (by decide) (by decide)]
    simp [rgA, rg3, RegFile.get_set_of_ne, RegFile.get_set_same]
  have h6e9 : rg6e.get .x9 = s1 := by
    rw [hp6all .x9 (by decide) (by decide) (by decide) (by decide)]
    simp [rgA, rg3, RegFile.get_set_of_ne, RegFile.get_set_same]
  have h6e27 : rg6e.get .x27 = w8p := by
    rw [hp6all .x27 (by decide) (by decide) (by decide) (by decide)]
    simpa [rgA, rg3, RegFile.get_set_of_ne] using hx27
  have h6e1 : rg6e.get .x1 = c6 := by simp [rg6e, RegFile.get_set_same]
  obtain ⟨d7, hd7⟩ : ∃ v, s7 - s0 = v := ⟨_, rfl⟩
  obtain ⟨b7, hb7⟩ : ∃ v, ((if BitVec.ult s7 s0 then 1#32 else 0#32) ^^^ 1#32) = v := ⟨_, rfl⟩
  obtain ⟨t7, ht7⟩ : ∃ v, d7 + s1 = v := ⟨_, rfl⟩
  obtain ⟨k7a, hk7a⟩ : ∃ v, (if BitVec.ult t7 s1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ v, t7 + c6 = v := ⟨_, rfl⟩
  obtain ⟨k7b, hk7b⟩ : ∃ v, (if BitVec.ult w3 c6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c7, hc7⟩ : ∃ v, k7b + (b7 + k7a) + w8p = v := ⟨_, rfl⟩
  let rg7p := rg6e.set .x13 s7
  have hex4b8 : ∃ r7m L, execPureBlock rg7p st 0x4b8 mr4L7PreSpecs = some (r7m, st, L) ∧
      r7m.get .x10 = w3 ∧ r7m.get .x1 = c7 ∧
      r7m.get .x13 = s1 ^^^ (-1 : Int64).toBitVec.setWidth 32 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r7m.get r = rg6e.get r) :=
        by
    have h1i : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
    simp only [mr4L7PreSpecs, execPureBlock, execPureOp, rg7p, h6e8, h6e9, h6e27, h6e1, h1i,
      RegFile.get_set_same, RegFile.get_set_of_ne, hd7, hb7, ht7, hk7a, hw3, hk7b, hc7,
      ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      fun r h1 h10 h13 h14 h15 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1), RegFile.get_set_of_ne _ (Ne.symm h1),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h1),
      RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h10),
      RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rg7m, L7m, hx4b8, h7m10, h7m1, h7m13, hp7m⟩ := hex4b8
  obtain ⟨c7m, sh7m, hEx7m, hrel7m, hfif7m⟩ := xyzz_exec_pureBlock (pcEnd := 0x4dc) r7p (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.1 hx4b8
  obtain ⟨e7w, r7w, f0_7w, o7w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel7m
    (by simp [BioFifo.writable, hfif7m, f0_7p, bioFifoDepth])
  rw [h7m10] at e7w r7w f0_7w o7w
  -- Arithmetic checks for limbs 4..7
  have hc3le : c3.toNat ≤ 2 := by
    rw [← hc3]
    split <;> decide
  have hL4 := adc2_chain s4 s1 c3 hc3le
  dsimp only at hL4
  rw [ht4, hk4a, hw0, hk4b, hc4] at hL4
  have hL5 := adc2_chain s5 s2 c4 hL4.1
  dsimp only at hL5
  rw [ht5, hk5a, hw1, hk5b, hc5] at hL5
  have hL6 := adc3_chain s6 q3 s0 c5 hL5.1
  dsimp only at hL6
  rw [ht6a, hk6a, ht6b, hk6b, hw2, hk6c, hc6] at hL6
  have hL7 := mr4_l7_arith s7 s0 s1 c6 w8p hL6.1 hw8p
  dsimp only at hL7
  rw [hd7, hb7, ht7, hk7a, hw3, hk7b, hc7] at hL7
  have hp7all : ∀ r : Reg, r ≠ .x1 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      rg7m.get r = rgA.get r := fun r h1 h10 h13 h14 h15 => by
    rw [hp7m r h1 h10 h13 h14 h15, hp6all r h1 h13 h14 h15]
  refine ⟨_, _, rg7m, q3, c3, w0, c4, w1, c5, w2, c6, w3, c7,
    [.fifoPop 0 s0, .fifoPop 0 s1, .fifoPop 0 s2, .fifoPop 0 s3, .fifoPop 0 s4, .fifoPush 0 w0,
     .fifoPop 0 s5, .fifoPush 0 w1, .fifoPop 0 s6, .fifoPush 0 w2, .fifoPop 0 s7, .fifoPush 0 w3],
    hq3.symm, hc3.symm, ⟨hL4.2, hL4.1⟩, ⟨hL5.2, hL5.1⟩, ⟨hL6.2, hL6.1⟩, ⟨hL7.2, hL7.1⟩,
    fun clks hcl => ?_, r7w,
    by rw [hp7all .x8 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [rgA, rg3,
      RegFile.get_set_of_ne, RegFile.get_set_same],
    by rw [hp7all .x9 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [rgA, rg3,
      RegFile.get_set_of_ne, RegFile.get_set_same],
    by rw [hp7all .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [rgA, rg3,
      RegFile.get_set_of_ne, RegFile.get_set_same],
    by rw [hp7all .x4 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [rgA, rg3,
      RegFile.get_set_of_ne, RegFile.get_set_same],
    h7m13, h7m1,
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hp7all _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [rgA, rg3,
          RegFile.get_set_of_ne]),
    by rw [f0_7w, hfif7m, f0_7p]; rfl,
    fun fid hne => by
      rw [o7w fid hne, hfif7m, o7p fid hne, hfif6e, o6w fid hne, hfif6m, o6p fid hne,
          hfif5e, o5w fid hne, hfif5m, o5p fid hne, hfif4e, o4w fid hne, hfif4m, o4p fid hne,
          hfifA, o3 fid hne, o2 fid hne, o1 fid hne, o0 fid hne]⟩
  have hsp : clks = [clks[0]'(by omega)] ++ [clks[1]'(by omega)] ++ [clks[2]'(by omega)] ++
      [clks[3]'(by omega)] ++ [clks[4]'(by omega)] ++ [clks[5]'(by omega)] ++
      (clks.drop 6).take 2 ++ [clks[8]'(by omega)] ++ (clks.drop 9).take 2 ++
      [clks[11]'(by omega)] ++ (clks.drop 12).take 2 ++ [clks[14]'(by omega)] ++
      (clks.drop 15).take 2 ++ [clks[17]'(by omega)] ++ (clks.drop 18).take 6 ++
      [clks[24]'(by omega)] ++ [clks[25]'(by omega)] ++ [clks[26]'(by omega)] ++
      (clks.drop 27).take 11 ++ [clks[38]'(by omega)] := by
    have hdrop : ∀ (n : Nat) (hn : n < clks.length),
      clks.drop n = clks[n]'hn :: clks.drop (n + 1) :=
      fun _ hn => List.drop_eq_getElem_cons hn
    have ht : ∀ (a b : Nat), clks.drop a = (clks.drop a).take b ++ clks.drop (a + b) :=
      fun a b => by
      simpa only [List.drop_drop] using (List.take_append_drop b (clks.drop a)).symm
    have hfin : clks.drop 39 = [] := List.drop_eq_nil_of_le (by omega)
    have hchain : clks.drop 0 =
        clks[0]'(by omega) :: clks[1]'(by omega) :: clks[2]'(by omega) ::
        clks[3]'(by omega) :: clks[4]'(by omega) :: clks[5]'(by omega) ::
        ((clks.drop 6).take 2 ++ (clks[8]'(by omega) :: ((clks.drop 9).take 2 ++
        (clks[11]'(by omega) :: ((clks.drop 12).take 2 ++ (clks[14]'(by omega) ::
        ((clks.drop 15).take 2 ++ (clks[17]'(by omega) :: ((clks.drop 18).take 6 ++
        (clks[24]'(by omega) :: clks[25]'(by omega) :: clks[26]'(by omega) ::
        ((clks.drop 27).take 11 ++ (clks[38]'(by omega) :: [])))))))))))) := by
      conv =>
        lhs
        rw [hdrop 0 (by omega), hdrop 1 (by omega), hdrop 2 (by omega), hdrop 3 (by omega),
            hdrop 4 (by omega), hdrop 5 (by omega), ht 6 2, hdrop 8 (by omega), ht 9 2,
            hdrop 11 (by omega), ht 12 2, hdrop 14 (by omega), ht 15 2, hdrop 17 (by omega),
            ht 18 6, hdrop 24 (by omega), hdrop 25 (by omega), hdrop 26 (by omega), ht 27 11,
            hdrop 38 (by omega), hfin]
    simpa only [List.drop_zero, List.append_assoc, List.cons_append, List.nil_append] using hchain
  rw [hsp]
  have x0 := e0 (clks[0]'(by omega))
  have x1 := e1 (clks[1]'(by omega))
  have x2 := e2 (clks[2]'(by omega))
  have x3 := e3 (clks[3]'(by omega))
  have x4 := hExA [clks[4]'(by omega)] rfl
  have x5 := e4p (clks[5]'(by omega))
  have x6 := hEx4m ((clks.drop 6).take 2) (by simp [hcl])
  have x7 := e4w (clks[8]'(by omega))
  have x8 := hEx4e ((clks.drop 9).take 2) (by simp [hcl, mr4L4PostSpecs])
  have x9 := e5p (clks[11]'(by omega))
  have x10 := hEx5m ((clks.drop 12).take 2) (by simp [hcl])
  have x11 := e5w (clks[14]'(by omega))
  have x12 := hEx5e ((clks.drop 15).take 2) (by simp [hcl, mr4L4PostSpecs])
  have x13 := e6p (clks[17]'(by omega))
  have x14 := hEx6m ((clks.drop 18).take 6) (by simp [hcl, mr4L6PreSpecs])
  have x15 := e6w (clks[24]'(by omega))
  have x16 := hEx6e [clks[25]'(by omega)] rfl
  have x17 := e7p (clks[26]'(by omega))
  have x18 := hEx7m ((clks.drop 27).take 11) (by simp [hcl, mr4L7PreSpecs])
  have x19 := e7w (clks[38]'(by omega))
  have hcomp := ((((((((((((((((((x0.trans x1).trans x2).trans x3).trans x4).trans x5).trans
    x6).trans x7).trans x8).trans x9).trans x10).trans x11).trans x12).trans x13).trans
    x14).trans x15).trans x16).trans x17).trans x18).trans x19
  have hP0 : (blockPcs 0x46c [(4, ⟨.SLTU .x1 .x4 .x8⟩)]).map (BitVec.ofNat 32) = [0x46c#32] := rfl
  have hP1 : (blockPcs 0x474 [(4, ⟨.SLTU .x14 .x13 .x9⟩), (2, ⟨.ADD .x13 .x13 .x1⟩)]).map
      (BitVec.ofNat 32) = [0x474#32, 0x478#32] := rfl
  have hP2 : (blockPcs 0x47c mr4L4PostSpecs).map (BitVec.ofNat 32) = [0x47c#32, 0x480#32] := rfl
  have hP3 : (blockPcs 0x488 [(4, ⟨.SLTU .x14 .x13 .x3⟩), (2, ⟨.ADD .x13 .x13 .x1⟩)]).map
      (BitVec.ofNat 32) = [0x488#32, 0x48c#32] := rfl
  have hP4 : (blockPcs 0x490 mr4L4PostSpecs).map (BitVec.ofNat 32) = [0x490#32, 0x494#32] := rfl
  have hP5 : (blockPcs 0x4b2 [(2, ⟨.ADD .x1 .x1 .x14⟩)]).map (BitVec.ofNat 32) = [0x4b2#32] := rfl
  rw [hP0, hP1, hP2, hP3, hP4, hP5] at hcomp
  simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using hcomp

private theorem mr4_stage_hi {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {s0 s1 s2 q3 s8 s9 s10 s11 w0 w1 w2 w3 c7 a1Next : BitVec 32}
    {f2Rest : List (BitVec 32)}
    (hc7 : c7.toNat ≤ 5)
    (hrel : XyzzRel c₁ sh₁ regs st 0x4de)
    (h8 : regs.get .x8 = s0) (h9 : regs.get .x9 = s1) (h3 : regs.get .x3 = s2)
    (h4 : regs.get .x4 = q3) (h13 : regs.get .x13 = s1 ^^^ (-1 : Int64).toBitVec.setWidth 32)
    (h1 : regs.get .x1 = c7)
    (h5 : regs.get .x5 = s8) (h6 : regs.get .x6 = s9) (h7 : regs.get .x7 = s10)
    (h26 : regs.get .x26 = s11)
    (hf0 : (sh₁.fifos.get 0).entries = [w0, w1, w2, w3])
    (hf2 : (sh₁.fifos.get 2).entries = a1Next :: f2Rest) :
    ∃ (c₂ : BioCoreState) (sh₂ : BioSharedState) (r₂ : RegFile 32)
      (w4 c8 w5 c9 w6 c10 w7 c11 b11 : BitVec 32) (opsHi : List BioIoOp),
      (w4.toNat + 2 ^ 32 * c8.toNat + s1.toNat + 1 =
        s8.toNat + c7.toNat + 2 ^ 32 + s2.toNat + s0.toNat ∧ c8.toNat ≤ 4) ∧
      (w5.toNat + 2 ^ 32 * c9.toNat + s2.toNat + 1 =
        s9.toNat + c8.toNat + 2 ^ 32 + q3.toNat + s1.toNat ∧ c9.toNat ≤ 4) ∧
      (w6.toNat + 2 ^ 32 * c10.toNat + q3.toNat + 1 =
        s10.toNat + c9.toNat + 2 ^ 32 + s2.toNat ∧ c10.toNat ≤ 3) ∧
      (w7.toNat + 2 ^ 32 * c11.toNat + 1 =
        s11.toNat + c10.toNat + q3.toNat + 2 ^ 32 * b11.toNat ∧ c11.toNat ≤ 2 ∧ b11.toNat ≤ 1) ∧
      (∀ clks : List (BitVec 30), clks.length = 45 →
        XyzzExec c₁ sh₁ clks c₂ sh₂ opsHi
          ((blockPcs 0x4de mr4L8Specs).map (BitVec.ofNat 32) ++ [0x508#32] ++
           (blockPcs 0x50a mr4L9Specs).map (BitVec.ofNat 32) ++ [0x52c#32] ++
           (blockPcs 0x52e mr4L10Specs).map (BitVec.ofNat 32) ++ [0x544#32] ++
           (blockPcs 0x546 mr4L11Specs).map (BitVec.ofNat 32) ++
           [0x554#32, 0x556#32, 0x558#32])) ∧
      XyzzRel c₂ sh₂ r₂ st 0x55c ∧
      r₂.get .x11 = a1Next ∧ r₂.get .x27 = c11 - b11 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x12 → r₂.get r = regs.get r) ∧
      (sh₂.fifos.get 0).entries = [w0, w1, w2, w3, w4, w5, w6, w7] ∧
      (sh₂.fifos.get 2).entries = f2Rest ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₂.fifos.get fid = sh₁.fifos.get fid) := by
  have hc := mr4_all_checks
  have hp := mr4_pure_pcs_1
  let nq1 := s1 ^^^ (-1 : Int64).toBitVec.setWidth 32
  let nq2 := s2 ^^^ (-1 : Int64).toBitVec.setWidth 32
  let nq3 := q3 ^^^ (-1 : Int64).toBitVec.setWidth 32
  -- Limb 8 (`0x4de..0x50a`)
  obtain ⟨a8_0, ha8_0⟩ : ∃ v, s8 + c7 = v := ⟨_, rfl⟩
  obtain ⟨k8_0, hk8_0⟩ : ∃ v, (if BitVec.ult a8_0 c7 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a8_1, ha8_1⟩ : ∃ v, a8_0 + nq1 = v := ⟨_, rfl⟩
  obtain ⟨k8_1, hk8_1⟩ : ∃ v, (if BitVec.ult a8_1 nq1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a8_2, ha8_2⟩ : ∃ v, a8_1 + s2 = v := ⟨_, rfl⟩
  obtain ⟨k8_2, hk8_2⟩ : ∃ v, (if BitVec.ult a8_2 s2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ v, a8_2 + s0 = v := ⟨_, rfl⟩
  obtain ⟨k8_3, hk8_3⟩ : ∃ v, (if BitVec.ult w4 s0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c8, hc8⟩ : ∃ v, k8_0 + k8_1 + k8_2 + k8_3 = v := ⟨_, rfl⟩
  obtain ⟨a9_0, ha9_0⟩ : ∃ v, s9 + c8 = v := ⟨_, rfl⟩
  obtain ⟨k9_0, hk9_0⟩ : ∃ v, (if BitVec.ult a9_0 c8 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have h13' : regs.get .x13 = nq1 := h13
  have hex4de : ∃ r8 L, execPureBlock regs st 0x4de mr4L8Specs = some (r8, st, L) ∧
      r8.get .x5 = w4 ∧ r8.get .x6 = a9_0 ∧ r8.get .x1 = k9_0 ∧ r8.get .x13 = nq2 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r8.get r = regs.get r) := by
    simp only [mr4L8Specs, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h8, h3, h13', h1, h5, h6, ha8_0, hk8_0, ha8_1, hk8_1, ha8_2, hk8_2, hw4, hk8_3, hc8,
      ha9_0, hk9_0, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same, nq2], fun r h1' h5' h6' h13' h14' => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h6'),
      RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h13'),
      RegFile.get_set_of_ne _ (Ne.symm h14'), RegFile.get_set_of_ne _ (Ne.symm h5'),
      RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h14'),
      RegFile.get_set_of_ne _ (Ne.symm h5'), RegFile.get_set_of_ne _ (Ne.symm h1'),
      RegFile.get_set_of_ne _ (Ne.symm h14'), RegFile.get_set_of_ne _ (Ne.symm h5'),
      RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h5')]
  obtain ⟨r8, L8, hx4de, hr8_5, hr8_6, hr8_1, hr8_13, hp8⟩ := hex4de
  obtain ⟨c8s, sh8, hEx8, hrel8, hfif8⟩ := xyzz_exec_pureBlock (pcEnd := 0x508) hrel (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.1 hx4de
  obtain ⟨e8w, r8w, f0_8w, o8w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel8
    (by simp [BioFifo.writable, hfif8, hf0, bioFifoDepth])
  rw [hr8_5] at e8w r8w f0_8w o8w
  -- Limb 9 (`0x50a..0x52e`)
  obtain ⟨a9_1, ha9_1⟩ : ∃ v, a9_0 + nq2 = v := ⟨_, rfl⟩
  obtain ⟨k9_1, hk9_1⟩ : ∃ v, (if BitVec.ult a9_1 nq2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a9_2, ha9_2⟩ : ∃ v, a9_1 + q3 = v := ⟨_, rfl⟩
  obtain ⟨k9_2, hk9_2⟩ : ∃ v, (if BitVec.ult a9_2 q3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ v, a9_2 + s1 = v := ⟨_, rfl⟩
  obtain ⟨k9_3, hk9_3⟩ : ∃ v, (if BitVec.ult w5 s1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c9, hc9⟩ : ∃ v, k9_0 + k9_1 + k9_2 + k9_3 = v := ⟨_, rfl⟩
  obtain ⟨a10_0, ha10_0⟩ : ∃ v, s10 + c9 = v := ⟨_, rfl⟩
  obtain ⟨k10_0, hk10_0⟩ : ∃ v, (if BitVec.ult a10_0 c9 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have hr8_4 : r8.get .x4 = q3 := by
    rw [hp8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
  have hr8_9 : r8.get .x9 = s1 := by
    rw [hp8 .x9 (by decide) (by decide) (by decide) (by decide) (by decide), h9]
  have hr8_7 : r8.get .x7 = s10 := by
    rw [hp8 .x7 (by decide) (by decide) (by decide) (by decide) (by decide), h7]
  have hex50a : ∃ r9 L, execPureBlock r8 st 0x50a mr4L9Specs = some (r9, st, L) ∧
      r9.get .x6 = w5 ∧ r9.get .x7 = a10_0 ∧ r9.get .x1 = k10_0 ∧ r9.get .x13 = nq3 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 → r9.get r = r8.get r) := by
    simp only [mr4L9Specs, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hr8_6, hr8_1, hr8_13, hr8_4, hr8_9, hr8_7, ha9_1, hk9_1, ha9_2, hk9_2, hw5, hk9_3, hc9,
      ha10_0, hk10_0, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same, nq3], fun r h1' h6' h7' h13' h14' => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h7'),
      RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h13'),
      RegFile.get_set_of_ne _ (Ne.symm h14'), RegFile.get_set_of_ne _ (Ne.symm h6'),
      RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h14'),
      RegFile.get_set_of_ne _ (Ne.symm h6'), RegFile.get_set_of_ne _ (Ne.symm h1'),
      RegFile.get_set_of_ne _ (Ne.symm h14'), RegFile.get_set_of_ne _ (Ne.symm h6')]
  obtain ⟨r9, L9, hx50a, hr9_6, hr9_7, hr9_1, hr9_13, hp9⟩ := hex50a
  obtain ⟨c9s, sh9, hEx9, hrel9, hfif9⟩ := xyzz_exec_pureBlock (pcEnd := 0x52c) r8w (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.1 hx50a
  obtain ⟨e9w, r9w, f0_9w, o9w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel9
    (by unfold BioFifo.writable; rw [hfif9, f0_8w, hfif8, hf0]; simp [bioFifoDepth])
  rw [hr9_6] at e9w r9w f0_9w o9w
  -- Limb 10 (`0x52e..0x546`)
  obtain ⟨a10_1, ha10_1⟩ : ∃ v, a10_0 + nq3 = v := ⟨_, rfl⟩
  obtain ⟨k10_1, hk10_1⟩ : ∃ v, (if BitVec.ult a10_1 nq3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w6, hw6⟩ : ∃ v, a10_1 + s2 = v := ⟨_, rfl⟩
  obtain ⟨k10_2, hk10_2⟩ : ∃ v, (if BitVec.ult w6 s2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c10, hc10⟩ : ∃ v, k10_0 + k10_1 + k10_2 = v := ⟨_, rfl⟩
  obtain ⟨a11_0, ha11_0⟩ : ∃ v, s11 + c10 = v := ⟨_, rfl⟩
  obtain ⟨k11_0, hk11_0⟩ : ∃ v, (if BitVec.ult a11_0 c10 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have hr9_3 : r9.get .x3 = s2 := by
    rw [hp9 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]
  have hr9_26 : r9.get .x26 = s11 := by
    rw [hp9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h26]
  have hex52e : ∃ r10 L, execPureBlock r9 st 0x52e mr4L10Specs = some (r10, st, L) ∧
      r10.get .x7 = w6 ∧ r10.get .x26 = a11_0 ∧ r10.get .x1 = k11_0 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x7 → r ≠ .x14 → r ≠ .x26 → r10.get r = r9.get r) := by
    simp only [mr4L10Specs, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hr9_7, hr9_1, hr9_13, hr9_3, hr9_26, ha10_1, hk10_1, hw6, hk10_2, hc10, ha11_0, hk11_0,
      ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      fun r h1' h7' h14' h26' => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h26'),
      RegFile.get_set_of_ne _ (Ne.symm h1'), RegFile.get_set_of_ne _ (Ne.symm h14'),
      RegFile.get_set_of_ne _ (Ne.symm h7'), RegFile.get_set_of_ne _ (Ne.symm h1'),
      RegFile.get_set_of_ne _ (Ne.symm h14'), RegFile.get_set_of_ne _ (Ne.symm h7')]
  obtain ⟨r10, L10, hx52e, hr10_7, hr10_26, hr10_1, hp10⟩ := hex52e
  obtain ⟨c10s, sh10, hEx10, hrel10, hfif10⟩ := xyzz_exec_pureBlock (pcEnd := 0x544) r9w (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.1 hx52e
  obtain ⟨e10w, r10w, f0_10w, o10w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel10
    (by unfold BioFifo.writable; rw [hfif10, f0_9w, hfif9, f0_8w, hfif8, hf0]; simp [bioFifoDepth])
  rw [hr10_7] at e10w r10w f0_10w o10w
  -- Limb 11 (`0x546..0x55c`)
  obtain ⟨a11_1, ha11_1⟩ : ∃ v, a11_0 + q3 = v := ⟨_, rfl⟩
  obtain ⟨k11_1, hk11_1⟩ : ∃ v, (if BitVec.ult a11_1 q3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b11, hb11⟩ : ∃ v,
    (if BitVec.ult a11_1 ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32) = v :=
    ⟨_, rfl⟩
  obtain ⟨c11, hc11⟩ : ∃ v, k11_0 + k11_1 = v := ⟨_, rfl⟩
  obtain ⟨w7, hw7⟩ : ∃ v, a11_1 + (-1 : Int64).toBitVec.setWidth 32 = v := ⟨_, rfl⟩
  have hr10_4 : r10.get .x4 = q3 := by
    rw [hp10 .x4 (by decide) (by decide) (by decide) (by decide),
        hp9 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), hr8_4]
  have hex546 : ∃ r11 L, execPureBlock r10 st 0x546 mr4L11Specs = some (r11, st, L) ∧
      r11.get .x26 = w7 ∧ r11.get .x1 = c11 ∧ r11.get .x15 = b11 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 → r11.get r = r10.get r) := by
    simp only [mr4L11Specs, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hr10_26, hr10_1, hr10_4, ha11_1, hk11_1, hb11, hc11, hw7,
      ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], fun r h1' h14' h15' h26' => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h26'), RegFile.get_set_of_ne _ (Ne.symm h1'),
      RegFile.get_set_of_ne _ (Ne.symm h15'), RegFile.get_set_of_ne _ (Ne.symm h14'),
      RegFile.get_set_of_ne _ (Ne.symm h26')]
  obtain ⟨r11, L11, hx546, hr11_26, hr11_1, hr11_15, hp11⟩ := hex546
  obtain ⟨c11s, sh11, hEx11, hrel11, hfif11⟩ := xyzz_exec_pureBlock (pcEnd :=
    0x554) r10w (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.1 hx546
  obtain ⟨e11w, r11w, f0_11w, o11w⟩ := xyzz_step_mv_fifoPush (fid := 0)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hrel11
    (by unfold BioFifo.writable; rw [hfif11, f0_10w, hfif10, f0_9w, hfif9, f0_8w, hfif8,
      hf0]; simp [bioFifoDepth])
  rw [hr11_26] at e11w r11w f0_11w o11w
  obtain ⟨e18p, r18p, f2_18p, o18p⟩ := xyzz_step_mv_fifoPop (fid := 2)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (by decide) r11w
    (by rw [o11w 2 (by decide), hfif11, o10w 2 (by decide), hfif10, o9w 2 (by decide), hfif9,
        o8w 2 (by decide), hfif8, hf2])
  let r12 := r11.set .x11 a1Next
  have hex558 : execPureBlock r12 st 0x558 [(4, ⟨.SUB .x27 .x1 .x15⟩)] =
      some (r12.set .x27 (c11 - b11), st, [.fetch 0x558#32 4]) := by
    simp only [execPureBlock, execPureOp, r12, RegFile.get_set_of_ne, hr11_1, hr11_15,
      List.append_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  obtain ⟨cF, shF, hExF, hrelF, hfifF⟩ := xyzz_exec_pureBlock (pcEnd := 0x55c) r18p (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hp.2.2.2.2.2.2.2.2.2.2.2.2 hex558
  -- Arithmetic for limbs 8..11
  have hL8 := mr4_l89_arith s8 c7 s1 s2 s0 hc7
  dsimp only at hL8
  rw [ha8_0, hk8_0, show s1 ^^^ (-1 : Int64).toBitVec.setWidth 32 = nq1 from rfl,
    ha8_1, hk8_1, ha8_2, hk8_2, hw4, hk8_3, hc8] at hL8
  have hL9 := mr4_l89_arith s9 c8 s2 q3 s1 (Nat.le_trans hL8.1 (by decide))
  dsimp only at hL9
  rw [ha9_0, hk9_0, show s2 ^^^ (-1 : Int64).toBitVec.setWidth 32 = nq2 from rfl,
    ha9_1, hk9_1, ha9_2, hk9_2, hw5, hk9_3, hc9] at hL9
  have hL10 := mr4_l10_arith s10 c9 q3 s2 hL9.1
  dsimp only at hL10
  rw [ha10_0, hk10_0, show q3 ^^^ (-1 : Int64).toBitVec.setWidth 32 = nq3 from rfl,
    ha10_1, hk10_1, hw6, hk10_2, hc10] at hL10
  have hL11 := mr4_l11_arith s11 c10 q3 hL10.1
  dsimp only at hL11
  rw [ha11_0, hk11_0, ha11_1, hk11_1, hb11, hc11, hw7] at hL11
  refine ⟨cF, shF, r12.set .x27 (c11 - b11), w4, c8, w5, c9, w6, c10, w7, c11, b11,
    [.fifoPush 0 w4, .fifoPush 0 w5, .fifoPush 0 w6, .fifoPush 0 w7, .fifoPop 2 a1Next],
    ⟨hL8.2, hL8.1⟩, ⟨hL9.2, hL9.1⟩, ⟨hL10.2, hL10.1⟩, hL11, fun clks hcl => ?_, hrelF,
    by simp [r12, RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_same],
    fun r hr => by
      rcases hr with rfl | rfl <;>
        (simp only [r12, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
         rw [hp11 _ (by decide) (by decide) (by decide) (by decide),
             hp10 _ (by decide) (by decide) (by decide) (by decide),
             hp9 _ (by decide) (by decide) (by decide) (by decide) (by decide),
             hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]),
    by rw [hfifF, o18p 0 (by decide), f0_11w, hfif11, f0_10w, hfif10, f0_9w, hfif9, f0_8w, hfif8,
      hf0]; rfl,
    by rw [hfifF, f2_18p],
    fun fid hne0 hne2 => by
      rw [hfifF, o18p fid hne2, o11w fid hne0, hfif11, o10w fid hne0, hfif10,
          o9w fid hne0, hfif9, o8w fid hne0, hfif8]⟩
  have hsp : clks = clks.take 14 ++ [clks[14]'(by omega)] ++ (clks.drop 15).take 12 ++
      [clks[27]'(by omega)] ++ (clks.drop 28).take 8 ++ [clks[36]'(by omega)] ++
      (clks.drop 37).take 5 ++ [clks[42]'(by omega)] ++ [clks[43]'(by omega)] ++
      [clks[44]'(by omega)] := by
    have hdrop : ∀ (n : Nat) (hn : n < clks.length),
      clks.drop n = clks[n]'hn :: clks.drop (n + 1) :=
      fun _ hn => List.drop_eq_getElem_cons hn
    have ht : ∀ (a b : Nat), clks.drop a = (clks.drop a).take b ++ clks.drop (a + b) :=
      fun a b => by
      simpa only [List.drop_drop] using (List.take_append_drop b (clks.drop a)).symm
    have hfin : clks.drop 45 = [] := List.drop_eq_nil_of_le (by omega)
    have hchain : clks.drop 0 =
        (clks.drop 0).take 14 ++ (clks[14]'(by omega) :: ((clks.drop 15).take 12 ++
        (clks[27]'(by omega) :: ((clks.drop 28).take 8 ++ (clks[36]'(by omega) ::
        ((clks.drop 37).take 5 ++ (clks[42]'(by omega) :: clks[43]'(by omega) ::
        clks[44]'(by omega) :: []))))))) := by
      conv =>
        lhs
        rw [ht 0 14, hdrop 14 (by omega), ht 15 12, hdrop 27 (by omega), ht 28 8,
            hdrop 36 (by omega), ht 37 5, hdrop 42 (by omega), hdrop 43 (by omega),
            hdrop 44 (by omega), hfin]
    simpa only [List.drop_zero, List.append_assoc, List.cons_append, List.nil_append] using hchain
  rw [hsp]
  have y0 := hEx8 (clks.take 14) (by simp [hcl, mr4L8Specs])
  have y1 := e8w (clks[14]'(by omega))
  have y2 := hEx9 ((clks.drop 15).take 12) (by simp [hcl, mr4L9Specs])
  have y3 := e9w (clks[27]'(by omega))
  have y4 := hEx10 ((clks.drop 28).take 8) (by simp [hcl, mr4L10Specs])
  have y5 := e10w (clks[36]'(by omega))
  have y6 := hEx11 ((clks.drop 37).take 5) (by simp [hcl, mr4L11Specs])
  have y7 := e11w (clks[42]'(by omega))
  have y8 := e18p (clks[43]'(by omega))
  have y9 := hExF [clks[44]'(by omega)] rfl
  have hcomp := ((((((((y0.trans y1).trans y2).trans y3).trans y4).trans y5).trans y6).trans
    y7).trans y8).trans y9
  have hPf : (blockPcs 0x558 [(4, ⟨.SUB .x27 .x1 .x15⟩)]).map (BitVec.ofNat 32) = [0x558#32] := rfl
  rw [hPf] at hcomp
  simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using hcomp

/-! ## 4. Complete `.Le14_mont_red4` (`0x460..0x55c`, 84 Steps) -/

/-- Full `XyzzExec` spec for `.Le14_mont_red4` (`0x460..0x55c`, 84 steps):
reduces 12-limb `S` (`[s0..s7]` in FIFO0 + `(s8..s11)` in `(t0,t1,t2,x26)`) plus `2^256 * w8p`
into `[w0..w7]` in FIFO0 and `w8` in `x27` with exact `montRed4`, popping `a1Next` from FIFO2. -/
theorem montRed4_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w8p a1Next : BitVec 32}
    {f2Rest : List (BitVec 32)}
    (hw8p : w8p.toNat ≤ 2)
    (hrel : XyzzRel c₀ sh₀ regs st 0x460)
    (h5 : regs.get .x5 = s8) (h6 : regs.get .x6 = s9) (h7 : regs.get .x7 = s10)
    (h26 : regs.get .x26 = s11) (h27 : regs.get .x27 = w8p)
    (hf0 : (sh₀.fifos.get 0).entries = [s0, s1, s2, s3, s4, s5, s6, s7])
    (hf2 : (sh₀.fifos.get 2).entries = a1Next :: f2Rest) :
    ∃ c₂ sh₂ r₂ w0 w1 w2 w3 w4 w5 w6 w7 w8 ops,
      evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * w8.toNat =
        montRed4 (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] +
          2 ^ 256 * w8p.toNat) ∧
      (∀ clks : List (BitVec 30), clks.length = 84 →
        XyzzExec c₀ sh₀ clks c₂ sh₂ ops montRed4Pcs) ∧
      XyzzRel c₂ sh₂ r₂ st 0x55c ∧
      r₂.get .x11 = a1Next ∧ r₂.get .x27 = w8 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x12 → r₂.get r = regs.get r) ∧
      (sh₂.fifos.get 0).entries = [w0, w1, w2, w3, w4, w5, w6, w7] ∧
      (sh₂.fifos.get 2).entries = f2Rest ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₂.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨c₁, sh₁, r₁, q3, c3, w0, c4, w1, c5, w2, c6, w3, c7, opsLo,
    hq3, hc3, hL4, hL5, hL6, hL7, hExLo, hrel1, h1_8, h1_9, h1_3, h1_4, h1_13, h1_1,
    hpLo, hf0_1, hoLo⟩ := mr4_stage_lo hw8p hrel h27 hf0
  obtain ⟨c₂, sh₂, r₂, w4, c8, w5, c9, w6, c10, w7, c11, b11, opsHi,
    hL8, hL9, hL10, hL11, hExHi, hrel2, h2_11, h2_27, hpHi, hf0_2, hf2_2, hoHi⟩ :=
    mr4_stage_hi hL7.2 hrel1 h1_8 h1_9 h1_3 h1_4 h1_13 h1_1
      (by rw [hpLo .x5 (Or.inr (Or.inl rfl)), h5])
      (by rw [hpLo .x6 (Or.inr (Or.inr (Or.inl rfl))), h6])
      (by rw [hpLo .x7 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h7])
      (by rw [hpLo .x26 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), h26])
      hf0_1 (by rw [hoLo 2 (by decide), hf2])
  have harith := montRed4_limbs_arith hw8p hq3 hc3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
  refine ⟨c₂, sh₂, r₂, w0, w1, w2, w3, w4, w5, w6, w7, c11 - b11, opsLo ++ opsHi,
    harith.2, fun clks hcl => ?_, hrel2, h2_11, h2_27,
    fun r hr => by
      rcases hr with rfl | rfl
      · exact (hpHi .x2 (Or.inl rfl)).trans (hpLo .x2 (Or.inl rfl))
      · exact (hpHi .x12 (Or.inr rfl)).trans (hpLo .x12 (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl)))))),
    hf0_2, hf2_2, fun fid h0 h2 => (hoHi fid h0 h2).trans (hoLo fid h0)⟩
  rw [show clks = clks.take 39 ++ clks.drop 39 from (List.take_append_drop 39 clks).symm]
  have eLo := hExLo (clks.take 39) (by simp [hcl])
  have eHi := hExHi (clks.drop 39) (by simp [hcl])
  have hcomp := eLo.trans eHi
  have hPcsEq : ([0x460#32, 0x462#32, 0x464#32, 0x468#32, 0x46c#32,
      0x470#32, 0x474#32, 0x478#32, 0x47a#32, 0x47c#32, 0x480#32,
      0x484#32, 0x488#32, 0x48c#32, 0x48e#32, 0x490#32, 0x494#32,
      0x498#32] ++
     (blockPcs 0x49c mr4L6PreSpecs).map (BitVec.ofNat 32) ++
     [0x4b0#32, 0x4b2#32, 0x4b4#32] ++
     (blockPcs 0x4b8 mr4L7PreSpecs).map (BitVec.ofNat 32) ++
     [0x4dc#32]) ++
    ((blockPcs 0x4de mr4L8Specs).map (BitVec.ofNat 32) ++ [0x508#32] ++
     (blockPcs 0x50a mr4L9Specs).map (BitVec.ofNat 32) ++ [0x52c#32] ++
     (blockPcs 0x52e mr4L10Specs).map (BitVec.ofNat 32) ++ [0x544#32] ++
     (blockPcs 0x546 mr4L11Specs).map (BitVec.ofNat 32) ++
     [0x554#32, 0x556#32, 0x558#32]) = montRed4Pcs := by
    simp only [montRed4Pcs, List.append_assoc]
  rw [hPcsEq] at hcomp
  exact hcomp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
