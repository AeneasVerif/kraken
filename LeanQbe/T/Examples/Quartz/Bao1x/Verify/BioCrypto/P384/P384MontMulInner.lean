/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384FieldSubProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC CIOS Inner Loop Lifting for `mont_mul` (`P384MontMulInner`)

Exact lifting of the two inner CIOS multiply-accumulate loops (`0x6009_0c66..0x6009_0c90` and
`0x6009_0cba..0x6009_0ce2`) and 32×32→64 multiply-accumulate arithmetic lemmas over `P384SafeSteps`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. 32×32→64 Multiply-Accumulate & CIOS Quotient Arithmetic -/

theorem rvMulhu_toNat (a b : BitVec 32) :
    (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hProdLt : a.toNat * b.toNat < 2 ^ 64 := by
    have h1 : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hExt : ∀ x : BitVec 32, (x.zeroExtend 64).toNat = x.toNat := fun x => by
    change (x.setWidth 64).toNat = x.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  rw [u32_mul_hi, BitVec.extractLsb'_toNat, BitVec.toNat_mul, hExt a, hExt b,
    Nat.mod_eq_of_lt hProdLt, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))

theorem bv32_add_carry_pair (a b : BitVec 32) :
    let s := a + b
    let c : BitVec 32 := if s.ult b then 1#32 else 0#32
    c.toNat ≤ 1 ∧ s.toNat + c.toNat * 2 ^ 32 = a.toNat + b.toNat := by
  intro s c
  have ha := a.isLt; have hb := b.isLt
  have hS : s.toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hS' : s.toNat = a.toNat + b.toNat := by rw [hS, Nat.mod_eq_of_lt h]
    have hC : c = 0#32 := by
      simp only [c, BitVec.ult, hS', show ¬(a.toNat + b.toNat < b.toNat) by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hC, hS']; simp
  · have hS' : s.toNat = a.toNat + b.toNat - 2 ^ 32 := by
      rw [hS, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hC : c = 1#32 := by
      simp only [c, BitVec.ult, hS', show a.toNat + b.toNat - 2 ^ 32 < b.toNat by omega,
        decide_true, ↓reduceIte]
    rw [hC, hS']; simp only [BitVec.toNat_ofNat]; omega

private theorem mul_add_lin {sn c1n hin c2n lon t1n tn xyn cn : Nat}
    (h1 : lon + hin * 2 ^ 32 = xyn) (h2 : t1n + c1n * 2 ^ 32 = tn + cn)
    (h3 : sn + c2n * 2 ^ 32 = lon + t1n) :
    sn + (c1n + hin + c2n) * 2 ^ 32 = tn + xyn + cn := by
  grind

private theorem mul_lt_of_add_mul_lt {sn cn sum : Nat}
    (h1 : sn + cn * 2 ^ 32 = sum) (h2 : sum < 2 ^ 32 * 2 ^ 32) : cn < 2 ^ 32 := by omega

theorem bv32_mul_add_step1 (x y t c : BitVec 32) :
    let hi := rvMulhu x y
    let lo := x * y
    let t1 := t + c
    let c1 : BitVec 32 := if t1.ult c then 1#32 else 0#32
    let s := lo + t1
    let c2 : BitVec 32 := if s.ult t1 then 1#32 else 0#32
    let cout := (c1 + 0#32 + hi) + c2
    s.toNat + cout.toNat * 2 ^ 32 = t.toNat + x.toNat * y.toNat + c.toNat := by
  intro hi lo t1 c1 s c2 cout
  have hx := x.isLt; have hy := y.isLt; have ht := t.isLt; have hc := c.isLt
  have hHi : hi.toNat = (x.toNat * y.toNat) / 2 ^ 32 := rvMulhu_toNat x y
  have hLo : lo.toNat = (x.toNat * y.toNat) % 2 ^ 32 := BitVec.toNat_mul x y
  have hXY : lo.toNat + hi.toNat * 2 ^ 32 = x.toNat * y.toNat := by
    rw [hLo, hHi, Nat.mul_comm _ (2 ^ 32), Nat.mod_add_div]
  obtain ⟨hc1Le, hTC⟩ := bv32_add_carry_pair t c
  obtain ⟨hc2Le, hLT⟩ := bv32_add_carry_pair lo t1
  have hTC' : t1.toNat + c1.toNat * 2 ^ 32 = t.toNat + c.toNat := hTC
  have hLT' : s.toNat + c2.toNat * 2 ^ 32 = lo.toNat + t1.toNat := hLT
  have hSumLt : t.toNat + x.toNat * y.toNat + c.toNat < 2 ^ 32 * 2 ^ 32 := by
    have h1 : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hTot : s.toNat + (c1.toNat + hi.toNat + c2.toNat) * 2 ^ 32 =
      t.toNat + x.toNat * y.toNat + c.toNat :=
    mul_add_lin hXY hTC' hLT'
  have hCoutLt : c1.toNat + hi.toNat + c2.toNat < 2 ^ 32 :=
    mul_lt_of_add_mul_lt hTot hSumLt
  have hCoutNat : cout.toNat = c1.toNat + hi.toNat + c2.toNat := by
    have hZ : c1 + 0#32 = c1 := BitVec.add_zero c1
    dsimp only [cout]; rw [hZ, BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hCoutLt),
      Nat.mod_eq_of_lt hCoutLt]
  rw [hCoutNat]; exact hTot

theorem bv32_mul_add_step2 (x y t c : BitVec 32) :
    let lo := x * y
    let hi := rvMulhu x y
    let t1 := t + c
    let c1 : BitVec 32 := if t1.ult c then 1#32 else 0#32
    let s := lo + t1
    let c2 : BitVec 32 := if s.ult t1 then 1#32 else 0#32
    let cout := c2 + (hi + c1)
    s.toNat + cout.toNat * 2 ^ 32 = t.toNat + x.toNat * y.toNat + c.toNat := by
  have h := bv32_mul_add_step1 x y t c
  dsimp only at h ⊢
  have hEq : (if (x * y + (t + c)).ult (t + c) = true then 1#32 else 0#32) +
      (rvMulhu x y + if (t + c).ult c = true then 1#32 else 0#32) =
      ((if (t + c).ult c = true then 1#32 else 0#32) + 0#32 + rvMulhu x y) +
      (if (x * y + (t + c)).ult (t + c) = true then 1#32 else 0#32) := by
    rw [BitVec.add_zero, BitVec.add_comm (rvMulhu x y), BitVec.add_comm]
  rw [hEq]; exact h

theorem cios_limb0_zero {t0 m0 m0inv : BitVec 32}
    (hmInv : (m0.toNat * m0inv.toNat + 1) % 2 ^ 32 = 0) :
    let u := t0 * m0inv
    let lo := u * m0
    let hi := rvMulhu u m0
    let s := t0 + lo
    let c0 : BitVec 32 := if s.ult lo then 1#32 else 0#32
    let cOut := c0 + hi
    s = 0#32 ∧ cOut.toNat * 2 ^ 32 = t0.toNat + u.toNat * m0.toNat := by
  intro u lo hi s c0 cOut
  have hUM : (u.toNat * m0.toNat) % 2 ^ 32 = (t0.toNat * (m0.toNat * m0inv.toNat)) % 2 ^ 32 := by
    have hu : u.toNat = (t0.toNat * m0inv.toNat) % 2 ^ 32 := BitVec.toNat_mul t0 m0inv
    rw [hu, Nat.mod_mul_mod, show t0.toNat * m0inv.toNat * m0.toNat =
      t0.toNat * (m0.toNat * m0inv.toNat) by ac_rfl]
  have hS0Nat : (t0.toNat + u.toNat * m0.toNat) % 2 ^ 32 = 0 := by
    have h1 : (t0.toNat * (m0.toNat * m0inv.toNat + 1)) % 2 ^ 32 = 0 := by
      rw [Nat.mul_mod, hmInv, Nat.mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hUM, ← Nat.add_mod, Nat.add_comm,
      show t0.toNat * (m0.toNat * m0inv.toNat) + t0.toNat =
        t0.toNat * (m0.toNat * m0inv.toNat + 1) by rw [Nat.mul_add, Nat.mul_one]]
    exact h1
  have hLo : lo.toNat = (u.toNat * m0.toNat) % 2 ^ 32 := BitVec.toNat_mul u m0
  have hHi : hi.toNat = (u.toNat * m0.toNat) / 2 ^ 32 := rvMulhu_toNat u m0
  have hS0 : s = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hLo, Nat.add_mod_mod]; exact hS0Nat
  obtain ⟨hc0Le, hPair⟩ := bv32_add_carry_pair t0 lo
  have hSN : s.toNat = 0 := by rw [hS0]; rfl
  have hT0Lo : t0.toNat + lo.toNat = c0.toNat * 2 ^ 32 := by
    have hPair' : s.toNat + c0.toNat * 2 ^ 32 = t0.toNat + lo.toNat := hPair
    rw [hSN, Nat.zero_add] at hPair'; exact hPair'.symm
  have hSumLt : t0.toNat + u.toNat * m0.toNat < 2 ^ 32 * 2 ^ 32 := by
    have := t0.isLt; have := u.isLt; have := m0.isLt
    have h1 : u.toNat * m0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hTot : (c0.toNat + hi.toNat) * 2 ^ 32 = t0.toNat + u.toNat * m0.toNat := by
    have hUMFull : lo.toNat + hi.toNat * 2 ^ 32 = u.toNat * m0.toNat := by
      rw [hLo, hHi, Nat.mul_comm _ (2 ^ 32), Nat.mod_add_div]
    rw [Nat.add_mul]; omega
  have hCOutLt : c0.toNat + hi.toNat < 2 ^ 32 := by omega
  have hCOutNat : cOut.toNat = c0.toNat + hi.toNat := by
    dsimp only [cOut]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hCOutLt]
  exact ⟨hS0, by rw [hCOutNat]; exact hTot⟩

/-! ## 2. Snapshot of Outer-Loop Registers Preserved Across Both Inner Loops -/

/-- Exact snapshot of all registers preserved across `mont_mul`'s inner loops (`ra`, `t0`, `t1`,
`a6`, `a7`, `sp`, `gp`, `tp`, `s2`–`s11`). -/
structure MontKeep where
  ra : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  sp : BitVec 32
  gp : BitVec 32
  tp : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

def montKeepOfRf (rf : RegFile 32) : MontKeep :=
  ⟨rf.get .ra, rf.get .t0, rf.get .t1, rf.get .a6, rf.get .a7,
   rf.get .sp, rf.get .gp, rf.get .tp,
   rf.get .s2, rf.get .s3, rf.get .s4, rf.get .s5, rf.get .s6,
   rf.get .s7, rf.get .s8, rf.get .s9, rf.get .s10, rf.get .s11⟩

def montKeepOfSym (cr : CryptoRegsV2) : MontKeep :=
  ⟨(cr.get .ra).eval, (cr.get .t0).eval, (cr.get .t1).eval, (cr.get .a6).eval, (cr.get .a7).eval,
   (cr.get .sp).eval, (cr.get .gp).eval, (cr.get .tp).eval,
   (cr.get .s2).eval, (cr.get .s3).eval, (cr.get .s4).eval, (cr.get .s5).eval, (cr.get .s6).eval,
   (cr.get .s7).eval, (cr.get .s8).eval, (cr.get .s9).eval, (cr.get .s10).eval, (cr.get .s11).eval⟩

theorem montKeepOfRf_eq_of_agree {m : P384Mem} {cr : CryptoRegsV2} {rf : RegFile 32}
    (hA : p384RegsAgree m cr rf) :
    montKeepOfRf rf = montKeepOfSym cr := by
  unfold montKeepOfRf montKeepOfSym
  rw [(hA .ra).1, (hA .t0).1, (hA .t1).1, (hA .a6).1, (hA .a7).1,
      (hA .sp).1, (hA .gp).1, (hA .tp).1,
      (hA .s2).1, (hA .s3).1, (hA .s4).1, (hA .s5).1, (hA .s6).1,
      (hA .s7).1, (hA .s8).1, (hA .s9).1, (hA .s10).1, (hA .s11).1]

/-! ## 3. Inner Loop 1 (`0x6009_0c66..0x6009_0c8e`): `t[0..11] += a[i] * b[0..11]` -/

private noncomputable abbrev trInner1Alu : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090c6a#32, 4, .MULHU .a4 .a0 .a5),
    (0x60090c6e#32, 4, .MUL .a0 .a0 .a5),
    (0x60090c72#32, 2, .ADD .a1 .a1 .a2),
    (0x60090c74#32, 4, .SLTU .a2 .a1 .a2),
    (0x60090c78#32, 2, .ADDI .s0 .s0 (.int64 4)),
    (0x60090c7a#32, 2, .ADD .a2 .a2 .t2),
    (0x60090c7c#32, 2, .ADD .a0 .a0 .a1),
    (0x60090c7e#32, 2, .ADD .a2 .a2 .a4),
    (0x60090c80#32, 4, .SLTU .a1 .a0 .a1) ]

private theorem chk_inner1_alu : p384CheckTrace trInner1Alu := by decide +kernel

theorem mont_mul_inner1_spec {st0 : MachineState 32} {pT pB : BitVec 32} {ai : BitVec 32}
    {b : Fe12} {tW0 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 0x60090c66#32)
    (hTAl : pT.toNat % 4 = 0) (hTWrap : pT.toNat + 52 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hS0 : st0.data.regs.get .s0 = pB)
    (hS1 : st0.data.regs.get .s1 = 12#32)
    (hA2 : st0.data.regs.get .a2 = 0#32)
    (hA3 : st0.data.regs.get .a3 = pT)
    (hA5 : st0.data.regs.get .a5 = ai)
    (hT2 : st0.data.regs.get .t2 = 0#32)
    (hMem : st0.data.dmem =⋆ (P384Region.word pT 13 tW0).asSep ⋆ (fe12Sep pB b ⋆ frame)) :
    ∃ n st1 tW1 cOut, P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x60090c90#32 ∧
      st1.data.regs.get .a2 = cOut ∧
      st1.data.regs.get .t2 = 0#32 ∧
      montKeepOfRf st1.data.regs = montKeepOfRf st0.data.regs ∧
      tW1 12 = tW0 12 ∧
      limbsVal tW1 12 + cOut.toNat * R384 = limbsVal tW0 12 + ai.toNat * fe12Val b ∧
      st1.data.dmem =⋆ (P384Region.word pT 13 tW1).asSep ⋆ (fe12Sep pB b ⋆ frame) := by
  let k0 := montKeepOfRf st0.data.regs
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 12 ∧
    st.pc = p384Pc64 (if rem = 0 then 0x60090c90#32 else 0x60090c66#32) ∧
    st.data.regs.get .s0 = pB + BitVec.ofNat 32 (4 * (12 - rem)) ∧
    st.data.regs.get .s1 = BitVec.ofNat 32 rem ∧
    st.data.regs.get .a3 = pT + BitVec.ofNat 32 (4 * (12 - rem)) ∧
    st.data.regs.get .a5 = ai ∧
    st.data.regs.get .t2 = 0#32 ∧
    montKeepOfRf st.data.regs = k0 ∧
    ∃ tW : Nat → BitVec 32,
      (∀ j, 12 - rem ≤ j → tW j = tW0 j) ∧
      limbsVal tW (12 - rem) + (st.data.regs.get .a2).toNat * 2 ^ (32 * (12 - rem)) =
        limbsVal tW0 (12 - rem) + ai.toNat * limbsVal (fe12Words b) (12 - rem) ∧
      st.data.dmem =⋆ (P384Region.word pT 13 tW).asSep ⋆ (fe12Sep pB b ⋆ frame)
  have hInit : I 12 st0 :=
    ⟨Nat.le_refl 12, hPc, by simp [hS0], hS1, by simp [hA3], hA5, hT2, rfl,
      tW0, fun _ _ => rfl, by simp [hA2, limbsVal], hMem⟩
  have hStep : ∀ k st, I (k + 1) st → ∃ n st', P384SafeSteps n st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hS0K, hS1K, hA3K, hA5K, hT2K, hKeepK, tW, hHiK, hValK, hMemK⟩
    have hPcK' : st.pc = p384Pc64 0x60090c66#32 := by simpa using hPcK
    let idx := 12 - (k + 1)
    let cIn := st.data.regs.get .a2
    let bj := fe12Words b idx
    let tj := tW idx
    let offI : BitVec 32 := BitVec.ofNat 32 (4 * idx)
    let mK : P384Mem := { P384Mem.empty with r0 := .word pT 13 tW, r1 := .word pB 12 (fe12Words b) }
    let crK := ((((((CryptoRegsV2.ofRegFile st.data.regs).set .a3 (.ptr 0 pT offI)).set
      .s0 (.ptr 1 pB offI)).set .s1 (.val (BitVec.ofNat 32 (k + 1)))).set .a5 (.val ai)).set
      .t2 (.val 0#32)).set .a2 (.val cIn)
    have hMK : (⟨0x60090c66#32, crK, mK⟩ : P384SymState).Matches frame st :=
      ⟨hPcK',
        p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs)
          .a3 (.ptr 0 pT offI) rfl hA3K) .s0 (.ptr 1 pB offI) rfl hS0K)
          .s1 (.val (BitVec.ofNat 32 (k + 1))) trivial hS1K) .a5 (.val ai) trivial hA5K)
          .t2 (.val 0#32) trivial hT2K) .a2 (.val cIn) trivial rfl,
        p384Mem2_matches ⟨hTAl, hTWrap⟩ ⟨hBAl, hBWrap⟩ hMemK⟩
    have hOffMod : (4 * idx) % 4294967296 = 4 * idx := Nat.mod_eq_of_lt (by omega)
    have hOffAl : (4 * idx) % 4 = 0 := by omega
    have hOffBnd12 : 4 * idx + 4 ≤ 48 := by omega
    have hOffBnd13 : 4 * idx + 4 ≤ 52 := by omega
    have hOffDiv : (4 * idx) / 4 = idx := by omega
    have hLw1 : p384SymStep ⟨0x60090c66#32, crK, mK⟩ =
        some ⟨0x60090c68#32, crK.set .a0 (.val bj), mK⟩ := by
      rw [p384SymStep_at 0x60090c66#32 2 (.LW .a0 ⟨.s0, .int64 0⟩)]
      simp [crK, mK, offI, bj, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd12, hOffDiv]
    obtain ⟨stL1, hPL1, hML1⟩ := p384SymStep_sound hMK hLw1
    have hLw2 : p384SymStep ⟨0x60090c68#32, crK.set .a0 (.val bj), mK⟩ =
        some ⟨0x60090c6a#32, (crK.set .a0 (.val bj)).set .a1 (.val tj), mK⟩ := by
      rw [p384SymStep_at 0x60090c68#32 2 (.LW .a1 ⟨.a3, .int64 0⟩)]
      simp [crK, mK, offI, tj, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd13, hOffDiv]
    obtain ⟨stL2, hPL2, hML2⟩ := p384SymStep_sound hML1 hLw2
    let hi := rvMulhu bj ai
    let lo := bj * ai
    let t1 := tj + cIn
    let c1 : BitVec 32 := if t1.ult cIn then 1#32 else 0#32
    let s := lo + t1
    let c2 : BitVec 32 := if s.ult t1 then 1#32 else 0#32
    let cMid := c1 + 0#32 + hi
    let cOut := cMid + c2
    obtain ⟨csA, stA, hPA, hMA, hOutA⟩ := p384Trace_checkpoint chk_inner1_alu hML2
      (fun cs => (cs.pc, cs.mem, cs.regs.get .a3, cs.regs.get .s0, cs.regs.get .s1,
        cs.regs.get .a0, cs.regs.get .a1, cs.regs.get .a2, cs.regs.get .a5,
        montKeepOfSym cs.regs))
      (0x60090c84#32, mK, .ptr 0 pT offI, .ptr 1 pB (offI + 4#32), .val (BitVec.ofNat 32 (k + 1)),
        .val s, .val c2, .val cMid, .val ai, montKeepOfRf st.data.regs) rfl
    have hA3A : csA.regs.get .a3 = .ptr 0 pT offI := congrArg (fun z => z.2.2.1) hOutA
    have hS0A : csA.regs.get .s0 = .ptr 1 pB (offI + 4#32) := congrArg (fun z => z.2.2.2.1) hOutA
    have hS1A : csA.regs.get .s1 = .val (BitVec.ofNat 32 (k + 1)) :=
      congrArg (fun z => z.2.2.2.2.1) hOutA
    have hA0A : csA.regs.get .a0 = .val s := congrArg (fun z => z.2.2.2.2.2.1) hOutA
    have hA1A : csA.regs.get .a1 = .val c2 := congrArg (fun z => z.2.2.2.2.2.2.1) hOutA
    have hA2A : csA.regs.get .a2 = .val cMid := congrArg (fun z => z.2.2.2.2.2.2.2.1) hOutA
    have hA5A : csA.regs.get .a5 = .val ai := congrArg (fun z => z.2.2.2.2.2.2.2.2.1) hOutA
    have hKeepA : montKeepOfSym csA.regs = montKeepOfRf st.data.regs :=
      congrArg (fun z => z.2.2.2.2.2.2.2.2.2) hOutA
    let tW' : Nat → BitVec 32 := fun j => if j == idx then s else tW j
    let mK' : P384Mem := { mK with r0 := .word pT 13 tW' }
    have hSw : p384SymStep csA = some ⟨0x60090c86#32, csA.regs, mK'⟩ := by
      rcases csA with ⟨pcA, regsA, memA⟩
      have h1 : pcA = 0x60090c84#32 := congrArg Prod.fst hOutA
      have h2 : memA = mK := congrArg (fun z => z.2.1) hOutA
      subst h1; subst h2
      rw [p384SymStep_at 0x60090c84#32 2 (.SW .a0 ⟨.a3, .int64 0⟩)]
      simp [hA3A, hA0A, mK, mK', offI, tW', p384SymOp, p384SymAlu, p384SymMem,
        P384Mem.get, P384Mem.set, RVal.eval, hOffMod, hOffAl, hOffBnd13, hOffDiv]
    obtain ⟨stW, hPW, hMW⟩ := p384SymStep_sound hMA hSw
    have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
      bv32_ofNat_sub_one (by omega)
    let crT1 := csA.regs.set .a3 (.ptr 0 pT (offI + 4#32))
    let crT2 := crT1.set .a2 (.val cOut)
    let crT3 := crT2.set .s1 (.val (BitVec.ofNat 32 k))
    let crT4 := crT3.set .t2 (.val 0#32)
    have hT1 : p384SymStep ⟨0x60090c86#32, csA.regs, mK'⟩ = some ⟨0x60090c88#32, crT1, mK'⟩ := by
      rw [p384SymStep_at 0x60090c86#32 2 (.ADDI .a3 .a3 (.int64 4))]
      simp [p384SymOp, p384SymAlu, hA3A, crT1]
    obtain ⟨stT1, hPT1, hMT1⟩ := p384SymStep_sound hMW hT1
    have hT2s : p384SymStep ⟨0x60090c88#32, crT1, mK'⟩ = some ⟨0x60090c8a#32, crT2, mK'⟩ := by
      rw [p384SymStep_at 0x60090c88#32 2 (.ADD .a2 .a2 .a1)]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hA2A, hA1A, crT1, crT2, cOut]
    obtain ⟨stT2, hPT2, hMT2⟩ := p384SymStep_sound hMT1 hT2s
    have hT3 : p384SymStep ⟨0x60090c8a#32, crT2, mK'⟩ = some ⟨0x60090c8c#32, crT3, mK'⟩ := by
      rw [p384SymStep_at 0x60090c8a#32 2 (.ADDI .s1 .s1 (.int64 (-1)))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hS1A, hSub1, crT1, crT2, crT3]
    obtain ⟨stT3, hPT3, hMT3⟩ := p384SymStep_sound hMT2 hT3
    have hT4 : p384SymStep ⟨0x60090c8c#32, crT3, mK'⟩ = some ⟨0x60090c8e#32, crT4, mK'⟩ := by
      rw [p384SymStep_at 0x60090c8c#32 2 (.ADDI .t2 .x0 (.int64 0))]
      have hX0 : crT3.get .x0 = .val 0#32 := rfl
      simp [p384SymOp, p384SymAlu, hX0, crT4]
    obtain ⟨stE, hPT4, hME⟩ := p384SymStep_sound hMT3 hT4
    have hS1E : stE.data.regs.get .s1 = BitVec.ofNat 32 k := by
      simpa [crT4, crT3, CryptoRegsV2.get_set, RVal.eval] using (hME.2.1 .s1).1
    have hBrE := p384Step_bne_at 0x60090c8e#32 2 .s1 .x0 (-40) hME.1
    rw [hS1E, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega)] at hBrE
    have hNextPc : (if (k != 0) = true then 0x60090c8e#32 + (-40 : Int64).toBitVec.setWidth 32
        else 0x60090c8e#32 + BitVec.ofNat 32 2) =
        (if k = 0 then 0x60090c90#32 else 0x60090c66#32) := by
      by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hNextPc] at hBrE
    have hIdx1 : 12 - k = idx + 1 := by omega
    have hAdd4 : offI + 4#32 = BitVec.ofNat 32 (4 * (idx + 1)) := bv32_ofNat_add_four
    have hA2E : stE.data.regs.get .a2 = cOut := by
      simpa [crT4, crT3, crT2, CryptoRegsV2.get_set, RVal.eval] using (hME.2.1 .a2).1
    have hKeepE : montKeepOfRf stE.data.regs = k0 := by
      rw [montKeepOfRf_eq_of_agree hME.2.1, ← hKeepK, ← hKeepA]
      have hOth : ∀ r : Reg, r ≠ .a3 → r ≠ .a2 → r ≠ .s1 → r ≠ .t2 →
          (crT4.get r).eval = (csA.regs.get r).eval := fun r h1 h2 h3 h4 => by
        simp [crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2, Ne.symm h3,
          Ne.symm h4]
      unfold montKeepOfSym
      rw [hOth .ra (by decide) (by decide) (by decide) (by decide),
          hOth .t0 (by decide) (by decide) (by decide) (by decide),
          hOth .t1 (by decide) (by decide) (by decide) (by decide),
          hOth .a6 (by decide) (by decide) (by decide) (by decide),
          hOth .a7 (by decide) (by decide) (by decide) (by decide),
          hOth .sp (by decide) (by decide) (by decide) (by decide),
          hOth .gp (by decide) (by decide) (by decide) (by decide),
          hOth .tp (by decide) (by decide) (by decide) (by decide),
          hOth .s2 (by decide) (by decide) (by decide) (by decide),
          hOth .s3 (by decide) (by decide) (by decide) (by decide),
          hOth .s4 (by decide) (by decide) (by decide) (by decide),
          hOth .s5 (by decide) (by decide) (by decide) (by decide),
          hOth .s6 (by decide) (by decide) (by decide) (by decide),
          hOth .s7 (by decide) (by decide) (by decide) (by decide),
          hOth .s8 (by decide) (by decide) (by decide) (by decide),
          hOth .s9 (by decide) (by decide) (by decide) (by decide),
          hOth .s10 (by decide) (by decide) (by decide) (by decide),
          hOth .s11 (by decide) (by decide) (by decide) (by decide)]
    refine ⟨_, _, (((((((hPL1.trans hPL2).trans hPA).trans hPW).trans hPT1).trans hPT2).trans
      hPT3).trans hPT4).trans hBrE, by omega, rfl, ?_, hS1E, ?_, ?_, ?_, hKeepE, tW', ?_, ?_,
      p384Mem2_unmatch hME.2.2⟩
    · simpa [crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, hS0A, RVal.eval, hAdd4, hIdx1] using
        (hME.2.1 .s0).1
    · simpa [crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, RVal.eval, hAdd4, hIdx1] using
        (hME.2.1 .a3).1
    · simpa [crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, hA5A, RVal.eval] using (hME.2.1 .a5).1
    · simpa [crT4, CryptoRegsV2.get_set, RVal.eval] using (hME.2.1 .t2).1
    · intro j hj
      have hjNe : j ≠ idx := by omega
      simp only [tW', beq_false_of_ne hjNe]
      exact hHiK j (by omega)
    · rw [hIdx1, hA2E]
      have hStepArith := bv32_mul_add_step1 bj ai tj cIn
      have hPrevEq : limbsVal tW' idx = limbsVal tW idx :=
        limbsVal_congr (fun j hj => by simp [tW', Nat.ne_of_lt hj])
      have hCurEq : tW' idx = s := by simp [tW']
      have hTj0 : tj = tW0 idx := hHiK idx (Nat.le_refl _)
      simp only [limbsVal, hPrevEq, hCurEq]
      have hPow : 2 ^ (32 * (idx + 1)) = 2 ^ 32 * 2 ^ (32 * idx) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hPow, ← Nat.mul_assoc, Nat.mul_add]
      have hM : s.toNat * 2 ^ (32 * idx) + (cOut.toNat * 2 ^ 32) * 2 ^ (32 * idx) =
          (tW0 idx).toNat * 2 ^ (32 * idx) + (ai.toNat * (fe12Words b idx).toNat) * 2 ^ (32 * idx) +
          cIn.toNat * 2 ^ (32 * idx) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm ai.toNat, ← hTj0]
        exact congrArg (· * 2 ^ (32 * idx)) hStepArith
      have hValK' : limbsVal tW idx + cIn.toNat * 2 ^ (32 * idx) =
          limbsVal tW0 idx + ai.toNat * limbsVal (fe12Words b) idx := hValK
      have hAssoc : ai.toNat * ((fe12Words b idx).toNat * 2 ^ (32 * idx)) =
          (ai.toNat * (fe12Words b idx).toNat) * 2 ^ (32 * idx) := by rw [Nat.mul_assoc]
      omega
  obtain ⟨nLoop, st1, hLoop, ⟨_, hPc1, _, _, _, _, hT21, hKeep1, tW1, hHi1, hVal1, hMem1⟩⟩ :=
    p384Loop_ind I hStep 12 st0 hInit
  simp only [↓reduceIte, Nat.sub_zero] at hPc1 hHi1 hVal1
  exact ⟨nLoop, st1, tW1, st1.data.regs.get .a2, hLoop, hPc1, rfl, hT21, hKeep1,
    hHi1 12 (Nat.le_refl 12), hVal1, hMem1⟩

/-! ## 4. Inner Loop 2 (`0x6009_0cba..0x6009_0ce0`): Shift-Reduce `t[0..10]` by `u * m[1..11]` -/

private noncomputable abbrev trInner2Alu : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090cc2#32, 4, .MULHU .a0 .a0 .a5),
    (0x60090cc6#32, 2, .ADDI .s0 .s0 (.int64 4)),
    (0x60090cc8#32, 2, .ADD .a4 .a4 .a3),
    (0x60090cca#32, 4, .SLTU .a3 .a4 .a3),
    (0x60090cce#32, 2, .ADD .a1 .a1 .a4),
    (0x60090cd0#32, 2, .ADD .a0 .a0 .a3),
    (0x60090cd2#32, 4, .SLTU .a3 .a1 .a4) ]

private theorem chk_inner2_alu : p384CheckTrace trInner2Alu := by decide +kernel

theorem mont_mul_inner2_spec {st0 : MachineState 32} {pT pM : BitVec 32} {u c0 t2v : BitVec 32}
    {m : Fe12} {tW0 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 0x60090cba#32)
    (hTAl : pT.toNat % 4 = 0) (hTWrap : pT.toNat + 52 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hS0 : st0.data.regs.get .s0 = pM + 4#32)
    (hS1 : st0.data.regs.get .s1 = pT + 4#32)
    (hA2 : st0.data.regs.get .a2 = 11#32)
    (hA3 : st0.data.regs.get .a3 = c0)
    (hA5 : st0.data.regs.get .a5 = u)
    (hT2 : st0.data.regs.get .t2 = t2v)
    (hMem : st0.data.dmem =⋆ (P384Region.word pT 13 tW0).asSep ⋆ (fe12Sep pM m ⋆ frame)) :
    ∃ n st1 tW1 cOut, P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x60090ce2#32 ∧
      st1.data.regs.get .a3 = cOut ∧
      st1.data.regs.get .t2 = t2v ∧
      montKeepOfRf st1.data.regs = montKeepOfRf st0.data.regs ∧
      tW1 12 = tW0 12 ∧
      limbsVal tW1 11 * 2 ^ 32 + cOut.toNat * R384 + (tW0 0).toNat +
        u.toNat * (fe12Words m 0).toNat =
        limbsVal tW0 12 + u.toNat * fe12Val m + c0.toNat * 2 ^ 32 ∧
      st1.data.dmem =⋆ (P384Region.word pT 13 tW1).asSep ⋆ (fe12Sep pM m ⋆ frame) := by
  let k0 := montKeepOfRf st0.data.regs
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 11 ∧
    st.pc = p384Pc64 (if rem = 0 then 0x60090ce2#32 else 0x60090cba#32) ∧
    st.data.regs.get .s0 = pM + BitVec.ofNat 32 (4 * (12 - rem)) ∧
    st.data.regs.get .s1 = pT + BitVec.ofNat 32 (4 * (12 - rem)) ∧
    st.data.regs.get .a2 = BitVec.ofNat 32 rem ∧
    st.data.regs.get .a5 = u ∧
    st.data.regs.get .t2 = t2v ∧
    montKeepOfRf st.data.regs = k0 ∧
    ∃ tW : Nat → BitVec 32,
      (∀ j, 12 - rem ≤ j → tW j = tW0 j) ∧
      limbsVal tW (11 - rem) * 2 ^ 32 +
          (st.data.regs.get .a3).toNat * 2 ^ (32 * (12 - rem)) +
          (tW0 0).toNat + u.toNat * (fe12Words m 0).toNat =
        limbsVal tW0 (12 - rem) + u.toNat * limbsVal (fe12Words m) (12 - rem) +
          c0.toNat * 2 ^ 32 ∧
      st.data.dmem =⋆ (P384Region.word pT 13 tW).asSep ⋆ (fe12Sep pM m ⋆ frame)
  have hInit : I 11 st0 := by
    refine ⟨Nat.le_refl 11, hPc, hS0, hS1, hA2, hA5, hT2, rfl, tW0, fun _ _ => rfl, ?_, hMem⟩
    simp [hA3, limbsVal]; omega
  have hStep : ∀ k st, I (k + 1) st → ∃ n st', P384SafeSteps n st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hS0K, hS1K, hA2K, hA5K, hT2K, hKeepK, tW, hHiK, hValK, hMemK⟩
    have hPcK' : st.pc = p384Pc64 0x60090cba#32 := by simpa using hPcK
    let idx := 11 - (k + 1)
    let j := idx + 1
    have hjEq : 12 - (k + 1) = j := by omega
    let cIn := st.data.regs.get .a3
    let mj := fe12Words m j
    let tj := tW j
    let offJ : BitVec 32 := BitVec.ofNat 32 (4 * j)
    let mK : P384Mem := { P384Mem.empty with r0 := .word pT 13 tW, r1 := .word pM 12 (fe12Words m) }
    let crK := (((((CryptoRegsV2.ofRegFile st.data.regs).set .s1 (.ptr 0 pT offJ)).set
      .s0 (.ptr 1 pM offJ)).set .a2 (.val (BitVec.ofNat 32 (k + 1)))).set .a5 (.val u)).set
      .a3 (.val cIn)
    have hS1J : st.data.regs.get .s1 = pT + offJ := by dsimp only [offJ]; rw [← hjEq]; exact hS1K
    have hS0J : st.data.regs.get .s0 = pM + offJ := by dsimp only [offJ]; rw [← hjEq]; exact hS0K
    have hMK : (⟨0x60090cba#32, crK, mK⟩ : P384SymState).Matches frame st :=
      ⟨hPcK',
        p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs)
          .s1 (.ptr 0 pT offJ) rfl hS1J) .s0 (.ptr 1 pM offJ) rfl hS0J)
          .a2 (.val (BitVec.ofNat 32 (k + 1))) trivial hA2K)
          .a5 (.val u) trivial hA5K) .a3 (.val cIn) trivial rfl,
        p384Mem2_matches ⟨hTAl, hTWrap⟩ ⟨hMAl, hMWrap⟩ hMemK⟩
    have hOffMod : (4 * j) % 4294967296 = 4 * j := Nat.mod_eq_of_lt (by omega)
    have hOffAl : (4 * j) % 4 = 0 := by omega
    have hOffBnd12 : 4 * j + 4 ≤ 48 := by omega
    have hOffBnd13 : 4 * j + 4 ≤ 52 := by omega
    have hOffDiv : (4 * j) / 4 = j := by omega
    have hLw1 : p384SymStep ⟨0x60090cba#32, crK, mK⟩ =
        some ⟨0x60090cbc#32, crK.set .a0 (.val mj), mK⟩ := by
      rw [p384SymStep_at 0x60090cba#32 2 (.LW .a0 ⟨.s0, .int64 0⟩)]
      simp [crK, mK, offJ, mj, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd12, hOffDiv]
    obtain ⟨stL1, hPL1, hML1⟩ := p384SymStep_sound hMK hLw1
    have hMul : p384SymStep ⟨0x60090cbc#32, crK.set .a0 (.val mj), mK⟩ =
        some ⟨0x60090cc0#32, (crK.set .a0 (.val mj)).set .a1 (.val (mj * u)), mK⟩ := by
      rw [p384SymStep_at 0x60090cbc#32 4 (.MUL .a1 .a0 .a5)]
      simp [crK, mK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, RVal.eval]
    obtain ⟨stL2, hPL2, hML2⟩ := p384SymStep_sound hML1 hMul
    have hLw2 : p384SymStep ⟨0x60090cc0#32, (crK.set .a0 (.val mj)).set .a1 (.val (mj * u)), mK⟩ =
        some ⟨0x60090cc2#32,
          ((crK.set .a0 (.val mj)).set .a1 (.val (mj * u))).set .a4 (.val tj), mK⟩ := by
      rw [p384SymStep_at 0x60090cc0#32 2 (.LW .a4 ⟨.s1, .int64 0⟩)]
      simp [crK, mK, offJ, tj, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd13, hOffDiv]
    obtain ⟨stL3, hPL3, hML3⟩ := p384SymStep_sound hML2 hLw2
    let hi := rvMulhu mj u
    let lo := mj * u
    let t1 := tj + cIn
    let c1 : BitVec 32 := if t1.ult cIn then 1#32 else 0#32
    let s := lo + t1
    let c2 : BitVec 32 := if s.ult t1 then 1#32 else 0#32
    let hi1 := hi + c1
    let cOut := c2 + hi1
    obtain ⟨csA, stA, hPA, hMA, hOutA⟩ := p384Trace_checkpoint chk_inner2_alu hML3
      (fun cs => (cs.pc, cs.mem, cs.regs.get .s1, cs.regs.get .s0, cs.regs.get .a2,
        cs.regs.get .a1, cs.regs.get .a0, cs.regs.get .a3, cs.regs.get .a5,
        (cs.regs.get .t2).eval, montKeepOfSym cs.regs))
      (0x60090cd6#32, mK, .ptr 0 pT offJ, .ptr 1 pM (offJ + 4#32), .val (BitVec.ofNat 32 (k + 1)),
        .val s, .val hi1, .val c2, .val u, st.data.regs.X7, montKeepOfRf st.data.regs) rfl
    have hS1A : csA.regs.get .s1 = .ptr 0 pT offJ := congrArg (fun z => z.2.2.1) hOutA
    have hS0A : csA.regs.get .s0 = .ptr 1 pM (offJ + 4#32) := congrArg (fun z => z.2.2.2.1) hOutA
    have hA2A : csA.regs.get .a2 = .val (BitVec.ofNat 32 (k + 1)) :=
      congrArg (fun z => z.2.2.2.2.1) hOutA
    have hA1A : csA.regs.get .a1 = .val s := congrArg (fun z => z.2.2.2.2.2.1) hOutA
    have hA0A : csA.regs.get .a0 = .val hi1 := congrArg (fun z => z.2.2.2.2.2.2.1) hOutA
    have hA3A : csA.regs.get .a3 = .val c2 := congrArg (fun z => z.2.2.2.2.2.2.2.1) hOutA
    have hA5A : csA.regs.get .a5 = .val u := congrArg (fun z => z.2.2.2.2.2.2.2.2.1) hOutA
    have hT2A : (csA.regs.get .t2).eval = t2v :=
      (congrArg (fun z => z.2.2.2.2.2.2.2.2.2.1) hOutA).trans hT2K
    have hKeepA : montKeepOfSym csA.regs = montKeepOfRf st.data.regs :=
      congrArg (fun z => z.2.2.2.2.2.2.2.2.2.2) hOutA
    let tW' : Nat → BitVec 32 := fun i => if i == idx then s else tW i
    let mK' : P384Mem := { mK with r0 := .word pT 13 tW' }
    have hSub4 : offJ + 4294967292#32 = BitVec.ofNat 32 (4 * idx) :=
      bv32_ofNat_sub_four (by omega)
    have hIdxMod : (4 * idx) % 4294967296 = 4 * idx := Nat.mod_eq_of_lt (by omega)
    have hIdxAl : (4 * idx) % 4 = 0 := by omega
    have hIdxBnd : 4 * idx + 4 ≤ 52 := by omega
    have hIdxDiv : (4 * idx) / 4 = idx := by omega
    have hSw : p384SymStep csA = some ⟨0x60090cda#32, csA.regs, mK'⟩ := by
      rcases csA with ⟨pcA, regsA, memA⟩
      have h1 : pcA = 0x60090cd6#32 := congrArg Prod.fst hOutA
      have h2 : memA = mK := congrArg (fun z => z.2.1) hOutA
      subst h1; subst h2
      rw [p384SymStep_at 0x60090cd6#32 4 (.SW .a1 ⟨.s1, .int64 (-4)⟩)]
      simp [hS1A, hA1A, mK, mK', tW', p384SymOp, p384SymAlu, p384SymMem,
        P384Mem.get, P384Mem.set, RVal.eval, hSub4, hIdxMod, hIdxAl, hIdxBnd, hIdxDiv]
    obtain ⟨stW, hPW, hMW⟩ := p384SymStep_sound hMA hSw
    have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
      bv32_ofNat_sub_one (by omega)
    let crT1 := csA.regs.set .a3 (.val cOut)
    let crT2 := crT1.set .s1 (.ptr 0 pT (offJ + 4#32))
    let crT3 := crT2.set .a2 (.val (BitVec.ofNat 32 k))
    have hT1 : p384SymStep ⟨0x60090cda#32, csA.regs, mK'⟩ = some ⟨0x60090cdc#32, crT1, mK'⟩ := by
      rw [p384SymStep_at 0x60090cda#32 2 (.ADD .a3 .a3 .a0)]
      simp [p384SymOp, p384SymAlu, hA3A, hA0A, crT1, cOut]
    obtain ⟨stT1, hPT1, hMT1⟩ := p384SymStep_sound hMW hT1
    have hT2s : p384SymStep ⟨0x60090cdc#32, crT1, mK'⟩ = some ⟨0x60090cde#32, crT2, mK'⟩ := by
      rw [p384SymStep_at 0x60090cdc#32 2 (.ADDI .s1 .s1 (.int64 4))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hS1A, crT1, crT2]
    obtain ⟨stT2, hPT2, hMT2⟩ := p384SymStep_sound hMT1 hT2s
    have hT3 : p384SymStep ⟨0x60090cde#32, crT2, mK'⟩ = some ⟨0x60090ce0#32, crT3, mK'⟩ := by
      rw [p384SymStep_at 0x60090cde#32 2 (.ADDI .a2 .a2 (.int64 (-1)))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hA2A, hSub1, crT1, crT2, crT3]
    obtain ⟨stE, hPT3, hME⟩ := p384SymStep_sound hMT2 hT3
    have hA2E : stE.data.regs.get .a2 = BitVec.ofNat 32 k := by
      simpa [crT3, CryptoRegsV2.get_set, RVal.eval] using (hME.2.1 .a2).1
    have hA3E : stE.data.regs.get .a3 = cOut := by
      simpa [crT3, crT2, crT1, CryptoRegsV2.get_set, RVal.eval] using (hME.2.1 .a3).1
    have hBrE := p384Step_bne_at 0x60090ce0#32 2 .a2 .x0 (-38) hME.1
    rw [hA2E, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega)] at hBrE
    have hNextPc : (if (k != 0) = true then 0x60090ce0#32 + (-38 : Int64).toBitVec.setWidth 32
        else 0x60090ce0#32 + BitVec.ofNat 32 2) =
        (if k = 0 then 0x60090ce2#32 else 0x60090cba#32) := by
      by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hNextPc] at hBrE
    have hJ1 : 12 - k = j + 1 := by omega
    have hIdx1 : 11 - k = idx + 1 := by omega
    have hAdd4 : offJ + 4#32 = BitVec.ofNat 32 (4 * (j + 1)) := bv32_ofNat_add_four
    have hKeepE : montKeepOfRf stE.data.regs = k0 := by
      rw [montKeepOfRf_eq_of_agree hME.2.1, ← hKeepK, ← hKeepA]
      have hOth : ∀ r : Reg, r ≠ .a3 → r ≠ .s1 → r ≠ .a2 →
          (crT3.get r).eval = (csA.regs.get r).eval := fun r h1 h2 h3 => by
        simp [crT3, crT2, crT1, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      unfold montKeepOfSym
      rw [hOth .ra (by decide) (by decide) (by decide),
          hOth .t0 (by decide) (by decide) (by decide),
          hOth .t1 (by decide) (by decide) (by decide),
          hOth .a6 (by decide) (by decide) (by decide),
          hOth .a7 (by decide) (by decide) (by decide),
          hOth .sp (by decide) (by decide) (by decide),
          hOth .gp (by decide) (by decide) (by decide),
          hOth .tp (by decide) (by decide) (by decide),
          hOth .s2 (by decide) (by decide) (by decide),
          hOth .s3 (by decide) (by decide) (by decide),
          hOth .s4 (by decide) (by decide) (by decide),
          hOth .s5 (by decide) (by decide) (by decide),
          hOth .s6 (by decide) (by decide) (by decide),
          hOth .s7 (by decide) (by decide) (by decide),
          hOth .s8 (by decide) (by decide) (by decide),
          hOth .s9 (by decide) (by decide) (by decide),
          hOth .s10 (by decide) (by decide) (by decide),
          hOth .s11 (by decide) (by decide) (by decide)]
    refine ⟨_, _, (((((((hPL1.trans hPL2).trans hPL3).trans hPA).trans hPW).trans hPT1).trans
      hPT2).trans hPT3).trans hBrE, by omega, rfl, ?_, ?_, hA2E, ?_, ?_, hKeepE, tW', ?_, ?_,
      p384Mem2_unmatch hME.2.2⟩
    · simpa [crT3, crT2, crT1, CryptoRegsV2.get_set, hS0A, RVal.eval, hAdd4, hJ1] using
        (hME.2.1 .s0).1
    · simpa [crT3, crT2, crT1, CryptoRegsV2.get_set, RVal.eval, hAdd4, hJ1] using (hME.2.1 .s1).1
    · simpa [crT3, crT2, crT1, CryptoRegsV2.get_set, hA5A, RVal.eval] using (hME.2.1 .a5).1
    · simpa [crT3, crT2, crT1, CryptoRegsV2.get_set, hT2A] using (hME.2.1 .t2).1
    · intro i hi
      have hiNe : i ≠ idx := by omega
      simp only [tW', beq_false_of_ne hiNe]
      exact hHiK i (by omega)
    · rw [hIdx1, hJ1, hA3E]
      have hStepArith := bv32_mul_add_step2 mj u tj cIn
      have hPrevEq : limbsVal tW' idx = limbsVal tW idx :=
        limbsVal_congr (fun i hi => by simp [tW', Nat.ne_of_lt hi])
      have hCurEq : tW' idx = s := by simp [tW']
      have hTj0 : tj = tW0 j := hHiK j (by omega)
      simp only [limbsVal, hPrevEq, hCurEq, Nat.add_mul]
      have hPow1 : 2 ^ (32 * idx) * 2 ^ 32 = 2 ^ (32 * j) := by
        rw [← Nat.pow_add, show 32 * idx + 32 = 32 * j by omega]
      have hPow2 : 2 ^ (32 * (j + 1)) = 2 ^ 32 * 2 ^ (32 * j) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [Nat.mul_assoc s.toNat, hPow1, hPow2, ← Nat.mul_assoc cOut.toNat, Nat.mul_add u.toNat]
      have hM : s.toNat * 2 ^ (32 * j) + (cOut.toNat * 2 ^ 32) * 2 ^ (32 * j) =
          (tW0 j).toNat * 2 ^ (32 * j) + (u.toNat * (fe12Words m j).toNat) * 2 ^ (32 * j) +
          cIn.toNat * 2 ^ (32 * j) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm u.toNat, ← hTj0]
        exact congrArg (· * 2 ^ (32 * j)) hStepArith
      have hValK' : limbsVal tW idx * 2 ^ 32 + cIn.toNat * 2 ^ (32 * j) +
          (tW0 0).toNat + u.toNat * (fe12Words m 0).toNat =
          limbsVal tW0 j + u.toNat * limbsVal (fe12Words m) j + c0.toNat * 2 ^ 32 := by
        simpa [hjEq, show 11 - (k + 1) = idx by omega] using hValK
      have hAssoc : u.toNat * ((fe12Words m j).toNat * 2 ^ (32 * j)) =
          (u.toNat * (fe12Words m j).toNat) * 2 ^ (32 * j) := by rw [Nat.mul_assoc]
      rw [hAssoc]
      have hLin2 : ∀ (A B C D E F G H I J K : Nat),
          B + C = F + H + I → A + I + D + E = G + J + K →
          A + B + C + D + E = G + F + (J + H) + K := fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 => by omega
      exact hLin2 _ _ _ _ _ _ _ _ _ _ _ hM hValK'
  obtain ⟨nLoop, st1, hLoop, ⟨_, hPc1, _, _, _, _, hT21, hKeep1, tW1, hHi1, hVal1, hMem1⟩⟩ :=
    p384Loop_ind I hStep 11 st0 hInit
  simp only [↓reduceIte, Nat.sub_zero] at hPc1 hHi1 hVal1
  exact ⟨nLoop, st1, tW1, st1.data.regs.get .a3, hLoop, hPc1, rfl, hT21, hKeep1,
    hHi1 12 (Nat.le_refl 12), hVal1, hMem1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
