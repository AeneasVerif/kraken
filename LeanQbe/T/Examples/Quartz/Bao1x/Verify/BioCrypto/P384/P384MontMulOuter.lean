/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MontMulInner
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC CIOS Outer-Loop Lifting for `mont_mul` (`P384MontMulOuter`)

Lifts the full 12-iteration CIOS outer loop (`0x6009_0c4e..0x6009_0cf6`) of `mont_mul` directly
over `P384SafeSteps` and connects the resulting 13-limb accumulator `t[0..12]` identically to
`P384Math.ciosLoop (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat 12`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Exact Arithmetic Bridge From 1 Outer Iteration to `ciosOuterStep` -/

private theorem cios_outer_step_eq {tPre ai bVal mVal m0inv u tEnd : Nat}
    (hmInv : (mVal * m0inv + 1) % 2 ^ 32 = 0)
    (hai : ai < 2 ^ 32) (hb : bVal < mVal) (ht : tPre < 2 * mVal)
    (hu : u = ((tPre + ai * bVal) % 2 ^ 32 * m0inv) % 2 ^ 32)
    (hMul : tEnd * 2 ^ 32 = tPre + ai * bVal + u * mVal) :
    tEnd = ciosOuterStep tPre ai bVal mVal m0inv := by
  have hu' : u = ((tPre + ai * bVal) * m0inv) % 2 ^ 32 := by
    rw [hu, Nat.mod_mul_mod]
  obtain ⟨_, hEx, _⟩ := ciosOuterStep_exact hmInv hai hb ht
  rw [← hu'] at hEx
  have hEq : tEnd * 2 ^ 32 = ciosOuterStep tPre ai bVal mVal m0inv * 2 ^ 32 := by
    rw [hMul, ← hEx]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2 ^ 32) hEq

private theorem limbsVal13_eq (f : Nat → BitVec 32) :
    limbsVal f 13 = limbsVal f 12 + (f 12).toNat * R384 := rfl

private theorem limbsVal12_eq (f : Nat → BitVec 32) :
    limbsVal f 12 = limbsVal f 11 + (f 11).toNat * 2 ^ 352 := rfl

private theorem fe12Val_mod_u32 (m : Fe12) : fe12Val m % 2 ^ 32 = (fe12Words m 0).toNat := by
  have h := limbsVal_div_pow (fun j => if h : j < 12 then m ⟨j, h⟩ else 0#32) 12 0 (by decide)
  simpa [fe12Val, fe12Words] using h

private theorem limbsVal_mod_u32 (f : Nat → BitVec 32) :
    limbsVal f 12 % 2 ^ 32 = (f 0).toNat := by
  have h := limbsVal_div_pow f 12 0 (by decide)
  simpa using h

private theorem limbsVal13_div_u32 (a b : Nat) (f : Nat → BitVec 32)
    (h : limbsVal f 12 + a * R384 = b) : (f 0).toNat = b % 2 ^ 32 := by
  have hR : R384 = 2 ^ 352 * 2 ^ 32 := by decide
  rw [← h, hR, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, limbsVal_mod_u32]

/-! ## 2. Straight-Line Traces Around Both Inner Loops -/

private noncomputable abbrev trOuterHead1 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090c54#32, 2, .ADDI .a2 .x0 (.int64 0)),
    (0x60090c56#32, 2, .ADDI .t2 .x0 (.int64 0)),
    (0x60090c58#32, 4, .ADD .a3 .s6 .t1) ]

private noncomputable abbrev trOuterHead2 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090c5e#32, 2, .ADDI .a3 .sp (.int64 8)),
    (0x60090c60#32, 2, .ADDI .s1 .x0 (.int64 12)),
    (0x60090c62#32, 2, .ADD .s0 .x0 .s5) ]

private noncomputable abbrev trOuterMid : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090c90#32, 2, .LW .a3 ⟨.sp, .int64 8⟩),
    (0x60090c92#32, 2, .LW .s1 ⟨.sp, .int64 56⟩),
    (0x60090c94#32, 4, .MUL .a5 .a3 .s4),
    (0x60090c98#32, 4, .MUL .s0 .a5 .t0),
    (0x60090c9c#32, 4, .MULHU .a1 .a5 .t0),
    (0x60090ca0#32, 2, .ADD .s1 .s1 .a2),
    (0x60090ca2#32, 4, .SLTU .a0 .s1 .a2),
    (0x60090ca6#32, 2, .SW .s1 ⟨.sp, .int64 56⟩),
    (0x60090ca8#32, 2, .ADD .a3 .a3 .s0),
    (0x60090caa#32, 4, .SLTU .a3 .a3 .s0),
    (0x60090cae#32, 2, .ADDI .a2 .x0 (.int64 11)),
    (0x60090cb0#32, 2, .ADD .t2 .t2 .a0),
    (0x60090cb2#32, 2, .ADD .a3 .a3 .a1),
    (0x60090cb4#32, 2, .ADD .s1 .x0 .a7),
    (0x60090cb6#32, 2, .ADD .s0 .x0 .a6) ]

private noncomputable abbrev trOuterEnd : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090ce2#32, 2, .LW .a0 ⟨.sp, .int64 56⟩),
    (0x60090ce4#32, 2, .ADD .a0 .a0 .a3),
    (0x60090ce6#32, 4, .SLTU .a1 .a0 .a3),
    (0x60090cea#32, 2, .ADDI .t1 .t1 (.int64 4)),
    (0x60090cec#32, 4, .ADD .a4 .a1 .t2),
    (0x60090cf0#32, 2, .SW .a0 ⟨.sp, .int64 52⟩),
    (0x60090cf2#32, 2, .SW .a4 ⟨.sp, .int64 56⟩) ]

private theorem chk_oHead1 : p384CheckTrace trOuterHead1 := by decide +kernel
private theorem chk_oHead2 : p384CheckTrace trOuterHead2 := by decide +kernel
private theorem chk_oMid : p384CheckTrace trOuterMid := by decide +kernel
private theorem chk_oEnd : p384CheckTrace trOuterEnd := by decide +kernel

private theorem cios_end_mul_eq
    {t11 a0n a4n c2n t2n tMid12 tMid0 u m0 mVal tPre ai bVal tMid12Lo c1n : Nat}
    (hL0 : c1n * 2 ^ 32 = tMid0 + u * m0)
    (hIn2 : t11 * 2 ^ 32 + c2n * R384 + tMid0 + u * m0 = tMid12Lo + u * mVal + c1n * 2 ^ 32)
    (hMid : tMid12Lo + tMid12 * R384 + t2n * (2 ^ 32 * R384) = tPre + ai * bVal)
    (hTop1 : a0n + (a4n - t2n) * 2 ^ 32 = tMid12 + c2n)
    (hA4Ge : t2n ≤ a4n) :
    (t11 + a0n * 2 ^ 352 + a4n * R384) * 2 ^ 32 = tPre + ai * bVal + u * mVal := by
  have hP1 : 2 ^ 352 * 2 ^ 32 = R384 := by decide
  grind

/-! ## 3. Complete 12-Iteration CIOS Outer Loop (`0x6009_0c4e → 0x6009_0cf6`) -/

private def w11Tuple (w : Nat → BitVec 32) :=
  (w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10)

private def w12Tuple (w : Nat → BitVec 32) :=
  (w11Tuple w, w 11)

private theorem w11Tuple_eq {w1 w2 : Nat → BitVec 32} (h : w11Tuple w1 = w11Tuple w2) :
    ∀ j < 11, w1 j = w2 j := by
  intro j hj
  simp only [w11Tuple, Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  match j with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | 10 => exact h10 | _ + 11 => omega

private theorem w12Tuple_eq {w1 w2 : Nat → BitVec 32} (h : w12Tuple w1 = w12Tuple w2) :
    ∀ j < 12, w1 j = w2 j := by
  intro j hj
  unfold w12Tuple at h
  by_cases h11 : j = 11
  · subst h11; exact congrArg Prod.snd h
  · exact w11Tuple_eq (congrArg Prod.fst h) j (by omega)

/-- Exact lifting of the entire 12-iteration CIOS outer loop of `mont_mul`
(`0x6009_0c4e → 0x6009_0cf6`), supporting BOTH disjoint (`pA ≠ pB`) and aliased (`pA = pB`)
inputs via `hInA` / `hInB`! -/
theorem mont_mul_outer_loop_spec {st0 : MachineState 32} {spB pA pB pM m0inv : BitVec 32}
    {a b m : Fe12} {inSep frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 0x60090c4e#32)
    (hSpBAl : spB.toNat % 4 = 0) (hSpBWrap : spB.toNat + 144 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hBLt : fe12Val b < fe12Val m)
    (hInA : ∃ rA, inSep = fe12Sep pA a ⋆ rA)
    (hInB : ∃ rB, inSep = fe12Sep pB b ⋆ rB)
    (hSp : st0.data.regs.get .sp = spB)
    (hS3 : st0.data.regs.get .s3 = pM)
    (hS4 : st0.data.regs.get .s4 = m0inv)
    (hS5 : st0.data.regs.get .s5 = pB)
    (hS6 : st0.data.regs.get .s6 = pA)
    (hT0 : st0.data.regs.get .t0 = fe12Words m 0)
    (hT1 : st0.data.regs.get .t1 = 0#32)
    (hA4 : st0.data.regs.get .a4 = 0#32)
    (hA6 : st0.data.regs.get .a6 = pM + 4#32)
    (hA7 : st0.data.regs.get .a7 = spB + 12#32)
    (hMem : st0.data.dmem =⋆ (P384Region.word (spB + 8#32) 13 (fun _ => 0#32)).asSep ⋆
      (fe12Sep pM m ⋆ (inSep ⋆ frame))) :
    ∃ n st1 tW1, P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x60090cf6#32 ∧
      st1.data.regs.get .a4 = tW1 12 ∧
      montKeepOfRf st1.data.regs = { montKeepOfRf st0.data.regs with t1 := 48#32 } ∧
      limbsVal tW1 13 = ciosLoop (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat 12 ∧
      st1.data.dmem =⋆ (P384Region.word (spB + 8#32) 13 tW1).asSep ⋆
        (fe12Sep pM m ⋆ (inSep ⋆ frame)) := by
  let pT : BitVec 32 := spB + 8#32
  have hTAl : pT.toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hTWrap : pT.toNat + 52 ≤ 2 ^ 32 := by rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSpPtr8 : pT + (-8#32 : BitVec 32) = spB := by dsimp only [pT]; rw [BitVec.add_assoc]; simp
  have hTAdd4 : pT + 4#32 = spB + 12#32 := by dsimp only [pT]; rw [BitVec.add_assoc]; rfl
  have hM0Inv : ((fe12Words m 0).toNat * m0inv.toNat + 1) % 2 ^ 32 = 0 := by
    rw [← fe12Val_mod_u32, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]; exact hMInv
  obtain ⟨rA, hEqA⟩ := hInA
  obtain ⟨rB, hEqB⟩ := hInB
  let k0 := montKeepOfRf st0.data.regs
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 12 ∧
    st.pc = p384Pc64 0x60090c4e#32 ∧
    montKeepOfRf st.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * (12 - rem)) } ∧
    ∃ tW : Nat → BitVec 32,
      st.data.regs.get .a4 = tW 12 ∧
      limbsVal tW 13 = ciosLoop (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat (12 - rem) ∧
      st.data.dmem =⋆ (P384Region.word pT 13 tW).asSep ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))
  have hInit : I 12 st0 := by
    refine ⟨Nat.le_refl 12, hPc, ?_, fun _ => 0#32, hA4, ?_, hMem⟩
    · dsimp only [k0, montKeepOfRf]; rw [hT1]
    · simp [ciosLoop, limbsVal]
  have hStep : ∀ k st, I (k + 1) st → ∃ n st', P384SafeSteps n st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hKeepK, tW, _, hValK, hMemK⟩
    let i := 12 - (k + 1)
    have hiLt : i < 12 := by omega
    have hSpK : st.data.regs.get .sp = spB := (congrArg MontKeep.sp hKeepK).trans hSp
    have hS3K : st.data.regs.get .s3 = pM := (congrArg MontKeep.s3 hKeepK).trans hS3
    have hS4K : st.data.regs.get .s4 = m0inv := (congrArg MontKeep.s4 hKeepK).trans hS4
    have hS5K : st.data.regs.get .s5 = pB := (congrArg MontKeep.s5 hKeepK).trans hS5
    have hS6K : st.data.regs.get .s6 = pA := (congrArg MontKeep.s6 hKeepK).trans hS6
    have hT0K : st.data.regs.get .t0 = fe12Words m 0 := (congrArg MontKeep.t0 hKeepK).trans hT0
    have hT1K : st.data.regs.get .t1 = BitVec.ofNat 32 (4 * i) := congrArg MontKeep.t1 hKeepK
    have hA6K : st.data.regs.get .a6 = pM + 4#32 := (congrArg MontKeep.a6 hKeepK).trans hA6
    have hA7K : st.data.regs.get .a7 = spB + 12#32 := (congrArg MontKeep.a7 hKeepK).trans hA7
    -- Step 1: `addi a2, t1, -0x30; beqz a2, exit` (not taken since `4*i < 48`)
    obtain ⟨regsH0, stH0, hPH0, hPcH0, hRegsH0, hOutH0, hDmemH0⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090c4e#32, 4, .ADDI .a2 .t1 (.int64 (-48)))])
        (by decide +kernel) hPcK
        (fun r => ((r.get .a2).eval, montKeepOfSym r))
        (st.data.regs.X6 + (-48#32 : BitVec 32), montKeepOfRf st.data.regs) rfl
    have hA2_H0 : stH0.data.regs.get .a2 = BitVec.ofNat 32 (4 * i) + (-48#32 : BitVec 32) := by
      have hX6 : st.data.regs.X6 = BitVec.ofNat 32 (4 * i) := hT1K
      simpa [hX6] using (hRegsH0 .a2).trans (congrArg Prod.fst hOutH0)
    have hA2Ne0 : (BitVec.ofNat 32 (4 * i) + (-48#32 : BitVec 32) == 0#32) = false := by
      apply beq_false_of_ne
      intro he
      have hN := congrArg BitVec.toNat he
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (-48#32 : BitVec 32).toNat = 2 ^ 32 - 48 by decide] at hN
      change (4 * i % 2 ^ 32 + (2 ^ 32 - 48)) % 2 ^ 32 = 0 at hN
      omega
    have hBr0 := p384Step_beq_at 0x60090c52#32 2 .a2 .x0 164 hPcH0
    rw [hA2_H0, RegFile.get_x0, hA2Ne0] at hBr0; dsimp only [ite_false] at hBr0
    have hKeepH0 : montKeepOfRf stH0.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } := by
      have h : montKeepOfSym regsH0 = montKeepOfRf st.data.regs := congrArg Prod.snd hOutH0
      unfold montKeepOfSym at h; unfold montKeepOfRf
      rw [hRegsH0 .ra, hRegsH0 .t0, hRegsH0 .t1, hRegsH0 .a6, hRegsH0 .a7, hRegsH0 .sp,
          hRegsH0 .gp, hRegsH0 .tp, hRegsH0 .s2, hRegsH0 .s3, hRegsH0 .s4, hRegsH0 .s5,
          hRegsH0 .s6, hRegsH0 .s7, hRegsH0 .s8, hRegsH0 .s9, hRegsH0 .s10, hRegsH0 .s11,
          h, hKeepK]
    -- Step 2: `trOuterHead1` (`li a2, 0; li t2, 0; add a3, s6, t1`) + `lw a5, 0(a3)` +
    -- `trOuterHead2`
    obtain ⟨regsH1, stH1, hPH1, hPcH1, hRegsH1, hOutH1, hDmemH1⟩ :=
      p384Trace_pure_checkpoint chk_oHead1
        (show (⟨stH0.data, p384Pc64 0x60090c54#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090c54#32 from rfl)
        (fun r => ((r.get .a2).eval, (r.get .t2).eval, (r.get .a3).eval, montKeepOfSym r))
        (0#32 + 0#32, 0#32 + 0#32, stH0.data.regs.X22 + stH0.data.regs.X6,
          montKeepOfRf stH0.data.regs) rfl
    have hKeepH1 : montKeepOfRf stH1.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } := by
      have h : montKeepOfSym regsH1 = montKeepOfRf stH0.data.regs :=
        congrArg (fun x => x.2.2.2) hOutH1
      unfold montKeepOfSym at h; unfold montKeepOfRf
      rw [hRegsH1 .ra, hRegsH1 .t0, hRegsH1 .t1, hRegsH1 .a6, hRegsH1 .a7, hRegsH1 .sp,
          hRegsH1 .gp, hRegsH1 .tp, hRegsH1 .s2, hRegsH1 .s3, hRegsH1 .s4, hRegsH1 .s5,
          hRegsH1 .s6, hRegsH1 .s7, hRegsH1 .s8, hRegsH1 .s9, hRegsH1 .s10, hRegsH1 .s11,
          h, hKeepH0]
    have hA2_H1 : stH1.data.regs.get .a2 = 0#32 := by
      simpa using (hRegsH1 .a2).trans (congrArg Prod.fst hOutH1)
    have hT2_H1 : stH1.data.regs.get .t2 = 0#32 := by
      simpa using (hRegsH1 .t2).trans (congrArg (fun x => x.2.1) hOutH1)
    have hA3_H1 : stH1.data.regs.get .a3 = pA + BitVec.ofNat 32 (4 * i) := by
      have hs6 : stH0.data.regs.X22 = pA := (congrArg MontKeep.s6 hKeepH0).trans hS6
      have ht1 : stH0.data.regs.X6 = BitVec.ofNat 32 (4 * i) := congrArg MontKeep.t1 hKeepH0
      simpa [hs6, ht1] using (hRegsH1 .a3).trans (congrArg (fun x => x.2.2.1) hOutH1)
    let ai := fe12Words a i
    let offI : BitVec 32 := BitVec.ofNat 32 (4 * i)
    have hOffMod : (4 * i) % 4294967296 = 4 * i := Nat.mod_eq_of_lt (by omega)
    have hOffAl : (4 * i) % 4 = 0 := by omega
    have hOffBnd : 4 * i + 4 ≤ 48 := by omega
    have hOffDiv : (4 * i) / 4 = i := by omega
    let mA : P384Mem := { P384Mem.empty with r0 := .word pA 12 (fe12Words a) }
    let crA := (CryptoRegsV2.ofRegFile stH1.data.regs).set .a3 (.ptr 0 pA offI)
    have hMemH1A : stH1.data.dmem =⋆ fe12Sep pA a ⋆
        ((P384Region.word pT 13 tW).asSep ⋆ (fe12Sep pM m ⋆ (rA ⋆ frame))) := by
      rw [hDmemH1, hDmemH0]; rw [hEqA] at hMemK; fperm
    have hMA : (⟨0x60090c5c#32, crA, mA⟩ : P384SymState).Matches
        ((P384Region.word pT 13 tW).asSep ⋆ (fe12Sep pM m ⋆ (rA ⋆ frame))) stH1 :=
      ⟨hPcH1, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mA stH1.data.regs)
        .a3 (.ptr 0 pA offI) rfl hA3_H1, p384Mem1_matches ⟨hAAl, hAWrap⟩ hMemH1A⟩
    have hLwA : p384SymStep ⟨0x60090c5c#32, crA, mA⟩ =
        some ⟨0x60090c5e#32, crA.set .a5 (.val ai), mA⟩ := by
      rw [p384SymStep_at 0x60090c5c#32 2 (.LW .a5 ⟨.a3, .int64 0⟩)]
      simp [crA, mA, offI, ai, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stH2, hPH2, hMH2⟩ := p384SymStep_sound hMA hLwA
    have hA5_H2 : stH2.data.regs.get .a5 = ai := by
      simpa [CryptoRegsV2.get_set, RVal.eval] using (hMH2.2.1 .a5).1
    have hA2_H2 : stH2.data.regs.get .a2 = 0#32 := by
      simpa [crA, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA2_H1] using (hMH2.2.1 .a2).1
    have hT2_H2 : stH2.data.regs.get .t2 = 0#32 := by
      simpa [crA, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hT2_H1] using (hMH2.2.1 .t2).1
    have hKeepH2 : montKeepOfRf stH2.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } := by
      rw [montKeepOfRf_eq_of_agree hMH2.2.1, ← hKeepH1]
      have hO : ∀ r : Reg, r ≠ .a3 → r ≠ .a5 →
          ((crA.set .a5 (.val ai)).get r).eval = stH1.data.regs.get r := fun r h1 h2 => by
        simp [crA, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2, p384Get_ofRegFile, RVal.eval]
      unfold montKeepOfSym montKeepOfRf
      rw [hO .ra (by decide) (by decide), hO .t0 (by decide) (by decide),
          hO .t1 (by decide) (by decide), hO .a6 (by decide) (by decide),
          hO .a7 (by decide) (by decide), hO .sp (by decide) (by decide),
          hO .gp (by decide) (by decide), hO .tp (by decide) (by decide),
          hO .s2 (by decide) (by decide), hO .s3 (by decide) (by decide),
          hO .s4 (by decide) (by decide), hO .s5 (by decide) (by decide),
          hO .s6 (by decide) (by decide), hO .s7 (by decide) (by decide),
          hO .s8 (by decide) (by decide), hO .s9 (by decide) (by decide),
          hO .s10 (by decide) (by decide), hO .s11 (by decide) (by decide)]
    obtain ⟨regsH3, stH3, hPH3, hPcH3, hRegsH3, hOutH3, hDmemH3⟩ :=
      p384Trace_pure_checkpoint chk_oHead2 hMH2.1
        (fun r => ((r.get .a3).eval, (r.get .s1).eval, (r.get .s0).eval, (r.get .a2).eval,
          (r.get .a5).eval, (r.get .t2).eval, montKeepOfSym r))
        (stH2.data.regs.X2 + 8#32, 0#32 + 12#32, 0#32 + stH2.data.regs.X21,
          stH2.data.regs.X12, stH2.data.regs.X15, stH2.data.regs.X7,
          montKeepOfRf stH2.data.regs) rfl
    have hKeepH3 : montKeepOfRf stH3.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } := by
      have h : montKeepOfSym regsH3 = montKeepOfRf stH2.data.regs :=
        congrArg (fun x => x.2.2.2.2.2.2) hOutH3
      unfold montKeepOfSym at h; unfold montKeepOfRf
      rw [hRegsH3 .ra, hRegsH3 .t0, hRegsH3 .t1, hRegsH3 .a6, hRegsH3 .a7, hRegsH3 .sp,
          hRegsH3 .gp, hRegsH3 .tp, hRegsH3 .s2, hRegsH3 .s3, hRegsH3 .s4, hRegsH3 .s5,
          hRegsH3 .s6, hRegsH3 .s7, hRegsH3 .s8, hRegsH3 .s9, hRegsH3 .s10, hRegsH3 .s11,
          h, hKeepH2]
    have hS1_H3 : stH3.data.regs.get .s1 = 12#32 := by
      simpa using (hRegsH3 .s1).trans (congrArg (fun x => x.2.1) hOutH3)
    have hBrIn1 := p384Step_beq_at 0x60090c64#32 2 .s1 .x0 44 hPcH3
    rw [hS1_H3, RegFile.get_x0] at hBrIn1
    dsimp only [show (12#32 == 0#32) = false by decide, ite_false] at hBrIn1
    -- Step 3: Run Inner Loop 1!
    have hMemH3 : stH3.data.dmem =⋆ (P384Region.word pT 13 tW).asSep ⋆
        (fe12Sep pB b ⋆ (fe12Sep pM m ⋆ (rB ⋆ frame))) := by
      have hM2 := p384Mem1_unmatch hMH2.2.2
      change stH2.data.dmem =⋆ fe12Sep pA a ⋆
          ((P384Region.word pT 13 tW).asSep ⋆ (fe12Sep pM m ⋆ (rA ⋆ frame))) at hM2
      rw [hDmemH3]
      have hM2' : stH2.data.dmem =⋆ (P384Region.word pT 13 tW).asSep ⋆
          (fe12Sep pM m ⋆ (inSep ⋆ frame)) := by rw [hEqA]; fperm
      rw [hEqB] at hM2'; fperm
    have hSpH2 : stH2.data.regs.X2 = spB := (congrArg MontKeep.sp hKeepH2).trans hSp
    have hS5H2 : stH2.data.regs.X21 = pB := (congrArg MontKeep.s5 hKeepH2).trans hS5
    obtain ⟨nIn1, stIn1, tW1, cIn1, hIn1, hPcIn1, hA2_In1, hT2_In1, hKeepIn1, htW1_12, hValIn1,
        hMemIn1⟩ :=
      mont_mul_inner1_spec (st0 := ⟨stH3.data, p384Pc64 0x60090c66#32⟩) rfl
        hTAl hTWrap hBAl hBWrap
        (by simpa [hS5H2] using (hRegsH3 .s0).trans (congrArg (fun x => x.2.2.1) hOutH3))
        hS1_H3
        (by simpa [show stH2.data.regs.X12 = 0#32 from hA2_H2] using
          (hRegsH3 .a2).trans (congrArg (fun x => x.2.2.2.1) hOutH3))
        (by simpa [hSpH2] using (hRegsH3 .a3).trans (congrArg Prod.fst hOutH3))
        (by simpa [show stH2.data.regs.X15 = ai from hA5_H2] using
          (hRegsH3 .a5).trans (congrArg (fun x => x.2.2.2.2.1) hOutH3))
        (by simpa [show stH2.data.regs.X7 = 0#32 from hT2_H2] using
          (hRegsH3 .t2).trans (congrArg (fun x => x.2.2.2.2.2.1) hOutH3))
        hMemH3
    have hKeepIn1' : montKeepOfRf stIn1.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } :=
      hKeepIn1.trans hKeepH3
    -- Step 4: Middle bridge (`0x6009_0c90..0x6009_0cb8`)
    let uBv := tW1 0 * m0inv
    let lo0 := uBv * fe12Words m 0
    let hi0 := rvMulhu uBv (fe12Words m 0)
    let t12New := tW1 12 + cIn1
    let cTop : BitVec 32 := if t12New.ult cIn1 then 1#32 else 0#32
    let s0 := tW1 0 + lo0
    let c0a : BitVec 32 := if s0.ult lo0 then 1#32 else 0#32
    let c0Out := c0a + hi0
    let mMid : P384Mem := { P384Mem.empty with r0 := .word pT 13 tW1 }
    let crMid := (((((((CryptoRegsV2.ofRegFile stIn1.data.regs).set .sp (.ptr 0 pT (-8#32))).set
      .s4 (.val m0inv)).set .t0 (.val (fe12Words m 0))).set .a2 (.val cIn1)).set
      .t2 (.val 0#32)).set .a6 (.val (pM + 4#32))).set .a7 (.val (spB + 12#32))
    have hSpIn1 : stIn1.data.regs.get .sp = spB := (congrArg MontKeep.sp hKeepIn1').trans hSp
    have hMMid : (⟨0x60090c90#32, crMid, mMid⟩ : P384SymState).Matches
        (fe12Sep pB b ⋆ (fe12Sep pM m ⋆ (rB ⋆ frame))) stIn1 :=
      ⟨hPcIn1,
        p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
            (p384RegsAgree_ofRegFile mMid stIn1.data.regs)
          .sp (.ptr 0 pT (-8#32)) rfl (by rw [hSpIn1]; exact hSpPtr8.symm))
          .s4 (.val m0inv) trivial ((congrArg MontKeep.s4 hKeepIn1').trans hS4))
          .t0 (.val (fe12Words m 0)) trivial ((congrArg MontKeep.t0 hKeepIn1').trans hT0))
          .a2 (.val cIn1) trivial hA2_In1) .t2 (.val 0#32) trivial hT2_In1)
          .a6 (.val (pM + 4#32)) trivial ((congrArg MontKeep.a6 hKeepIn1').trans hA6))
          .a7 (.val (spB + 12#32)) trivial ((congrArg MontKeep.a7 hKeepIn1').trans hA7),
        p384Mem1_matches ⟨hTAl, hTWrap⟩ hMemIn1⟩
    let kMidExp : MontKeep :=
      { montKeepOfRf stIn1.data.regs with
        sp := pT + (-8#32), s4 := m0inv,
        t0 := fe12Words m 0, a6 := pM + 4#32, a7 := spB + 12#32 }
    obtain ⟨regsMid, tW2, stMid, hPMid, hPcMid, hAgMid, hMemMid, hOutMid⟩ :=
      p384Trace_mem1_checkpoint chk_oMid hMMid
        (fun regs w => (w 12, (regs.get .a5).eval, (regs.get .a3).eval, (regs.get .a2).eval,
          (regs.get .t2).eval, (regs.get .s1).eval, (regs.get .s0).eval, montKeepOfSym regs,
          w12Tuple w))
        (t12New, uBv, c0Out, 0#32 + 11#32, 0#32 + cTop, 0#32 + (spB + 12#32),
          0#32 + (pM + 4#32), kMidExp, w12Tuple tW1) rfl
    have htW2_12 : tW2 12 = t12New := congrArg Prod.fst hOutMid
    have hA5_Mid : stMid.data.regs.get .a5 = uBv :=
      (hAgMid .a5).1.trans (congrArg (fun x => x.2.1) hOutMid)
    have hA3_Mid : stMid.data.regs.get .a3 = c0Out :=
      (hAgMid .a3).1.trans (congrArg (fun x => x.2.2.1) hOutMid)
    have hA2_Mid : stMid.data.regs.get .a2 = 11#32 := by
      simpa using (hAgMid .a2).1.trans (congrArg (fun x => x.2.2.2.1) hOutMid)
    have hT2_Mid : stMid.data.regs.get .t2 = cTop := by
      simpa using (hAgMid .t2).1.trans (congrArg (fun x => x.2.2.2.2.1) hOutMid)
    have hS1_Mid : stMid.data.regs.get .s1 = pT + 4#32 := by
      rw [hTAdd4]; simpa using (hAgMid .s1).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hOutMid)
    have hS0_Mid : stMid.data.regs.get .s0 = pM + 4#32 := by
      simpa using (hAgMid .s0).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hOutMid)
    have hKeepMid : montKeepOfRf stMid.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } := by
      have h : montKeepOfSym regsMid = kMidExp :=
        congrArg (fun x => x.2.2.2.2.2.2.2.1) hOutMid
      rw [montKeepOfRf_eq_of_agree hAgMid, h]
      dsimp only [kMidExp]; rw [hKeepIn1', hSpPtr8]
      dsimp only [k0, montKeepOfRf]
      rw [hSp, hS4, hT0, hA6, hA7]
    have htW2_lo : ∀ j < 12, tW2 j = tW1 j :=
      w12Tuple_eq (congrArg (fun x => x.2.2.2.2.2.2.2.2) hOutMid)
    have hBrIn2 := p384Step_beq_at 0x60090cb8#32 2 .a2 .x0 42 hPcMid
    rw [hA2_Mid, RegFile.get_x0] at hBrIn2
    dsimp only [show (11#32 == 0#32) = false by decide, ite_false] at hBrIn2
    -- Step 5: Run Inner Loop 2!
    have hMemMid' : stMid.data.dmem =⋆ (P384Region.word pT 13 tW2).asSep ⋆
        (fe12Sep pM m ⋆ (fe12Sep pB b ⋆ (rB ⋆ frame))) := by fperm
    obtain ⟨nIn2, stIn2, tW3, cIn2, hIn2, hPcIn2, hA3_In2, hT2_In2, hKeepIn2, htW3_12, hValIn2,
        hMemIn2⟩ :=
      mont_mul_inner2_spec (st0 := ⟨stMid.data, p384Pc64 0x60090cba#32⟩) rfl
        hTAl hTWrap hMAl hMWrap hS0_Mid hS1_Mid hA2_Mid hA3_Mid hA5_Mid hT2_Mid hMemMid'
    have hKeepIn2' : montKeepOfRf stIn2.data.regs = { k0 with t1 := BitVec.ofNat 32 (4 * i) } :=
      hKeepIn2.trans hKeepMid
    -- Step 6: Final word (`0x6009_0ce2..0x6009_0cf4`)
    let a0End := tW3 12 + cIn2
    let a1End : BitVec 32 := if a0End.ult cIn2 then 1#32 else 0#32
    let a4End := a1End + cTop
    let mEnd : P384Mem := { P384Mem.empty with r0 := .word pT 13 tW3 }
    let crEnd := (((CryptoRegsV2.ofRegFile stIn2.data.regs).set .sp (.ptr 0 pT (-8#32))).set
      .a3 (.val cIn2)).set .t2 (.val cTop) |>.set .t1 (.val (BitVec.ofNat 32 (4 * i)))
    have hSpIn2 : stIn2.data.regs.get .sp = spB := (congrArg MontKeep.sp hKeepIn2').trans hSp
    have hMEnd : (⟨0x60090ce2#32, crEnd, mEnd⟩ : P384SymState).Matches
        (fe12Sep pM m ⋆ (fe12Sep pB b ⋆ (rB ⋆ frame))) stIn2 :=
      ⟨hPcIn2,
        p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_ofRegFile mEnd stIn2.data.regs)
          .sp (.ptr 0 pT (-8#32)) rfl (by rw [hSpIn2]; exact hSpPtr8.symm))
          .a3 (.val cIn2) trivial hA3_In2) .t2 (.val cTop) trivial hT2_In2)
          .t1 (.val (BitVec.ofNat 32 (4 * i))) trivial (congrArg MontKeep.t1 hKeepIn2'),
        p384Mem1_matches ⟨hTAl, hTWrap⟩ hMemIn2⟩
    let kEndExp : MontKeep :=
      { montKeepOfRf stIn2.data.regs with
        sp := pT + (-8#32), t1 := BitVec.ofNat 32 (4 * i) + 4#32 }
    obtain ⟨regsEnd, tW4, stEndA, hPEndA, hPcEndA, hAgEnd, hMemEndA, hOutEnd⟩ :=
      p384Trace_mem1_checkpoint chk_oEnd hMEnd
        (fun regs w => (w 11, w 12, (regs.get .a4).eval, montKeepOfSym regs, w11Tuple w))
        (a0End, a4End, a4End, kEndExp, w11Tuple tW3) rfl
    obtain ⟨stEnd, hJmp, hPcEnd, hRegsEnd, hDmemEnd⟩ :=
      p384Step_j_at 0x60090cf4#32 0x60090c4e#32 2 (-166) hPcEndA
    have htW4_11 : tW4 11 = a0End := congrArg Prod.fst hOutEnd
    have htW4_12 : tW4 12 = a4End := congrArg (fun x => x.2.1) hOutEnd
    have hA4_End : stEnd.data.regs.get .a4 = tW4 12 := by
      rw [hRegsEnd, htW4_12]; exact (hAgEnd .a4).1.trans (congrArg (fun x => x.2.2.1) hOutEnd)
    have hKeepEnd : montKeepOfRf stEnd.data.regs =
      { k0 with t1 := BitVec.ofNat 32 (4 * (12 - k)) } := by
      have h : montKeepOfSym regsEnd = kEndExp := congrArg (fun x => x.2.2.2.1) hOutEnd
      rw [hRegsEnd, montKeepOfRf_eq_of_agree hAgEnd, h]
      dsimp only [kEndExp]
      rw [hKeepIn2', hSpPtr8, bv32_ofNat_add_four, show i + 1 = 12 - k by omega]
      dsimp only [k0, montKeepOfRf]; rw [hSp]
    have htW4_lo : ∀ j < 11, tW4 j = tW3 j :=
      w11Tuple_eq (congrArg (fun x => x.2.2.2.2) hOutEnd)
    -- Step 7: Prove `limbsVal tW4 13 = ciosLoop ... (12 - k)`!
    have hValEnd : limbsVal tW4 13 =
        ciosLoop (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat (12 - k) := by
      have h12k : 12 - k = i + 1 := by omega
      rw [h12k]
      change limbsVal tW4 13 =
        ciosOuterStep (ciosLoop (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat i)
          ((fe12Val a / 2 ^ (32 * i)) % 2 ^ 32) (fe12Val b) (fe12Val m) m0inv.toNat
      have hAiEq : (fe12Val a / 2 ^ (32 * i)) % 2 ^ 32 = ai.toNat := by
        have h := limbsVal_div_pow (fun j => if h : j < 12 then a ⟨j, h⟩ else 0#32) 12 i hiLt
        simpa [fe12Val, ai, fe12Words, hiLt] using h
      rw [hAiEq, ← hValK]
      have hPreLt : limbsVal tW 13 < 2 * fe12Val m := by
        rw [hValK]; exact (ciosLoop_inv hMInv hBLt i).1
      obtain ⟨hS0Z, hL0⟩ :=
        cios_limb0_zero (t0 := tW1 0) (m0 := fe12Words m 0) (m0inv := m0inv) hM0Inv
      obtain ⟨hcTopLe, hTopAdd⟩ := bv32_add_carry_pair (tW1 12) cIn1
      obtain ⟨ha1Le, hEndAdd⟩ := bv32_add_carry_pair (tW3 12) cIn2
      have hTopAdd' : t12New.toNat + cTop.toNat * 2 ^ 32 = (tW 12).toNat + cIn1.toNat := by
        have h1 : t12New.toNat + cTop.toNat * 2 ^ 32 = (tW1 12).toNat + cIn1.toNat := hTopAdd
        rwa [htW1_12] at h1
      have hMidEq : limbsVal tW1 12 + t12New.toNat * R384 + cTop.toNat * (2 ^ 32 * R384) =
          limbsVal tW 13 + ai.toNat * fe12Val b := by
        rw [limbsVal13_eq]
        have hM := congrArg (· * R384) hTopAdd'
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cTop.toNat (2 ^ 32) R384] at hM
        have hL : ∀ (a b c d e f g : Nat), b + c = e + f → a + f = d + g →
            a + b + c = d + e + g := fun _ _ _ _ _ _ _ h1 h2 => by omega
        exact hL _ _ _ _ _ _ _ hM hValIn1
      have htW1_0 : (tW1 0).toNat = (limbsVal tW 13 + ai.toNat * fe12Val b) % 2 ^ 32 := by
        have h1 : limbsVal tW1 12 + (t12New.toNat + cTop.toNat * 2 ^ 32) * R384 =
            limbsVal tW 13 + ai.toNat * fe12Val b := by
          rw [Nat.add_mul, Nat.mul_assoc cTop.toNat (2 ^ 32) R384, ← Nat.add_assoc]; exact hMidEq
        exact limbsVal13_div_u32 _ _ tW1 h1
      have hUEq : uBv.toNat =
        ((limbsVal tW 13 + ai.toNat * fe12Val b) % 2 ^ 32 * m0inv.toNat) % 2 ^ 32 := by
        dsimp only [uBv]; rw [BitVec.toNat_mul, htW1_0]
      have hW2Eq12 : limbsVal tW2 12 = limbsVal tW1 12 := limbsVal_congr htW2_lo
      have hW2_0 : tW2 0 = tW1 0 := htW2_lo 0 (by decide)
      have hW4Eq11 : limbsVal tW4 11 = limbsVal tW3 11 := limbsVal_congr htW4_lo
      rw [hW2Eq12, hW2_0] at hValIn2
      have ha1Le' : a1End.toNat ≤ 1 := ha1Le
      have hcTopLe' : cTop.toNat ≤ 1 := hcTopLe
      have hA4NoOv : a1End.toNat + cTop.toNat < 2 ^ 32 := by omega
      have hA4Nat : a4End.toNat = a1End.toNat + cTop.toNat := by
        dsimp only [a4End]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hA4NoOv]
      have hEndMul : limbsVal tW4 13 * 2 ^ 32 =
          limbsVal tW 13 + ai.toNat * fe12Val b + uBv.toNat * fe12Val m := by
        rw [limbsVal13_eq, limbsVal12_eq, hW4Eq11, htW4_11, htW4_12]
        have hT3_12 : tW3 12 = t12New := htW3_12.trans htW2_12
        have hEndAdd' : a0End.toNat + a1End.toNat * 2 ^ 32 = t12New.toNat + cIn2.toNat := by
          have h1 : a0End.toNat + a1End.toNat * 2 ^ 32 = (tW3 12).toNat + cIn2.toNat := hEndAdd
          rwa [hT3_12] at h1
        have hTop1 : a0End.toNat + (a4End.toNat - cTop.toNat) * 2 ^ 32 =
            t12New.toNat + cIn2.toNat := by
          rw [hA4Nat, Nat.add_sub_cancel]; exact hEndAdd'
        exact cios_end_mul_eq hL0 hValIn2 hMidEq hTop1 (by omega)
      exact cios_outer_step_eq hMInv ai.isLt hBLt hPreLt hUEq hEndMul
    have hMemEnd : stEnd.data.dmem =⋆ (P384Region.word pT 13 tW4).asSep ⋆
        (fe12Sep pM m ⋆ (inSep ⋆ frame)) := by
      rw [hDmemEnd, hEqB]; fperm
    refine ⟨_, stEnd,
      ((((((((((hPH0.trans hBr0).trans hPH1).trans hPH2).trans hPH3).trans hBrIn1).trans
        hIn1).trans hPMid).trans hBrIn2).trans hIn2).trans hPEndA).trans hJmp,
      by omega, hPcEnd, hKeepEnd, tW4, hA4_End, hValEnd, hMemEnd⟩
  obtain ⟨nLoop, st1, hLoop, ⟨_, hPc1, hKeep1, tW1, hA4_1, hVal1, hMem1⟩⟩ :=
    p384Loop_ind I hStep 12 st0 hInit
  simp only [Nat.sub_zero] at hKeep1 hVal1
  -- Final exit branch: `t1 = 48`, so `addi a2, t1, -48` gives `a2 = 0`, `beqz a2, 0x60090cf6`
  -- taken!
  obtain ⟨regsEx, stEx, hPEx, hPcEx, hRegsEx, hOutEx, hDmemEx⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x60090c4e#32, 4, .ADDI .a2 .t1 (.int64 (-48)))])
      (by decide +kernel) hPc1
      (fun r => ((r.get .a2).eval, (r.get .a4).eval, montKeepOfSym r))
      (st1.data.regs.X6 + (-48#32 : BitVec 32), st1.data.regs.X14, montKeepOfRf st1.data.regs) rfl
  have hA2Ex : stEx.data.regs.get .a2 = 0#32 := by
    have hX6 : st1.data.regs.X6 = 48#32 := congrArg MontKeep.t1 hKeep1
    simpa [hX6] using (hRegsEx .a2).trans (congrArg Prod.fst hOutEx)
  have hA4Ex : stEx.data.regs.get .a4 = tW1 12 := by
    have hX14 : st1.data.regs.X14 = tW1 12 := hA4_1
    simpa [hX14] using (hRegsEx .a4).trans (congrArg (fun x => x.2.1) hOutEx)
  have hKeepEx : montKeepOfRf stEx.data.regs = { k0 with t1 := 48#32 } := by
    have h : montKeepOfSym regsEx = montKeepOfRf st1.data.regs := congrArg (fun x => x.2.2) hOutEx
    unfold montKeepOfSym at h; unfold montKeepOfRf
    rw [hRegsEx .ra, hRegsEx .t0, hRegsEx .t1, hRegsEx .a6, hRegsEx .a7, hRegsEx .sp,
        hRegsEx .gp, hRegsEx .tp, hRegsEx .s2, hRegsEx .s3, hRegsEx .s4, hRegsEx .s5,
        hRegsEx .s6, hRegsEx .s7, hRegsEx .s8, hRegsEx .s9, hRegsEx .s10, hRegsEx .s11,
        h, hKeep1]
  have hBrEx := p384Step_beq_at 0x60090c52#32 2 .a2 .x0 164 hPcEx
  rw [hA2Ex, RegFile.get_x0] at hBrEx; simp only [beq_self_eq_true, ↓reduceIte] at hBrEx
  exact ⟨_, _, tW1, (hLoop.trans hPEx).trans hBrEx, rfl, hA4Ex, hKeepEx, hVal1,
    by rw [hDmemEx]; exact hMem1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
