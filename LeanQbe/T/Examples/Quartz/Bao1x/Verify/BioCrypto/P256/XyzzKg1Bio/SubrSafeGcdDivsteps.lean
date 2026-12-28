/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrUtil
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
import Kraken.RISCV.Regs

/-!
# Constant-Time SWAR 30-Step Divsteps (`divsteps_swar_half` & `divsteps_n`, `0x928..0x9d6`)

Exact 781-step 100% pure (zero FIFO I/O, zero stack access) `XyzzExec` specification for
`divsteps_n(a0 = m, a1 = f0, a2 = g0)`, proving exact correspondence with
`SwarDivstepMath.mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩`:
- `a0` = `BitVec.ofInt 32 s30.m`
- `(s0, s1, t0, t1)` = `(x8, x9, x5, x6)` = `(u, v, q, r)` of `s30.mat` (exact signed `BitVec 32`)
while preserving `st`, `sp`, `ra`, and all FIFOs.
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

/-! ## 1. 15+15 `SwarDivstepMath` Soundness Bridge -/

private theorem divstep2SwarN_preserves_fg (k : Nat) (n : Nat) (hkn : k ≤ n) (hn32 : n ≤ 32)
    (s : DivstepState) (hm_lo : -(2 ^ 30 : Int) + (k : Int) ≤ s.m)
    (hm_hi : s.m ≤ (2 ^ 30 : Int) - (k : Int)) (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ n : Int) = s.f % (2 ^ n : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ n : Int) = s.g % (2 ^ n : Int)) :
    let s' := mDivstep2N k s
    let st' := divstep2SwarN k
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    st'.m = BitVec.ofInt 32 s'.m ∧
    (st'.f0.toNat : Int) % (2 ^ (n - k) : Int) = s'.f % (2 ^ (n - k) : Int) ∧
    (st'.g0.toNat : Int) % (2 ^ (n - k) : Int) = s'.g % (2 ^ (n - k) : Int) ∧
    st'.uv = packUV s'.mat.u s'.mat.v ∧
    st'.qr = packQR s'.mat.q s'.mat.r := by
  induction k generalizing n s f0 g0 with
  | zero => simp [mDivstep2N, divstep2SwarN, hf0, hg0]
  | succ k ih =>
    have hstep := divstep2SwarStep_preserves_pack s n (by omega) hn32
      (by omega) (by omega) f0 g0 hf0 hg0
    let st0 : SwarRegState :=
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    rcases hst : divstep2SwarStep st0 with ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at hstep
    rcases hstep with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1 ⊢
    have hm1 : -(2 ^ 30 : Int) + (k : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - (k : Int) := by
      clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst
      grind [mDivstep2Step]
    have hsub : n - 1 - k = n - (k + 1) := by omega
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1, ← hsub]
    exact ih (n - 1) (by omega) (by omega) (mDivstep2Step s) hm1.1 hm1.2 f1 g1 hf1 hg1

/-- Two consecutive 15-step `divstepsSwarHalf` calls followed by 32-bit matrix product compute
the exact 30-step `mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩` state and transition matrix. -/
theorem divsteps_n_30_sound (m f g : Int)
    (hm_lo : -(2 ^ 30 : Int) + 30 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 30)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int)) :
    let h1 := divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0
    let h2 := divstepsSwarHalf 15 h1.m h1.f0 h1.g0
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    h2.m = BitVec.ofInt 32 s30.m ∧
    h2.u * h1.u + h2.v * h1.q = BitVec.ofInt 32 s30.mat.u ∧
    h2.u * h1.v + h2.v * h1.r = BitVec.ofInt 32 s30.mat.v ∧
    h2.q * h1.u + h2.r * h1.q = BitVec.ofInt 32 s30.mat.q ∧
    h2.q * h1.v + h2.r * h1.r = BitVec.ofInt 32 s30.mat.r := by
  dsimp only
  obtain ⟨h1, hh1⟩ : ∃ h, divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0 = h := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ h, divstepsSwarHalf 15 h1.m h1.f0 h1.g0 = h := ⟨_, rfl⟩
  obtain ⟨s30, hs30⟩ : ∃ s, mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hh1, hh2, hs30]
  have h15_fg := divstep2SwarN_preserves_fg 15 30 (by omega) (by omega) ⟨m, f, g, SwarMat.id⟩
    (by dsimp only; omega) (by dsimp only; omega) f0 g0 hf0 hg0
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  rw [hid1, hid2] at h15_fg
  have hpow15 : (30 : Nat) - 15 = 15 := rfl
  rw [hpow15] at h15_fg
  obtain ⟨st15, hst15⟩ : ∃ s,
      divstep2SwarN 15 ⟨BitVec.ofInt 32 m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = s := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s, mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  dsimp only at h15_fg
  rw [hst15, hs1] at h15_fg
  have h15_f0 : h1.f0 = st15.f0 := by
    rw [← hh1]; unfold divstepsSwarHalf; rw [hst15]
  have h15_g0 : h1.g0 = st15.g0 := by
    rw [← hh1]; unfold divstepsSwarHalf; rw [hst15]
  have h15_mod : (f0.toNat : Int) % (2 ^ 15 : Int) = f % (2 ^ 15 : Int) ∧
      (g0.toNat : Int) % (2 ^ 15 : Int) = g % (2 ^ 15 : Int) := by
    have hd : (2 ^ 30 : Int) = (2 ^ 15 : Int) * (2 ^ 15 : Int) := by decide
    constructor
    · have h1' := congrArg (· % (2 ^ 15 : Int)) hf0
      rw [hd, Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..),
        Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..)] at h1'
      exact h1'
    · have h1' := congrArg (· % (2 ^ 15 : Int)) hg0
      rw [hd, Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..),
        Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..)] at h1'
      exact h1'
  have h1s := divstepsSwarHalf_15_sound m f g (by omega) (by omega) f0 g0 h15_mod.1 h15_mod.2
  dsimp only at h1s
  rw [hh1, hs1] at h1s
  have hm1_b : ∀ (k : Nat) (s' : DivstepState), -(2 ^ 30 : Int) + (15 + (k : Int)) ≤ s'.m →
      s'.m ≤ (2 ^ 30 : Int) - (15 + (k : Int)) →
      -(2 ^ 30 : Int) + 15 ≤ (mDivstep2N k s').m ∧ (mDivstep2N k s').m ≤ (2 ^ 30 : Int) - 15 := by
    intro k
    induction k with
    | zero => intro s' h1' h2'; simp [mDivstep2N]; omega
    | succ t ih =>
      intro s' h1' h2'
      rw [mDivstep2N]
      apply ih (mDivstep2Step s')
      · grind [mDivstep2Step]
      · grind [mDivstep2Step]
  have ⟨hm1_lo, hm1_hi⟩ := hm1_b 15 ⟨m, f, g, SwarMat.id⟩
    (by dsimp only; omega) (by dsimp only; omega)
  rw [hs1] at hm1_lo hm1_hi
  have h2s := divstepsSwarHalf_15_sound s1.m s1.f s1.g hm1_lo hm1_hi h1.f0 h1.g0
    (by rw [h15_f0]; exact h15_fg.2.1) (by rw [h15_g0]; exact h15_fg.2.2.1)
  have hcomp := divsteps_15_15_compose_30 m f g
  dsimp only at h2s hcomp
  rw [← h1s.1, hh2] at h2s
  rw [hs1, hs30] at hcomp
  obtain ⟨s2, hs2⟩ : ∃ s, mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hs2] at h2s hcomp
  have hmul := swarMatMul_bv32_exact s2.mat s1.mat
  dsimp only at hmul
  rw [h1s.2.1, h1s.2.2.1, h1s.2.2.2.1, h1s.2.2.2.2,
    h2s.1, h2s.2.1, h2s.2.2.1, h2s.2.2.2.1, h2s.2.2.2.2, hcomp]
  exact ⟨rfl, hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2⟩

/-! ## 2. Instruction Specs, Static Checks & PC Trace (`0x928..0x9d6`) -/

noncomputable def dsPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x8 .x0 (.int64 1)⟩)
  , (2, ⟨.LUI .x3 (.int64 16)⟩)
  , (2, ⟨.ADDI .x4 .x0 (.int64 15)⟩)
  , (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def dsBodyA : List (Nat × Instr) :=
  [ (4, ⟨.SLLI .x13 .x12 31⟩), (4, ⟨.SRAI .x14 .x10 31⟩), (2, ⟨.SRAI .x13 .x13 31⟩)
  , (2, ⟨.AND .x14 .x14 .x13⟩), (2, ⟨.XOR .x10 .x10 .x14⟩), (2, ⟨.ADDI .x10 .x10 (.int64 (-1))⟩) ]

noncomputable def dsBodyB : List (Nat × Instr) :=
  [ (4, ⟨.AND .x15 .x8 .x13⟩), (2, ⟨.AND .x13 .x13 .x11⟩), (2, ⟨.XOR .x13 .x13 .x14⟩)
  , (2, ⟨.SUB .x13 .x13 .x14⟩), (2, ⟨.XOR .x15 .x15 .x14⟩) ]

noncomputable def dsBodyC : List (Nat × Instr) :=
  [ (4, ⟨.XOR .x9 .x11 .x12⟩), (2, ⟨.AND .x9 .x9 .x14⟩), (2, ⟨.XOR .x11 .x11 .x9⟩)
  , (2, ⟨.ADD .x12 .x12 .x13⟩), (2, ⟨.SRAI .x12 .x12 1⟩) ]

noncomputable def dsBodyD : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x15 .x15 .x14⟩), (4, ⟨.XOR .x13 .x8 .x3⟩), (2, ⟨.AND .x13 .x13 .x14⟩)
  , (2, ⟨.XOR .x8 .x8 .x13⟩), (2, ⟨.ADD .x3 .x3 .x15⟩), (2, ⟨.SLLI .x8 .x8 1⟩)
  , (4, ⟨.ADDI .x4 .x4 (.int64 (-1))⟩) ]

noncomputable def dsUnpackA : List (Nat × Instr) :=
  [ (4, ⟨.LUI .x15 (.int64 0x60000)⟩), (4, ⟨.LUI .x14 (.int64 6)⟩)
  , (4, ⟨.ADD .x13 .x8 .x14⟩), (2, ⟨.SLLI .x13 .x13 16⟩), (2, ⟨.SRLI .x13 .x13 16⟩) ]

noncomputable def dsUnpackB : List (Nat × Instr) :=
  [ (2, ⟨.SUB .x13 .x13 .x14⟩), (2, ⟨.SUB .x8 .x8 .x13⟩), (2, ⟨.ADD .x8 .x8 .x15⟩)
  , (2, ⟨.SRLI .x8 .x8 16⟩), (2, ⟨.SUB .x8 .x8 .x14⟩) ]

noncomputable def dsUnpackC : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x15 .x0 .x3⟩), (2, ⟨.SLLI .x15 .x15 16⟩), (2, ⟨.SRAI .x15 .x15 16⟩)
  , (4, ⟨.SUB .x9 .x3 .x15⟩), (2, ⟨.SRAI .x9 .x9 16⟩) ]

noncomputable def dsnSaveSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x26 .x0 .x13⟩), (2, ⟨.ADD .x27 .x0 .x8⟩)
  , (2, ⟨.ADD .x5 .x0 .x15⟩), (2, ⟨.ADD .x6 .x0 .x9⟩) ]

noncomputable def dsnMulA : List (Nat × Instr) :=
  [ (4, ⟨.MUL .x14 .x13 .x26⟩), (4, ⟨.MUL .x3 .x8 .x5⟩), (4, ⟨.MUL .x4 .x13 .x27⟩)
  , (4, ⟨.MUL .x11 .x8 .x6⟩), (2, ⟨.ADD .x14 .x14 .x3⟩), (2, ⟨.ADD .x4 .x4 .x11⟩) ]

noncomputable def dsnMulB : List (Nat × Instr) :=
  [ (4, ⟨.MUL .x3 .x15 .x27⟩), (4, ⟨.MUL .x6 .x9 .x6⟩), (4, ⟨.MUL .x11 .x15 .x26⟩)
  , (4, ⟨.MUL .x5 .x9 .x5⟩), (2, ⟨.ADD .x6 .x6 .x3⟩), (2, ⟨.ADD .x5 .x5 .x11⟩)
  , (2, ⟨.ADD .x8 .x0 .x14⟩), (2, ⟨.ADD .x9 .x0 .x4⟩) ]

private theorem ds_checks_1 :
    checkHalfSpecs 0x928 dsPreSpecs = true ∧
    checkHalfSpecs 0x930 dsBodyA = true ∧ checkHalfSpecs 0x940 dsBodyB = true ∧
    checkHalfSpecs 0x94c dsBodyC = true ∧ checkHalfSpecs 0x958 dsBodyD = true ∧
    checkHalfSpecs 0x96c [(4, ⟨.BNE .x4 .x0 (.int64 (-60))⟩)] = true := by decide +kernel

private theorem ds_checks_2 :
    checkHalfSpecs 0x970 dsUnpackA = true ∧ checkHalfSpecs 0x980 dsUnpackB = true ∧
    checkHalfSpecs 0x98a dsUnpackC = true ∧
    checkHalfSpecs 0x996 [(2, ⟨.JALR .x0 .x7 (.int64 0)⟩)] = true := by decide +kernel

private theorem ds_checks_3 :
    checkHalfSpecs 0x998 [(4, ⟨.JAL .x7 (.int64 (-112))⟩)] = true ∧
    checkHalfSpecs 0x99c dsnSaveSpecs = true ∧
    checkHalfSpecs 0x9a4 [(4, ⟨.JAL .x7 (.int64 (-124))⟩)] = true ∧
    checkHalfSpecs 0x9a8 dsnMulA = true ∧ checkHalfSpecs 0x9bc dsnMulB = true ∧
    checkHalfSpecs 0x9d4 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem ds_pcs_pure_1 :
    checkPcsValidPureFast (blockPcs 0x928 dsPreSpecs) = true ∧
    checkPcsValidPureFast (blockPcs 0x930 dsBodyA) = true ∧
    checkPcsValidPureFast (blockPcs 0x940 dsBodyB) = true ∧
    checkPcsValidPureFast (blockPcs 0x94c dsBodyC) = true ∧
    checkPcsValidPureFast (blockPcs 0x958 dsBodyD) = true ∧
    checkPcsValidPureFast [0x96c] = true := by decide +kernel

private theorem ds_pcs_pure_2 :
    checkPcsValidPureFast (blockPcs 0x970 dsUnpackA) = true ∧
    checkPcsValidPureFast (blockPcs 0x980 dsUnpackB) = true ∧
    checkPcsValidPureFast (blockPcs 0x98a dsUnpackC) = true ∧
    checkPcsValidPureFast [0x996] = true := by decide +kernel

private theorem ds_pcs_pure_3 :
    checkPcsValidPureFast [0x998] = true ∧
    checkPcsValidPureFast (blockPcs 0x99c dsnSaveSpecs) = true ∧
    checkPcsValidPureFast [0x9a4] = true ∧
    checkPcsValidPureFast (blockPcs 0x9a8 dsnMulA) = true ∧
    checkPcsValidPureFast (blockPcs 0x9bc dsnMulB) = true ∧
    checkPcsValidPureFast [0x9d4] = true := by decide +kernel

noncomputable def dsIterPcs : List (BitVec 32) :=
  (blockPcs 0x930 dsBodyA).map (BitVec.ofNat 32) ++
  (blockPcs 0x940 dsBodyB).map (BitVec.ofNat 32) ++
  (blockPcs 0x94c dsBodyC).map (BitVec.ofNat 32) ++
  (blockPcs 0x958 dsBodyD).map (BitVec.ofNat 32) ++ [0x96c#32]

noncomputable def dsHalfPcs : List (BitVec 32) :=
  (blockPcs 0x928 dsPreSpecs).map (BitVec.ofNat 32) ++
  repeatPcs 15 dsIterPcs ++
  (blockPcs 0x970 dsUnpackA).map (BitVec.ofNat 32) ++
  (blockPcs 0x980 dsUnpackB).map (BitVec.ofNat 32) ++
  (blockPcs 0x98a dsUnpackC).map (BitVec.ofNat 32) ++ [0x996#32]

noncomputable def divstepsNPcs : List (BitVec 32) :=
  [0x998#32] ++ dsHalfPcs ++
  (blockPcs 0x99c dsnSaveSpecs).map (BitVec.ofNat 32) ++
  [0x9a4#32] ++ dsHalfPcs ++
  (blockPcs 0x9a8 dsnMulA).map (BitVec.ofNat 32) ++
  (blockPcs 0x9bc dsnMulB).map (BitVec.ofNat 32) ++ [0x9d4#32]

theorem dsHalfPcs_length : dsHalfPcs.length = 380 := by
  simp only [dsHalfPcs, List.length_append, List.length_map, blockPcs_length, repeatPcs_length,
    List.length_cons, List.length_nil, dsPreSpecs, dsUnpackA, dsUnpackB, dsUnpackC]
  have h1 : dsIterPcs.length = 24 := by decide
  rw [h1]

theorem divstepsNPcs_length : divstepsNPcs.length = 781 := by
  simp only [divstepsNPcs, List.length_append, List.length_map, blockPcs_length, dsHalfPcs_length,
    List.length_cons, List.length_nil, dsnSaveSpecs, dsnMulA, dsnMulB]

/-! ## 3. Single SWAR Iteration, 15-Step Loop, `divsteps_swar_half`, & `divsteps_n` -/

private theorem ds_step_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {sw : SwarRegState} {cnt : Nat} (hcnt : 1 ≤ cnt) (hcntLt : cnt ≤ 15)
    (h10 : regs.get .x10 = sw.m) (h11 : regs.get .x11 = sw.f0) (h12 : regs.get .x12 = sw.g0)
    (h8 : regs.get .x8 = sw.uv) (h3 : regs.get .x3 = sw.qr)
    (h4 : regs.get .x4 = BitVec.ofNat 32 cnt) :
    let sw' := divstep2SwarStep sw
    let tgt := if decide (cnt ≠ 1) then 0x930 else 0x970
    ∃ regs₁ L,
      regs₁.get .x10 = sw'.m ∧ regs₁.get .x11 = sw'.f0 ∧ regs₁.get .x12 = sw'.g0 ∧
      regs₁.get .x8 = sw'.uv ∧ regs₁.get .x3 = sw'.qr ∧
      regs₁.get .x4 = BitVec.ofNat 32 (cnt - 1) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x26 ∨ r = .x27 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = dsIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x930⟩
        ⟨⟨regs₁, mkXyzzKgMem st, {}⟩, Int64.ofNat tgt⟩ L := by
  dsimp only
  have hc := ds_checks_1
  have hp := ds_pcs_pure_1
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by
    have h1 : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hsub1 : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (cnt - 1) := by
    have hcnt' : cnt = (cnt - 1) + 1 := by omega
    rw [hcnt']
    exact bv32_sub1_nat (cnt - 1)
  obtain ⟨a3, ha3⟩ : ∃ v, (sw.g0 <<< 31).sshiftRight 31 = v := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ v, (sw.m.sshiftRight 31) &&& a3 = v := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ v, (sw.m ^^^ a4) + BitVec.ofInt 32 (-1) = v := ⟨_, rfl⟩
  obtain ⟨a5fg, ha5fg⟩ : ∃ v, ((a3 &&& sw.f0) ^^^ a4) - a4 = v := ⟨_, rfl⟩
  obtain ⟨a5b, ha5b⟩ : ∃ v, (sw.uv &&& a3) ^^^ a4 = v := ⟨_, rfl⟩
  obtain ⟨f0', hf0'⟩ : ∃ v, sw.f0 ^^^ ((sw.f0 ^^^ sw.g0) &&& a4) = v := ⟨_, rfl⟩
  obtain ⟨g0', hg0'⟩ : ∃ v, (sw.g0 + a5fg).sshiftRight 1 = v := ⟨_, rfl⟩
  obtain ⟨a5uv, ha5uv⟩ : ∃ v, a5b - a4 = v := ⟨_, rfl⟩
  obtain ⟨uv', huv'⟩ : ∃ v, (sw.uv ^^^ ((sw.uv ^^^ sw.qr) &&& a4)) <<< 1 = v := ⟨_, rfl⟩
  obtain ⟨qr', hqr'⟩ : ∃ v, sw.qr + a5uv = v := ⟨_, rfl⟩
  -- Chunk A (`0x930..0x940`)
  have hrunA : ∃ rA LA, execPureBlock regs st 0x930 dsBodyA = some (rA, st, LA) ∧
      rA.get .x13 = a3 ∧ rA.get .x14 = a4 ∧ rA.get .x10 = m' ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x10 → rA.get r = regs.get r) := by
    simp only [dsBodyA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h10, h12, hm1, ha3, ha4, hm', ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT,
      ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      fun r h13 h14 h10n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h10n), RegFile.get_set_of_ne _ (Ne.symm h10n),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rA, LA, hexA, hA13, hA14, hA10, hpA⟩ := hrunA
  have hA8 : rA.get .x8 = sw.uv := by rw [hpA .x8 (by decide) (by decide) (by decide), h8]
  have hA11 : rA.get .x11 = sw.f0 := by rw [hpA .x11 (by decide) (by decide) (by decide), h11]
  -- Chunk B (`0x940..0x94c`)
  have hrunB : ∃ rB LB, execPureBlock rA st 0x940 dsBodyB = some (rB, st, LB) ∧
      rB.get .x13 = a5fg ∧ rB.get .x15 = a5b ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x15 → rB.get r = rA.get r) := by
    simp only [dsBodyB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hA8, hA11, hA13, hA14, ha5fg, ha5b, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h13 h15 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨rB, LB, hexB, hB13, hB15, hpB⟩ := hrunB
  have hB11 : rB.get .x11 = sw.f0 := by rw [hpB .x11 (by decide) (by decide), hA11]
  have hB12 : rB.get .x12 = sw.g0 := by
    rw [hpB .x12 (by decide) (by decide), hpA .x12 (by decide) (by decide) (by decide), h12]
  have hB14 : rB.get .x14 = a4 := by rw [hpB .x14 (by decide) (by decide), hA14]
  -- Chunk C (`0x94c..0x958`)
  have hrunC : ∃ rC LC, execPureBlock rB st 0x94c dsBodyC = some (rC, st, LC) ∧
      rC.get .x11 = f0' ∧ rC.get .x12 = g0' ∧
      (∀ r : Reg, r ≠ .x9 → r ≠ .x11 → r ≠ .x12 → rC.get r = rB.get r) := by
    simp only [dsBodyC, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hB11, hB12, hB13, hB14, hf0', hg0', ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT,
      ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h9 h11n h12n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h12n), RegFile.get_set_of_ne _ (Ne.symm h12n),
      RegFile.get_set_of_ne _ (Ne.symm h11n), RegFile.get_set_of_ne _ (Ne.symm h9),
      RegFile.get_set_of_ne _ (Ne.symm h9)]
  obtain ⟨rC, LC, hexC, hC11, hC12, hpC⟩ := hrunC
  have hC15 : rC.get .x15 = a5b := by rw [hpC .x15 (by decide) (by decide) (by decide), hB15]
  have hC14 : rC.get .x14 = a4 := by rw [hpC .x14 (by decide) (by decide) (by decide), hB14]
  have hC8 : rC.get .x8 = sw.uv := by
    rw [hpC .x8 (by decide) (by decide) (by decide), hpB .x8 (by decide) (by decide), hA8]
  have hC3 : rC.get .x3 = sw.qr := by
    rw [hpC .x3 (by decide) (by decide) (by decide), hpB .x3 (by decide) (by decide),
      hpA .x3 (by decide) (by decide) (by decide), h3]
  have hC4 : rC.get .x4 = BitVec.ofNat 32 cnt := by
    rw [hpC .x4 (by decide) (by decide) (by decide), hpB .x4 (by decide) (by decide),
      hpA .x4 (by decide) (by decide) (by decide), h4]
  -- Chunk D (`0x958..0x96c`)
  have hrunD : ∃ rD LD, execPureBlock rC st 0x958 dsBodyD = some (rD, st, LD) ∧
      rD.get .x8 = uv' ∧ rD.get .x3 = qr' ∧ rD.get .x4 = BitVec.ofNat 32 (cnt - 1) ∧
      (∀ r : Reg, r ≠ .x15 → r ≠ .x13 → r ≠ .x8 → r ≠ .x3 → r ≠ .x4 → rD.get r = rC.get r) := by
    simp only [dsBodyD, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hC15, hC14, hC8, hC3, hC4, ha5uv, huv', hqr', hsub1, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.reduceLT, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      fun r h15 h13 h8n h3n h4n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h4n), RegFile.get_set_of_ne _ (Ne.symm h8n),
      RegFile.get_set_of_ne _ (Ne.symm h3n), RegFile.get_set_of_ne _ (Ne.symm h8n),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨rD, LD, hexD, hD8, hD3, hD4, hpD⟩ := hrunD
  -- Lift A..D and branch at `0x96c`
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.1 hexA)
    rfl (by rw [show 0x930 + instrsBytes dsBodyA = 0x940 by decide]) rfl
  have hctB := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.1 hexB)
    rfl (by rw [show 0x940 + instrsBytes dsBodyB = 0x94c by decide]) rfl
  have hctC := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.1 hexC)
    rfl (by rw [show 0x94c + instrsBytes dsBodyC = 0x958 by decide]) rfl
  have hctD := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.1 hexD)
    rfl (by rw [show 0x958 + instrsBytes dsBodyD = 0x96c by decide]) rfl
  have hlkA := execPureBlock_leak_spec (by decide) hp.2.1 hexA
  have hlkB := execPureBlock_leak_spec (by decide) hp.2.2.1 hexB
  have hlkC := execPureBlock_leak_spec (by decide) hp.2.2.2.1 hexC
  have hlkD := execPureBlock_leak_spec (by decide) hp.2.2.2.2.1 hexD
  have hfd96c := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.2).1
  have hne : decide (rD.get .x4 ≠ rD.get .x0) = decide (cnt ≠ 1) := by
    rw [hD4, RegFile.get_x0]
    by_cases h1 : cnt = 1
    · subst h1; decide
    · simp only [h1, ne_eq, not_false_eq_true, decide_true]
      exact decide_eq_true (fun h => by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 32)] at this
        omega)
  have hbr := ct_step_branch (d := ⟨rD, mkXyzzKgMem st, {}⟩) (tgt := 0x930)
    (taken := decide (cnt ≠ 1)) (by decide) (by decide) (by decide) hfd96c
    (Or.inr (Or.inl ⟨.x4, .x0, -60, rfl, hne, by decide⟩))
  have hbr' : CtReach ⟨⟨rD, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x96c⟩
      ⟨⟨rD, mkXyzzKgMem st, {}⟩, Int64.ofNat (if decide (cnt ≠ 1) then 0x930 else 0x970)⟩
      [.fetch 0x96c#32 4, .branch (decide (cnt ≠ 1))] :=
    ctReach_cast hbr rfl (by cases decide (cnt ≠ 1) <;> rfl) rfl
  have hbrP : checkLeakValidPure [.fetch 0x96c#32 4, .branch (decide (cnt ≠ 1))] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  -- Connect FVars to `divstep2SwarStep sw`
  have ha5fg_eq : a5fg = ((sw.f0 &&& a3) ^^^ a4) - a4 := by rw [← ha5fg, BitVec.and_comm]
  have hm_eq : rD.get .x10 = (divstep2SwarStep sw).m := by
    rw [hpD .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpC .x10 (by decide) (by decide) (by decide), hpB .x10 (by decide) (by decide), hA10, ← hm',
      ← ha4, ← ha3]; rfl
  have hf_eq : rD.get .x11 = (divstep2SwarStep sw).f0 := by
    rw [hpD .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hC11, ← hf0',
      ← ha4, ← ha3]; rfl
  have hg_eq : rD.get .x12 = (divstep2SwarStep sw).g0 := by
    rw [hpD .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hC12, ← hg0',
      ha5fg_eq, ← ha4, ← ha3]; rfl
  have huv_eq : rD.get .x8 = (divstep2SwarStep sw).uv := by
    rw [hD8, ← huv', ← ha4, ← ha3]; rfl
  have hqr_eq : rD.get .x3 = (divstep2SwarStep sw).qr := by
    rw [hD3, ← hqr', ← ha5uv, ← ha5b, ← ha4, ← ha3]; rfl
  refine ⟨rD, (((LA ++ LB) ++ LC) ++ LD) ++ [.fetch 0x96c#32 4, .branch (decide (cnt ≠ 1))],
    hm_eq, hf_eq, hg_eq, huv_eq, hqr_eq, hD4, fun r hr => ?_, ?_, ?_,
    (((hctA.trans hctB).trans hctC).trans hctD).trans hbr'⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hpD _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hpC _ (by decide) (by decide) (by decide), hpB _ (by decide) (by decide),
        hpA _ (by decide) (by decide) (by decide)]
  · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hlkC.1, hlkD.1, hbrP]; rfl
  · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, hlkC.2.1, hlkD.2.1, fetchPcsOfLeak,
      dsIterPcs, List.append_assoc]

private theorem ds_loop_ct (cnt : Nat) {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {sw : SwarRegState} (h1 : 1 ≤ cnt) (hle : cnt ≤ 15)
    (h10 : regs.get .x10 = sw.m) (h11 : regs.get .x11 = sw.f0) (h12 : regs.get .x12 = sw.g0)
    (h8 : regs.get .x8 = sw.uv) (h3 : regs.get .x3 = sw.qr)
    (h4 : regs.get .x4 = BitVec.ofNat 32 cnt) :
    ∃ regs₁ L,
      regs₁.get .x10 = (divstep2SwarN cnt sw).m ∧
      regs₁.get .x11 = (divstep2SwarN cnt sw).f0 ∧
      regs₁.get .x12 = (divstep2SwarN cnt sw).g0 ∧
      regs₁.get .x8 = (divstep2SwarN cnt sw).uv ∧
      regs₁.get .x3 = (divstep2SwarN cnt sw).qr ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x26 ∨ r = .x27 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs cnt dsIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x930⟩
        ⟨⟨regs₁, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x970⟩ L := by
  induction cnt generalizing regs sw with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨r1, L1, hm, hf, hg, huv, hqr, _, hp1, hLp, hPcs, hct⟩ :=
        ds_step_ct (by decide) (by decide) h10 h11 h12 h8 h3 h4
      exact ⟨r1, L1, hm, hf, hg, huv, hqr, hp1, hLp, by simp [repeatPcs, hPcs], hct⟩
    | succ k' =>
      obtain ⟨r1, L1, hm1, hf1, hg1, huv1, hqr1, h4_1, hp1, hL1p, hL1pcs, hct1⟩ :=
        ds_step_ct (by omega) hle h10 h11 h12 h8 h3 h4
      have hct1' : CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x930⟩
          ⟨⟨r1, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x930⟩ L1 :=
        ctReach_cast hct1 rfl (by simp) rfl
      obtain ⟨sw1, hsw1⟩ : ∃ s, divstep2SwarStep sw = s := ⟨_, rfl⟩
      rw [hsw1] at hm1 hf1 hg1 huv1 hqr1
      obtain ⟨r2, L2, hm2, hf2, hg2, huv2, hqr2, hp2, hL2p, hL2pcs, hct2⟩ :=
        ih (sw := sw1) (by omega) (by omega) hm1 hf1 hg1 huv1 hqr1 h4_1
      rw [divstep2SwarN, hsw1]
      refine ⟨r2, L1 ++ L2, hm2, hf2, hg2, huv2, hqr2, fun r hr => (hp2 r hr).trans (hp1 r hr),
        ?_, ?_, hct1'.trans hct2⟩
      · rw [checkLeakValidPure_append, hL1p, hL2p]; rfl
      · rw [fetchPcsOfLeak_append, hL1pcs, hL2pcs]; rfl

private theorem divstepsSwarHalf_eq_of_swarN (k : Nat) (m f0 g0 : BitVec 32) (st : SwarRegState)
    (h : divstep2SwarN k ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = st) :
    divstepsSwarHalf k m f0 g0 =
      ⟨st.m, st.f0, st.g0, (unpackBiasedUV st.uv).1, (unpackBiasedUV st.uv).2,
       (unpackSignedQR st.qr).1, (unpackSignedQR st.qr).2⟩ := by
  unfold divstepsSwarHalf
  rw [h]

private theorem ds_half_ct_gen (n : Nat) (hn : n = 15) {regs : RegFile 32}
    {st : Fin 65 → BitVec 32} {retPc : Nat}
    (hretLt : retPc < 2780) (hretEv : retPc % 2 = 0)
    (h7 : regs.get .x7 = BitVec.ofNat 32 retPc) :
    let res := divstepsSwarHalf n (regs.get .x10) (regs.get .x11) (regs.get .x12)
    ∃ regs₁ L,
      regs₁.get .x10 = res.m ∧ regs₁.get .x11 = res.f0 ∧ regs₁.get .x12 = res.g0 ∧
      regs₁.get .x13 = res.u ∧ regs₁.get .x8 = res.v ∧
      regs₁.get .x15 = res.q ∧ regs₁.get .x9 = res.r ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x6 ∨ r = .x26 ∨ r = .x27 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = dsHalfPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x928⟩
        ⟨⟨regs₁, mkXyzzKgMem st, {}⟩, Int64.ofNat retPc⟩ L := by
  dsimp only
  have hc1 := ds_checks_1
  have hc2 := ds_checks_2
  have hp1_all := ds_pcs_pure_1
  have hp2_all := ds_pcs_pure_2
  -- Pre (`0x928..0x930`)
  have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h16 : (16 : Int64).toBitVec.setWidth 32 <<< 12 = 0x00010000#32 := by
    have h : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; decide
  have h15 : (15 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 15 := by decide
  have hrunPre : ∃ r0 L0, execPureBlock regs st 0x928 dsPreSpecs = some (r0, st, L0) ∧
      r0.get .x8 = 0x00000001#32 ∧ r0.get .x3 = 0x00010000#32 ∧ r0.get .x4 = BitVec.ofNat 32 15 ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x3 → r ≠ .x4 → r ≠ .x0 → r0.get r = regs.get r) := by
    simp only [dsPreSpecs, execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add,
      h1, h16, h15]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h8 h3 h4 h0 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h0), RegFile.get_set_of_ne _ (Ne.symm h4),
      RegFile.get_set_of_ne _ (Ne.symm h3), RegFile.get_set_of_ne _ (Ne.symm h8)]
  obtain ⟨r0, L0, hex0, h0_8, h0_3, h0_4, hp0⟩ := hrunPre
  have hct0 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.1 hex0)
    rfl (by rw [show 0x928 + instrsBytes dsPreSpecs = 0x930 by decide]) rfl
  have hlk0 := execPureBlock_leak_spec (by decide) hp1_all.1 hex0
  -- `n`-step SWAR loop (`n = 15`, kept abstract so `divstep2SwarN` never unfolds)
  obtain ⟨sw15, hsw15⟩ : ∃ s,
      divstep2SwarN n ⟨regs.get .x10, regs.get .x11, regs.get .x12,
        0x00000001#32, 0x00010000#32⟩ = s := ⟨_, rfl⟩
  obtain ⟨r1, L1, h1_10, h1_11, h1_12, h1_8, h1_3, hp1, hL1p, hL1pcs, hct1⟩ :=
    ds_loop_ct n (sw := ⟨regs.get .x10, regs.get .x11, regs.get .x12,
        0x00000001#32, 0x00010000#32⟩) (by omega) (by omega)
      (by rw [hp0 .x10 (by decide) (by decide) (by decide) (by decide)])
      (by rw [hp0 .x11 (by decide) (by decide) (by decide) (by decide)])
      (by rw [hp0 .x12 (by decide) (by decide) (by decide) (by decide)]) h0_8 h0_3 (hn.symm ▸ h0_4)
  rw [hsw15] at h1_10 h1_11 h1_12 h1_8 h1_3
  rw [hn] at hL1pcs
  -- Unpack A (`0x970..0x980`), B (`0x980..0x98a`), C (`0x98a..0x996`)
  have hbh : (0x60000 : Int64).toBitVec.setWidth 32 <<< 12 = 0x60000000#32 := by
    have h : (0x60000 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 0x60000 := by decide
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hb : (6 : Int64).toBitVec.setWidth 32 <<< 12 = 0x00006000#32 := by
    have h : (6 : Int64).toBitVec.setWidth 32 = 6#32 := by decide
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  obtain ⟨u0, hu0⟩ : ∃ v, ((sw15.uv + 0x00006000#32) <<< 16).ushiftRight 16 = v := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ v, u0 - 0x00006000#32 = v := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, (((sw15.uv - u) + 0x60000000#32).ushiftRight 16) - 0x00006000#32 = v :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ v, (sw15.qr <<< 16).sshiftRight 16 = v := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ v, (sw15.qr - q).sshiftRight 16 = v := ⟨_, rfl⟩
  have hrunUA : ∃ r2 LA, execPureBlock r1 st 0x970 dsUnpackA = some (r2, st, LA) ∧
      r2.get .x15 = 0x60000000#32 ∧ r2.get .x14 = 0x00006000#32 ∧ r2.get .x13 = u0 ∧
      (∀ r : Reg, r ≠ .x15 → r ≠ .x14 → r ≠ .x13 → r2.get r = r1.get r) := by
    simp only [dsUnpackA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h1_8, hbh, hb, hu0, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
      fun reg h15n h14n h13n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h13n), RegFile.get_set_of_ne _ (Ne.symm h13n),
      RegFile.get_set_of_ne _ (Ne.symm h13n), RegFile.get_set_of_ne _ (Ne.symm h14n),
      RegFile.get_set_of_ne _ (Ne.symm h15n)]
  obtain ⟨r2, L2, hex2, h2_15, h2_14, h2_13, hp2⟩ := hrunUA
  have h2_8 : r2.get .x8 = sw15.uv := by rw [hp2 .x8 (by decide) (by decide) (by decide), h1_8]
  have hrunUB : ∃ r3 LB, execPureBlock r2 st 0x980 dsUnpackB = some (r3, st, LB) ∧
      r3.get .x13 = u ∧ r3.get .x8 = v ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x8 → r3.get r = r2.get r) := by
    simp only [dsUnpackB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h2_13, h2_14, h2_15, h2_8, hu, hv, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT,
      ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun reg h13n h8n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h8n), RegFile.get_set_of_ne _ (Ne.symm h8n),
      RegFile.get_set_of_ne _ (Ne.symm h8n), RegFile.get_set_of_ne _ (Ne.symm h8n),
      RegFile.get_set_of_ne _ (Ne.symm h13n)]
  obtain ⟨r3, L3, hex3, h3_13, h3_8, hp3⟩ := hrunUB
  have h3_3 : r3.get .x3 = sw15.qr := by
    rw [hp3 .x3 (by decide) (by decide), hp2 .x3 (by decide) (by decide) (by decide), h1_3]
  have hrunUC : ∃ r4 LC, execPureBlock r3 st 0x98a dsUnpackC = some (r4, st, LC) ∧
      r4.get .x15 = q ∧ r4.get .x9 = r ∧
      (∀ r : Reg, r ≠ .x15 → r ≠ .x9 → r4.get r = r3.get r) := by
    simp only [dsUnpackC, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, h3_3, hq, hr, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.reduceLT, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun reg h15n h9n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h9n), RegFile.get_set_of_ne _ (Ne.symm h9n),
      RegFile.get_set_of_ne _ (Ne.symm h15n), RegFile.get_set_of_ne _ (Ne.symm h15n),
      RegFile.get_set_of_ne _ (Ne.symm h15n)]
  obtain ⟨r4, L4, hex4, h4_15, h4_9, hp4⟩ := hrunUC
  have hct2 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.1 hex2)
    rfl (by rw [show 0x970 + instrsBytes dsUnpackA = 0x980 by decide]) rfl
  have hct3 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.2.1 hex3)
    rfl (by rw [show 0x980 + instrsBytes dsUnpackB = 0x98a by decide]) rfl
  have hct4 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.2.2.1 hex4)
    rfl (by rw [show 0x98a + instrsBytes dsUnpackC = 0x996 by decide]) rfl
  have hlk2 := execPureBlock_leak_spec (by decide) hp2_all.1 hex2
  have hlk3 := execPureBlock_leak_spec (by decide) hp2_all.2.1 hex3
  have hlk4 := execPureBlock_leak_spec (by decide) hp2_all.2.2.1 hex4
  -- `0x996`: `jr t2` (`JALR x0, x7, 0`)
  have hfd996 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc2.2.2.2).1
  have h4_7 : r4.get .x7 = BitVec.ofNat 32 retPc := by
    rw [hp4 .x7 (by decide) (by decide), hp3 .x7 (by decide) (by decide),
      hp2 .x7 (by decide) (by decide) (by decide), hp1 .x7 (by simp),
      hp0 .x7 (by decide) (by decide) (by decide) (by decide), h7]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r4, mkXyzzKgMem st, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : retPc < 2 ^ 32)]; exact hretEv)
      hfd996 h4_7)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP : checkLeakValidPure [.fetch 0x996#32 2, .jalr (BitVec.ofNat 32 retPc)] = true :=
    checkLeakValidPure_of_fetch_mem hp2_all.2.2.2 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hresEq := divstepsSwarHalf_eq_of_swarN n (regs.get .x10) (regs.get .x11) (regs.get .x12)
    sw15 hsw15
  refine ⟨r4, ((((L0 ++ L1) ++ L2) ++ L3) ++ L4) ++ [.fetch 0x996#32 2,
    .jalr (BitVec.ofNat 32 retPc)],
    by rw [hresEq, hp4 .x10 (by decide) (by decide), hp3 .x10 (by decide) (by decide),
      hp2 .x10 (by decide) (by decide) (by decide), h1_10],
    by rw [hresEq, hp4 .x11 (by decide) (by decide), hp3 .x11 (by decide) (by decide),
      hp2 .x11 (by decide) (by decide) (by decide), h1_11],
    by rw [hresEq, hp4 .x12 (by decide) (by decide), hp3 .x12 (by decide) (by decide),
      hp2 .x12 (by decide) (by decide) (by decide), h1_12],
    by rw [hresEq, hp4 .x13 (by decide) (by decide), h3_13, ← hu, ← hu0]; rfl,
    by rw [hresEq, hp4 .x8 (by decide) (by decide), h3_8, ← hv, ← hu, ← hu0]; rfl,
    by rw [hresEq, h4_15, ← hq]; rfl,
    by rw [hresEq, h4_9, ← hr, ← hq]; rfl,
    fun reg hreg => by
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [hp4 _ (by decide) (by decide), hp3 _ (by decide) (by decide),
          hp2 _ (by decide) (by decide) (by decide), hp1 _ (by simp),
          hp0 _ (by decide) (by decide) (by decide) (by decide)],
    ?_, ?_, ((((hct0.trans hct1).trans hct2).trans hct3).trans hct4).trans hctRet⟩
  · simp only [checkLeakValidPure_append, hlk0.1, hL1p, hlk2.1, hlk3.1, hlk4.1, hRetP]; rfl
  · simp only [fetchPcsOfLeak_append, hlk0.2.1, hL1pcs, hlk2.2.1, hlk3.2.1, hlk4.2.1,
      fetchPcsOfLeak, dsHalfPcs, List.append_assoc]

/-- Full `XyzzExec` spec for `divsteps_n(a0=m, a1=f0, a2=g0)` (`0x998..0x9d6`, 781 steps,
0 FIFO I/O, 100% pure CT): returns updated `m` in `a0` and exact 30-step transition matrix
`(u, v, q, r)` in `(s0, s1, t0, t1) = (x8, x9, x5, x6)`. -/
theorem divstepsN_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {m f g : Int} {raPc : Nat}
    (hm_lo : -(2 ^ 30 : Int) + 30 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 30)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x998)
    (h10 : regs.get .x10 = BitVec.ofInt 32 m)
    (hf0 : ((regs.get .x11).toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : ((regs.get .x12).toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    ∃ c₁ sh₁ regs₁,
      (∀ clks : List (BitVec 30), clks.length = 781 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] divstepsNPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st raPc ∧
      regs₁.get .x10 = BitVec.ofInt 32 s30.m ∧
      regs₁.get .x8 = BitVec.ofInt 32 s30.mat.u ∧
      regs₁.get .x9 = BitVec.ofInt 32 s30.mat.v ∧
      regs₁.get .x5 = BitVec.ofInt 32 s30.mat.q ∧
      regs₁.get .x6 = BitVec.ofInt 32 s30.mat.r ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  dsimp only
  have hc := ds_checks_3
  have hp := ds_pcs_pure_3
  -- `0x998`: `jal t2, 0x928` (returns to `0x99c`)
  have hfd998 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.1).1
  have hctJ1 := ct_step_jal (d := ⟨regs, mkXyzzKgMem st, {}⟩) (tgt := 0x928)
    (by decide) (by decide) (by decide) hfd998 (by decide)
  have hJ1P : checkLeakValidPure [.fetch 0x998#32 4, .jump] = true :=
    checkLeakValidPure_of_fetch_mem hp.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  -- First half (`0x928..0x998` -> `0x99c`)
  obtain ⟨n15, hn15⟩ : ∃ n : Nat, n = 15 := ⟨15, rfl⟩
  obtain ⟨r1, L1, h1_10, h1_11, h1_12, h1_13, h1_8, h1_15, h1_9, hp1, hL1p, hL1pcs, hctH1⟩ :=
    ds_half_ct_gen n15 hn15 (regs := regs.set .x7 (BitVec.ofNat 32 0x99c)) (st := st)
      (retPc := 0x99c) (by decide) (by decide) (by simp [RegFile.get_set_same])
  have h1s_eq : divstepsSwarHalf n15 ((regs.set .x7 (BitVec.ofNat 32 0x99c)).get .x10)
      ((regs.set .x7 (BitVec.ofNat 32 0x99c)).get .x11)
      ((regs.set .x7 (BitVec.ofNat 32 0x99c)).get .x12) =
      divstepsSwarHalf n15 (BitVec.ofInt 32 m) (regs.get .x11) (regs.get .x12) := by
    simp [RegFile.get_set_of_ne, h10]
  rw [h1s_eq] at h1_10 h1_11 h1_12 h1_13 h1_8 h1_15 h1_9
  obtain ⟨res1, hres1⟩ : ∃ s, divstepsSwarHalf n15 (BitVec.ofInt 32 m) (regs.get .x11)
      (regs.get .x12) = s := ⟨_, rfl⟩
  rw [hres1] at h1_10 h1_11 h1_12 h1_13 h1_8 h1_15 h1_9
  -- Save `A` (`0x99c..0x9a4`)
  have hrunSave : ∃ r2 L2, execPureBlock r1 st 0x99c dsnSaveSpecs = some (r2, st, L2) ∧
      r2.get .x26 = res1.u ∧ r2.get .x27 = res1.v ∧ r2.get .x5 = res1.q ∧ r2.get .x6 = res1.r ∧
      (∀ r : Reg, r ≠ .x26 → r ≠ .x27 → r ≠ .x5 → r ≠ .x6 → r2.get r = r1.get r) := by
    simp only [dsnSaveSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
      BitVec.zero_add, h1_13, h1_8, h1_15, h1_9, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun reg ha hb hc' hd => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm hd), RegFile.get_set_of_ne _ (Ne.symm hc'),
      RegFile.get_set_of_ne _ (Ne.symm hb), RegFile.get_set_of_ne _ (Ne.symm ha)]
  obtain ⟨r2, L2, hex2, h2_26, h2_27, h2_5, h2_6, hp2⟩ := hrunSave
  have hct2 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.1 hex2)
    rfl (by rw [show 0x99c + instrsBytes dsnSaveSpecs = 0x9a4 by decide]) rfl
  have hlk2 := execPureBlock_leak_spec (by decide) hp.2.1 hex2
  -- `0x9a4`: `jal t2, 0x928` (returns to `0x9a8`)
  have hfd9a4 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.1).1
  have hctJ2 := ct_step_jal (d := ⟨r2, mkXyzzKgMem st, {}⟩) (tgt := 0x928)
    (by decide) (by decide) (by decide) hfd9a4 (by decide)
  have hJ2P : checkLeakValidPure [.fetch 0x9a4#32 4, .jump] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  -- Second half (`0x928..0x998` -> `0x9a8`)
  obtain ⟨r3, L3, h3_10, _, _, h3_13, h3_8, h3_15, h3_9, hp3, hL3p, hL3pcs, hctH2⟩ :=
    ds_half_ct_gen n15 hn15 (regs := r2.set .x7 (BitVec.ofNat 32 0x9a8)) (st := st)
      (retPc := 0x9a8) (by decide) (by decide) (by simp [RegFile.get_set_same])
  have h2s_eq : divstepsSwarHalf n15 ((r2.set .x7 (BitVec.ofNat 32 0x9a8)).get .x10)
      ((r2.set .x7 (BitVec.ofNat 32 0x9a8)).get .x11)
      ((r2.set .x7 (BitVec.ofNat 32 0x9a8)).get .x12) =
      divstepsSwarHalf n15 res1.m res1.f0 res1.g0 := by
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hp2 .x10 (by decide) (by decide) (by decide) (by decide),
      hp2 .x11 (by decide) (by decide) (by decide) (by decide),
      hp2 .x12 (by decide) (by decide) (by decide) (by decide), h1_10, h1_11, h1_12]
  rw [h2s_eq] at h3_10 h3_13 h3_8 h3_15 h3_9
  obtain ⟨res2, hres2⟩ : ∃ s, divstepsSwarHalf n15 res1.m res1.f0 res1.g0 = s := ⟨_, rfl⟩
  rw [hres2] at h3_10 h3_13 h3_8 h3_15 h3_9
  have h3_26 : r3.get .x26 = res1.u := by
    rw [hp3 .x26 (by simp), RegFile.get_set_of_ne _ (by decide), h2_26]
  have h3_27 : r3.get .x27 = res1.v := by
    rw [hp3 .x27 (by simp), RegFile.get_set_of_ne _ (by decide), h2_27]
  have h3_5 : r3.get .x5 = res1.q := by
    rw [hp3 .x5 (by simp), RegFile.get_set_of_ne _ (by decide), h2_5]
  have h3_6 : r3.get .x6 = res1.r := by
    rw [hp3 .x6 (by simp), RegFile.get_set_of_ne _ (by decide), h2_6]
  -- Matrix multiply A (`0x9a8..0x9bc`) + B (`0x9bc..0x9d4`)
  obtain ⟨mu, hmu⟩ : ∃ v, res2.u * res1.u + res2.v * res1.q = v := ⟨_, rfl⟩
  obtain ⟨mv, hmv⟩ : ∃ v, res2.u * res1.v + res2.v * res1.r = v := ⟨_, rfl⟩
  obtain ⟨mq, hmq⟩ : ∃ v, res2.r * res1.q + res2.q * res1.u = v := ⟨_, rfl⟩
  obtain ⟨mr, hmr⟩ : ∃ v, res2.r * res1.r + res2.q * res1.v = v := ⟨_, rfl⟩
  have hrunMA : ∃ r4 L4, execPureBlock r3 st 0x9a8 dsnMulA = some (r4, st, L4) ∧
      r4.get .x14 = mu ∧ r4.get .x4 = mv ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ .x3 → r ≠ .x4 → r ≠ .x11 → r4.get r = r3.get r) := by
    simp only [dsnMulA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h3_13, h3_8, h3_26, h3_27, h3_5, h3_6, hmu, hmv, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun reg ha hb hc' hd => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm hc'), RegFile.get_set_of_ne _ (Ne.symm ha),
      RegFile.get_set_of_ne _ (Ne.symm hd), RegFile.get_set_of_ne _ (Ne.symm hc'),
      RegFile.get_set_of_ne _ (Ne.symm hb), RegFile.get_set_of_ne _ (Ne.symm ha)]
  obtain ⟨r4, L4, hex4, h4_14, h4_4, hp4⟩ := hrunMA
  have h4_15 : r4.get .x15 = res2.q := by
    rw [hp4 .x15 (by decide) (by decide) (by decide) (by decide), h3_15]
  have h4_9 : r4.get .x9 = res2.r := by
    rw [hp4 .x9 (by decide) (by decide) (by decide) (by decide), h3_9]
  have h4_26 : r4.get .x26 = res1.u := by
    rw [hp4 .x26 (by decide) (by decide) (by decide) (by decide), h3_26]
  have h4_27 : r4.get .x27 = res1.v := by
    rw [hp4 .x27 (by decide) (by decide) (by decide) (by decide), h3_27]
  have h4_5 : r4.get .x5 = res1.q := by
    rw [hp4 .x5 (by decide) (by decide) (by decide) (by decide), h3_5]
  have h4_6 : r4.get .x6 = res1.r := by
    rw [hp4 .x6 (by decide) (by decide) (by decide) (by decide), h3_6]
  have hrunMB : ∃ r5 L5, execPureBlock r4 st 0x9bc dsnMulB = some (r5, st, L5) ∧
      r5.get .x8 = mu ∧ r5.get .x9 = mv ∧ r5.get .x5 = mq ∧ r5.get .x6 = mr ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → r5.get r = r4.get r) := by
    simp only [dsnMulB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, h4_15, h4_9, h4_26, h4_27, h4_5, h4_6, h4_14, h4_4,
      hmq, hmr, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], fun reg hreg => ?_⟩
    rcases hreg with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨r5, L5, hex5, h5_8, h5_9, h5_5, h5_6, hp5⟩ := hrunMB
  have hct4 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.1 hex4)
    rfl (by rw [show 0x9a8 + instrsBytes dsnMulA = 0x9bc by decide]) rfl
  have hct5 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.1 hex5)
    rfl (by rw [show 0x9bc + instrsBytes dsnMulB = 0x9d4 by decide]) rfl
  have hlk4 := execPureBlock_leak_spec (by decide) hp.2.2.2.1 hex4
  have hlk5 := execPureBlock_leak_spec (by decide) hp.2.2.2.2.1 hex5
  have hpres : ∀ r : Reg, r = .x2 ∨ r = .x1 → r5.get r = regs.get r := fun reg hreg => by
    rcases hreg with rfl | rfl <;>
      rw [hp5 _ (by simp), hp4 _ (by decide) (by decide) (by decide) (by decide), hp3 _ (by simp),
        RegFile.get_set_of_ne _ (by decide), hp2 _ (by decide) (by decide) (by decide) (by decide),
        hp1 _ (by simp), RegFile.get_set_of_ne _ (by decide)]
  -- `0x9d4`: `ret`
  have hfd9d4 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.2).1
  have hra5 : r5.get .x1 = BitVec.ofNat 32 raPc := by rw [hpres .x1 (Or.inr rfl), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r5, mkXyzzKgMem st, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      hfd9d4 hra5)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP : checkLeakValidPure [.fetch 0x9d4#32 2, .jalr (BitVec.ofNat 32 raPc)] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hctAll :=
    ((((((hctJ1.trans hctH1).trans hct2).trans hctJ2).trans hctH2).trans hct4).trans hct5).trans
      hctRet
  have hLp : checkLeakValidPure (((((((([.fetch 0x998#32 4, .jump] ++ L1) ++ L2) ++
      [.fetch 0x9a4#32 4, .jump]) ++ L3) ++ L4) ++ L5) ++
      [.fetch 0x9d4#32 2, .jalr (BitVec.ofNat 32 raPc)])) = true := by
    simp only [checkLeakValidPure_append, hJ1P, hL1p, hlk2.1, hJ2P, hL3p, hlk4.1, hlk5.1,
      hRetP]; rfl
  have hPcs : fetchPcsOfLeak (((((((([.fetch 0x998#32 4, .jump] ++ L1) ++ L2) ++
      [.fetch 0x9a4#32 4, .jump]) ++ L3) ++ L4) ++ L5) ++
      [.fetch 0x9d4#32 2, .jalr (BitVec.ofNat 32 raPc)])) = divstepsNPcs := by
    simp only [fetchPcsOfLeak_append, hL1pcs, hlk2.2.1, hL3pcs, hlk4.2.1, hlk5.2.1,
      fetchPcsOfLeak, divstepsNPcs, List.append_assoc]
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel₀ hctAll hLp hraLt hraEv
  have h30 := divsteps_n_30_sound m f g hm_lo hm_hi (regs.get .x11) (regs.get .x12) hf0 hg0
  dsimp only at h30
  rw [← hn15] at h30
  obtain ⟨s30, hs30⟩ : ∃ s, mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hres1, hres2, hs30] at h30
  rw [hs30]
  refine ⟨c₁, sh₁, r5, fun clks hcl => ?_, hrel₁,
    (by
      rw [hp5 .x10 (by simp), hp4 .x10 (by decide) (by decide) (by decide) (by decide), h3_10]
      exact h30.1),
    (by rw [h5_8, ← hmu]; exact h30.2.1),
    (by rw [h5_9, ← hmv]; exact h30.2.2.1),
    (by rw [h5_5, ← hmq, BitVec.add_comm]; exact h30.2.2.2.1),
    (by rw [h5_6, ← hmr, BitVec.add_comm]; exact h30.2.2.2.2),
    hpres, hfif₁⟩
  rw [← hPcs]
  exact hEx clks (by rw [hPcs, divstepsNPcs_length]; exact hcl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
