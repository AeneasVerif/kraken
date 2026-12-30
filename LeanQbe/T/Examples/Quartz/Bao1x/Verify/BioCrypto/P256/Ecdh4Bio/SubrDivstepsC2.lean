/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Certified Core 2 SWAR Divsteps (`Ecdh4Bio.SubrDivstepsC2`)

Verified execution & exact arithmetic proofs for Core 2's SafeGCD divsteps kernels:
1. `divsteps_swar_half` (`c2@0x0ab8`): `n5`-iteration loop of 5× `DIVSTEP2_SWAR` + biased/signed
   SWAR unpack matching `SwarDivstepMath.divstepsSwarHalf (5 * n5)`.
2. `divsteps_n` (`c2@0x0c1c`): 30-step (`t2 = 3`) double-half + 2×2 matrix composition matching
   `SwarDivstepMath.mDivstep2N 30` with exact `toInt` and L1-norm bounds (`≤ 2^30`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section



/-! ## 1. `DIVSTEP2_SWAR` & `divsteps_swar_half` (`c2@0x0ab8`) -/

noncomputable def dsProBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0ab8, .imm .addi .s0 .x0 1, 2),
   (0x0aba, .imm .lui .s1 .x0 16, 2),
   (0x0abc, .imm .addi .tp .t2 0, 4)]

noncomputable def dsStepBlk1 (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .imm .slli .a3 .a2 31, 4),
   (pc + 4,  .imm .srai .a4 .a0 31, 4),
   (pc + 8,  .imm .srai .a3 .a3 31, 2),
   (pc + 10, .bin .and .a4 .a4 .a3, 2),
   (pc + 12, .bin .xor .a0 .a0 .a4, 2),
   (pc + 14, .imm .addi .a0 .a0 (-1), 2),
   (pc + 16, .bin .and .a5 .a1 .a3, 4)]

noncomputable def dsStepBlk2 (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc + 20, .bin .xor .a5 .a5 .a4, 2),
   (pc + 22, .bin .sub .a5 .a5 .a4, 2),
   (pc + 24, .bin .xor .gp .a1 .a2, 4),
   (pc + 28, .bin .and .gp .gp .a4, 4),
   (pc + 32, .bin .xor .a1 .a1 .gp, 4),
   (pc + 36, .bin .add .a2 .a2 .a5, 2),
   (pc + 38, .imm .srai .a2 .a2 1, 2)]

noncomputable def dsStepBlk3 (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc + 40, .bin .and .a5 .s0 .a3, 4),
   (pc + 44, .bin .xor .a5 .a5 .a4, 2),
   (pc + 46, .bin .sub .a5 .a5 .a4, 2),
   (pc + 48, .bin .xor .a3 .s0 .s1, 4),
   (pc + 52, .bin .and .a3 .a3 .a4, 2),
   (pc + 54, .bin .xor .s0 .s0 .a3, 2),
   (pc + 56, .bin .add .s1 .s1 .a5, 2),
   (pc + 58, .imm .slli .s0 .s0 1, 2)]

noncomputable def dsUnpackBlk1 : List (Nat × MiniOp4 × Nat) :=
  [(0x0bf4, .imm .lui .a5 .x0 0x60000, 4),
   (0x0bf8, .imm .lui .a4 .x0 6, 4),
   (0x0bfc, .bin .add .a3 .s0 .a4, 4),
   (0x0c00, .imm .slli .a3 .a3 16, 2),
   (0x0c02, .imm .srli .a3 .a3 16, 2),
   (0x0c04, .bin .sub .a3 .a3 .a4, 2),
   (0x0c06, .bin .sub .s0 .s0 .a3, 2),
   (0x0c08, .bin .add .s0 .s0 .a5, 2)]

noncomputable def dsUnpackBlk2 : List (Nat × MiniOp4 × Nat) :=
  [(0x0c0a, .imm .srli .s0 .s0 16, 2),
   (0x0c0c, .bin .sub .s0 .s0 .a4, 2),
   (0x0c0e, .bin .add .a5 .x0 .s1, 2),
   (0x0c10, .imm .slli .a5 .a5 16, 2),
   (0x0c12, .imm .srai .a5 .a5 16, 2),
   (0x0c14, .bin .sub .s1 .s1 .a5, 2),
   (0x0c16, .imm .srai .s1 .s1 16, 2)]

noncomputable def checkDsStepAt (pc : Nat) : Bool :=
  (decodeSLBlock4 2 pc 7 == some (dsStepBlk1 pc)) &&
  (decodeSLBlock4 2 (pc + 20) 7 == some (dsStepBlk2 pc)) &&
  (decodeSLBlock4 2 (pc + 40) 8 == some (dsStepBlk3 pc))

noncomputable def checkDsWrapC2 : Bool :=
  (decodeSLBlock4 2 0x0ab8 3 == some dsProBlock) &&
  (decodeSLBlock4 2 0x0bec 1 == some [(0x0bec, .imm .addi .tp .tp (-1), 4)]) &&
  checkBranchAt 2 0x0bf0 1 .tp .x0 (-304) 4 &&
  (decodeSLBlock4 2 0x0bf4 8 == some dsUnpackBlk1) &&
  (decodeSLBlock4 2 0x0c0a 7 == some dsUnpackBlk2) &&
  checkRetAt 2 0x0c18 2

theorem c2_dsStep0_cert : checkDsStepAt 0x0ac0 = true := by decide +kernel
theorem c2_dsStep1_cert : checkDsStepAt 0x0afc = true := by decide +kernel
theorem c2_dsStep2_cert : checkDsStepAt 0x0b38 = true := by decide +kernel
theorem c2_dsStep3_cert : checkDsStepAt 0x0b74 = true := by decide +kernel
theorem c2_dsStep4_cert : checkDsStepAt 0x0bb0 = true := by decide +kernel
theorem c2_dsWrap_cert : checkDsWrapC2 = true := by decide +kernel

def dsStepTrace (pc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
   (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 10), none, .pure),
   (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 14), none, .pure),
   (BitVec.ofNat 32 (pc + 16), none, .pure), (BitVec.ofNat 32 (pc + 20), none, .pure),
   (BitVec.ofNat 32 (pc + 22), none, .pure), (BitVec.ofNat 32 (pc + 24), none, .pure),
   (BitVec.ofNat 32 (pc + 28), none, .pure), (BitVec.ofNat 32 (pc + 32), none, .pure),
   (BitVec.ofNat 32 (pc + 36), none, .pure), (BitVec.ofNat 32 (pc + 38), none, .pure),
   (BitVec.ofNat 32 (pc + 40), none, .pure), (BitVec.ofNat 32 (pc + 44), none, .pure),
   (BitVec.ofNat 32 (pc + 46), none, .pure), (BitVec.ofNat 32 (pc + 48), none, .pure),
   (BitVec.ofNat 32 (pc + 52), none, .pure), (BitVec.ofNat 32 (pc + 54), none, .pure),
   (BitVec.ofNat 32 (pc + 56), none, .pure), (BitVec.ofNat 32 (pc + 58), none, .pure)]

def dsLoopIterTrace : List CoreStepSpec :=
  dsStepTrace 0x0ac0 ++ dsStepTrace 0x0afc ++ dsStepTrace 0x0b38 ++
  dsStepTrace 0x0b74 ++ dsStepTrace 0x0bb0 ++
  [(0x0bec#32, none, .pure), (0x0bf0#32, none, .pure)]

def dsLoopTrace : Nat → List CoreStepSpec
  | 0 => []
  | n + 1 => dsLoopIterTrace ++ dsLoopTrace n

def dsUnpackTrace : List CoreStepSpec :=
  [(0x0bf4#32, none, .pure), (0x0bf8#32, none, .pure), (0x0bfc#32, none, .pure),
   (0x0c00#32, none, .pure), (0x0c02#32, none, .pure), (0x0c04#32, none, .pure),
   (0x0c06#32, none, .pure), (0x0c08#32, none, .pure), (0x0c0a#32, none, .pure),
   (0x0c0c#32, none, .pure), (0x0c0e#32, none, .pure), (0x0c10#32, none, .pure),
   (0x0c12#32, none, .pure), (0x0c14#32, none, .pure), (0x0c16#32, none, .pure),
   (0x0c18#32, none, .pure)]

def divstepsSwarHalfC2Trace (n5 : Nat) : List CoreStepSpec :=
  [(0x0ab8#32, none, .pure), (0x0aba#32, none, .pure), (0x0abc#32, none, .pure)] ++
  dsLoopTrace n5 ++ dsUnpackTrace

/-- Single `DIVSTEP2_SWAR` execution (`pc -> pc + 60`) matching `divstep2SwarStep`. -/
private theorem dsStep_c2_exec {pc : Nat} (hc : checkDsStepAt pc = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded 2 im) :
    let st : SwarRegState := ⟨r.a0, r.a1, r.a2, r.s0, r.s1⟩
    let st' := divstep2SwarStep st
    CoreObsIoExec 2 (dsStepTrace pc)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        ∃ r' : SRegs, c0 = r'.toCore (BitVec.ofNat 32 (pc + 60)) ∧ im0 = im ∧
          r'.a0 = st'.m ∧ r'.a1 = st'.f0 ∧ r'.a2 = st'.g0 ∧ r'.s0 = st'.uv ∧ r'.s1 = st'.qr ∧
          r'.ra = r.ra ∧ r'.sp = r.sp ∧ r'.tp = r.tp ∧ r'.t0 = r.t0 ∧ r'.t1 = r.t1 ∧
          r'.t2 = r.t2 ∧ r'.x26 = r.x26 ∧ r'.x27 = r.x27) := by
  dsimp only
  unfold checkDsStepAt at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have h1s : (1 : Int64).toBitVec.toNat = 1 := rfl
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := rfl
  let a3_1 := (r.a2 <<< 31).sshiftRight 31
  let a4_1 := (r.a0.sshiftRight 31) &&& a3_1
  let m' := (r.a0 ^^^ a4_1) + BitVec.ofInt 32 (-1)
  let a5_1 := r.a1 &&& a3_1
  let r1 := { r with a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_1 }
  have hb1Both : SLBlock4PreS 2 (dsStepBlk1 pc) r im [] ∧
      evalSLBlock4S (dsStepBlk1 pc) r im [] = (r1, im, [],
        [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
         (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 10), none, .pure),
         (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 14), none, .pure),
         (BitVec.ofNat 32 (pc + 16), none, .pure)]) := by
    let p1 := { r with a3 := r.a2 <<< 31 }
    let p2 := { r with a3 := r.a2 <<< 31, a4 := r.a0.sshiftRight 31 }
    let p3 := { r with a3 := a3_1, a4 := r.a0.sshiftRight 31 }
    let p4 := { r with a3 := a3_1, a4 := a4_1 }
    let p5 := { r with a3 := a3_1, a4 := a4_1, a0 := r.a0 ^^^ a4_1 }
    let p6 := { r with a3 := a3_1, a4 := a4_1, a0 := m' }
    unfold dsStepBlk1
    refine slBlock4S_step_eval trivial (r1 := p1)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p1]; rw [h31]) ?_
    refine slBlock4S_step_eval trivial (r1 := p2)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p1, p2]; rw [h31]) ?_
    refine slBlock4S_step_eval trivial (r1 := p3)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p2, p1, p3, a3_1]; rw [h31]) ?_
    refine slBlock4S_step_eval trivial (r1 := p4)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p3, p2, p1, p4, a4_1]) ?_
    refine slBlock4S_step_eval trivial (r1 := p5)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p3, p2, p1, p5]) ?_
    refine slBlock4S_step_eval trivial (r1 := p6)
      (by
        dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p5, p4, p3, p2, p1, p6,
          m']; rw [hm1]) ?_
    refine slBlock4S_step_eval trivial (r1 := r1)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p6, p5, p4, p3, p2, p1, r1,
          a5_1]) ?_
    exact ⟨trivial, rfl⟩
  have hb1 := slBlock4S_exec hc.1.1 hload hb1Both.1 hb1Both.2
  have he1 : slBlockEndPc pc (dsStepBlk1 pc) = pc + 20 := by
    simp only [dsStepBlk1, slBlockEndPc]
  rw [he1] at hb1
  let a5_fg := (a5_1 ^^^ a4_1) - a4_1
  let gp_2 := (r.a1 ^^^ r.a2) &&& a4_1
  let f0' := r.a1 ^^^ gp_2
  let g0' := (r.a2 + a5_fg).sshiftRight 1
  let r2 :=
    { r with
      a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_fg, gp := gp_2, a1 := f0',
      a2 := g0' }
  have hb2Both : SLBlock4PreS 2 (dsStepBlk2 pc) r1 im [] ∧
      evalSLBlock4S (dsStepBlk2 pc) r1 im [] = (r2, im, [],
        [(BitVec.ofNat 32 (pc + 20), none, .pure), (BitVec.ofNat 32 (pc + 22), none, .pure),
         (BitVec.ofNat 32 (pc + 24), none, .pure), (BitVec.ofNat 32 (pc + 28), none, .pure),
         (BitVec.ofNat 32 (pc + 32), none, .pure), (BitVec.ofNat 32 (pc + 36), none, .pure),
         (BitVec.ofNat 32 (pc + 38), none, .pure)]) := by
    let q1 := { r with a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_1 ^^^ a4_1 }
    let q2 := { r with a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_fg }
    let q3 := { r with a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_fg, gp := r.a1 ^^^ r.a2 }
    let q4 := { r with a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_fg, gp := gp_2 }
    let q5 := { r with a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_fg, gp := gp_2, a1 := f0' }
    let q6 :=
      { r with
        a3 := a3_1, a4 := a4_1, a0 := m', a5 := a5_fg, gp := gp_2, a1 := f0',
        a2 := r.a2 + a5_fg }
    unfold dsStepBlk2
    refine slBlock4S_step_eval trivial (r1 := q1)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, r1, q1]) ?_
    refine slBlock4S_step_eval trivial (r1 := q2)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q1, q2, a5_fg]) ?_
    refine slBlock4S_step_eval trivial (r1 := q3)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q2, q3]) ?_
    refine slBlock4S_step_eval trivial (r1 := q4)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q3, q4, gp_2]) ?_
    refine slBlock4S_step_eval trivial (r1 := q5)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q4, q5, f0']) ?_
    refine slBlock4S_step_eval trivial (r1 := q6)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q5, q6]) ?_
    refine slBlock4S_step_eval trivial (r1 := r2)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, q6, r2, g0']; rw [h1s]) ?_
    exact ⟨trivial, rfl⟩
  have hb2 := slBlock4S_exec hc.1.2 hload hb2Both.1 hb2Both.2
  have he2 : slBlockEndPc (pc + 20) (dsStepBlk2 pc) = pc + 40 := by
    simp only [dsStepBlk2, slBlockEndPc]
  rw [he2] at hb2
  let a5_uv := ((r.s0 &&& a3_1) ^^^ a4_1) - a4_1
  let a3_3 := (r.s0 ^^^ r.s1) &&& a4_1
  let uv_mid := r.s0 ^^^ a3_3
  let qr' := r.s1 + a5_uv
  let uv' := uv_mid <<< 1
  let r3 := { r with
    a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1,
    a5 := a5_uv, a3 := a3_3, s0 := uv', s1 := qr' }
  have hb3Both : SLBlock4PreS 2 (dsStepBlk3 pc) r2 im [] ∧
      evalSLBlock4S (dsStepBlk3 pc) r2 im [] = (r3, im, [],
        [(BitVec.ofNat 32 (pc + 40), none, .pure), (BitVec.ofNat 32 (pc + 44), none, .pure),
         (BitVec.ofNat 32 (pc + 46), none, .pure), (BitVec.ofNat 32 (pc + 48), none, .pure),
         (BitVec.ofNat 32 (pc + 52), none, .pure), (BitVec.ofNat 32 (pc + 54), none, .pure),
         (BitVec.ofNat 32 (pc + 56), none, .pure), (BitVec.ofNat 32 (pc + 58), none, .pure)]) := by
    let s1 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a3 := a3_1,
        a5 := r.s0 &&& a3_1 }
    let s2 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a3 := a3_1,
        a5 := (r.s0 &&& a3_1) ^^^ a4_1 }
    let s3 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a3 := a3_1,
        a5 := a5_uv }
    let s4 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a5 := a5_uv,
        a3 := r.s0 ^^^ r.s1 }
    let s5 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a5 := a5_uv,
        a3 := a3_3 }
    let s6 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a5 := a5_uv,
        a3 := a3_3, s0 := uv_mid }
    let s7 :=
      { r with
        a0 := m', a1 := f0', a2 := g0', gp := gp_2, a4 := a4_1, a5 := a5_uv,
        a3 := a3_3, s0 := uv_mid, s1 := qr' }
    unfold dsStepBlk3
    refine slBlock4S_step_eval trivial (r1 := s1)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, r2, s1]) ?_
    refine slBlock4S_step_eval trivial (r1 := s2)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s1, s2]) ?_
    refine slBlock4S_step_eval trivial (r1 := s3)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s2, s3, a5_uv]) ?_
    refine slBlock4S_step_eval trivial (r1 := s4)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s3, s4]) ?_
    refine slBlock4S_step_eval trivial (r1 := s5)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s4, s5, a3_3]) ?_
    refine slBlock4S_step_eval trivial (r1 := s6)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s5, s6, uv_mid]) ?_
    refine slBlock4S_step_eval trivial (r1 := s7)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s6, s7, qr']) ?_
    refine slBlock4S_step_eval trivial (r1 := r3)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, s7, r3, uv']; rw [h1s]) ?_
    exact ⟨trivial, rfl⟩
  have hb3 := slBlock4S_exec hc.2 hload hb3Both.1 hb3Both.2
  have he3 : slBlockEndPc (pc + 40) (dsStepBlk3 pc) = pc + 60 := by
    simp only [dsStepBlk3, slBlockEndPc]
  rw [he3] at hb3
  have hall := (hb1.1.trans hb2.1).trans hb3.1
  refine hall.conseq (fun _ _ h => h) fun c0 im0 ⟨hc0, him0⟩ =>
    ⟨r3, hc0, him0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem divstep2SwarN_step (n : Nat) {s s' : SwarRegState}
    (h : divstep2SwarStep s = s') :
    divstep2SwarN (n + 1) s = divstep2SwarN n s' := by
  rw [divstep2SwarN, h]

private theorem divstep2SwarN_5 {s0 s1 s2 s3 s4 s5 : SwarRegState}
    (h1 : divstep2SwarStep s0 = s1) (h2 : divstep2SwarStep s1 = s2)
    (h3 : divstep2SwarStep s2 = s3) (h4 : divstep2SwarStep s3 = s4)
    (h5 : divstep2SwarStep s4 = s5) :
    divstep2SwarN 5 s0 = s5 :=
  (divstep2SwarN_step 4 h1).trans <|
  (divstep2SwarN_step 3 h2).trans <|
  (divstep2SwarN_step 2 h3).trans <|
  (divstep2SwarN_step 1 h4).trans <|
  (divstep2SwarN_step 0 h5)

private theorem divstep2SwarN_add (a b : Nat) (s : SwarRegState) :
    divstep2SwarN (a + b) s = divstep2SwarN b (divstep2SwarN a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a' ih => rw [Nat.succ_add, divstep2SwarN, divstep2SwarN]; exact ih (divstep2SwarStep s)

/-- Loop execution (`0x0ac0 -> 0x0bf4`, `k` iterations of 5 SWAR divsteps) for `divsteps_swar_half`.
-/
private theorem dsLoop_c2_exec {im₀ : Imem} (hload : coreImemLoaded 2 im₀) :
    ∀ (k n : Nat) (r : SRegs), 1 ≤ k → k < 16 → n = 5 * k → r.tp = BitVec.ofNat 32 k →
      let st : SwarRegState := ⟨r.a0, r.a1, r.a2, r.s0, r.s1⟩
      let stF := divstep2SwarN n st
      CoreObsIoExec 2 (dsLoopTrace k)
        (fun c1 im1 => c1 = r.toCore (BitVec.ofNat 32 0x0ac0) ∧ im1 = im₀)
        (fun c1 im1 =>
          ∃ rF : SRegs, c1 = rF.toCore (BitVec.ofNat 32 0x0bf4) ∧ im1 = im₀ ∧
            rF.a0 = stF.m ∧ rF.a1 = stF.f0 ∧ rF.a2 = stF.g0 ∧ rF.s0 = stF.uv ∧ rF.s1 = stF.qr ∧
            rF.ra = r.ra ∧ rF.sp = r.sp ∧ rF.t0 = r.t0 ∧ rF.t1 = r.t1 ∧ rF.t2 = r.t2 ∧
            rF.x26 = r.x26 ∧ rF.x27 = r.x27) := by
  intro k
  induction k with
  | zero => intro _ _ h0; cases h0
  | succ k' ih =>
    intro n r _ hkLt hnEq htp
    dsimp only
    let Inv (pc : Nat) (st : SwarRegState) : BioCoreState → Imem → Prop :=
      fun c1 im1 =>
        ∃ r1 : SRegs, c1 = r1.toCore (BitVec.ofNat 32 pc) ∧ im1 = im₀ ∧
          r1.a0 = st.m ∧ r1.a1 = st.f0 ∧ r1.a2 = st.g0 ∧ r1.s0 = st.uv ∧ r1.s1 = st.qr ∧
          r1.ra = r.ra ∧ r1.sp = r.sp ∧ r1.tp = r.tp ∧ r1.t0 = r.t0 ∧ r1.t1 = r.t1 ∧
          r1.t2 = r.t2 ∧ r1.x26 = r.x26 ∧ r1.x27 = r.x27
    have hStepLift : ∀ {pc : Nat} (hck : checkDsStepAt pc = true) (st : SwarRegState),
        CoreObsIoExec 2 (dsStepTrace pc) (Inv pc st) (Inv (pc + 60) (divstep2SwarStep st)) := by
      intro pc hck st
      exact coreObsIoExec_pointwise fun _ _ h_pt => by
        rcases h_pt with ⟨r1, hc1, him1, hm, hf, hg, huv, hqr, hrest⟩
        subst hc1
        rw [him1]
        have hstEq : (⟨r1.a0, r1.a1, r1.a2, r1.s0, r1.s1⟩ : SwarRegState) = st := by
          cases st; simp only [hm, hf, hg, huv, hqr]
        refine (dsStep_c2_exec hck r1 im₀ hload).conseq (fun _ _ h => h)
          fun _ _ h_pt => ?_
        rcases h_pt with ⟨r2, hc2, him2, h2⟩
        rw [hstEq] at h2
        exact ⟨r2, hc2, him2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
          h2.2.2.2.2.2.1.trans hrest.1, h2.2.2.2.2.2.2.1.trans hrest.2.1,
          h2.2.2.2.2.2.2.2.1.trans hrest.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans hrest.2.2.2.1,
          h2.2.2.2.2.2.2.2.2.2.1.trans hrest.2.2.2.2.1,
          h2.2.2.2.2.2.2.2.2.2.2.1.trans hrest.2.2.2.2.2.1,
          h2.2.2.2.2.2.2.2.2.2.2.2.1.trans hrest.2.2.2.2.2.2.1,
          h2.2.2.2.2.2.2.2.2.2.2.2.2.trans hrest.2.2.2.2.2.2.2⟩
    obtain ⟨s0, hs0⟩ : ∃ v : SwarRegState, ⟨r.a0, r.a1, r.a2, r.s0, r.s1⟩ = v := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ v, divstep2SwarStep s0 = v := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ v, divstep2SwarStep s1 = v := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ v, divstep2SwarStep s2 = v := ⟨_, rfl⟩
    obtain ⟨s4, hs4⟩ : ∃ v, divstep2SwarStep s3 = v := ⟨_, rfl⟩
    obtain ⟨s5, hs5⟩ : ∃ v, divstep2SwarStep s4 = v := ⟨_, rfl⟩
    have hs5Eq : s5 = divstep2SwarN 5 s0 := (divstep2SwarN_5 hs1 hs2 hs3 hs4 hs5).symm
    have h5 : CoreObsIoExec 2
        (dsStepTrace 0x0ac0 ++ dsStepTrace 0x0afc ++ dsStepTrace 0x0b38 ++
          dsStepTrace 0x0b74 ++ dsStepTrace 0x0bb0)
        (fun c1 im1 => c1 = r.toCore (BitVec.ofNat 32 0x0ac0) ∧ im1 = im₀)
        (Inv 0x0bec s5) := by
      have ha := hStepLift c2_dsStep0_cert s0
      have hb := hStepLift c2_dsStep1_cert s1
      have hc' := hStepLift c2_dsStep2_cert s2
      have hd := hStepLift c2_dsStep3_cert s3
      have he := hStepLift c2_dsStep4_cert s4
      rw [hs1] at ha
      rw [hs2] at hb
      rw [hs3] at hc'
      rw [hs4] at hd
      rw [hs5] at he
      refine ((((ha.trans hb).trans hc').trans hd).trans he).conseq ?_ (fun _ _ h => h)
      rintro _ _ ⟨hc0, him0⟩
      exact ⟨r, hc0, him0, by rw [← hs0], by rw [← hs0], by rw [← hs0], by rw [← hs0],
        by rw [← hs0], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hSub : BitVec.ofNat 32 (k' + 1) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 k' := by
      rw [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.ofNat_add,
        BitVec.add_assoc, show BitVec.ofNat 32 1 + 0xffffffff#32 = 0#32 from rfl,
        BitVec.add_zero]
    have hTail : CoreObsIoExec 2 ([(0x0bec#32, none, .pure),
      (0x0bf0#32, none, .pure)] ++ dsLoopTrace k')
        (Inv 0x0bec s5)
        (fun c1 im1 =>
          let stF := divstep2SwarN n s0
          ∃ rF : SRegs, c1 = rF.toCore (BitVec.ofNat 32 0x0bf4) ∧ im1 = im₀ ∧
            rF.a0 = stF.m ∧ rF.a1 = stF.f0 ∧ rF.a2 = stF.g0 ∧ rF.s0 = stF.uv ∧ rF.s1 = stF.qr ∧
            rF.ra = r.ra ∧ rF.sp = r.sp ∧ rF.t0 = r.t0 ∧ rF.t1 = r.t1 ∧ rF.t2 = r.t2 ∧
            rF.x26 = r.x26 ∧ rF.x27 = r.x27) :=
      coreObsIoExec_pointwise fun _ _ h_pt => by
        rcases h_pt with ⟨r5, hc5, him5, hm5, hf5, hg5, huv5, hqr5, hra5, hsp5, htp5,
        ht05, ht15, ht25, hx265, hx275⟩
        subst hc5
        rw [him5]
        have hc := c2_dsWrap_cert
        unfold checkDsWrapC2 at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        let rD := { r5 with tp := BitVec.ofNat 32 k' }
        have hdec := slBlock4S_exec hc.1.1.1.1.2 (r := r5) (r' := rD) (im := im₀) (im' := im₀)
          (pops := []) (pops' := []) (tr := [(0x0bec#32, none, .pure)]) hload
          ⟨trivial, trivial⟩
          (by
            dsimp only [evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set,
              rD]; rw [htp5, htp, hSub])
        have heD : slBlockEndPc 0x0bec [(0x0bec, .imm .addi .tp .tp (-1), 4)] = 0x0bf0 := rfl
        rw [heD] at hdec
        cases k' with
        | zero =>
          have hn5 : n = 5 := by clear hc hdec; omega
          have hbr := branchS_exec hc.1.1.1.2 rD im₀ hload (taken := false) (nextPc := 0x0bf4)
            (by dsimp only [evalBrCond, SRegs.get, rD]; rfl) (by decide)
          have h1 := hdec.1.trans hbr
          refine h1.conseq (fun _ _ h => h) fun c1 im1 ⟨hc1, him1⟩ => by
            rw [hn5, ← hs5Eq]
            exact ⟨rD, hc1, him1, hm5, hf5, hg5, huv5, hqr5, hra5, hsp5, ht05, ht15, ht25, hx265,
              hx275⟩
        | succ k'' =>
          have hbr := branchS_exec hc.1.1.1.2 rD im₀ hload (taken := true) (nextPc := 0x0ac0)
            (by
              dsimp only [evalBrCond, SRegs.get, rD]
              simp only [bne_iff_ne]
              intro heq
              have h1 := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at h1
              clear hc hdec
              omega) (by decide)
          have hk1' : 1 ≤ k'' + 1 := Nat.succ_le_succ (Nat.zero_le _)
          have hkLt' : k'' + 1 < 16 := Nat.lt_of_succ_lt hkLt
          have hnEq' : n - 5 = 5 * (k'' + 1) := by clear hc hdec hbr; omega
          have hrest := ih (n - 5) rD hk1' hkLt' hnEq' rfl
          dsimp only at hrest
          have h1 := (hdec.1.trans hbr).trans hrest
          refine h1.conseq (fun _ _ h => h) fun c1 im1 h_pt => ?_
          rcases h_pt with ⟨rF, hc1, him1, hF⟩
          have hnAdd : n = 5 + (n - 5) := by clear hc hdec hbr hrest; omega
          have hstEq : divstep2SwarN (n - 5) ⟨rD.a0, rD.a1, rD.a2, rD.s0, rD.s1⟩ =
              divstep2SwarN n s0 := by
            rw [hnAdd, divstep2SwarN_add, ← hs5Eq, Nat.add_sub_cancel_left]
            dsimp only [rD]
            rw [hm5, hf5, hg5, huv5, hqr5]
          rw [hstEq] at hF
          exact ⟨rF, hc1, him1, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
            hF.2.2.2.2.2.1.trans hra5, hF.2.2.2.2.2.2.1.trans hsp5,
            hF.2.2.2.2.2.2.2.1.trans ht05, hF.2.2.2.2.2.2.2.2.1.trans ht15,
            hF.2.2.2.2.2.2.2.2.2.1.trans ht25, hF.2.2.2.2.2.2.2.2.2.2.1.trans hx265,
            hF.2.2.2.2.2.2.2.2.2.2.2.trans hx275⟩
    have hcomb := (h5.trans hTail).conseq (fun _ _ h => h) fun c1 im1 h => by
      rw [← hs0] at h
      exact h
    have htr : (dsStepTrace 0x0ac0 ++ dsStepTrace 0x0afc ++ dsStepTrace 0x0b38 ++
        dsStepTrace 0x0b74 ++ dsStepTrace 0x0bb0) ++
        ([(0x0bec#32, none, .pure), (0x0bf0#32, none, .pure)] ++ dsLoopTrace k') =
        dsLoopTrace (k' + 1) := by
      simp only [dsLoopTrace, dsLoopIterTrace, List.append_assoc]
    exact htr ▸ hcomb

/-- Certified execution of Core 2 `divsteps_swar_half` (`0x0ab8`). -/
theorem divstepsSwarHalf_c2_exec {c₀ : BioCoreState} {im₀ : Imem} {m f0 g0 ra : BitVec 32}
    {n5 : Nat}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0ab8#32)
    (ha0 : c₀.regs.get .a0 = m) (ha1 : c₀.regs.get .a1 = f0) (ha2 : c₀.regs.get .a2 = g0)
    (ht2 : c₀.regs.get .t2 = BitVec.ofNat 32 n5) (hra : c₀.regs.get .ra = ra)
    (hn5 : 1 ≤ n5) (hn5Lt : n5 < 16) :
    let out := divstepsSwarHalf (5 * n5) m f0 g0
    CoreObsIoExec 2 (divstepsSwarHalfC2Trace n5)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧
        c'.regs.get .a0 = out.m ∧ c'.regs.get .a1 = out.f0 ∧ c'.regs.get .a2 = out.g0 ∧
        c'.regs.get .a3 = out.u ∧ c'.regs.get .s0 = out.v ∧
        c'.regs.get .a5 = out.q ∧ c'.regs.get .s1 = out.r ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = c₀.regs.get .sp ∧
        c'.regs.get .t0 = c₀.regs.get .t0 ∧ c'.regs.get .t1 = c₀.regs.get .t1 ∧
        c'.regs.get .t2 = c₀.regs.get .t2 ∧
        c'.gpioMask = c₀.gpioMask ∧ c'.eventMask = c₀.eventMask) := by
  dsimp only
  have hc := c2_dsWrap_cert
  unfold checkDsWrapC2 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 0x0ab8) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  let rP := { r₀ with s0 := 1#32, s1 := 0x00010000#32, tp := BitVec.ofNat 32 n5 }
  have hpro := slBlock4S_exec hc.1.1.1.1.1 (r := r₀) (r' := rP)
    (im := im₀) (im' := im₀) (pops := []) (pops' := [])
    (tr := [(0x0ab8#32, none, .pure), (0x0aba#32, none, .pure), (0x0abc#32, none, .pure)]) hload
    ⟨trivial, trivial, trivial, trivial⟩
    (by
      dsimp only [dsProBlock, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, rP]
      have ht2' : r₀.t2 = BitVec.ofNat 32 n5 := ht2
      simp only [ht2', show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (16 : Int64).toBitVec.setWidth 32 <<< 12 = 0x00010000#32 by decide,
        BitVec.zero_add, BitVec.add_zero])
  have heP : slBlockEndPc 0x0ab8 dsProBlock = 0x0ac0 := rfl
  rw [heP] at hpro
  have hLoop := dsLoop_c2_exec hload
  -- Unpack (0x0bf4 -> 0x0c18 -> ret)
  have hUnpack : CoreObsIoExec 2 dsUnpackTrace
      (fun c1 im1 =>
        let stF := divstep2SwarN (5 * n5) ⟨m, f0, g0, 1#32, 0x00010000#32⟩
        ∃ rF : SRegs, c1 = rF.toCore (BitVec.ofNat 32 0x0bf4) ∧ im1 = im₀ ∧
          rF.a0 = stF.m ∧ rF.a1 = stF.f0 ∧ rF.a2 = stF.g0 ∧ rF.s0 = stF.uv ∧ rF.s1 = stF.qr ∧
          rF.ra = ra ∧ rF.sp = c₀.regs.get .sp ∧ rF.t0 = c₀.regs.get .t0 ∧
          rF.t1 = c₀.regs.get .t1 ∧ rF.t2 = c₀.regs.get .t2 ∧
          rF.x26 = c₀.gpioMask ∧ rF.x27 = c₀.eventMask)
      (fun c' im' =>
        let out := divstepsSwarHalf (5 * n5) m f0 g0
        im' = im₀ ∧ coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧
        c'.regs.get .a0 = out.m ∧ c'.regs.get .a1 = out.f0 ∧ c'.regs.get .a2 = out.g0 ∧
        c'.regs.get .a3 = out.u ∧ c'.regs.get .s0 = out.v ∧
        c'.regs.get .a5 = out.q ∧ c'.regs.get .s1 = out.r ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = c₀.regs.get .sp ∧
        c'.regs.get .t0 = c₀.regs.get .t0 ∧ c'.regs.get .t1 = c₀.regs.get .t1 ∧
        c'.regs.get .t2 = c₀.regs.get .t2 ∧
        c'.gpioMask = c₀.gpioMask ∧ c'.eventMask = c₀.eventMask) :=
    coreObsIoExec_pointwise fun _ _ h_pt => by
      rcases h_pt with ⟨rF, hcF, himF, hmF, hfF, hgF, huvF, hqrF, hraF, hspF, ht0F,
      ht1F, ht2F, hx26F, hx27F⟩
      subst hcF
      rw [himF]
      have h16 : (16 : Int64).toBitVec.toNat = 16 := by decide
      have hl60 : (0x60000 : Int64).toBitVec.setWidth 32 <<< 12 = 0x60000000#32 := by decide
      have hl6 : (6 : Int64).toBitVec.setWidth 32 <<< 12 = 0x00006000#32 := by decide
      let uV := (((rF.s0 + 0x00006000#32) <<< 16).ushiftRight 16) - 0x00006000#32
      let s0Mid := (rF.s0 - uV) + 0x60000000#32
      let rU1 := { rF with a5 := 0x60000000#32, a4 := 0x00006000#32, a3 := uV, s0 := s0Mid }
      have hu1Both : SLBlock4PreS 2 dsUnpackBlk1 rF im₀ [] ∧
          evalSLBlock4S dsUnpackBlk1 rF im₀ [] = (rU1, im₀, [],
            [(0x0bf4#32, none, .pure), (0x0bf8#32, none, .pure), (0x0bfc#32, none, .pure),
             (0x0c00#32, none, .pure), (0x0c02#32, none, .pure), (0x0c04#32, none, .pure),
             (0x0c06#32, none, .pure), (0x0c08#32, none, .pure)]) := by
        let k1 := { rF with a5 := 0x60000000#32 }
        let k2 := { rF with a5 := 0x60000000#32, a4 := 0x00006000#32 }
        let k3 := { rF with a5 := 0x60000000#32, a4 := 0x00006000#32, a3 := rF.s0 + 0x00006000#32 }
        let k4 :=
          { rF with
            a5 := 0x60000000#32, a4 := 0x00006000#32,
            a3 := (rF.s0 + 0x00006000#32) <<< 16 }
        let k5 :=
          { rF with
            a5 := 0x60000000#32, a4 := 0x00006000#32,
            a3 := ((rF.s0 + 0x00006000#32) <<< 16).ushiftRight 16 }
        let k6 := { rF with a5 := 0x60000000#32, a4 := 0x00006000#32, a3 := uV }
        let k7 := { rF with a5 := 0x60000000#32, a4 := 0x00006000#32, a3 := uV, s0 := rF.s0 - uV }
        unfold dsUnpackBlk1
        refine slBlock4S_step_eval trivial (r1 := k1)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, k1]; rw [hl60]) ?_
        refine slBlock4S_step_eval trivial (r1 := k2)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, k1, k2]; rw [hl6]) ?_
        refine slBlock4S_step_eval trivial (r1 := k3)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, k2, k3]) ?_
        refine slBlock4S_step_eval trivial (r1 := k4)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, k3, k4]; rw [h16]) ?_
        refine slBlock4S_step_eval trivial (r1 := k5)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, k4, k5]; rw [h16]) ?_
        refine slBlock4S_step_eval trivial (r1 := k6)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, k5, k6, uV]) ?_
        refine slBlock4S_step_eval trivial (r1 := k7)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, k6, k7]) ?_
        refine slBlock4S_step_eval trivial (r1 := rU1)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, k7, rU1, s0Mid]) ?_
        exact ⟨trivial, rfl⟩
      have hu1 := slBlock4S_exec hc.1.1.2 hload hu1Both.1 hu1Both.2
      have heU1 : slBlockEndPc 0x0bf4 dsUnpackBlk1 = 0x0c0a := rfl
      rw [heU1] at hu1
      let vV := (s0Mid.ushiftRight 16) - 0x00006000#32
      let qV := (rF.s1 <<< 16).sshiftRight 16
      let rV := (rF.s1 - qV).sshiftRight 16
      let rU2 := { rF with a5 := qV, a4 := 0x00006000#32, a3 := uV, s0 := vV, s1 := rV }
      have hu2Both : SLBlock4PreS 2 dsUnpackBlk2 rU1 im₀ [] ∧
          evalSLBlock4S dsUnpackBlk2 rU1 im₀ [] = (rU2, im₀, [],
            [(0x0c0a#32, none, .pure), (0x0c0c#32, none, .pure), (0x0c0e#32, none, .pure),
             (0x0c10#32, none, .pure), (0x0c12#32, none, .pure), (0x0c14#32, none, .pure),
             (0x0c16#32, none, .pure)]) := by
        let l1 :=
          { rF with
            a5 := 0x60000000#32, a4 := 0x00006000#32, a3 := uV,
            s0 := s0Mid.ushiftRight 16 }
        let l2 := { rF with a5 := 0x60000000#32, a4 := 0x00006000#32, a3 := uV, s0 := vV }
        let l3 := { rF with a5 := rF.s1, a4 := 0x00006000#32, a3 := uV, s0 := vV }
        let l4 := { rF with a5 := rF.s1 <<< 16, a4 := 0x00006000#32, a3 := uV, s0 := vV }
        let l5 := { rF with a5 := qV, a4 := 0x00006000#32, a3 := uV, s0 := vV }
        let l6 := { rF with a5 := qV, a4 := 0x00006000#32, a3 := uV, s0 := vV, s1 := rF.s1 - qV }
        unfold dsUnpackBlk2
        refine slBlock4S_step_eval trivial (r1 := l1)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, rU1, l1]; rw [h16]) ?_
        refine slBlock4S_step_eval trivial (r1 := l2)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, l1, l2, vV]) ?_
        refine slBlock4S_step_eval trivial (r1 := l3)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, l2,
              l3]; rw [BitVec.zero_add]) ?_
        refine slBlock4S_step_eval trivial (r1 := l4)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, l3, l4]; rw [h16]) ?_
        refine slBlock4S_step_eval trivial (r1 := l5)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, l4, l5, qV]; rw [h16]) ?_
        refine slBlock4S_step_eval trivial (r1 := l6)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, l5, l6]) ?_
        refine slBlock4S_step_eval trivial (r1 := rU2)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, l6, rU2, rV]; rw [h16]) ?_
        exact ⟨trivial, rfl⟩
      have hu2 := slBlock4S_exec hc.1.2 hload hu2Both.1 hu2Both.2
      have heU2 : slBlockEndPc 0x0c0a dsUnpackBlk2 = 0x0c18 := rfl
      rw [heU2] at hu2
      have hret := retS_exec hc.2 rU2 im₀ hload
      refine ((hu1.1.trans hu2.1).trans hret).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
      rw [hc', him']
      refine ⟨rfl, hload, rfl, rfl, by rw [show rU2.ra = ra from hraF]; rfl,
        hmF, hfF, hgF, ?_, ?_, ?_, ?_, hraF, hspF, ht0F, ht1F, ht2F, hx26F, hx27F⟩
      · change uV = (unpackBiasedUV _).1
        rw [← huvF]
        rfl
      · change vV = (unpackBiasedUV _).2
        rw [← huvF]
        rfl
      · change qV = (unpackSignedQR _).1
        rw [← hqrF]
        rfl
      · change rV = (unpackSignedQR _).2
        rw [← hqrF]
        rfl
  have hloop := hLoop n5 (5 * n5) rP hn5 hn5Lt rfl rfl
  dsimp only at hloop
  have hrPst : (⟨rP.a0, rP.a1, rP.a2, rP.s0, rP.s1⟩ : SwarRegState) = ⟨m, f0, g0, 1#32,
    0x00010000#32⟩ := by
    dsimp only [rP]
    rw [show r₀.a0 = m from ha0, show r₀.a1 = f0 from ha1, show r₀.a2 = g0 from ha2]
  rw [hrPst] at hloop
  have hall := (hpro.1.trans (hloop.conseq (fun _ _ h => h) fun _ _ h_pt => by
    rcases h_pt with ⟨rF, hcF, himF, hF⟩
    exact ⟨rF, hcF, himF, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
      hF.2.2.2.2.2.1.trans hra, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2.2.2.2⟩)).trans hUnpack
  have htr : ([(0x0ab8#32, none, .pure), (0x0aba#32, none, .pure), (0x0abc#32, none, .pure)] ++
      dsLoopTrace n5) ++ dsUnpackTrace = divstepsSwarHalfC2Trace n5 := by
    simp only [divstepsSwarHalfC2Trace, List.append_assoc]
  rw [htr] at hall
  exact hall.conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc0Eq.symm, him'⟩) (fun _ _ h => h)

/-! ## 2. Core 2 `divsteps_n` (`0x0c1c .. 0x0c5e`, 30-step `t2 = 3`) -/

noncomputable def dsNProBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0c1c, .imm .addi .sp .sp (-16), 2),
   (0x0c1e, .sw .ra .sp 0, 2)]

noncomputable def dsNMidBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0c22, .bin .add .x26 .x0 .a3, 2),
   (0x0c24, .bin .add .x27 .x0 .s0, 2),
   (0x0c26, .bin .add .t0 .x0 .a5, 2),
   (0x0c28, .bin .add .t1 .x0 .s1, 2)]

noncomputable def dsNMulBlock1 : List (Nat × MiniOp4 × Nat) :=
  [(0x0c2c, .bin .mul .a4 .a3 .x26, 4),
   (0x0c30, .bin .mul .gp .s0 .t0, 4),
   (0x0c34, .bin .mul .tp .a3 .x27, 4),
   (0x0c38, .bin .mul .a1 .s0 .t1, 4),
   (0x0c3c, .bin .add .a4 .a4 .gp, 2),
   (0x0c3e, .bin .add .tp .tp .a1, 2)]

noncomputable def dsNMulBlock2 : List (Nat × MiniOp4 × Nat) :=
  [(0x0c40, .bin .mul .gp .a5 .x27, 4),
   (0x0c44, .bin .mul .t1 .s1 .t1, 4),
   (0x0c48, .bin .mul .a1 .a5 .x26, 4),
   (0x0c4c, .bin .mul .t0 .s1 .t0, 4),
   (0x0c50, .bin .add .t1 .t1 .gp, 2),
   (0x0c52, .bin .add .t0 .t0 .a1, 2)]

noncomputable def dsNEpiBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0c54, .bin .add .s0 .x0 .a4, 2),
   (0x0c56, .bin .add .s1 .x0 .tp, 2),
   (0x0c58, .lw .ra .sp 0, 2),
   (0x0c5a, .imm .addi .sp .sp 16, 2)]

noncomputable def checkDivstepsNC2 : Bool :=
  (decodeSLBlock4 2 0x0c1c 2 == some dsNProBlock) &&
  checkJalAt 2 0x0c20 .ra (-360) 2 &&
  (decodeSLBlock4 2 0x0c22 4 == some dsNMidBlock) &&
  checkJalAt 2 0x0c2a .ra (-370) 2 &&
  (decodeSLBlock4 2 0x0c2c 6 == some dsNMulBlock1) &&
  (decodeSLBlock4 2 0x0c40 6 == some dsNMulBlock2) &&
  (decodeSLBlock4 2 0x0c54 4 == some dsNEpiBlock) &&
  checkRetAt 2 0x0c5c 2

theorem c2_divstepsN_cert : checkDivstepsNC2 = true := by decide +kernel

def divstepsNC2Trace (sp0 : BitVec 32) : List CoreStepSpec :=
  let sp1 := sp0 - 16#32
  [(0x0c1c#32, none, .pure), (0x0c1e#32, some (true, sp1, 4), .pure),
   (0x0c20#32, none, .pure)] ++ divstepsSwarHalfC2Trace 3 ++
  [(0x0c22#32, none, .pure), (0x0c24#32, none, .pure),
   (0x0c26#32, none, .pure), (0x0c28#32, none, .pure),
   (0x0c2a#32, none, .pure)] ++ divstepsSwarHalfC2Trace 3 ++
  [(0x0c2c#32, none, .pure), (0x0c30#32, none, .pure), (0x0c34#32, none, .pure),
   (0x0c38#32, none, .pure), (0x0c3c#32, none, .pure), (0x0c3e#32, none, .pure),
   (0x0c40#32, none, .pure), (0x0c44#32, none, .pure), (0x0c48#32, none, .pure),
   (0x0c4c#32, none, .pure), (0x0c50#32, none, .pure), (0x0c52#32, none, .pure),
   (0x0c54#32, none, .pure), (0x0c56#32, none, .pure),
   (0x0c58#32, some (false, sp1, 4), .pure), (0x0c5a#32, none, .pure),
   (0x0c5c#32, none, .pure)]

/-- Pure math: 15+15 SWAR halves + 2×2 `BitVec 32` matmul match `mDivstep2N 30`. -/
private theorem divstepsSwar30_math (m f g : Int) (f0 g0 : BitVec 32)
    (hmB : -(2 ^ 28 : Int) ≤ m ∧ m < 2 ^ 28)
    (hf0 : (f0.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int))
    (h1 h2 : SwarUnpackState) (s30 : DivstepState)
    (hh1Eq : divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0 = h1)
    (hh2Eq : divstepsSwarHalf 15 h1.m h1.f0 h1.g0 = h2)
    (hs30Eq : mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = s30) :
    h2.m = BitVec.ofInt 32 s30.m ∧
    h2.u * h1.u + h2.v * h1.q = BitVec.ofInt 32 s30.mat.u ∧
    h2.u * h1.v + h2.v * h1.r = BitVec.ofInt 32 s30.mat.v ∧
    h2.r * h1.q + h2.q * h1.u = BitVec.ofInt 32 s30.mat.q ∧
    h2.r * h1.r + h2.q * h1.v = BitVec.ofInt 32 s30.mat.r ∧
    (BitVec.ofInt 32 s30.mat.u).toInt = s30.mat.u ∧
    (BitVec.ofInt 32 s30.mat.v).toInt = s30.mat.v ∧
    (BitVec.ofInt 32 s30.mat.q).toInt = s30.mat.q ∧
    (BitVec.ofInt 32 s30.mat.r).toInt = s30.mat.r ∧
    (BitVec.ofInt 32 s30.mat.u).toInt.natAbs + (BitVec.ofInt 32 s30.mat.v).toInt.natAbs ≤ 2 ^ 30 ∧
    (BitVec.ofInt 32 s30.mat.q).toInt.natAbs +
      (BitVec.ofInt 32 s30.mat.r).toInt.natAbs ≤ 2 ^ 30 := by
  have hpowLe : ∀ (x : BitVec 32) (z : Int),
      (x.toNat : Int) % (2 ^ 30 : Int) = z % (2 ^ 30 : Int) →
      (x.toNat : Int) % (2 ^ 15 : Int) = z % (2 ^ 15 : Int) := by
    intro x z h
    have hdvd : (2 ^ 15 : Int) ∣ (2 ^ 30 : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
    rw [← Int.emod_emod_of_dvd _ hdvd, h, Int.emod_emod_of_dvd _ hdvd]
  have hswarFg : ∀ (k d : Nat) (s : DivstepState) (f_ g_ : BitVec 32),
      k + d ≤ 30 →
      -(2 ^ 30 : Int) + ((k + d : Nat) : Int) ≤ s.m → s.m ≤ (2 ^ 30 : Int) - ((k + d : Nat) : Int) →
      (f_.toNat : Int) % (2 ^ (k + d) : Int) = s.f % (2 ^ (k + d) : Int) →
      (g_.toNat : Int) % (2 ^ (k + d) : Int) = s.g % (2 ^ (k + d) : Int) →
      let s1 := mDivstep2N k s
      let st1 := divstep2SwarN k ⟨BitVec.ofInt 32 s.m, f_, g_,
        packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
      (st1.f0.toNat : Int) % (2 ^ d : Int) = s1.f % (2 ^ d : Int) ∧
      (st1.g0.toNat : Int) % (2 ^ d : Int) = s1.g % (2 ^ d : Int) := by
    intro k
    induction k with
    | zero =>
      intro d s f_ g_ _ _ _ hf_ hg_
      exact ⟨by simpa [mDivstep2N, divstep2SwarN] using hf_,
        by simpa [mDivstep2N, divstep2SwarN] using hg_⟩
    | succ k ih =>
      intro d s f_ g_ hkd hml hmh hf_ hg_
      have hstep := divstep2SwarStep_preserves_pack s (k + 1 + d) (by omega) (by omega)
        (by omega) (by omega) f_ g_ hf_ hg_
      rcases hst : divstep2SwarStep ⟨BitVec.ofInt 32 s.m, f_, g_,
        packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩ with ⟨m1, f1, g1, uv1, qr1⟩
      rw [hst] at hstep
      rcases hstep with ⟨hm1, hf1, hg1, huv1, hqr1⟩
      dsimp only at hm1 hf1 hg1 huv1 hqr1
      have hm1b : -(2 ^ 30 : Int) + ((k + d : Nat) : Int) ≤ (mDivstep2Step s).m ∧
          (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - ((k + d : Nat) : Int) := by
        unfold mDivstep2Step
        split
        · dsimp only; omega
        · split <;> (dsimp only; omega)
      rw [mDivstep2N, divstep2SwarN, hst, hm1, huv1, hqr1]
      have hkdEq : k + 1 + d - 1 = k + d := by omega
      rw [hkdEq] at hf1 hg1
      exact ih d (mDivstep2Step s) f1 g1 (by omega) hm1b.1 hm1b.2 hf1 hg1
  obtain ⟨s15, hs15Eq⟩ : ∃ v, mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = v := ⟨_, rfl⟩
  obtain ⟨st15, hst15Eq⟩ : ∃ v,
    divstep2SwarN 15 ⟨BitVec.ofInt 32 m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = v := ⟨_, rfl⟩
  have hs1 := divstepsSwarHalf_15_sound m f g (by omega) (by omega) f0 g0
    (hpowLe f0 f hf0) (hpowLe g0 g hg0)
  dsimp only at hs1
  rw [hs15Eq, hh1Eq] at hs1
  have h1fg := hswarFg 15 15 ⟨m, f, g, SwarMat.id⟩ f0 g0 (by omega)
    (by dsimp only; omega) (by dsimp only; omega) hf0 hg0
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  dsimp only at h1fg
  rw [hid1, hid2, hs15Eq, hst15Eq] at h1fg
  have hm15B : -(2 ^ 30 : Int) + 15 ≤ s15.m ∧ s15.m ≤ (2 ^ 30 : Int) - 15 := by
    have hstepB : ∀ (n : Nat) (t : DivstepState) (B : Int), -B ≤ t.m → t.m ≤ B →
        -B - (n : Int) ≤ (mDivstep2N n t).m ∧ (mDivstep2N n t).m ≤ B + (n : Int) := by
      intro n
      induction n with
      | zero => intro t B h1' h2'; simp [mDivstep2N]; omega
      | succ n ihn =>
        intro t B h1' h2'
        have h1s' : -(B + 1) ≤ (mDivstep2Step t).m ∧ (mDivstep2Step t).m ≤ B + 1 := by
          unfold mDivstep2Step
          split
          · dsimp only; omega
          · split <;> (dsimp only; omega)
        have hrec := ihn (mDivstep2Step t) (B + 1) h1s'.1 h1s'.2
        simp only [mDivstep2N]
        omega
    have h := hstepB 15 ⟨m, f, g, SwarMat.id⟩ (2 ^ 28) hmB.1 (Int.le_of_lt hmB.2)
    rw [hs15Eq] at h
    omega
  have hfgDef : ∀ (k : Nat) (m_ f_ g_ : BitVec 32),
      let st := divstep2SwarN k ⟨m_, f_, g_, 0x00000001#32, 0x00010000#32⟩
      (divstepsSwarHalf k m_ f_ g_).f0 = st.f0 ∧
      (divstepsSwarHalf k m_ f_ g_).g0 = st.g0 := fun _ _ _ _ => ⟨rfl, rfl⟩
  have ⟨hh1f0, hh1g0⟩ := hfgDef 15 (BitVec.ofInt 32 m) f0 g0
  have hh1f : h1.f0 = st15.f0 := by rw [← hh1Eq, ← hst15Eq]; exact hh1f0
  have hh1g : h1.g0 = st15.g0 := by rw [← hh1Eq, ← hst15Eq]; exact hh1g0
  obtain ⟨s2, hs2Eq⟩ : ∃ v, mDivstep2N 15 ⟨s15.m, s15.f, s15.g, SwarMat.id⟩ = v := ⟨_, rfl⟩
  have hs2 := divstepsSwarHalf_15_sound s15.m s15.f s15.g hm15B.1 hm15B.2 h1.f0 h1.g0
    (by rw [hh1f]; exact h1fg.1) (by rw [hh1g]; exact h1fg.2)
  dsimp only at hs2
  rw [hs2Eq, ← hs1.1, hh2Eq] at hs2
  have hcomp := divsteps_15_15_compose_30 m f g
  dsimp only at hcomp
  rw [hs30Eq, hs15Eq, hs2Eq] at hcomp
  have hmatMul := swarMatMul_bv32_exact s2.mat s15.mat
  dsimp only at hmatMul
  have hExact := divsteps_30_s32_exact m f g
  dsimp only at hExact
  rw [hs30Eq] at hExact
  have hm30 : s2.m = s30.m := (congrArg DivstepState.m hcomp).symm
  have hmat30 : s2.mat.mul s15.mat = s30.mat := (congrArg DivstepState.mat hcomp).symm
  rw [hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2,
    hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2,
    BitVec.add_comm (BitVec.ofInt 32 s2.mat.r * BitVec.ofInt 32 s15.mat.q),
    BitVec.add_comm (BitVec.ofInt 32 s2.mat.r * BitVec.ofInt 32 s15.mat.r),
    hmatMul.1, hmatMul.2.1, hmatMul.2.2.1, hmatMul.2.2.2, hm30, hmat30]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hExact.2.2.1, hExact.2.2.2.1, hExact.2.2.2.2.1, hExact.2.2.2.2.2,
    by rw [hExact.2.2.1, hExact.2.2.2.1]; exact hExact.1,
    by rw [hExact.2.2.2.2.1, hExact.2.2.2.2.2]; exact hExact.2.1⟩

/-- Certified execution of Core 2 `divsteps_n` (`0x0c1c`) with `t2 = 3` (30 divsteps). -/
theorem divstepsN_c2_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra f0 g0 : BitVec 32}
    {m f g : Int}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0c1c#32)
    (ha0 : c₀.regs.get .a0 = BitVec.ofInt 32 m)
    (ha1 : c₀.regs.get .a1 = f0) (ha2 : c₀.regs.get .a2 = g0)
    (ht2 : c₀.regs.get .t2 = 3#32)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (hspGe : 16 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 2 (sp0 - 16#32))
    (hmB : -(2 ^ 28 : Int) ≤ m ∧ m < 2 ^ 28)
    (hf0 : (f0.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int)) :
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    CoreObsIoExec 2 (divstepsNC2Trace sp0)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = sp0 ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .a0 = BitVec.ofInt 32 s30.m ∧
        c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
        c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
        c'.regs.get .t0 = BitVec.ofInt 32 s30.mat.q ∧
        c'.regs.get .t1 = BitVec.ofInt 32 s30.mat.r ∧
        (c'.regs.get .s0).toInt = s30.mat.u ∧ (c'.regs.get .s1).toInt = s30.mat.v ∧
        (c'.regs.get .t0).toInt = s30.mat.q ∧ (c'.regs.get .t1).toInt = s30.mat.r ∧
        (c'.regs.get .s0).toInt.natAbs + (c'.regs.get .s1).toInt.natAbs ≤ 2 ^ 30 ∧
        (c'.regs.get .t0).toInt.natAbs + (c'.regs.get .t1).toInt.natAbs ≤ 2 ^ 30 ∧
        imemAgreeOutside im₀ im' ((sp0 - 16#32).toNat / 4) ((sp0 - 16#32).toNat / 4 + 1)) := by
  dsimp only
  have hc := c2_divstepsN_cert
  unfold checkDivstepsNC2 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  let sp1 := sp0 - 16#32
  have hsp1ToNat : sp1.toNat = sp0.toNat - 16 := by
    rw [show sp1 = sp0 - 16#32 from rfl, BitVec.toNat_sub]
    have : (16#32 : BitVec 32).toNat = 16 := rfl
    omega
  have hspSub : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp1 := by
    rw [show (-16 : Int64).toBitVec.setWidth 32 = -16#32 from rfl, ← BitVec.sub_eq_add_neg]
  have hspAdd : sp1 + (16 : Int64).toBitVec.setWidth 32 = sp0 := by
    rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl]
    exact BitVec.sub_add_cancel _ _
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 0x0c1c) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  let im1 := im₀.writeWord (sp1.extractLsb' 2 10) ra
  let rP := { r₀ with sp := sp1 }
  have hpro := slBlock4S_exec hc.1.1.1.1.1.1.1 (r := r₀) (r' := rP) (im := im₀) (im' := im1)
    (pops := []) (pops' := [])
    (tr := [(0x0c1c#32, none, .pure), (0x0c1e#32, some (true, sp1, 4), .pure)]) hload
    (by
      dsimp only [dsNProBlock, SLBlock4PreS, Mini4PreS, execMini4S, evalImmOp4, SRegs.get,
        SRegs.set]
      have hsp0' : r₀.sp = sp0 := hspReg
      simp only [hsp0', hspSub, hz64, BitVec.add_zero]
      exact ⟨trivial, hsp1, trivial⟩)
    (by
      dsimp only [dsNProBlock, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, rP, im1]
      have hsp0' : r₀.sp = sp0 := hspReg
      have hra' : r₀.ra = ra := hra
      simp only [hsp0', hra', hspSub, hz64, BitVec.add_zero])
  have heP : slBlockEndPc 0x0c1c dsNProBlock = 0x0c20 := rfl
  rw [heP] at hpro
  have hjal1 := jalRaS_exec hc.1.1.1.1.1.1.2 rP im1 hpro.2 (tgtPc := 0x0ab8) (by decide) (by decide)
  have hhalf1 := divstepsSwarHalf_c2_exec
    (c₀ := ({ rP with ra := 0x0c22#32 }).toCore 0x0ab8#32) (im₀ := im1)
    (m := BitVec.ofInt 32 m) (f0 := f0) (g0 := g0)
    (ra := 0x0c22#32) (n5 := 3)
    hpro.2 rfl rfl rfl ha0 ha1 ha2 ht2 rfl (by decide) (by decide)
  dsimp only at hhalf1
  rw [show (5 * 3 : Nat) = 15 from rfl] at hhalf1
  obtain ⟨h1Out, hh1OutEq⟩ : ∃ v, divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0 = v := ⟨_, rfl⟩
  obtain ⟨h2Out, hh2OutEq⟩ : ∃ v, divstepsSwarHalf 15 h1Out.m h1Out.f0 h1Out.g0 = v := ⟨_, rfl⟩
  rw [hh1OutEq] at hhalf1
  have hTail1 := coreObsIoExec_pointwise (cid := 2)
    (tr := [(0x0c22#32, none, .pure), (0x0c24#32, none, .pure),
            (0x0c26#32, none, .pure), (0x0c28#32, none, .pure),
            (0x0c2a#32, none, .pure)] ++ divstepsSwarHalfC2Trace 3 ++
           [(0x0c2c#32, none, .pure), (0x0c30#32, none, .pure), (0x0c34#32, none, .pure),
            (0x0c38#32, none, .pure), (0x0c3c#32, none, .pure), (0x0c3e#32, none, .pure),
            (0x0c40#32, none, .pure), (0x0c44#32, none, .pure), (0x0c48#32, none, .pure),
            (0x0c4c#32, none, .pure), (0x0c50#32, none, .pure), (0x0c52#32, none, .pure),
            (0x0c54#32, none, .pure), (0x0c56#32, none, .pure),
            (0x0c58#32, some (false, sp1, 4), .pure), (0x0c5a#32, none, .pure),
            (0x0c5c#32, none, .pure)])
    (P := fun c1 im1' =>
      im1' = im1 ∧ coreImemLoaded 2 im1' ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0c22#32 ∧
      c1.regs.get .a0 = h1Out.m ∧ c1.regs.get .a1 = h1Out.f0 ∧ c1.regs.get .a2 = h1Out.g0 ∧
      c1.regs.get .a3 = h1Out.u ∧ c1.regs.get .s0 = h1Out.v ∧
      c1.regs.get .a5 = h1Out.q ∧ c1.regs.get .s1 = h1Out.r ∧
      c1.regs.get .ra = 0x0c22#32 ∧ c1.regs.get .sp = sp1 ∧ c1.regs.get .t2 = 3#32)
    (Q := fun c' im' =>
      im' = im1 ∧ coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = sp0 ∧ c'.regs.get .ra = ra ∧
      c'.regs.get .a0 = h2Out.m ∧
      c'.regs.get .s0 = h2Out.u * h1Out.u + h2Out.v * h1Out.q ∧
      c'.regs.get .s1 = h2Out.u * h1Out.v + h2Out.v * h1Out.r ∧
      c'.regs.get .t0 = h2Out.r * h1Out.q + h2Out.q * h1Out.u ∧
      c'.regs.get .t1 = h2Out.r * h1Out.r + h2Out.q * h1Out.v)
    fun c1 im1' h_pt => by
      rcases h_pt with ⟨him1Eq, h1L, h1nt, h1np, h1pc, h1m, h1f, h1g, h1u, h1v, h1q, h1r, _, h1sp,
        h1t2⟩
      subst him1Eq
      let r1 := SRegs.ofCore c1
      have hc1Eq : r1.toCore (BitVec.ofNat 32 0x0c22) = c1 := by
        rw [← h1pc]
        exact SRegs.toCore_ofCore h1nt h1np
      let rM := { r1 with x26 := h1Out.u, x27 := h1Out.v, t0 := h1Out.q, t1 := h1Out.r }
      have hmid := slBlock4S_exec hc.1.1.1.1.1.2 (r := r1) (r' := rM) (im := im1) (im' := im1)
        (pops := []) (pops' := [])
        (tr := [(0x0c22#32, none, .pure), (0x0c24#32, none, .pure),
                (0x0c26#32, none, .pure), (0x0c28#32, none, .pure)]) h1L
        ⟨trivial, trivial, trivial, trivial, trivial⟩
        (by
          dsimp only [dsNMidBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, rM]
          have h1u' : r1.a3 = h1Out.u := h1u
          have h1v' : r1.s0 = h1Out.v := h1v
          have h1q' : r1.a5 = h1Out.q := h1q
          have h1r' : r1.s1 = h1Out.r := h1r
          simp only [h1u', h1v', h1q', h1r', BitVec.zero_add])
      have heM : slBlockEndPc 0x0c22 dsNMidBlock = 0x0c2a := rfl
      rw [heM] at hmid
      have hjal2 := jalRaS_exec hc.1.1.1.1.2 rM im1 h1L (tgtPc := 0x0ab8) (by decide) (by decide)
      have hhalf2 := divstepsSwarHalf_c2_exec
        (c₀ := ({ rM with ra := 0x0c2c#32 }).toCore 0x0ab8#32) (im₀ := im1)
        (m := h1Out.m) (f0 := h1Out.f0) (g0 := h1Out.g0) (ra := 0x0c2c#32) (n5 := 3)
        h1L rfl rfl rfl h1m h1f h1g h1t2 rfl (by decide) (by decide)
      dsimp only at hhalf2
      rw [show (5 * 3 : Nat) = 15 from rfl] at hhalf2
      rw [hh2OutEq] at hhalf2
      have hMulEpi := coreObsIoExec_pointwise (cid := 2)
        (tr := [(0x0c2c#32, none, .pure), (0x0c30#32, none, .pure), (0x0c34#32, none, .pure),
                (0x0c38#32, none, .pure), (0x0c3c#32, none, .pure), (0x0c3e#32, none, .pure),
                (0x0c40#32, none, .pure), (0x0c44#32, none, .pure), (0x0c48#32, none, .pure),
                (0x0c4c#32, none, .pure), (0x0c50#32, none, .pure), (0x0c52#32, none, .pure),
                (0x0c54#32, none, .pure), (0x0c56#32, none, .pure),
                (0x0c58#32, some (false, sp1, 4), .pure), (0x0c5a#32, none, .pure),
                (0x0c5c#32, none, .pure)])
        (P := fun c2 im2 =>
          im2 = im1 ∧ coreImemLoaded 2 im2 ∧ c2.trapped = false ∧ c2.pendingWb = none ∧
          c2.pc = 0x0c2c#32 ∧
          c2.regs.get .a0 = h2Out.m ∧ c2.regs.get .a3 = h2Out.u ∧ c2.regs.get .s0 = h2Out.v ∧
          c2.regs.get .a5 = h2Out.q ∧ c2.regs.get .s1 = h2Out.r ∧
          c2.regs.get .sp = sp1 ∧ c2.regs.get .t0 = h1Out.q ∧ c2.regs.get .t1 = h1Out.r ∧
          c2.gpioMask = h1Out.u ∧ c2.eventMask = h1Out.v)
        (Q := fun c' im' =>
          im' = im1 ∧ coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = sp0 ∧ c'.regs.get .ra = ra ∧
          c'.regs.get .a0 = h2Out.m ∧
          c'.regs.get .s0 = h2Out.u * h1Out.u + h2Out.v * h1Out.q ∧
          c'.regs.get .s1 = h2Out.u * h1Out.v + h2Out.v * h1Out.r ∧
          c'.regs.get .t0 = h2Out.r * h1Out.q + h2Out.q * h1Out.u ∧
          c'.regs.get .t1 = h2Out.r * h1Out.r + h2Out.q * h1Out.v)
        fun c2 im2 h_pt => by
          rcases h_pt with ⟨him2Eq, h2L, h2nt, h2np, h2pc, h2m, h2u, h2v, h2q, h2r, h2sp, h2t0,
            h2t1, h2x26,
          h2x27⟩
          subst him2Eq
          let r2 := SRegs.ofCore c2
          have hc2Eq : r2.toCore (BitVec.ofNat 32 0x0c2c) = c2 := by
            rw [← h2pc]
            exact SRegs.toCore_ofCore h2nt h2np
          let uNew := h2Out.u * h1Out.u + h2Out.v * h1Out.q
          let vNew := h2Out.u * h1Out.v + h2Out.v * h1Out.r
          let rM1 := { r2 with
            a4 := uNew, gp := h2Out.v * h1Out.q, tp := vNew, a1 := h2Out.v * h1Out.r }
          have hm1Both : SLBlock4PreS 2 dsNMulBlock1 r2 im1 [] ∧
              evalSLBlock4S dsNMulBlock1 r2 im1 [] = (rM1, im1, [],
                [(0x0c2c#32, none, .pure), (0x0c30#32, none, .pure), (0x0c34#32, none, .pure),
                 (0x0c38#32, none, .pure), (0x0c3c#32, none, .pure),
                   (0x0c3e#32, none, .pure)]) := by
            let m1 := { r2 with a4 := h2Out.u * h1Out.u }
            let m2 := { r2 with a4 := h2Out.u * h1Out.u, gp := h2Out.v * h1Out.q }
            let m3 :=
              { r2 with
                a4 := h2Out.u * h1Out.u, gp := h2Out.v * h1Out.q,
                tp := h2Out.u * h1Out.v }
            let m4 :=
              { r2 with
                a4 := h2Out.u * h1Out.u, gp := h2Out.v * h1Out.q,
                tp := h2Out.u * h1Out.v, a1 := h2Out.v * h1Out.r }
            let m5 :=
              { r2 with
                a4 := uNew, gp := h2Out.v * h1Out.q, tp := h2Out.u * h1Out.v,
                a1 := h2Out.v * h1Out.r }
            unfold dsNMulBlock1
            refine slBlock4S_step_eval trivial (r1 := m1)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set,
                  m1]; rw [show r2.a3 = h2Out.u from h2u, show r2.x26 = h1Out.u from h2x26]) ?_
            refine slBlock4S_step_eval trivial (r1 := m2)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, m1,
                  m2]; rw [show r2.s0 = h2Out.v from h2v, show r2.t0 = h1Out.q from h2t0]) ?_
            refine slBlock4S_step_eval trivial (r1 := m3)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, m2, m1,
                  m3]; rw [show r2.a3 = h2Out.u from h2u, show r2.x27 = h1Out.v from h2x27]) ?_
            refine slBlock4S_step_eval trivial (r1 := m4)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, m3, m2, m1,
                  m4]; rw [show r2.s0 = h2Out.v from h2v, show r2.t1 = h1Out.r from h2t1]) ?_
            refine slBlock4S_step_eval trivial (r1 := m5)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, m4, m3, m2, m1, m5,
                  uNew]) ?_
            refine slBlock4S_step_eval trivial (r1 := rM1)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, m5, m4, m3, m2, m1, rM1,
                  vNew]) ?_
            exact ⟨trivial, rfl⟩
          have hm1 := slBlock4S_exec hc.1.1.1.2 h2L hm1Both.1 hm1Both.2
          have heM1 : slBlockEndPc 0x0c2c dsNMulBlock1 = 0x0c40 := rfl
          rw [heM1] at hm1
          let qNew := h2Out.r * h1Out.q + h2Out.q * h1Out.u
          let rNew := h2Out.r * h1Out.r + h2Out.q * h1Out.v
          let rM2 := { r2 with
            a4 := uNew, tp := vNew,
            gp := h2Out.q * h1Out.v, t1 := rNew, a1 := h2Out.q * h1Out.u, t0 := qNew }
          have hm2Both : SLBlock4PreS 2 dsNMulBlock2 rM1 im1 [] ∧
              evalSLBlock4S dsNMulBlock2 rM1 im1 [] = (rM2, im1, [],
                [(0x0c40#32, none, .pure), (0x0c44#32, none, .pure), (0x0c48#32, none, .pure),
                 (0x0c4c#32, none, .pure), (0x0c50#32, none, .pure),
                   (0x0c52#32, none, .pure)]) := by
            let n1 :=
              { r2 with
                a4 := uNew, tp := vNew, a1 := h2Out.v * h1Out.r,
                gp := h2Out.q * h1Out.v }
            let n2 :=
              { r2 with
                a4 := uNew, tp := vNew, a1 := h2Out.v * h1Out.r,
                gp := h2Out.q * h1Out.v, t1 := h2Out.r * h1Out.r }
            let n3 :=
              { r2 with
                a4 := uNew, tp := vNew, gp := h2Out.q * h1Out.v,
                t1 := h2Out.r * h1Out.r, a1 := h2Out.q * h1Out.u }
            let n4 :=
              { r2 with
                a4 := uNew, tp := vNew, gp := h2Out.q * h1Out.v,
                t1 := h2Out.r * h1Out.r, a1 := h2Out.q * h1Out.u, t0 := h2Out.r * h1Out.q }
            let n5 :=
              { r2 with
                a4 := uNew, tp := vNew, gp := h2Out.q * h1Out.v, t1 := rNew,
                a1 := h2Out.q * h1Out.u, t0 := h2Out.r * h1Out.q }
            unfold dsNMulBlock2
            refine slBlock4S_step_eval trivial (r1 := n1)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, rM1,
                  n1]; rw [show r2.a5 = h2Out.q from h2q, show r2.x27 = h1Out.v from h2x27]) ?_
            refine slBlock4S_step_eval trivial (r1 := n2)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, n1,
                  n2]; rw [show r2.s1 = h2Out.r from h2r, show r2.t1 = h1Out.r from h2t1]) ?_
            refine slBlock4S_step_eval trivial (r1 := n3)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, n2,
                  n3]; rw [show r2.a5 = h2Out.q from h2q, show r2.x26 = h1Out.u from h2x26]) ?_
            refine slBlock4S_step_eval trivial (r1 := n4)
              (by
                dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, n3,
                  n4]; rw [show r2.s1 = h2Out.r from h2r, show r2.t0 = h1Out.q from h2t0]) ?_
            refine slBlock4S_step_eval trivial (r1 := n5)
              (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, n4, n5, rNew]) ?_
            refine slBlock4S_step_eval trivial (r1 := rM2)
              (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, n5, rM2, qNew]) ?_
            exact ⟨trivial, rfl⟩
          have hm2 := slBlock4S_exec hc.1.1.2 h2L hm2Both.1 hm2Both.2
          have heM2 : slBlockEndPc 0x0c40 dsNMulBlock2 = 0x0c54 := rfl
          rw [heM2] at hm2
          let rE := { r2 with
            a4 := uNew, tp := vNew, gp := h2Out.q * h1Out.v, t1 := rNew,
            a1 := h2Out.q * h1Out.u, t0 := qNew, s0 := uNew, s1 := vNew, ra := ra, sp := sp0 }
          have hReadRa : im1.readWord (sp1.extractLsb' 2 10) = ra :=
            WordMem.readWord_writeWord_same _ _ _
          have hepi := slBlock4S_exec hc.1.2 (r := rM2) (r' := rE) (im := im1) (im' := im1)
            (pops := []) (pops' := [])
            (tr := [(0x0c54#32, none, .pure), (0x0c56#32, none, .pure),
                    (0x0c58#32, some (false, sp1, 4), .pure), (0x0c5a#32, none, .pure)]) h2L
            (by
              dsimp only [dsNEpiBlock, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
                evalImmOp4, SRegs.get, SRegs.set, rM2]
              have h2sp' : r2.sp = sp1 := h2sp
              simp only [h2sp', hz64, BitVec.add_zero]
              exact ⟨trivial, trivial, hsp1.2, trivial, trivial⟩)
            (by
              dsimp only [dsNEpiBlock, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
                SRegs.get, SRegs.set, rE, rM2]
              have h2sp' : r2.sp = sp1 := h2sp
              simp only [h2sp', hz64, BitVec.add_zero, BitVec.zero_add, hReadRa, hspAdd])
          have heE : slBlockEndPc 0x0c54 dsNEpiBlock = 0x0c5c := rfl
          rw [heE] at hepi
          have hret := retS_exec hc.2 rE im1 h2L
          refine (((hm1.1.trans hm2.1).trans hepi.1).trans hret).conseq
            (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc2Eq.symm, him'⟩)
            fun c' im' ⟨hc', him'⟩ => by
              rw [hc', him']
              exact ⟨rfl, h2L, rfl, rfl, rfl, rfl, rfl, h2m, rfl, rfl, rfl, rfl⟩
      have hcomb := ((hmid.1.trans hjal2).trans (hhalf2.conseq (fun _ _ h => h)
        fun _ _ h_pt => by
          rcases h_pt with ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10, h11, h12, _, h14, h15, h16, _,
            h18, h19⟩
          exact ⟨h1, h2, h3, h4, by simpa using h5, h6, h9, h10, h11, h12, h14.trans h1sp,
            h15, h16, h18, h19⟩)).trans hMulEpi
      exact hcomb.conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc1Eq.symm, him'⟩) (fun _ _ h => h)
  have hall := ((hpro.1.trans hjal1).trans (hhalf1.conseq (fun _ _ h => h)
    fun _ _ h_pt => by
      rcases h_pt with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, h17, _,
        _⟩
      exact ⟨h1, h2, h3, h4, by simpa using h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h17.trans ht2⟩)).trans hTail1
  have htr : ((([(0x0c1c#32, none, .pure), (0x0c1e#32, some (true, sp1, 4), .pure)] ++
      [(0x0c20#32, none, .pure)]) ++ divstepsSwarHalfC2Trace 3) ++
      ([(0x0c22#32, none, .pure), (0x0c24#32, none, .pure),
        (0x0c26#32, none, .pure), (0x0c28#32, none, .pure),
        (0x0c2a#32, none, .pure)] ++ divstepsSwarHalfC2Trace 3 ++
       [(0x0c2c#32, none, .pure), (0x0c30#32, none, .pure), (0x0c34#32, none, .pure),
        (0x0c38#32, none, .pure), (0x0c3c#32, none, .pure), (0x0c3e#32, none, .pure),
        (0x0c40#32, none, .pure), (0x0c44#32, none, .pure), (0x0c48#32, none, .pure),
        (0x0c4c#32, none, .pure), (0x0c50#32, none, .pure), (0x0c52#32, none, .pure),
        (0x0c54#32, none, .pure), (0x0c56#32, none, .pure),
        (0x0c58#32, some (false, sp1, 4), .pure), (0x0c5a#32, none, .pure),
        (0x0c5c#32, none, .pure)])) = divstepsNC2Trace sp0 := by
    simp only [divstepsNC2Trace, sp1, List.append_assoc, List.cons_append, List.nil_append]
  rw [htr] at hall
  obtain ⟨s30, hs30Eq⟩ : ∃ v, mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = v := ⟨_, rfl⟩
  have hMath := divstepsSwar30_math m f g f0 g0 hmB hf0 hg0 h1Out h2Out s30 hh1OutEq hh2OutEq hs30Eq
  have hImAgr : imemAgreeOutside im₀ im1 (sp1.toNat / 4) (sp1.toNat / 4 + 1) := by
    intro w hw1024 hwOut
    have hidx : sp1.extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
      simp only [Nat.shiftRight_eq_div_pow]
    rw [show im1 = im₀.writeWord (sp1.extractLsb' 2 10) ra from rfl, hidx]
    have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (sp1.toNat / 4) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
        Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 < 2 ^ 10)] at h1
      omega
    exact imemReadWord_writeWord_ne _ hne.symm _
  refine hall.conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc0Eq.symm, him'⟩)
    fun c' im' h_pt => ?_
  rcases h_pt with ⟨himEq, hL', hnt', hnp', hpc', hsp', hra', hm', hs0', hs1', ht0', ht1'⟩
  subst himEq
  rw [hs30Eq]
  rw [hMath.1] at hm'
  rw [hMath.2.1] at hs0'
  rw [hMath.2.2.1] at hs1'
  rw [hMath.2.2.2.1] at ht0'
  rw [hMath.2.2.2.2.1] at ht1'
  refine ⟨hL', hnt', hnp', hpc', hsp', hra', hm', hs0', hs1', ht0', ht1',
    by rw [hs0']; exact hMath.2.2.2.2.2.1,
    by rw [hs1']; exact hMath.2.2.2.2.2.2.1,
    by rw [ht0']; exact hMath.2.2.2.2.2.2.2.1,
    by rw [ht1']; exact hMath.2.2.2.2.2.2.2.2.1,
    by rw [hs0', hs1']; exact hMath.2.2.2.2.2.2.2.2.2.1,
    by rw [ht0', ht1']; exact hMath.2.2.2.2.2.2.2.2.2.2, hImAgr⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
