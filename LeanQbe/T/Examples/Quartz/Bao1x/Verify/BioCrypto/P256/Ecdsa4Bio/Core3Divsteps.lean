/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23IoKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
import Kraken.RISCV.Regs

/-!
# Core 3 SafeGCD Subroutines (`Ecdsa4Bio.Core3SafeGcdSubrs`)

Verifies ALL 5 pure RV32IMC SafeGCD subroutines of `p256_4core_c3` (`0x05e4 .. 0x07d4`):
1. `divsteps_swar_15` (`0x05e4 .. 0x068a`): 2×-unrolled 15-step SWAR `divstep2` + unpack
`(u,v,q,r)`.
2. `divsteps_n` (`0x068c .. 0x06cc`): 2× `divsteps_swar_15` + 2×2 matrix composition (`30`
divsteps).
3. `sg_limb0` (`0x06d0 .. 0x0706`): BLEP-001-safe 2-limb `((s0*f + s1*g) >> 30)[0]`.
4. `sg_update_fg` (`0x0708 .. 0x0798`): shrinking-limb `t1`-word signed multiply-shift
(`out[0..t1]`).
5. `init_p_9` (`0x079c .. 0x07ba`) & `init_n_9` (`0x07bc .. 0x07d4`): 9-word `p256` & `n256` init.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_sg {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem bv32_ne_zero_sg {m : Nat} (h1 : 0 < m) (h2 : m < 2 ^ 32) :
    BitVec.ofNat 32 m ≠ 0#32 := fun heq => by
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.toNat_zero] at this; omega

/-! ## 1. `divsteps_swar_15` (`0x05e4..0x068a`) & `divsteps_n` (`0x068c..0x06cc`) -/

/-- Single SWAR `divstep2` step matching `0x05ec..0x0624` (and `0x062c..0x0664`). -/
noncomputable def divstepSwarStep (d f g uv qr : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let m := (g <<< 31).sshiftRight 31
  let c := (d.sshiftRight 31) &&& m
  let d' := (d ^^^ c) + (-1 : Int64).toBitVec.setWidth 32
  let a5 := ((uv &&& m) ^^^ c) - c
  let a3 := ((m &&& f) ^^^ c) - c
  let f' := f ^^^ ((f ^^^ g) &&& c)
  let g' := (g + a3).sshiftRight 1
  let uv' := (uv ^^^ ((uv ^^^ qr) &&& c)) <<< 1
  let qr' := qr + a5
  (d', f', g', uv', qr')

noncomputable def divstepSwarIter : Nat → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
  BitVec 32 →
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  | 0, d, f, g, uv, qr => (d, f, g, uv, qr)
  | n + 1, d, f, g, uv, qr =>
      let (d', f', g', uv', qr') := divstepSwarStep d f g uv qr
      divstepSwarIter n d' f' g' uv' qr'

noncomputable def divsteps15Unpack
  (uv qr : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a4 : BitVec 32 := 0x6000#32
  let a5 : BitVec 32 := 0x60000000#32
  let u := (((uv + a4) <<< 16) >>> 16) - a4
  let v := (((uv - u) + a5) >>> 16) - a4
  let q := (qr <<< 16).sshiftRight 16
  let r := (qr - q).sshiftRight 16
  (u, v, q, r)

private theorem divstepSwarIter_succ (m : Nat) (d f g uv qr : BitVec 32)
    {d1 f1 g1 uv1 qr1 : BitVec 32}
    (hs : divstepSwarStep d f g uv qr = (d1, f1, g1, uv1, qr1)) :
    divstepSwarIter (m + 1) d f g uv qr = divstepSwarIter m d1 f1 g1 uv1 qr1 := by
  change (match divstepSwarStep d f g uv qr with
    | (d', f', g', uv', qr') => divstepSwarIter m d' f' g' uv' qr') = _
  rw [hs]

private theorem divstepSwarIter_add2 (k : Nat) (d f g uv qr : BitVec 32)
    {d1 f1 g1 uv1 qr1 d2 f2 g2 uv2 qr2 : BitVec 32}
    (hs1 : divstepSwarStep d f g uv qr = (d1, f1, g1, uv1, qr1))
    (hs2 : divstepSwarStep d1 f1 g1 uv1 qr1 = (d2, f2, g2, uv2, qr2)) :
    divstepSwarIter (2 * (k + 1)) d f g uv qr = divstepSwarIter (2 * k) d2 f2 g2 uv2 qr2 := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    divstepSwarIter_succ (2 * k + 1) d f g uv qr hs1,
    divstepSwarIter_succ (2 * k) d1 f1 g1 uv1 qr1 hs2]

noncomputable def divsteps15Swar (d f g : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (d', f', g', uv, qr) := divstepSwarIter 15 d f g 1#32 0x10000#32
  let (u, v, q, r) := divsteps15Unpack uv qr
  (d', f', g', u, v, q, r)

noncomputable def divstepsNSwar (d f g : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (d1, f1, g1, u1, v1, q1, r1) := divsteps15Swar d f g
  let (d2, _, _, u2, v2, q2, r2) := divsteps15Swar d1 f1 g1
  (d2, u2 * u1 + v2 * q1, u2 * v1 + v2 * r1, r2 * q1 + q2 * u1, r2 * r1 + q2 * v1)

noncomputable def ds15InitBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .s0 .x0 (.int64 1)⟩), (2, ⟨.LUI .gp (.int64 16)⟩)
  , (2, ⟨.ADDI .tp .x0 (.int64 8)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def ds15StepA : List (Nat × Instr) :=
  [ (4, ⟨.SLLI .a3 .a2 31⟩), (4, ⟨.SRAI .a4 .a0 31⟩)
  , (2, ⟨.SRAI .a3 .a3 31⟩), (2, ⟨.AND .a4 .a4 .a3⟩)
  , (2, ⟨.XOR .a0 .a0 .a4⟩), (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩)
  , (4, ⟨.AND .a5 .s0 .a3⟩), (2, ⟨.AND .a3 .a3 .a1⟩)
  , (2, ⟨.XOR .a3 .a3 .a4⟩), (2, ⟨.SUB .a3 .a3 .a4⟩)
  , (2, ⟨.XOR .a5 .a5 .a4⟩) ]

noncomputable def ds15StepB : List (Nat × Instr) :=
  [ (4, ⟨.XOR .s1 .a1 .a2⟩)
  , (2, ⟨.AND .s1 .s1 .a4⟩), (2, ⟨.XOR .a1 .a1 .s1⟩)
  , (2, ⟨.ADD .a2 .a2 .a3⟩), (2, ⟨.SRAI .a2 .a2 1⟩)
  , (4, ⟨.SUB .a5 .a5 .a4⟩), (4, ⟨.XOR .a3 .s0 .gp⟩)
  , (2, ⟨.AND .a3 .a3 .a4⟩), (2, ⟨.XOR .s0 .s0 .a3⟩)
  , (2, ⟨.ADD .gp .gp .a5⟩), (2, ⟨.SLLI .s0 .s0 1⟩) ]

noncomputable def ds15StepBody : List (Nat × Instr) := ds15StepA ++ ds15StepB

noncomputable def ds15UnpackBody : List (Nat × Instr) :=
  [ (4, ⟨.LUI .a5 (.int64 393216)⟩), (2, ⟨.LUI .a4 (.int64 6)⟩)
  , (4, ⟨.ADD .a3 .s0 .a4⟩), (2, ⟨.SLLI .a3 .a3 16⟩)
  , (2, ⟨.SRLI .a3 .a3 16⟩), (2, ⟨.SUB .a3 .a3 .a4⟩)
  , (2, ⟨.SUB .s0 .s0 .a3⟩), (2, ⟨.ADD .s0 .s0 .a5⟩)
  , (2, ⟨.SRLI .s0 .s0 16⟩), (2, ⟨.SUB .s0 .s0 .a4⟩)
  , (2, ⟨.ADD .a5 .x0 .gp⟩), (2, ⟨.SLLI .a5 .a5 16⟩)
  , (2, ⟨.SRAI .a5 .a5 16⟩), (4, ⟨.SUB .s1 .gp .a5⟩)
  , (2, ⟨.SRAI .s1 .s1 16⟩) ]

noncomputable def ds15PairPcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 758) ds15StepBody ++
  [BitVec.ofNat 32 (2 * 786), BitVec.ofNat 32 (2 * 788)] ++
  blockPcs 0#32 (2 * 790) ds15StepBody ++ [BitVec.ofNat 32 (2 * 818)]

noncomputable def ds15Pcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 754) ds15InitBody ++
  (List.replicate 7 ds15PairPcs).flatten ++
  blockPcs 0#32 (2 * 758) ds15StepBody ++
  [BitVec.ofNat 32 (2 * 786), BitVec.ofNat 32 (2 * 788)] ++
  blockPcs 0#32 (2 * 819) ds15UnpackBody ++ [BitVec.ofNat 32 (2 * 837)]

noncomputable def dsNProlBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-16))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩) ]

noncomputable def dsNSaveBody : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x26 .x0 .a3⟩), (2, ⟨.ADD .x27 .x0 .s0⟩)
  , (2, ⟨.ADD .t0 .x0 .a5⟩), (2, ⟨.ADD .t1 .x0 .s1⟩) ]

noncomputable def dsNCompBody : List (Nat × Instr) :=
  [ (4, ⟨.MUL .a4 .a3 .x26⟩), (4, ⟨.MUL .gp .s0 .t0⟩)
  , (4, ⟨.MUL .tp .a3 .x27⟩), (4, ⟨.MUL .a1 .s0 .t1⟩)
  , (2, ⟨.ADD .a4 .a4 .gp⟩), (2, ⟨.ADD .tp .tp .a1⟩)
  , (4, ⟨.MUL .gp .a5 .x27⟩), (4, ⟨.MUL .t1 .s1 .t1⟩)
  , (4, ⟨.MUL .a1 .a5 .x26⟩), (4, ⟨.MUL .t0 .s1 .t0⟩)
  , (2, ⟨.ADD .t1 .t1 .gp⟩), (2, ⟨.ADD .t0 .t0 .a1⟩)
  , (2, ⟨.ADD .s0 .x0 .a4⟩), (2, ⟨.ADD .s1 .x0 .tp⟩)
  , (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 16)⟩) ]

noncomputable def dsNPcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 838) dsNProlBody ++ [BitVec.ofNat 32 (2 * 840)] ++ ds15Pcs ++
  blockPcs 0#32 (2 * 841) dsNSaveBody ++ [BitVec.ofNat 32 (2 * 845)] ++ ds15Pcs ++
  blockPcs 0#32 (2 * 846) dsNCompBody ++ [BitVec.ofNat 32 (2 * 870)]

private theorem c3_ds_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 754) ds15InitBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 758) ds15StepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 786)
      [(4, ⟨.ADDI .tp .tp (.int64 (-1))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 788)
      [(4, ⟨.BEQ .tp .x0 (.int64 62)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 790) ds15StepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 818)
      [(2, ⟨.JAL .x0 (.int64 (-120))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 819) ds15UnpackBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 837)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 838) dsNProlBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 840)
      [(2, ⟨.JAL .ra (.int64 (-172))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 841) dsNSaveBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 845)
      [(2, ⟨.JAL .ra (.int64 (-182))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 846) dsNCompBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 870)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem c3_ds15StepAB_ok {h0 : Nat} (hh0 : h0 = 758 ∨ h0 = 790) :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop h0) ds15StepA = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop (h0 + 14)) ds15StepB = true := by
  rcases hh0 with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

private theorem ds15Step_io {h0 : Nat} {d f g uv qr cnt sp ra x26 x27 t0 t1 : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hh0 : h0 = 758 ∨ h0 = 790)
    (ha0 : ks₀.data.regs.get .a0 = d) (ha1 : ks₀.data.regs.get .a1 = f)
    (ha2 : ks₀.data.regs.get .a2 = g) (hs0 : ks₀.data.regs.get .s0 = uv)
    (hgp : ks₀.data.regs.get .gp = qr) (htp : ks₀.data.regs.get .tp = cnt)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hx26 : ks₀.data.regs.get .x26 = x26) (hx27 : ks₀.data.regs.get .x27 = x27)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = t1) :
    let (d', f', g', uv', qr') := divstepSwarStep d f g uv qr
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (blockPcs 0#32 (2 * h0) ds15StepBody).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (blockPcs 0#32 (2 * h0) ds15StepBody)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (h0 + 28)) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = d' ∧ ks'.data.regs.get .a1 = f' ∧
      ks'.data.regs.get .a2 = g' ∧ ks'.data.regs.get .s0 = uv' ∧
      ks'.data.regs.get .gp = qr' ∧ ks'.data.regs.get .tp = cnt ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧ ks'.data.regs.get .x27 = x27 ∧
      ks'.data.regs.get .t0 = t0 ∧ ks'.data.regs.get .t1 = t1 ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  let m := (g <<< 31).sshiftRight 31
  let c := (d.sshiftRight 31) &&& m
  let d' := (d ^^^ c) + (-1 : Int64).toBitVec.setWidth 32
  let a5_1 := uv &&& m; let a3_1 := m &&& f; let a3_2 := a3_1 ^^^ c; let a3_3 := a3_2 - c
  let a5_2 := a5_1 ^^^ c; let s1_1 := f ^^^ g; let s1_2 := s1_1 &&& c; let f' := f ^^^ s1_2
  let g1 := g + a3_3; let g' := g1.sshiftRight 1; let a5_3 := a5_2 - c
  let a3_4 := uv ^^^ qr; let a3_5 := a3_4 &&& c; let uv1 := uv ^^^ a3_5
  let qr' := qr + a5_3; let uv' := uv1 <<< 1
  have hChkSplit := c3_ds15StepAB_ok hh0
  obtain ⟨cA, shA, ksA, hEA, hRA, ⟨hpcA, hdmA, ha0A, ha1A, ha2A, ha3A, ha4A, ha5A, hs0A, hgpA,
      htpA, hspA, hraA, hx26A, hx27A, ht0A, ht1A⟩, _, hoffA⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ hChkSplit.1 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 14)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = d' ∧ ms.data.regs.get .a1 = f ∧ ms.data.regs.get .a2 = g ∧
      ms.data.regs.get .a3 = a3_3 ∧ ms.data.regs.get .a4 = c ∧ ms.data.regs.get .a5 = a5_2 ∧
      ms.data.regs.get .s0 = uv ∧ ms.data.regs.get .gp = qr ∧ ms.data.regs.get .tp = cnt ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26 ∧
      ms.data.regs.get .x27 = x27 ∧ ms.data.regs.get .t0 = t0 ∧ ms.data.regs.get .t1 = t1) (by
      unfold ds15StepA
      refine sl_slli (v := g <<< 31) (by decide) (by rw [ha2]) fun q1 hq1 => ?_
      refine sl_srai (v := d.sshiftRight 31) (by decide)
        (by rw [hq1]; rget_simp; rw [ha0]) fun q2 hq2 => ?_
      refine sl_srai (v := m) (by decide) (by rw [hq2, hq1]; rget_simp; rfl) fun q3 hq3 => ?_
      refine sl_and (v := c) (by rw [hq3, hq2]; rget_simp; rfl) fun q4 hq4 => ?_
      refine sl_xor (v := d ^^^ c) (by rw [hq4, hq3, hq2, hq1]; rget_simp; rw [ha0]) fun q5 hq5 =>
        ?_
      refine sl_addi (v := d') (by rw [hq5]; rget_simp; rfl) fun q6 hq6 => ?_
      refine sl_and (v := a5_1)
        (by rw [hq6, hq5, hq4, hq3]; rget_simp; rw [hq2, hq1]; rget_simp; rw [hs0]) fun q7 hq7 => ?_
      refine sl_and (v := a3_1)
        (by
          rw [hq7, hq6, hq5, hq4, hq3]; rget_simp; rw [hq2,
            hq1]; rget_simp; rw [ha1]) fun q8 hq8 => ?_
      refine sl_xor (v := a3_2) (by rw [hq8, hq7, hq6, hq5, hq4]; rget_simp; rfl) fun q9 hq9 => ?_
      refine sl_sub (v := a3_3)
        (by rw [hq9, hq8, hq7, hq6, hq5, hq4]; rget_simp; rfl) fun q10 hq10 => ?_
      refine sl_xor (v := a5_2)
        (by rw [hq10, hq9, hq8, hq7, hq6, hq5, hq4]; rget_simp; rfl) fun q11 hq11 => ?_
      have hK : ∀ r : Reg, r ≠ .a0 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
        q11.get r = ks₀.data.regs.get r :=
        fun r n0 n3 n4 n5 => by
          rw [hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]
          simp only [RegFile.get_set_of_ne _ n5.symm, RegFile.get_set_of_ne _ n3.symm,
            RegFile.get_set_of_ne _ n0.symm, RegFile.get_set_of_ne _ n4.symm]
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg (by omega), rfl,
        by rw [hq11, hq10, hq9, hq8, hq7, hq6]; rget_simp,
        by rw [hK .a1 (by decide) (by decide) (by decide) (by decide), ha1],
        by rw [hK .a2 (by decide) (by decide) (by decide) (by decide), ha2],
        by rw [hq11, hq10]; rget_simp,
        by rw [hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4]; rget_simp,
        by rw [hq11]; rget_simp,
        by rw [hK .s0 (by decide) (by decide) (by decide) (by decide), hs0],
        by rw [hK .gp (by decide) (by decide) (by decide) (by decide), hgp],
        by rw [hK .tp (by decide) (by decide) (by decide) (by decide), htp],
        by rw [hK .sp (by decide) (by decide) (by decide) (by decide), hsp],
        by rw [hK .ra (by decide) (by decide) (by decide) (by decide), hra],
        by rw [hK .x26 (by decide) (by decide) (by decide) (by decide), hx26],
        by rw [hK .x27 (by decide) (by decide) (by decide) (by decide), hx27],
        by rw [hK .t0 (by decide) (by decide) (by decide) (by decide), ht0],
        by rw [hK .t1 (by decide) (by decide) (by decide) (by decide), ht1]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hflA⟩ := coreIoExec_comm_nil hEA
  have hlocA : BioLocalSramDom ksA.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdmA])
  obtain ⟨c1, sh1, ks1, hEB, hR1,
    ⟨hpc1, hdm1, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩, _, hoffB⟩ :=
    step_pureSL hRA hlocA hpcA hChkSplit.2 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 28)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = d' ∧ ms.data.regs.get .a1 = f' ∧
      ms.data.regs.get .a2 = g' ∧ ms.data.regs.get .s0 = uv' ∧
      ms.data.regs.get .gp = qr' ∧ ms.data.regs.get .tp = cnt ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .x26 = x26 ∧ ms.data.regs.get .x27 = x27 ∧
      ms.data.regs.get .t0 = t0 ∧ ms.data.regs.get .t1 = t1) (by
      unfold ds15StepB
      refine sl_xor (v := s1_1) (by rw [ha1A, ha2A]) fun q1 hq1 => ?_
      refine sl_and (v := s1_2) (by rw [hq1]; rget_simp; rw [ha4A]) fun q2 hq2 => ?_
      refine sl_xor (v := f') (by rw [hq2, hq1]; rget_simp; rw [ha1A]) fun q3 hq3 => ?_
      refine sl_add (v := g1) (by rw [hq3, hq2, hq1]; rget_simp; rw [ha2A, ha3A]) fun q4 hq4 => ?_
      refine sl_srai (v := g') (by decide) (by rw [hq4]; rget_simp; rfl) fun q5 hq5 => ?_
      refine sl_sub (v := a5_3)
        (by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [ha5A, ha4A]) fun q6 hq6 => ?_
      refine sl_xor (v := a3_4)
        (by rw [hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hs0A, hgpA]) fun q7 hq7 => ?_
      refine sl_and (v := a3_5)
        (by rw [hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [ha4A]) fun q8 hq8 => ?_
      refine sl_xor (v := uv1)
        (by rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hs0A]) fun q9 hq9 => ?_
      refine sl_add (v := qr')
        (by
          rw [hq9, hq8, hq7, hq6]; rget_simp; rw [hq5, hq4, hq3, hq2,
            hq1]; rget_simp; rw [hgpA]) fun q10 hq10 => ?_
      refine sl_slli (v := uv') (by decide) (by rw [hq10, hq9]; rget_simp; rfl) fun q11 hq11 => ?_
      have hK : ∀ r : Reg, r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .s1 → r ≠ .gp →
          q11.get r = ksA.data.regs.get r := fun r n1 n2 n3 n5 n6 n7 n8 => by
        rw [hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]
        simp only [RegFile.get_set_of_ne _ n6.symm, RegFile.get_set_of_ne _ n8.symm,
          RegFile.get_set_of_ne _ n3.symm, RegFile.get_set_of_ne _ n5.symm,
          RegFile.get_set_of_ne _ n2.symm, RegFile.get_set_of_ne _ n1.symm,
          RegFile.get_set_of_ne _ n7.symm]
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg (by omega), hdmA,
        by rw [hK .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), ha0A],
        by rw [hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3]; rget_simp,
        by rw [hq11, hq10, hq9, hq8, hq7, hq6, hq5]; rget_simp,
        by rw [hq11]; rget_simp,
        by rw [hq11, hq10]; rget_simp,
        by rw [hK .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), htpA],
        by rw [hK .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hspA],
        by rw [hK .ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hraA],
        by rw [hK .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx26A],
        by rw [hK .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx27A],
        by rw [hK .t0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), ht0A],
        by rw [hK .t1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), ht1A]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have hPcsEq : blockPcs 0#32 (2 * h0) ds15StepA ++ blockPcs 0#32 (2 * (h0 + 14)) ds15StepB =
      blockPcs 0#32 (2 * h0) ds15StepBody := by
    rcases hh0 with rfl | rfl <;> decide
  have hE1 := coreIoExec_chain_nilR hEA hEB
  exact ⟨c1, sh1, ks1, fun clks hlen =>
    coreIoExec_castPcs (hE1 clks (by rw [hPcsEq]; exact hlen)) hPcsEq,
    hR1, hpc1, hdm1, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
    bioOffDmemPreserved_trans'' (by intro a; rw [hdmA]) hflA hoffA hoffB⟩

private theorem ds15Pairs_io (n : Nat) (hn : n ≤ 7)
    {d f g uv qr sp ra x26 x27 t0 t1 : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 758))
    (ha0 : ks₀.data.regs.get .a0 = d) (ha1 : ks₀.data.regs.get .a1 = f)
    (ha2 : ks₀.data.regs.get .a2 = g) (hs0 : ks₀.data.regs.get .s0 = uv)
    (hgp : ks₀.data.regs.get .gp = qr) (htp : ks₀.data.regs.get .tp = BitVec.ofNat 32 (n + 1))
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hx26 : ks₀.data.regs.get .x26 = x26) (hx27 : ks₀.data.regs.get .x27 = x27)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = t1) :
    let (d', f', g', uv', qr') := divstepSwarIter (2 * n) d f g uv qr
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = ((List.replicate n ds15PairPcs).flatten).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (List.replicate n ds15PairPcs).flatten) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 758) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = d' ∧ ks'.data.regs.get .a1 = f' ∧
      ks'.data.regs.get .a2 = g' ∧ ks'.data.regs.get .s0 = uv' ∧
      ks'.data.regs.get .gp = qr' ∧ ks'.data.regs.get .tp = 1#32 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧ ks'.data.regs.get .x27 = x27 ∧
      ks'.data.regs.get .t0 = t0 ∧ ks'.data.regs.get .t1 = t1 ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  induction n generalizing d f g uv qr core₀ shared₀ ks₀ with
  | zero =>
    exact ⟨core₀, shared₀, ks₀, fun clks hlen => by
      cases clks with
      | nil => exact CoreIoExec.refl 3 core₀ shared₀
      | cons _ _ => simp at hlen,
      hrel₀, hpc₀, rfl, ha0, ha1, ha2, hs0, hgp, htp, hsp, hra, hx26, hx27, ht0, ht1,
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨_, cStep1, cDec, cBeq, cStep2, cJmp, _, _, _, _, _, _, _, _⟩ := c3_ds_chks
    rcases hs1 : divstepSwarStep d f g uv qr with ⟨d1, f1, g1, uv1, qr1⟩
    have h1 :=
      ds15Step_io hrel₀ hlocal₀ hpc₀ (Or.inl rfl) ha0 ha1 ha2 hs0 hgp htp hsp hra hx26 hx27 ht0 ht1
    rw [hs1] at h1
    obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, r0_1, r1_1, r2_1, r3_1, r4_1, r5_1,
      r6_1, r7_1, r8_1, r9_1, r10_1, r11_1, hoff1⟩ := h1
    have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
    have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm1])
    have hdecV : BitVec.ofNat 32 (k + 1 + 1) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (k + 1) := by
      rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
        BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
    obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, hr2⟩, _, hoff2⟩ :=
      step_pureSL hR1 hloc1 (hpc1.trans (pcAt_eq_sg rfl)) cDec (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 788) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = ks1.data.regs.set .tp (BitVec.ofNat 32 (k + 1))) (by
        refine sl_addi (v := BitVec.ofNat 32 (k + 1)) (by rw [r5_1]; exact hdecV) fun q1 hq1 => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, hdm1, hq1⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
    have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm2])
    obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
      step_pureBeq hR2 hloc2 hpc2 cBeq (tgtOff := 2 * 819) (by decide) (by decide)
    have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
    have hNe0 : (BitVec.ofNat 32 (k + 1) == 0#32) = false :=
      beq_false_of_ne (bv32_ne_zero_sg (Nat.succ_pos k) (by omega))
    have hpc3' : ks3.pc = pcAt 0#32 (2 * 790) := by
      rewrite [hpc3, hr2]
      have htp2 : (ks1.data.regs.set .tp (BitVec.ofNat 32 (k + 1))).get .tp =
        BitVec.ofNat 32 (k + 1) := by rget_simp
      rewrite [htp2, RegFile.get_x0, hNe0, ite_eq_right Bool.false_ne_true]
      exact pcAt_eq_sg rfl
    have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hd3, hdm2])
    rcases hs2 : divstepSwarStep d1 f1 g1 uv1 qr1 with ⟨d2, f2, g2, uv2, qr2⟩
    have h2 := ds15Step_io (d := d1) (f := f1) (g := g1) (uv := uv1) (qr := qr1)
      (cnt := BitVec.ofNat 32 (k + 1)) (sp := sp) (ra := ra) (x26 := x26) (x27 := x27) (t0 :=
        t0) (t1 := t1)
      hR3 hloc3 hpc3' (Or.inr rfl)
      (by rw [hd3, hr2]; rget_simp; exact r0_1) (by rw [hd3, hr2]; rget_simp; exact r1_1)
      (by rw [hd3, hr2]; rget_simp; exact r2_1) (by rw [hd3, hr2]; rget_simp; exact r3_1)
      (by rw [hd3, hr2]; rget_simp; exact r4_1) (by rw [hd3, hr2]; rget_simp)
      (by rw [hd3, hr2]; rget_simp; exact r6_1) (by rw [hd3, hr2]; rget_simp; exact r7_1)
      (by rw [hd3, hr2]; rget_simp; exact r8_1) (by rw [hd3, hr2]; rget_simp; exact r9_1)
      (by rw [hd3, hr2]; rget_simp; exact r10_1) (by rw [hd3, hr2]; rget_simp; exact r11_1)
    rw [hs2] at h2
    obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hdm4, r0_4, r1_4, r2_4, r3_4, r4_4, r5_4,
      r6_4, r7_4, r8_4, r9_4, r10_4, r11_4, hoff4⟩ := h2
    have ⟨_, _, hfl4⟩ := coreIoExec_comm_nil hE4
    have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm4, hd3, hdm2])
    obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4 hloc4 (hpc4.trans (pcAt_eq_sg rfl)) cJmp (tgtOff := 2 * 758) (by decide)
        (by decide)
    have ⟨_, _, hfl5⟩ := coreIoExec_comm_nil hE5
    rw [RegFile.set_x0] at hr5
    have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm5, hdm4, hd3, hdm2])
    have hRest := ih (by omega) (d := d2) (f := f2) (g := g2) (uv := uv2) (qr := qr2)
      hR5 hloc5 hpc5
      (by rw [hr5]; exact r0_4) (by rw [hr5]; exact r1_4) (by rw [hr5]; exact r2_4)
      (by rw [hr5]; exact r3_4) (by rw [hr5]; exact r4_4) (by rw [hr5]; exact r5_4)
      (by rw [hr5]; exact r6_4) (by rw [hr5]; exact r7_4) (by rw [hr5]; exact r8_4)
      (by rw [hr5]; exact r9_4) (by rw [hr5]; exact r10_4) (by rw [hr5]; exact r11_4)
    have hIter := divstepSwarIter_add2 k d f g uv qr hs1 hs2
    rw [hIter]
    obtain ⟨cF, shF, ksF, hEF, hRF, hpcF, hdmF, f0, f1', f2', f3, f4, f5, f6, f7, f8, f9, f10, f11,
      hoffF⟩ := hRest
    have hEpair := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5
    have h786 : blockPcs 0#32 (2 * 786) [(4,
      ⟨.ADDI .tp .tp (.int64 (-1))⟩)] = [BitVec.ofNat 32 (2 * 786)] := by
      simp only [blockPcs, BitVec.zero_add]
    have hPairPcs : (((blockPcs 0#32 (2 * 758) ds15StepBody ++
        blockPcs 0#32 (2 * 786) [(4, ⟨.ADDI .tp .tp (.int64 (-1))⟩)]) ++
          [BitVec.ofNat 32 (2 * 788)]) ++
        blockPcs 0#32 (2 * 790) ds15StepBody) ++ [BitVec.ofNat 32 (2 * 818)] = ds15PairPcs := by
      rw [h786]; simp only [ds15PairPcs, List.append_assoc, List.cons_append, List.nil_append]
    have hEall := coreIoExec_chain_nilR (fun clks hlen =>
      coreIoExec_castPcs (hEpair clks (by rw [hPairPcs]; exact hlen)) hPairPcs) hEF
    have hRepFlat : ds15PairPcs ++ (List.replicate k ds15PairPcs).flatten =
        (List.replicate (k + 1) ds15PairPcs).flatten := by
      simp only [List.replicate_succ, List.flatten_cons]
    have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
        (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
        (h1 : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh₁)
        (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
        bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
    have h05 := htr (by rw [hdm4, hd3, hdm2]) (by rw [hfl4, hfl3, hfl2, hfl1])
      (htr (by rw [hd3, hdm2]) (by rw [hfl3, hfl2, hfl1])
        (htr hdm2 (by rw [hfl2, hfl1]) (htr hdm1 hfl1 hoff1 hoff2) hoff3) hoff4) hoff5
    exact ⟨cF, shF, ksF, fun clks hlen =>
        coreIoExec_castPcs (hEall clks (by rw [hRepFlat]; exact hlen)) hRepFlat,
      hRF, hpcF, by rw [hdmF, hdm5, hdm4, hd3, hdm2],
      f0, f1', f2', f3, f4, f5, f6, f7, f8, f9, f10, f11,
      htr (by rw [hdm5, hdm4, hd3, hdm2]) (by rw [hfl5, hfl4, hfl3, hfl2, hfl1]) h05 hoffF⟩

/-- **`CoreIoExec` Contract for `divsteps_swar_15` (`0x05e4 .. 0x068a`).** -/
theorem divsteps15_io {d f g sp ra x26 x27 t0 t1 : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 754))
    (hraEven : ra.getLsbD 0 = false)
    (ha0 : ks₀.data.regs.get .a0 = d) (ha1 : ks₀.data.regs.get .a1 = f)
    (ha2 : ks₀.data.regs.get .a2 = g)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hx26 : ks₀.data.regs.get .x26 = x26) (hx27 : ks₀.data.regs.get .x27 = x27)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = t1) :
    let (d', f', g', u, v, q, r) := divsteps15Swar d f g
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = ds15Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] ds15Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = d' ∧ ks'.data.regs.get .a1 = f' ∧ ks'.data.regs.get .a2 = g' ∧
      ks'.data.regs.get .a3 = u ∧ ks'.data.regs.get .s0 = v ∧
      ks'.data.regs.get .a5 = q ∧ ks'.data.regs.get .s1 = r ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧ ks'.data.regs.get .x27 = x27 ∧
      ks'.data.regs.get .t0 = t0 ∧ ks'.data.regs.get .t1 = t1 ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cInit, cStep1, cDec, cBeq, _, _, cUnp, cRet, _, _, _, _, _, _⟩ := c3_ds_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cInit (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 758) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (((ks₀.data.regs.set .s0 1#32).set .gp 0x10000#32).set .tp 8#32)) (by
      unfold ds15InitBody
      refine sl_addi (v := 1#32) (by rget_simp; rfl) fun r1 hr1' => ?_
      refine sl_lui (v := 0x10000#32) rfl fun r2 hr2' => ?_
      refine sl_addi (v := 8#32) (by rw [hr2', hr1']; rget_simp; rfl) fun r3 hr3' => ?_
      refine sl_addi (v := 0#32) (by rw [hr3', hr2', hr1']; rget_simp; rfl) fun r4 hr4' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, rfl,
        by rw [hr4', RegFile.set_x0, hr3', hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  rcases h14 : divstepSwarIter 14 d f g 1#32 0x10000#32 with ⟨d14, f14, g14, uv14, qr14⟩
  have hP := ds15Pairs_io 7 (Nat.le_refl 7) (d := d) (f := f) (g := g) (uv := 1#32) (qr :=
    0x10000#32)
    (sp := sp) (ra := ra) (x26 := x26) (x27 := x27) (t0 := t0) (t1 := t1) hR1 hloc1 hpc1
    (by rw [hr1]; rget_simp; exact ha0) (by rw [hr1]; rget_simp; exact ha1)
    (by rw [hr1]; rget_simp; exact ha2) (by rw [hr1]; rget_simp)
    (by rw [hr1]; rget_simp) (by rw [hr1]; rget_simp)
    (by rw [hr1]; rget_simp; exact hsp) (by rw [hr1]; rget_simp; exact hra)
    (by rw [hr1]; rget_simp; exact hx26) (by rw [hr1]; rget_simp; exact hx27)
    (by rw [hr1]; rget_simp; exact ht0) (by rw [hr1]; rget_simp; exact ht1)
  rw [show 2 * 7 = 14 from rfl, h14] at hP
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, r0_2, r1_2, r2_2, r3_2, r4_2, r5_2,
    r6_2, r7_2, r8_2, r9_2, r10_2, r11_2, hoff2⟩ := hP
  have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  rcases h15 : divstepSwarStep d14 f14 g14 uv14 qr14 with ⟨d15, f15, g15, uv15, qr15⟩
  have hS15 := ds15Step_io hR2 hloc2 hpc2 (Or.inl rfl) r0_2 r1_2 r2_2 r3_2 r4_2 r5_2
    r6_2 r7_2 r8_2 r9_2 r10_2 r11_2
  rw [h15] at hS15
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, r0_3, r1_3, r2_3, r3_3, r4_3, r5_3,
    r6_3, r7_3, r8_3, r9_3, r10_3, r11_3, hoff3⟩ := hS15
  have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3, hdm2, hdm1])
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hr4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (hpc3.trans (pcAt_eq_sg rfl)) cDec (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 788) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks3.data.regs.set .tp 0#32) (by
      refine sl_addi (v := 0#32) (by rw [r5_3]; decide) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, by rw [hdm3, hdm2, hdm1], hq1⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨_, _, hfl4⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, _, hoff5⟩ :=
    step_pureBeq hR4 hloc4 hpc4 cBeq (tgtOff := 2 * 819) (by decide) (by decide)
  have ⟨_, _, hfl5⟩ := coreIoExec_comm_nil hE5
  have hpc5' : ks5.pc = pcAt 0#32 (2 * 819) := by
    rw [hpc5, hr4]; rget_simp; rw [show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      ite_eq_left rfl]
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hd5, hdm4])
  rcases hUnp : divsteps15Unpack uv15 qr15 with ⟨u, v, q, r⟩
  have hUnpE : u = (((uv15 + 0x6000#32) <<< 16) >>> 16) - 0x6000#32 ∧
      v = (((uv15 - u) + 0x60000000#32) >>> 16) - 0x6000#32 ∧
      q = (qr15 <<< 16).sshiftRight 16 ∧ r = (qr15 - q).sshiftRight 16 := by
    dsimp only [divsteps15Unpack] at hUnp
    have p1 := Prod.mk.inj hUnp; have p2 := Prod.mk.inj p1.2; have p3 := Prod.mk.inj p2.2
    exact ⟨p1.1.symm, by rw [← p1.1]; exact p2.1.symm, p3.1.symm, by rw [← p3.1]; exact p3.2.symm⟩
  obtain ⟨c6, sh6, ks6, hE6, hR6,
    ⟨hpc6, hdm6, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12⟩, _, hoff6⟩ :=
    step_pureSL hR5 hloc5 hpc5' cUnp (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 837) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = d15 ∧ ms.data.regs.get .a1 = f15 ∧ ms.data.regs.get .a2 = g15 ∧
      ms.data.regs.get .a3 = u ∧ ms.data.regs.get .s0 = v ∧
      ms.data.regs.get .a5 = q ∧ ms.data.regs.get .s1 = r ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .x26 = x26 ∧ ms.data.regs.get .x27 = x27 ∧
      ms.data.regs.get .t0 = t0 ∧ ms.data.regs.get .t1 = t1) (by
      unfold ds15UnpackBody
      have hs0_5 : ks5.data.regs.get .s0 = uv15 := by rw [hd5, hr4]; rget_simp; exact r3_3
      have hgp_5 : ks5.data.regs.get .gp = qr15 := by rw [hd5, hr4]; rget_simp; exact r4_3
      refine sl_lui (v := 0x60000000#32) (by decide) fun q1 hq1 => ?_
      refine sl_lui (v := 0x6000#32) (by decide) fun q2 hq2 => ?_
      refine sl_add (v := uv15 + 0x6000#32)
        (by
          rw [hq2, hq1]; rget_simp; change ks5.data.regs.get .s0 + _ = _; rw [hs0_5]) fun q3 hq3 =>
            ?_
      refine sl_slli (v := (uv15 + 0x6000#32) <<< 16) (by decide)
        (by rw [hq3]; rget_simp) fun q4 hq4 => ?_
      refine sl_srli (v := ((uv15 + 0x6000#32) <<< 16) >>> 16) (by decide)
        (by rw [hq4]; rget_simp; rfl) fun q5 hq5 => ?_
      refine sl_sub (v := u)
        (by rw [hq5, hq4, hq3, hq2]; rget_simp; exact hUnpE.1.symm) fun q6 hq6 => ?_
      refine sl_sub (v := uv15 - u)
        (by
          rw [hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; change ks5.data.regs.get .s0 - _ = _; rw [hs0_5]) fun q7 hq7 => ?_
      refine sl_add (v := (uv15 - u) + 0x60000000#32)
        (by rw [hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp) fun q8 hq8 => ?_
      refine sl_srli (v := ((uv15 - u) + 0x60000000#32) >>> 16) (by decide)
        (by rw [hq8]; rget_simp; rfl) fun q9 hq9 => ?_
      refine sl_sub (v := v)
        (by
          rw [hq9, hq8, hq7, hq6, hq5, hq4, hq3,
            hq2]; rget_simp; exact hUnpE.2.1.symm) fun q10 hq10 => ?_
      refine sl_add (v := qr15)
        (by
          rw [hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; change ks5.data.regs.get .gp = _; exact hgp_5) fun q11 hq11 => ?_
      refine sl_slli (v := qr15 <<< 16) (by decide) (by rw [hq11]; rget_simp) fun q12 hq12 => ?_
      refine sl_srai (v := q) (by decide)
        (by rw [hq12]; rget_simp; exact hUnpE.2.2.1.symm) fun q13 hq13 => ?_
      refine sl_sub (v := qr15 - q)
        (by
          rw [hq13, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; change ks5.data.regs.get .gp - _ = _; rw [hgp_5]) fun q14 hq14 => ?_
      refine sl_srai (v := r) (by decide)
        (by rw [hq14]; rget_simp; exact hUnpE.2.2.2.symm) fun q15 hq15 => ?_
      have hKeep : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .s0 → r ≠ .s1 → r ≠ .tp →
          q15.get r = ks3.data.regs.get r := fun r n1 n2 n3 n4 n5 n6 => by
        rw [hq15, hq14, hq13, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]
        simp only [RegFile.get_set_of_ne _ n5.symm, RegFile.get_set_of_ne _ n3.symm,
          RegFile.get_set_of_ne _ n4.symm, RegFile.get_set_of_ne _ n1.symm,
          RegFile.get_set_of_ne _ n2.symm]
        change ks5.data.regs.get r = _; rw [hd5, hr4, RegFile.get_set_of_ne _ n6.symm]
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, by change ks5.data.dmem = _; rw [hd5, hdm4],
        by rw [hKeep .a0 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r0_3],
        by rw [hKeep .a1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r1_3],
        by rw [hKeep .a2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r2_3],
        by rw [hq15, hq14, hq13, hq12, hq11, hq10, hq9, hq8, hq7, hq6]; rget_simp,
        by rw [hq15, hq14, hq13, hq12, hq11, hq10]; rget_simp,
        by rw [hq15, hq14, hq13]; rget_simp,
        by rw [hq15]; rget_simp,
        by rw [hKeep .sp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r6_3],
        by rw [hKeep .ra (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r7_3],
        by rw [hKeep .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r8_3],
        by rw [hKeep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r9_3],
        by rw [hKeep .t0 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r10_3],
        by rw [hKeep .t1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), r11_3]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl6⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm6])
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hd7, _, hoff7⟩ :=
    step_pureJr hR6 hloc6 hpc6 cRet u8 hraEven
  have hSwar15 : divsteps15Swar d f g = (d15, f15, g15, u, v, q, r) := by
    have h15' : divstepSwarIter 15 d f g 1#32 0x10000#32 = (d15, f15, g15, uv15, qr15) := by
      have hcomm : ∀ n d f g uv qr, divstepSwarIter (n + 1) d f g uv qr =
          let (d', f', g', uv', qr') := divstepSwarIter n d f g uv qr
          divstepSwarStep d' f' g' uv' qr' := by
        intro n; induction n with
        | zero => intros; rfl
        | succ m ihm => intro d f g uv qr; simp only [divstepSwarIter]; exact ihm ..
      rw [hcomm 14, h14]; exact h15
    simp only [divsteps15Swar, h15', hUnp]
  rw [hSwar15]
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7
  have h786 : blockPcs 0#32 (2 * 786) [(4,
    ⟨.ADDI .tp .tp (.int64 (-1))⟩)] = [BitVec.ofNat 32 (2 * 786)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (((((blockPcs 0#32 (2 * 754) ds15InitBody ++
    (List.replicate 7 ds15PairPcs).flatten) ++
      blockPcs 0#32 (2 * 758) ds15StepBody) ++
      blockPcs 0#32 (2 * 786) [(4, ⟨.ADDI .tp .tp (.int64 (-1))⟩)]) ++
      [BitVec.ofNat 32 (2 * 788)]) ++ blockPcs 0#32 (2 * 819) ds15UnpackBody) ++
      [BitVec.ofNat 32 (2 * 837)] = ds15Pcs := by
    rw [h786]; simp only [ds15Pcs, List.append_assoc, List.cons_append, List.nil_append]
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
  have hoffAll := htr hdm6 (by rw [hfl6, hfl5, hfl4, hfl3, hfl2, hfl1])
    (htr (by rw [hd5, hdm4]) (by rw [hfl5, hfl4, hfl3, hfl2, hfl1])
      (htr hdm4 (by rw [hfl4, hfl3, hfl2, hfl1])
        (htr (by rw [hdm3, hdm2, hdm1]) (by rw [hfl3, hfl2, hfl1])
          (htr (by rw [hdm2, hdm1]) (by rw [hfl2, hfl1]) (htr hdm1 hfl1 hoff1 hoff2) hoff3)
          hoff4) hoff5) hoff6) hoff7
  exact ⟨c7, sh7, ks7, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR7, hpc7,
      by rw [hd7, hdm6], by rw [hd7]; exact u0, by rw [hd7]; exact u1, by rw [hd7]; exact u2,
    by rw [hd7]; exact u3, by rw [hd7]; exact u4, by rw [hd7]; exact u5, by rw [hd7]; exact u6,
    by rw [hd7]; exact u7, by rw [hd7]; exact u8, by rw [hd7]; exact u9, by rw [hd7]; exact u10,
    by rw [hd7]; exact u11, by rw [hd7]; exact u12, hoffAll⟩

/-- **`CoreIoExec` Contract for `divsteps_n` (`0x068c .. 0x06cc`, 30 divstep2 steps).** -/
theorem divstepsN_io {d f g sp ra oldRa : BitVec 32} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 838))
    (hspAl : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (ha0 : ks₀.data.regs.get .a0 = d) (ha1 : ks₀.data.regs.get .a1 = f)
    (ha2 : ks₀.data.regs.get .a2 = g) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp - 16#32)) ⋆ R) :
    let (d', u, v, q, r) := divstepsNSwar d f g
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = dsNPcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] dsNPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆ R) ∧
      ks'.data.regs.get .a0 = d' ∧ ks'.data.regs.get .s0 = u ∧
      ks'.data.regs.get .s1 = v ∧ ks'.data.regs.get .t0 = q ∧ ks'.data.regs.get .t1 = r ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, cProl, cJ1, cSave, cJ2, cComp, cRet⟩ := c3_ds_chks
  let sp' := sp - 16#32
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 16) := by
      dsimp only [sp']
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 16) (by decide)
  have hsp'Eq : sp + (-16 : Int64).toBitVec.setWidth 32 = sp' := by
    dsimp only [sp']
    rw [BitVec.sub_eq_add_neg]; rfl
  have hspBack : sp' + (16 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have : (-(16#32 : BitVec 32) + (16 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
    rw [this, BitVec.add_zero]
  have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
    change x + 0#32 = x; exact BitVec.add_zero x
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 840) ∧ (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆ R) ∧
      ms.data.regs = ks₀.data.regs.set .sp sp') (by
      unfold dsNProlBody
      refine sl_addi (v := sp') (by rw [hsp]; exact hsp'Eq) fun r1 hr1' => ?_
      refine sl_sw (old := UInt32.ofBitVec oldRa) (R := R)
        (by rw [hr1']; rget_simp; rw [h0Eq]; exact hmem)
        (by rw [hr1']; rget_simp; rw [h0Eq]; exact hsp'Al) fun d1 hd1 => ?_
      rw [show r1.get .sp + (0 : Int64).toBitVec.setWidth 32 =
        sp' by rw [hr1']; rget_simp; exact h0Eq _,
          show r1.get .ra = ra by rw [hr1']; rget_simp; exact hra] at hd1
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, hd1, hr1'⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJ1 (tgtOff := 2 * 754) (by decide) (by decide)
  have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm2])
  rcases hds1 : divsteps15Swar d f g with ⟨d1, f1, g1, u1, v1, q1, r1⟩
  have h1 := divsteps15_io (d := d) (f := f) (g := g) (sp := sp')
    (ra := 0#32 + BitVec.ofNat 32 (2 * 840) + 2#32)
    hR2 hloc2 hpc2 (by decide)
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha0)
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha1)
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha2)
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp)
    (by rw [hr2]; rget_simp) rfl rfl rfl rfl
  rw [hds1] at h1
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, da1, fa1, ga1, ua1, va1, qa1, ra1,
    hsp3, _, _, _, _, _, hoff3⟩ := h1
  have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm3, hdm2])
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hr4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cSave (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 845) ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs = (((ks3.data.regs.set .x26 u1).set .x27 v1).set .t0 q1).set .t1 r1) (by
      unfold dsNSaveBody
      refine sl_add (v := u1) (by rw [RegFile.get_x0, BitVec.zero_add]; exact ua1) fun q1' hq1' =>
        ?_
      refine sl_add (v := v1) (by rw [hq1']; rget_simp; exact va1) fun q2' hq2' => ?_
      refine sl_add (v := q1) (by rw [hq2', hq1']; rget_simp; exact qa1) fun q3' hq3' => ?_
      refine sl_add (v := r1) (by rw [hq3', hq2', hq1']; rget_simp; exact ra1) fun q4' hq4' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, hdm3.trans hdm2,
        by rw [hq4', hq3', hq2', hq1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl4⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJ2 (tgtOff := 2 * 754) (by decide) (by decide)
  have ⟨_, _, hfl5⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm5, hdm4])
  rcases hds2 : divsteps15Swar d1 f1 g1 with ⟨d2, f2, g2, u2, v2, q2, r2⟩
  have h2 := divsteps15_io (d := d1) (f := f1) (g := g1) (sp := sp')
    (ra := 0#32 + BitVec.ofNat 32 (2 * 845) + 2#32)
    (x26 := u1) (x27 := v1) (t0 := q1) (t1 := r1)
    hR5 hloc5 hpc5 (by decide)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp; exact da1)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp; exact fa1)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp; exact ga1)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp; exact hsp3)
    (by rw [hr5]; rget_simp)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp)
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp)
  rw [hds2] at h2
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hdm6, da2, _, _, ua2, va2, qa2, ra2,
    hsp6, _, x26_6, x27_6, t0_6, t1_6, hoff6⟩ := h2
  have ⟨_, _, hfl6⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm6, hdm5, hdm4])
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, o0, o1, o2, o3, o4, o5, o6⟩, _, hoff7⟩ :=
    step_pureSL hR6 hloc6 (by rw [hpc6]; decide) cComp (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 870) ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .a0 = d2 ∧
      ms.data.regs.get .s0 = u2 * u1 + v2 * q1 ∧ ms.data.regs.get .s1 = u2 * v1 + v2 * r1 ∧
      ms.data.regs.get .t0 = r2 * q1 + q2 * u1 ∧ ms.data.regs.get .t1 = r2 * r1 + q2 * v1 ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      unfold dsNCompBody
      refine sl_mul (v := u2 * u1) (by rw [ua2, x26_6]) fun w1 hw1 => ?_
      refine sl_mul (v := v2 * q1) (by rw [hw1]; rget_simp; rw [va2, t0_6]) fun w2 hw2 => ?_
      refine sl_mul (v := u2 * v1) (by rw [hw2, hw1]; rget_simp; rw [ua2, x27_6]) fun w3 hw3 => ?_
      refine sl_mul (v := v2 * r1) (by rw [hw3, hw2, hw1]; rget_simp; rw [va2, t1_6]) fun w4 hw4 =>
        ?_
      refine sl_add (v := u2 * u1 + v2 * q1) (by rw [hw4, hw3, hw2, hw1]; rget_simp) fun w5 hw5 =>
        ?_
      refine sl_add (v := u2 * v1 + v2 * r1) (by rw [hw5, hw4, hw3]; rget_simp) fun w6 hw6 => ?_
      refine sl_mul (v := q2 * v1)
        (by rw [hw6, hw5, hw4, hw3, hw2, hw1]; rget_simp; rw [qa2, x27_6]) fun w7 hw7 => ?_
      refine sl_mul (v := r2 * r1)
        (by rw [hw7, hw6, hw5, hw4, hw3, hw2, hw1]; rget_simp; rw [ra2, t1_6]) fun w8 hw8 => ?_
      refine sl_mul (v := q2 * u1)
        (by
          rw [hw8, hw7, hw6, hw5, hw4, hw3, hw2, hw1]; rget_simp; rw [qa2, x26_6]) fun w9 hw9 => ?_
      refine sl_mul (v := r2 * q1)
        (by
          rw [hw9, hw8, hw7, hw6, hw5, hw4, hw3, hw2, hw1]; rget_simp; rw [ra2,
            t0_6]) fun w10 hw10 => ?_
      refine sl_add (v := r2 * r1 + q2 * v1)
        (by rw [hw10, hw9, hw8, hw7]; rget_simp) fun w11 hw11 => ?_
      refine sl_add (v := r2 * q1 + q2 * u1) (by rw [hw11, hw10, hw9]; rget_simp) fun w12 hw12 => ?_
      refine sl_add (v := u2 * u1 + v2 * q1)
        (by rw [hw12, hw11, hw10, hw9, hw8, hw7, hw6, hw5]; rget_simp) fun w13 hw13 => ?_
      refine sl_add (v := u2 * v1 + v2 * r1)
        (by rw [hw13, hw12, hw11, hw10, hw9, hw8, hw7, hw6]; rget_simp) fun w14 hw14 => ?_
      have hsp14 : w14.get .sp = sp' := by
        rw [hw14, hw13, hw12, hw11, hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3, hw2,
          hw1]; rget_simp; exact hsp6
      refine sl_lw (v := ra) (R := R) (by rw [hsp14, h0Eq, hdm6, hdm5, hdm4]; exact hdm1)
        (by rw [hsp14, h0Eq]; exact hsp'Al) fun w15 hw15 => ?_
      refine sl_addi (v := sp) (by rw [hw15]; rget_simp; rw [hsp14]; exact hspBack) fun w16 hw16 =>
        ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, hdm6.trans (hdm5.trans hdm4),
        by rw [hw16, hw15, hw14, hw13, hw12, hw11, hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3, hw2,
            hw1]; rget_simp; exact da2,
        by rw [hw16, hw15, hw14, hw13]; rget_simp,
        by rw [hw16, hw15, hw14]; rget_simp,
        by rw [hw16, hw15, hw14, hw13, hw12]; rget_simp,
        by rw [hw16, hw15, hw14, hw13, hw12, hw11]; rget_simp,
        by rw [hw16]; rget_simp,
        by rw [hw16, hw15]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl7⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm7])
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hd8, _, hoff8⟩ :=
    step_pureJr hR7 hloc7 hpc7 cRet o6 hraEven
  have hSwarN : divstepsNSwar d f g = (d2, u2 * u1 + v2 * q1, u2 * v1 + v2 * r1, r2 * q1 + q2 * u1,
    r2 * r1 + q2 * v1) := by
    simp only [divstepsNSwar, hds1, hds2]
  rw [hSwarN]
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      hE1 hE2) hE3) hE4) hE5) hE6) hE7) hE8
  have hPcs : (((((((blockPcs 0#32 (2 * 838) dsNProlBody ++ [BitVec.ofNat 32 (2 * 840)]) ++
      ds15Pcs) ++ blockPcs 0#32 (2 * 841) dsNSaveBody) ++ [BitVec.ofNat 32 (2 * 845)]) ++
      ds15Pcs) ++ blockPcs 0#32 (2 * 846) dsNCompBody) ++ [BitVec.ofNat 32 (2 * 870)]) = dsNPcs :=
        by
    simp only [dsNPcs, List.append_assoc]
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' hd hf h1 h2
  have hoffAll := htr (fun a =>
    by rw [hdm7, hdom1 a]) (by rw [hfl7, hfl6, hfl5, hfl4, hfl3, hfl2, hfl1])
    (htr (fun a => by rw [hdm6, hdm5, hdm4, hdom1 a]) (by rw [hfl6, hfl5, hfl4, hfl3, hfl2, hfl1])
      (htr (fun a => by rw [hdm5, hdm4, hdom1 a]) (by rw [hfl5, hfl4, hfl3, hfl2, hfl1])
        (htr (fun a => by rw [hdm4, hdom1 a]) (by rw [hfl4, hfl3, hfl2, hfl1])
          (htr (fun a => by rw [hdm3, hdm2, hdom1 a]) (by rw [hfl3, hfl2, hfl1])
            (htr (fun a => by rw [hdm2, hdom1 a]) (by rw [hfl2, hfl1])
              (htr hdom1 hfl1 hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7) hoff8
  exact ⟨c8, sh8, ks8, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR8, hpc8, by rw [hd8, hdm7]; exact hdm1, by rw [hd8]; exact o0, by rw [hd8]; exact o1,
    by rw [hd8]; exact o2, by rw [hd8]; exact o3, by rw [hd8]; exact o4,
    by rw [hd8]; exact o5, by rw [hd8]; exact o6, fun a => by rw [hd8, hdm7, hdom1 a], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
