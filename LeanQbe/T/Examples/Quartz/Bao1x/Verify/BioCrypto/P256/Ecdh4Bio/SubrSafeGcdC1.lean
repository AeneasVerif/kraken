/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSafeGcdMath

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section



/-! ## 3. Core 1 `sg_update_fg` (`0x0d30 .. 0x0dca`) -/

def fgProBlock1 : List (Nat × MiniOp4 × Nat) :=
  [(0x0d30, .lw .a3 .a1 0, 2),
   (0x0d32, .lw .a4 .a2 0, 2),
   (0x0d34, .bin .mul .t2 .s0 .a3, 4),
   (0x0d38, .bin .mulhsu .gp .s0 .a3, 4),
   (0x0d3c, .bin .mul .a3 .s1 .a4, 4),
   (0x0d40, .bin .mulhsu .tp .s1 .a4, 4),
   (0x0d44, .bin .add .t2 .t2 .a3, 2)]

def fgProBlock2 : List (Nat × MiniOp4 × Nat) :=
  [(0x0d46, .imm .addi .a1 .a1 4, 2),
   (0x0d48, .bin .sltu .a3 .t2 .a3, 4),
   (0x0d4c, .imm .addi .a2 .a2 4, 2),
   (0x0d4e, .imm .addi .t1 .t1 (-1), 2),
   (0x0d50, .bin .add .t0 .gp .tp, 4),
   (0x0d54, .bin .add .t0 .t0 .a3, 4)]

noncomputable def fgLpHeadBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0d58, .lw .a3 .a1 0, 2),
   (0x0d5a, .lw .a4 .a2 0, 2),
   (0x0d5c, .bin .mul .a5 .s0 .a3, 4)]

def fgLpMidUBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0d64, .bin .mulhsu .gp .s0 .a3, 4),
   (0x0d68, .bin .mul .a3 .s1 .a4, 4),
   (0x0d6c, .bin .mulhsu .tp .s1 .a4, 4)]

def fgLpMidSBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0dbc, .bin .mulh .gp .s0 .a3, 4),
   (0x0dc0, .bin .mul .a3 .s1 .a4, 4),
   (0x0dc4, .bin .mulh .tp .s1 .a4, 4)]

noncomputable def fgJoinBlock1 : List (Nat × MiniOp4 × Nat) :=
  [(0x0d70, .bin .add .a5 .a5 .a3, 2),
   (0x0d72, .imm .addi .a1 .a1 4, 2),
   (0x0d74, .bin .sltu .a3 .a5 .a3, 4),
   (0x0d78, .bin .add .a5 .a5 .t0, 2),
   (0x0d7a, .imm .addi .a2 .a2 4, 2),
   (0x0d7c, .bin .sltu .a4 .a5 .t0, 4),
   (0x0d80, .imm .srai .t0 .t0 31, 4)]

noncomputable def fgJoinBlock2 : List (Nat × MiniOp4 × Nat) :=
  [(0x0d84, .bin .add .gp .gp .tp, 2),
   (0x0d86, .bin .add .t0 .t0 .gp, 2),
   (0x0d88, .bin .add .t0 .t0 .a3, 2),
   (0x0d8a, .bin .add .t0 .t0 .a4, 2),
   (0x0d8c, .imm .srli .t2 .t2 16, 4),
   (0x0d90, .imm .srli .t2 .t2 14, 4)]

noncomputable def fgJoinBlock3 : List (Nat × MiniOp4 × Nat) :=
  [(0x0d94, .imm .slli .a3 .a5 2, 4),
   (0x0d98, .bin .or .t2 .t2 .a3, 4),
   (0x0d9c, .sw .t2 .a0 0, 4),
   (0x0da0, .bin .add .t2 .x0 .a5, 2),
   (0x0da2, .imm .addi .a0 .a0 4, 2),
   (0x0da4, .imm .addi .t1 .t1 (-1), 4)]

noncomputable def fgEpiBlock : List (Nat × MiniOp4 × Nat) :=
  [(0x0dac, .imm .srli .a5 .t2 16, 4),
   (0x0db0, .imm .srli .a5 .a5 14, 2),
   (0x0db2, .imm .slli .t0 .t0 2, 2),
   (0x0db4, .bin .or .a5 .a5 .t0, 4),
   (0x0db8, .sw .a5 .a0 0, 2)]

noncomputable def checkSgUpdateFgC1 : Bool :=
  (decodeSLBlock4 1 0x0d30 7 == some fgProBlock1) &&
  (decodeSLBlock4 1 0x0d46 6 == some fgProBlock2) &&
  (decodeSLBlock4 1 0x0d58 3 == some fgLpHeadBlock) &&
  checkBranchAt 1 0x0d60 0 .t1 .x0 92 4 &&
  (decodeSLBlock4 1 0x0d64 3 == some fgLpMidUBlock) &&
  (decodeSLBlock4 1 0x0dbc 3 == some fgLpMidSBlock) &&
  checkJalAt 1 0x0dc8 .x0 (-88) 2 &&
  (decodeSLBlock4 1 0x0d70 7 == some fgJoinBlock1) &&
  (decodeSLBlock4 1 0x0d84 6 == some fgJoinBlock2) &&
  (decodeSLBlock4 1 0x0d94 6 == some fgJoinBlock3) &&
  checkBranchAt 1 0x0da8 3 .t1 .x0 (-80) 4 &&
  (decodeSLBlock4 1 0x0dac 5 == some fgEpiBlock) &&
  checkRetAt 1 0x0dba 2

theorem c1_sgUpdateFg_cert : checkSgUpdateFgC1 = true := by decide +kernel

def sgUpdateFgJoinTrace (outA : BitVec 32) : List CoreStepSpec :=
  [(0x0d70#32, none, .pure), (0x0d72#32, none, .pure), (0x0d74#32, none, .pure),
   (0x0d78#32, none, .pure), (0x0d7a#32, none, .pure), (0x0d7c#32, none, .pure),
   (0x0d80#32, none, .pure), (0x0d84#32, none, .pure), (0x0d86#32, none, .pure),
   (0x0d88#32, none, .pure), (0x0d8a#32, none, .pure), (0x0d8c#32, none, .pure),
   (0x0d90#32, none, .pure), (0x0d94#32, none, .pure), (0x0d98#32, none, .pure),
   (0x0d9c#32, some (true, outA, 4), .pure),
   (0x0da0#32, none, .pure), (0x0da2#32, none, .pure), (0x0da4#32, none, .pure),
   (0x0da8#32, none, .pure)]

def sgUpdateFgLoopTrace (outPtr fPtr gPtr : BitVec 32) (k : Nat) : Nat → List CoreStepSpec
  | 0 =>
    [(0x0d58#32, some (false, fPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
     (0x0d5a#32, some (false, gPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
     (0x0d5c#32, none, .pure), (0x0d60#32, none, .pure),
     (0x0dbc#32, none, .pure), (0x0dc0#32, none, .pure),
     (0x0dc4#32, none, .pure), (0x0dc8#32, none, .pure)] ++
    sgUpdateFgJoinTrace (outPtr + BitVec.ofNat 32 (4 * (k - 1)))
  | rem + 1 =>
    [(0x0d58#32, some (false, fPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
     (0x0d5a#32, some (false, gPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
     (0x0d5c#32, none, .pure), (0x0d60#32, none, .pure),
     (0x0d64#32, none, .pure), (0x0d68#32, none, .pure), (0x0d6c#32, none, .pure)] ++
    sgUpdateFgJoinTrace (outPtr + BitVec.ofNat 32 (4 * (k - 1))) ++
    sgUpdateFgLoopTrace outPtr fPtr gPtr (k + 1) rem

def sgUpdateFgC1Trace (outPtr fPtr gPtr : BitVec 32) (nu : Nat) : List CoreStepSpec :=
  [(0x0d30#32, some (false, fPtr, 4), .pure),
   (0x0d32#32, some (false, gPtr, 4), .pure),
   (0x0d34#32, none, .pure), (0x0d38#32, none, .pure), (0x0d3c#32, none, .pure),
   (0x0d40#32, none, .pure), (0x0d44#32, none, .pure), (0x0d46#32, none, .pure),
   (0x0d48#32, none, .pure), (0x0d4c#32, none, .pure), (0x0d4e#32, none, .pure),
   (0x0d50#32, none, .pure), (0x0d54#32, none, .pure)] ++
  sgUpdateFgLoopTrace outPtr fPtr gPtr 1 (nu - 1) ++
  [(0x0dac#32, none, .pure), (0x0db0#32, none, .pure), (0x0db2#32, none, .pure),
   (0x0db4#32, none, .pure),
   (0x0db8#32, some (true, outPtr + BitVec.ofNat 32 (4 * nu), 4), .pure),
   (0x0dba#32, none, .pure)]

/-- Shared join-block (`0x0d70 -> 0x0da8`) execution helper for `sg_update_fg`. -/
private theorem sgUpdateFg_join_step {outPtr fPtr gPtr : BitVec 32} {nu k rem : Nat}
    {r : SRegs} {im : Imem} {t2Prev t0Prev gpV tpV a5V a3V : BitVec 32}
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hk1 : 1 ≤ k) (hkLe : k ≤ nu) (himL : coreImemLoaded 1 im)
    (ha0R : r.a0 = outPtr + BitVec.ofNat 32 (4 * (k - 1)))
    (ha1R : r.a1 = fPtr + BitVec.ofNat 32 (4 * k))
    (ha2R : r.a2 = gPtr + BitVec.ofNat 32 (4 * k))
    (ht1R : r.t1 = BitVec.ofNat 32 rem)
    (ht2R : r.t2 = t2Prev) (ht0R : r.t0 = t0Prev) (hgpR : r.gp = gpV) (htpR : r.tp = tpV)
    (ha5R : r.a5 = a5V) (ha3R : r.a3 = a3V) :
    let a5_1 := a5V + a3V
    let c1 := if a5_1.ult a3V then 1#32 else 0#32
    let a5_2 := a5_1 + t0Prev
    let c2 := if a5_2.ult t0Prev then 1#32 else 0#32
    let t0' := t0Prev.sshiftRight 31 + (gpV + tpV) + c1 + c2
    let wOut := ((t2Prev.ushiftRight 16).ushiftRight 14) ||| (a5_2 <<< 2)
    let im' := im.writeWord ((outPtr + BitVec.ofNat 32 (4 * (k - 1))).extractLsb' 2 10) wOut
    CoreObsIoExec 1
      [(0x0d70#32, none, .pure), (0x0d72#32, none, .pure), (0x0d74#32, none, .pure),
       (0x0d78#32, none, .pure), (0x0d7a#32, none, .pure), (0x0d7c#32, none, .pure),
       (0x0d80#32, none, .pure), (0x0d84#32, none, .pure), (0x0d86#32, none, .pure),
       (0x0d88#32, none, .pure), (0x0d8a#32, none, .pure), (0x0d8c#32, none, .pure),
       (0x0d90#32, none, .pure), (0x0d94#32, none, .pure), (0x0d98#32, none, .pure),
       (0x0d9c#32, some (true, outPtr + BitVec.ofNat 32 (4 * (k - 1)), 4), .pure),
       (0x0da0#32, none, .pure), (0x0da2#32, none, .pure), (0x0da4#32, none, .pure)]
      (fun c1 im1 => c1 = r.toCore (BitVec.ofNat 32 0x0d70) ∧ im1 = im)
      (fun c1 im1 =>
        ∃ r' : SRegs, c1 = r'.toCore (BitVec.ofNat 32 0x0da8) ∧ im1 = im' ∧
          coreImemLoaded 1 im' ∧
          r'.ra = r.ra ∧ r'.sp = r.sp ∧ r'.s0 = r.s0 ∧ r'.s1 = r.s1 ∧
          r'.a0 = outPtr + BitVec.ofNat 32 (4 * k) ∧
          r'.a1 = fPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
          r'.a2 = gPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
          r'.t2 = a5_2 ∧ r'.t0 = t0' ∧
          r'.t1 = BitVec.ofNat 32 rem + 0xffffffff#32) := by
  dsimp only
  have hc := c1_sgUpdateFg_cert
  unfold checkSgUpdateFgC1 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
  have h16 : (16 : Int64).toBitVec.toNat = 16 := rfl
  have h14 : (14 : Int64).toBitVec.toNat = 14 := rfl
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have h2s : (2 : Int64).toBitVec.toNat = 2 := rfl
  let a5_1 := a5V + a3V
  let c1 := if a5_1.ult a3V then 1#32 else 0#32
  let a5_2 := a5_1 + t0Prev
  let c2 := if a5_2.ult t0Prev then 1#32 else 0#32
  let rJ1 := { r with
    a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
    a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)),
    a3 := c1, a4 := c2, t0 := t0Prev.sshiftRight 31 }
  let t0' := t0Prev.sshiftRight 31 + (gpV + tpV) + c1 + c2
  let rJ2 := { r with
    a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
    a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)),
    a3 := c1, a4 := c2, gp := gpV + tpV, t0 := t0',
    t2 := (t2Prev.ushiftRight 16).ushiftRight 14 }
  let wOut := ((t2Prev.ushiftRight 16).ushiftRight 14) ||| (a5_2 <<< 2)
  let im' := im.writeWord ((outPtr + BitVec.ofNat 32 (4 * (k - 1))).extractLsb' 2 10) wOut
  let rJ3 := { r with
    a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
    a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)),
    a3 := a5_2 <<< 2, a4 := c2, gp := gpV + tpV, t0 := t0',
    t2 := a5_2, a0 := outPtr + BitVec.ofNat 32 (4 * k),
    t1 := BitVec.ofNat 32 rem + 0xffffffff#32 }
  have hj1 := slBlock4S_exec hc.1.1.1.1.1.2 (r := r) (r' := rJ1)
    (im := im) (im' := im) (pops := []) (pops' := [])
    (tr := [(0x0d70#32, none, .pure), (0x0d72#32, none, .pure), (0x0d74#32, none, .pure),
            (0x0d78#32, none, .pure), (0x0d7a#32, none, .pure), (0x0d7c#32, none, .pure),
            (0x0d80#32, none, .pure)]) himL
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    (by
      dsimp only [fgJoinBlock1, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, rJ1, a5_2, a5_1, c1, c2]
      simp only [ha1R, ha2R, ht0R, ha5R, ha3R, h4, h31, sgFg_ptr_add])
  have heJ1 : slBlockEndPc 0x0d70 fgJoinBlock1 = 0x0d84 := rfl
  rw [heJ1] at hj1
  have hj2 := slBlock4S_exec hc.1.1.1.1.2 (r := rJ1) (r' := rJ2)
    (im := im) (im' := im) (pops := []) (pops' := [])
    (tr := [(0x0d84#32, none, .pure), (0x0d86#32, none, .pure), (0x0d88#32, none, .pure),
            (0x0d8a#32, none, .pure), (0x0d8c#32, none, .pure), (0x0d90#32, none, .pure)]) himL
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    (by
      dsimp only [fgJoinBlock2, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, rJ2, rJ1, t0']
      simp only [hgpR, htpR, ht2R, h16, h14])
  have heJ2 : slBlockEndPc 0x0d84 fgJoinBlock2 = 0x0d94 := rfl
  rw [heJ2] at hj2
  have hOutAdv : outPtr + BitVec.ofNat 32 (4 * (k - 1)) + 4#32 =
      outPtr + BitVec.ofNat 32 (4 * k) := by
    simpa only [show k - 1 + 1 = k by omega] using sgFg_ptr_add outPtr (k - 1)
  have hFit := hout.2
  have hj3Both : SLBlock4PreS 1 fgJoinBlock3 rJ2 im [] ∧
      evalSLBlock4S fgJoinBlock3 rJ2 im [] = (rJ3, im', [],
        [(0x0d94#32, none, .pure), (0x0d98#32, none, .pure),
         (0x0d9c#32, some (true, outPtr + BitVec.ofNat 32 (4 * (k - 1)), 4), .pure),
         (0x0da0#32, none, .pure), (0x0da2#32, none, .pure), (0x0da4#32, none, .pure)]) := by
    let s1 := { r with
      a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
      a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := a5_2 <<< 2, a4 := c2,
      gp := gpV + tpV, t0 := t0', t2 := (t2Prev.ushiftRight 16).ushiftRight 14 }
    let s2 := { r with
      a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
      a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := a5_2 <<< 2, a4 := c2,
      gp := gpV + tpV, t0 := t0', t2 := wOut }
    let s4 := { r with
      a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
      a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := a5_2 <<< 2, a4 := c2,
      gp := gpV + tpV, t0 := t0', t2 := a5_2 }
    let s5 := { r with
      a5 := a5_2, a1 := fPtr + BitVec.ofNat 32 (4 * (k + 1)),
      a2 := gPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := a5_2 <<< 2, a4 := c2,
      gp := gpV + tpV, t0 := t0', t2 := a5_2, a0 := outPtr + BitVec.ofNat 32 (4 * k) }
    unfold fgJoinBlock3
    refine slBlock4S_step_eval trivial (r1 := s1)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, rJ2, s1]; rw [h2s]) ?_
    refine slBlock4S_step_eval trivial (r1 := s2)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s1, s2, wOut]) ?_
    refine slBlock4S_step_eval
      (by
        dsimp only [Mini4PreS, SRegs.get, s2]; rw [ha0R, hz64,
          BitVec.add_zero]; exact isCoreStackAddr_off hout.1 (k := k - 1) (by omega))
      (r1 := s2) (im1 := im')
      (by dsimp only [execMini4S, SRegs.get, s2, im']; rw [ha0R, hz64, BitVec.add_zero]) ?_
    refine slBlock4S_step_eval trivial (r1 := s4)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s2,
          s4]; rw [BitVec.zero_add]) ?_
    refine slBlock4S_step_eval trivial (r1 := s5)
      (by
        dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, s4, s5]; rw [ha0R, h4,
          hOutAdv]) ?_
    refine slBlock4S_step_eval trivial (r1 := rJ3)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, s5, rJ3]; rw [ht1R, hm1]) ?_
    exact ⟨trivial, rfl⟩
  have hj3 := slBlock4S_exec hc.1.1.1.2 (r := rJ2) (r' := rJ3)
    (im := im) (im' := im') (pops := []) (pops' := [])
    (tr := [(0x0d94#32, none, .pure), (0x0d98#32, none, .pure),
            (0x0d9c#32, some (true, outPtr + BitVec.ofNat 32 (4 * (k - 1)), 4), .pure),
            (0x0da0#32, none, .pure), (0x0da2#32, none, .pure), (0x0da4#32, none, .pure)]) himL
    hj3Both.1 hj3Both.2
  have heJ3 : slBlockEndPc 0x0d94 fgJoinBlock3 = 0x0da8 := rfl
  rw [heJ3] at hj3
  exact ((hj1.1.trans hj2.1).trans hj3.1).conseq (fun _ _ h => h) fun c1 im1 ⟨hc1, him1⟩ =>
    ⟨rJ3, hc1, him1, hj3.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv32_pred_succ {n : Nat} (_hn : n < 2 ^ 31) :
    BitVec.ofNat 32 (n + 1) + 0xffffffff#32 = BitVec.ofNat 32 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 32 1 + 0xffffffff#32 = 0#32 from rfl, BitVec.add_zero]

private theorem bv32_bgez_of_lt {n : Nat} (hn : n < 2 ^ 31) :
    (!((BitVec.ofNat 32 n).slt 0#32)) = true := by
  have htoInt : (BitVec.ofNat 32 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  simp only [BitVec.slt, htoInt, show (0#32 : BitVec 32).toInt = 0 from rfl]
  have hge : ¬((n : Int) < 0) := by omega
  simp only [decide_eq_false hge, Bool.not_false]

/-- Main loop execution (`0x0d58 -> 0x0dac`) for `sg_update_fg`. -/
private theorem sgUpdateFg_loop_exec {im₀ : Imem} {outPtr fPtr gPtr u v ra sp0 : BitVec 32}
    {nu : Nat} {rem0 : Int}
    (hnuLo : 2 ≤ nu) (hnuHi : nu ≤ 8)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hfLoc : isLocalWordAddr fPtr ∧ fPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hgLoc : isLocalWordAddr gPtr ∧ gPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hfAlias : fPtr = outPtr ∨ fPtr.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ fPtr.toNat)
    (hgAlias : gPtr = outPtr ∨ gPtr.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ gPtr.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (rem k : Nat) (r : SRegs) (im : Imem),
      k + rem = nu → 1 ≤ k →
      coreImemLoaded 1 im →
      imemAgreeOutside im₀ im (outPtr.toNat / 4) (outPtr.toNat / 4 + (k - 1)) →
      r.ra = ra → r.sp = sp0 → r.s0 = u → r.s1 = v →
      r.a0 = outPtr + BitVec.ofNat 32 (4 * (k - 1)) →
      r.a1 = fPtr + BitVec.ofNat 32 (4 * k) →
      r.a2 = gPtr + BitVec.ofNat 32 (4 * k) →
      r.t1 = BitVec.ofNat 32 rem →
      r.t0.toInt.natAbs ≤ 2 ^ 30 →
      rem0 + 2 ^ 30 * (imemReadNatLimbs im outPtr (k - 1) : Int) +
        (2 : Int) ^ (32 * (k - 1) + 30) * ((r.t2.toNat / 2 ^ 30 : Nat) : Int) +
        (2 : Int) ^ (32 * k) * r.t0.toInt =
        u.toInt * (imemReadNatLimbs im₀ fPtr k : Int) +
        v.toInt * (imemReadNatLimbs im₀ gPtr k : Int) →
      CoreObsIoExec 1 (sgUpdateFgLoopTrace outPtr fPtr gPtr k rem)
        (fun c1 im1 => c1 = r.toCore (BitVec.ofNat 32 0x0d58) ∧ im1 = im)
        (fun c' im' =>
          ∃ rF : SRegs, c' = rF.toCore (BitVec.ofNat 32 0x0dac) ∧
            coreImemLoaded 1 im' ∧
            imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + nu) ∧
            rF.ra = ra ∧ rF.sp = sp0 ∧ rF.s0 = u ∧ rF.s1 = v ∧
            rF.a0 = outPtr + BitVec.ofNat 32 (4 * nu) ∧
            rem0 + 2 ^ 30 * (imemReadNatLimbs im' outPtr nu : Int) +
              (2 : Int) ^ (32 * nu + 30) * ((rF.t2.toNat / 2 ^ 30 : Nat) : Int) +
              (2 : Int) ^ (32 * (nu + 1)) * rF.t0.toInt =
              u.toInt * imemReadS32Limbs im₀ fPtr nu +
              v.toInt * imemReadS32Limbs im₀ gPtr nu) := by
  have hc := c1_sgUpdateFg_cert
  unfold checkSgUpdateFgC1 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  let fLimb (k : Nat) : BitVec 32 :=
    im₀.readWord (BitVec.ofNat 10 ((fPtr + BitVec.ofNat 32 (4 * k)).toNat / 4))
  let gLimb (k : Nat) : BitVec 32 :=
    im₀.readWord (BitVec.ofNat 10 ((gPtr + BitVec.ofNat 32 (4 * k)).toNat / 4))
  intro rem
  induction rem with
  | zero =>
    intro k r im hkEq hk1 himL himAgr hraR hspR hs0R hs1R ha0R ha1R ha2R ht1R ht0B hInv
    have hknu : k = nu := by omega
    subst hknu
    have hkLe : k - 1 ≤ k := Nat.sub_le k 1
    have hkSub1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hfFitK : fPtr.toNat + 4 * (k + 1) ≤ 0x1000 := by have := hfLoc.2; omega
    have hgFitK : gPtr.toNat + 4 * (k + 1) ≤ 0x1000 := by have := hgLoc.2; omega
    have hfK : im.readWord ((fPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = fLimb k :=
      sgFg_read_safe hout hfLoc.1.2 hfLoc.2 hfAlias (Nat.le_refl k)
        (imemAgreeOutside_mono himAgr (by omega) (by omega))
    have hgK : im.readWord ((gPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = gLimb k :=
      sgFg_read_safe hout hgLoc.1.2 hgLoc.2 hgAlias (Nat.le_refl k)
        (imemAgreeOutside_mono himAgr (by omega) (by omega))
    let rH := { r with a3 := fLimb k, a4 := gLimb k, a5 := u * fLimb k }
    have hhd := slBlock4S_exec hc.1.1.1.1.1.1.1.1.1.1.2 (r := r) (r' := rH)
      (im := im) (im' := im) (pops := []) (pops' := [])
      (tr := [(0x0d58#32, some (false, fPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
              (0x0d5a#32, some (false, gPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
              (0x0d5c#32, none, .pure)]) himL
      (by
        dsimp only [fgLpHeadBlock, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set]
        simp only [ha1R, ha2R, hz64, BitVec.add_zero]
        exact ⟨isLocalWordAddr_off hfLoc.1 (k := k) hfFitK,
          isLocalWordAddr_off hgLoc.1 (k := k) hgFitK, trivial, trivial⟩)
      (by
        dsimp only [fgLpHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, rH]
        simp only [ha1R, ha2R, hs0R, hz64, BitVec.add_zero, hfK, hgK])
    have heHd : slBlockEndPc 0x0d58 fgLpHeadBlock = 0x0d60 := rfl
    rw [heHd] at hhd
    have hbr1 := branchS_exec hc.1.1.1.1.1.1.1.1.1.2 rH im himL (taken := true) (nextPc := 0x0dbc)
      (by dsimp only [evalBrCond, SRegs.get, rH]; rw [ht1R]; decide) (by decide)
    let rM := { r with
      a3 := v * gLimb k, a4 := gLimb k, a5 := u * fLimb k,
      gp := rvMulh u (fLimb k), tp := rvMulh v (gLimb k) }
    have hmid := slBlock4S_exec hc.1.1.1.1.1.1.1.2 (r := rH) (r' := rM)
      (im := im) (im' := im) (pops := []) (pops' := [])
      (tr := [(0x0dbc#32, none, .pure), (0x0dc0#32, none, .pure), (0x0dc4#32, none, .pure)]) himL
      ⟨trivial, trivial, trivial, trivial⟩
      (by
        dsimp only [fgLpMidSBlock, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, rM, rH]
        simp only [hs0R, hs1R])
    have heMid : slBlockEndPc 0x0dbc fgLpMidSBlock = 0x0dc8 := rfl
    rw [heMid] at hmid
    have hjmp := jal0S_exec hc.1.1.1.1.1.1.2 rM im himL (tgtPc := 0x0d70) (by decide)
    have hjoin := sgUpdateFg_join_step hout hk1 (Nat.le_refl k) himL ha0R ha1R ha2R ht1R
      (r := rM) (t2Prev := r.t2) (t0Prev := r.t0)
      (gpV := rvMulh u (fLimb k)) (tpV := rvMulh v (gLimb k))
      (a5V := u * fLimb k) (a3V := v * gLimb k) rfl rfl rfl rfl rfl rfl
    dsimp only at hjoin
    let a5_2 := u * fLimb k + v * gLimb k + r.t0
    let c1 := if (u * fLimb k + v * gLimb k).ult (v * gLimb k) then 1#32 else 0#32
    let c2 := if a5_2.ult r.t0 then 1#32 else 0#32
    let t0' := r.t0.sshiftRight 31 + (rvMulh u (fLimb k) + rvMulh v (gLimb k)) + c1 + c2
    let wOut := ((r.t2.ushiftRight 16).ushiftRight 14) ||| (a5_2 <<< 2)
    let im' := im.writeWord ((outPtr + BitVec.ofNat 32 (4 * (k - 1))).extractLsb' 2 10) wOut
    have ⟨hMac, _⟩ := sgFg_macS_arith u v (fLimb k) (gLimb k) r.t0 huv ht0B
    have hOutUpd := sgFg_write_limbs hout (k := k - 1) (v := wOut) (im := im) hkLe
    rw [hkSub1] at hOutUpd
    have hAgr' := sgFg_write_agr hout (k := k - 1) (v := wOut) hkLe himAgr
    rw [hkSub1] at hAgr'
    have hpk := sgFg_pack_step k r.t2 a5_2 hk1
    have hpowK1 : (2 : Int) ^ (32 * (k + 1)) = (2 : Int) ^ (32 * k) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    have hInvEnd : rem0 + 2 ^ 30 * (imemReadNatLimbs im' outPtr k : Int) +
        (2 : Int) ^ (32 * k + 30) * ((a5_2.toNat / 2 ^ 30 : Nat) : Int) +
        (2 : Int) ^ (32 * (k + 1)) * t0'.toInt =
        u.toInt * imemReadS32Limbs im₀ fPtr k + v.toInt * imemReadS32Limbs im₀ gPtr k := by
      rw [hOutUpd, hpowK1]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      have hF : imemReadS32Limbs im₀ fPtr k =
          (imemReadNatLimbs im₀ fPtr k : Int) + (2 : Int) ^ (32 * k) * (fLimb k).toInt := rfl
      have hG : imemReadS32Limbs im₀ gPtr k =
          (imemReadNatLimbs im₀ gPtr k : Int) + (2 : Int) ^ (32 * k) * (gLimb k).toInt := rfl
      rw [hF, hG]
      exact sgFg_inv_step hInv hpk hMac
    have hbr2 : CoreObsIoExec 1 [(0x0da8#32, none, .pure)]
        (fun c1 im1 =>
          ∃ rJ : SRegs, c1 = rJ.toCore (BitVec.ofNat 32 0x0da8) ∧ im1 = im' ∧
            coreImemLoaded 1 im' ∧
            rJ.ra = rM.ra ∧ rJ.sp = rM.sp ∧ rJ.s0 = rM.s0 ∧ rJ.s1 = rM.s1 ∧
            rJ.a0 = outPtr + BitVec.ofNat 32 (4 * k) ∧
            rJ.a1 = fPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
            rJ.a2 = gPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
            rJ.t2 = a5_2 ∧ rJ.t0 = t0' ∧ rJ.t1 = BitVec.ofNat 32 0 + 0xffffffff#32)
        (fun c' im1 =>
          ∃ rF : SRegs, c' = rF.toCore (BitVec.ofNat 32 0x0dac) ∧
            coreImemLoaded 1 im1 ∧
            imemAgreeOutside im₀ im1 (outPtr.toNat / 4) (outPtr.toNat / 4 + k) ∧
            rF.ra = ra ∧ rF.sp = sp0 ∧ rF.s0 = u ∧ rF.s1 = v ∧
            rF.a0 = outPtr + BitVec.ofNat 32 (4 * k) ∧
            rem0 + 2 ^ 30 * (imemReadNatLimbs im1 outPtr k : Int) +
              (2 : Int) ^ (32 * k + 30) * ((rF.t2.toNat / 2 ^ 30 : Nat) : Int) +
              (2 : Int) ^ (32 * (k + 1)) * rF.t0.toInt =
              u.toInt * imemReadS32Limbs im₀ fPtr k + v.toInt * imemReadS32Limbs im₀ gPtr k) :=
      coreObsIoExec_pointwise fun _ _ h_pt => by
        rcases h_pt with ⟨rJ, hcJ, himJ, hLJ, hraJ, hspJ, hs0J, hs1J, ha0J, _, _, ht2J,
        ht0J, ht1J⟩
        subst hcJ himJ
        refine (branchS_exec hc.1.1.2 rJ im' hLJ (taken := false) (nextPc := 0x0dac)
          (by dsimp only [evalBrCond, SRegs.get]; rw [ht1J]; decide) (by decide)).conseq
          (fun _ _ h => h) fun c' im1 ⟨hc', him1⟩ => by
            rw [hc', him1]
            exact ⟨rJ, rfl, hLJ, hAgr', hraJ.trans hraR, hspJ.trans hspR, hs0J.trans hs0R,
              hs1J.trans hs1R, ha0J, by rw [ht2J, ht0J]; exact hInvEnd⟩
    have hall := ((((hhd.1.trans hbr1).trans hmid.1).trans hjmp).trans hjoin).trans hbr2
    have htr : ((((([(0x0d58#32, some (false, fPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
        (0x0d5a#32, some (false, gPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
        (0x0d5c#32, none, .pure)] ++ [(0x0d60#32, none, .pure)]) ++
        [(0x0dbc#32, none, .pure), (0x0dc0#32, none, .pure), (0x0dc4#32, none, .pure)]) ++
        [(0x0dc8#32, none, .pure)]) ++
        [(0x0d70#32, none, .pure), (0x0d72#32, none, .pure), (0x0d74#32, none, .pure),
         (0x0d78#32, none, .pure), (0x0d7a#32, none, .pure), (0x0d7c#32, none, .pure),
         (0x0d80#32, none, .pure), (0x0d84#32, none, .pure), (0x0d86#32, none, .pure),
         (0x0d88#32, none, .pure), (0x0d8a#32, none, .pure), (0x0d8c#32, none, .pure),
         (0x0d90#32, none, .pure), (0x0d94#32, none, .pure), (0x0d98#32, none, .pure),
         (0x0d9c#32, some (true, outPtr + BitVec.ofNat 32 (4 * (k - 1)), 4), .pure),
         (0x0da0#32, none, .pure), (0x0da2#32, none, .pure), (0x0da4#32, none, .pure)]) ++
        [(0x0da8#32, none, .pure)]) = sgUpdateFgLoopTrace outPtr fPtr gPtr k 0 := rfl
    exact htr ▸ hall
  | succ rem ih =>
    intro k r im hkEq hk1 himL himAgr hraR hspR hs0R hs1R ha0R ha1R ha2R ht1R ht0B hInv
    have hkLeNu : k ≤ nu := by omega
    have hk1LeNu : k - 1 ≤ nu := by omega
    have hkSub1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hk1Rem : k + 1 + rem = nu := by omega
    have hk1Ge : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hremLt : rem < 2 ^ 31 := by omega
    have hfFitK : fPtr.toNat + 4 * (k + 1) ≤ 0x1000 := by have := hfLoc.2; omega
    have hgFitK : gPtr.toNat + 4 * (k + 1) ≤ 0x1000 := by have := hgLoc.2; omega
    have hremNe0 : (rem + 1) % 2 ^ 32 ≠ 0 := by omega
    have hfK : im.readWord ((fPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = fLimb k :=
      sgFg_read_safe hout hfLoc.1.2 hfLoc.2 hfAlias hkLeNu
        (imemAgreeOutside_mono himAgr (by omega) (by omega))
    have hgK : im.readWord ((gPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = gLimb k :=
      sgFg_read_safe hout hgLoc.1.2 hgLoc.2 hgAlias hkLeNu
        (imemAgreeOutside_mono himAgr (by omega) (by omega))
    let rH := { r with a3 := fLimb k, a4 := gLimb k, a5 := u * fLimb k }
    have hhd := slBlock4S_exec hc.1.1.1.1.1.1.1.1.1.1.2 (r := r) (r' := rH)
      (im := im) (im' := im) (pops := []) (pops' := [])
      (tr := [(0x0d58#32, some (false, fPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
              (0x0d5a#32, some (false, gPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
              (0x0d5c#32, none, .pure)]) himL
      (by
        dsimp only [fgLpHeadBlock, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set]
        simp only [ha1R, ha2R, hz64, BitVec.add_zero]
        exact ⟨isLocalWordAddr_off hfLoc.1 (k := k) hfFitK,
          isLocalWordAddr_off hgLoc.1 (k := k) hgFitK, trivial, trivial⟩)
      (by
        dsimp only [fgLpHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, rH]
        simp only [ha1R, ha2R, hs0R, hz64, BitVec.add_zero, hfK, hgK])
    have heHd : slBlockEndPc 0x0d58 fgLpHeadBlock = 0x0d60 := rfl
    rw [heHd] at hhd
    have hbr1 := branchS_exec hc.1.1.1.1.1.1.1.1.1.2 rH im himL (taken := false) (nextPc := 0x0d64)
      (by
        dsimp only [evalBrCond, SRegs.get, rH]
        rw [ht1R]
        simp only [beq_eq_false_iff_ne]
        intro heq
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at h1
        exact hremNe0 h1)
      (by decide)
    let rM := { r with
      a3 := v * gLimb k, a4 := gLimb k, a5 := u * fLimb k,
      gp := rvMulhsu u (fLimb k), tp := rvMulhsu v (gLimb k) }
    have hmid := slBlock4S_exec hc.1.1.1.1.1.1.1.1.2 (r := rH) (r' := rM)
      (im := im) (im' := im) (pops := []) (pops' := [])
      (tr := [(0x0d64#32, none, .pure), (0x0d68#32, none, .pure), (0x0d6c#32, none, .pure)]) himL
      ⟨trivial, trivial, trivial, trivial⟩
      (by
        dsimp only [fgLpMidUBlock, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, rM, rH]
        simp only [hs0R, hs1R])
    have heMid : slBlockEndPc 0x0d64 fgLpMidUBlock = 0x0d70 := rfl
    rw [heMid] at hmid
    have hjoin := sgUpdateFg_join_step hout hk1 hkLeNu himL ha0R ha1R ha2R ht1R
      (r := rM) (t2Prev := r.t2) (t0Prev := r.t0)
      (gpV := rvMulhsu u (fLimb k)) (tpV := rvMulhsu v (gLimb k))
      (a5V := u * fLimb k) (a3V := v * gLimb k) rfl rfl rfl rfl rfl rfl
    dsimp only at hjoin
    let a5_2 := u * fLimb k + v * gLimb k + r.t0
    let c1 := if (u * fLimb k + v * gLimb k).ult (v * gLimb k) then 1#32 else 0#32
    let c2 := if a5_2.ult r.t0 then 1#32 else 0#32
    let t0' := r.t0.sshiftRight 31 + (rvMulhsu u (fLimb k) + rvMulhsu v (gLimb k)) + c1 + c2
    let wOut := ((r.t2.ushiftRight 16).ushiftRight 14) ||| (a5_2 <<< 2)
    let im' := im.writeWord ((outPtr + BitVec.ofNat 32 (4 * (k - 1))).extractLsb' 2 10) wOut
    have ht1Next : BitVec.ofNat 32 (rem + 1) + 0xffffffff#32 = BitVec.ofNat 32 rem :=
      bv32_pred_succ hremLt
    have ⟨hMac, ht0B'⟩ := sgFg_macU_arith u v (fLimb k) (gLimb k) r.t0 huv ht0B
    have hOutUpd := sgFg_write_limbs hout (k := k - 1) (v := wOut) (im := im) hk1LeNu
    rw [hkSub1] at hOutUpd
    have hAgr' := sgFg_write_agr hout (k := k - 1) (v := wOut) hk1LeNu himAgr
    rw [hkSub1] at hAgr'
    have hpk := sgFg_pack_step k r.t2 a5_2 hk1
    have hpowK1 : (2 : Int) ^ (32 * (k + 1)) = (2 : Int) ^ (32 * k) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    have hInvNext : rem0 + 2 ^ 30 * (imemReadNatLimbs im' outPtr (k + 1 - 1) : Int) +
        (2 : Int) ^ (32 * (k + 1 - 1) + 30) * ((a5_2.toNat / 2 ^ 30 : Nat) : Int) +
        (2 : Int) ^ (32 * (k + 1)) * t0'.toInt =
        u.toInt * (imemReadNatLimbs im₀ fPtr (k + 1) : Int) +
        v.toInt * (imemReadNatLimbs im₀ gPtr (k + 1) : Int) := by
      simp only [Nat.add_sub_cancel, imemReadNatLimbs]
      rw [hOutUpd, hpowK1]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      have hfLimbEq : (im₀.readWord (BitVec.ofNat 10 ((fPtr +
        BitVec.ofNat 32 (4 * k)).toNat / 4))).toNat =
          (fLimb k).toNat := rfl
      have hgLimbEq : (im₀.readWord (BitVec.ofNat 10 ((gPtr +
        BitVec.ofNat 32 (4 * k)).toNat / 4))).toNat =
          (gLimb k).toNat := rfl
      rw [hfLimbEq, hgLimbEq]
      exact sgFg_inv_step hInv hpk hMac
    have hTail : CoreObsIoExec 1 ([(0x0da8#32, none,
      .pure)] ++ sgUpdateFgLoopTrace outPtr fPtr gPtr (k + 1) rem)
        (fun c1 im1 =>
          ∃ rJ : SRegs, c1 = rJ.toCore (BitVec.ofNat 32 0x0da8) ∧ im1 = im' ∧
            coreImemLoaded 1 im' ∧
            rJ.ra = rM.ra ∧ rJ.sp = rM.sp ∧ rJ.s0 = rM.s0 ∧ rJ.s1 = rM.s1 ∧
            rJ.a0 = outPtr + BitVec.ofNat 32 (4 * k) ∧
            rJ.a1 = fPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
            rJ.a2 = gPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
            rJ.t2 = a5_2 ∧ rJ.t0 = t0' ∧ rJ.t1 = BitVec.ofNat 32 (rem + 1) + 0xffffffff#32)
        (fun c' im1 =>
          ∃ rF : SRegs, c' = rF.toCore (BitVec.ofNat 32 0x0dac) ∧
            coreImemLoaded 1 im1 ∧
            imemAgreeOutside im₀ im1 (outPtr.toNat / 4) (outPtr.toNat / 4 + nu) ∧
            rF.ra = ra ∧ rF.sp = sp0 ∧ rF.s0 = u ∧ rF.s1 = v ∧
            rF.a0 = outPtr + BitVec.ofNat 32 (4 * nu) ∧
            rem0 + 2 ^ 30 * (imemReadNatLimbs im1 outPtr nu : Int) +
              (2 : Int) ^ (32 * nu + 30) * ((rF.t2.toNat / 2 ^ 30 : Nat) : Int) +
              (2 : Int) ^ (32 * (nu + 1)) * rF.t0.toInt =
              u.toInt * imemReadS32Limbs im₀ fPtr nu + v.toInt * imemReadS32Limbs im₀ gPtr nu) :=
      coreObsIoExec_pointwise fun _ _ h_pt => by
        rcases h_pt with ⟨rJ, hcJ, himJ, hLJ, hraJ, hspJ, hs0J, hs1J, ha0J, ha1J, ha2J,
        ht2J, ht0J, ht1J⟩
        subst hcJ himJ
        have hbr2 := branchS_exec hc.1.1.2 rJ im' hLJ (taken := true) (nextPc := 0x0d58)
          (by dsimp only [evalBrCond, SRegs.get]; rw [ht1J, ht1Next]; exact bv32_bgez_of_lt hremLt)
          (by decide)
        have hrest := ih (k + 1) rJ im' hk1Rem hk1Ge hLJ
          (by simpa only [Nat.add_sub_cancel] using hAgr')
          (hraJ.trans hraR) (hspJ.trans hspR) (hs0J.trans hs0R) (hs1J.trans hs1R)
          (by simpa only [Nat.add_sub_cancel] using ha0J) ha1J ha2J (ht1J.trans ht1Next)
          (by rw [ht0J]; exact ht0B') (by rw [ht2J, ht0J]; exact hInvNext)
        exact hbr2.trans hrest
    have hall := (((hhd.1.trans hbr1).trans hmid.1).trans hjoin).trans hTail
    have htr : (((([(0x0d58#32, some (false, fPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
        (0x0d5a#32, some (false, gPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
        (0x0d5c#32, none, .pure)] ++ [(0x0d60#32, none, .pure)]) ++
        [(0x0d64#32, none, .pure), (0x0d68#32, none, .pure), (0x0d6c#32, none, .pure)]) ++
        [(0x0d70#32, none, .pure), (0x0d72#32, none, .pure), (0x0d74#32, none, .pure),
         (0x0d78#32, none, .pure), (0x0d7a#32, none, .pure), (0x0d7c#32, none, .pure),
         (0x0d80#32, none, .pure), (0x0d84#32, none, .pure), (0x0d86#32, none, .pure),
         (0x0d88#32, none, .pure), (0x0d8a#32, none, .pure), (0x0d8c#32, none, .pure),
         (0x0d90#32, none, .pure), (0x0d94#32, none, .pure), (0x0d98#32, none, .pure),
         (0x0d9c#32, some (true, outPtr + BitVec.ofNat 32 (4 * (k - 1)), 4), .pure),
         (0x0da0#32, none, .pure), (0x0da2#32, none, .pure), (0x0da4#32, none, .pure)]) ++
        ([(0x0da8#32, none, .pure)] ++ sgUpdateFgLoopTrace outPtr fPtr gPtr (k + 1) rem)) =
        sgUpdateFgLoopTrace outPtr fPtr gPtr k (rem + 1) := by
      simp only [sgUpdateFgLoopTrace, sgUpdateFgJoinTrace, List.cons_append, List.nil_append]
    exact htr ▸ hall

private theorem sgFg_inv0_arith {t2Nat : Nat} {t0Int rhs : Int}
    (h : (t2Nat : Int) + 2 ^ 32 * t0Int = rhs) :
    ((t2Nat % 2 ^ 30 : Nat) : Int) + 2 ^ 30 * (0 : Nat) +
      (2 : Int) ^ (32 * 0 + 30) * ((t2Nat / 2 ^ 30 : Nat) : Int) +
      (2 : Int) ^ (32 * 1) * t0Int = rhs := by
  omega

private theorem sgFg_epi_arith {nu lowNat t2Div : Nat} {rem0 t0Int tot : Int}
    (hremB : 0 ≤ rem0 ∧ rem0 < 2 ^ 30) (ht2Div : t2Div < 4)
    (hlowLt : lowNat < 2 ^ (32 * nu)) (hdvd : (2 ^ 30 : Int) ∣ tot)
    (hInv : rem0 + 2 ^ 30 * (lowNat : Int) +
      (2 : Int) ^ (32 * nu + 30) * (t2Div : Int) +
      (2 : Int) ^ (32 * (nu + 1)) * t0Int = tot)
    (hresB : -(2 : Int) ^ (32 * nu + 31) ≤ tot / 2 ^ 30 ∧
      tot / 2 ^ 30 < (2 : Int) ^ (32 * nu + 31)) :
    (lowNat : Int) + (2 : Int) ^ (32 * nu) * ((t2Div : Int) + 4 * t0Int) = tot / 2 ^ 30 ∧
    (-(2 ^ 29 : Int) ≤ t0Int ∧ t0Int < 2 ^ 29) := by
  have hp1 : (2 : Int) ^ (32 * nu + 30) = 2 ^ 30 * (2 : Int) ^ (32 * nu) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hp2 : (2 : Int) ^ (32 * (nu + 1)) = 2 ^ 30 * (4 * (2 : Int) ^ (32 * nu)) := by
    have h4eq : (4 : Int) = 2 ^ 2 := rfl
    rw [h4eq, ← Int.pow_add, ← Int.pow_add]
    congr 1
    omega
  have hrem0Z : rem0 = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, hp1, hp2] at hInv
    have hd : (2 ^ 30 : Int) ∣ rem0 := by
      refine ⟨q - (lowNat : Int) - (2 : Int) ^ (32 * nu) * (t2Div : Int) -
        4 * (2 : Int) ^ (32 * nu) * t0Int, ?_⟩
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have h1 : (2 : Int) ^ 30 * (4 * (2 : Int) ^ (32 * nu)) * t0Int =
          (2 : Int) ^ 30 * (4 * (2 : Int) ^ (32 * nu) * t0Int) := by
        rw [Int.mul_assoc (2 ^ 30 : Int)]
      rw [h1] at hInv
      omega
    omega
  have hDivEq : (lowNat : Int) + (2 : Int) ^ (32 * nu) * ((t2Div : Int) + 4 * t0Int) =
      tot / 2 ^ 30 := by
    rw [hrem0Z, Int.zero_add, hp1, hp2] at hInv
    have hfac : tot = 2 ^ 30 * ((lowNat : Int) +
        (2 : Int) ^ (32 * nu) * ((t2Div : Int) + 4 * t0Int)) := by
      rw [Int.mul_add, Int.mul_add ((2 : Int) ^ (32 * nu)), Int.mul_add (2 ^ 30 : Int),
        ← Int.mul_assoc (2 ^ 30 : Int), ← Int.mul_assoc (2 ^ 30 : Int)]
      have h1 : (2 : Int) ^ 30 * (4 * (2 : Int) ^ (32 * nu)) * t0Int =
          (2 : Int) ^ 30 * (2 : Int) ^ (32 * nu) * (4 * t0Int) := by
        rw [Int.mul_comm 4 ((2 : Int) ^ (32 * nu)), ← Int.mul_assoc, Int.mul_assoc _ 4]
      rw [h1] at hInv
      omega
    rw [hfac, Int.mul_ediv_cancel_left _ (by decide)]
  have hLowLtI : (lowNat : Int) < (2 : Int) ^ (32 * nu) := by
    have hcast : ((2 ^ (32 * nu) : Nat) : Int) = (2 : Int) ^ (32 * nu) := by
      simp only [Int.natCast_pow]
      rfl
    omega
  have hLowNn : (0 : Int) ≤ (lowNat : Int) := Int.natCast_nonneg _
  have hpos : (0 : Int) < (2 : Int) ^ (32 * nu) := Int.pow_pos (by decide)
  have hpow31 : (2 : Int) ^ (32 * nu + 31) = (2 : Int) ^ (32 * nu) * 2 ^ 31 := by
    rw [← Int.pow_add]
  have hTopValB : -(2 ^ 31 : Int) ≤ (t2Div : Int) + 4 * t0Int ∧
      (t2Div : Int) + 4 * t0Int < 2 ^ 31 := by
    rw [← hDivEq, hpow31] at hresB
    constructor
    · exact Decidable.byContradiction fun hlt => by
        have h1 : (t2Div : Int) + 4 * t0Int ≤ -(2 ^ 31 : Int) - 1 := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hpos)
        rw [Int.mul_sub, Int.mul_one, Int.mul_neg] at h2
        omega
    · exact Decidable.byContradiction fun hge => by
        have h1 : (2 ^ 31 : Int) ≤ (t2Div : Int) + 4 * t0Int := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hpos)
        omega
  exact ⟨hDivEq, by omega, by omega⟩

private theorem sgFg_epi_idx_ne {outPtr : BitVec 32} {nu j : Nat}
    (houtAl : outPtr.toNat % 4 = 0) (houtLt : outPtr.toNat + 4 * (nu + 1) ≤ 0x1000) (hj : j < nu) :
    BitVec.ofNat 10 ((outPtr.toNat + 4 * j) / 4) ≠
      BitVec.ofNat 10 (outPtr.toNat / 4 + nu) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (outPtr.toNat + 4 * j) / 4 < 2 ^ 10),
    Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + nu < 2 ^ 10)] at h1
  omega

/-- Certified execution of Core 1 `sg_update_fg` (`0x0d30`).
Allows `outPtr` to equal `fPtr` or `gPtr` or be disjoint from them! -/
theorem sgUpdateFg_c1_exec {c₀ : BioCoreState} {im₀ : Imem}
    {outPtr fPtr gPtr u v ra : BitVec 32} {nu : Nat}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0d30#32)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = fPtr)
    (ha2 : c₀.regs.get .a2 = gPtr) (hs0 : c₀.regs.get .s0 = u)
    (hs1 : c₀.regs.get .s1 = v) (ht1 : c₀.regs.get .t1 = BitVec.ofNat 32 nu)
    (hra : c₀.regs.get .ra = ra)
    (hnuLo : 2 ≤ nu) (hnuHi : nu ≤ 8)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hfLoc : isLocalWordAddr fPtr ∧ fPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hgLoc : isLocalWordAddr gPtr ∧ gPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hfAlias : fPtr = outPtr ∨ fPtr.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ fPtr.toNat)
    (hgAlias : gPtr = outPtr ∨ gPtr.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ gPtr.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * imemReadS32Limbs im₀ fPtr nu +
      v.toInt * imemReadS32Limbs im₀ gPtr nu)
    (hresB :
      -(2 : Int) ^ (32 * nu + 31) ≤ (u.toInt * imemReadS32Limbs im₀ fPtr nu +
        v.toInt * imemReadS32Limbs im₀ gPtr nu) / 2 ^ 30 ∧
      (u.toInt * imemReadS32Limbs im₀ fPtr nu +
        v.toInt * imemReadS32Limbs im₀ gPtr nu) / 2 ^ 30 < (2 : Int) ^ (32 * nu + 31)) :
    let res := (u.toInt * imemReadS32Limbs im₀ fPtr nu +
      v.toInt * imemReadS32Limbs im₀ gPtr nu) / 2 ^ 30
    CoreObsIoExec 1 (sgUpdateFgC1Trace outPtr fPtr gPtr nu)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .s0 = u ∧ c'.regs.get .s1 = v ∧
        c'.regs.get .a5 =
          im'.readWord (BitVec.ofNat 10 ((outPtr + BitVec.ofNat 32 (4 * nu)).toNat / 4)) ∧
        imemReadS32Limbs im' outPtr nu = res ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + (nu + 1))) := by
  dsimp only at hresB ⊢
  have hc := c1_sgUpdateFg_cert
  unfold checkSgUpdateFgC1 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  let F := imemReadS32Limbs im₀ fPtr nu
  let G := imemReadS32Limbs im₀ gPtr nu
  let f0 := im₀.readWord (BitVec.ofNat 10 ((fPtr + BitVec.ofNat 32 (4 * 0)).toNat / 4))
  let g0 := im₀.readWord (BitVec.ofNat 10 ((gPtr + BitVec.ofNat 32 (4 * 0)).toNat / 4))
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 0x0d30) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
  have h16 : (16 : Int64).toBitVec.toNat = 16 := rfl
  have h14 : (14 : Int64).toBitVec.toNat = 14 := rfl
  have h2s : (2 : Int64).toBitVec.toNat = 2 := rfl
  let t2_0 := u * f0 + v * g0
  let c0_0 := if t2_0.ult (v * g0) then 1#32 else 0#32
  let t0_0 := rvMulhsu u f0 + rvMulhsu v g0 + c0_0
  let rP1 := { r₀ with
    a3 := v * g0, a4 := g0, t2 := t2_0, gp := rvMulhsu u f0, tp := rvMulhsu v g0 }
  let rP2 := { r₀ with
    a1 := fPtr + 4#32, a2 := gPtr + 4#32, a3 := c0_0, a4 := g0, t2 := t2_0,
    gp := rvMulhsu u f0, tp := rvMulhsu v g0, t0 := t0_0, t1 := BitVec.ofNat 32 (nu - 1) }
  have hnuSub : BitVec.ofNat 32 nu + 0xffffffff#32 = BitVec.ofNat 32 (nu - 1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ nu)] using bv32_pred_succ (n := nu -
      1) (by omega)
  have hf0Idx : fPtr.extractLsb' 2 10 =
      BitVec.ofNat 10 ((fPtr + BitVec.ofNat 32 (4 * 0)).toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using sgFg_idx_eq hfLoc.1.2 (k := 0) (by omega)
  have hg0Idx : gPtr.extractLsb' 2 10 =
      BitVec.ofNat 10 ((gPtr + BitVec.ofNat 32 (4 * 0)).toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using sgFg_idx_eq hgLoc.1.2 (k := 0) (by omega)
  have ha1' : r₀.a1 = fPtr := ha1
  have ha2' : r₀.a2 = gPtr := ha2
  have hs0' : r₀.s0 = u := hs0
  have hs1' : r₀.s1 = v := hs1
  have ht1' : r₀.t1 = BitVec.ofNat 32 nu := ht1
  have hpro1Both : SLBlock4PreS 1 fgProBlock1 r₀ im₀ [] ∧
      evalSLBlock4S fgProBlock1 r₀ im₀ [] = (rP1, im₀, [],
        [(0x0d30#32, some (false, fPtr, 4), .pure),
         (0x0d32#32, some (false, gPtr, 4), .pure),
         (0x0d34#32, none, .pure), (0x0d38#32, none, .pure), (0x0d3c#32, none, .pure),
         (0x0d40#32, none, .pure), (0x0d44#32, none, .pure)]) := by
    let p1 := { r₀ with a3 := f0 }
    let p2 := { r₀ with a3 := f0, a4 := g0 }
    let p3 := { r₀ with a3 := f0, a4 := g0, t2 := u * f0 }
    let p4 := { r₀ with a3 := f0, a4 := g0, t2 := u * f0, gp := rvMulhsu u f0 }
    let p5 := { r₀ with a3 := v * g0, a4 := g0, t2 := u * f0, gp := rvMulhsu u f0 }
    let p6 := { r₀ with
      a3 := v * g0, a4 := g0, t2 := u * f0, gp := rvMulhsu u f0, tp := rvMulhsu v g0 }
    unfold fgProBlock1
    refine slBlock4S_step_eval
      (by dsimp only [Mini4PreS, SRegs.get]; rw [ha1', hz64, BitVec.add_zero]; exact hfLoc.1)
      (r1 := p1)
      (by
        dsimp only [execMini4S, SRegs.get, SRegs.set, p1]; rw [ha1', hz64, BitVec.add_zero,
          hf0Idx]) ?_
    refine slBlock4S_step_eval
      (by dsimp only [Mini4PreS, SRegs.get, p1]; rw [ha2', hz64, BitVec.add_zero]; exact hgLoc.1)
      (r1 := p2)
      (by
        dsimp only [execMini4S, SRegs.get, SRegs.set, p1, p2]; rw [ha2', hz64, BitVec.add_zero,
          hg0Idx]) ?_
    refine slBlock4S_step_eval trivial (r1 := p3)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p2, p3]; rw [hs0']) ?_
    refine slBlock4S_step_eval trivial (r1 := p4)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p3, p4]; rw [hs0']) ?_
    refine slBlock4S_step_eval trivial (r1 := p5)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p5]; rw [hs1']) ?_
    refine slBlock4S_step_eval trivial (r1 := p6)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p5, p6]; rw [hs1']) ?_
    refine slBlock4S_step_eval trivial (r1 := rP1)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p6, rP1, t2_0]) ?_
    exact ⟨trivial, rfl⟩
  have hpro1 := slBlock4S_exec hc.1.1.1.1.1.1.1.1.1.1.1.1 (r := r₀) (r' := rP1)
    (im := im₀) (im' := im₀) (pops := []) (pops' := [])
    (tr := [(0x0d30#32, some (false, fPtr, 4), .pure),
            (0x0d32#32, some (false, gPtr, 4), .pure),
            (0x0d34#32, none, .pure), (0x0d38#32, none, .pure), (0x0d3c#32, none, .pure),
            (0x0d40#32, none, .pure), (0x0d44#32, none, .pure)]) hload
    hpro1Both.1 hpro1Both.2
  have heP1 : slBlockEndPc 0x0d30 fgProBlock1 = 0x0d46 := rfl
  rw [heP1] at hpro1
  have hpro2Both : SLBlock4PreS 1 fgProBlock2 rP1 im₀ [] ∧
      evalSLBlock4S fgProBlock2 rP1 im₀ [] = (rP2, im₀, [],
        [(0x0d46#32, none, .pure), (0x0d48#32, none, .pure), (0x0d4c#32, none, .pure),
         (0x0d4e#32, none, .pure), (0x0d50#32, none, .pure), (0x0d54#32, none, .pure)]) := by
    let q1 := { r₀ with
      a1 := fPtr + 4#32, a3 := v * g0, a4 := g0, t2 := t2_0,
      gp := rvMulhsu u f0, tp := rvMulhsu v g0 }
    let q2 := { r₀ with
      a1 := fPtr + 4#32, a3 := c0_0, a4 := g0, t2 := t2_0,
      gp := rvMulhsu u f0, tp := rvMulhsu v g0 }
    let q3 := { r₀ with
      a1 := fPtr + 4#32, a2 := gPtr + 4#32, a3 := c0_0, a4 := g0, t2 := t2_0,
      gp := rvMulhsu u f0, tp := rvMulhsu v g0 }
    let q4 := { r₀ with
      a1 := fPtr + 4#32, a2 := gPtr + 4#32, a3 := c0_0, a4 := g0, t2 := t2_0,
      gp := rvMulhsu u f0, tp := rvMulhsu v g0, t1 := BitVec.ofNat 32 (nu - 1) }
    let q5 := { r₀ with
      a1 := fPtr + 4#32, a2 := gPtr + 4#32, a3 := c0_0, a4 := g0, t2 := t2_0,
      gp := rvMulhsu u f0, tp := rvMulhsu v g0, t0 := rvMulhsu u f0 + rvMulhsu v g0,
      t1 := BitVec.ofNat 32 (nu - 1) }
    unfold fgProBlock2
    refine slBlock4S_step_eval trivial (r1 := q1)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, rP1, q1]; rw [ha1', h4]) ?_
    refine slBlock4S_step_eval trivial (r1 := q2)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q1, q2, c0_0]) ?_
    refine slBlock4S_step_eval trivial (r1 := q3)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, q2, q3]; rw [ha2', h4]) ?_
    refine slBlock4S_step_eval trivial (r1 := q4)
      (by
        dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, q3, q4]; rw [ht1', hm1,
          hnuSub]) ?_
    refine slBlock4S_step_eval trivial (r1 := q5)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q4, q5]) ?_
    refine slBlock4S_step_eval trivial (r1 := rP2)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q5, rP2, t0_0]) ?_
    exact ⟨trivial, rfl⟩
  have hpro2 := slBlock4S_exec hc.1.1.1.1.1.1.1.1.1.1.1.2 (r := rP1) (r' := rP2)
    (im := im₀) (im' := im₀) (pops := []) (pops' := [])
    (tr := [(0x0d46#32, none, .pure), (0x0d48#32, none, .pure), (0x0d4c#32, none, .pure),
            (0x0d4e#32, none, .pure), (0x0d50#32, none, .pure), (0x0d54#32, none, .pure)]) hload
    hpro2Both.1 hpro2Both.2
  have heP2 : slBlockEndPc 0x0d46 fgProBlock2 = 0x0d58 := rfl
  rw [heP2] at hpro2
  let rem0 : Int := (t2_0.toNat % 2 ^ 30 : Nat)
  have ⟨hProArith, ht0_0B⟩ := sgFg_pro_arith u v f0 g0 huv
  have hInv0 : rem0 + 2 ^ 30 * (imemReadNatLimbs im₀ outPtr 0 : Int) +
      (2 : Int) ^ (32 * 0 + 30) * ((rP2.t2.toNat / 2 ^ 30 : Nat) : Int) +
      (2 : Int) ^ (32 * 1) * rP2.t0.toInt =
      u.toInt * (imemReadNatLimbs im₀ fPtr 1 : Int) +
      v.toInt * (imemReadNatLimbs im₀ gPtr 1 : Int) := by
    simp only [imemReadNatLimbs, Nat.mul_zero, Nat.zero_add, BitVec.add_zero, rP2,
      rem0, Nat.pow_zero, Nat.one_mul]
    have hf0Eq : (im₀.readWord (BitVec.ofNat 10 (fPtr.toNat / 4))).toNat = f0.toNat := by
      simp only [f0, Nat.mul_zero, BitVec.add_zero]
    have hg0Eq : (im₀.readWord (BitVec.ofNat 10 (gPtr.toNat / 4))).toNat = g0.toNat := by
      simp only [g0, Nat.mul_zero, BitVec.add_zero]
    rw [hf0Eq, hg0Eq]
    exact sgFg_inv0_arith hProArith
  have hloop := sgUpdateFg_loop_exec (im₀ := im₀) (outPtr := outPtr) (fPtr := fPtr) (gPtr := gPtr)
    (u := u) (v := v) (ra := ra) (sp0 := c₀.regs.get .sp) (rem0 := rem0)
    hnuLo hnuHi hout hfLoc hgLoc hfAlias hgAlias huv (nu - 1) 1 rP2 im₀ (by omega) (Nat.le_refl 1)
    hload (imemAgreeOutside_refl _ _ _) hra rfl hs0 hs1
    (by simp only [rP2, Nat.sub_self, Nat.mul_zero, BitVec.add_zero]; exact ha0)
    rfl rfl rfl ht0_0B hInv0
  have hPreLoop := (hpro1.1.trans hpro2.1).trans hloop
  have hEpi := coreObsIoExec_pointwise (cid := 1)
    (tr := [(0x0dac#32, none, .pure), (0x0db0#32, none, .pure), (0x0db2#32, none, .pure),
            (0x0db4#32, none, .pure),
            (0x0db8#32, some (true, outPtr + BitVec.ofNat 32 (4 * nu), 4), .pure),
            (0x0dba#32, none, .pure)])
    (P := fun c' im' =>
      ∃ rF : SRegs, c' = rF.toCore (BitVec.ofNat 32 0x0dac) ∧
        coreImemLoaded 1 im' ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + nu) ∧
        rF.ra = ra ∧ rF.sp = c₀.regs.get .sp ∧ rF.s0 = u ∧ rF.s1 = v ∧
        rF.a0 = outPtr + BitVec.ofNat 32 (4 * nu) ∧
        rem0 + 2 ^ 30 * (imemReadNatLimbs im' outPtr nu : Int) +
          (2 : Int) ^ (32 * nu + 30) * ((rF.t2.toNat / 2 ^ 30 : Nat) : Int) +
          (2 : Int) ^ (32 * (nu + 1)) * rF.t0.toInt = u.toInt * F + v.toInt * G)
    (Q := fun c' im' =>
      coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧
      c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
      c'.regs.get .s0 = u ∧ c'.regs.get .s1 = v ∧
      c'.regs.get .a5 =
        im'.readWord (BitVec.ofNat 10 ((outPtr + BitVec.ofNat 32 (4 * nu)).toNat / 4)) ∧
      imemReadS32Limbs im' outPtr nu = (u.toInt * F + v.toInt * G) / 2 ^ 30 ∧
      imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + (nu + 1)))
    fun c₁ im₁ h_pt => by
      rcases h_pt with ⟨rF, hc1, him1L, him1Agr, hraF, hspF, hs0F, hs1F, ha0F, hInvF⟩
      let wTop := ((rF.t2.ushiftRight 16).ushiftRight 14) ||| (rF.t0 <<< 2)
      let imF := im₁.writeWord ((outPtr + BitVec.ofNat 32 (4 * nu)).extractLsb' 2 10) wTop
      let rE := { rF with a5 := wTop, t0 := rF.t0 <<< 2 }
      have hepiBoth : SLBlock4PreS 1 fgEpiBlock rF im₁ [] ∧
          evalSLBlock4S fgEpiBlock rF im₁ [] = (rE, imF, [],
            [(0x0dac#32, none, .pure), (0x0db0#32, none, .pure), (0x0db2#32, none, .pure),
             (0x0db4#32, none, .pure),
             (0x0db8#32, some (true, outPtr + BitVec.ofNat 32 (4 * nu), 4), .pure)]) := by
        let e1 := { rF with a5 := rF.t2.ushiftRight 16 }
        let e2 := { rF with a5 := (rF.t2.ushiftRight 16).ushiftRight 14 }
        let e3 := { rF with a5 := (rF.t2.ushiftRight 16).ushiftRight 14, t0 := rF.t0 <<< 2 }
        unfold fgEpiBlock
        refine slBlock4S_step_eval trivial (r1 := e1)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, e1]; rw [h16]) ?_
        refine slBlock4S_step_eval trivial (r1 := e2)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, e1, e2]; rw [h14]) ?_
        refine slBlock4S_step_eval trivial (r1 := e3)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, e2, e3]; rw [h2s]) ?_
        refine slBlock4S_step_eval trivial (r1 := rE)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, e3, rE, wTop]) ?_
        refine slBlock4S_step_eval
          (by
            dsimp only [Mini4PreS, SRegs.get, rE]; rw [ha0F, hz64,
              BitVec.add_zero]; exact isCoreStackAddr_off hout.1 (k := nu) (by omega))
          (r1 := rE) (im1 := imF)
          (by dsimp only [execMini4S, SRegs.get, rE, imF]; rw [ha0F, hz64, BitVec.add_zero]) ?_
        exact ⟨trivial, rfl⟩
      have hepiBlk := slBlock4S_exec hc.1.2 (r := rF) (r' := rE) (im := im₁) (im' := imF)
        (pops := []) (pops' := [])
        (tr := [(0x0dac#32, none, .pure), (0x0db0#32, none, .pure), (0x0db2#32, none, .pure),
                (0x0db4#32, none, .pure),
                (0x0db8#32, some (true, outPtr + BitVec.ofNat 32 (4 * nu), 4), .pure)]) him1L
        hepiBoth.1 hepiBoth.2
      have heEpi : slBlockEndPc 0x0dac fgEpiBlock = 0x0dba := rfl
      rw [heEpi] at hepiBlk
      have hret := retS_exec hc.2 rE imF hepiBlk.2
      refine (hepiBlk.1.trans hret).conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc1, him'⟩)
        fun c' im' ⟨hc', him'⟩ => ?_
      rw [hc', him']
      have hIdxTop : BitVec.ofNat 10 ((outPtr + BitVec.ofNat 32 (4 * nu)).toNat / 4) =
          (outPtr + BitVec.ofNat 32 (4 * nu)).extractLsb' 2 10 :=
        (sgFg_idx_eq hout.1.2.2 (by omega)).symm
      have hReadTop : imF.readWord (BitVec.ofNat 10 ((outPtr +
        BitVec.ofNat 32 (4 * nu)).toNat / 4)) =
          wTop := by
        rw [hIdxTop]
        exact WordMem.readWord_writeWord_same _ _ _
      have hLowEq : imemReadNatLimbs imF outPtr nu = imemReadNatLimbs im₁ outPtr nu := by
        refine imemReadNatLimbs_congr fun j hj => ?_
        dsimp only [imF]
        rw [sgFg_out_idx hout (Nat.le_refl nu),
          bv32_add_const_toNat (by have := hout.2; omega)]
        exact imemReadWord_writeWord_ne _ (sgFg_epi_idx_ne hout.1.2.2 hout.2 hj).symm _
      have hremB : 0 ≤ rem0 ∧ rem0 < 2 ^ 30 :=
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))⟩
      have ht2DivLt : rF.t2.toNat / 2 ^ 30 < 4 := Nat.div_lt_of_lt_mul rF.t2.isLt
      have ⟨hDivEq, ht0Range⟩ := sgFg_epi_arith hremB ht2DivLt
        (imemReadNatLimbs_lt im₁ outPtr nu) hdvd hInvF hresB
      have hwTopInt : wTop.toInt = ((rF.t2.toNat / 2 ^ 30 : Nat) : Int) + 4 * rF.t0.toInt :=
        bv32_shr16_14_or_shl2_toInt rF.t2 rF.t0 ht0Range.1 ht0Range.2
      have hS32Eq : imemReadS32Limbs imF outPtr nu = (u.toInt * F + v.toInt * G) / 2 ^ 30 := by
        unfold imemReadS32Limbs
        rw [hLowEq, hReadTop, hwTopInt, hDivEq]
      refine ⟨hepiBlk.2, rfl, rfl, by rw [show rE.ra = ra from hraF]; rfl,
        hspF, hraF, hs0F, hs1F, hReadTop.symm, hS32Eq,
        sgFg_write_agr hout (Nat.le_refl nu) him1Agr⟩
  have hFinal := hPreLoop.trans hEpi
  have hTrEq : (([(0x0d30#32, some (false, fPtr, 4), .pure),
      (0x0d32#32, some (false, gPtr, 4), .pure),
      (0x0d34#32, none, .pure), (0x0d38#32, none, .pure), (0x0d3c#32, none, .pure),
      (0x0d40#32, none, .pure), (0x0d44#32, none, .pure)] ++
      [(0x0d46#32, none, .pure), (0x0d48#32, none, .pure), (0x0d4c#32, none, .pure),
       (0x0d4e#32, none, .pure), (0x0d50#32, none, .pure), (0x0d54#32, none, .pure)]) ++
      sgUpdateFgLoopTrace outPtr fPtr gPtr 1 (nu - 1)) ++
      [(0x0dac#32, none, .pure), (0x0db0#32, none, .pure), (0x0db2#32, none, .pure),
       (0x0db4#32, none, .pure),
       (0x0db8#32, some (true, outPtr + BitVec.ofNat 32 (4 * nu), 4), .pure),
       (0x0dba#32, none, .pure)] =
      sgUpdateFgC1Trace outPtr fPtr gPtr nu := by
    simp only [sgUpdateFgC1Trace, List.cons_append, List.nil_append]
  rw [hTrEq] at hFinal
  exact hFinal.conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc0Eq.symm, him'⟩) (fun _ _ h => h)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
