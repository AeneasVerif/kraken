/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrEngine

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section

private theorem exec_step_eval {cid : CoreId} {pc sz : Nat} {op : MiniOp4}
    {rest : List (Nat × MiniOp4 × Nat)} {r r1 r2 : SRegs} {im im1 im2 : Imem}
    {pops pops1 pops2 : List (BitVec 32)} {st : CoreStepSpec} {tr : List CoreStepSpec}
    (hp : Mini4PreS cid op r pops)
    (he : execMini4S op pc sz r im pops = (r1, im1, pops1, st))
    (hrest : SLBlock4PreS cid rest r1 im1 pops1 ∧ evalSLBlock4S rest r1 im1 pops1 = (r2, im2, pops2,
      tr)) :
    SLBlock4PreS cid ((pc, op, sz) :: rest) r im pops ∧
    evalSLBlock4S ((pc, op, sz) :: rest) r im pops = (r2, im2, pops2, st :: tr) := by
  unfold SLBlock4PreS evalSLBlock4S
  rw [he]; dsimp only; rw [hrest.2]
  exact ⟨⟨hp, hrest.1⟩, rfl⟩

/-- Pre-reduction execution of `FE_SQR_COMPACT` from `basePc` to `redPc` (`basePc - 560`). -/
theorem feSqrCompactPreRed_exec {cid : CoreId} {basePc redPc : Nat}
    (hc : checkFeSqrCompact cid basePc = true)
    (hge : 88 ≤ basePc) (hfit : basePc + 644 < 0x10000) (hev : basePc % 2 = 0)
    (hred : redPc + 1180 = basePc + 620)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr cid (sp0 - 80#32))
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    let x := imemReadFe8 im₀ xPtr
    let T := combaSqr16 x
    let sp1 := sp0 - 80#32
    CoreObsIoExec cid (feSqrCompactPreRedTrace basePc sp0 xPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 redPc ∧ c'.regs.get .sp = sp1 ∧ c'.regs.get .t2 = T.hi.l7 ∧
        imemReadFe8 im' sp1 = T.lo ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = T.hi.l0 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = T.hi.l1 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 40#32).toNat / 4)) = T.hi.l2 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 44#32).toNat / 4)) = T.hi.l3 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 48#32).toNat / 4)) = T.hi.l4 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 52#32).toNat / 4)) = T.hi.l5 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 56#32).toNat / 4)) = T.hi.l6 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 64#32).toNat / 4)) = ra ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 68#32).toNat / 4)) = outPtr ∧
        imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 20)) := by
  dsimp only
  unfold checkFeSqrCompact at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  let x := imemReadFe8 im₀ xPtr
  obtain ⟨T, hTeq⟩ : ∃ v, combaSqr16 x = v := ⟨_, rfl⟩
  rw [hTeq]
  let sp1 := sp0 - 80#32
  have hsp1ToNat : sp1.toNat = sp0.toNat - 80 := by
    rw [show sp1 = sp0 - 80#32 from rfl, BitVec.toNat_sub]
    have : (80#32 : BitVec 32).toNat = 80 := rfl; omega
  have hsp1Fit : sp1.toNat + 80 ≤ 0x1000 := by omega
  have hsp1Al : sp1.toNat % 4 = 0 := hsp1.2.2
  have hsp1Add : ∀ k : Nat,
    k < 20 → (sp1 + BitVec.ofNat 32 (4 * k)).toNat / 4 = sp1.toNat / 4 + k := by
    intro k hk; rw [bv32_add_const_toNat (by omega)]; omega
  have hspSub80 : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp1 := by
    have h : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := by
      rw [show (-80 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4294967216 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [h, ← BitVec.sub_eq_add_neg]
  have hxR : ∀ (j : Nat), j < 8 →
      im₀.readWord ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      match j with
      | 0 => x.l0 | 1 => x.l1 | 2 => x.l2 | 3 => x.l3
      | 4 => x.l4 | 5 => x.l5 | 6 => x.l6 | _ => x.l7 := by
    intro j hj
    have hidx : (xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 =
        BitVec.ofNat 10 ((xPtr + BitVec.ofNat 32 (4 * j)).toNat / 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
      simp only [Nat.shiftRight_eq_div_pow]
    rw [hidx]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero, x, imemReadFe8]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 basePc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0' : r₀.sp = sp0 := hspReg; have hra' : r₀.ra = ra := hra
  have ha0' : r₀.a0 = outPtr := ha0; have ha1' : r₀.a1 = xPtr := ha1
  let rP1 := { r₀ with
    a1 := x.l0, a2 := x.l1, s0 := x.l2, s1 := x.l3, gp := x.l4,
    tp := x.l5, a3 := x.l5, x26 := x.l6, x27 := x.l7 }
  have hpro1 := slBlock4S_exec hc.1.1.1.1.2 (r := r₀) (r' := rP1) (im := im₀) (im' := im₀)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 basePc, some (false, xPtr + 4#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 2), some (false, xPtr + 8#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 4), some (false, xPtr + 12#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 6), some (false, xPtr + 20#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 8), some (false, xPtr + 16#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 12), some (false, xPtr + 24#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 16), some (false, xPtr + 28#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 20), none, .pure),
            (BitVec.ofNat 32 (basePc + 22), some (false, xPtr, 4), .pure)]) hload
    (by
      simp only [sqcProBlock1, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, ha1',
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
      exact ⟨isLocalWordAddr_off hx.1 (k := 1) (by omega),
        isLocalWordAddr_off hx.1 (k := 2) (by omega),
        isLocalWordAddr_off hx.1 (k := 3) (by omega), isLocalWordAddr_off hx.1 (k := 5) (by omega),
        isLocalWordAddr_off hx.1 (k := 4) (by omega), isLocalWordAddr_off hx.1 (k := 6) (by omega),
        isLocalWordAddr_off hx.1 (k := 7) (by omega), trivial, hx.1, trivial⟩)
    (by
      have hx0 : im₀.readWord (xPtr.extractLsb' 2 10) = x.l0 := by
        simpa only [Nat.mul_zero, BitVec.add_zero] using hxR 0 (by decide)
      dsimp only [sqcProBlock1, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, rP1]
      simp only [ha1', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
        BitVec.add_zero, BitVec.zero_add, hx0,
        hxR 1 (by decide), hxR 2 (by decide), hxR 3 (by decide), hxR 4 (by decide),
        hxR 5 (by decide), hxR 6 (by decide), hxR 7 (by decide)])
  let imP := ((im₀.writeWord ((sp1 + 64#32).extractLsb' 2 10) ra).writeWord ((sp1 +
    68#32).extractLsb' 2 10) outPtr).writeWord
    (sp1.extractLsb' 2 10) (x.l0 * x.l0)
  let rP2 := { rP1 with
    sp := sp1, t2 := 0#32, a5 := 0#32, t0 := x.l0 * x.l1, t1 := rvMulhu x.l0 x.l1,
    a3 := x.l0 * x.l0, a0 := rvMulhu x.l0 x.l0 }
  have hpro2Both :
      SLBlock4PreS cid (sqcProBlock2 basePc) rP1 im₀ [] ∧
      evalSLBlock4S (sqcProBlock2 basePc) rP1 im₀ [] = (rP2, imP, [],
        [(BitVec.ofNat 32 (basePc + 24), none, .pure),
         (BitVec.ofNat 32 (basePc + 26), some (true, sp1 + 64#32, 4), .pure),
         (BitVec.ofNat 32 (basePc + 28), some (true, sp1 + 68#32, 4), .pure),
         (BitVec.ofNat 32 (basePc + 30), none, .pure),
         (BitVec.ofNat 32 (basePc + 32), none, .pure),
         (BitVec.ofNat 32 (basePc + 34), none, .pure),
         (BitVec.ofNat 32 (basePc + 36), none, .pure),
         (BitVec.ofNat 32 (basePc + 40), none, .pure),
         (BitVec.ofNat 32 (basePc + 44), some (true, sp1, 4), .pure),
         (BitVec.ofNat 32 (basePc + 48), none, .pure),
         (BitVec.ofNat 32 (basePc + 52), none, .pure)]) := by
    have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    have h64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := rfl
    have h68 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := rfl
    let r1 := { rP1 with sp := sp1 }
    let im1 := im₀.writeWord ((sp1 + 64#32).extractLsb' 2 10) ra
    let im2 := im1.writeWord ((sp1 + 68#32).extractLsb' 2 10) outPtr
    let r4 := { r1 with t2 := 0#32 }
    let r5 := { r4 with a5 := 0#32 }
    let r6 := { r5 with t0 := 0#32 }
    let r7 := { r6 with a3 := x.l0 * x.l0 }
    let r8 := { r7 with a0 := rvMulhu x.l0 x.l0 }
    let r10 := { r8 with t0 := x.l0 * x.l1 }
    unfold sqcProBlock2
    refine exec_step_eval trivial (r1 := r1) (by
      dsimp only [execMini4S, evalImmOp4, SRegs.get,
        SRegs.set, rP1, r1]; rw [hsp0', hspSub80]) ?_
    refine exec_step_eval (by
      dsimp only [Mini4PreS, SRegs.get,
        r1]; rw [h64]; exact isCoreStackAddr_off hsp1 (k := 16) (by omega))
      (r1 := r1) (im1 := im1) (by
        dsimp only [execMini4S, SRegs.get, r1, rP1, im1]; rw [h64,
          hra']) ?_
    refine exec_step_eval (by
      dsimp only [Mini4PreS, SRegs.get,
        r1]; rw [h68]; exact isCoreStackAddr_off hsp1 (k := 17) (by omega))
      (r1 := r1) (im1 := im2) (by
        dsimp only [execMini4S, SRegs.get, r1, rP1, im2]; rw [h68,
          ha0']) ?_
    refine exec_step_eval trivial (r1 := r4) (by
      dsimp only [execMini4S, evalImmOp4, SRegs.get,
        SRegs.set, r1, r4]; rw [hz64, BitVec.zero_add]) ?_
    refine exec_step_eval trivial (r1 := r5) (by
      dsimp only [execMini4S, evalImmOp4, SRegs.get,
        SRegs.set, r4, r5]; rw [hz64, BitVec.zero_add]) ?_
    refine exec_step_eval trivial (r1 := r6) (by
      dsimp only [execMini4S, evalImmOp4, SRegs.get,
        SRegs.set, r5, r6]; rw [hz64, BitVec.zero_add]) ?_
    refine exec_step_eval trivial (r1 := r7) (by
      dsimp only [execMini4S, evalBinOp4, SRegs.get,
        SRegs.set, r6, r7]) ?_
    refine exec_step_eval trivial (r1 := r8) (by
      dsimp only [execMini4S, evalBinOp4, SRegs.get,
        SRegs.set, r7, r8]) ?_
    refine exec_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, r8]; rw [hz64,
        BitVec.add_zero]; exact hsp1)
      (r1 := r8) (im1 := imP) (by
        dsimp only [execMini4S, SRegs.get, r8, r7, r6, r5, r4, r1, imP,
          im2, im1]; rw [hz64, BitVec.add_zero]) ?_
    refine exec_step_eval trivial (r1 := r10) (by
      dsimp only [execMini4S, evalBinOp4, SRegs.get,
        SRegs.set, r8, r10]) ?_
    refine exec_step_eval trivial (r1 := rP2) (by
      dsimp only [execMini4S, evalBinOp4, SRegs.get,
        SRegs.set, r10, r8, r7, r6, r5, r4, r1, rP2]) ?_
    exact ⟨trivial, rfl⟩
  have hpro2 := slBlock4S_exec hc.1.1.1.2 (r := rP1) (r' := rP2) (im := im₀) (im' := imP)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 24), none, .pure),
            (BitVec.ofNat 32 (basePc + 26), some (true, sp1 + 64#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 28), some (true, sp1 + 68#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 30), none, .pure),
            (BitVec.ofNat 32 (basePc + 32), none, .pure),
            (BitVec.ofNat 32 (basePc + 34), none, .pure),
            (BitVec.ofNat 32 (basePc + 36), none, .pure),
            (BitVec.ofNat 32 (basePc + 40), none, .pure),
            (BitVec.ofNat 32 (basePc + 44), some (true, sp1, 4), .pure),
            (BitVec.ofNat 32 (basePc + 48), none, .pure),
            (BitVec.ofNat 32 (basePc + 52), none, .pure)]) hpro1.2 hpro2Both.1 hpro2Both.2
  rw [show slBlockEndPc basePc (sqcProBlock1 basePc) = basePc + 24 from rfl] at hpro1
  rw [show slBlockEndPc (basePc + 24) (sqcProBlock2 basePc) = basePc + 56 from rfl] at hpro2
  have himPA : imemAgreeOutside im₀ imP (sp1.toNat / 4) (sp1.toNat / 4 + 20) := by
    have hw : ∀ (imX : Imem) (i : Nat) (v : BitVec 32), i < 20 →
        imemAgreeOutside im₀ imX (sp1.toNat / 4) (sp1.toNat / 4 + 20) →
        imemAgreeOutside im₀ (imX.writeWord ((sp1 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) v)
          (sp1.toNat / 4) (sp1.toNat / 4 + 20) := by
      intro imX i v hi hagr w hw1024 hwOut
      have hidx : (sp1 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 =
        BitVec.ofNat 10 (sp1.toNat / 4 + i) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
        simp only [Nat.shiftRight_eq_div_pow]; omega
      rw [hidx]
      have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (sp1.toNat / 4 + i) := by
        intro heq; have h1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
            Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + i < 2 ^ 10)] at h1; omega
      have hwr : (imX.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 +
        i)) v).readWord (BitVec.ofNat 10 w) =
          imX.readWord (BitVec.ofNat 10 w) := by
        apply WordMem.readWord_writeWord_ne; exact hne.symm
      rw [hwr]; exact hagr w hw1024 hwOut
    have h1 := hw im₀ 16 ra (by decide) (imemAgreeOutside_refl _ _ _)
    have h2 := hw _ 17 outPtr (by decide) h1
    simpa only [imP, Nat.mul_zero, BitVec.add_zero] using hw _ 0 (x.l0 * x.l0) (by decide) h2
  have hEndEq : sqcStepsEndPc (basePc + 56) sqcProgram = basePc + 616 := by
    simp only [sqcProgram, sqcStepsEndPc, sqcStepSize]
  have hbody := sqcSteps_exec hc.1.1.1.1.1 hge (by omega) hev (basePc + 56) sqcProgram rP2 im₀ imP
    hc.1.1.2 (by decide) (by rw [hEndEq]; omega) (by omega) hpro2.2 ⟨hsp1, hsp1Fit⟩ himPA
  rw [hEndEq] at hbody
  obtain ⟨rB, imF, hBodyEq⟩ : ∃ rB imF,
    sqcStepsEval (basePc + 56) sqcProgram rP2 imP = (rB, imF) := ⟨_, _, rfl⟩
  rw [hBodyEq] at hbody; dsimp only at hbody
  have hEval :=
    sqcProgram_eval_eq basePc x sp1 rP2 imP rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hTeq, hBodyEq] at hEval; dsimp only at hEval
  obtain ⟨hrBsp, hrBt2, himFEq⟩ := hEval
  -- Final add t2, a0, a5 (+616) and jal x0, -1180 (+620)
  let rFin := { rB with t2 := rB.a0 + rB.a5 }
  have hadd := slBlock4S_exec hc.1.2 (r := rB) (r' := rFin) (im := imF) (im' := imF)
    (pops := []) (pops' := []) (tr := [(BitVec.ofNat 32 (basePc + 616), none, .pure)]) hbody.2.1
    (by dsimp only [SLBlock4PreS, Mini4PreS]; exact ⟨trivial, trivial⟩)
    (by dsimp only [evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, rFin])
  rw [show slBlockEndPc (basePc + 616) [(basePc + 616, .bin .add .t2 .a0 .a5, 4)] =
    basePc + 620 from rfl] at hadd
  have hjal := jal0S_exec hc.2 rFin imF hbody.2.1 (tgtPc := redPc) (by
    have h1 : (BitVec.ofNat 32 (basePc + 620) + (-1180 : Int64).toBitVec.setWidth 32) =
      BitVec.ofNat 32 redPc := by
      rw [show (-1180 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4294966116 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [h1]; exact bv32_even_and_not1 (by omega) (by omega))
  have hall := (((hpro1.1.trans hpro2.1).trans hbody.1).trans hadd.1).trans hjal
  have hall' : CoreObsIoExec cid (feSqrCompactPreRedTrace basePc sp0 xPtr)
      (fun c0 im0 => c0 = r₀.toCore (BitVec.ofNat 32 basePc) ∧ im0 = im₀)
      (fun c0 im0 => c0 = rFin.toCore (BitVec.ofNat 32 redPc) ∧ im0 = imF) := by
    dsimp only [feSqrCompactPreRedTrace]
    have htr : ((([(BitVec.ofNat 32 basePc, some (false, xPtr + 4#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 2), some (false, xPtr + 8#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 4), some (false, xPtr + 12#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 6), some (false, xPtr + 20#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 8), some (false, xPtr + 16#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 12), some (false, xPtr + 24#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 16), some (false, xPtr + 28#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 20), none, .pure),
        (BitVec.ofNat 32 (basePc + 22), some (false, xPtr, 4), .pure)] ++
       [(BitVec.ofNat 32 (basePc + 24), none, .pure),
        (BitVec.ofNat 32 (basePc + 26), some (true, sp1 + 64#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 28), some (true, sp1 + 68#32, 4), .pure),
        (BitVec.ofNat 32 (basePc + 30), none, .pure),
        (BitVec.ofNat 32 (basePc + 32), none, .pure),
        (BitVec.ofNat 32 (basePc + 34), none, .pure),
        (BitVec.ofNat 32 (basePc + 36), none, .pure),
        (BitVec.ofNat 32 (basePc + 40), none, .pure),
        (BitVec.ofNat 32 (basePc + 44), some (true, sp1, 4), .pure),
        (BitVec.ofNat 32 (basePc + 48), none, .pure),
        (BitVec.ofNat 32 (basePc + 52), none, .pure)]) ++
       sqcStepsTrace basePc rP2.sp (basePc + 56) sqcProgram) ++
       [(BitVec.ofNat 32 (basePc + 616), none, .pure)]) ++
       [(BitVec.ofNat 32 (basePc + 620), none, .pure)] =
      [(BitVec.ofNat 32 basePc, some (false, xPtr + 4#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 2), some (false, xPtr + 8#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 4), some (false, xPtr + 12#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 6), some (false, xPtr + 20#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 8), some (false, xPtr + 16#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 12), some (false, xPtr + 24#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 16), some (false, xPtr + 28#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 20), none, .pure),
       (BitVec.ofNat 32 (basePc + 22), some (false, xPtr, 4), .pure)] ++
      [(BitVec.ofNat 32 (basePc + 24), none, .pure),
       (BitVec.ofNat 32 (basePc + 26), some (true, sp0 - 80#32 + 64#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 28), some (true, sp0 - 80#32 + 68#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 30), none, .pure),
       (BitVec.ofNat 32 (basePc + 32), none, .pure),
       (BitVec.ofNat 32 (basePc + 34), none, .pure),
       (BitVec.ofNat 32 (basePc + 36), none, .pure),
       (BitVec.ofNat 32 (basePc + 40), none, .pure),
       (BitVec.ofNat 32 (basePc + 44), some (true, sp0 - 80#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 48), none, .pure),
       (BitVec.ofNat 32 (basePc + 52), none, .pure)] ++
      sqcStepsTrace basePc (sp0 - 80#32) (basePc + 56) sqcProgram ++
      [(BitVec.ofNat 32 (basePc + 616), none, .pure),
       (BitVec.ofNat 32 (basePc + 620), none, .pure)] := by
      have hspR : rP2.sp = sp0 - 80#32 := rfl
      rw [hspR]; simp only [sp1, List.append_assoc, List.cons_append, List.nil_append]
    exact htr ▸ hall
  -- O(1) slot verification on imF!
  have hRw : ∀ (imX : Imem) (i j : Nat) (v : BitVec 32), i < 20 → j < 20 →
      (imX.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + i)) v).readWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
      if i = j then v else imX.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) := by
    intro imX i j v hi hj
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, WordMem.readWord_writeWord_same]
    · simp only [hij, ↓reduceIte]
      apply WordMem.readWord_writeWord_ne
      intro heq; have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + j < 2 ^ 10),
          Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + i < 2 ^ 10)] at h1; omega
  have hIdx0 : sp1.extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
  have hIdx : ∀ i : Nat, i < 20 →
      (sp1 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + i) := by
    intro i hi; apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have hImRead : ∀ (j : Nat), j < 18 → j ≠ 15 →
      imF.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
      [T.lo.l0, T.lo.l1, T.lo.l2, T.lo.l3, T.lo.l4, T.lo.l5, T.lo.l6, T.lo.l7,
       T.hi.l0, T.hi.l1, T.hi.l2, T.hi.l3, T.hi.l4, T.hi.l5, T.hi.l6, 0#32, ra, outPtr].getD j
        0#32 := by
    intro j hj hj15
    have hRwJ : ∀ (imX : Imem) (i : Nat) (v : BitVec 32), i < 20 →
        (imX.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + i)) v).readWord
          (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
        if i = j then v else imX.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) :=
      fun imX i v hi => hRw imX i j v hi (by omega)
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 16 ∨ j = 17 := by omega
    rw [himFEq]
    dsimp only [imP]
    rw [hIdx0, hIdx 1 (by decide), hIdx 2 (by decide), hIdx 3 (by decide), hIdx 4 (by decide),
      hIdx 5 (by decide), hIdx 6 (by decide), hIdx 7 (by decide), hIdx 8 (by decide),
      hIdx 9 (by decide), hIdx 10 (by decide), hIdx 11 (by decide), hIdx 12 (by decide),
      hIdx 13 (by decide), hIdx 14 (by decide), hIdx 16 (by decide), hIdx 17 (by decide),
      hRwJ _ 14 _ (by decide), hRwJ _ 13 _ (by decide), hRwJ _ 12 _ (by decide),
      hRwJ _ 11 _ (by decide), hRwJ _ 10 _ (by decide), hRwJ _ 9 _ (by decide),
      hRwJ _ 8 _ (by decide), hRwJ _ 7 _ (by decide), hRwJ _ 6 _ (by decide),
      hRwJ _ 5 _ (by decide), hRwJ _ 4 _ (by decide), hRwJ _ 3 _ (by decide),
      hRwJ _ 2 _ (by decide), hRwJ _ 1 _ (by decide), hRwJ _ 0 _ (by decide),
      hRwJ _ 17 _ (by decide), hRwJ _ 16 _ (by decide)]
    have hTl0 : x.l0 * x.l0 = T.lo.l0 := by
      have hb2 : ∀ (p : BitVec 32 × BitVec 32) (f : BitVec 32 → BitVec 32 → Fe16),
          (∀ a b, x.l0 * x.l0 = (f a b).lo.l0) → x.l0 * x.l0 = (sqcB2 p f).lo.l0 :=
        fun p f hf => hf p.1 p.2
      have hb3 : ∀ (p : BitVec 32 × BitVec 32 × BitVec 32) (f : BitVec 32 → BitVec 32 → BitVec 32 →
        Fe16),
          (∀ a b c, x.l0 * x.l0 = (f a b c).lo.l0) → x.l0 * x.l0 = (sqcB3 p f).lo.l0 :=
        fun p f hf => hf p.1 p.2.1 p.2.2
      rw [← hTeq]; unfold combaSqr16
      repeat (first | exact rfl | (apply hb2; intro _ _) | (apply hb3; intro _ _ _))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact hTl0
    all_goals rfl
  refine hall'.conseq (fun _ _ h => ⟨h.1.trans hc0Eq.symm, h.2⟩) fun c' im' h => ?_
  rcases h with ⟨hc', him'⟩
  rw [hc', him']
  have hIm0 : imF.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) = T.lo.l0 :=
    hImRead 0 (by decide) (by decide)
  have hlo : imemReadFe8 imF sp1 = T.lo := by
    unfold imemReadFe8
    simp only [hIm0,
      hsp1Add 1 (by decide), hsp1Add 2 (by decide), hsp1Add 3 (by decide),
      hsp1Add 4 (by decide), hsp1Add 5 (by decide), hsp1Add 6 (by decide), hsp1Add 7 (by decide),
      hImRead 1 (by decide) (by decide),
      hImRead 2 (by decide) (by decide), hImRead 3 (by decide) (by decide),
      hImRead 4 (by decide) (by decide), hImRead 5 (by decide) (by decide),
      hImRead 6 (by decide) (by decide), hImRead 7 (by decide) (by decide)]
    rfl
  refine ⟨hbody.2.1, rfl, rfl, rfl, hrBsp, hrBt2, hlo,
    by rw [hsp1Add 8 (by decide)]; exact hImRead 8 (by decide) (by decide),
    by rw [hsp1Add 9 (by decide)]; exact hImRead 9 (by decide) (by decide),
    by rw [hsp1Add 10 (by decide)]; exact hImRead 10 (by decide) (by decide),
    by rw [hsp1Add 11 (by decide)]; exact hImRead 11 (by decide) (by decide),
    by rw [hsp1Add 12 (by decide)]; exact hImRead 12 (by decide) (by decide),
    by rw [hsp1Add 13 (by decide)]; exact hImRead 13 (by decide) (by decide),
    by rw [hsp1Add 14 (by decide)]; exact hImRead 14 (by decide) (by decide),
    by rw [hsp1Add 16 (by decide)]; exact hImRead 16 (by decide) (by decide),
    by rw [hsp1Add 17 (by decide)]; exact hImRead 17 (by decide) (by decide),
    hbody.2.2⟩

private theorem feSqr_compact_exec {cid : CoreId} {basePc redPc : Nat} {foldPc : BitVec 32}
    (hcert : checkFeSqrCompact cid basePc = true)
    (hge : 88 ≤ basePc) (hfit : basePc + 644 < 0x10000) (hev : basePc % 2 = 0)
    (hredEq : redPc + 1180 = basePc + 620)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr cid (sp0 - 80#32))
    (hout : isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hredFn : ∀ {c₁ : BioCoreState} {im₁ : Imem} {T : Fe16},
      coreImemLoaded cid im₁ → c₁.trapped = false → c₁.pendingWb = none →
      c₁.pc = BitVec.ofNat 32 redPc → c₁.regs.get .sp = sp0 - 80#32 → c₁.regs.get .t2 = T.hi.l7 →
      (isCoreStackAddr cid (sp0 - 80#32) ∧ (sp0 - 80#32).toNat + 72 ≤ 0x1000) →
      (isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) →
      T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) →
      imemReadFe8 im₁ (sp0 - 80#32) = T.lo →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 32#32).toNat / 4)) = T.hi.l0 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 36#32).toNat / 4)) = T.hi.l1 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 40#32).toNat / 4)) = T.hi.l2 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 44#32).toNat / 4)) = T.hi.l3 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 48#32).toNat / 4)) = T.hi.l4 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 52#32).toNat / 4)) = T.hi.l5 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 56#32).toNat / 4)) = T.hi.l6 →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 64#32).toNat / 4)) = ra →
      im₁.readWord (BitVec.ofNat 10 ((sp0 - 80#32 + 68#32).toNat / 4)) = outPtr →
      CoreObsIoExec cid (montRed8LazyTrace (BitVec.ofNat 32 redPc) foldPc (sp0 - 80#32) outPtr ra)
        (fun c im => c = c₁ ∧ im = im₁)
        (fun c' im' =>
          coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
          c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 - 80#32 + 80#32 ∧
          (imemReadFe8 im' outPtr).val = montRed8LazyVal T.val ∧
          (imemReadFe8 im' outPtr).val * 2 ^ 256 % p256 = T.val % p256 ∧
          (∀ a b : Nat, T.val = a * b → (imemReadFe8 im' outPtr).val % p256 = montMul a b) ∧
          imemAgreeOutside im₁ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))) :
    let x := imemReadFe8 im₀ xPtr
    CoreObsIoExec cid (feSqrCompactTrace basePc (BitVec.ofNat 32 redPc) foldPc sp0 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (x.val * x.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 + 20 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let x := imemReadFe8 im₀ xPtr
  obtain ⟨T, hTeq⟩ : ∃ v, v = combaSqr16 x := ⟨_, rfl⟩
  have ⟨hTval, hTle⟩ : T.val = x.val * x.val ∧ T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    hTeq ▸ combaSqr16_val x
  have hpre := feSqrCompactPreRed_exec hcert hge hfit hev hredEq
    hload hnt hnp hpc hspReg hra ha0 ha1 hspGe hspLe hsp1 hx
  dsimp only at hpre; rw [← hTeq] at hpre
  have hsp1Fit : (sp0 - 80#32).toNat + 72 ≤ 0x1000 := by
    rw [BitVec.toNat_sub, show (80#32 : BitVec 32).toNat = 80 from rfl]; omega
  refine hpre.trans (coreObsIoExec_pointwise fun _ _ h1 => ?_)
  rcases h1 with ⟨h1L, h1nt, h1np, h1pc, h1sp, h1t2, h1lo, h1h0, h1h1, h1h2, h1h3, h1h4, h1h5,
    h1h6, h1ra, h1out, h1agr⟩
  refine (hredFn h1L h1nt h1np h1pc h1sp h1t2 ⟨hsp1, hsp1Fit⟩ hout hTle
    h1lo h1h0 h1h1 h1h2 h1h3 h1h4 h1h5 h1h6 h1ra h1out).conseq (fun _ _ h => h) fun _ _ h2 => ?_
  rcases h2 with ⟨h2L, h2nt, h2np, h2pc, h2a0, h2ra, h2sp, h2val, _, h2mul, h2agr⟩
  rw [BitVec.sub_add_cancel] at h2sp
  exact ⟨h2L, h2nt, h2np, h2pc, h2a0, h2ra, h2sp, hTval ▸ h2val, h2mul x.val x.val hTval,
    fun w hw1024 hw1 hw2 => (h2agr w hw1024 hw2).trans (h1agr w hw1024 hw1)⟩

/-- End-to-end Core 0 `fe_sqr` (`0x08e8` -> `.Lmont_red8_lazy@0x06b8` -> `lazyFoldAdd@0x048c`). -/
theorem feSqr_c0_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded 0 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x08e8#32)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 0 (sp0 - 80#32))
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    let x := imemReadFe8 im₀ xPtr
    CoreObsIoExec 0 (feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 sp0 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 0 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (x.val * x.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 + 20 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) :=
  feSqr_compact_exec (redPc := 0x06b8) c0_feSqr_cert (by decide) (by decide) (by decide) (by decide)
    hload hnt hnp hpc hspReg hra ha0 ha1 hspGe hspLe hsp1 hout hx montRed8Lazy_c0_exec

/-- End-to-end Core 1 `fe_sqr` (`0x092c` -> `.Lmont_red8_lazy@0x06fc` -> `lazyFoldAdd@0x0424`). -/
theorem feSqr_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x092c#32)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 1 (sp0 - 80#32))
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    let x := imemReadFe8 im₀ xPtr
    CoreObsIoExec 1 (feSqrCompactTrace 0x092c 0x06fc#32 0x0424#32 sp0 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (x.val * x.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 + 20 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) :=
  feSqr_compact_exec (redPc := 0x06fc) c1_feSqr_cert (by decide) (by decide) (by decide) (by decide)
    hload hnt hnp hpc hspReg hra ha0 ha1 hspGe hspLe hsp1 hout hx montRed8Lazy_c1_exec

/-- End-to-end Core 3 `fe_sqr` (`0x0910` -> `.Lmont_red8_lazy@0x06e0` -> `lazyFoldAdd@0x044c`). -/
theorem feSqr_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0910#32)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 3 (sp0 - 80#32))
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    let x := imemReadFe8 im₀ xPtr
    CoreObsIoExec 3 (feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 sp0 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (x.val * x.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 + 20 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) :=
  feSqr_compact_exec (redPc := 0x06e0) c3_feSqr_cert (by decide) (by decide) (by decide) (by decide)
    hload hnt hnp hpc hspReg hra ha0 ha1 hspGe hspLe hsp1 hout hx montRed8Lazy_c3_exec

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
