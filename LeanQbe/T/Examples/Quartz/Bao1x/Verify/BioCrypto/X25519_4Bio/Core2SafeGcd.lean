/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core2Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 2 SafeGCD Phase & Full-Program `CoreIoExec 2` Driver (`X25519_4Bio.Core2SafeGcd`)

Completes `Core2Driver` with Core 2's 20 SafeGCD rounds (`sg_limb0(g)` + `sg_update_de`),
final `d'[0..7] -> FIFO3` output, permanent park `.Lc2_done` (`pc = 0x0ef6`), and the
top-level zero-Kraken-TCB `core2_full_exec` theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

private noncomputable def c2SgWait8Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e60, .imm .addi .x13 .x0 256, 4), (0x0e64, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c2SgClrPopOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e68, .evClr .x13, 2), (0x0e6a, .fifoPop .x11 3, 2), (0x0e6c, .fifoPop .x12 3, 2),
   (0x0e6e, .fifoPop .x5 3, 2), (0x0e70, .fifoPop .x6 3, 2), (0x0e72, .nop, 2)]

private noncomputable def c2SgLimb0AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e74, .fifoPop .x8 2, 2), (0x0e76, .fifoPop .x9 2, 2),
   (0x0e78, .bin .mul .x15 .x8 .x11, 4), (0x0e7c, .bin .mulhsu .x3 .x8 .x11, 4),
   (0x0e80, .bin .mul .x13 .x9 .x5, 4), (0x0e84, .bin .mulhsu .x4 .x9 .x5, 4),
   (0x0e88, .bin .add .x15 .x15 .x13, 2), (0x0e8a, .bin .add .x3 .x3 .x4, 2),
   (0x0e8c, .bin .sltu .x13 .x15 .x13, 4), (0x0e90, .imm .srli .x15 .x15 30, 2),
   (0x0e92, .bin .add .x3 .x3 .x13, 2)]

private noncomputable def c2SgLimb0BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e94, .bin .mul .x13 .x8 .x12, 4), (0x0e98, .bin .mul .x14 .x9 .x6, 4),
   (0x0e9c, .bin .add .x13 .x13 .x14, 2), (0x0e9e, .bin .add .x13 .x13 .x3, 2),
   (0x0ea0, .imm .slli .x13 .x13 2, 2), (0x0ea2, .bin .or .x13 .x13 .x15, 2),
   (0x0ea4, .fifoPush 3 .x13, 2), (0x0ea6, .sw .x8 .x2 84, 2),
   (0x0ea8, .imm .addi .x13 .x0 512, 4), (0x0eac, .evSet .x13, 2),
   (0x0eae, .sw .x9 .x2 88, 2)]

private noncomputable def c2SgCallDOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eb0, .fifoPop .x8 2, 2), (0x0eb2, .fifoPop .x9 2, 2),
   (0x0eb4, .imm .addi .x10 .x2 96, 2), (0x0eb6, .bin .add .x11 .x0 .x2, 2),
   (0x0eb8, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c2SgChkRemOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ebc, .lw .x13 .x2 64, 2)]

private noncomputable def c2SgCallEOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ec0, .imm .addi .x13 .x13 (-1), 2), (0x0ec2, .sw .x13 .x2 64, 2),
   (0x0ec4, .lw .x8 .x2 84, 2), (0x0ec6, .lw .x9 .x2 88, 2),
   (0x0ec8, .imm .addi .x10 .x2 32, 2), (0x0eca, .bin .add .x11 .x0 .x2, 2),
   (0x0ecc, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def c2SgCopyHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ed0, .bin .add .x10 .x0 .x2, 2), (0x0ed2, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2SgCopyBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ed4, .lw .x14 .x10 96, 2), (0x0ed6, .sw .x14 .x10 0, 2),
   (0x0ed8, .imm .addi .x10 .x10 4, 2), (0x0eda, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2SgLoopChkOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ee0, .lw .x13 .x2 64, 2)]

private noncomputable def c2SgOutHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ee6, .imm .addi .x10 .x2 96, 2), (0x0ee8, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2SgOutBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eea, .lw .x14 .x10 0, 2), (0x0eec, .fifoPush 3 .x14, 2),
   (0x0eee, .imm .addi .x10 .x10 4, 2), (0x0ef0, .imm .addi .x6 .x6 (-1), 2)]


private theorem c2Drv_dec4 :
    decodeSLBlock4 2 0x0e60 2 = some c2SgWait8Ops ∧
    checkEvWait4At 2 0x0e66 .x14 2 = true ∧
    decodeSLBlock4 2 0x0e68 6 = some c2SgClrPopOps ∧
    decodeSLBlock4 2 0x0e74 11 = some c2SgLimb0AOps ∧
    decodeSLBlock4 2 0x0e94 11 = some c2SgLimb0BOps ∧
    decodeSLBlock4 2 0x0eb0 5 = some c2SgCallDOps ∧
    checkJal4At 2 0x0eba .x1 (-542) 2 = true ∧
    decodeSLBlock4 2 0x0ebc 1 = some c2SgChkRemOps ∧
    checkBranch4At 2 0x0ebe 0 .x13 .x0 40 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

private theorem c2Drv_dec5 :
    decodeSLBlock4 2 0x0ec0 7 = some c2SgCallEOps ∧
    checkJal4At 2 0x0ece .x1 (-562) 2 = true ∧
    decodeSLBlock4 2 0x0ed0 2 = some c2SgCopyHeadOps ∧
    decodeSLBlock4 2 0x0ed4 4 = some c2SgCopyBodyOps ∧
    checkBranch4At 2 0x0edc 1 .x6 .x0 (-8) 4 = true ∧
    decodeSLBlock4 2 0x0ee0 1 = some c2SgLoopChkOps ∧
    checkBranch4At 2 0x0ee2 1 .x13 .x0 (-130) 2 = true ∧
    checkJal4At 2 0x0ee4 .x0 (-52) 2 = true ∧
    decodeSLBlock4 2 0x0ee6 2 = some c2SgOutHeadOps ∧
    decodeSLBlock4 2 0x0eea 4 = some c2SgOutBodyOps ∧
    checkBranch4At 2 0x0ef2 1 .x6 .x0 (-8) 4 = true ∧
    checkJal4At 2 0x0ef6 .x0 0 4 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩


private theorem c2_sg_limb0_exec (f0 f1 g0 g1 q rr : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e74#32) (hsp : c0.regs.X2 = c2Sp)
    (hx11 : c0.regs.X11 = f0) (hx12 : c0.regs.X12 = f1)
    (hx5 : c0.regs.X5 = g0) (hx6 : c0.regs.X6 = g1) :
    ∃ (cL : BioCoreState) (imL : Imem),
      CoreIoExec 2
        [(0x0e74#32, .fifoPop 2 q), (0x0e76#32, .fifoPop 2 rr),
         (0x0e78#32, .pure), (0x0e7c#32, .pure), (0x0e80#32, .pure), (0x0e84#32, .pure),
         (0x0e88#32, .pure), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e90#32, .pure),
         (0x0e92#32, .pure), (0x0e94#32, .pure), (0x0e98#32, .pure), (0x0e9c#32, .pure),
         (0x0e9e#32, .pure), (0x0ea0#32, .pure), (0x0ea2#32, .pure),
         (0x0ea4#32, .fifoPush 3 (sgLimb0 q rr f0 f1 g0 g1)), (0x0ea6#32, .pure),
         (0x0ea8#32, .pure), (0x0eac#32, .evSet 512#24), (0x0eae#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cL ∧ im = imL) ∧
      coreImemLoaded 2 imL ∧
      imemAgreeOutside im0 imL 1009 1011 ∧
      imL.readWord ((c2Sp + 84#32).extractLsb' 2 10) = q ∧
      imL.readWord ((c2Sp + 88#32).extractLsb' 2 10) = rr ∧
      cL.trapped = false ∧ cL.pendingWb = none ∧
      cL.pc = 0x0eb0#32 ∧ cL.regs.X2 = c2Sp := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hx11 hx12 hx5 hx6 ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst x11; subst x12; subst x5; subst x6
  let c0' : BioCoreState :=
    ⟨0x0e74#32, ⟨x1, c2Sp, x3, x4, g0, g1, x7, x8, x9, x10, f0, f1, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hLA := coreIoExec_of_slBlock4 2 11 0x0e74 c2SgLimb0AOps c0' im0 [q, rr]
    c2Drv_dec4.2.2.2.1 hload rfl rfl rfl (by
      dsimp [SLBlock4Pre, c2SgLimb0AOps, Mini4Pre, execMini4]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2SgLimb0AOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
    setSReg, BioRegs.get, BioRegs.set, c0'] at hLA
  let a5a := q * f0
  let gpa := bv32Mulhsu q f0
  let a3a := rr * g0
  let tpa := bv32Mulhsu rr g0
  let a5b := a5a + a3a
  let gpb := gpa + tpa
  let cc : BitVec 32 := if a5b.ult a3a then 1#32 else 0#32
  let lo := a5b.ushiftRight 30
  let gpc := gpb + cc
  let cLA' : BioCoreState :=
    ⟨0x0e94#32, ⟨x1, c2Sp, gpc, tpa, g0, g1, x7, q, rr, x10, f0, f1, cc, x14, lo⟩,
     gm, em, false, none⟩
  have hLA' : CoreIoExec 2
      [(0x0e74#32, .fifoPop 2 q), (0x0e76#32, .fifoPop 2 rr),
       (0x0e78#32, .pure), (0x0e7c#32, .pure), (0x0e80#32, .pure), (0x0e84#32, .pure),
       (0x0e88#32, .pure), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e90#32, .pure),
       (0x0e92#32, .pure)]
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cLA' ∧ im = im0) := hLA.1
  have hLB := coreIoExec_of_slBlock4 2 11 0x0e94 c2SgLimb0BOps cLA' im0 []
    c2Drv_dec4.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SgLimb0BOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cLA']
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        c2_stack_ok 84 (by decide) (by decide), trivial, trivial,
        c2_stack_ok 88 (by decide) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, c2SgLimb0BOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
    setSReg, BioRegs.get, BioRegs.set, cLA'] at hLB
  rcases hLB with ⟨hexB, hldB, _, _, _⟩
  have hLB' : CoreIoExec 2
      [(0x0e94#32, .pure), (0x0e98#32, .pure), (0x0e9c#32, .pure), (0x0e9e#32, .pure),
       (0x0ea0#32, .pure), (0x0ea2#32, .pure),
       (0x0ea4#32, .fifoPush 3 (sgLimb0 q rr f0 f1 g0 g1)),
       (0x0ea6#32, .pure), (0x0ea8#32, .pure), (0x0eac#32, .evSet 512#24), (0x0eae#32, .pure)]
      (fun c im => c = cLA' ∧ im = im0)
      (fun c im => c = { cLA' with
          pc := 0x0eb0#32,
          regs := { cLA'.regs with X13 := 512#32, X14 := rr * g1 } } ∧
        im = (im0.writeWord ((c2Sp + 84#32).extractLsb' 2 10) q).writeWord
          ((c2Sp + 88#32).extractLsb' 2 10) rr) := hexB
  have hAB := hLA'.trans hLB'
  simp only [List.cons_append, List.nil_append] at hAB
  refine ⟨_, _, hAB, hldB, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro idx hidx
    rw [drv_wr_ne _ _ _ _ (by
          have : ((c2Sp + 88#32).extractLsb' 2 10).toNat = 1010 := by decide
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega),
        drv_wr_ne _ _ _ _ (by
          have : ((c2Sp + 84#32).extractLsb' 2 10).toNat = 1009 := by decide
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega)]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
  · exact drv_wr_eq _ _ _ _ rfl

private theorem c2_sg_callD_exec (u v : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0eb0#32) (hsp : c0.regs.X2 = c2Sp) :
    ∃ (cD : BioCoreState) (im1 : Imem),
      CoreIoExec 2
        ([(0x0eb0#32, .fifoPop 2 u), (0x0eb2#32, .fifoPop 2 v),
          (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
         c2SgUpdateDeTr)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cD ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Sp + 96#32).toNat / 4) ((c2Sp + 96#32).toNat / 4 + 8) ∧
      readWords im1 (c2Sp + 96#32) 8 =
        sgUpdateDeBv u v (readWords im0 c2Sp 8) (readWords im0 (c2Sp + 32#32) 8) ∧
      cD.trapped = false ∧ cD.pendingWb = none ∧
      cD.pc = 0x0ebc#32 ∧ cD.regs.X2 = c2Sp := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr; subst pw; subst pc'; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0eb0#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hCD := coreIoExec_of_slBlock4 2 5 0x0eb0 c2SgCallDOps c0' im0 [u, v]
    c2Drv_dec4.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp [SLBlock4Pre, c2SgCallDOps, Mini4Pre, execMini4]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2SgCallDOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hCD
  let cCD : BioCoreState :=
    ⟨0x0eba#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, u, v, c2Sp + 96#32, c2Sp, c2Sp + 32#32,
      x13, x14, x15⟩, gm, em, false, none⟩
  have hCD' : CoreIoExec 2
      [(0x0eb0#32, .fifoPop 2 u), (0x0eb2#32, .fifoPop 2 v),
       (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure)]
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cCD ∧ im = im0) := hCD.1
  have hJD := coreIoExec_jal4_tgt 2 0x0eba .x1 (-542) 2 0x0ebc#32 0x0c9c#32
    cCD im0 c2Drv_dec4.2.2.2.2.2.2.1 (by decide) (by decide) hload rfl rfl rfl
  let cJD : BioCoreState :=
    ⟨0x0c9c#32, ⟨0x0ebc#32, c2Sp, x3, x4, x5, x6, x7, u, v, c2Sp + 96#32, c2Sp, c2Sp + 32#32,
      x13, x14, x15⟩, gm, em, false, none⟩
  have hJD' : CoreIoExec 2 [(0x0eba#32, .pure)]
      (fun c im => c = cCD ∧ im = im0) (fun c im => c = cJD ∧ im = im0) := hJD
  rcases sg_update_de_c2_exec cJD im0 hload rfl rfl rfl
    (by dsimp only [cJD]; decide) (by dsimp only [cJD]; decide) (by dsimp only [cJD]; decide)
    (by dsimp only [cJD]; decide) (by dsimp only [cJD]; decide)
    (by dsimp only [cJD]; decide) (by dsimp only [cJD]; decide)
    (Or.inr (by dsimp only [cJD]; decide)) (Or.inr (Or.inr (by dsimp only [cJD]; decide))) with
    ⟨cD, im1, heD, hld1, hag1, hrdD, hntD, hnpD, hpcD, hspD⟩
  have hAll := hCD'.trans (hJD'.trans heD)
  simp only [List.cons_append, List.nil_append] at hAll
  refine ⟨cD, im1, hAll, hld1, hag1, hrdD, hntD, hnpD, ?_, hspD.2.1⟩
  rw [hpcD]; dsimp only [cJD]; decide

private theorem c2_sg_callE_exec (r : Nat) (hr : r < 19) (q rr : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0ec0#32) (hsp : c0.regs.X2 = c2Sp)
    (hx13 : c0.regs.X13 = BitVec.ofNat 32 (19 - r))
    (hq : im0.readWord ((c2Sp + 84#32).extractLsb' 2 10) = q)
    (hrr : im0.readWord ((c2Sp + 88#32).extractLsb' 2 10) = rr) :
    ∃ (cE : BioCoreState) (im1 : Imem),
      CoreIoExec 2
        ([(0x0ec0#32, .pure), (0x0ec2#32, .pure), (0x0ec4#32, .pure), (0x0ec6#32, .pure),
          (0x0ec8#32, .pure), (0x0eca#32, .pure), (0x0ecc#32, .pure), (0x0ece#32, .pure)] ++
         c2SgUpdateDeTr)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cE ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Sp + 32#32).toNat / 4) ((c2Sp + 32#32).toNat / 4 + 9) ∧
      readWords im1 (c2Sp + 32#32) 8 =
        sgUpdateDeBv q rr (readWords im0 c2Sp 8) (readWords im0 (c2Sp + 32#32) 8) ∧
      im1.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - (r + 1)) ∧
      cE.trapped = false ∧ cE.pendingWb = none ∧
      cE.pc = 0x0ed0#32 ∧ cE.regs.X2 = c2Sp := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hx13 ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst hx13
  let c0' : BioCoreState :=
    ⟨0x0ec0#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
      BitVec.ofNat 32 (19 - r), x14, x15⟩, gm, em, false, none⟩
  have hremDec : BitVec.ofNat 32 (19 - r) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (19 - (r + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
    rw [this]; omega
  have hCE := coreIoExec_of_slBlock4 2 7 0x0ec0 c2SgCallEOps c0' im0 [] c2Drv_dec5.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SgCallEOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set, c0']
      exact ⟨trivial, c2_stack_ok 64 (by decide) (by decide),
        c2_local_ok 84 (by decide) (by decide), c2_local_ok 88 (by decide) (by decide),
        trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2SgCallEOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hCE
  rcases hCE with ⟨hexCE, hldM, _, _, _⟩
  simp only [hremDec, show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (84 : Int64).toBitVec.setWidth 32 = 84#32 from rfl,
    show (88 : Int64).toBitVec.setWidth 32 = 88#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    drv_wr_ne _ _ _ _ (by decide : ((c2Sp + 84#32).extractLsb' 2 10 == (c2Sp +
      64#32).extractLsb' 2 10) = false),
    drv_wr_ne _ _ _ _ (by decide : ((c2Sp + 88#32).extractLsb' 2 10 == (c2Sp +
      64#32).extractLsb' 2 10) = false),
    hq, hrr, BitVec.zero_add,
    show (0x0ec0#32 : BitVec 32) + 2#32 = 0x0ec2#32 by decide,
    show (0x0ec2#32 : BitVec 32) + 2#32 = 0x0ec4#32 by decide,
    show (0x0ec4#32 : BitVec 32) + 2#32 = 0x0ec6#32 by decide,
    show (0x0ec6#32 : BitVec 32) + 2#32 = 0x0ec8#32 by decide,
    show (0x0ec8#32 : BitVec 32) + 2#32 = 0x0eca#32 by decide,
    show (0x0eca#32 : BitVec 32) + 2#32 = 0x0ecc#32 by decide,
    show (0x0ecc#32 : BitVec 32) + 2#32 = 0x0ece#32 by decide] at hexCE hldM
  let imM := im0.writeWord ((c2Sp + 64#32).extractLsb' 2 10) (BitVec.ofNat 32 (19 - (r + 1)))
  let cCE : BioCoreState :=
    ⟨0x0ece#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, q, rr, c2Sp + 32#32, c2Sp, c2Sp + 32#32,
      BitVec.ofNat 32 (19 - (r + 1)), x14, x15⟩, gm, em, false, none⟩
  have hJE := coreIoExec_jal4_tgt 2 0x0ece .x1 (-562) 2 0x0ed0#32 0x0c9c#32
    cCE imM c2Drv_dec5.2.1 (by decide) (by decide) hldM rfl rfl rfl
  let cJE : BioCoreState :=
    ⟨0x0c9c#32, ⟨0x0ed0#32, c2Sp, x3, x4, x5, x6, x7, q, rr, c2Sp + 32#32, c2Sp, c2Sp + 32#32,
      BitVec.ofNat 32 (19 - (r + 1)), x14, x15⟩, gm, em, false, none⟩
  have hJE' : CoreIoExec 2 [(0x0ece#32, .pure)]
      (fun c im => c = cCE ∧ im = imM) (fun c im => c = cJE ∧ im = imM) := hJE
  rcases sg_update_de_c2_exec cJE imM hldM rfl rfl rfl
    (by dsimp only [cJE]; decide) (by dsimp only [cJE]; decide) (by dsimp only [cJE]; decide)
    (by dsimp only [cJE]; decide) (by dsimp only [cJE]; decide)
    (by dsimp only [cJE]; decide) (by dsimp only [cJE]; decide)
    (Or.inr (by dsimp only [cJE]; decide)) (Or.inl rfl) with
    ⟨cE, im1, heE, hld1, hagE, hrdE, hntE, hnpE, hpcE, hspE⟩
  have hagM : imemAgreeOutside im0 imM 1004 1005 :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hAll := hexCE.trans (hJE'.trans heE)
  simp only [List.cons_append, List.nil_append] at hAll
  refine ⟨cE, im1, hAll, hld1, ?_, ?_, ?_, hntE, hnpE, by rw [hpcE]; dsimp only [cJE]; decide,
    hspE.2.1⟩
  · intro idx hidx
    have h32 : (c2Sp + 32#32).toNat / 4 = 996 := by decide
    dsimp only [cJE] at hagE
    rw [hagE idx (by omega), hagM idx (by omega)]
  · dsimp only [cJE] at hrdE
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hagM (by decide),
      drv_readWords_eq_of_agree (by decide) (by decide) hagM (by decide)] at hrdE
    exact hrdE
  · dsimp only [cJE] at hagE
    rw [hagE _ (by decide)]
    exact drv_wr_eq _ _ _ _ rfl

private theorem c2_sg_round_exec (r : Nat) (hr : r < 19) (st : Sg4State)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e60#32) (hsp : c0.regs.X2 = c2Sp)
    (hdM : readWords im0 c2Sp 8 = st.d)
    (heM : readWords im0 (c2Sp + 32#32) 8 = st.e)
    (hremM : im0.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - r)) :
    let rd := sg4Step r st
    CoreIoExec 2 (c2SgRoundTr r st rd)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 2 im ∧
        readWords im c2Sp 8 = rd.next.d ∧
        readWords im (c2Sp + 32#32) 8 = rd.next.e ∧
        im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - (r + 1)) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if r < 18 then 0x0e60#32 else 0x0eb0#32) ∧ c.regs.X2 = c2Sp) := by
  let rd := sg4Step r st
  -- 1. Wait bit 8 (`0x0e60..0x0e66`)
  have hW8 := coreIoExec_of_slBlock4 2 2 0x0e60 c2SgWait8Ops c0 im0 [] c2Drv_dec4.1
    hload hnt hnp hpc (by dsimp [SLBlock4Pre, c2SgWait8Ops, Mini4Pre]; exact ⟨trivial, trivial,
      trivial⟩)
  let cW8 := (evalSLBlock4 c2SgWait8Ops c0 im0 []).1
  have hW8' : CoreIoExec 2 [(0x0e60#32, .pure), (0x0e64#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cW8 ∧ im = im0) := hW8.1
  have hcW8_em : cW8.eventMask = 256#32 := by
    dsimp only [cW8, evalSLBlock4, c2SgWait8Ops, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]; decide
  have hEW := coreIoExec_evWait4 2 0x0e66 .x14 2 0x0e68#32 cW8 im0 c2Drv_dec4.2.1 (by decide)
    (by rw [hcW8_em]; decide)
    hW8.2.1 hW8.2.2.2.1 hW8.2.2.2.2
    (by dsimp only [cW8, evalSLBlock4, c2SgWait8Ops, execMini4]; rw [hpc]; decide)
  rw [hcW8_em] at hEW
  have hEW' : CoreIoExec 2 [(0x0e66#32, .evWait 256#32)]
      (fun c im => c = cW8 ∧ im = im0)
      (fun c im => ∃ v, c = { setSReg cW8 .x14 v with pc := 0x0e68#32 } ∧ im = im0) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterWait : ∀ evVal : BitVec 32,
      let cW : BioCoreState := { setSReg cW8 .x14 evVal with pc := 0x0e68#32 }
      CoreIoExec 2
        ([(0x0e68#32, .evClr 256#24),
          (0x0e6a#32, .fifoPop 3 (st.f.getD 0 0#32)), (0x0e6c#32, .fifoPop 3 (st.f.getD 1 0#32)),
          (0x0e6e#32, .fifoPop 3 (st.g.getD 0 0#32)), (0x0e70#32, .fifoPop 3 (st.g.getD 1 0#32)),
          (0x0e72#32, .pure),
          (0x0e74#32, .fifoPop 2 rd.q), (0x0e76#32, .fifoPop 2 rd.rr),
          (0x0e78#32, .pure), (0x0e7c#32, .pure), (0x0e80#32, .pure), (0x0e84#32, .pure),
          (0x0e88#32, .pure), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e90#32, .pure),
          (0x0e92#32, .pure), (0x0e94#32, .pure), (0x0e98#32, .pure), (0x0e9c#32, .pure),
          (0x0e9e#32, .pure), (0x0ea0#32, .pure), (0x0ea2#32, .pure),
          (0x0ea4#32, .fifoPush 3 rd.gNew0), (0x0ea6#32, .pure), (0x0ea8#32, .pure),
          (0x0eac#32, .evSet 512#24), (0x0eae#32, .pure),
          (0x0eb0#32, .fifoPop 2 rd.u), (0x0eb2#32, .fifoPop 2 rd.v),
          (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
         c2SgUpdateDeTr ++
         [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ec0#32, .pure), (0x0ec2#32, .pure),
          (0x0ec4#32, .pure), (0x0ec6#32, .pure), (0x0ec8#32, .pure), (0x0eca#32, .pure),
          (0x0ecc#32, .pure), (0x0ece#32, .pure)] ++
         c2SgUpdateDeTr ++
         [(0x0ed0#32, .pure), (0x0ed2#32, .pure)] ++
         (List.replicate 8 [(0x0ed4#32, .pure), (0x0ed6#32, .pure), (0x0ed8#32, .pure),
           (0x0eda#32, .pure), (0x0edc#32, .pure)]).flatten ++
         [(0x0ee0#32, .pure), (0x0ee2#32, .pure)] ++
         (if r < 18 then [] else [(0x0ee4#32, .pure)]))
        (fun c im => c = cW ∧ im = im0)
        (fun c im =>
          coreImemLoaded 2 im ∧
          readWords im c2Sp 8 = rd.next.d ∧
          readWords im (c2Sp + 32#32) 8 = rd.next.e ∧
          im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - (r + 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if r < 18 then 0x0e60#32 else 0x0eb0#32) ∧ c.regs.X2 = c2Sp) := by
    intro evVal
    let cW : BioCoreState := { setSReg cW8 .x14 evVal with pc := 0x0e68#32 }
    have hcW_sp : cW.regs.X2 = c2Sp := by
      dsimp only [cW, cW8, evalSLBlock4, c2SgWait8Ops, execMini4, setSReg, BioRegs.set]; exact hsp
    have hcW_x13 : cW.regs.X13 = 256#32 := by
      dsimp only [cW, cW8, evalSLBlock4, c2SgWait8Ops, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; decide
    -- 2. Clear bit 8 + pop f0,f1,g0,g1 (`0x0e68..0x0e72`)
    let f0 := st.f.getD 0 0#32
    let f1 := st.f.getD 1 0#32
    let g0 := st.g.getD 0 0#32
    let g1 := st.g.getD 1 0#32
    have hCP := coreIoExec_of_slBlock4 2 6 0x0e68 c2SgClrPopOps cW im0 [f0, f1, g0, g1]
      c2Drv_dec4.2.2.1 hload hW8.2.2.2.1 hW8.2.2.2.2 rfl
      (by dsimp [SLBlock4Pre, c2SgClrPopOps, Mini4Pre, execMini4]; exact ⟨trivial,
        List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
          trivial, trivial⟩)
    let cCP := (evalSLBlock4 c2SgClrPopOps cW im0 [f0, f1, g0, g1]).1
    have hCP' : CoreIoExec 2
        [(0x0e68#32, .evClr 256#24), (0x0e6a#32, .fifoPop 3 f0), (0x0e6c#32, .fifoPop 3 f1),
         (0x0e6e#32, .fifoPop 3 g0), (0x0e70#32, .fifoPop 3 g1), (0x0e72#32, .pure)]
        (fun c im => c = cW ∧ im = im0) (fun c im => c = cCP ∧ im = im0) := by
      have h1 := hCP.1
      dsimp only [evalSLBlock4, c2SgClrPopOps, execMini4, getSReg, BioRegs.get] at h1
      rw [hcW_x13] at h1
      exact h1
    -- 3. `sgLimb0` (`0x0e74..0x0eae`)
    have hcCP_pc : cCP.pc = 0x0e74#32 := by
      dsimp only [cCP, evalSLBlock4, c2SgClrPopOps, execMini4, cW]; decide
    have hcCP_sp : cCP.regs.X2 = c2Sp := by
      dsimp only [cCP, evalSLBlock4, c2SgClrPopOps, execMini4, setSReg, BioRegs.set]; exact hcW_sp
    have hcCP_x11 : cCP.regs.X11 = f0 := by
      dsimp only [cCP, evalSLBlock4, c2SgClrPopOps, execMini4, setSReg, BioRegs.set]; rfl
    have hcCP_x12 : cCP.regs.X12 = f1 := by
      dsimp only [cCP, evalSLBlock4, c2SgClrPopOps, execMini4, setSReg, BioRegs.set]; rfl
    have hcCP_x5 : cCP.regs.X5 = g0 := by
      dsimp only [cCP, evalSLBlock4, c2SgClrPopOps, execMini4, setSReg, BioRegs.set]; rfl
    have hcCP_x6 : cCP.regs.X6 = g1 := by
      dsimp only [cCP, evalSLBlock4, c2SgClrPopOps, execMini4, setSReg, BioRegs.set]; rfl
    rcases c2_sg_limb0_exec f0 f1 g0 g1 rd.q rd.rr cCP im0 hload hCP.2.2.2.1 hCP.2.2.2.2
      hcCP_pc hcCP_sp hcCP_x11 hcCP_x12 hcCP_x5 hcCP_x6 with
      ⟨cL, im1, heL0, hld1, hag1, hq1, hrr1, hntL, hnpL, hpcL, hspL⟩
    have hd1 : readWords im1 c2Sp 8 = st.d := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag1 (by decide), hdM]
    have he1 : readWords im1 (c2Sp + 32#32) 8 = st.e := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag1 (by decide), heM]
    have hrem1 : im1.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - r) := by
      rw [hag1 _ (by decide), hremM]
    -- 4. Call `sg_update_de` for `d'` at `96(sp)` (`0x0eb0..0x0eba`)
    rcases c2_sg_callD_exec rd.u rd.v cL im1 hld1 hntL hnpL hpcL hspL with
      ⟨cD, im2, heD, hld2, hag2, hrdD, hntD, hnpD, hpcD', hspD⟩
    rw [hd1, he1] at hrdD
    have hd2 : readWords im2 c2Sp 8 = st.d := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag2 (by decide), hd1]
    have he2 : readWords im2 (c2Sp + 32#32) 8 = st.e := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag2 (by decide), he1]
    have hrem2 : im2.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - r) := by
      rw [hag2 _ (by decide), hrem1]
    have hq2 : im2.readWord ((c2Sp + 84#32).extractLsb' 2 10) = rd.q := by
      rw [hag2 _ (by decide), hq1]
    have hrr2 : im2.readWord ((c2Sp + 88#32).extractLsb' 2 10) = rd.rr := by
      rw [hag2 _ (by decide), hrr1]
    -- 5. Check `rem ≠ 0` (`0x0ebc..0x0ebe`) -> decrement + call `sg_update_de` IN-PLACE for `e'`
    -- (`0x0ec0..0x0ece`)
    have hCR := coreIoExec_of_slBlock4 2 1 0x0ebc c2SgChkRemOps cD im2 []
      c2Drv_dec4.2.2.2.2.2.2.2.1 hld2 hntD hnpD hpcD' (by
        dsimp only [SLBlock4Pre, c2SgChkRemOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [hspD]; exact ⟨c2_local_ok 64 (by decide) (by decide), trivial⟩)
    let cCR := (evalSLBlock4 c2SgChkRemOps cD im2 []).1
    have hCR' : CoreIoExec 2 [(0x0ebc#32, .pure)]
        (fun c im => c = cD ∧ im = im2) (fun c im => c = cCR ∧ im = im2) := hCR.1
    have hpcCR : cCR.pc = 0x0ebe#32 := by
      dsimp only [cCR, evalSLBlock4, c2SgChkRemOps, execMini4]; rw [hpcD']; decide
    have hx13CR : cCR.regs.X13 = BitVec.ofNat 32 (19 - r) := by
      dsimp only [cCR, evalSLBlock4, c2SgChkRemOps, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [hspD, show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl, hrem2]
    have hspCR : cCR.regs.X2 = c2Sp := by
      dsimp only [cCR, evalSLBlock4, c2SgChkRemOps, execMini4, setSReg, BioRegs.set]; exact hspD
    have hBr1 := coreIoExec_branch4_tgt 2 0x0ebe 0 .x13 .x0 40 2 0x0ee6#32 0x0ec0#32
      cCR im2 c2Drv_dec4.2.2.2.2.2.2.2.2 (by decide) (by decide) hCR.2.1 hCR.2.2.2.1 hCR.2.2.2.2
        hpcCR
    have hnzRem : (getSReg cCR .x13 == getSReg cCR .x0) = false := by
      dsimp only [getSReg, BioRegs.get]
      rw [hx13CR, beq_eq_false_iff_ne]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      omega
    let cBr1 : BioCoreState := { cCR with pc := 0x0ec0#32 }
    have hBr1' : CoreIoExec 2 [(0x0ebe#32, .pure)]
        (fun c im => c = cCR ∧ im = im2) (fun c im => c = cBr1 ∧ im = im2) :=
      hBr1.conseq (fun _ _ h => h)
        (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hnzRem, Bool.false_eq_true, ↓reduceIte] using hc, hi⟩)
    rcases c2_sg_callE_exec r hr rd.q rd.rr cBr1 im2 hCR.2.1 hCR.2.2.2.1 hCR.2.2.2.2 rfl
      hspCR hx13CR hq2 hrr2 with
      ⟨cE, im4, heE, hld4, hag4, hrdE, hrem4, hntE, hnpE, hpcE', hspE⟩
    rw [hd2, he2] at hrdE
    have hdNew4 : readWords im4 (c2Sp + 96#32) 8 = rd.next.d := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag4 (by decide)]; exact hrdD
    -- 6. Copy `d'` from `96..124(sp)` to `0..28(sp)` (`0x0ed0..0x0edc`)
    have hCpH := coreIoExec_of_slBlock4 2 2 0x0ed0 c2SgCopyHeadOps cE im4 [] c2Drv_dec5.2.2.1
      hld4 hntE hnpE hpcE'
      (by dsimp [SLBlock4Pre, c2SgCopyHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
    let cCpH := (evalSLBlock4 c2SgCopyHeadOps cE im4 []).1
    have hCpH' : CoreIoExec 2 [(0x0ed0#32, .pure), (0x0ed2#32, .pure)]
        (fun c im => c = cE ∧ im = im4) (fun c im => c = cCpH ∧ im = im4) := hCpH.1
    have hcpStep : ∀ (k : Nat) (hk : k < 8) (v : BitVec 32) (cA : BioCoreState) (imA : Imem),
        coreImemLoaded 2 imA → cA.trapped = false → cA.pendingWb = none →
        cA.pc = 0x0ed4#32 → cA.regs.X2 = c2Sp →
        cA.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * k) → cA.regs.X6 = BitVec.ofNat 32 (8 - k) →
        imA.readWord ((c2Sp + BitVec.ofNat 32 (96 + 4 * k)).extractLsb' 2 10) = v →
        ∃ (cB : BioCoreState) (imB : Imem),
          CoreIoExec 2
            [(0x0ed4#32, .pure), (0x0ed6#32, .pure), (0x0ed8#32, .pure),
             (0x0eda#32, .pure), (0x0edc#32, .pure)]
            (fun c im => c = cA ∧ im = imA) (fun c im => c = cB ∧ im = imB) ∧
          coreImemLoaded 2 imB ∧
          imB.readWord ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = v ∧
          (∀ idx : BitVec 10, idx ≠ (c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 →
            imB.readWord idx = imA.readWord idx) ∧
          cB.trapped = false ∧ cB.pendingWb = none ∧
          cB.pc = (if k < 7 then 0x0ed4#32 else 0x0ee0#32) ∧ cB.regs.X2 = c2Sp ∧
          cB.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * (k + 1)) ∧
          cB.regs.X6 = BitVec.ofNat 32 (8 - (k + 1)) := by
      intro k hk v cA imA hldA hntA hnpA hpcA hspA hx10A hx6A hrdA
      rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hntA hnpA hpcA hspA hx10A hx6A ⊢
      subst tr; subst pw; subst pc'; subst hspA; subst hx10A; subst hx6A
      let cA' : BioCoreState :=
        ⟨0x0ed4#32, ⟨x1, c2Sp, x3, x4, x5, BitVec.ofNat 32 (8 - k), x7, x8, x9,
          c2Sp + BitVec.ofNat 32 (4 * k), x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
      have h96 : c2Sp + BitVec.ofNat 32 (4 * k) + (96 : Int64).toBitVec.setWidth 32 =
          c2Sp + BitVec.ofNat 32 (96 + 4 * k) := by
        rw [BitVec.add_assoc]; apply congrArg (c2Sp + ·); apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega
      have h0 : c2Sp + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32 =
          c2Sp + BitVec.ofNat 32 (4 * k) := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 2 4 0x0ed4 c2SgCopyBodyOps cA' imA [] c2Drv_dec5.2.2.2.1
        hldA rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c2SgCopyBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, cA']
          rw [h96, h0]
          exact ⟨c2_local_ok (96 + 4 * k) (by omega) (by omega),
            c2_stack_ok (4 * k) (by omega) (by omega), trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c2SgCopyBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA'] at hB
      have hx10' := c2_ofs_add 0 k (by omega)
      simp only [Nat.zero_add] at hx10'
      rcases hB with ⟨hexB, hldB, _, _, _⟩
      simp only [h96, c2_ofs_add0, hrdA, hx10', c2_dec8 k hk,
        show (0x0ed4#32 : BitVec 32) + 2#32 = 0x0ed6#32 by decide,
        show (0x0ed6#32 : BitVec 32) + 2#32 = 0x0ed8#32 by decide,
        show (0x0ed8#32 : BitVec 32) + 2#32 = 0x0eda#32 by decide,
        show (0x0eda#32 : BitVec 32) + 2#32 = 0x0edc#32 by decide] at hexB hldB
      let imM := imA.writeWord ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v
      let cM : BioCoreState :=
        ⟨0x0edc#32, ⟨x1, c2Sp, x3, x4, x5, BitVec.ofNat 32 (8 - (k + 1)), x7, x8, x9,
          c2Sp + BitVec.ofNat 32 (4 * (k + 1)), x11, x12, x13, v, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 2 0x0edc 1 .x6 .x0 (-8) 4 0x0ed4#32 0x0ee0#32
        cM imM c2Drv_dec5.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
      have hcond : (getSReg cM .x6 != getSReg cM .x0) = decide (k < 7) := c2_bne_dec8 k hk
      have hBr' : CoreIoExec 2 [(0x0edc#32, .pure)] (fun c im => c = cM ∧ im = imM)
          (fun c im => c = { cM with pc := if decide (k < 7) then 0x0ed4#32 else 0x0ee0#32 } ∧
            im = imM) :=
        hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
      have hc := hexB.trans hBr'
      simp only [List.cons_append, List.nil_append] at hc
      refine ⟨_, imM, hc, hldB, drv_wr_eq _ _ _ _ rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
      · intro idx hne
        exact drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne)
      · by_cases h7 : k < 7 <;> simp [h7]
    have hdLen : rd.next.d.length = 8 := by
      dsimp only [rd, sg4Step]
      exact drv_sgUpdateDeBv_len _ _ _ _ (by rw [← hdM]; rfl) (by rw [← heM]; rfl)
    rcases hd_eq : rd.next.d with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6,
      _ | ⟨d7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp [hd_eq] at hdLen; done)
    rw [hd_eq] at hdNew4
    simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true] at hdNew4
    rcases hdNew4 with ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩
    have hpcCpH : cCpH.pc = 0x0ed4#32 := by
      dsimp only [cCpH, evalSLBlock4, c2SgCopyHeadOps, execMini4]; rw [hpcE']; decide
    have hspCpH : cCpH.regs.X2 = c2Sp := by
      dsimp only [cCpH, evalSLBlock4, c2SgCopyHeadOps, execMini4, setSReg, BioRegs.set]; exact hspE
    have hx10CpH : cCpH.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * 0) := by
      dsimp only [cCpH, evalSLBlock4, c2SgCopyHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hspE]; decide
    have hx6CpH : cCpH.regs.X6 = BitVec.ofNat 32 (8 - 0) := by
      dsimp only [cCpH, evalSLBlock4, c2SgCopyHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; decide
    rcases hcpStep 0 (by decide) d0 cCpH im4 hCpH.2.1 hCpH.2.2.2.1 hCpH.2.2.2.2 hpcCpH hspCpH
      hx10CpH hx6CpH hn0 with ⟨k1, km1, hc0, kld1, kw0, kag1, knt1, knp1, kpc1, ksp1, kx101, kx61⟩
    rcases hcpStep 1 (by decide) d1 k1 km1 kld1 knt1 knp1 (by simpa using kpc1) ksp1 kx101 kx61
      (by rw [kag1 _ (by decide)]; exact hn1) with
      ⟨k2, km2, hc1, kld2, kw1, kag2, knt2, knp2, kpc2, ksp2, kx102, kx62⟩
    rcases hcpStep 2 (by decide) d2 k2 km2 kld2 knt2 knp2 (by simpa using kpc2) ksp2 kx102 kx62
      (by rw [kag2 _ (by decide), kag1 _ (by decide)]; exact hn2) with
      ⟨k3, km3, hc2, kld3, kw2, kag3, knt3, knp3, kpc3, ksp3, kx103, kx63⟩
    rcases hcpStep 3 (by decide) d3 k3 km3 kld3 knt3 knp3 (by simpa using kpc3) ksp3 kx103 kx63
      (by rw [kag3 _ (by decide), kag2 _ (by decide), kag1 _ (by decide)]; exact hn3) with
      ⟨k4, km4, hc3, kld4, kw3, kag4, knt4, knp4, kpc4, ksp4, kx104, kx64⟩
    rcases hcpStep 4 (by decide) d4 k4 km4 kld4 knt4 knp4 (by simpa using kpc4) ksp4 kx104 kx64
      (by rw [kag4 _ (by decide), kag3 _ (by decide), kag2 _ (by decide),
        kag1 _ (by decide)]; exact hn4) with
      ⟨k5, km5, hc4, kld5, kw4, kag5, knt5, knp5, kpc5, ksp5, kx105, kx65⟩
    rcases hcpStep 5 (by decide) d5 k5 km5 kld5 knt5 knp5 (by simpa using kpc5) ksp5 kx105 kx65
      (by rw [kag5 _ (by decide), kag4 _ (by decide), kag3 _ (by decide), kag2 _ (by decide),
        kag1 _ (by decide)]; exact hn5) with
      ⟨k6, km6, hc5, kld6, kw5, kag6, knt6, knp6, kpc6, ksp6, kx106, kx66⟩
    rcases hcpStep 6 (by decide) d6 k6 km6 kld6 knt6 knp6 (by simpa using kpc6) ksp6 kx106 kx66
      (by rw [kag6 _ (by decide), kag5 _ (by decide), kag4 _ (by decide), kag3 _ (by decide),
        kag2 _ (by decide), kag1 _ (by decide)]; exact hn6) with
      ⟨k7, km7, hc6, kld7, kw6, kag7, knt7, knp7, kpc7, ksp7, kx107, kx67⟩
    rcases hcpStep 7 (by decide) d7 k7 km7 kld7 knt7 knp7 (by simpa using kpc7) ksp7 kx107 kx67
      (by rw [kag7 _ (by decide), kag6 _ (by decide), kag5 _ (by decide), kag4 _ (by decide),
        kag3 _ (by decide), kag2 _ (by decide), kag1 _ (by decide)]; exact hn7) with
      ⟨k8, km8, hc7, kld8, kw7, kag8, knt8, knp8, kpc8, ksp8, _, _⟩
    have hkagAll : imemAgreeOutside im4 km8 (c2Sp.toNat / 4) (c2Sp.toNat / 4 + 8) := by
      intro idx hidx
      have hne := c2_idx_ne 0 (c2Sp.toNat / 4) (c2Sp.toNat / 4 + 8) rfl rfl
        (by decide) (by decide) idx hidx
      simp only [Nat.zero_add] at hne
      rw [kag8 _ (hne 7 (by decide)), kag7 _ (hne 6 (by decide)), kag6 _ (hne 5 (by decide)),
        kag5 _ (hne 4 (by decide)), kag4 _ (hne 3 (by decide)), kag3 _ (hne 2 (by decide)),
        kag2 _ (hne 1 (by decide)), kag1 _ (hne 0 (by decide))]
    have hdKm8 : readWords km8 c2Sp 8 = rd.next.d := by
      rw [hd_eq]
      simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, kw7⟩
      · rw [kag8 _ (by decide), kag7 _ (by decide), kag6 _ (by decide), kag5 _ (by decide),
          kag4 _ (by decide), kag3 _ (by decide), kag2 _ (by decide)]
        simpa only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] using kw0
      · rw [kag8 _ (by decide), kag7 _ (by decide), kag6 _ (by decide), kag5 _ (by decide),
          kag4 _ (by decide), kag3 _ (by decide)]; exact kw1
      · rw [kag8 _ (by decide), kag7 _ (by decide), kag6 _ (by decide), kag5 _ (by decide),
          kag4 _ (by decide)]; exact kw2
      · rw [kag8 _ (by decide), kag7 _ (by decide), kag6 _ (by decide), kag5 _ (by decide)]
        exact kw3
      · rw [kag8 _ (by decide), kag7 _ (by decide), kag6 _ (by decide)]; exact kw4
      · rw [kag8 _ (by decide), kag7 _ (by decide)]; exact kw5
      · rw [kag8 _ (by decide)]; exact kw6
    have heKm8 : readWords km8 (c2Sp + 32#32) 8 = rd.next.e := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hkagAll (by decide)]; exact hrdE
    have hremKm8 : km8.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - (r +
      1)) := by
      rw [hkagAll _ (by decide), hrem4]
    -- 7. Loop check (`0x0ee0..0x0ee4`)
    have hpcK8 : k8.pc = 0x0ee0#32 := by simpa using kpc8
    have hLC := coreIoExec_of_slBlock4 2 1 0x0ee0 c2SgLoopChkOps k8 km8 []
      c2Drv_dec5.2.2.2.2.2.1 kld8 knt8 knp8 hpcK8 (by
        dsimp only [SLBlock4Pre, c2SgLoopChkOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [ksp8]; exact ⟨c2_local_ok 64 (by decide) (by decide), trivial⟩)
    let cLC := (evalSLBlock4 c2SgLoopChkOps k8 km8 []).1
    have hLC' : CoreIoExec 2 [(0x0ee0#32, .pure)]
        (fun c im => c = k8 ∧ im = km8) (fun c im => c = cLC ∧ im = km8) := hLC.1
    have hpcLC : cLC.pc = 0x0ee2#32 := by
      dsimp only [cLC, evalSLBlock4, c2SgLoopChkOps, execMini4]; rw [hpcK8]; decide
    have hspLC : cLC.regs.X2 = c2Sp := by
      dsimp only [cLC, evalSLBlock4, c2SgLoopChkOps, execMini4, setSReg, BioRegs.set]; exact ksp8
    have hx13LC : cLC.regs.X13 = BitVec.ofNat 32 (19 - (r + 1)) := by
      dsimp only [cLC, evalSLBlock4, c2SgLoopChkOps, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [ksp8, show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl, hremKm8]
    have hBr2 := coreIoExec_branch4_tgt 2 0x0ee2 1 .x13 .x0 (-130) 2 0x0e60#32 0x0ee4#32
      cLC km8 c2Drv_dec5.2.2.2.2.2.2.1 (by decide) (by decide) hLC.2.1 hLC.2.2.2.1 hLC.2.2.2.2 hpcLC
    have hcond2 : (getSReg cLC .x13 != getSReg cLC .x0) = decide (r < 18) := by
      dsimp only [getSReg, BioRegs.get]
      rw [hx13LC]
      by_cases h18 : r < 18
      · simp only [h18, decide_true, bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht
        omega
      · have hr18 : 19 - (r + 1) = 0 := by omega
        simp [h18, hr18]
    have hExit : CoreIoExec 2 ([(0x0ee2#32, .pure)] ++ (if r < 18 then [] else [(0x0ee4#32,
      .pure)]))
        (fun c im => c = cLC ∧ im = km8)
        (fun c im =>
          coreImemLoaded 2 im ∧ readWords im c2Sp 8 = rd.next.d ∧
          readWords im (c2Sp + 32#32) 8 = rd.next.e ∧
          im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - (r + 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if r < 18 then 0x0e60#32 else 0x0eb0#32) ∧ c.regs.X2 = c2Sp) := by
      by_cases h18 : r < 18
      · simp only [h18, ↓reduceIte, List.append_nil]
        refine hBr2.conseq (fun _ _ h => h) ?_
        rintro cF imF ⟨hcEq, himEq⟩
        rw [hcEq, himEq]
        refine ⟨hLC.2.1, hdKm8, heKm8, hremKm8, hLC.2.2.2.1, hLC.2.2.2.2, ?_, hspLC⟩
        simp [hcond2, h18]
      · simp only [h18, ↓reduceIte]
        let cFall : BioCoreState := { cLC with pc := 0x0ee4#32 }
        have hBr2' : CoreIoExec 2 [(0x0ee2#32, .pure)]
            (fun c im => c = cLC ∧ im = km8) (fun c im => c = cFall ∧ im = km8) :=
          hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa [hcond2, h18] using hc, hi⟩)
        have hJLast := coreIoExec_jal4_tgt 2 0x0ee4 .x0 (-52) 2 0x0ee6#32 0x0eb0#32
          cFall km8 c2Drv_dec5.2.2.2.2.2.2.2.1 (by decide) (by decide)
          hLC.2.1 hLC.2.2.2.1 hLC.2.2.2.2 rfl
        refine (hBr2'.trans hJLast).conseq (fun _ _ h => h) ?_
        rintro cF imF ⟨hcEq, himEq⟩
        rw [hcEq, himEq]
        exact ⟨hLC.2.1, hdKm8, heKm8, hremKm8, hLC.2.2.2.1, hLC.2.2.2.2, rfl, hspLC⟩
    have hgNew : sgLimb0 rd.q rd.rr f0 f1 g0 g1 = rd.gNew0 := rfl
    have hAll2 := hCP'.trans (heL0.trans (heD.trans (hCR'.trans (hBr1'.trans (heE.trans
      (hCpH'.trans (hc0.trans (hc1.trans (hc2.trans (hc3.trans (hc4.trans (hc5.trans (hc6.trans
        (hc7.trans (hLC'.trans hExit)))))))))))))))
    simpa only [hd_eq, hgNew, List.replicate, List.flatten, List.append_eq, List.cons_append,
      List.nil_append, List.append_assoc] using hAll2
  have hTail := coreIoExec_exists_left hAfterWait
  have hFull := hW8'.trans (hEW'.trans hTail)
  simpa only [c2SgRoundTr, List.append_assoc, List.cons_append, List.nil_append] using hFull

private theorem c2_sg_loop_exec (z2fr : List (BitVec 32)) :
    ∀ (n : Nat), n ≤ 19 →
    CoreIoExec 2 (c2SgLoopTr z2fr n)
      (fun c im =>
        coreImemLoaded 2 im ∧
        readWords im c2Sp 8 = List.replicate 8 0#32 ∧
        readWords im (c2Sp + 32#32) 8 = e0Words ∧
        im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = 19#32 ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e60#32 ∧ c.regs.X2 = c2Sp)
      (fun c im =>
        let st := sg4Run z2fr n
        coreImemLoaded 2 im ∧
        readWords im c2Sp 8 = st.d ∧
        readWords im (c2Sp + 32#32) 8 = st.e ∧
        im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - n) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if n < 19 then 0x0e60#32 else 0x0eb0#32) ∧ c.regs.X2 = c2Sp) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact (CoreIoExec.nil fun _ _ h => h).conseq (fun _ _ h => h) (fun _ _ h => h)
  | succ k ih =>
    intro hle
    have hPre := ih (by omega)
    have hStep := coreIoExec_of_forall (P := fun c im =>
        let st := sg4Run z2fr k
        coreImemLoaded 2 im ∧ readWords im c2Sp 8 = st.d ∧
        readWords im (c2Sp + 32#32) 8 = st.e ∧
        im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - k) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if k < 19 then 0x0e60#32 else 0x0eb0#32) ∧ c.regs.X2 = c2Sp)
      fun c0 im0 ⟨hld, hdM, heM, hremM, hnt, hnp, hpc, hsp⟩ =>
      c2_sg_round_exec k (by omega) (sg4Run z2fr k) c0 im0 hld hnt hnp
        (by simpa [show k < 19 by omega] using hpc) hsp hdM heM hremM
    refine (hPre.trans hStep).conseq (fun _ _ h => h) ?_
    rintro c im ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
    by_cases h18 : k < 18
    · simpa [h18, show k + 1 < 19 by omega] using h7
    · simpa [h18, show ¬(k + 1 < 19) by omega] using h7

private theorem c2_sg_last_exec_aux (st : Sg4State) (hdLen0 : st.d.length =
    8) (heLen0 : st.e.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0eb0#32) (hsp : c0.regs.X2 = c2Sp)
    (hdM : readWords im0 c2Sp 8 = st.d)
    (heM : readWords im0 (c2Sp + 32#32) 8 = st.e)
    (hremM : im0.readWord ((c2Sp + 64#32).extractLsb' 2 10) = 0#32) :
    let (_, u, v, _, _) := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
    let dFinal := sgUpdateDeBv u v st.d st.e
    CoreIoExec 2
      ([(0x0eb0#32, .fifoPop 2 u), (0x0eb2#32, .fifoPop 2 v),
        (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
       c2SgUpdateDeTr ++
       [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)] ++
       (dFinal.map fun w =>
         [(0x0eea#32, .pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
          (0x0ef0#32, .pure), (0x0ef2#32, .pure)]).flatten)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0ef6#32) := by
  let ds := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let u := ds.2.1
  let v := ds.2.2.1
  let dFinal := sgUpdateDeBv u v st.d st.e
  have hdLen : dFinal.length = 8 := drv_sgUpdateDeBv_len u v st.d st.e hdLen0 heLen0
  rcases c2_sg_callD_exec u v c0 im0 hload hnt hnp hpc hsp with
    ⟨cD, im1, heD, hld1, hag1, hrdD, hntD, hnpD, hpcD', hspD⟩
  rw [hdM, heM] at hrdD
  have hrem1 : im1.readWord ((c2Sp + 64#32).extractLsb' 2 10) = 0#32 := by
    rw [hag1 _ (by decide), hremM]
  -- Branch `beqz a3, 0x0ee6` TAKEN
  have hCR := coreIoExec_of_slBlock4 2 1 0x0ebc c2SgChkRemOps cD im1 []
    c2Drv_dec4.2.2.2.2.2.2.2.1 hld1 hntD hnpD hpcD' (by
      dsimp only [SLBlock4Pre, c2SgChkRemOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hspD]; exact ⟨c2_local_ok 64 (by decide) (by decide), trivial⟩)
  let cCR := (evalSLBlock4 c2SgChkRemOps cD im1 []).1
  have hCR' : CoreIoExec 2 [(0x0ebc#32, .pure)]
      (fun c im => c = cD ∧ im = im1) (fun c im => c = cCR ∧ im = im1) := hCR.1
  have hpcCR : cCR.pc = 0x0ebe#32 := by
    dsimp only [cCR, evalSLBlock4, c2SgChkRemOps, execMini4]; rw [hpcD']; decide
  have hspCR : cCR.regs.X2 = c2Sp := by
    dsimp only [cCR, evalSLBlock4, c2SgChkRemOps, execMini4, setSReg, BioRegs.set]; exact hspD
  have hx13CR : cCR.regs.X13 = 0#32 := by
    dsimp only [cCR, evalSLBlock4, c2SgChkRemOps, execMini4, getSReg, setSReg, BioRegs.get,
      BioRegs.set]
    rw [hspD, show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl, hrem1]
  have hBr := coreIoExec_branch4_tgt 2 0x0ebe 0 .x13 .x0 40 2 0x0ee6#32 0x0ec0#32
    cCR im1 c2Drv_dec4.2.2.2.2.2.2.2.2 (by decide) (by decide) hCR.2.1 hCR.2.2.2.1 hCR.2.2.2.2 hpcCR
  let cOut0 : BioCoreState := { cCR with pc := 0x0ee6#32 }
  have hBr' : CoreIoExec 2 [(0x0ebe#32, .pure)]
      (fun c im => c = cCR ∧ im = im1) (fun c im => c = cOut0 ∧ im = im1) :=
    hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ =>
      ⟨by simpa [getSReg, BioRegs.get, hx13CR] using hc, hi⟩)
  -- Push `dFinal[0..7]` to `F3` (`0x0ee6..0x0ef2`) -> park at `0x0ef6`
  have hOH := coreIoExec_of_slBlock4 2 2 0x0ee6 c2SgOutHeadOps cOut0 im1 []
    c2Drv_dec5.2.2.2.2.2.2.2.2.1 hCR.2.1 hCR.2.2.2.1 hCR.2.2.2.2 rfl
    (by dsimp [SLBlock4Pre, c2SgOutHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cOH := (evalSLBlock4 c2SgOutHeadOps cOut0 im1 []).1
  have hOH' : CoreIoExec 2 [(0x0ee6#32, .pure), (0x0ee8#32, .pure)]
      (fun c im => c = cOut0 ∧ im = im1) (fun c im => c = cOH ∧ im = im1) := hOH.1
  have houtStep : ∀ (k : Nat) (hk : k < 8) (w : BitVec 32) (cA : BioCoreState),
      cA.trapped = false → cA.pendingWb = none → cA.pc = 0x0eea#32 →
      cA.regs.X10 = c2Sp + BitVec.ofNat 32 (96 + 4 * k) → cA.regs.X6 = BitVec.ofNat 32 (8 - k) →
      im1.readWord ((c2Sp + BitVec.ofNat 32 (96 + 4 * k)).extractLsb' 2 10) = w →
      ∃ cB : BioCoreState,
        CoreIoExec 2
          [(0x0eea#32, .pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
           (0x0ef0#32, .pure), (0x0ef2#32, .pure)]
          (fun c im => c = cA ∧ im = im1) (fun c im => c = cB ∧ im = im1) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧
        cB.pc = (if k < 7 then 0x0eea#32 else 0x0ef6#32) ∧
        cB.regs.X10 = c2Sp + BitVec.ofNat 32 (96 + 4 * (k + 1)) ∧
        cB.regs.X6 = BitVec.ofNat 32 (8 - (k + 1)) := by
    intro k hk w cA hntA hnpA hpcA hx10A hx6A hrdA
    rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hntA hnpA hpcA hx10A hx6A ⊢
    subst tr; subst pw; subst pc'; subst hx10A; subst hx6A
    let cA' : BioCoreState :=
      ⟨0x0eea#32, ⟨x1, x2, x3, x4, x5, BitVec.ofNat 32 (8 - k), x7, x8, x9,
        c2Sp + BitVec.ofNat 32 (96 + 4 * k), x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
    have h0 : c2Sp + BitVec.ofNat 32 (96 + 4 * k) + (0 : Int64).toBitVec.setWidth 32 =
        c2Sp + BitVec.ofNat 32 (96 + 4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 2 4 0x0eea c2SgOutBodyOps cA' im1 []
      c2Drv_dec5.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2SgOutBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get, cA']
        rw [h0]
        exact ⟨c2_local_ok (96 + 4 * k) (by omega) (by omega), trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2SgOutBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA'] at hB
    rcases hB with ⟨hexB, _, _, _, _⟩
    simp only [c2_ofs_add0, hrdA, c2_ofs_add 96 k (by omega), c2_dec8 k hk,
      show (0x0eea#32 : BitVec 32) + 2#32 = 0x0eec#32 by decide,
      show (0x0eec#32 : BitVec 32) + 2#32 = 0x0eee#32 by decide,
      show (0x0eee#32 : BitVec 32) + 2#32 = 0x0ef0#32 by decide,
      show (0x0ef0#32 : BitVec 32) + 2#32 = 0x0ef2#32 by decide] at hexB
    let cM : BioCoreState :=
      ⟨0x0ef2#32, ⟨x1, x2, x3, x4, x5, BitVec.ofNat 32 (8 - (k + 1)), x7, x8, x9,
        c2Sp + BitVec.ofNat 32 (96 + 4 * (k + 1)), x11, x12, x13, w, x15⟩, gm, em, false, none⟩
    have hBrO := coreIoExec_branch4_tgt 2 0x0ef2 1 .x6 .x0 (-8) 4 0x0eea#32 0x0ef6#32
      cM im1 c2Drv_dec5.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
    have hcond : (getSReg cM .x6 != getSReg cM .x0) = decide (k < 7) := c2_bne_dec8 k hk
    have hBrO' : CoreIoExec 2 [(0x0ef2#32, .pure)] (fun c im => c = cM ∧ im = im1)
        (fun c im => c = { cM with pc := if decide (k < 7) then 0x0eea#32 else 0x0ef6#32 } ∧
          im = im1) :=
      hBrO.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
    have hc := hexB.trans hBrO'
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨_, hc, rfl, rfl, ?_, rfl, rfl⟩
    by_cases h7 : k < 7 <;> simp [h7]
  rcases hdf : dFinal with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp [hdf] at hdLen; done)
  have hrdD' : readWords im1 (c2Sp + 96#32) 8 = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    rw [← hdf]; exact hrdD
  simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true] at hrdD'
  rcases hrdD' with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
  have hpcOH : cOH.pc = 0x0eea#32 := by
    dsimp only [cOH, evalSLBlock4, c2SgOutHeadOps, execMini4, cOut0]; decide
  have hx10OH : cOH.regs.X10 = c2Sp + BitVec.ofNat 32 (96 + 4 * 0) := by
    dsimp only [cOH, evalSLBlock4, c2SgOutHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cOut0]; rw [hspCR]; decide
  have hx6OH : cOH.regs.X6 = BitVec.ofNat 32 (8 - 0) := by
    dsimp only [cOH, evalSLBlock4, c2SgOutHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cOut0]; decide
  rcases houtStep 0 (by decide) w0 cOH hOH.2.2.2.1 hOH.2.2.2.2 hpcOH hx10OH hx6OH hw0 with
    ⟨o1, ho0, ont1, onp1, opc1, ox101, ox61⟩
  rcases houtStep 1 (by decide) w1 o1 ont1 onp1 (by simpa using opc1) ox101 ox61 hw1 with
    ⟨o2, ho1, ont2, onp2, opc2, ox102, ox62⟩
  rcases houtStep 2 (by decide) w2 o2 ont2 onp2 (by simpa using opc2) ox102 ox62 hw2 with
    ⟨o3, ho2, ont3, onp3, opc3, ox103, ox63⟩
  rcases houtStep 3 (by decide) w3 o3 ont3 onp3 (by simpa using opc3) ox103 ox63 hw3 with
    ⟨o4, ho3, ont4, onp4, opc4, ox104, ox64⟩
  rcases houtStep 4 (by decide) w4 o4 ont4 onp4 (by simpa using opc4) ox104 ox64 hw4 with
    ⟨o5, ho4, ont5, onp5, opc5, ox105, ox65⟩
  rcases houtStep 5 (by decide) w5 o5 ont5 onp5 (by simpa using opc5) ox105 ox65 hw5 with
    ⟨o6, ho5, ont6, onp6, opc6, ox106, ox66⟩
  rcases houtStep 6 (by decide) w6 o6 ont6 onp6 (by simpa using opc6) ox106 ox66 hw6 with
    ⟨o7, ho6, ont7, onp7, opc7, ox107, ox67⟩
  rcases houtStep 7 (by decide) w7 o7 ont7 onp7 (by simpa using opc7) ox107 ox67 hw7 with
    ⟨o8, ho7, ont8, onp8, opc8, _, _⟩
  have hpc8' : o8.pc = 0x0ef6#32 := by simpa using opc8
  have hAll := heD.trans (hCR'.trans (hBr'.trans (hOH'.trans
    (ho0.trans (ho1.trans (ho2.trans (ho3.trans (ho4.trans (ho5.trans (ho6.trans ho7))))))))))
  have hAll' : CoreIoExec 2
      ([(0x0eb0#32, .fifoPop 2 u), (0x0eb2#32, .fifoPop 2 v),
        (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
       c2SgUpdateDeTr ++
       [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)] ++
       (dFinal.map fun w =>
         [(0x0eea#32, .pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
          (0x0ef0#32, .pure), (0x0ef2#32, .pure)]).flatten)
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = o8 ∧ im = im1) := by
    rw [hdf]
    simpa only [List.map, List.flatten, List.append_eq, List.cons_append, List.nil_append,
      List.append_assoc] using hAll
  refine hAll'.conseq (fun _ _ h => h) ?_
  rintro cF imF ⟨hcEq, himEq⟩
  rw [hcEq, himEq]
  exact ⟨coreEndState_selfLoop 2 (by decide) 0x0ef6 4 o8 im1 c2Drv_dec5.2.2.2.2.2.2.2.2.2.2.2
    hld1 ont8 onp8 hpc8', hpc8'⟩

private theorem c2_sg_last_exec (z2fr : List (BitVec 32)) (hz : z2fr.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0eb0#32) (hsp : c0.regs.X2 = c2Sp)
    (hdM : readWords im0 c2Sp 8 = (sg4Run z2fr 19).d)
    (heM : readWords im0 (c2Sp + 32#32) 8 = (sg4Run z2fr 19).e)
    (hremM : im0.readWord ((c2Sp + 64#32).extractLsb' 2 10) = 0#32) :
    CoreIoExec 2 (c2SgLastTr z2fr)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0ef6#32) := by
  have h19 := drv_sg4Run_lens hz 19 (Nat.le_refl 19)
  exact c2_sg_last_exec_aux (sg4Run z2fr 19) h19.2.2.1 h19.2.2.2 c0 im0 hload hnt hnp hpc hsp
    hdM heM hremM

public section

/-- Full instruction-by-instruction `CoreIoExec 2` theorem for `x25519_4core_c2`: from any reset
state (`pc = 0x0000`) with `coreImemLoaded 2 im0`, Core 2 executes `c2FullTr k u` and reaches
the permanent park loop `.Lc2_done` (`pc = 0x0ef6`, `CoreEndState 2`). Zero Kraken types. -/
theorem core2_full_exec (k u : List (BitVec 32)) (hu : u.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0000#32) :
    CoreIoExec 2 (c2FullTr k u)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0ef6#32) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hu' := drv_clearU4_len hu
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  let st255 := ladder4After255 k' u'
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  have hzfr : z2fr.length = 8 :=
    (feFreeze8_exact (by
      unfold ladder4FinalZ2 ladder4After255
      rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1])).1
  rcases c2_init_exec u' hu' c0 im0 hload hnt hnp hpc with
    ⟨c1, im1, heInit, hld1, hx3_1, hx1_1, hpk_1, hnt1, hnp1, hpc1, hsp1⟩
  have hLoop := c2_ladder_loop_exec k' u' hu' 255 (Nat.le_refl 255) (ladder4Init u') rfl rfl hu' rfl
  have hInitLoop : CoreIoExec 2 (c2InitTr u' ++ c2LadderLoopTr k' u' 255 (ladder4Init u'))
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 2 im ∧ readWords im c2Sp 8 = st255.x3 ∧
        readWords im (c2Sp + 64#32) 8 = u' ∧
        c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0e30#32 ∧ c.regs.X2 = c2Sp) :=
    heInit.trans (hLoop.conseq
      (fun c im ⟨hc, hi⟩ => by
        rw [hc, hi]
        exact ⟨hld1, hx3_1, hx1_1, fun _ => hpk_1, hnt1, hnp1, by simpa using hpc1, hsp1⟩)
      (fun _ _ h => h))
  have hFin : CoreIoExec 2 (c2FinalCswapAndE0Tr st255.x3 st255.x2)
      (fun c im =>
        coreImemLoaded 2 im ∧ readWords im c2Sp 8 = st255.x3 ∧
        readWords im (c2Sp + 64#32) 8 = u' ∧
        c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0e30#32 ∧ c.regs.X2 = c2Sp)
      (fun c im =>
        coreImemLoaded 2 im ∧ readWords im c2Sp 8 = List.replicate 8 0#32 ∧
        readWords im (c2Sp + 32#32) 8 = e0Words ∧
        im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = 19#32 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0e60#32 ∧ c.regs.X2 = c2Sp) :=
    coreIoExec_of_forall fun cA imA ⟨hldA, hx3A, _, hntA, hnpA, hpcA, hspA⟩ => by
      rcases c2_fin_cswap_e0_exec st255.x3 st255.x2 hl255.2.2.1 hl255.1 cA imA hldA hntA hnpA hpcA
        hspA
        hx3A with ⟨cB, imB, heF, hldB, hdB, heB, hremB, hntB, hnpB, hpcB, hspB⟩
      exact heF.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
        rw [hc, hi]; exact ⟨hldB, hdB, heB, hremB, hntB, hnpB, hpcB, hspB⟩)
  have hSgLoop := c2_sg_loop_exec z2fr 19 (Nat.le_refl 19)
  have hSgLast := coreIoExec_of_forall (P := fun c im =>
      let st := sg4Run z2fr 19
      coreImemLoaded 2 im ∧ readWords im c2Sp 8 = st.d ∧
      readWords im (c2Sp + 32#32) 8 = st.e ∧
      im.readWord ((c2Sp + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - 19) ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = (if 19 < 19 then 0x0e60#32 else 0x0eb0#32) ∧ c.regs.X2 = c2Sp)
    fun cA imA ⟨hldA, hdA, heA, hremA, hntA, hnpA, hpcA, hspA⟩ =>
    c2_sg_last_exec z2fr hzfr cA imA hldA hntA hnpA (by simpa using hpcA) hspA hdA heA
      (by simpa using hremA)
  have hAll := hInitLoop.trans (hFin.trans (hSgLoop.trans hSgLast))
  simpa only [c2FullTr, k', u', st255, z2fr, List.append_assoc] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
