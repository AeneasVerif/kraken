/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core1Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 1 SafeGCD Phase & Full-Program `CoreIoExec 1` Driver (`X25519_4Bio.Core1SafeGcd`)

Completes `Core1Driver` with Core 1's final `cswap(z2, z3)`, `z2_final` send, `z2fr` receipt,
`f = p / g = z2fr` initialization, all 20 SafeGCD rounds (`sg_limb0(f)` + `sg_update_fg`),
final `fTopSignWord -> FIFO0`, permanent park `.Lc1_done` (`pc = 0x0ec0`), and the top-level
zero-Kraken-TCB `core1_full_exec` theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

private theorem c1s_stack_ok (ofs : Nat) (h : ofs ≤ 172) (ha : ofs % 4 = 0) :
    isCoreStackAddr 1 (0x0f50#32 + BitVec.ofNat 32 ofs) := by
  have ht : ((0x0f50#32 : BitVec 32) + BitVec.ofNat 32 ofs).toNat = 3920 + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hcb : coreStackBase 1 = 0x0f14 := rfl
  exact ⟨by rw [hcb]; omega, by omega, by omega⟩

private theorem c1s_local_ok (ofs : Nat) (h : ofs ≤ 172) (ha : ofs % 4 = 0) :
    isLocalWordAddr (0x0f50#32 + BitVec.ofNat 32 ofs) :=
  let ⟨_, h1, h2⟩ := c1s_stack_ok ofs h ha; ⟨h1, h2⟩

private theorem c1s_readWords_take (im : Imem) : ∀ (n m : Nat) (base : BitVec 32),
    m ≤ n → (readWords im base n).take m = readWords im base m
  | _, 0, _, _ => rfl
  | 0, _ + 1, _, h => absurd h (by omega)
  | n + 1, m + 1, base, h => by
    simp only [readWords, List.take_succ_cons, c1s_readWords_take im n m (base + 4#32) (by omega)]

private noncomputable def c1sFinSwHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d98, .lw .x12 .x2 164, 2), (0x0d9a, .bin .add .x10 .x0 .x2, 2),
   (0x0d9c, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1sWait10Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0db2, .nop, 2), (0x0db4, .imm .addi .x13 .x0 1024, 4),
   (0x0db8, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c1sSendZ2HeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dbc, .bin .add .x10 .x0 .x2, 2), (0x0dbe, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1sPopZ2frOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dca, .imm .addi .x10 .x2 36, 2), (0x0dcc, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c1sInitFgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dd0, .sw .x0 .x2 68, 2), (0x0dd2, .imm .addi .x13 .x0 (-19), 2),
   (0x0dd4, .sw .x13 .x2 0, 2), (0x0dd6, .imm .addi .x10 .x2 4, 2),
   (0x0dd8, .imm .addi .x12 .x0 6, 2), (0x0dda, .imm .addi .x13 .x0 (-1), 2)]

private noncomputable def c1sInitFgTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0de4, .imm .lui .x13 .x0 524288, 4), (0x0de8, .imm .addi .x13 .x13 (-1), 2),
   (0x0dea, .sw .x13 .x2 28, 2), (0x0dec, .sw .x0 .x2 32, 2),
   (0x0dee, .imm .addi .x11 .x0 (-19), 2), (0x0df0, .fifoPush 3 .x11, 2),
   (0x0df2, .imm .addi .x12 .x0 (-1), 2), (0x0df4, .fifoPush 3 .x12, 2),
   (0x0df6, .lw .x5 .x2 36, 2), (0x0df8, .fifoPush 3 .x5, 2),
   (0x0dfa, .lw .x6 .x2 40, 2), (0x0dfc, .fifoPush 3 .x6, 2),
   (0x0dfe, .nop, 2), (0x0e00, .imm .addi .x13 .x0 256, 4),
   (0x0e04, .evSet .x13, 2), (0x0e06, .imm .addi .x26 .x0 20, 2)]

private noncomputable def c1sSgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e08, .fifoPop .x8 1, 2), (0x0e0a, .fifoPop .x9 1, 2),
   (0x0e0c, .imm .addi .x26 .x26 (-1), 4)]

private noncomputable def c1sSgLimb0AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e14, .bin .mul .x15 .x8 .x11, 4), (0x0e18, .bin .mulhsu .x3 .x8 .x11, 4),
   (0x0e1c, .bin .mul .x13 .x9 .x5, 4), (0x0e20, .bin .mulhsu .x4 .x9 .x5, 4),
   (0x0e24, .bin .add .x15 .x15 .x13, 2), (0x0e26, .bin .add .x3 .x3 .x4, 2),
   (0x0e28, .bin .sltu .x13 .x15 .x13, 4), (0x0e2c, .imm .srli .x15 .x15 30, 2),
   (0x0e2e, .bin .add .x3 .x3 .x13, 2)]

private noncomputable def c1sSgLimb0BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e30, .bin .mul .x13 .x8 .x12, 4), (0x0e34, .bin .mul .x14 .x9 .x6, 4),
   (0x0e38, .bin .add .x13 .x13 .x14, 2), (0x0e3a, .bin .add .x13 .x13 .x3, 2),
   (0x0e3c, .imm .slli .x13 .x13 2, 2), (0x0e3e, .bin .or .x13 .x13 .x15, 2),
   (0x0e40, .fifoPush 0 .x13, 2), (0x0e42, .fifoPop .x13 1, 2),
   (0x0e44, .fifoPop .x14 1, 2), (0x0e46, .sw .x13 .x2 116, 2),
   (0x0e48, .sw .x14 .x2 120, 2), (0x0e4a, .nop, 2),
   (0x0e4c, .imm .srli .x6 .x26 1, 4), (0x0e50, .imm .addi .x6 .x6 2, 2),
   (0x0e52, .imm .addi .x14 .x0 8, 2)]

private noncomputable def c1sSgClamp8Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e58, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c1sSgCallFOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e5a, .nop, 2), (0x0e5c, .sw .x6 .x2 124, 2),
   (0x0e5e, .imm .addi .x10 .x2 72, 2), (0x0e60, .bin .add .x11 .x0 .x2, 2),
   (0x0e62, .imm .addi .x12 .x2 36, 2)]

private noncomputable def c1sSgCallGOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e66, .lw .x8 .x2 116, 2), (0x0e68, .lw .x9 .x2 120, 2),
   (0x0e6a, .lw .x6 .x2 124, 2), (0x0e6c, .imm .addi .x10 .x2 36, 2),
   (0x0e6e, .bin .add .x11 .x0 .x2, 2), (0x0e70, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def c1sSgCopyHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e74, .lw .x6 .x2 124, 2), (0x0e76, .imm .addi .x6 .x6 1, 2),
   (0x0e78, .bin .add .x10 .x0 .x2, 2), (0x0e7a, .nop, 2)]

private noncomputable def c1sSgWait7Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e88, .imm .addi .x13 .x0 128, 4), (0x0e8c, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c1sSgClrChkOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e90, .evClr .x13, 2), (0x0e92, .nop, 2), (0x0e94, .imm .addi .x14 .x26 (-1), 4)]

private noncomputable def c1sSgSendNextOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e9a, .lw .x11 .x2 0, 2), (0x0e9c, .fifoPush 3 .x11, 2),
   (0x0e9e, .lw .x12 .x2 4, 2), (0x0ea0, .fifoPush 3 .x12, 2),
   (0x0ea2, .lw .x5 .x2 36, 2), (0x0ea4, .fifoPush 3 .x5, 2),
   (0x0ea6, .lw .x6 .x2 40, 2), (0x0ea8, .fifoPush 3 .x6, 2),
   (0x0eaa, .nop, 2), (0x0eac, .imm .addi .x13 .x0 256, 4),
   (0x0eb0, .evSet .x13, 2)]

private noncomputable def c1sSgLastCallOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eb4, .imm .addi .x10 .x2 72, 2), (0x0eb6, .bin .add .x11 .x0 .x2, 2),
   (0x0eb8, .imm .addi .x12 .x2 36, 2), (0x0eba, .imm .addi .x6 .x0 2, 2)]

private noncomputable def c1sSgPushSignOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ebe, .fifoPush 0 .x15, 2)]

private theorem c1s_dec1 :
    decodeSLBlock4 1 0x0d98 3 = some c1sFinSwHeadOps ∧
    decodeSLBlock4 1 0x0db2 3 = some c1sWait10Ops ∧
    checkEvWait4At 1 0x0dba .x13 2 = true ∧
    decodeSLBlock4 1 0x0dbc 2 = some c1sSendZ2HeadOps ∧
    decodeSLBlock4 1 0x0dca 2 = some c1sPopZ2frOps ∧
    checkJal4At 1 0x0dce .x1 246 2 = true ∧
    decodeSLBlock4 1 0x0dd0 6 = some c1sInitFgHeadOps ∧
    decodeSLBlock4 1 0x0de4 16 = some c1sInitFgTailOps :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c1s_dec2 :
    decodeSLBlock4 1 0x0e08 3 = some c1sSgHeadOps ∧
    checkBranch4At 1 0x0e10 0 .x26 .x0 164 4 = true ∧
    decodeSLBlock4 1 0x0e14 9 = some c1sSgLimb0AOps ∧
    decodeSLBlock4 1 0x0e30 15 = some c1sSgLimb0BOps ∧
    checkBranch4At 1 0x0e54 2 .x6 .x14 6 4 = true ∧
    decodeSLBlock4 1 0x0e58 1 = some c1sSgClamp8Ops ∧
    decodeSLBlock4 1 0x0e5a 5 = some c1sSgCallFOps ∧
    checkJal4At 1 0x0e64 .x1 (-696) 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c1s_dec3 :
    decodeSLBlock4 1 0x0e66 6 = some c1sSgCallGOps ∧
    checkJal4At 1 0x0e72 .x1 (-710) 2 = true ∧
    decodeSLBlock4 1 0x0e74 4 = some c1sSgCopyHeadOps ∧
    decodeSLBlock4 1 0x0e88 2 = some c1sSgWait7Ops ∧
    checkEvWait4At 1 0x0e8e .x14 2 = true ∧
    decodeSLBlock4 1 0x0e90 3 = some c1sSgClrChkOps ∧
    checkBranch4At 1 0x0e98 0 .x14 .x0 (-144) 2 = true ∧
    decodeSLBlock4 1 0x0e9a 11 = some c1sSgSendNextOps ∧
    checkJal4At 1 0x0eb2 .x0 (-170) 2 = true ∧
    decodeSLBlock4 1 0x0eb4 4 = some c1sSgLastCallOps ∧
    checkJal4At 1 0x0ebc .x1 (-784) 2 = true ∧
    decodeSLBlock4 1 0x0ebe 1 = some c1sSgPushSignOps ∧
    checkJal4At 1 0x0ec0 .x0 0 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. Final Cswap + `z2f` Send + `z2fr` Pop + `f/g` Init (`0x0d98 -> 0x0e08`) -/

private theorem c1_fin_sg_init_exec (z2 z3 z2fr : List (BitVec 32))
    (hz2 : z2.length = 8) (hz3 : z3.length = 8) (hzfr : z2fr.length = 8)
    (swap : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d98#32) (hsp : c0.regs.X2 = c1Sp)
    (hz2M : readWords im0 c1Sp 8 = z2)
    (hswM : im0.readWord ((c1Sp + 164#32).extractLsb' 2 10) = swap) :
    let z2f := cswapWords z2 z3 swap
    CoreIoExec 1 (c1FinAndSgInitTr z2 z3 z2f z2fr)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        let st0 := sg4Init z2fr
        coreImemLoaded 1 im ∧
        readWords im c1Sp 9 = st0.f ∧
        readWords im (c1Sp + 36#32) 9 = st0.g ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧ c.gpioMask = 20#32 ∧
        c.regs.X11 = st0.f.getD 0 0#32 ∧ c.regs.X12 = st0.f.getD 1 0#32 ∧
        c.regs.X5 = st0.g.getD 0 0#32 ∧ c.regs.X6 = st0.g.getD 1 0#32) := by
  let z2f := cswapWords z2 z3 swap
  have hz2f : z2f.length = 8 := by
    dsimp only [z2f]; rw [cswapWords_length _ _ _ (hz2.trans hz3.symm), hz2]
  have hH := coreIoExec_of_slBlock4 1 3 0x0d98 c1sFinSwHeadOps c0 im0 [] c1s_dec1.1
    hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c1sFinSwHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp, show c1Sp = 0x0f50#32 from rfl]
      exact ⟨c1s_local_ok 164 (by decide) (by decide), trivial, trivial, trivial⟩)
  let cH := (evalSLBlock4 c1sFinSwHeadOps c0 im0 []).1
  have hH' : CoreIoExec 1 [(0x0d98#32, .pure), (0x0d9a#32, .pure), (0x0d9c#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cH ∧ im = im0) := hH.1
  rcases c1_fin_cswap_loop_exec 8 (Nat.le_refl 8) z2 z3 hz2 hz3 0 (by decide) (by decide) swap
    cH im0 hH.2.1 hH.2.2.2.1 hH.2.2.2.2
    (by dsimp only [cH, evalSLBlock4, c1sFinSwHeadOps, execMini4]; rw [hpc]; decide)
    (by dsimp only [cH, evalSLBlock4, c1sFinSwHeadOps, execMini4, setSReg, BioRegs.set]; exact hsp)
    (by
      dsimp only [cH, evalSLBlock4, c1sFinSwHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hsp, BitVec.zero_add, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero])
    (by
      dsimp only [cH, evalSLBlock4, c1sFinSwHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      decide)
    (by
      dsimp only [cH, evalSLBlock4, c1sFinSwHeadOps, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hsp, show (164 : Int64).toBitVec.setWidth 32 = 164#32 from rfl, hswM])
    (by simpa [BitVec.add_zero] using hz2M) with
    ⟨c1, im1, heSw, hld1, _, hz2f1, hnt1, hnp1, hpc1, hsp1⟩
  have hW := coreIoExec_of_slBlock4 1 3 0x0db2 c1sWait10Ops c1 im1 [] c1s_dec1.2.1
    hld1 hnt1 hnp1 hpc1
    (by dsimp [SLBlock4Pre, c1sWait10Ops, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  let cW := (evalSLBlock4 c1sWait10Ops c1 im1 []).1
  have hW' : CoreIoExec 1 [(0x0db2#32, .pure), (0x0db4#32, .pure), (0x0db8#32, .pure)]
      (fun c im => c = c1 ∧ im = im1) (fun c im => c = cW ∧ im = im1) := hW.1
  have hcW_em : cW.eventMask = 1024#32 := by
    dsimp only [cW, evalSLBlock4, c1sWait10Ops, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]; decide
  have hEW := coreIoExec_evWait4 1 0x0dba .x13 2 0x0dbc#32 cW im1 c1s_dec1.2.2.1 (by decide)
    (by rw [hcW_em]; decide) hW.2.1 hW.2.2.2.1 hW.2.2.2.2
    (by dsimp only [cW, evalSLBlock4, c1sWait10Ops, execMini4]; rw [hpc1]; decide)
  rw [hcW_em] at hEW
  have hEW' : CoreIoExec 1 [(0x0dba#32, .evWait 1024#32)]
      (fun c im => c = cW ∧ im = im1)
      (fun c im => ∃ v, c = { setSReg cW .x13 v with pc := 0x0dbc#32 } ∧ im = im1) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterWait : ∀ evVal : BitVec 32,
      let cA : BioCoreState := { setSReg cW .x13 evVal with pc := 0x0dbc#32 }
      CoreIoExec 1
        ([(0x0dbc#32, .pure), (0x0dbe#32, .pure)] ++
         (z2f.map fun w => [(0x0dc0#32, .pure), (0x0dc2#32, .fifoPush 0 w), (0x0dc4#32, .pure),
           (0x0dc6#32, .pure), (0x0dc8#32, .pure)]).flatten ++
         [(0x0dca#32, .pure), (0x0dcc#32, .pure), (0x0dce#32, .pure)] ++
         c1PopnX17Tr z2fr ++
         [(0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure),
          (0x0dd6#32, .pure), (0x0dd8#32, .pure), (0x0dda#32, .pure)] ++
         (List.replicate 6 [(0x0ddc#32, .pure), (0x0dde#32, .pure),
           (0x0de0#32, .pure), (0x0de2#32, .pure)]).flatten ++
         [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
          (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
          (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
          (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 (z2fr.getD 0 0#32)),
          (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 (z2fr.getD 1 0#32)),
          (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32, .pure)])
        (fun c im => c = cA ∧ im = im1)
        (fun c im =>
          let st0 := sg4Init z2fr
          coreImemLoaded 1 im ∧
          readWords im c1Sp 9 = st0.f ∧
          readWords im (c1Sp + 36#32) 9 = st0.g ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧ c.gpioMask = 20#32 ∧
          c.regs.X11 = st0.f.getD 0 0#32 ∧ c.regs.X12 = st0.f.getD 1 0#32 ∧
          c.regs.X5 = st0.g.getD 0 0#32 ∧ c.regs.X6 = st0.g.getD 1 0#32) := by
    intro evVal
    let cA : BioCoreState := { setSReg cW .x13 evVal with pc := 0x0dbc#32 }
    have hcA_sp : cA.regs.X2 = c1Sp := by
      dsimp only [cA, cW, evalSLBlock4, c1sWait10Ops, execMini4, setSReg, BioRegs.set]; exact hsp1
    have hSH := coreIoExec_of_slBlock4 1 2 0x0dbc c1sSendZ2HeadOps cA im1 []
      c1s_dec1.2.2.2.1 hld1 hW.2.2.2.1 hW.2.2.2.2 rfl
      (by dsimp [SLBlock4Pre, c1sSendZ2HeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
    let cSH := (evalSLBlock4 c1sSendZ2HeadOps cA im1 []).1
    have hSH' : CoreIoExec 1 [(0x0dbc#32, .pure), (0x0dbe#32, .pure)]
        (fun c im => c = cA ∧ im = im1) (fun c im => c = cSH ∧ im = im1) := hSH.1
    rcases c1_send_z2_loop_exec 8 (Nat.le_refl 8) z2f hz2f 0 (by decide) (by decide) cSH im1
      hSH.2.1 hSH.2.2.2.1 hSH.2.2.2.2
      (by dsimp only [cSH, evalSLBlock4, c1sSendZ2HeadOps, execMini4, cA]; decide)
      (by dsimp only [cSH, evalSLBlock4, c1sSendZ2HeadOps, execMini4, setSReg,
        BioRegs.set]; exact hcA_sp)
      (by
        dsimp only [cSH, evalSLBlock4, c1sSendZ2HeadOps, execMini4, evalBinOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [hcA_sp, BitVec.zero_add, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero])
      (by
        dsimp only [cSH, evalSLBlock4, c1sSendZ2HeadOps, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        decide)
      hz2f1 with ⟨c2, heSend, hnt2, hnp2, hpc2, hsp2⟩
    have hPZ := coreIoExec_of_slBlock4 1 2 0x0dca c1sPopZ2frOps c2 im1 []
      c1s_dec1.2.2.2.2.1 hld1 hnt2 hnp2 hpc2
      (by dsimp [SLBlock4Pre, c1sPopZ2frOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
    let cPZ := (evalSLBlock4 c1sPopZ2frOps c2 im1 []).1
    have hPZ' : CoreIoExec 1 [(0x0dca#32, .pure), (0x0dcc#32, .pure)]
        (fun c im => c = c2 ∧ im = im1) (fun c im => c = cPZ ∧ im = im1) := hPZ.1
    have hJP := coreIoExec_jal4_tgt 1 0x0dce .x1 246 2 0x0dd0#32 0x0ec4#32
      cPZ im1 c1s_dec1.2.2.2.2.2.1 (by decide) (by decide) hPZ.2.1 hPZ.2.2.2.1 hPZ.2.2.2.2
      (by dsimp only [cPZ, evalSLBlock4, c1sPopZ2frOps, execMini4]; rw [hpc2]; decide)
    let cJP : BioCoreState := { setSReg cPZ .x1 0x0dd0#32 with pc := 0x0ec4#32 }
    rcases c1_popn_x17_exec z2fr hzfr 36 (by decide) (by decide) cJP im1 hld1
      hPZ.2.2.2.1 hPZ.2.2.2.2 rfl
      (by dsimp only [cJP, cPZ, evalSLBlock4, c1sPopZ2frOps, execMini4, setSReg,
        BioRegs.set]; exact hsp2)
      (by dsimp only [cJP, cPZ, evalSLBlock4, c1sPopZ2frOps, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set]; rw [hsp2]; rfl)
      (by dsimp only [cJP, cPZ, evalSLBlock4, c1sPopZ2frOps, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set]; decide) with
      ⟨c3, im2, hePop, hld2, _, hgz2fr, hnt3, hnp3, hpc3, hsp3⟩
    have hpc3' : c3.pc = 0x0dd0#32 := by
      rw [hpc3]; dsimp only [cJP, setSReg, BioRegs.set]; decide
    -- `c1sInitFgHeadOps` + `c1_fill_neg1_loop_exec 6` + `c1sInitFgTailOps` (destructure `c3`!)
    have hFgTail : CoreIoExec 1
        ([(0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure),
          (0x0dd6#32, .pure), (0x0dd8#32, .pure), (0x0dda#32, .pure)] ++
         (List.replicate 6 [(0x0ddc#32, .pure), (0x0dde#32, .pure),
           (0x0de0#32, .pure), (0x0de2#32, .pure)]).flatten ++
         [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
          (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
          (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
          (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 (z2fr.getD 0 0#32)),
          (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 (z2fr.getD 1 0#32)),
          (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32, .pure)])
        (fun c im => c = c3 ∧ im = im2)
        (fun c im =>
          let st0 := sg4Init z2fr
          coreImemLoaded 1 im ∧ readWords im c1Sp 9 = st0.f ∧
          readWords im (c1Sp + 36#32) 9 = st0.g ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧ c.gpioMask = 20#32 ∧
          c.regs.X11 = st0.f.getD 0 0#32 ∧ c.regs.X12 = st0.f.getD 1 0#32 ∧
          c.regs.X5 = st0.g.getD 0 0#32 ∧ c.regs.X6 = st0.g.getD 1 0#32) := by
      rcases c3 with ⟨pc3, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt3 hnp3 hpc3' hsp3 ⊢
      subst tr; subst pw; subst pc3; subst hsp3
      let c3' : BioCoreState :=
        ⟨0x0dd0#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hFH := coreIoExec_of_slBlock4 1 6 0x0dd0 c1sInitFgHeadOps c3' im2 []
        c1s_dec1.2.2.2.2.2.2.1 hld2 rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1sInitFgHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c3']
          rw [show c1Sp = 0x0f50#32 from rfl]
          exact ⟨c1s_stack_ok 68 (by decide) (by decide), trivial,
            c1s_stack_ok 0 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
      let cFH := (evalSLBlock4 c1sInitFgHeadOps c3' im2 []).1
      let im3 := (evalSLBlock4 c1sInitFgHeadOps c3' im2 []).2.1
      have hFH' : CoreIoExec 1
          [(0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure),
           (0x0dd6#32, .pure), (0x0dd8#32, .pure), (0x0dda#32, .pure)]
          (fun c im => c = c3' ∧ im = im2) (fun c im => c = cFH ∧ im = im3) := hFH.1
      have him3Eq : im3 = (im2.writeWord ((c1Sp + 68#32).extractLsb' 2 10) 0#32).writeWord
          (c1Sp.extractLsb' 2 10) 0xffffffed#32 := by
        dsimp only [im3, evalSLBlock4, c1sInitFgHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c3']
        rfl
      rcases c1_fill_neg1_loop_exec 6 (Nat.le_refl 6) 4 (by decide) (by decide) cFH im3
        hFH.2.1 hFH.2.2.2.1 hFH.2.2.2.2
        (by dsimp only [cFH, evalSLBlock4, c1sInitFgHeadOps, execMini4, c3']; decide)
        (by dsimp only [cFH, evalSLBlock4, c1sInitFgHeadOps, execMini4, setSReg, BioRegs.set, c3'])
        (by dsimp only [cFH, evalSLBlock4, c1sInitFgHeadOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c3']; rfl)
        (by dsimp only [cFH, evalSLBlock4, c1sInitFgHeadOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c3']; decide)
        (by dsimp only [cFH, evalSLBlock4, c1sInitFgHeadOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c3']; decide) with
        ⟨c4, im4, heFill, hld4, hag4, hfill4, hnt4, hnp4, hpc4, hsp4⟩
      have hg36_4 : readWords im4 (c1Sp + 36#32) 9 = z2fr ++ [0#32] := by
        have hag24_8 : ∀ idx : BitVec 10, 989 ≤ idx.toNat → idx.toNat < 997 →
            im4.readWord idx = im2.readWord idx := by
          intro idx hlo hhi
          rw [hag4 idx (by omega), him3Eq,
            drv_wr_ne _ _ _ _ (by
              have : (c1Sp.extractLsb' 2 10).toNat = 980 := by decide
              simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega),
            drv_wr_ne _ _ _ _ (by
              have : ((c1Sp + 68#32).extractLsb' 2 10).toNat = 997 := by decide
              simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega)]
        have hw8 : readWords im4 (c1Sp + 36#32) 8 = z2fr := by
          rw [← hgz2fr]
          have hsub : ∀ (n : Nat) (b : BitVec 32), b.toNat + 4 * n ≤ 0x1000 → b.toNat % 4 = 0 →
              989 ≤ b.toNat / 4 → b.toNat / 4 + n ≤ 997 →
              readWords im4 b n = readWords im2 b n := by
            intro n; induction n with
            | zero => intros; rfl
            | succ k ih =>
              intro b hhi hal hlo hup
              have hidx : (b.extractLsb' 2 10).toNat = b.toNat / 4 := by
                rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
                exact Nat.mod_eq_of_lt (by omega)
              have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
                rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
              simp only [readWords, List.cons.injEq]
              exact ⟨hag24_8 _ (by omega) (by omega),
                ih (b + 4#32) (by omega) (by omega) (by omega) (by omega)⟩
          exact hsub 8 (c1Sp + 36#32) (by decide) (by decide) (by decide) (by decide)
        have h997 : im4.readWord ((c1Sp + 68#32).extractLsb' 2 10) = 0#32 := by
          rw [hag4 _ (by
                have : ((c1Sp + 68#32).extractLsb' 2 10).toNat = 997 := by decide
                omega),
            him3Eq,
            drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
        have hsp9 : ∀ im : Imem, readWords im (c1Sp + 36#32) 9 =
            readWords im (c1Sp + 36#32) 8 ++ [im.readWord ((c1Sp + 68#32).extractLsb' 2 10)] :=
          fun _ => by simp only [readWords, BitVec.add_assoc, List.cons_append,
            List.nil_append]; rfl
        rw [hsp9, hw8, h997]
      have hf0_4 : im4.readWord (c1Sp.extractLsb' 2 10) = 0xffffffed#32 := by
        rw [hag4 _ (by
              have : (c1Sp.extractLsb' 2 10).toNat = 980 := by decide
              omega),
          him3Eq, drv_wr_eq _ _ _ _ rfl]
      rcases c4 with ⟨pc4, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
        gm4, em4, tr4, pw4⟩
      dsimp only at hnt4 hnp4 hpc4 hsp4 ⊢
      subst tr4; subst pw4; subst pc4; subst hsp4
      let c4' : BioCoreState :=
        ⟨0x0de4#32, ⟨y1, c1Sp, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
         gm4, em4, false, none⟩
      have hFT := coreIoExec_of_slBlock4 1 16 0x0de4 c1sInitFgTailOps c4' im4 []
        c1s_dec1.2.2.2.2.2.2.2 hld4 rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1sInitFgTailOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c4']
          rw [show c1Sp = 0x0f50#32 from rfl]
          exact ⟨trivial, trivial, c1s_stack_ok 28 (by decide) (by decide),
            c1s_stack_ok 32 (by decide) (by decide), trivial, trivial, trivial, trivial,
            c1s_local_ok 36 (by decide) (by decide), trivial,
            c1s_local_ok 40 (by decide) (by decide), trivial, trivial, trivial, trivial, trivial,
            trivial⟩)
      let cFT := (evalSLBlock4 c1sInitFgTailOps c4' im4 []).1
      let im5 := (evalSLBlock4 c1sInitFgTailOps c4' im4 []).2.1
      have him5Eq : im5 = (im4.writeWord ((c1Sp + 28#32).extractLsb' 2 10) 0x7fffffff#32).writeWord
          ((c1Sp + 32#32).extractLsb' 2 10) 0#32 := by
        dsimp only [im5, evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c4']
        rfl
      have hg36_5 : readWords im5 (c1Sp + 36#32) 9 = z2fr ++ [0#32] := by
        have hag45 : imemAgreeOutside im4 im5 987 989 := by
          rw [him5Eq]; intro idx hidx
          rw [drv_wr_ne _ _ _ _ (by
                have : ((c1Sp + 32#32).extractLsb' 2 10).toNat = 988 := by decide
                simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega),
            drv_wr_ne _ _ _ _ (by
                have : ((c1Sp + 28#32).extractLsb' 2 10).toNat = 987 := by decide
                simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega)]
        rw [drv_readWords_eq_of_agree (by decide) (by decide) hag45 (by decide), hg36_4]
      have hz0 : im5.readWord ((c1Sp + 36#32).extractLsb' 2 10) = z2fr.getD 0 0#32 := by
        have := congrArg (fun l => l.getD 0 0#32) hg36_5
        simp only [readWords, List.getD, List.getElem?_cons_zero] at this
        cases z2fr with
        | nil => simp at hzfr
        | cons _ _ => simpa using this
      have hz1 : im5.readWord ((c1Sp + 40#32).extractLsb' 2 10) = z2fr.getD 1 0#32 := by
        have := congrArg (fun l => l.getD 1 0#32) hg36_5
        simp only [readWords, BitVec.add_assoc, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero] at this
        rcases z2fr with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hzfr; done)
        simpa [show (36#32 : BitVec 32) + 4#32 = 40#32 by decide] using this
      have hFT' : CoreIoExec 1
          [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
           (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
           (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
           (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 (z2fr.getD 0 0#32)),
           (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 (z2fr.getD 1 0#32)),
           (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32, .pure)]
          (fun c im => c = c4' ∧ im = im4) (fun c im => c = cFT ∧ im = im5) := by
        have h1 := hFT.1
        have heq : (evalSLBlock4 c1sInitFgTailOps c4' im4 []).2.2.2 =
            [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
             (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
             (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
             (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 (z2fr.getD 0 0#32)),
             (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 (z2fr.getD 1 0#32)),
             (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32,
               .pure)] := by
          dsimp only [evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c4']
          rw [show ((36 : Int64).toBitVec.setWidth 32) = 36#32 from rfl,
              show ((40 : Int64).toBitVec.setWidth 32) = 40#32 from rfl,
              show ((28 : Int64).toBitVec.setWidth 32) = 28#32 from rfl,
              show ((32 : Int64).toBitVec.setWidth 32) = 32#32 from rfl]
          have h524 : ((524288 : Int64).toBitVec.setWidth 32 <<< 12) +
              ((-1 : Int64).toBitVec.setWidth 32) = 0x7fffffff#32 := by decide
          rw [h524, ← him5Eq, hz0, hz1]
          rfl
        exact heq ▸ h1
      have hf5 : readWords im5 c1Sp 9 = p25519Limbs ++ [0#32] := by
        have hf0 : im5.readWord (c1Sp.extractLsb' 2 10) = 0xffffffed#32 := by
          rw [him5Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), hf0_4]
        have hf16 : readWords im5 (c1Sp + 4#32) 6 = List.replicate 6 0xffffffff#32 := by
          have hag45 : imemAgreeOutside im4 im5 987 989 := by
            rw [him5Eq]; intro idx hidx
            rw [drv_wr_ne _ _ _ _ (by
                  have : ((c1Sp + 32#32).extractLsb' 2 10).toNat = 988 := by decide
                  simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega),
              drv_wr_ne _ _ _ _ (by
                  have : ((c1Sp + 28#32).extractLsb' 2 10).toNat = 987 := by decide
                  simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega)]
          rw [drv_readWords_eq_of_agree (by decide) (by decide) hag45 (by decide)]
          exact hfill4
        have hf7 : im5.readWord ((c1Sp + 28#32).extractLsb' 2 10) = 0x7fffffff#32 := by
          rw [him5Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
        have hf8 : im5.readWord ((c1Sp + 32#32).extractLsb' 2 10) = 0#32 := by
          rw [him5Eq, drv_wr_eq _ _ _ _ rfl]
        have h9 : readWords im5 c1Sp 9 =
            im5.readWord (c1Sp.extractLsb' 2 10) ::
              (readWords im5 (c1Sp + 4#32) 6 ++
                [im5.readWord ((c1Sp + 28#32).extractLsb' 2 10),
                 im5.readWord ((c1Sp + 32#32).extractLsb' 2 10)]) := by
          simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]; rfl
        rw [h9, hf0, hf16, hf7, hf8]; rfl
      have hAll := (hFH'.trans heFill).trans hFT'
      refine hAll.conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => ?_
      subst hc; subst hi
      refine ⟨hFT.2.1, hf5, hg36_5, hFT.2.2.2.1, hFT.2.2.2.2,
        by dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, c4']; decide,
        by dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, setSReg, BioRegs.set, c4'],
        by dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c4']; decide,
        by dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c4', sg4Init, p25519Limbs]; decide,
        by dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c4', sg4Init, p25519Limbs]; decide,
        ?_, ?_⟩
      · dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c4']
        have h524 : ((524288 : Int64).toBitVec.setWidth 32 <<< 12) +
            ((-1 : Int64).toBitVec.setWidth 32) = 0x7fffffff#32 := by decide
        rw [show ((36 : Int64).toBitVec.setWidth 32) = 36#32 from rfl,
            show ((28 : Int64).toBitVec.setWidth 32) = 28#32 from rfl,
            show ((32 : Int64).toBitVec.setWidth 32) = 32#32 from rfl,
            h524, ← him5Eq, hz0]
        cases z2fr with
        | nil => simp at hzfr
        | cons _ _ => rfl
      · dsimp only [cFT, evalSLBlock4, c1sInitFgTailOps, execMini4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c4']
        have h524 : ((524288 : Int64).toBitVec.setWidth 32 <<< 12) +
            ((-1 : Int64).toBitVec.setWidth 32) = 0x7fffffff#32 := by decide
        rw [show ((40 : Int64).toBitVec.setWidth 32) = 40#32 from rfl,
            show ((28 : Int64).toBitVec.setWidth 32) = 28#32 from rfl,
            show ((32 : Int64).toBitVec.setWidth 32) = 32#32 from rfl,
            h524, ← him5Eq, hz1]
        rcases z2fr with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hzfr; done)
        rfl
    have hAAll := ((((hSH'.trans heSend).trans hPZ').trans hJP).trans hePop).trans hFgTail
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAAll
  have hTail := coreIoExec_exists_left hAfterWait
  have hFull := (((hH'.trans heSw).trans hW').trans hEW').trans hTail
  simpa only [c1FinAndSgInitTr, List.append_assoc, List.cons_append, List.nil_append] using hFull

/-! ## 3. Core 1 SafeGCD Round Helpers & Loop (`0x0e08 -> 0x0eb4`) -/

private theorem sgFgLoop_len (u v : BitVec 32) :
    ∀ (fs gs : List (BitVec 32)) (prev acc : BitVec 32),
      fs.length = gs.length → 1 ≤ fs.length →
      (sgFgLoop u v fs gs prev acc).length = fs.length + 1
  | [], _, _, _, _, h1 => absurd h1 (by simp)
  | [f], [g], _, _, _, _ => rfl
  | [_], _ :: _ :: _, _, _, hEq, _ => by simp at hEq
  | _ :: _ :: _, [_], _, _, hEq, _ => by simp at hEq
  | _, [], _, _, hEq, h1 => by simp at hEq; subst hEq; simp at h1
  | f :: f' :: fs, g :: g' :: gs, prev, acc, hEq, _ => by
    simp only [sgFgLoop, List.length_cons]
    have ih := sgFgLoop_len u v (f' :: fs) (g' :: gs)
      (sgMacU u v f g acc).1 (sgMacU u v f g acc).2 (by simpa using hEq) (by simp)
    simp only [List.length_cons] at ih ⊢; omega

private theorem sgUpdateFg_len (u v : BitVec 32) (fs gs : List (BitVec 32))
    (hEq : fs.length = gs.length) (h2 : 2 ≤ fs.length) :
    (sgUpdateFg u v fs gs).length = fs.length := by
  rcases fs with _ | ⟨f0, fs'⟩; · simp at h2
  rcases gs with _ | ⟨g0, gs'⟩; · simp at hEq
  unfold sgUpdateFg
  have ih := sgFgLoop_len u v fs' gs' (u * f0 + v * g0)
    (bv32Mulhsu u f0 + bv32Mulhsu v g0 + if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    (by simpa using hEq) (by simp at h2; omega)
  simp only [List.length_cons]; omega

private def c1SgLen (r : Nat) : Nat := if r = 0 then 9 else sgNu (r - 1) + 1

private theorem c1SgNu_bounds (r : Nat) (hr : r < 19) :
    2 ≤ sgNu r ∧ sgNu r ≤ 8 ∧ sgNu r + 1 ≤ c1SgLen r := by
  unfold c1SgLen
  split <;> (simp only [sgNu, show r ≠ 19 by omega, show r - 1 ≠ 19 by omega, ↓reduceIte,
    Nat.min_def]; split <;> (try split) <;> omega)

private theorem c1_sg_limb0_exec (r : Nat) (hr : r < 19)
    (u v q rr f0 f1 g0 g1 : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e08#32) (hsp : c0.regs.X2 = c1Sp)
    (hgm : c0.gpioMask = BitVec.ofNat 32 (20 - r))
    (hf0 : c0.regs.X11 = f0) (hf1 : c0.regs.X12 = f1)
    (hg0 : c0.regs.X5 = g0) (hg1 : c0.regs.X6 = g1) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1
        ([(0x0e08#32, .fifoPop 1 u), (0x0e0a#32, .fifoPop 1 v),
          (0x0e0c#32, .pure), (0x0e10#32, .pure),
          (0x0e14#32, .pure), (0x0e18#32, .pure), (0x0e1c#32, .pure), (0x0e20#32, .pure),
          (0x0e24#32, .pure), (0x0e26#32, .pure), (0x0e28#32, .pure), (0x0e2c#32, .pure),
          (0x0e2e#32, .pure), (0x0e30#32, .pure), (0x0e34#32, .pure), (0x0e38#32, .pure),
          (0x0e3a#32, .pure), (0x0e3c#32, .pure), (0x0e3e#32, .pure),
          (0x0e40#32, .fifoPush 0 (sgLimb0 u v f0 f1 g0 g1)),
          (0x0e42#32, .fifoPop 1 q), (0x0e44#32, .fifoPop 1 rr),
          (0x0e46#32, .pure), (0x0e48#32, .pure), (0x0e4a#32, .pure),
          (0x0e4c#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] ++
         (if r < 8 then [(0x0e58#32, .pure)] else []))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧ imemAgreeOutside im0 im1 1009 1011 ∧
      im1.readWord ((c1Sp + 116#32).extractLsb' 2 10) = q ∧
      im1.readWord ((c1Sp + 120#32).extractLsb' 2 10) = rr ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0e5a#32 ∧ c1.regs.X2 = c1Sp ∧
      c1.gpioMask = BitVec.ofNat 32 (19 - r) ∧
      c1.regs.X8 = u ∧ c1.regs.X9 = v ∧ c1.regs.X6 = BitVec.ofNat 32 (sgNu r) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hgm hf0 hf1 hg0 hg1 ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst hgm; subst x11; subst x12; subst x5; subst x6
  let c0' : BioCoreState :=
    ⟨0x0e08#32, ⟨x1, c1Sp, x3, x4, g0, g1, x7, x8, x9, x10, f0, f1, x13, x14, x15⟩,
     BitVec.ofNat 32 (20 - r), em, false, none⟩
  have hH := coreIoExec_of_slBlock4 1 3 0x0e08 c1sSgHeadOps c0' im0 [u, v]
    c1s_dec2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1sSgHeadOps, Mini4Pre, execMini4]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1sSgHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hH
  have hgmDec : BitVec.ofNat 32 (20 - r) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (19 - r) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
    rw [hm1]; omega
  simp only [List.headD_cons, hgmDec,
    show (0x0e08#32 : BitVec 32) + 2#32 = 0x0e0a#32 by decide,
    show (0x0e0a#32 : BitVec 32) + 2#32 = 0x0e0c#32 by decide,
    show (0x0e0c#32 : BitVec 32) + 4#32 = 0x0e10#32 by decide] at hH
  let cH : BioCoreState :=
    ⟨0x0e10#32, ⟨x1, c1Sp, x3, x4, g0, g1, x7, u, v, x10, f0, f1, x13, x14, x15⟩,
     BitVec.ofNat 32 (19 - r), em, false, none⟩
  have hBr := coreIoExec_branch4_tgt 1 0x0e10 0 .x26 .x0 164 4 0x0eb4#32 0x0e14#32
    cH im0 c1s_dec2.2.1 (by decide) (by decide) hld rfl rfl rfl
  have hnz : (BitVec.ofNat 32 (19 - r) == 0#32) = false := by
    cases h : (BitVec.ofNat 32 (19 - r) == 0#32)
    · rfl
    · exfalso
      have heq := congrArg BitVec.toNat (beq_iff_eq.mp h)
      rw [BitVec.toNat_ofNat] at heq
      have : (0#32 : BitVec 32).toNat = 0 := rfl; omega
  let cA0 : BioCoreState := { cH with pc := 0x0e14#32 }
  have hBr' : CoreIoExec 1 [(0x0e10#32, .pure)]
      (fun c im => c = cH ∧ im = im0) (fun c im => c = cA0 ∧ im = im0) :=
    hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
      simp only [getSReg, BioRegs.get, cH, hnz, Bool.false_eq_true, ↓reduceIte] at hc
      exact ⟨hc, hi⟩)
  have hA := coreIoExec_of_slBlock4 1 9 0x0e14 c1sSgLimb0AOps cA0 im0 []
    c1s_dec2.2.2.1 hld rfl rfl rfl
    (by dsimp [SLBlock4Pre, c1sSgLimb0AOps, Mini4Pre]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;> trivial)
  dsimp only [evalSLBlock4, c1sSgLimb0AOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA0, cH] at hA
  let a5b := u * f0 + v * g0
  let gpc := (bv32Mulhsu u f0 + bv32Mulhsu v g0) + (if a5b.ult (v * g0) then 1#32 else 0#32)
  let lo := a5b.ushiftRight 30
  have h30n : (30 : Int64).toBitVec.toNat = 30 := by decide
  simp only [h30n,
    show (0x0e14#32 : BitVec 32) + 4#32 = 0x0e18#32 by decide,
    show (0x0e18#32 : BitVec 32) + 4#32 = 0x0e1c#32 by decide,
    show (0x0e1c#32 : BitVec 32) + 4#32 = 0x0e20#32 by decide,
    show (0x0e20#32 : BitVec 32) + 4#32 = 0x0e24#32 by decide,
    show (0x0e24#32 : BitVec 32) + 2#32 = 0x0e26#32 by decide,
    show (0x0e26#32 : BitVec 32) + 2#32 = 0x0e28#32 by decide,
    show (0x0e28#32 : BitVec 32) + 4#32 = 0x0e2c#32 by decide,
    show (0x0e2c#32 : BitVec 32) + 2#32 = 0x0e2e#32 by decide,
    show (0x0e2e#32 : BitVec 32) + 2#32 = 0x0e30#32 by decide] at hA
  let cB0 : BioCoreState :=
    ⟨0x0e30#32, ⟨x1, c1Sp, gpc, bv32Mulhsu v g0, g0, g1, x7, u, v, x10, f0, f1,
      if a5b.ult (v * g0) then 1#32 else 0#32, x14, lo⟩,
     BitVec.ofNat 32 (19 - r), em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 15 0x0e30 c1sSgLimb0BOps cB0 im0 [q, rr]
    c1s_dec2.2.2.2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1sSgLimb0BOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cB0]
      rw [show c1Sp = 0x0f50#32 from rfl]
      refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        List.cons_ne_nil _ _, List.cons_ne_nil _ _,
        c1s_stack_ok 116 (by decide) (by decide), c1s_stack_ok 120 (by decide) (by decide),
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1sSgLimb0BOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cB0] at hB
  have hsh1 : (BitVec.ofNat 32 (19 - r)).ushiftRight ((1 : Int64).toBitVec.toNat) +
      (2 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 ((19 - r) / 2 + 2) := by
    apply BitVec.eq_of_toNat_eq
    have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
    have h2n : ((2 : Int64).toBitVec.setWidth 32).toNat = 2 := by decide
    rw [show ∀ (x : BitVec 32) (n : Nat), x.ushiftRight n = x >>> n from fun _ _ => rfl,
      BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      h1n, h2n, Nat.shiftRight_eq_div_pow]
    omega
  have h2n : (2 : Int64).toBitVec.toNat = 2 := by decide
  have h8n : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h116 : (116 : Int64).toBitVec.setWidth 32 = 116#32 := by decide
  have h120 : (120 : Int64).toBitVec.setWidth 32 = 120#32 := by decide
  simp only [List.headD_cons, h2n, h8n, h116, h120, hsh1, BitVec.zero_add,
    show (0x0e30#32 : BitVec 32) + 4#32 = 0x0e34#32 by decide,
    show (0x0e34#32 : BitVec 32) + 4#32 = 0x0e38#32 by decide,
    show (0x0e38#32 : BitVec 32) + 2#32 = 0x0e3a#32 by decide,
    show (0x0e3a#32 : BitVec 32) + 2#32 = 0x0e3c#32 by decide,
    show (0x0e3c#32 : BitVec 32) + 2#32 = 0x0e3e#32 by decide,
    show (0x0e3e#32 : BitVec 32) + 2#32 = 0x0e40#32 by decide,
    show (0x0e40#32 : BitVec 32) + 2#32 = 0x0e42#32 by decide,
    show (0x0e42#32 : BitVec 32) + 2#32 = 0x0e44#32 by decide,
    show (0x0e44#32 : BitVec 32) + 2#32 = 0x0e46#32 by decide,
    show (0x0e46#32 : BitVec 32) + 2#32 = 0x0e48#32 by decide,
    show (0x0e48#32 : BitVec 32) + 2#32 = 0x0e4a#32 by decide,
    show (0x0e4a#32 : BitVec 32) + 2#32 = 0x0e4c#32 by decide,
    show (0x0e4c#32 : BitVec 32) + 4#32 = 0x0e50#32 by decide,
    show (0x0e50#32 : BitVec 32) + 2#32 = 0x0e52#32 by decide,
    show (0x0e52#32 : BitVec 32) + 2#32 = 0x0e54#32 by decide] at hB
  let im1 := (im0.writeWord ((c1Sp + 116#32).extractLsb' 2 10) q).writeWord
    ((c1Sp + 120#32).extractLsb' 2 10) rr
  let cB1 : BioCoreState :=
    ⟨0x0e54#32, ⟨x1, c1Sp, gpc, bv32Mulhsu v g0, g0, BitVec.ofNat 32 ((19 - r) / 2 + 2),
      x7, u, v, x10, f0, f1, q, 8#32, lo⟩,
     BitVec.ofNat 32 (19 - r), em, false, none⟩
  have hBr2 := coreIoExec_branch4_tgt 1 0x0e54 2 .x6 .x14 6 4 0x0e5a#32 0x0e58#32
    cB1 im1 c1s_dec2.2.2.2.2.1 (by decide) (by decide) hB.2.1 rfl rfl rfl
  have hag01 : imemAgreeOutside im0 im1 1009 1011 := by
    intro idx hidx
    rw [drv_wr_ne _ _ _ _ (by
          have : ((c1Sp + 120#32).extractLsb' 2 10).toNat = 1010 := by decide
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega),
      drv_wr_ne _ _ _ _ (by
          have : ((c1Sp + 116#32).extractLsb' 2 10).toNat = 1009 := by decide
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [← h] at this; omega)]
  have hq1 : im1.readWord ((c1Sp + 116#32).extractLsb' 2 10) = q := by
    rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
  have hrr1 : im1.readWord ((c1Sp + 120#32).extractLsb' 2 10) = rr :=
    drv_wr_eq _ _ _ _ rfl
  have hslt : (BitVec.ofNat 32 ((19 - r) / 2 + 2)).slt 8#32 = decide (¬ r < 8) := by
    rw [BitVec.slt_eq_decide]
    have ht1 : (BitVec.ofNat 32 ((19 - r) / 2 + 2)).toInt = ((19 - r) / 2 + 2 : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hm : ((19 - r) / 2 + 2) % 2 ^ 32 = (19 - r) / 2 + 2 := Nat.mod_eq_of_lt (by omega)
      rw [hm]; simp only [show 2 * ((19 - r) / 2 + 2) < 2 ^ 32 by omega, ↓reduceIte]
    have ht2 : (8#32 : BitVec 32).toInt = 8 := rfl
    rw [ht1, ht2]; by_cases h8 : r < 8 <;> simp [h8] <;> omega
  have hPre := ((hH.1.trans hBr').trans hA.1).trans hB.1
  by_cases hlt : r < 8
  · have hnu : sgNu r = 8 := by
      simp only [sgNu, show r ≠ 19 by omega, ↓reduceIte, Nat.min_def]; split <;> omega
    let cCl0 : BioCoreState := { cB1 with pc := 0x0e58#32 }
    have hBr2' : CoreIoExec 1 [(0x0e54#32, .pure)]
        (fun c im => c = cB1 ∧ im = im1) (fun c im => c = cCl0 ∧ im = im1) :=
      hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
        simp only [getSReg, BioRegs.get, cB1, hslt, decide_eq_false (by omega : ¬ ¬ r < 8),
          Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨hc, hi⟩)
    have hCl := coreIoExec_of_slBlock4 1 1 0x0e58 c1sSgClamp8Ops cCl0 im1 []
      c1s_dec2.2.2.2.2.2.1 hB.2.1 rfl rfl rfl
      (by dsimp [SLBlock4Pre, c1sSgClamp8Ops, Mini4Pre]; exact ⟨trivial, trivial⟩)
    have hAll := (hPre.trans hBr2').trans hCl.1
    simp only [hlt, ↓reduceIte, List.cons_append, List.nil_append] at hAll ⊢
    refine ⟨_, im1, hAll, hB.2.1, hag01, hq1, hrr1, hCl.2.2.2.1, hCl.2.2.2.2,
      by dsimp only [evalSLBlock4, c1sSgClamp8Ops, execMini4, cCl0, cB1]; decide,
      by dsimp only [evalSLBlock4, c1sSgClamp8Ops, execMini4, setSReg, BioRegs.set, cCl0, cB1],
      by dsimp only [evalSLBlock4, c1sSgClamp8Ops, execMini4, setSReg, BioRegs.set, cCl0, cB1],
      by dsimp only [evalSLBlock4, c1sSgClamp8Ops, execMini4, setSReg, BioRegs.set, cCl0, cB1],
      by dsimp only [evalSLBlock4, c1sSgClamp8Ops, execMini4, setSReg, BioRegs.set, cCl0, cB1],
      by rw [hnu]; dsimp only [evalSLBlock4, c1sSgClamp8Ops, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set, cCl0, cB1]; decide⟩
  · have hnu : sgNu r = (19 - r) / 2 + 2 := by
      simp only [sgNu, show r ≠ 19 by omega, ↓reduceIte, Nat.min_def]; split <;> omega
    let cDone : BioCoreState := { cB1 with pc := 0x0e5a#32 }
    have hBr2' : CoreIoExec 1 [(0x0e54#32, .pure)]
        (fun c im => c = cB1 ∧ im = im1) (fun c im => c = cDone ∧ im = im1) :=
      hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
        simp only [getSReg, BioRegs.get, cB1, hslt, decide_eq_true hlt, ↓reduceIte] at hc
        exact ⟨hc, hi⟩)
    have hAll := hPre.trans hBr2'
    simp only [hlt, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append] at hAll ⊢
    exact ⟨cDone, im1, hAll, hB.2.1, hag01, hq1, hrr1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hnu]⟩

private theorem c1_sg_callF_exec (nU : Nat) (hn1 : 1 ≤ nU) (hn8 : nU ≤ 8)
    (u v : BitVec 32) (fs gs : List (BitVec 32))
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e5a#32) (hsp : c0.regs.X2 = c1Sp)
    (hu : c0.regs.X8 = u) (hv : c0.regs.X9 = v) (hx6 : c0.regs.X6 = BitVec.ofNat 32 nU)
    (hfM : readWords im0 c1Sp (nU + 1) = fs)
    (hgM : readWords im0 (c1Sp + 36#32) (nU + 1) = gs) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1
        ([(0x0e5a#32, .pure), (0x0e5c#32, .pure), (0x0e5e#32, .pure),
          (0x0e60#32, .pure), (0x0e62#32, .pure), (0x0e64#32, .pure)] ++ c1SgUpdateFgTr nU)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      (∀ idx : BitVec 10, idx.toNat ≠ 1011 →
        (idx.toNat < 998 ∨ 998 + (nU + 1) ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      im1.readWord ((c1Sp + 124#32).extractLsb' 2 10) = BitVec.ofNat 32 nU ∧
      readWords im1 (c1Sp + 72#32) (nU + 1) = sgUpdateFg u v fs gs ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0e66#32 ∧ c1.regs.X2 = c1Sp ∧ c1.gpioMask = c0.gpioMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hu hv hx6 ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst x8; subst x9; subst hx6
  let c0' : BioCoreState :=
    ⟨0x0e5a#32, ⟨x1, c1Sp, x3, x4, x5, BitVec.ofNat 32 nU, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hP := coreIoExec_of_slBlock4 1 5 0x0e5a c1sSgCallFOps c0' im0 []
    c1s_dec2.2.2.2.2.2.2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1sSgCallFOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      rw [show c1Sp = 0x0f50#32 from rfl]
      exact ⟨trivial, c1s_stack_ok 124 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1sSgCallFOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hP
  have h72 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := by decide
  have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h124 : (124 : Int64).toBitVec.setWidth 32 = 124#32 := by decide
  simp only [h72, h36, h124, BitVec.zero_add,
    show (0x0e5a#32 : BitVec 32) + 2#32 = 0x0e5c#32 by decide,
    show (0x0e5c#32 : BitVec 32) + 2#32 = 0x0e5e#32 by decide,
    show (0x0e5e#32 : BitVec 32) + 2#32 = 0x0e60#32 by decide,
    show (0x0e60#32 : BitVec 32) + 2#32 = 0x0e62#32 by decide,
    show (0x0e62#32 : BitVec 32) + 2#32 = 0x0e64#32 by decide] at hP
  let imA := im0.writeWord ((c1Sp + 124#32).extractLsb' 2 10) (BitVec.ofNat 32 nU)
  let cP : BioCoreState :=
    ⟨0x0e64#32, ⟨x1, c1Sp, x3, x4, x5, BitVec.ofNat 32 nU, x7, u, v,
      c1Sp + 72#32, c1Sp, c1Sp + 36#32, x13, x14, x15⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt 1 0x0e64 .x1 (-696) 2 0x0e66#32 0x0bac#32
    cP imA c1s_dec2.2.2.2.2.2.2.2 (by decide) (by decide) hP.2.1 rfl rfl rfl
  let cJ : BioCoreState := { setSReg cP .x1 0x0e66#32 with pc := 0x0bac#32 }
  have hag0A : imemAgreeOutside im0 imA 1011 1012 :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have h3920 : c1Sp.toNat = 3920 := rfl
  have h3956 : (c1Sp + 36#32).toNat = 3956 := by decide
  have h3992 : (c1Sp + 72#32).toNat = 3992 := by decide
  rcases sg_update_fg_c1_exec nU hn1 hn8 cJ imA hP.2.1 rfl rfl rfl rfl
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by right; dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by right; right; dsimp only [cJ, setSReg, BioRegs.set, cP]; omega) with
    ⟨c1, im1, heFg, hld1, hagA1, hrd1, hnt1, hnp1, hpc1, _, hsp1, hgm1, _⟩
  have hfA : readWords imA c1Sp (nU + 1) = fs := by
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag0A (by left; omega), hfM]
  have hgA : readWords imA (c1Sp + 36#32) (nU + 1) = gs := by
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag0A (by left; omega), hgM]
  dsimp only [cJ, setSReg, BioRegs.set, cP] at hagA1 hrd1 hpc1 hsp1 hgm1
  rw [hfA, hgA] at hrd1
  have hAll := (hP.1.trans hJ).trans heFg
  simp only [List.cons_append, List.nil_append] at hAll ⊢
  have h1011 : ((c1Sp + 124#32).extractLsb' 2 10).toNat = 1011 := by decide
  refine ⟨c1, im1, hAll, hld1, ?_, ?_, hrd1, hnt1, hnp1,
    by rw [hpc1]; decide, hsp1, hgm1⟩
  · intro idx h1011' hout
    rw [hagA1 idx (by omega), hag0A idx (by omega)]
  · rw [hagA1 _ (by omega)]
    exact drv_wr_eq _ _ _ _ rfl

private theorem c1_sg_callG_exec (nU : Nat) (hn1 : 1 ≤ nU) (hn8 : nU ≤ 8)
    (q rr : BitVec 32) (fs gs : List (BitVec 32))
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e66#32) (hsp : c0.regs.X2 = c1Sp)
    (hqM : im0.readWord ((c1Sp + 116#32).extractLsb' 2 10) = q)
    (hrrM : im0.readWord ((c1Sp + 120#32).extractLsb' 2 10) = rr)
    (hnuM : im0.readWord ((c1Sp + 124#32).extractLsb' 2 10) = BitVec.ofNat 32 nU)
    (hfM : readWords im0 c1Sp (nU + 1) = fs)
    (hgM : readWords im0 (c1Sp + 36#32) (nU + 1) = gs) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1
        ([(0x0e66#32, .pure), (0x0e68#32, .pure), (0x0e6a#32, .pure),
          (0x0e6c#32, .pure), (0x0e6e#32, .pure), (0x0e70#32, .pure), (0x0e72#32, .pure)] ++
         c1SgUpdateFgTr nU)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧ imemAgreeOutside im0 im1 989 (989 + (nU + 1)) ∧
      readWords im1 (c1Sp + 36#32) (nU + 1) = sgUpdateFg q rr fs gs ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0e74#32 ∧ c1.regs.X2 = c1Sp ∧ c1.gpioMask = c0.gpioMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr; subst pw; subst pc'; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0e66#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hP := coreIoExec_of_slBlock4 1 6 0x0e66 c1sSgCallGOps c0' im0 []
    c1s_dec3.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1sSgCallGOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      rw [show c1Sp = 0x0f50#32 from rfl]
      exact ⟨c1s_local_ok 116 (by decide) (by decide), c1s_local_ok 120 (by decide) (by decide),
        c1s_local_ok 124 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1sSgCallGOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hP
  have h116 : (116 : Int64).toBitVec.setWidth 32 = 116#32 := by decide
  have h120 : (120 : Int64).toBitVec.setWidth 32 = 120#32 := by decide
  have h124 : (124 : Int64).toBitVec.setWidth 32 = 124#32 := by decide
  have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  simp only [h116, h120, h124, h36, hqM, hrrM, hnuM, BitVec.zero_add,
    show (0x0e66#32 : BitVec 32) + 2#32 = 0x0e68#32 by decide,
    show (0x0e68#32 : BitVec 32) + 2#32 = 0x0e6a#32 by decide,
    show (0x0e6a#32 : BitVec 32) + 2#32 = 0x0e6c#32 by decide,
    show (0x0e6c#32 : BitVec 32) + 2#32 = 0x0e6e#32 by decide,
    show (0x0e6e#32 : BitVec 32) + 2#32 = 0x0e70#32 by decide,
    show (0x0e70#32 : BitVec 32) + 2#32 = 0x0e72#32 by decide] at hP
  let cP : BioCoreState :=
    ⟨0x0e72#32, ⟨x1, c1Sp, x3, x4, x5, BitVec.ofNat 32 nU, x7, q, rr,
      c1Sp + 36#32, c1Sp, c1Sp + 36#32, x13, x14, x15⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt 1 0x0e72 .x1 (-710) 2 0x0e74#32 0x0bac#32
    cP im0 c1s_dec3.2.1 (by decide) (by decide) hld rfl rfl rfl
  let cJ : BioCoreState := { setSReg cP .x1 0x0e74#32 with pc := 0x0bac#32 }
  have h3920 : c1Sp.toNat = 3920 := rfl
  have h3956 : (c1Sp + 36#32).toNat = 3956 := by decide
  rcases sg_update_fg_c1_exec nU hn1 hn8 cJ im0 hld rfl rfl rfl rfl
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (by dsimp only [cJ, setSReg, BioRegs.set, cP]; decide)
    (by right; dsimp only [cJ, setSReg, BioRegs.set, cP]; omega)
    (Or.inl rfl) with
    ⟨c1, im1, heFg, hld1, hag01, hrd1, hnt1, hnp1, hpc1, _, hsp1, hgm1, _⟩
  dsimp only [cJ, setSReg, BioRegs.set, cP] at hag01 hrd1 hpc1 hsp1 hgm1
  rw [hfM, hgM] at hrd1
  have hAll := (hP.1.trans hJ).trans heFg
  simp only [List.cons_append, List.nil_append] at hAll ⊢
  exact ⟨c1, im1, hAll, hld1, by simpa [h3956] using hag01, hrd1, hnt1, hnp1,
    by rw [hpc1]; decide, hsp1, hgm1⟩

private theorem c1_sg_round_exec (r : Nat) (hr : r < 19) (st : Sg4State)
    (_hfLen : st.f.length = c1SgLen r) (_hgLen : st.g.length = c1SgLen r)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e08#32) (hsp : c0.regs.X2 = c1Sp)
    (hgm : c0.gpioMask = BitVec.ofNat 32 (20 - r))
    (hfM : readWords im0 c1Sp (c1SgLen r) = st.f)
    (hgM : readWords im0 (c1Sp + 36#32) (c1SgLen r) = st.g)
    (hf0 : c0.regs.X11 = st.f.getD 0 0#32) (hf1 : c0.regs.X12 = st.f.getD 1 0#32)
    (hg0 : c0.regs.X5 = st.g.getD 0 0#32) (hg1 : c0.regs.X6 = st.g.getD 1 0#32) :
    let rd := sg4Step r st
    CoreIoExec 1 (c1SgRoundTr r rd)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 1 im ∧
        readWords im c1Sp (c1SgLen (r + 1)) = rd.next.f ∧
        readWords im (c1Sp + 36#32) (c1SgLen (r + 1)) = rd.next.g ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
        c.gpioMask = BitVec.ofNat 32 (19 - r) ∧
        (r < 18 →
          c.regs.X11 = rd.next.f.getD 0 0#32 ∧ c.regs.X12 = rd.next.f.getD 1 0#32 ∧
          c.regs.X5 = rd.next.g.getD 0 0#32 ∧ c.regs.X6 = rd.next.g.getD 1 0#32)) := by
  let rd := sg4Step r st
  have hnb := c1SgNu_bounds r hr
  let nU := sgNu r
  have hlen1 : c1SgLen (r + 1) = nU + 1 := rfl
  have h3920 : c1Sp.toNat = 3920 := rfl
  have h3956 : (c1Sp + 36#32).toNat = 3956 := by decide
  have h3992 : (c1Sp + 72#32).toNat = 3992 := by decide
  have h1009 : ((c1Sp + 116#32).extractLsb' 2 10).toNat = 1009 := by decide
  have h1010 : ((c1Sp + 120#32).extractLsb' 2 10).toNat = 1010 := by decide
  have h1011 : ((c1Sp + 124#32).extractLsb' 2 10).toNat = 1011 := by decide
  rcases c1_sg_limb0_exec r hr rd.u rd.v rd.q rd.rr (st.f.getD 0 0#32) (st.f.getD 1 0#32)
    (st.g.getD 0 0#32) (st.g.getD 1 0#32) c0 im0 hld hnt hnp hpc hsp hgm hf0 hf1 hg0 hg1 with
    ⟨c1, im1, heL0, hld1, hag01, hq1, hrr1, hnt1, hnp1, hpc1, hsp1, hgm1, hu1, hv1, hx61⟩
  have hf1M : readWords im1 c1Sp (nU + 1) = st.f.take (nU + 1) := by
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag01 (by left; omega),
      ← c1s_readWords_take im0 (c1SgLen r) (nU + 1) c1Sp hnb.2.2, hfM]
  have hg1M : readWords im1 (c1Sp + 36#32) (nU + 1) = st.g.take (nU + 1) := by
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag01 (by left; omega),
      ← c1s_readWords_take im0 (c1SgLen r) (nU + 1) (c1Sp + 36#32) hnb.2.2, hgM]
  rcases c1_sg_callF_exec nU (by omega) hnb.2.1 rd.u rd.v (st.f.take (nU + 1)) (st.g.take (nU + 1))
    c1 im1 hld1 hnt1 hnp1 hpc1 hsp1 hu1 hv1 hx61 hf1M hg1M with
    ⟨c2, im2, heF, hld2, hag12, hnu2, hfNew2, hnt2, hnp2, hpc2, hsp2, hgm2⟩
  have hgm2' : c2.gpioMask = BitVec.ofNat 32 (19 - r) := hgm2.trans hgm1
  have hq2 : im2.readWord ((c1Sp + 116#32).extractLsb' 2 10) = rd.q := by
    rw [hag12 _ (by omega) (by right; omega), hq1]
  have hrr2 : im2.readWord ((c1Sp + 120#32).extractLsb' 2 10) = rd.rr := by
    rw [hag12 _ (by omega) (by right; omega), hrr1]
  have hf2M : readWords im2 c1Sp (nU + 1) = st.f.take (nU + 1) := by
    have hag : imemAgreeOutside im1 im2 998 1012 := fun idx hidx =>
      hag12 idx (by omega) (by omega)
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag (by left; omega), hf1M]
  have hg2M : readWords im2 (c1Sp + 36#32) (nU + 1) = st.g.take (nU + 1) := by
    have hag : imemAgreeOutside im1 im2 998 1012 := fun idx hidx =>
      hag12 idx (by omega) (by omega)
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag (by left; omega), hg1M]
  rcases c1_sg_callG_exec nU (by omega) hnb.2.1 rd.q rd.rr (st.f.take (nU + 1)) (st.g.take (nU + 1))
    c2 im2 hld2 hnt2 hnp2 hpc2 hsp2 hq2 hrr2 hnu2 hf2M hg2M with
    ⟨c3, im3, heG, hld3, hag23, hgNew3, hnt3, hnp3, hpc3, hsp3, hgm3⟩
  have hgm3' : c3.gpioMask = BitVec.ofNat 32 (19 - r) := hgm3.trans hgm2'
  have hnu3 : im3.readWord ((c1Sp + 124#32).extractLsb' 2 10) = BitVec.ofNat 32 nU := by
    rw [hag23 _ (by right; omega), hnu2]
  have hfnEq : sgUpdateFg rd.u rd.v (st.f.take (nU + 1)) (st.g.take (nU + 1)) = rd.next.f := rfl
  have hgnEq : sgUpdateFg rd.q rd.rr (st.f.take (nU + 1)) (st.g.take (nU + 1)) = rd.next.g := rfl
  have hfl0Eq : sgLimb0 rd.u rd.v (st.f.getD 0 0#32) (st.f.getD 1 0#32)
      (st.g.getD 0 0#32) (st.g.getD 1 0#32) = rd.fNew0 := rfl
  have hfNew3 : readWords im3 (c1Sp + 72#32) (nU + 1) = rd.next.f := by
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag23 (by right; omega), hfNew2, hfnEq]
  have hCH := coreIoExec_of_slBlock4 1 4 0x0e74 c1sSgCopyHeadOps c3 im3 []
    c1s_dec3.2.2.1 hld3 hnt3 hnp3 hpc3 (by
      dsimp only [SLBlock4Pre, c1sSgCopyHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp3, show c1Sp = 0x0f50#32 from rfl]
      exact ⟨c1s_local_ok 124 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  let cCH := (evalSLBlock4 c1sSgCopyHeadOps c3 im3 []).1
  have hCH' : CoreIoExec 1 [(0x0e74#32, .pure), (0x0e76#32, .pure), (0x0e78#32, .pure),
      (0x0e7a#32, .pure)] (fun c im => c = c3 ∧ im = im3) (fun c im => c = cCH ∧ im = im3) := hCH.1
  rcases c1_copyN_loop_exec (nU + 1) (by omega) 0 (by omega) (by decide) cCH im3
    hCH.2.1 hCH.2.2.2.1 hCH.2.2.2.2
    (by dsimp only [cCH, evalSLBlock4, c1sSgCopyHeadOps, execMini4]; rw [hpc3]
        simp only [show 0 < nU + 1 by omega, ↓reduceIte]; decide)
    (by dsimp only [cCH, evalSLBlock4, c1sSgCopyHeadOps, execMini4, setSReg,
      BioRegs.set]; exact hsp3)
    (by dsimp only [cCH, evalSLBlock4, c1sSgCopyHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp3, BitVec.zero_add, show BitVec.ofNat 32 0 = 0#32 from rfl,
      BitVec.add_zero])
    (by dsimp only [cCH, evalSLBlock4, c1sSgCopyHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]
        rw [hsp3, show (124 : Int64).toBitVec.setWidth 32 = 124#32 from rfl, hnu3]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have h1n : ((1 : Int64).toBitVec.setWidth 32).toNat = 1 := by decide
        rw [h1n]; omega) with
    ⟨c4, im4, heCp, hld4, hag34, hf4, hnt4, hnp4, hpc4, hsp4, hgm4⟩
  have hgm4' : c4.gpioMask = BitVec.ofNat 32 (19 - r) := by
    rw [hgm4]; dsimp only [cCH, evalSLBlock4, c1sSgCopyHeadOps, execMini4, setSReg, BioRegs.set]
    exact hgm3'
  have hf4' : readWords im4 c1Sp (nU + 1) = rd.next.f := by
    simpa [BitVec.add_zero] using hf4.trans (by simpa using hfNew3)
  have hg4' : readWords im4 (c1Sp + 36#32) (nU + 1) = rd.next.g := by
    rw [drv_readWords_eq_of_agree (by omega) (by decide) hag34 (by right; omega), hgNew3, hgnEq]
  have hW7 := coreIoExec_of_slBlock4 1 2 0x0e88 c1sSgWait7Ops c4 im4 []
    c1s_dec3.2.2.2.1 hld4 hnt4 hnp4 hpc4
    (by dsimp [SLBlock4Pre, c1sSgWait7Ops, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cW7 := (evalSLBlock4 c1sSgWait7Ops c4 im4 []).1
  have hW7' : CoreIoExec 1 [(0x0e88#32, .pure), (0x0e8c#32, .pure)]
      (fun c im => c = c4 ∧ im = im4) (fun c im => c = cW7 ∧ im = im4) := hW7.1
  have hcW7_em : cW7.eventMask = 128#32 := by
    dsimp only [cW7, evalSLBlock4, c1sSgWait7Ops, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]; decide
  have hEW7 := coreIoExec_evWait4 1 0x0e8e .x14 2 0x0e90#32 cW7 im4 c1s_dec3.2.2.2.2.1 (by decide)
    (by rw [hcW7_em]; decide) hW7.2.1 hW7.2.2.2.1 hW7.2.2.2.2
    (by dsimp only [cW7, evalSLBlock4, c1sSgWait7Ops, execMini4]; rw [hpc4]; decide)
  rw [hcW7_em] at hEW7
  have hEW7' : CoreIoExec 1 [(0x0e8e#32, .evWait 128#32)]
      (fun c im => c = cW7 ∧ im = im4)
      (fun c im => ∃ v, c = { setSReg cW7 .x14 v with pc := 0x0e90#32 } ∧ im = im4) :=
    hEW7.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterWait : ∀ evVal : BitVec 32,
      let cA : BioCoreState := { setSReg cW7 .x14 evVal with pc := 0x0e90#32 }
      CoreIoExec 1
        ([(0x0e90#32, .evClr 128#24), (0x0e92#32, .pure),
          (0x0e94#32, .pure), (0x0e98#32, .pure)] ++
         (if r < 18 then
            [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (rd.next.f.getD 0 0#32)),
             (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (rd.next.f.getD 1 0#32)),
             (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (rd.next.g.getD 0 0#32)),
             (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (rd.next.g.getD 1 0#32)),
             (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24),
             (0x0eb2#32, .pure)]
          else []))
        (fun c im => c = cA ∧ im = im4)
        (fun c im =>
          coreImemLoaded 1 im ∧
          readWords im c1Sp (c1SgLen (r + 1)) = rd.next.f ∧
          readWords im (c1Sp + 36#32) (c1SgLen (r + 1)) = rd.next.g ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
          c.gpioMask = BitVec.ofNat 32 (19 - r) ∧
          (r < 18 →
            c.regs.X11 = rd.next.f.getD 0 0#32 ∧ c.regs.X12 = rd.next.f.getD 1 0#32 ∧
            c.regs.X5 = rd.next.g.getD 0 0#32 ∧ c.regs.X6 = rd.next.g.getD 1 0#32)) := by
    intro evVal
    have hcA_sp : ({ setSReg cW7 .x14 evVal with pc :=
      0x0e90#32 } : BioCoreState).regs.X2 = c1Sp := by
      dsimp only [cW7, evalSLBlock4, c1sSgWait7Ops, execMini4, setSReg, BioRegs.set]; exact hsp4
    have hcA_gm : ({ setSReg cW7 .x14 evVal with pc := 0x0e90#32 } : BioCoreState).gpioMask =
        BitVec.ofNat 32 (19 - r) := by
      dsimp only [cW7, evalSLBlock4, c1sSgWait7Ops, execMini4, setSReg, BioRegs.set]; exact hgm4'
    have hcA_x13 : ({ setSReg cW7 .x14 evVal with pc :=
      0x0e90#32 } : BioCoreState).regs.X13 = 128#32 := by
      dsimp only [cW7, evalSLBlock4, c1sSgWait7Ops, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set]; decide
    have hcA_nt : ({ setSReg cW7 .x14 evVal with pc :=
      0x0e90#32 } : BioCoreState).trapped = false :=
      hW7.2.2.2.1
    have hcA_np : ({ setSReg cW7 .x14 evVal with pc :=
      0x0e90#32 } : BioCoreState).pendingWb = none :=
      hW7.2.2.2.2
    have hcA_pc : ({ setSReg cW7 .x14 evVal with pc := 0x0e90#32 } : BioCoreState).pc = 0x0e90#32 :=
      rfl
    generalize hcAEq : ({ setSReg cW7 .x14 evVal with pc :=
      0x0e90#32 } : BioCoreState) = cA0 at hcA_sp hcA_gm hcA_x13 hcA_nt hcA_np hcA_pc ⊢
    rcases cA0 with ⟨pcA, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
      gmA, emA, trA, pwA⟩
    dsimp only at hcA_sp hcA_gm hcA_x13 hcA_nt hcA_np hcA_pc ⊢
    subst trA; subst pwA; subst pcA; subst hcA_sp; subst hcA_gm; subst hcA_x13
    let cA' : BioCoreState :=
      ⟨0x0e90#32, ⟨a1, c1Sp, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, 128#32, a14, a15⟩,
       BitVec.ofNat 32 (19 - r), emA, false, none⟩
    have hCC := coreIoExec_of_slBlock4 1 3 0x0e90 c1sSgClrChkOps cA' im4 []
      c1s_dec3.2.2.2.2.2.1 hld4 rfl rfl rfl
      (by dsimp [SLBlock4Pre, c1sSgClrChkOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
    let cCC := (evalSLBlock4 c1sSgClrChkOps cA' im4 []).1
    have hCC' : CoreIoExec 1 [(0x0e90#32, .evClr 128#24), (0x0e92#32, .pure), (0x0e94#32, .pure)]
        (fun c im => c = cA' ∧ im = im4) (fun c im => c = cCC ∧ im = im4) := by
      have h1 := hCC.1
      have heq : (evalSLBlock4 c1sSgClrChkOps cA' im4 []).2.2.2 =
          [(0x0e90#32, .evClr 128#24), (0x0e92#32, .pure), (0x0e94#32, .pure)] := by
        dsimp only [evalSLBlock4, c1sSgClrChkOps, execMini4, getSReg, BioRegs.get, cA']; decide
      exact heq ▸ h1
    have hBr3 := coreIoExec_branch4_tgt 1 0x0e98 0 .x14 .x0 (-144) 2 0x0e08#32 0x0e9a#32
      cCC im4 c1s_dec3.2.2.2.2.2.2.1 (by decide) (by decide) hCC.2.1 hCC.2.2.2.1 hCC.2.2.2.2
      (by dsimp only [cCC, evalSLBlock4, c1sSgClrChkOps, execMini4, cA']; decide)
    have hx14CC : cCC.regs.X14 = BitVec.ofNat 32 (18 - r) := by
      dsimp only [cCC, evalSLBlock4, c1sSgClrChkOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA']
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [hm1]; omega
    by_cases h18 : r < 18
    · have hnz18 : (getSReg cCC .x14 == getSReg cCC .x0) = false := by
        change (cCC.regs.X14 == 0#32) = false
        rw [hx14CC]
        cases h : (BitVec.ofNat 32 (18 - r) == 0#32)
        · rfl
        · exfalso
          have heq := congrArg BitVec.toNat (beq_iff_eq.mp h)
          rw [BitVec.toNat_ofNat] at heq
          have : (0#32 : BitVec 32).toNat = 0 := rfl; omega
      let cS0 : BioCoreState := { cCC with pc := 0x0e9a#32 }
      have hBr3' : CoreIoExec 1 [(0x0e98#32, .pure)]
          (fun c im => c = cCC ∧ im = im4) (fun c im => c = cS0 ∧ im = im4) :=
        hBr3.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
          rw [hnz18] at hc; exact ⟨hc, hi⟩)
      have hcS0_sp : cS0.regs.X2 = c1Sp := by
        dsimp only [cS0, cCC, evalSLBlock4, c1sSgClrChkOps, execMini4, setSReg, BioRegs.set, cA']
      have hcS0_gm : cS0.gpioMask = BitVec.ofNat 32 (19 - r) := by
        dsimp only [cS0, cCC, evalSLBlock4, c1sSgClrChkOps, execMini4, setSReg, BioRegs.set, cA']
      have hSendTail : CoreIoExec 1
          [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (rd.next.f.getD 0 0#32)),
           (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (rd.next.f.getD 1 0#32)),
           (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (rd.next.g.getD 0 0#32)),
           (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (rd.next.g.getD 1 0#32)),
           (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24),
           (0x0eb2#32, .pure)]
          (fun c im => c = cS0 ∧ im = im4)
          (fun c im =>
            coreImemLoaded 1 im ∧
            readWords im c1Sp (c1SgLen (r + 1)) = rd.next.f ∧
            readWords im (c1Sp + 36#32) (c1SgLen (r + 1)) = rd.next.g ∧
            c.trapped = false ∧ c.pendingWb = none ∧
            c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
            c.gpioMask = BitVec.ofNat 32 (19 - r) ∧
            (r < 18 →
              c.regs.X11 = rd.next.f.getD 0 0#32 ∧ c.regs.X12 = rd.next.f.getD 1 0#32 ∧
              c.regs.X5 = rd.next.g.getD 0 0#32 ∧ c.regs.X6 = rd.next.g.getD 1 0#32)) := by
        have hfl0 : im4.readWord (c1Sp.extractLsb' 2 10) = rd.next.f.getD 0 0#32 := by
          have h := congrArg (fun l => l.getD 0 0#32) hf4'
          have hn : ∃ a, nU + 1 = a + 2 := ⟨nU - 1, by omega⟩
          rcases hn with ⟨a, ha⟩; rw [ha] at h
          simp only [readWords, List.getD, List.getElem?_cons_zero] at h; exact h
        have hfl1 : im4.readWord ((c1Sp + 4#32).extractLsb' 2 10) = rd.next.f.getD 1 0#32 := by
          have h := congrArg (fun l => l.getD 1 0#32) hf4'
          have hn : ∃ a, nU + 1 = a + 2 := ⟨nU - 1, by omega⟩
          rcases hn with ⟨a, ha⟩; rw [ha] at h
          simp only [readWords, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
          exact h
        have hgl0 : im4.readWord ((c1Sp + 36#32).extractLsb' 2 10) = rd.next.g.getD 0 0#32 := by
          have h := congrArg (fun l => l.getD 0 0#32) hg4'
          have hn : ∃ a, nU + 1 = a + 2 := ⟨nU - 1, by omega⟩
          rcases hn with ⟨a, ha⟩; rw [ha] at h
          simp only [readWords, List.getD, List.getElem?_cons_zero] at h; exact h
        have hgl1 : im4.readWord ((c1Sp + 40#32).extractLsb' 2 10) = rd.next.g.getD 1 0#32 := by
          have h := congrArg (fun l => l.getD 1 0#32) hg4'
          have hn : ∃ a, nU + 1 = a + 2 := ⟨nU - 1, by omega⟩
          rcases hn with ⟨a, ha⟩; rw [ha] at h
          simp only [readWords, BitVec.add_assoc, List.getD, List.getElem?_cons_succ,
            List.getElem?_cons_zero] at h
          simpa [show (36#32 : BitVec 32) + 4#32 = 40#32 by decide] using h
        have hntS : cS0.trapped = false := hCC.2.2.2.1
        have hnpS : cS0.pendingWb = none := hCC.2.2.2.2
        have hpcS : cS0.pc = 0x0e9a#32 := rfl
        generalize hcsEq : cS0 = cS at hcS0_sp hcS0_gm hntS hnpS hpcS ⊢
        rcases cS with ⟨pcS, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩,
          gmS, emS, trS, pwS⟩
        dsimp only at hcS0_sp hcS0_gm hntS hnpS hpcS ⊢
        subst trS; subst pwS; subst pcS; subst hcS0_sp; subst hcS0_gm
        let cS' : BioCoreState :=
          ⟨0x0e9a#32, ⟨s1, c1Sp, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩,
           BitVec.ofNat 32 (19 - r), emS, false, none⟩
        have hSN := coreIoExec_of_slBlock4 1 11 0x0e9a c1sSgSendNextOps cS' im4 []
          c1s_dec3.2.2.2.2.2.2.2.1 hCC.2.1 rfl rfl rfl (by
            dsimp only [SLBlock4Pre, c1sSgSendNextOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, cS']
            rw [show c1Sp = 0x0f50#32 from rfl]
            refine ⟨c1s_local_ok 0 (by decide) (by decide), trivial,
              c1s_local_ok 4 (by decide) (by decide), trivial,
              c1s_local_ok 36 (by decide) (by decide), trivial,
              c1s_local_ok 40 (by decide) (by decide), trivial, trivial, trivial, trivial, trivial⟩)
        let cSN := (evalSLBlock4 c1sSgSendNextOps cS' im4 []).1
        have hSN' : CoreIoExec 1
            [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (rd.next.f.getD 0 0#32)),
             (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (rd.next.f.getD 1 0#32)),
             (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (rd.next.g.getD 0 0#32)),
             (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (rd.next.g.getD 1 0#32)),
             (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24)]
            (fun c im => c = cS' ∧ im = im4) (fun c im => c = cSN ∧ im = im4) := by
          have h1 := hSN.1
          have heq : (evalSLBlock4 c1sSgSendNextOps cS' im4 []).2.2.2 =
              [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (rd.next.f.getD 0 0#32)),
               (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (rd.next.f.getD 1 0#32)),
               (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (rd.next.g.getD 0 0#32)),
               (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (rd.next.g.getD 1 0#32)),
               (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24)] := by
            dsimp only [evalSLBlock4, c1sSgSendNextOps, execMini4, evalImmOp4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, cS']
            rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
              show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
              show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
              show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
              hfl0, hfl1, hgl0, hgl1]
            rfl
          exact heq ▸ h1
        have hJ := coreIoExec_jal4_tgt 1 0x0eb2 .x0 (-170) 2 0x0eb4#32 0x0e08#32
          cSN im4 c1s_dec3.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hSN.2.1 hSN.2.2.2.1 hSN.2.2.2.2
          (by dsimp only [cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, cS']; decide)
        refine (hSN'.trans hJ).conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => ?_
        subst hc; subst hi
        refine ⟨hSN.2.1, hf4', hg4', hSN.2.2.2.1, hSN.2.2.2.2, rfl,
          by dsimp only [setSReg, cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, BioRegs.set, cS'],
          by dsimp only [setSReg, cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, BioRegs.set, cS'],
          fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · dsimp only [setSReg, cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, getSReg, BioRegs.get,
            BioRegs.set, cS']
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hfl0]
        · dsimp only [setSReg, cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, getSReg, BioRegs.get,
            BioRegs.set, cS']
          rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hfl1]
        · dsimp only [setSReg, cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, getSReg, BioRegs.get,
            BioRegs.set, cS']
          rw [show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl, hgl0]
        · dsimp only [setSReg, cSN, evalSLBlock4, c1sSgSendNextOps, execMini4, getSReg, BioRegs.get,
            BioRegs.set, cS']
          rw [show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl, hgl1]
      have hAll := (hCC'.trans hBr3').trans hSendTail
      simpa only [h18, ↓reduceIte, List.cons_append, List.nil_append] using hAll
    · have hz18 : (getSReg cCC .x14 == getSReg cCC .x0) = true := by
        change (cCC.regs.X14 == 0#32) = true
        rw [hx14CC, show 18 - r = 0 by omega]; decide
      let cDone : BioCoreState := { cCC with pc := 0x0e08#32 }
      have hBr3' : CoreIoExec 1 [(0x0e98#32, .pure)]
          (fun c im => c = cCC ∧ im = im4) (fun c im => c = cDone ∧ im = im4) :=
        hBr3.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
          rw [hz18] at hc; exact ⟨hc, hi⟩)
      have hAll := hCC'.trans hBr3'
      simp only [h18, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append] at hAll ⊢
      refine hAll.conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => ?_
      subst hc; subst hi
      exact ⟨hCC.2.1, hf4', hg4', hCC.2.2.2.1, hCC.2.2.2.2, rfl,
        by dsimp only [cDone, cCC, evalSLBlock4, c1sSgClrChkOps, execMini4, setSReg, BioRegs.set,
          cA'],
        by dsimp only [cDone, cCC, evalSLBlock4, c1sSgClrChkOps, execMini4, setSReg, BioRegs.set,
          cA'],
        fun h => False.elim h⟩
  have hTail := coreIoExec_exists_left hAfterWait
  have hAll :=
    ((((((heL0.trans heF).trans heG).trans hCH').trans heCp).trans hW7').trans hEW7').trans hTail
  rw [hfl0Eq] at hAll
  simpa only [c1SgRoundTr, List.append_assoc, List.cons_append, List.nil_append] using hAll

private theorem sg4Run_fg_lens (z2fr : List (BitVec 32)) (hz : z2fr.length = 8) :
    ∀ n : Nat, n ≤ 19 →
      (sg4Run z2fr n).f.length = c1SgLen n ∧ (sg4Run z2fr n).g.length = c1SgLen n
  | 0, _ => by simp [sg4Run, sg4Init, p25519Limbs, c1SgLen, hz]
  | k + 1, hk => by
    have ⟨hfk, hgk⟩ := sg4Run_fg_lens z2fr hz k (by omega)
    have hnb := c1SgNu_bounds k (by omega)
    have htf : ((sg4Run z2fr k).f.take (sgNu k + 1)).length = sgNu k + 1 := by
      rw [List.length_take, hfk]; omega
    have htg : ((sg4Run z2fr k).g.take (sgNu k + 1)).length = sgNu k + 1 := by
      rw [List.length_take, hgk]; omega
    simp only [sg4Run, sg4Step]
    exact ⟨by rw [sgUpdateFg_len _ _ _ _ (htf.trans htg.symm) (by omega), htf]; rfl,
           by rw [sgUpdateFg_len _ _ _ _ (htf.trans htg.symm) (by omega), htf]; rfl⟩

private theorem c1_sg_loop_exec (z2fr : List (BitVec 32)) (hz : z2fr.length = 8) :
    ∀ (n : Nat), n ≤ 19 →
      CoreIoExec 1 (c1SgLoopTr z2fr n)
        (fun c im =>
          let st0 := sg4Init z2fr
          coreImemLoaded 1 im ∧
          readWords im c1Sp 9 = st0.f ∧
          readWords im (c1Sp + 36#32) 9 = st0.g ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧ c.gpioMask = 20#32 ∧
          c.regs.X11 = st0.f.getD 0 0#32 ∧ c.regs.X12 = st0.f.getD 1 0#32 ∧
          c.regs.X5 = st0.g.getD 0 0#32 ∧ c.regs.X6 = st0.g.getD 1 0#32)
        (fun c im =>
          let st := sg4Run z2fr n
          coreImemLoaded 1 im ∧
          readWords im c1Sp (c1SgLen n) = st.f ∧
          readWords im (c1Sp + 36#32) (c1SgLen n) = st.g ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
          c.gpioMask = BitVec.ofNat 32 (20 - n) ∧
          (n < 19 →
            c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.f.getD 1 0#32 ∧
            c.regs.X5 = st.g.getD 0 0#32 ∧ c.regs.X6 = st.g.getD 1 0#32)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine CoreIoExec.nil fun c im h => ?_
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ => ⟨h9, h10, h11, h12⟩⟩
  | succ k ih =>
    intro hk
    have hPrev := ih (by omega)
    have ⟨hfk, hgk⟩ := sg4Run_fg_lens z2fr hz k (by omega)
    have hStep := coreIoExec_of_forall (P := fun c im =>
        let st := sg4Run z2fr k
        coreImemLoaded 1 im ∧
        readWords im c1Sp (c1SgLen k) = st.f ∧
        readWords im (c1Sp + 36#32) (c1SgLen k) = st.g ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
        c.gpioMask = BitVec.ofNat 32 (20 - k) ∧
        (k < 19 →
          c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.f.getD 1 0#32 ∧
          c.regs.X5 = st.g.getD 0 0#32 ∧ c.regs.X6 = st.g.getD 1 0#32))
      fun c0 im0 ⟨hld, hfM, hgM, hnt, hnp, hpc, hsp, hgm, hregs⟩ =>
        let ⟨hf0, hf1, hg0, hg1⟩ := hregs (by omega)
        (c1_sg_round_exec k (by omega) (sg4Run z2fr k) hfk hgk c0 im0
          hld hnt hnp hpc hsp hgm hfM hgM hf0 hf1 hg0 hg1).conseq
          (Q' := fun c im =>
            let st := sg4Run z2fr (k + 1)
            coreImemLoaded 1 im ∧
            readWords im c1Sp (c1SgLen (k + 1)) = st.f ∧
            readWords im (c1Sp + 36#32) (c1SgLen (k + 1)) = st.g ∧
            c.trapped = false ∧ c.pendingWb = none ∧
            c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
            c.gpioMask = BitVec.ofNat 32 (20 - (k + 1)) ∧
            (k + 1 < 19 →
              c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.f.getD 1 0#32 ∧
              c.regs.X5 = st.g.getD 0 0#32 ∧ c.regs.X6 = st.g.getD 1 0#32))
          (fun _ _ h => h)
          (fun c im ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
            ⟨h1, h2, h3, h4, h5, h6, h7, by simpa [show 20 - (k + 1) = 19 - k by omega] using h8,
             fun h => h9 (by omega)⟩)
    exact hPrev.trans hStep

/-! ## 4. Final SafeGCD Round (`r = 19`) + Park (`0x0e08 -> 0x0ec0`) & Full Core 1 Theorem -/

private theorem c1_sg_last_exec_aux (st : Sg4State) (hf3 : st.f.length = 3) (hg3 : st.g.length = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e08#32) (hsp : c0.regs.X2 = c1Sp) (hgm : c0.gpioMask = 1#32)
    (hfM : readWords im0 c1Sp 3 = st.f) (hgM : readWords im0 (c1Sp + 36#32) 3 = st.g) :
    let (_, u, v, _, _) := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
    let fFinal := sgUpdateFg u v (st.f.take 3) (st.g.take 3)
    CoreIoExec 1
      ([(0x0e08#32, .fifoPop 1 u), (0x0e0a#32, .fifoPop 1 v),
        (0x0e0c#32, .pure), (0x0e10#32, .pure),
        (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure),
        (0x0eba#32, .pure), (0x0ebc#32, .pure)] ++
       c1SgUpdateFgTr 2 ++
       [(0x0ebe#32, .fifoPush 0 (fFinal.getD 2 0#32))])
      (fun c im => c = c0 ∧ im = im0) (fun c im => CoreEndState 1 c im ∧ c.pc = 0x0ec0#32) := by
  rcases hds : divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) with
    ⟨m', u, v, q, rr⟩
  dsimp only
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hgm ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst hgm
  let c0' : BioCoreState :=
    ⟨0x0e08#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     1#32, em, false, none⟩
  have hH := coreIoExec_of_slBlock4 1 3 0x0e08 c1sSgHeadOps c0' im0 [u, v]
    c1s_dec2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1sSgHeadOps, Mini4Pre, execMini4]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1sSgHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hH
  simp only [List.headD_cons,
    show (1#32 : BitVec 32) + (-1 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (0x0e08#32 : BitVec 32) + 2#32 = 0x0e0a#32 by decide,
    show (0x0e0a#32 : BitVec 32) + 2#32 = 0x0e0c#32 by decide,
    show (0x0e0c#32 : BitVec 32) + 4#32 = 0x0e10#32 by decide] at hH
  let cH : BioCoreState :=
    ⟨0x0e10#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
     0#32, em, false, none⟩
  have hBr := coreIoExec_branch4_tgt 1 0x0e10 0 .x26 .x0 164 4 0x0eb4#32 0x0e14#32
    cH im0 c1s_dec2.2.1 (by decide) (by decide) hld rfl rfl rfl
  let cL0 : BioCoreState := { cH with pc := 0x0eb4#32 }
  have hBr' : CoreIoExec 1 [(0x0e10#32, .pure)]
      (fun c im => c = cH ∧ im = im0) (fun c im => c = cL0 ∧ im = im0) :=
    hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by
      dsimp only [getSReg, BioRegs.get, cH] at hc; simpa using ⟨hc, hi⟩)
  have hLC := coreIoExec_of_slBlock4 1 4 0x0eb4 c1sSgLastCallOps cL0 im0 []
    c1s_dec3.2.2.2.2.2.2.2.2.2.1 hld rfl rfl rfl
    (by dsimp [SLBlock4Pre, c1sSgLastCallOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial,
      trivial⟩)
  dsimp only [evalSLBlock4, c1sSgLastCallOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cL0, cH] at hLC
  simp only [BitVec.zero_add,
    show (72 : Int64).toBitVec.setWidth 32 = 72#32 by decide,
    show (36 : Int64).toBitVec.setWidth 32 = 36#32 by decide,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 by decide,
    show (0x0eb4#32 : BitVec 32) + 2#32 = 0x0eb6#32 by decide,
    show (0x0eb6#32 : BitVec 32) + 2#32 = 0x0eb8#32 by decide,
    show (0x0eb8#32 : BitVec 32) + 2#32 = 0x0eba#32 by decide,
    show (0x0eba#32 : BitVec 32) + 2#32 = 0x0ebc#32 by decide] at hLC
  let cLC : BioCoreState :=
    ⟨0x0ebc#32, ⟨x1, c1Sp, x3, x4, x5, 2#32, x7, u, v,
      c1Sp + 72#32, c1Sp, c1Sp + 36#32, x13, x14, x15⟩, 0#32, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt 1 0x0ebc .x1 (-784) 2 0x0ebe#32 0x0bac#32
    cLC im0 c1s_dec3.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld rfl rfl rfl
  let cJ : BioCoreState := { setSReg cLC .x1 0x0ebe#32 with pc := 0x0bac#32 }
  rcases sg_update_fg_c1_exec 2 (by decide) (by decide) cJ im0 hld rfl rfl rfl rfl
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide)
    (by dsimp only [cJ, setSReg, BioRegs.set, cLC]; decide) with
    ⟨c1, im1, heFg, hld1, _, _, hnt1, hnp1, hpc1, _, _, _, hx15⟩
  dsimp only [cJ, setSReg, BioRegs.set, cLC] at hpc1 hx15
  have hpc1' : c1.pc = 0x0ebe#32 := by rw [hpc1]; decide
  have hx15' : c1.regs.X15 = (sgUpdateFg u v (st.f.take 3) (st.g.take 3)).getD 2 0#32 := by
    rw [hx15, hfM, hgM, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have hPS := coreIoExec_of_slBlock4 1 1 0x0ebe c1sSgPushSignOps c1 im1 []
    c1s_dec3.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt1 hnp1 hpc1'
    (by dsimp [SLBlock4Pre, c1sSgPushSignOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cEnd := (evalSLBlock4 c1sSgPushSignOps c1 im1 []).1
  have hPS' : CoreIoExec 1
      [(0x0ebe#32, .fifoPush 0 ((sgUpdateFg u v (st.f.take 3) (st.g.take 3)).getD 2 0#32))]
      (fun c im => c = c1 ∧ im = im1) (fun c im => c = cEnd ∧ im = im1) := by
    have h1 := hPS.1
    have heq : (evalSLBlock4 c1sSgPushSignOps c1 im1 []).2.2.2 =
        [(0x0ebe#32, .fifoPush 0 ((sgUpdateFg u v (st.f.take 3) (st.g.take 3)).getD 2 0#32))] := by
      dsimp only [evalSLBlock4, c1sSgPushSignOps, execMini4, getSReg, BioRegs.get]
      rw [hx15']
    exact heq ▸ h1
  have hEndPc : cEnd.pc = 0x0ec0#32 := by
    dsimp only [cEnd, evalSLBlock4, c1sSgPushSignOps, execMini4]; rw [hpc1']; decide
  have hEnd : CoreEndState 1 cEnd im1 :=
    coreEndState_selfLoop 1 (by decide) 0x0ec0 2 cEnd im1 c1s_dec3.2.2.2.2.2.2.2.2.2.2.2.2
      hPS.2.1 hPS.2.2.2.1 hPS.2.2.2.2 hEndPc
  have hAll := ((((hH.1.trans hBr').trans hLC.1).trans hJ).trans heFg).trans hPS'
  simp only [List.cons_append, List.nil_append] at hAll ⊢
  exact hAll.conseq (fun _ _ h => h) (fun _ _ ⟨hc, hi⟩ =>
    by subst hc; subst hi; exact ⟨hEnd, hEndPc⟩)

private theorem c1_sg_last_exec (z2fr : List (BitVec 32)) (hz : z2fr.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e08#32) (hsp : c0.regs.X2 = c1Sp) (hgm : c0.gpioMask = 1#32)
    (hfM : readWords im0 c1Sp 3 = (sg4Run z2fr 19).f)
    (hgM : readWords im0 (c1Sp + 36#32) 3 = (sg4Run z2fr 19).g) :
    CoreIoExec 1 (c1SgLastTr z2fr)
      (fun c im => c = c0 ∧ im = im0) (fun c im => CoreEndState 1 c im ∧ c.pc = 0x0ec0#32) := by
  have ⟨hf3, hg3⟩ := sg4Run_fg_lens z2fr hz 19 (Nat.le_refl 19)
  exact c1_sg_last_exec_aux (sg4Run z2fr 19) hf3 hg3 c0 im0 hld hnt hnp hpc hsp hgm hfM hgM

public section

/-- **Full-program Core 1 `CoreIoExec 1` theorem (Zero-Kraken-TCB).** -/
theorem core1_full_exec (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0#32) :
    CoreIoExec 1 (c1FullTr k u)
      (fun c im => c = c0 ∧ im = im0) (fun c im => CoreEndState 1 c im ∧ c.pc = 0x0ec0#32) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  let st255 := ladder4After255 k' u'
  let z2f := ladder4FinalZ2 k' u'
  let z2fr := feFreeze8 z2f
  have hz2f : z2f.length = 8 := by
    dsimp only [z2f, ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1]
  have hz2fr : z2fr.length = 8 := (feFreeze8_exact hz2f).1
  have h1 := c1_init_exec k' hk' c0 im0 hload hnt hnp hpc
  have h2 := (c1_ladder_loop_exec k' u' hk' hu' 255 (Nat.le_refl 255) (ladder4Init u')
    rfl rfl hu' rfl).conseq
    (P' := fun c im =>
      coreImemLoaded 1 im ∧ readWords im c1Sp 8 = List.replicate 8 0#32 ∧
      readWords im (c1Sp + 128#32) 8 = k' ∧
      im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = 30#32 ∧
      im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
      im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = 7#32 ∧
      im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' 254 ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = 0x0c84#32 ∧ c.regs.X2 = c1Sp ∧ c.regs.X6 = 8#32 ∧
      c.gpioMask = scalarBitMask k' 254)
    (fun c im ⟨hld, hz, hkM, hbi, hsw, hwi, hkw, hnt', hnp', hpc', hsp', hx6, hgm⟩ =>
      ⟨hld, hz, hkM, fun _ => ⟨hbi, hsw, hwi, hkw, hx6, by simpa [ladder4Init] using hgm⟩,
       fun h => absurd h (by decide), hnt', hnp', hpc', hsp'⟩)
    (fun _ _ h => h)
  have h3 := coreIoExec_of_forall (P := fun c im =>
      coreImemLoaded 1 im ∧ readWords im c1Sp 8 = st255.z2 ∧
      im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = st255.swap ∧
      c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0d98#32 ∧ c.regs.X2 = c1Sp)
    fun c1 im1 ⟨hld1, hz21, hsw1, hnt1, hnp1, hpc1, hsp1⟩ =>
      c1_fin_sg_init_exec st255.z2 st255.z3 z2fr hl255.2.1 hl255.2.2.2 hz2fr st255.swap
        c1 im1 hld1 hnt1 hnp1 hpc1 hsp1 hz21 hsw1
  have h4 := c1_sg_loop_exec z2fr hz2fr 19 (Nat.le_refl 19)
  have h5 := coreIoExec_of_forall (P := fun c im =>
      let st := sg4Run z2fr 19
      coreImemLoaded 1 im ∧
      readWords im c1Sp (c1SgLen 19) = st.f ∧
      readWords im (c1Sp + 36#32) (c1SgLen 19) = st.g ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = 0x0e08#32 ∧ c.regs.X2 = c1Sp ∧
      c.gpioMask = BitVec.ofNat 32 (20 - 19) ∧
      (19 < 19 →
        c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.f.getD 1 0#32 ∧
        c.regs.X5 = st.g.getD 0 0#32 ∧ c.regs.X6 = st.g.getD 1 0#32))
    fun c2 im2 ⟨hld2, hf2, hg2, hnt2, hnp2, hpc2, hsp2, hgm2, _⟩ =>
      c1_sg_last_exec z2fr hz2fr c2 im2 hld2 hnt2 hnp2 hpc2 hsp2 hgm2 hf2 hg2
  exact (((h1.trans h2).trans h3).trans h4).trans h5

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
