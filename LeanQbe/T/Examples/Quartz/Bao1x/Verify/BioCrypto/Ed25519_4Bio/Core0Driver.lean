/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core0Ct
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 0 Full-Program Driver (`Ed25519_4Bio.Core0Driver`)

Zero-Kraken-TCB instruction-by-instruction IO-traced execution (`CoreIoExec 0`) of
`ed25519_4core_c0.S` from reset (`pc = 0x0000`) through intentional BIO halt (`pc = 0x0762`),
re-exporting all communication-trace, PicoRV32 RTL-cycle balance (`26 + 455 = 481` cyc),
outside-`c0_addsub_ct` PC-uniformity, and data-memory-address CT theorems from `Core0Ct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_append imemAgreeOutside readWords_eq_of_agreeOutside
   getSReg setSReg)

/-! ## 5. Private Decode Certificates & Driver Phase Lemmas -/

private noncomputable def c0MainInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x698, .imm .addi .x2 .x2 (-80), 2), (0x69a, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c0J21SubPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6aa, .bin .add .x11 .x0 .x12, 2), (0x6ac, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c0J21Ev0Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6b2, .imm .addi .x10 .x0 1, 2), (0x6b4, .evSet .x10, 2),
   (0x6b6, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c0J21TwoOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6ba, .imm .addi .x13 .x0 2, 2), (0x6bc, .sw .x13 .x2 0, 2)]

private noncomputable def c0LoopInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6c2, .imm .addi .x10 .x0 21, 2), (0x6c4, .sw .x10 .x2 64, 2)]

private noncomputable def c0LoopDecOps : List (Nat × MiniOp4 × Nat) :=
  [(0x714, .lw .x10 .x2 64, 2), (0x716, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def c0SgIterInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x726, .imm .addi .x13 .x0 20, 2), (0x728, .sw .x13 .x2 96, 2)]

private noncomputable def c0SgStepPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x72a, .imm .addi .x10 .x0 16, 2), (0x72c, .evSet .x10, 2),
   (0x72e, .fifoPop .x8 0, 2), (0x730, .fifoPop .x9 0, 2),
   (0x732, .bin .add .x10 .x0 .x2, 2), (0x734, .bin .add .x11 .x0 .x2, 2),
   (0x736, .imm .addi .x12 .x2 64, 2)]

private noncomputable def c0SgDecOps : List (Nat × MiniOp4 × Nat) :=
  [(0x73a, .lw .x13 .x2 96, 2), (0x73c, .imm .addi .x13 .x13 (-1), 2)]

private noncomputable def c0SgPushBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x744, .lw .x14 .x10 0, 2), (0x746, .fifoPush 1 .x14, 2),
   (0x748, .imm .addi .x10 .x10 4, 2), (0x74a, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0Phase5PrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x756, .imm .addi .x2 .x2 32, 2), (0x758, .imm .addi .x10 .x2 32, 2)]

private theorem c0Pre_dec :
    decodeSLBlock4 0 0x0 1 = some [(0x0, .imm .lui .x2 .x0 1, 4)] ∧
    checkJal4At 0 0x4 .x0 1684 2 = true ∧
    decodeSLBlock4 0 0x698 2 = some c0MainInitOps ∧
    checkJal4At 0 0x69c .x1 (-140) 2 = true ∧
    checkJal4At 0 0x69e .x1 (-126) 2 = true ∧
    decodeSLBlock4 0 0x6a0 1 = some [(0x6a0, .imm .addi .x10 .x0 64, 4)] ∧
    checkJal4At 0 0x6a4 .x1 (-96) 2 = true ∧
    decodeSLBlock4 0 0x6a6 1 = some [(0x6a6, .fifoPop .x14 0, 2)] ∧
    checkJal4At 0 0x6a8 .x1 (-112) 2 = true ∧
    decodeSLBlock4 0 0x6aa 2 = some c0J21SubPrepOps ∧
    checkJal4At 0 0x6ae .x1 (-1690) 2 = true ∧
    checkJal4At 0 0x6b0 .x1 (-144) 2 = true ∧
    decodeSLBlock4 0 0x6b2 3 = some c0J21Ev0Ops ∧
    checkJal4At 0 0x6b8 .x1 (-1714) 2 = true ∧
    decodeSLBlock4 0 0x6ba 2 = some c0J21TwoOps ∧
    checkJal4At 0 0x6be .x1 (-144) 2 = true ∧
    checkJal4At 0 0x6c0 .x1 (-106) 2 = true ∧
    decodeSLBlock4 0 0x6c2 2 = some c0LoopInitOps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0Loop_dec :
    checkJal4At 0 0x710 .x1 (-186) 2 = true ∧
    checkJal4At 0 0x712 .x1 (-188) 2 = true ∧
    decodeSLBlock4 0 0x714 2 = some c0LoopDecOps ∧
    decodeSLBlock4 0 0x718 1 = some [(0x718, .sw .x10 .x2 64, 2)] ∧
    checkBranch4At 0 0x71a 1 .x10 .x0 (-84) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem c0Sg_dec :
    decodeSLBlock4 0 0x71c 1 = some [(0x71c, .imm .addi .x2 .x2 (-32), 2)] ∧
    decodeSLBlock4 0 0x71e 1 = some [(0x71e, .bin .add .x10 .x0 .x2, 2)] ∧
    checkJal4At 0 0x720 .x1 (-1818) 2 = true ∧
    decodeSLBlock4 0 0x722 1 = some [(0x722, .imm .addi .x10 .x2 64, 2)] ∧
    checkJal4At 0 0x724 .x1 (-276) 2 = true ∧
    decodeSLBlock4 0 0x726 2 = some c0SgIterInitOps ∧
    decodeSLBlock4 0 0x72a 7 = some c0SgStepPrepOps ∧
    checkJal4At 0 0x738 .x1 (-434) 2 = true ∧
    decodeSLBlock4 0 0x73a 2 = some c0SgDecOps ∧
    decodeSLBlock4 0 0x73e 1 = some [(0x73e, .sw .x13 .x2 96, 2)] ∧
    checkBranch4At 0 0x740 0 .x13 .x0 20 2 = true ∧
    decodeSLBlock4 0 0x742 1 = some [(0x742, .imm .addi .x11 .x0 8, 2)] ∧
    decodeSLBlock4 0 0x744 4 = some c0SgPushBodyOps ∧
    checkBranch4At 0 0x74c 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x74e 1 = some [(0x74e, .imm .addi .x10 .x2 64, 2)] ∧
    checkJal4At 0 0x750 .x1 (-320) 2 = true ∧
    checkJal4At 0 0x752 .x0 (-40) 2 = true ∧
    checkJal4At 0 0x754 .x1 (-308) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0P5_dec :
    decodeSLBlock4 0 0x756 2 = some c0Phase5PrepOps ∧
    checkJal4At 0 0x75a .x1 (-330) 2 = true ∧
    checkJal4At 0 0x75c .x1 (-302) 2 = true ∧
    checkJal4At 0 0x75e .x1 (-318) 2 = true ∧
    checkJal4At 0 0x760 .x1 (-286) 2 = true ∧
    checkHalt4At 0 0x762 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem coreIoExec_false {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {Q : BioCoreState → Imem → Prop} :
    CoreIoExec cid tr (fun _ _ => False) Q := by
  induction tr with
  | nil => exact .nil fun _ _ h => h.elim
  | cons hd rest ih => exact .step (fun _ _ _ h _ => h.elim) ih

private theorem coreIoExec_exists2_left {α β : Type} {cid : CoreId}
    {tr : List (BitVec 32 × BioIoOp)}
    {P : α → β → BioCoreState → Imem → Prop} {Q : BioCoreState → Imem → Prop}
    (h : ∀ a b, CoreIoExec cid tr (P a b) Q) :
    CoreIoExec cid tr (fun c im => ∃ a b, P a b c im) Q :=
  coreIoExec_exists_left fun a => coreIoExec_exists_left (h a)

private theorem coreIoExec_prop_left {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {PropA : Prop} {P Q : BioCoreState → Imem → Prop}
    (h : PropA → CoreIoExec cid tr P Q) :
    CoreIoExec cid tr (fun c im => PropA ∧ P c im) Q := by
  by_cases ha : PropA
  · exact (h ha).conseq (fun _ _ ⟨_, hp⟩ => hp) (fun _ _ hq => hq)
  · exact coreIoExec_false.conseq (fun _ _ ⟨h1, _⟩ => ha h1) (fun _ _ hq => hq)

private theorem coreIoExec_cast_tr {cid : CoreId} {t1 t2 : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop} (ht : t1 = t2) (h : CoreIoExec cid t1 P Q) :
    CoreIoExec cid t2 P Q :=
  ht ▸ h

/-- Predicate at `.Lc0_loop` entry (`pc = 0x6c6`, `sp = 0x0fb0`, `0(sp) = X`, `64(sp) = k`). -/
private def C0CombState (k : Nat) (X : List (BitVec 32)) (c : BioCoreState) (im : Imem) : Prop :=
  readWords im 0x0fb0#32 8 = X ∧
  im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
  coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = 0x6c6#32 ∧ c.regs.X2 = 0x0fb0#32

private theorem c0_phase1_exec (c0 : BioCoreState) (im0 : Imem) (scalarR : List (BitVec 32))
    (hLen : scalarR.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0#32) :
    ∃ (c4 : BioCoreState) (im1 : Imem),
      CoreIoExec 0
        ([(0x0#32, .pure), (0x4#32, .pure),
          (0x698#32, .pure), (0x69a#32, .pure), (0x69c#32, .pure)] ++
         c0PopX16Tr scalarR ++ [(0x69e#32, .pure)] ++ c0PushX18Tr scalarR)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c4 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧ c4.trapped = false ∧ c4.pendingWb = none ∧
      c4.pc = 0x6a0#32 ∧ c4.regs.X2 = 0x0fb0#32 := by
  have h1_64 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have hm80_64 : (-80 : Int64).toBitVec.setWidth 32 = 0xffffffb0#32 := by decide
  have hS0 := coreIoExec_of_slBlock4 0 1 0x0 [(0x0, .imm .lui .x2 .x0 1, 4)] c0 im0 []
    c0Pre_dec.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hS0
  rcases hS0 with ⟨hexS0, _, _, _, _⟩
  simp only [hpc, h1_64,
    show (0x0#32 : BitVec 32) + 4#32 = 0x4#32 from by decide,
    show (1#32 : BitVec 32) <<< 12 = 0x1000#32 from by decide] at hexS0
  let c1 : BioCoreState := { c0 with pc := 0x4#32, regs := { c0.regs with X2 := 0x1000#32 } }
  have hJ0 := coreIoExec_jal4_tgt 0 0x4 .x0 1684 2 0x6#32 0x698#32 c1 im0
    c0Pre_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
  dsimp only [setSReg] at hJ0
  let c1b : BioCoreState := { c1 with pc := 0x698#32 }
  have hM1 := coreIoExec_of_slBlock4 0 2 0x698 c0MainInitOps c1b im0 []
    c0Pre_dec.2.2.1 hload hnt hnp rfl (by
      dsimp only [SLBlock4Pre, c0MainInitOps, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0MainInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hM1
  rcases hM1 with ⟨hexM1, _, _, _, _⟩
  have h1bpc : c1b.pc = 0x698#32 := rfl
  have h1bx2 : c1b.regs.X2 = 0x1000#32 := rfl
  simp only [h1bpc, h1bx2, hm80_64, BitVec.zero_add,
    show (0x698#32 : BitVec 32) + 2#32 + 2#32 = 0x69c#32 from by decide,
    show (0x1000#32 : BitVec 32) + 0xffffffb0#32 = 0x0fb0#32 from by decide] at hexM1
  let c2 : BioCoreState :=
    { c1b with pc := 0x69c#32, regs := { c1b.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32 } }
  have hJ1 := coreIoExec_jal4_tgt 0 0x69c .x1 (-140) 2 0x69e#32 0x610#32 c2 im0
    c0Pre_dec.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  let c2b : BioCoreState := { setSReg c2 .x1 0x69e#32 with pc := 0x610#32 }
  have ⟨c3, im1, hexPopR, hR1, _, hld1, hnt3, hnp3, hpc3, _, h3x2, h3x10, _, _⟩ :=
    c0_pop_x16_exec c2b im0 scalarR hLen hload hnt hnp rfl
      (by
        change coreStackBase 0 ≤ (0x0fb0#32 : BitVec 32).toNat
        simp [coreStackBase])
      (by
        change (0x0fb0#32 : BitVec 32).toNat + 32 ≤ 0x1000
        simp)
      (by
        change (0x0fb0#32 : BitVec 32).toNat % 4 = 0
        simp)
  have hpc3' : c3.pc = 0x69e#32 := by
    rw [hpc3]
    dsimp only [c2b, c2, setSReg, BioRegs.set]
    decide
  have h3x10' : c3.regs.X10 = 0x0fb0#32 := h3x10
  have hJ2 := coreIoExec_jal4_tgt 0 0x69e .x1 (-126) 2 0x6a0#32 0x620#32 c3 im1
    c0Pre_dec.2.2.2.2.1 (by decide) (by decide) hld1 hnt3 hnp3 hpc3'
  let c3b : BioCoreState := { setSReg c3 .x1 0x6a0#32 with pc := 0x620#32 }
  have ⟨c4, hexPushR, hnt4, hnp4, hpc4, _, h4x2, _, _, _⟩ :=
    c0_push_x18_exec c3b im1 scalarR hLen hld1 hnt3 hnp3 rfl
      (by
        change c3.regs.X10.toNat + 32 ≤ 0x1000
        rw [h3x10']
        simp)
      (by
        change c3.regs.X10.toNat % 4 = 0
        rw [h3x10']
        simp)
      (by
        change readWords im1 c3.regs.X10 8 = _
        rw [h3x10']
        exact hR1)
  have hpc4' : c4.pc = 0x6a0#32 := by
    rw [hpc4]
    dsimp only [c3b, setSReg, BioRegs.set]
    decide
  have h4x2' : c4.regs.X2 = 0x0fb0#32 := h4x2.trans h3x2
  refine ⟨c4, im1, coreIoExec_cast_tr ?_ (((((hexS0.trans hJ0).trans hexM1).trans hJ1).trans
    hexPopR).trans (hJ2.trans hexPushR)), hld1, hnt4, hnp4, hpc4', h4x2'⟩
  generalize c0PopX16Tr scalarR = tPop
  generalize c0PushX18Tr scalarR = tPush
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem c0_phase2a_exec (c4 : BioCoreState) (im1 : Imem) (inp : C0RunInputs)
    (hv : inp.Valid)
    (hld1 : coreImemLoaded 0 im1) (hnt4 : c4.trapped = false) (hnp4 : c4.pendingWb = none)
    (hpc4' : c4.pc = 0x6a0#32) (h4x2' : c4.regs.X2 = 0x0fb0#32) :
    CoreIoExec 0
      ([(0x6a0#32, .pure), (0x6a4#32, .pure)] ++ c0WaitEvTr 64#32 ++
       [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ inp.idx21 false)), (0x6a8#32, .pure)] ++
       c0TblA2Tr ++ [(0x6aa#32, .pure), (0x6ac#32, .pure), (0x6ae#32, .pure)] ++
       feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21 ++
       [(0x6b0#32, .pure)] ++ c0PushX18Tr (c0InitE21 inp) ++
       [(0x6b2#32, .pure), (0x6b4#32, .evSet 1#24), (0x6b6#32, .pure), (0x6b8#32, .pure)] ++
       c0Zero8Tr ++ [(0x6ba#32, .pure), (0x6bc#32, .pure), (0x6be#32, .pure)] ++
       c0Mul032Tr)
      (fun c im => c = c4 ∧ im = im1)
      (fun c im =>
        readWords im 0x0fb0#32 8 = c0InitX inp ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c0#32 ∧ c.regs.X2 = 0x0fb0#32) := by
  have h1_64 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hLi64 := coreIoExec_of_slBlock4 0 1 0x6a0 [(0x6a0, .imm .addi .x10 .x0 64, 4)] c4 im1 []
    c0Pre_dec.2.2.2.2.2.1 hld1 hnt4 hnp4 hpc4' (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hLi64
  rcases hLi64 with ⟨hexLi64, _, _, _, _⟩
  simp only [hpc4', h64_64, BitVec.zero_add,
    show (0x6a0#32 : BitVec 32) + 4#32 = 0x6a4#32 from by decide] at hexLi64
  let c4b : BioCoreState := { c4 with pc := 0x6a4#32, regs := { c4.regs with X10 := 64#32 } }
  have hJ3 := coreIoExec_jal4_tgt 0 0x6a4 .x1 (-96) 2 0x6a6#32 0x644#32 c4b im1
    c0Pre_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt4 hnp4 rfl
  let c4c : BioCoreState := { setSReg c4b .x1 0x6a6#32 with pc := 0x644#32 }
  have hW1 : CoreIoExec 0 (c0WaitEvTr 64#32)
      (fun c im => c = c4c ∧ im = im1)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c4c with pc := c4c.regs.X1 &&& ~~~1#32
                         regs := { c4c.regs with X11 := aggVal }
                         eventMask := c4c.regs.X10 }) ∧
        im = im1) :=
    c0_wait_ev_exec c4c im1 hld1 hnt4 hnp4 rfl (by
      change (64#32 : BitVec 32) ≠ 0#32
      decide)
  have hPostEv6 : CoreIoExec 0
      ([(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ inp.idx21 false)), (0x6a8#32, .pure)] ++
       c0TblA2Tr ++ [(0x6aa#32, .pure), (0x6ac#32, .pure), (0x6ae#32, .pure)] ++
       feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21 ++
       [(0x6b0#32, .pure)] ++ c0PushX18Tr (c0InitE21 inp) ++
       [(0x6b2#32, .pure), (0x6b4#32, .evSet 1#24), (0x6b6#32, .pure), (0x6b8#32, .pure)] ++
       c0Zero8Tr ++ [(0x6ba#32, .pure), (0x6bc#32, .pure), (0x6be#32, .pure)] ++
       c0Mul032Tr)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c4c with pc := c4c.regs.X1 &&& ~~~1#32
                         regs := { c4c.regs with X11 := aggVal }
                         eventMask := c4c.regs.X10 }) ∧
        im = im1)
      (fun c im =>
        readWords im 0x0fb0#32 8 = c0InitX inp ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c0#32 ∧ c.regs.X2 = 0x0fb0#32) := by
    refine (coreIoExec_exists_left (P := fun aggVal c im =>
        c = { c4c with pc := c4c.regs.X1 &&& ~~~1#32
                       regs := { c4c.regs with X11 := aggVal }
                       eventMask := c4c.regs.X10 } ∧ im = im1) fun aggVal => ?_).conseq
      (fun _ _ ⟨⟨a, hc⟩, hi⟩ => ⟨a, hc, hi⟩) (fun _ _ h => h)
    let c5 : BioCoreState :=
      { c4c with pc := 0x6a6#32, regs := { c4c.regs with X11 := aggVal }, eventMask := 64#32 }
    have hpc5 : c5.pc = 0x6a6#32 := rfl
    have hPopCmd := coreIoExec_of_slBlock4 0 1 0x6a6 [(0x6a6, .fifoPop .x14 0, 2)] c5 im1
      [c0CmdWord ⟨1, by decide⟩ inp.idx21 false] c0Pre_dec.2.2.2.2.2.2.2.1 hld1 hnt4 hnp4 hpc5
      (by
        dsimp only [SLBlock4Pre, Mini4Pre]
        exact ⟨List.cons_ne_nil _ _, trivial⟩)
    dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
      List.headD_cons, List.tail_cons] at hPopCmd
    rcases hPopCmd with ⟨hexPopCmd, _, _, _, _⟩
    simp only [hpc5, show (0x6a6#32 : BitVec 32) + 2#32 = 0x6a8#32 from by decide] at hexPopCmd
    let c5b : BioCoreState :=
      { c5 with pc := 0x6a8#32
                regs := { c5.regs with X14 := c0CmdWord ⟨1, by decide⟩ inp.idx21 false } }
    have hJ4 := coreIoExec_jal4_tgt 0 0x6a8 .x1 (-112) 2 0x6aa#32 0x638#32 c5b im1
      c0Pre_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt4 hnp4 rfl
    have ⟨c6, hexTbl, hnt6, hnp6, hpc6, _, h6x2, _, h6x12, _, _⟩ :=
      c0_tbl_a2_exec { setSReg c5b .x1 0x6aa#32 with pc := 0x638#32 } im1
        ⟨1, by decide⟩ inp.idx21 false hld1 hnt4 hnp4 rfl rfl
    have hpc6' : c6.pc = 0x6aa#32 := by
      rw [hpc6]
      dsimp only [c5b, setSReg, BioRegs.set]
      decide
    have h6x2' : c6.regs.X2 = 0x0fb0#32 := h6x2.trans h4x2'
    have hSubP := coreIoExec_of_slBlock4 0 2 0x6aa c0J21SubPrepOps c6 im1 []
      c0Pre_dec.2.2.2.2.2.2.2.2.2.1 hld1 hnt6 hnp6 hpc6'
      (by
        dsimp only [SLBlock4Pre, c0J21SubPrepOps, Mini4Pre]
        trivial)
    dsimp only [evalSLBlock4, c0J21SubPrepOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set] at hSubP
    rcases hSubP with ⟨hexSubP, _, _, _, _⟩
    simp only [hpc6', h6x2', h6x12, h32_64, BitVec.zero_add,
      show (0x6aa#32 : BitVec 32) + 2#32 + 2#32 = 0x6ae#32 from by decide,
      show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide] at hexSubP
    let c6b : BioCoreState :=
      { c6 with pc := 0x6ae#32
                regs := { c6.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32
                                       X11 := c0TblAddr ⟨1, by decide⟩ inp.idx21
                                       X12 := c0TblAddr ⟨1, by decide⟩ inp.idx21 } }
    have hJ5 := coreIoExec_jal4_tgt 0 0x6ae .x1 (-1690) 2 0x6b0#32 0x14#32 c6b im1
      c0Pre_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt6 hnp6 rfl
    let c6c : BioCoreState := { setSReg c6b .x1 0x6b0#32 with pc := 0x14#32 }
    have hTblNat : (c0TblAddr ⟨1, by decide⟩ inp.idx21).toNat =
        1892 + 32 * (32 + inp.idx21.val) := by
      simp only [c0TblAddr, BitVec.toNat_ofNat]
      omega
    have ⟨c7, im2, hexSub, hE21, _, hld2, hnt7, hnp7, hpc7, _, h7x2, h7x10, _, _⟩ :=
      fe_sub_ba_fifo_exec 0 (.inl rfl) c6c im1 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21
        hld1 hnt6 hnp6 rfl
        (by
          change (c0TblAddr ⟨1, by decide⟩ inp.idx21).toNat + 32 ≤ 0x1000
          rw [hTblNat]
          omega)
        (by
          change (c0TblAddr ⟨1, by decide⟩ inp.idx21).toNat % 4 = 0
          rw [hTblNat]
          omega)
        (by
          dsimp only [c6c, c6b, setSReg, BioRegs.set]
          simp [coreStackBase])
        (by
          dsimp only [c6c, c6b, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c6c, c6b, setSReg, BioRegs.set]
          simp)
        (.inr (.inr (by
          have h4048 : (0x0fd0#32 : BitVec 32).toNat = 4048 := rfl
          change (c0TblAddr ⟨1, by decide⟩ inp.idx21).toNat + 32 ≤ (0x0fd0#32 : BitVec 32).toNat
          rw [hTblNat, h4048]
          omega)))
        (readWords_c0Tbl hld1 ⟨1, by decide⟩ inp.idx21) hv.2.1
    have hexSub' : CoreIoExec 0
        (feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21)
        (fun c im => c = c6c ∧ im = im1) (fun c im => c = c7 ∧ im = im2) := hexSub
    have hpc7' : c7.pc = 0x6b0#32 := by
      rw [hpc7]
      dsimp only [c6c, c6b, setSReg, BioRegs.set]
      decide
    have h7x10' : c7.regs.X10 = 0x0fd0#32 := h7x10
    have hE21Len : (c0InitE21 inp).length = 8 :=
      (pfSub8_mod hv.2.1 (coreTblWords_len 0 ⟨1, by decide⟩ inp.idx21 rfl)).1
    have hJ6 := coreIoExec_jal4_tgt 0 0x6b0 .x1 (-144) 2 0x6b2#32 0x620#32 c7 im2
      c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt7 hnp7 hpc7'
    let c7b : BioCoreState := { setSReg c7 .x1 0x6b2#32 with pc := 0x620#32 }
    have ⟨c8, hexPushE, hnt8, hnp8, hpc8, _, h8x2, _, _, _⟩ :=
      c0_push_x18_exec c7b im2 (c0InitE21 inp) hE21Len hld2 hnt7 hnp7 rfl
        (by
          change c7.regs.X10.toNat + 32 ≤ 0x1000
          rw [h7x10']
          simp)
        (by
          change c7.regs.X10.toNat % 4 = 0
          rw [h7x10']
          simp)
        (by
          change readWords im2 c7.regs.X10 8 = _
          rw [h7x10']
          exact hE21)
    have hpc8' : c8.pc = 0x6b2#32 := by
      rw [hpc8]
      dsimp only [c7b, setSReg, BioRegs.set]
      decide
    have h8x2' : c8.regs.X2 = 0x0fb0#32 := h8x2.trans h7x2
    have hEv0 := coreIoExec_of_slBlock4 0 3 0x6b2 c0J21Ev0Ops c8 im2 []
      c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt8 hnp8 hpc8'
      (by
        dsimp only [SLBlock4Pre, c0J21Ev0Ops, Mini4Pre]
        trivial)
    dsimp only [evalSLBlock4, c0J21Ev0Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hEv0
    rcases hEv0 with ⟨hexEv0, _, _, _, _⟩
    simp only [hpc8', h8x2', h1_64, BitVec.zero_add,
      show (0x6b2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x6b8#32 from by decide,
      show (1#32 : BitVec 32).extractLsb' 0 24 = 1#24 from rfl] at hexEv0
    let c8b : BioCoreState :=
      { c8 with pc := 0x6b8#32, regs := { c8.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32 } }
    have hJ7 := coreIoExec_jal4_tgt 0 0x6b8 .x1 (-1714) 2 0x6ba#32 0x6#32 c8b im2
      c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt8 hnp8 rfl
    let c8c : BioCoreState := { setSReg c8b .x1 0x6ba#32 with pc := 0x6#32 }
    have ⟨c9, im3, hexZ8, hZ8, hag23, hld3, hnt9, hnp9, hpc9, _, h9x2, _, _, _⟩ :=
      c0_zero8_exec c8c im2 hld2 hnt8 hnp8 rfl
        (by
          dsimp only [c8c, c8b, setSReg, BioRegs.set]
          simp [coreStackBase])
        (by
          dsimp only [c8c, c8b, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c8c, c8b, setSReg, BioRegs.set]
          simp)
    have hpc9' : c9.pc = 0x6ba#32 := by
      rw [hpc9]
      dsimp only [c8c, c8b, setSReg, BioRegs.set]
      decide
    have h9x2' : c9.regs.X2 = 0x0fb0#32 := h9x2
    have hTwo := coreIoExec_of_slBlock4 0 2 0x6ba c0J21TwoOps c9 im3 []
      c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt9 hnp9 hpc9' (by
        dsimp only [SLBlock4Pre, c0J21TwoOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h9x2', h0_64, BitVec.add_zero]
        exact ⟨trivial, by simp [isCoreStackAddr, coreStackBase], trivial⟩)
    dsimp only [evalSLBlock4, c0J21TwoOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hTwo
    rcases hTwo with ⟨hexTwo, hld4, _, _, _⟩
    simp only [hpc9', h9x2', h2_64, h0_64, BitVec.zero_add, BitVec.add_zero,
      show (0x6ba#32 : BitVec 32) + 2#32 + 2#32 = 0x6be#32 from by decide] at hexTwo hld4
    let im4 := im3.writeWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) 2#32
    let c9b : BioCoreState :=
      { c9 with pc := 0x6be#32, regs := { c9.regs with X2 := 0x0fb0#32, X13 := 2#32 } }
    have hag34 : imemAgreeOutside im3 im4 (0x0fb0 / 4) (0x0fb0 / 4 + 1) := by
      intro w hw
      rw [readWord_writeWord_ite, beq_false_of_ne]
      · rfl
      · intro he
        have ht := congrArg BitVec.toNat he
        have hv0 : ((0x0fb0#32 : BitVec 32).extractLsb' 2 10).toNat = 0x0fb0 / 4 := rfl
        omega
    have hTwoRead : readWords im4 0x0fb0#32 8 = c0TwoWords := by
      have htail : readWords im4 (0x0fb0#32 + 4#32) 7 = List.replicate 7 0#32 := by
        rw [readWords_eq_of_agreeOutside hag34 (by simp) (by simp) (.inr (by simp))]
        have hcons : readWords im3 0x0fb0#32 8 =
            im3.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) ::
              readWords im3 (0x0fb0#32 + 4#32) 7 := rfl
        have hZ8' : readWords im3 0x0fb0#32 8 = List.replicate 8 0#32 := hZ8
        rw [hcons] at hZ8'
        injection hZ8'
      change im4.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) ::
        readWords im4 (0x0fb0#32 + 4#32) 7 = c0TwoWords
      rw [htail]
      simp [im4, readWord_writeWord_ite, c0TwoWords]
    have hE21_4 : readWords im4 0x0fd0#32 8 = c0InitE21 inp := by
      rw [readWords_eq_of_agreeOutside hag34 (by simp) (by simp) (.inr (by simp)),
          readWords_eq_of_agreeOutside hag23 (by simp) (by simp)
            (.inr (by
                    dsimp only [c8c, c8b, setSReg, BioRegs.set]
                    simp))]
      exact hE21
    have hJ8 := coreIoExec_jal4_tgt 0 0x6be .x1 (-144) 2 0x6c0#32 0x62e#32 c9b im4
      c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt9 hnp9 rfl
    let c9c : BioCoreState := { setSReg c9b .x1 0x6c0#32 with pc := 0x62e#32 }
    have ⟨c10, im5, hexMul, hXinit, _, hld5, hnt10, hnp10, hpc10, _, h10x2, _⟩ :=
      c0_mul_0_32_exec c9c im4 c0TwoWords (c0InitE21 inp) hld4 hnt9 hnp9 rfl rfl hTwoRead hE21_4
    have hpc10' : c10.pc = 0x6c0#32 := by
      rw [hpc10]
      dsimp only [c9c, c9b, setSReg, BioRegs.set]
      decide
    have h5eq : { c4c with pc := c4c.regs.X1 &&& ~~~1#32
                           regs := { c4c.regs with X11 := aggVal }
                           eventMask := c4c.regs.X10 } = c5 := by
      dsimp only [c5, c4c, c4b, setSReg, BioRegs.set]
      rfl
    have hCh := (((((((((hexPopCmd.trans hJ4).trans hexTbl).trans hexSubP).trans hJ5).trans
      hexSub').trans hJ6).trans hexPushE).trans hexEv0).trans hJ7).trans
      ((hexZ8.trans hexTwo).trans (hJ8.trans hexMul))
    refine coreIoExec_cast_tr ?_
      (hCh.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans h5eq, hi⟩) (by
        rintro c im ⟨rfl, rfl⟩
        exact ⟨hXinit, hld5, hnt10, hnp10, hpc10', h10x2⟩))
    generalize c0TblA2Tr = tTbl
    generalize feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21 = tSub
    generalize c0PushX18Tr (c0InitE21 inp) = tPE
    generalize c0Zero8Tr = tZ8
    generalize c0Mul032Tr = tMul
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine coreIoExec_cast_tr ?_ ((hexLi64.trans hJ3).trans (hW1.trans hPostEv6))
  generalize c0WaitEvTr 64#32 = tW
  generalize c0TblA2Tr = tTbl
  generalize feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21 = tSub
  generalize c0PushX18Tr (c0InitE21 inp) = tPE
  generalize c0Zero8Tr = tZ8
  generalize c0Mul032Tr = tMul
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem c0_phase2b_exec (inp : C0RunInputs) (hv : inp.Valid) :
    CoreIoExec 0
      ([(0x6c0#32, .pure)] ++ c0MaddInTr ⟨0, by decide⟩ inp.maddLo21 (c0InitX inp) ++
       [(0x6c2#32, .pure), (0x6c4#32, .pure)])
      (fun c im =>
        readWords im 0x0fb0#32 8 = c0InitX inp ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c0#32 ∧ c.regs.X2 = 0x0fb0#32)
      (C0CombState 21 (c0AfterJ21X inp)) := by
  have h21_64 : (21 : Int64).toBitVec.setWidth 32 = 21#32 := by decide
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  refine (coreIoExec_exists2_left (P := fun c10 im5 c im =>
      c = c10 ∧ im = im5 ∧
      readWords im5 0x0fb0#32 8 = c0InitX inp ∧
      coreImemLoaded 0 im5 ∧ c10.trapped = false ∧ c10.pendingWb = none ∧
      c10.pc = 0x6c0#32 ∧ c10.regs.X2 = 0x0fb0#32) fun c10 im5 => ?_).conseq
    (fun c im ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨c, im, rfl, rfl, h1, h2, h3, h4, h5, h6⟩)
    (fun _ _ h => h)
  refine (coreIoExec_prop_left
      (PropA := readWords im5 0x0fb0#32 8 = c0InitX inp ∧
        coreImemLoaded 0 im5 ∧ c10.trapped = false ∧ c10.pendingWb = none ∧
        c10.pc = 0x6c0#32 ∧ c10.regs.X2 = 0x0fb0#32)
      (P := fun c im => c = c10 ∧ im = im5) fun ⟨hXinit, hld5, hnt10, hnp10, hpc10', h10x2⟩ =>
        ?_).conseq
    (fun _ _ ⟨hc, hi, h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc, hi⟩)
    (fun _ _ h => h)
  have hJ9 := coreIoExec_jal4_tgt 0 0x6c0 .x1 (-106) 2 0x6c2#32 0x656#32 c10 im5
    c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt10 hnp10 hpc10'
  let c10b : BioCoreState := { setSReg c10 .x1 0x6c2#32 with pc := 0x656#32 }
  have hMadd : CoreIoExec 0 (c0MaddInTr ⟨0, by decide⟩ inp.maddLo21 (c0InitX inp))
      (fun c im => c = c10b ∧ im = im5)
      (fun c im =>
        readWords im 0x0fb0#32 8 = c0AfterJ21X inp ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
          im5.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c10b.regs.X1 &&& ~~~1#32 ∧ c.regs.X2 = 0x0fb0#32) :=
    c0_madd_exec c10b im5 ⟨0, by decide⟩ inp.maddLo21.idx inp.maddLo21.neg
      (c0InitX inp) inp.maddLo21.Y inp.maddLo21.M1 inp.maddLo21.F
      hv.2.2.1.1 hv.2.2.1.2.1 hv.2.2.1.2.2 hld5 hnt10 hnp10 rfl h10x2 hXinit
  have hSet21 : CoreIoExec 0 [(0x6c2#32, .pure), (0x6c4#32, .pure)]
      (fun c im =>
        readWords im 0x0fb0#32 8 = c0AfterJ21X inp ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
          im5.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c10b.regs.X1 &&& ~~~1#32 ∧ c.regs.X2 = 0x0fb0#32)
      (C0CombState 21 (c0AfterJ21X inp)) := by
    refine (coreIoExec_exists2_left (P := fun cA imA c im =>
        c = cA ∧ im = imA ∧
        readWords imA 0x0fb0#32 8 = c0AfterJ21X inp ∧
        coreImemLoaded 0 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        cA.pc = 0x6c2#32 ∧ cA.regs.X2 = 0x0fb0#32) fun cA imA => ?_).conseq ?_ (fun _ _ h => h)
    · refine (coreIoExec_prop_left (PropA := readWords imA 0x0fb0#32 8 = c0AfterJ21X inp ∧
          coreImemLoaded 0 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
          cA.pc = 0x6c2#32 ∧ cA.regs.X2 = 0x0fb0#32) (P := fun c im => c = cA ∧ im = imA)
          (fun ⟨hXA, hldA, hntA, hnpA, hpcA, hspA⟩ => ?_)).conseq
        (fun _ _ ⟨hc, hi, h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc, hi⟩)
        (fun _ _ h => h)
      have hL21 := coreIoExec_of_slBlock4 0 2 0x6c2 c0LoopInitOps cA imA []
        c0Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hldA hntA hnpA hpcA (by
          dsimp only [SLBlock4Pre, c0LoopInitOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set]
          rw [hspA, h64_64]
          exact ⟨trivial, by simp [isCoreStackAddr, coreStackBase], trivial⟩)
      dsimp only [evalSLBlock4, c0LoopInitOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at hL21
      rcases hL21 with ⟨hexL21, hldB, _, hntB, hnpB⟩
      simp only [hpcA, hspA, h21_64, h64_64, BitVec.zero_add,
        show (0x6c2#32 : BitVec 32) + 2#32 + 2#32 = 0x6c6#32 from by decide] at hexL21 hldB
      exact hexL21.conseq (fun _ _ h => h) (by
        rintro c im ⟨rfl, rfl⟩
        have hag : imemAgreeOutside imA
            (imA.writeWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) 21#32)
            (0x0ff0 / 4) (0x0ff0 / 4 + 1) := by
          intro w hw
          rw [readWord_writeWord_ite, beq_false_of_ne]
          · rfl
          · intro he
            have ht := congrArg BitVec.toNat he
            have hv0 : (((0x0fb0#32 : BitVec 32) + 64#32).extractLsb' 2 10).toNat =
                0x0ff0 / 4 := rfl
            omega
        refine ⟨?_, by simp [readWord_writeWord_ite], hldB, hntB, hnpB, rfl, rfl⟩
        rw [readWords_eq_of_agreeOutside hag (by simp) (by simp) (.inl (by simp))]
        exact hXA)
    · intro c im ⟨hX, _, hld, hnt', hnp', hpc', hsp'⟩
      have hpc6c2 : c.pc = 0x6c2#32 := by
        rw [hpc']
        dsimp only [c10b, setSReg, BioRegs.set]
        decide
      exact ⟨c, im, rfl, rfl, hX, hld, hnt', hnp', hpc6c2, hsp'⟩
  exact (hJ9.trans hMadd).trans hSet21

private theorem c0_preLoop_exec (c0 : BioCoreState) (im0 : Imem) (inp : C0RunInputs)
    (hv : inp.Valid)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0#32) :
    CoreIoExec 0 (c0PreLoopTr inp)
      (fun c im => c = c0 ∧ im = im0)
      (C0CombState 21 (c0AfterJ21X inp)) := by
  have ⟨c4, im1, hex1, hld1, hnt4, hnp4, hpc4, h4x2⟩ :=
    c0_phase1_exec c0 im0 inp.scalarR hv.1 hload hnt hnp hpc
  have hex2a := c0_phase2a_exec c4 im1 inp hv hld1 hnt4 hnp4 hpc4 h4x2
  have hex2b := c0_phase2b_exec inp hv
  refine coreIoExec_cast_tr ?_ ((hex1.trans hex2a).trans hex2b)
  unfold c0PreLoopTr
  dsimp only
  have hAssoc : ∀ {α : Type} (p1 t1 p2 t2 p3 t3 p4 t4 p5 t5 p6 t6 p7 t7 p8 t8 p9 t9 p10 : List α),
      (((p1 ++ t1 ++ p2 ++ t2) ++
        (p3 ++ t3 ++ p4 ++ t4 ++ p5 ++ t5 ++ p6 ++ t6 ++ p7 ++ t7 ++ p8 ++ t8)) ++
       (p9 ++ t9 ++ p10)) =
      p1 ++ t1 ++ p2 ++ t2 ++ p3 ++ t3 ++ p4 ++ t4 ++ p5 ++ t5 ++ p6 ++ t6 ++ p7 ++ t7 ++
        p8 ++ t8 ++ p9 ++ t9 ++ p10 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    simp only [List.append_assoc]
  exact hAssoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Postcondition at `.Lc0_loop` exit (`pc = 0x71c`, `sp = 0x0fb0`, `0(sp) = X`). -/
private def C0PostCombState (X : List (BitVec 32)) (c : BioCoreState) (im : Imem) : Prop :=
  readWords im 0x0fb0#32 8 = X ∧
  coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = 0x71c#32 ∧ c.regs.X2 = 0x0fb0#32

private theorem bv32_ne_zero_of_lt22 {k : Nat} (hk : k < 22) :
    (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
  by_cases h0 : k = 0
  · subst h0
    decide
  · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at ht
    omega

private theorem c0_combDecBr_exec (Xlo : List (BitVec 32)) (k : Nat) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    CoreIoExec 0
      [(0x714#32, .pure), (0x716#32, .pure), (0x718#32, .pure), (0x71a#32, .pure)]
      (fun c im =>
        readWords im 0x0fb0#32 8 = Xlo ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x714#32 ∧ c.regs.X2 = 0x0fb0#32)
      (if k - 1 ≠ 0 then C0CombState (k - 1) Xlo else C0PostCombState Xlo) := by
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  refine (coreIoExec_exists2_left (P := fun c3 im3 c im =>
      c = c3 ∧ im = im3 ∧
      readWords im3 0x0fb0#32 8 = Xlo ∧
      im3.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
      coreImemLoaded 0 im3 ∧ c3.trapped = false ∧ c3.pendingWb = none ∧
      c3.pc = 0x714#32 ∧ c3.regs.X2 = 0x0fb0#32) fun c3 im3 => ?_).conseq
    (fun c im ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨c, im, rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩)
    (fun _ _ h => h)
  refine (coreIoExec_prop_left
      (PropA := readWords im3 0x0fb0#32 8 = Xlo ∧
        im3.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im3 ∧ c3.trapped = false ∧ c3.pendingWb = none ∧
        c3.pc = 0x714#32 ∧ c3.regs.X2 = 0x0fb0#32)
      (P := fun c im => c = c3 ∧ im = im3) fun ⟨hXlo, hIter3, hld3, hnt3, hnp3, hpc3, h3x2⟩ =>
        ?_).conseq
    (fun _ _ ⟨hc, hi, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc, hi⟩)
    (fun _ _ h => h)
  have hDec := coreIoExec_of_slBlock4 0 2 0x714 c0LoopDecOps c3 im3 []
    c0Loop_dec.2.2.1 hld3 hnt3 hnp3 hpc3 (by
      dsimp only [SLBlock4Pre, c0LoopDecOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h3x2, h64_64]
      exact ⟨by simp [isLocalWordAddr], trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0LoopDecOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hDec
  rcases hDec with ⟨hexDec, _, _, _, _⟩
  simp only [hpc3, h3x2, h64_64, hm1_64, hIter3,
    bv32_ofNat_sub1 k hk1 (by omega),
    show (0x714#32 : BitVec 32) + 2#32 + 2#32 = 0x718#32 from by decide] at hexDec
  let c3a : BioCoreState :=
    { c3 with pc := 0x718#32
              regs := { c3.regs with X2 := 0x0fb0#32, X10 := BitVec.ofNat 32 (k - 1) } }
  have hSw := coreIoExec_of_slBlock4 0 1 0x718 [(0x718, .sw .x10 .x2 64, 2)] c3a im3 []
    c0Loop_dec.2.2.2.1 hld3 hnt3 hnp3 rfl (by
      dsimp only [SLBlock4Pre, Mini4Pre, getSReg, BioRegs.get, c3a]
      rw [h64_64]
      exact ⟨by simp [isCoreStackAddr, coreStackBase], trivial⟩)
  dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hSw
  rcases hSw with ⟨hexSw, hld4, _, hnt4, hnp4⟩
  have h3apc : c3a.pc = 0x718#32 := rfl
  have h3ax2 : c3a.regs.X2 = 0x0fb0#32 := rfl
  have h3ax10 : c3a.regs.X10 = BitVec.ofNat 32 (k - 1) := rfl
  simp only [h3apc, h3ax2, h3ax10, h64_64,
    show (0x718#32 : BitVec 32) + 2#32 = 0x71a#32 from by decide] at hexSw hld4
  let im4 := im3.writeWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) (BitVec.ofNat 32 (k - 1))
  let c3b : BioCoreState := { c3a with pc := 0x71a#32 }
  have hBr := coreIoExec_branch4_tgt 0 0x71a 1 .x10 .x0 (-84) 2 0x6c6#32 0x71c#32 c3b im4
    c0Loop_dec.2.2.2.2 (by decide) (by decide) hld4 hnt4 hnp4 rfl
  dsimp only [getSReg, BioRegs.get, c3b, c3a] at hBr
  rw [bv32_ne_zero_of_lt22 (by omega)] at hBr
  have hag : imemAgreeOutside im3 im4 (0x0ff0 / 4) (0x0ff0 / 4 + 1) := by
    intro w hw
    rw [readWord_writeWord_ite, beq_false_of_ne]
    · rfl
    · intro he
      have ht := congrArg BitVec.toNat he
      have hv0 : (((0x0fb0#32 : BitVec 32) + 64#32).extractLsb' 2 10).toNat = 0x0ff0 / 4 := rfl
      omega
  have hX4 : readWords im4 0x0fb0#32 8 = Xlo := by
    rw [readWords_eq_of_agreeOutside hag (by simp) (by simp) (.inl (by simp))]
    exact hXlo
  exact ((hexDec.trans hexSw).trans hBr).conseq (fun _ _ h => h) (by
    rintro c im ⟨rfl, rfl⟩
    by_cases hne : k - 1 ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
      have hpc : (if (decide (k - 1 ≠ 0)) = true then (0x6c6#32 : BitVec 32) else 0x71c#32) =
          0x6c6#32 := by
        rw [decide_eq_true hne]
        rfl
      exact ⟨hX4, by simp [im4, readWord_writeWord_ite], hld4, hnt4, hnp4, hpc, rfl⟩
    · simp only [hne, ↓reduceIte]
      exact ⟨hX4, hld4, hnt4, hnp4, rfl, rfl⟩)

private theorem c0_combAfterMH_exec (mLo : C0MaddIn) (hmLo : mLo.Valid)
    (k : Nat) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) (Xhi : List (BitVec 32)) :
    CoreIoExec 0
      ([(0x712#32, .pure)] ++ c0MaddInTr ⟨0, by decide⟩ mLo Xhi ++
       [(0x714#32, .pure), (0x716#32, .pure), (0x718#32, .pure), (0x71a#32, .pure)])
      (fun c im =>
        readWords im 0x0fb0#32 8 = Xhi ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x712#32 ∧ c.regs.X2 = 0x0fb0#32)
      (if k - 1 ≠ 0 then C0CombState (k - 1) (c0MaddEval ⟨0, by decide⟩ mLo Xhi)
       else C0PostCombState (c0MaddEval ⟨0, by decide⟩ mLo Xhi)) := by
  refine (coreIoExec_exists2_left (P := fun c2 im2 c im =>
      c = c2 ∧ im = im2 ∧
      readWords im2 0x0fb0#32 8 = Xhi ∧
      im2.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
      coreImemLoaded 0 im2 ∧ c2.trapped = false ∧ c2.pendingWb = none ∧
      c2.pc = 0x712#32 ∧ c2.regs.X2 = 0x0fb0#32) fun c2 im2 => ?_).conseq
    (fun c im ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨c, im, rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩)
    (fun _ _ h => h)
  refine (coreIoExec_prop_left
      (PropA := readWords im2 0x0fb0#32 8 = Xhi ∧
        im2.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im2 ∧ c2.trapped = false ∧ c2.pendingWb = none ∧
        c2.pc = 0x712#32 ∧ c2.regs.X2 = 0x0fb0#32)
      (P := fun c im => c = c2 ∧ im = im2) fun ⟨hXhi, hIter2, hld2, hnt2, hnp2, hpc2, h2x2⟩ =>
        ?_).conseq
    (fun _ _ ⟨hc, hi, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc, hi⟩)
    (fun _ _ h => h)
  have hJ2 := coreIoExec_jal4_tgt 0 0x712 .x1 (-188) 2 0x714#32 0x656#32 c2 im2
    c0Loop_dec.2.1 (by decide) (by decide) hld2 hnt2 hnp2 hpc2
  let c2b : BioCoreState := { setSReg c2 .x1 0x714#32 with pc := 0x656#32 }
  have hML : CoreIoExec 0 (c0MaddInTr ⟨0, by decide⟩ mLo Xhi)
      (fun c im => c = c2b ∧ im = im2)
      (fun c im =>
        readWords im 0x0fb0#32 8 = c0MaddEval ⟨0, by decide⟩ mLo Xhi ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x714#32 ∧ c.regs.X2 = 0x0fb0#32) :=
    (c0_madd_exec c2b im2 ⟨0, by decide⟩ mLo.idx mLo.neg Xhi mLo.Y mLo.M1 mLo.F
      hmLo.1 hmLo.2.1 hmLo.2.2 hld2 hnt2 hnp2 rfl h2x2 hXhi).conseq (fun _ _ h => h)
      (fun c im ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        ⟨h1, h2.trans hIter2, h3, h4, h5,
         (by
           rw [h6]
           dsimp only [c2b, setSReg, BioRegs.set]
           decide), h7⟩)
  exact (hJ2.trans hML).trans (c0_combDecBr_exec (c0MaddEval ⟨0, by decide⟩ mLo Xhi) k hk1 hk21)

private theorem c0_combRound_exec (rd : C0CombRoundIn) (hrd : rd.Valid)
    (k : Nat) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) (X : List (BitVec 32)) :
    CoreIoExec 0 (c0CombRoundTr rd X)
      (C0CombState k X)
      (if k - 1 ≠ 0 then C0CombState (k - 1) (c0CombRoundEval rd X)
       else C0PostCombState (c0CombRoundEval rd X)) := by
  refine (coreIoExec_exists2_left (P := fun c0 im0 c im =>
      c = c0 ∧ im = im0 ∧ C0CombState k X c0 im0) fun c0 im0 => ?_).conseq
    (fun c im h => ⟨c, im, rfl, rfl, h⟩) (fun _ _ h => h)
  refine (coreIoExec_prop_left (PropA := C0CombState k X c0 im0)
      (P := fun c im => c = c0 ∧ im = im0) fun ⟨hX, hIter, hld0, hnt0, hnp0, hpc0, hsp0⟩ =>
        ?_).conseq
    (fun _ _ ⟨hc, hi, hs⟩ => ⟨hs, hc, hi⟩) (fun _ _ h => h)
  let Xdbl := reduce512_8 (win4Mul16 rd.Eneg rd.F')
  let Xhi := c0MaddEval ⟨1, by decide⟩ rd.maddHi Xdbl
  have hexDbl : CoreIoExec 0
      (c0PtDblTr X (reduce512_8 (win4Mul16 X X)) rd.B
        (pfSub8 rd.B (reduce512_8 (win4Mul16 X X))) rd.F' rd.Eneg)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        readWords im 0x0fb0#32 8 = Xdbl ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x710#32 ∧ c.regs.X2 = 0x0fb0#32) :=
    (c0_pt_dbl_exec c0 im0 X rd.B rd.F' rd.Eneg hrd.1 hrd.2.1 hrd.2.2.1
      hld0 hnt0 hnp0 hpc0 hsp0 hX).conseq (fun _ _ h => h)
      fun c im ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2.trans hIter, h3, h4, h5, h6, h7⟩
  have hAfterDbl : CoreIoExec 0
      ([(0x710#32, .pure)] ++ c0MaddInTr ⟨1, by decide⟩ rd.maddHi Xdbl)
      (fun c im =>
        readWords im 0x0fb0#32 8 = Xdbl ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x710#32 ∧ c.regs.X2 = 0x0fb0#32)
      (fun c im =>
        readWords im 0x0fb0#32 8 = Xhi ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x712#32 ∧ c.regs.X2 = 0x0fb0#32) := by
    refine (coreIoExec_exists2_left (P := fun c1 im1 c im =>
        c = c1 ∧ im = im1 ∧
        readWords im1 0x0fb0#32 8 = Xdbl ∧
        im1.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
        coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x710#32 ∧ c1.regs.X2 = 0x0fb0#32) fun c1 im1 => ?_).conseq
      (fun c im h => ⟨c, im, rfl, rfl, h⟩) (fun _ _ h => h)
    refine (coreIoExec_prop_left
        (PropA :=
          readWords im1 0x0fb0#32 8 = Xdbl ∧
          im1.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
          coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
          c1.pc = 0x710#32 ∧ c1.regs.X2 = 0x0fb0#32)
        (P := fun c im => c = c1 ∧ im = im1)
        fun ⟨hXdbl, hIter1, hld1, hnt1, hnp1, hpc1, h1x2⟩ => ?_).conseq
      (fun _ _ ⟨hc, hi, hs⟩ => ⟨hs, hc, hi⟩) (fun _ _ h => h)
    have hJ1 := coreIoExec_jal4_tgt 0 0x710 .x1 (-186) 2 0x712#32 0x656#32 c1 im1
      c0Loop_dec.1 (by decide) (by decide) hld1 hnt1 hnp1 hpc1
    let c1b : BioCoreState := { setSReg c1 .x1 0x712#32 with pc := 0x656#32 }
    have hMH' : CoreIoExec 0 (c0MaddInTr ⟨1, by decide⟩ rd.maddHi Xdbl)
        (fun c im => c = c1b ∧ im = im1)
        (fun c im =>
          readWords im 0x0fb0#32 8 = Xhi ∧
          im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
          coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x712#32 ∧ c.regs.X2 = 0x0fb0#32) :=
      (c0_madd_exec c1b im1 ⟨1, by decide⟩ rd.maddHi.idx rd.maddHi.neg Xdbl
        rd.maddHi.Y rd.maddHi.M1 rd.maddHi.F
        hrd.2.2.2.1.1 hrd.2.2.2.1.2.1 hrd.2.2.2.1.2.2 hld1 hnt1 hnp1 rfl h1x2 hXdbl).conseq
        (fun _ _ h => h) (fun c im ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
          ⟨h1, h2.trans hIter1, h3, h4, h5,
           (by
             rw [h6]
             dsimp only [c1b, setSReg, BioRegs.set]
             decide), h7⟩)
    exact hJ1.trans hMH'
  have hAfterMH := c0_combAfterMH_exec rd.maddLo hrd.2.2.2.2 k hk1 hk21 Xhi
  refine coreIoExec_cast_tr ?_ (hexDbl.trans (hAfterDbl.trans hAfterMH))
  unfold c0CombRoundTr
  dsimp only
  have hAssoc : ∀ {α : Type} (a b c d e f : List α),
      a ++ ((b ++ c) ++ (d ++ e ++ f)) = a ++ b ++ c ++ d ++ e ++ f := fun _ _ _ _ _ _ => by
    simp only [List.append_assoc]
  exact hAssoc (c0PtDblTr X (reduce512_8 (win4Mul16 X X)) rd.B
      (pfSub8 rd.B (reduce512_8 (win4Mul16 X X))) rd.F' rd.Eneg)
    [(0x710#32, .pure)]
    (c0MaddInTr ⟨1, by decide⟩ rd.maddHi Xdbl)
    [(0x712#32, .pure)]
    (c0MaddInTr ⟨0, by decide⟩ rd.maddLo Xhi)
    [(0x714#32, .pure), (0x716#32, .pure), (0x718#32, .pure), (0x71a#32, .pure)]

private theorem c0_combLoop_exec (rs : List C0CombRoundIn) (h1 : 1 ≤ rs.length)
    (h21 : rs.length ≤ 21) (hrs : ∀ rd ∈ rs, rd.Valid) (X : List (BitVec 32)) :
    CoreIoExec 0 (c0CombLoopTr rs X)
      (C0CombState rs.length X)
      (C0PostCombState (c0CombLoopEval rs X)) := by
  induction rs generalizing X with
  | nil => simp at h1
  | cons rd rest ih =>
    have hrd := hrs rd List.mem_cons_self
    have hOne := c0_combRound_exec rd hrd (rd :: rest).length h1 h21 X
    cases rest with
    | nil =>
      simpa only [List.length_singleton, Nat.sub_self, ne_eq, not_true_eq_false, ↓reduceIte,
        c0CombLoopTr, List.append_nil, c0CombLoopEval] using hOne
    | cons rd2 rest2 =>
      have hne : (rd :: rd2 :: rest2).length - 1 ≠ 0 := by simp
      have hOne' : CoreIoExec 0 (c0CombRoundTr rd X)
          (C0CombState (rd :: rd2 :: rest2).length X)
          (C0CombState (rd2 :: rest2).length (c0CombRoundEval rd X)) := by
        have hlen : (rd :: rd2 :: rest2).length - 1 = (rd2 :: rest2).length := by simp
        rwa [ite_eq_left_iff.mpr (fun h => absurd hne h), hlen] at hOne
      have hRest := ih (by simp) (by
          simp only [List.length_cons] at h21 ⊢
          omega)
        (fun r hr => hrs r (List.mem_cons_of_mem _ hr)) (c0CombRoundEval rd X)
      exact hOne'.trans hRest

private theorem c0SgPushX17Loop_exec (ws : List (BitVec 32)) (h1 : 1 ≤ ws.length)
    (h8 : ws.length ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x744#32)
    (hHi : c0.regs.X10.toNat + 4 * ws.length ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length)
    (hRead : readWords im0 c0.regs.X10 ws.length = ws) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0SgPushX17Tr ws)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x74e#32 ∧
      c1.regs.X2 = c0.regs.X2 := by
  induction ws generalizing c0 with
  | nil => simp at h1
  | cons w rest ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h8 hHi h11 hRead ⊢
    change im0.readWord (c0.regs.X10.extractLsb' 2 10) ::
      readWords im0 (c0.regs.X10 + 4#32) rest.length = w :: rest at hRead
    injection hRead with hw hrest
    have hLoc : isLocalWordAddr c0.regs.X10 := ⟨by omega, hAl⟩
    have hB := coreIoExec_of_slBlock4 0 4 0x744 c0SgPushBodyOps c0 im0 []
      c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0SgPushBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h0_64, BitVec.add_zero]
        exact ⟨hLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0SgPushBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, _, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, hw, h11,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x744#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x74c#32 from by decide] at hexB
    let cA : BioCoreState :=
      { c0 with pc := 0x74c#32
                regs := { c0.regs with X10 := c0.regs.X10 + 4#32
                                       X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 0 0x74c 1 .x11 .x0 (-8) 2 0x744#32 0x74e#32 cA im0
      c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hntB hnpB rfl
    dsimp only [getSReg, BioRegs.get, cA] at hBr
    rw [bv32_ne_zero_of_lt22 (by omega)] at hBr
    have hStep := hexB.trans hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hStep ⊢
      refine ⟨{ cA with pc := 0x74e#32 }, ?_, hnt, hnp, rfl, rfl⟩
      dsimp only [cA]
      simpa only [c0SgPushX17Tr, List.length_nil, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append] using hStep
    | cons w2 rest2 =>
      simp only [List.length_cons] at hStep ⊢
      have hNextNat : (c0.regs.X10 + 4#32).toNat = c0.regs.X10.toNat + 4 :=
        bv32_add_k_toNat c0.regs.X10 4 (by omega)
      have ⟨cF, hexR, hntF, hnpF, hpcF, hfx2⟩ :=
        ih (by simp) (by
            simp only [List.length_cons] at h8 ⊢
            omega)
          { cA with pc := 0x744#32 } hnt hnp rfl
          (by
            change (c0.regs.X10 + 4#32).toNat + _ ≤ _
            rw [hNextNat]
            simp only [List.length_cons] at hHi ⊢
            omega)
          (by
            change (c0.regs.X10 + 4#32).toNat % 4 = 0
            rw [hNextNat]
            omega)
          rfl hrest
      exact ⟨cF, by simpa [c0SgPushX17Tr, List.cons_append] using hStep.trans hexR,
        hntF, hnpF, hpcF, hfx2⟩

private theorem c0_sgLoop_exec (sgs : List C0SgRoundIn) (h1 : 1 ≤ sgs.length)
    (h20 : sgs.length ≤ 20) (hsgs : ∀ sg ∈ sgs, sg.Valid)
    (c0 : BioCoreState) (im0 : Imem) (X d e : List (BitVec 32))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x72a#32) (hsp : c0.regs.X2 = 0x0f90#32)
    (hD : readWords im0 0x0f90#32 8 = d) (hX : readWords im0 0x0fb0#32 8 = X)
    (hE : readWords im0 0x0fd0#32 8 = e)
    (hIter : im0.readWord ((0x0f90#32 + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 sgs.length) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (c0SgLoopTr sgs d e)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 0x0f90#32 8 = c0SgLoopEval sgs d e ∧
      readWords im1 0x0fb0#32 8 = X ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x754#32 ∧ c1.regs.X2 = 0x0f90#32 ∧ c1.regs.X10 = 0x0f90#32 := by
  induction sgs generalizing c0 im0 d e with
  | nil => simp at h1
  | cons sg rest ih =>
    have h16_64 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
    have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
    have h96_64 : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
    have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h20 hIter
    have hPrep := coreIoExec_of_slBlock4 0 7 0x72a c0SgStepPrepOps c0 im0 [sg.u, sg.v]
      c0Sg_dec.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0SgStepPrepOps, Mini4Pre, execMini4]
        exact ⟨trivial, trivial, List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0SgStepPrepOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hPrep
    rcases hPrep with ⟨hexPrep, _, _, _, _⟩
    simp only [hpc, hsp, h16_64, h64_64, BitVec.zero_add,
      show (0x72a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x738#32 from by decide,
      show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 from by decide,
      show (16#32 : BitVec 32).extractLsb' 0 24 = 16#24 from rfl] at hexPrep
    let c1 : BioCoreState :=
      { c0 with pc := 0x738#32
                regs := { c0.regs with X2 := 0x0f90#32, X8 := sg.u, X9 := sg.v
                                       X10 := 0x0f90#32, X11 := 0x0f90#32, X12 := 0x0fd0#32 } }
    have hJ1 := coreIoExec_jal4_tgt 0 0x738 .x1 (-434) 2 0x73a#32 (BitVec.ofNat 32 (sgDeBase 0))
      c1 im0 c0Sg_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c1b : BioCoreState := { setSReg c1 .x1 0x73a#32 with pc := BitVec.ofNat 32 (sgDeBase 0) }
    have ⟨c2, im1, hexSg, hD1, hag01, hld1, hnt2, hnp2, hpc2, _, h2x2, h2x10, _, _⟩ :=
      sg_update_de_exec 0 (.inl rfl) c1b im0 d e hload hnt hnp rfl
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp [coreStackBase])
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp)
        (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp)
        (.inl rfl) (.inr (.inl (by
          dsimp only [c1b, c1, setSReg, BioRegs.set]
          simp))) hD hE
    have hpc2' : c2.pc = 0x73a#32 := by
      rw [hpc2]
      dsimp only [c1b, c1, setSReg, BioRegs.set]
      decide
    have h2x2' : c2.regs.X2 = 0x0f90#32 := h2x2
    have h2x10' : c2.regs.X10 = 0x0f90#32 := h2x10
    have hIter1 : im1.readWord ((0x0f90#32 + 96#32).extractLsb' 2 10) =
        BitVec.ofNat 32 (rest.length + 1) := by
      rw [hag01 _ (.inr (by
        dsimp only [c1b, c1, setSReg, BioRegs.set]
        simp))]
      exact hIter
    have hX1 : readWords im1 0x0fb0#32 8 = X := by
      rw [readWords_eq_of_agreeOutside hag01 (by simp) (by simp)
        (.inr (by
                dsimp only [c1b, c1, setSReg, BioRegs.set]
                simp))]
      exact hX
    have hDec := coreIoExec_of_slBlock4 0 2 0x73a c0SgDecOps c2 im1 []
      c0Sg_dec.2.2.2.2.2.2.2.2.1 hld1 hnt2 hnp2 hpc2' (by
        dsimp only [SLBlock4Pre, c0SgDecOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h2x2', h96_64]
        exact ⟨by simp [isLocalWordAddr], trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0SgDecOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hDec
    rcases hDec with ⟨hexDec, _, _, _, _⟩
    simp only [hpc2', h2x2', h96_64, hm1_64, hIter1,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x73a#32 : BitVec 32) + 2#32 + 2#32 = 0x73e#32 from by decide] at hexDec
    let c2a : BioCoreState :=
      { c2 with pc := 0x73e#32
                regs := { c2.regs with X2 := 0x0f90#32, X13 := BitVec.ofNat 32 rest.length } }
    have hSw := coreIoExec_of_slBlock4 0 1 0x73e [(0x73e, .sw .x13 .x2 96, 2)] c2a im1 []
      c0Sg_dec.2.2.2.2.2.2.2.2.2.1 hld1 hnt2 hnp2 rfl (by
        dsimp only [SLBlock4Pre, Mini4Pre, getSReg, BioRegs.get, c2a]
        rw [h96_64]
        exact ⟨by simp [isCoreStackAddr, coreStackBase], trivial⟩)
    dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hSw
    rcases hSw with ⟨hexSw, hld2, _, hnt2b, hnp2b⟩
    have h2apc : c2a.pc = 0x73e#32 := rfl
    have h2ax2 : c2a.regs.X2 = 0x0f90#32 := rfl
    have h2ax13 : c2a.regs.X13 = BitVec.ofNat 32 rest.length := rfl
    simp only [h2apc, h2ax2, h2ax13, h96_64,
      show (0x73e#32 : BitVec 32) + 2#32 = 0x740#32 from by decide] at hexSw hld2
    let im2 := im1.writeWord ((0x0f90#32 + 96#32).extractLsb' 2 10) (BitVec.ofNat 32 rest.length)
    let c2b : BioCoreState := { c2a with pc := 0x740#32 }
    have hBr := coreIoExec_branch4_tgt 0 0x740 0 .x13 .x0 20 2 0x754#32 0x742#32 c2b im2
      c0Sg_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt2b hnp2b rfl
    dsimp only [getSReg, BioRegs.get, c2b, c2a] at hBr
    have hbeq : (BitVec.ofNat 32 rest.length == 0#32) = decide (rest.length = 0) := by
      have hne := bv32_ne_zero_of_lt22 (k := rest.length) (by omega)
      by_cases h0 : rest.length = 0
      · rw [h0]
        decide
      · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne] at hne
        simp only [h0, decide_false, beq_eq_false_iff_ne]
        exact hne
    rw [hbeq] at hBr
    have hag12 : imemAgreeOutside im1 im2 (0x0ff0 / 4) (0x0ff0 / 4 + 1) := by
      intro w hw
      rw [readWord_writeWord_ite, beq_false_of_ne]
      · rfl
      · intro he
        have ht := congrArg BitVec.toNat he
        have hv0 : (((0x0f90#32 : BitVec 32) + 96#32).extractLsb' 2 10).toNat = 0x0ff0 / 4 := rfl
        omega
    have hD2 : readWords im2 0x0f90#32 8 = sgUpdateDeBv sg.u sg.v d e := by
      rw [readWords_eq_of_agreeOutside hag12 (by simp) (by simp) (.inl (by simp))]
      exact hD1
    have hX2 : readWords im2 0x0fb0#32 8 = X := by
      rw [readWords_eq_of_agreeOutside hag12 (by simp) (by simp) (.inl (by simp))]
      exact hX1
    have hHead := ((((hexPrep.trans hJ1).trans hexSg).trans hexDec).trans hexSw).trans hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, decide_true, ↓reduceIte] at hHead
      refine ⟨{ c2b with pc := 0x754#32 }, im2, coreIoExec_cast_tr ?_ hHead,
        hD2, hX2, hld2, hnt2b, hnp2b, rfl, rfl, h2x10'⟩
      dsimp only [c0SgLoopTr]
      generalize sgDeTr (sgDeBase 0) = tSg
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    | cons sg2 rest2 =>
      have hnz : decide ((sg2 :: rest2).length = 0) = false := by simp
      simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hHead
      have hLi8 := coreIoExec_of_slBlock4 0 1 0x742 [(0x742, .imm .addi .x11 .x0 8, 2)]
        { c2b with pc := 0x742#32 } im2 []
        c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt2b hnp2b rfl
        (by
          dsimp only [SLBlock4Pre, Mini4Pre]
          trivial)
      dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at hLi8
      rcases hLi8 with ⟨hexLi8, _, _, _, _⟩
      simp only [h8_64, BitVec.zero_add,
        show (0x742#32 : BitVec 32) + 2#32 = 0x744#32 from by decide] at hexLi8
      let c2c : BioCoreState := { c2b with pc := 0x744#32, regs := { c2b.regs with X11 := 8#32 } }
      have hD2Len : (sgUpdateDeBv sg.u sg.v d e).length = 8 := by rw [← hD2, readWords_length]
      have ⟨c3, hexPush, hnt3, hnp3, hpc3, h3x2⟩ :=
        c0SgPushX17Loop_exec (sgUpdateDeBv sg.u sg.v d e) (by omega) (by omega) c2c im2
          hld2 hnt2b hnp2b rfl
          (by
            change c2.regs.X10.toNat + 4 * _ ≤ 0x1000
            rw [h2x10', hD2Len]
            simp)
          (by
            change c2.regs.X10.toNat % 4 = 0
            rw [h2x10']
            simp)
          (by simp [c2c, hD2Len])
          (by
            change readWords im2 c2.regs.X10 _ = _
            rw [h2x10', hD2Len]
            exact hD2)
      have hPopPrep := coreIoExec_of_slBlock4 0 1 0x74e [(0x74e, .imm .addi .x10 .x2 64, 2)]
        c3 im2 [] c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt3 hnp3 hpc3
        (by
          dsimp only [SLBlock4Pre, Mini4Pre]
          trivial)
      dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at hPopPrep
      rcases hPopPrep with ⟨hexPopPrep, _, _, _, _⟩
      have h3x2' : c3.regs.X2 = 0x0f90#32 := h3x2
      simp only [hpc3, h3x2', h64_64,
        show (0x74e#32 : BitVec 32) + 2#32 = 0x750#32 from by decide,
        show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 from by decide] at hexPopPrep
      let c3b : BioCoreState :=
        { c3 with pc := 0x750#32, regs := { c3.regs with X2 := 0x0f90#32, X10 := 0x0fd0#32 } }
      have hJ2 := coreIoExec_jal4_tgt 0 0x750 .x1 (-320) 2 0x752#32 0x610#32 c3b im2
        c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld2 hnt3 hnp3 rfl
      let c3c : BioCoreState := { setSReg c3b .x1 0x752#32 with pc := 0x610#32 }
      have ⟨c4, im3, hexPopE, hE3, hag23, hld3, hnt4, hnp4, hpc4, _, h4x2, _, _, _⟩ :=
        c0_pop_x16_exec c3c im2 sg.eNext (hsgs sg List.mem_cons_self) hld2 hnt3 hnp3 rfl
          (by
            dsimp only [c3c, c3b, setSReg, BioRegs.set]
            simp [coreStackBase])
          (by
            dsimp only [c3c, c3b, setSReg, BioRegs.set]
            simp)
          (by
            dsimp only [c3c, c3b, setSReg, BioRegs.set]
            simp)
      have hpc4' : c4.pc = 0x752#32 := by
        rw [hpc4]
        dsimp only [c3c, c3b, setSReg, BioRegs.set]
        decide
      have hJ3 := coreIoExec_jal4_tgt 0 0x752 .x0 (-40) 2 0x754#32 0x72a#32 c4 im3
        c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld3 hnt4 hnp4 hpc4'
      dsimp only [setSReg] at hJ3
      have hD3 : readWords im3 0x0f90#32 8 = sgUpdateDeBv sg.u sg.v d e := by
        rw [readWords_eq_of_agreeOutside hag23 (by simp) (by simp)
          (.inl (by
                  dsimp only [c3c, c3b, setSReg, BioRegs.set]
                  simp))]
        exact hD2
      have hX3 : readWords im3 0x0fb0#32 8 = X := by
        rw [readWords_eq_of_agreeOutside hag23 (by simp) (by simp)
          (.inl (by
                  dsimp only [c3c, c3b, setSReg, BioRegs.set]
                  simp))]
        exact hX2
      have hIter3 : im3.readWord ((0x0f90#32 + 96#32).extractLsb' 2 10) =
          BitVec.ofNat 32 (sg2 :: rest2).length := by
        rw [hag23 _ (.inr (by
          dsimp only [c3c, c3b, setSReg, BioRegs.set]
          simp))]
        simp [im2, readWord_writeWord_ite]
      have ⟨cF, imF, hexRec, hDF, hXF, hldF, hntF, hnpF, hpcF, hFx2, hFx10⟩ :=
        ih (by simp) (by omega) (fun s hs => hsgs s (List.mem_cons_of_mem _ hs))
          { c4 with pc := 0x72a#32 } im3 (sgUpdateDeBv sg.u sg.v d e) sg.eNext
          hld3 hnt4 hnp4 rfl h4x2 hD3 hX3 hE3 hIter3
      have hAll := ((((((hHead.trans hexLi8).trans hexPush).trans hexPopPrep).trans hJ2).trans
        hexPopE).trans hJ3).trans hexRec
      refine ⟨cF, imF, coreIoExec_cast_tr ?_ hAll, hDF, hXF, hldF, hntF, hnpF, hpcF, hFx2, hFx10⟩
      have hStepTr : c0SgLoopTr (sg :: sg2 :: rest2) d e =
          ([(0x72a#32, .pure), (0x72c#32, .evSet 16#24),
            (0x72e#32, .fifoPop 0 sg.u), (0x730#32, .fifoPop 0 sg.v),
            (0x732#32, .pure), (0x734#32, .pure), (0x736#32, .pure), (0x738#32, .pure)] ++
           sgDeTr (sgDeBase 0) ++
           [(0x73a#32, .pure), (0x73c#32, .pure), (0x73e#32, .pure), (0x740#32, .pure)]) ++
          [(0x742#32, .pure)] ++
          c0SgPushX17Tr (sgUpdateDeBv sg.u sg.v d e) ++
          [(0x74e#32, .pure), (0x750#32, .pure)] ++
          c0PopX16Tr sg.eNext ++
          [(0x752#32, .pure)] ++
          c0SgLoopTr (sg2 :: rest2) (sgUpdateDeBv sg.u sg.v d e) sg.eNext := rfl
      rw [hStepTr]
      generalize sgDeTr (sgDeBase 0) = tSg
      generalize c0SgPushX17Tr (sgUpdateDeBv sg.u sg.v d e) = tPush
      generalize c0PopX16Tr sg.eNext = tPop
      generalize c0SgLoopTr (sg2 :: rest2) (sgUpdateDeBv sg.u sg.v d e) sg.eNext = tRec
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem c0_phase4_exec (c0 : BioCoreState) (im0 : Imem) (inp : C0RunInputs) (hv : inp.Valid)
    (hX0 : readWords im0 0x0fb0#32 8 = c0FinalX inp)
    (hld0 : coreImemLoaded 0 im0) (hnt0 : c0.trapped = false) (hnp0 : c0.pendingWb = none)
    (hpc0 : c0.pc = 0x71c#32) (hsp0 : c0.regs.X2 = 0x0fb0#32) :
    ∃ (c5 : BioCoreState) (im4 : Imem),
      CoreIoExec 0
        ([(0x71c#32, .pure), (0x71e#32, .pure), (0x720#32, .pure)] ++
         c0Zero8Tr ++ [(0x722#32, .pure), (0x724#32, .pure)] ++
         c0PopX16Tr inp.e0 ++ [(0x726#32, .pure), (0x728#32, .pure)] ++
         c0SgLoopTr inp.sgRounds c0ZeroWords inp.e0 ++
         [(0x754#32, .pure)] ++ c0PushX18Tr (c0FinalD inp))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c5 ∧ im = im4) ∧
      readWords im4 0x0fb0#32 8 = c0FinalX inp ∧
      coreImemLoaded 0 im4 ∧ c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = 0x756#32 ∧ c5.regs.X2 = 0x0f90#32 := by
  have hm32_64 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := by decide
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h20_64 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h96_64 : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
  have hexPro1 := (coreIoExec_of_slBlock4 0 1 0x71c [(0x71c, .imm .addi .x2 .x2 (-32), 2)] c0 im0 []
    c0Sg_dec.1 hld0 hnt0 hnp0 hpc0 (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)).1
  simp only [evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set, hpc0, hsp0, hm32_64,
    show (0x71c#32 : BitVec 32) + 2#32 = 0x71e#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 0xffffffe0#32 = 0x0f90#32 from by decide] at hexPro1
  let c0b : BioCoreState := { c0 with pc := 0x71e#32, regs := { c0.regs with X2 := 0x0f90#32 } }
  have hexPro2 := (coreIoExec_of_slBlock4 0 1 0x71e [(0x71e, .bin .add .x10 .x0 .x2, 2)] c0b im0 []
    c0Sg_dec.2.1 hld0 hnt0 hnp0 rfl (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)).1
  have h0bpc : c0b.pc = 0x71e#32 := rfl
  have h0bx2 : c0b.regs.X2 = 0x0f90#32 := rfl
  simp only [evalBinOp4, getSReg, setSReg, BioRegs.get, BioRegs.set, h0bpc, h0bx2,
    BitVec.zero_add, show (0x71e#32 : BitVec 32) + 2#32 = 0x720#32 from by decide] at hexPro2
  have hexPro := hexPro1.trans hexPro2
  let c1 : BioCoreState := { c0b with pc := 0x720#32, regs := { c0b.regs with X10 := 0x0f90#32 } }
  have hJ1 := coreIoExec_jal4_tgt 0 0x720 .x1 (-1818) 2 0x722#32 0x6#32 c1 im0
    c0Sg_dec.2.2.1 (by decide) (by decide) hld0 hnt0 hnp0 rfl
  let c1b : BioCoreState := { setSReg c1 .x1 0x722#32 with pc := 0x6#32 }
  have ⟨c2, im1, hexZ8, hD0, hag01, hld1, hnt2, hnp2, hpc2, _, h2x2, _, _, _⟩ :=
    c0_zero8_exec c1b im0 hld0 hnt0 hnp0 rfl
      (by
        dsimp only [c1b, c1, c0b, setSReg, BioRegs.set]
        simp [coreStackBase])
      (by
        dsimp only [c1b, c1, c0b, setSReg, BioRegs.set]
        simp)
      (by
        dsimp only [c1b, c1, c0b, setSReg, BioRegs.set]
        simp)
  have hpc2' : c2.pc = 0x722#32 := by
    rw [hpc2]
    dsimp only [c1b, c1, c0b, setSReg, BioRegs.set]
    decide
  have hX1 : readWords im1 0x0fb0#32 8 = c0FinalX inp := by
    rw [readWords_eq_of_agreeOutside hag01 (by simp) (by simp)
      (.inr (by
              dsimp only [c1b, c1, c0b, setSReg, BioRegs.set]
              simp))]
    exact hX0
  have hE0Prep := coreIoExec_of_slBlock4 0 1 0x722 [(0x722, .imm .addi .x10 .x2 64, 2)] c2 im1 []
    c0Sg_dec.2.2.2.1 hld1 hnt2 hnp2 hpc2'
    (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hE0Prep
  rcases hE0Prep with ⟨hexE0Prep, _, _, _, _⟩
  have h2x2' : c2.regs.X2 = 0x0f90#32 := h2x2
  simp only [hpc2', h2x2', h64_64,
    show (0x722#32 : BitVec 32) + 2#32 = 0x724#32 from by decide,
    show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 from by decide] at hexE0Prep
  let c2b : BioCoreState :=
    { c2 with pc := 0x724#32, regs := { c2.regs with X2 := 0x0f90#32, X10 := 0x0fd0#32 } }
  have hJ2 := coreIoExec_jal4_tgt 0 0x724 .x1 (-276) 2 0x726#32 0x610#32 c2b im1
    c0Sg_dec.2.2.2.2.1 (by decide) (by decide) hld1 hnt2 hnp2 rfl
  let c2c : BioCoreState := { setSReg c2b .x1 0x726#32 with pc := 0x610#32 }
  have ⟨c3, im2, hexPopE0, hE0, hag12, hld2, hnt3, hnp3, hpc3, _, h3x2, _, _, _⟩ :=
    c0_pop_x16_exec c2c im1 inp.e0 hv.2.2.2.2.2.1 hld1 hnt2 hnp2 rfl
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        simp [coreStackBase])
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        simp)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        simp)
  have hpc3' : c3.pc = 0x726#32 := by
    rw [hpc3]
    dsimp only [c2c, c2b, setSReg, BioRegs.set]
    decide
  have h3x2' : c3.regs.X2 = 0x0f90#32 := h3x2
  have hIt := coreIoExec_of_slBlock4 0 2 0x726 c0SgIterInitOps c3 im2 []
    c0Sg_dec.2.2.2.2.2.1 hld2 hnt3 hnp3 hpc3' (by
      dsimp only [SLBlock4Pre, c0SgIterInitOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h3x2', h96_64]
      exact ⟨trivial, by simp [isCoreStackAddr, coreStackBase], trivial⟩)
  dsimp only [evalSLBlock4, c0SgIterInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hIt
  rcases hIt with ⟨hexIt, hld3, _, _, _⟩
  simp only [hpc3', h3x2', h20_64, h96_64, BitVec.zero_add,
    show (0x726#32 : BitVec 32) + 2#32 + 2#32 = 0x72a#32 from by decide] at hexIt hld3
  let im3 := im2.writeWord ((0x0f90#32 + 96#32).extractLsb' 2 10) 20#32
  let c3b : BioCoreState :=
    { c3 with pc := 0x72a#32, regs := { c3.regs with X2 := 0x0f90#32, X13 := 20#32 } }
  have hag23 : imemAgreeOutside im2 im3 (0x0ff0 / 4) (0x0ff0 / 4 + 1) := by
    intro w hw
    rw [readWord_writeWord_ite, beq_false_of_ne]
    · rfl
    · intro he
      have ht := congrArg BitVec.toNat he
      have hv0 : (((0x0f90#32 : BitVec 32) + 96#32).extractLsb' 2 10).toNat = 0x0ff0 / 4 := rfl
      omega
  have hD3 : readWords im3 0x0f90#32 8 = c0ZeroWords := by
    rw [readWords_eq_of_agreeOutside hag23 (by simp) (by simp) (.inl (by simp)),
        readWords_eq_of_agreeOutside hag12 (by simp) (by simp)
          (.inl (by
                  dsimp only [c2c, c2b, setSReg, BioRegs.set]
                  simp))]
    exact hD0
  have hX3 : readWords im3 0x0fb0#32 8 = c0FinalX inp := by
    rw [readWords_eq_of_agreeOutside hag23 (by simp) (by simp) (.inl (by simp)),
        readWords_eq_of_agreeOutside hag12 (by simp) (by simp)
          (.inl (by
                  dsimp only [c2c, c2b, setSReg, BioRegs.set]
                  simp))]
    exact hX1
  have hE3 : readWords im3 0x0fd0#32 8 = inp.e0 := by
    rw [readWords_eq_of_agreeOutside hag23 (by simp) (by simp) (.inl (by simp))]
    exact hE0
  have ⟨c4, im4, hexSgL, hD4, hX4, hld4, hnt4, hnp4, hpc4, h4x2, h4x10⟩ :=
    c0_sgLoop_exec inp.sgRounds
      (by
        rw [hv.2.2.2.2.2.2.1]
        decide)
      (by
        rw [hv.2.2.2.2.2.2.1]
        decide)
      hv.2.2.2.2.2.2.2.1 c3b im3
      (c0FinalX inp) c0ZeroWords inp.e0 hld3 hnt3 hnp3 rfl rfl hD3 hX3 hE3
      (by
        rw [hv.2.2.2.2.2.2.1]
        simp [im3, readWord_writeWord_ite])
  have hJ3 := coreIoExec_jal4_tgt 0 0x754 .x1 (-308) 2 0x756#32 0x620#32 c4 im4
    c0Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
    hld4 hnt4 hnp4 hpc4
  let c4b : BioCoreState := { setSReg c4 .x1 0x756#32 with pc := 0x620#32 }
  have hDLen : (c0FinalD inp).length = 8 := by
    unfold c0FinalD
    rw [← hD4, readWords_length]
  have ⟨c5, hexPushD, hnt5, hnp5, hpc5, _, h5x2, _, _, _⟩ :=
    c0_push_x18_exec c4b im4 (c0FinalD inp) hDLen hld4 hnt4 hnp4 rfl
      (by
        change c4.regs.X10.toNat + 32 ≤ 0x1000
        rw [h4x10]
        simp)
      (by
        change c4.regs.X10.toNat % 4 = 0
        rw [h4x10]
        simp)
      (by
        change readWords im4 c4.regs.X10 8 = _
        rw [h4x10]
        exact hD4)
  have hpc5' : c5.pc = 0x756#32 := by
    rw [hpc5]
    dsimp only [c4b, setSReg, BioRegs.set]
    decide
  have h5x2' : c5.regs.X2 = 0x0f90#32 := h5x2.trans h4x2
  have hP4 := (((((((hexPro.trans hJ1).trans hexZ8).trans hexE0Prep).trans hJ2).trans
    hexPopE0).trans hexIt).trans hexSgL).trans (hJ3.trans hexPushD)
  refine ⟨c5, im4, coreIoExec_cast_tr ?_ hP4, hX4, hld4, hnt5, hnp5, hpc5', h5x2'⟩
  have hAssoc : ∀ {α : Type} (a1 a1b a2 tZ a4 a5 tPop a6 tSg a8 tPD : List α),
      ((((((((a1 ++ a1b) ++ a2) ++ tZ) ++ a4) ++ a5) ++ tPop) ++ a6) ++ tSg) ++ (a8 ++ tPD) =
      (a1 ++ a1b ++ a2) ++ tZ ++ (a4 ++ a5) ++ tPop ++ a6 ++ tSg ++ a8 ++ tPD :=
    fun _ _ _ _ _ _ _ _ _ _ _ => by simp only [List.append_assoc]
  exact hAssoc [(0x71c#32, .pure)] [(0x71e#32, .pure)] [(0x720#32, .pure)] c0Zero8Tr
    [(0x722#32, .pure)] [(0x724#32, .pure)] (c0PopX16Tr inp.e0)
    [(0x726#32, .pure), (0x728#32, .pure)] (c0SgLoopTr inp.sgRounds c0ZeroWords inp.e0)
    [(0x754#32, .pure)] (c0PushX18Tr (c0FinalD inp))

private theorem c0_phase5_exec (c5 : BioCoreState) (im4 : Imem) (inp : C0RunInputs) (hv : inp.Valid)
    (hX4 : readWords im4 0x0fb0#32 8 = c0FinalX inp)
    (hld4 : coreImemLoaded 0 im4) (hnt5 : c5.trapped = false) (hnp5 : c5.pendingWb = none)
    (hpc5' : c5.pc = 0x756#32) (h5x2' : c5.regs.X2 = 0x0f90#32) :
    CoreIoExec 0
      ([(0x756#32, .pure), (0x758#32, .pure), (0x75a#32, .pure)] ++
       c0PopX16Tr inp.zInv ++ [(0x75c#32, .pure)] ++
       c0Mul032Tr ++ [(0x75e#32, .pure)] ++
       c0PushX18Tr (c0FinalAffX inp) ++ [(0x760#32, .pure)] ++
       c0WaitEv2Tr ++ [(0x762#32, .halt)])
      (fun c im => c = c5 ∧ im = im4)
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x762#32 ∧ coreImemLoaded 0 im) := by
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have hP5 := coreIoExec_of_slBlock4 0 2 0x756 c0Phase5PrepOps c5 im4 []
    c0P5_dec.1 hld4 hnt5 hnp5 hpc5'
    (by
      dsimp only [SLBlock4Pre, c0Phase5PrepOps, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0Phase5PrepOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hP5
  rcases hP5 with ⟨hexP5, _, _, _, _⟩
  simp only [hpc5', h5x2', h32_64,
    show (0x756#32 : BitVec 32) + 2#32 + 2#32 = 0x75a#32 from by decide,
    show (0x0f90#32 : BitVec 32) + 32#32 = 0x0fb0#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide] at hexP5
  let c5b : BioCoreState :=
    { c5 with pc := 0x75a#32, regs := { c5.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32 } }
  have hJ4 := coreIoExec_jal4_tgt 0 0x75a .x1 (-330) 2 0x75c#32 0x610#32 c5b im4
    c0P5_dec.2.1 (by decide) (by decide)
    hld4 hnt5 hnp5 rfl
  let c5c : BioCoreState := { setSReg c5b .x1 0x75c#32 with pc := 0x610#32 }
  have ⟨c6, im5, hexPopZ, hZ5, hag45, hld5, hnt6, hnp6, hpc6, _, h6x2, _, _, _⟩ :=
    c0_pop_x16_exec c5c im4 inp.zInv hv.2.2.2.2.2.2.2.2 hld4 hnt5 hnp5 rfl
      (by
        dsimp only [c5c, c5b, setSReg, BioRegs.set]
        simp [coreStackBase])
      (by
        dsimp only [c5c, c5b, setSReg, BioRegs.set]
        simp)
      (by
        dsimp only [c5c, c5b, setSReg, BioRegs.set]
        simp)
  have hpc6' : c6.pc = 0x75c#32 := by
    rw [hpc6]
    dsimp only [c5c, c5b, setSReg, BioRegs.set]
    decide
  have hX5 : readWords im5 0x0fb0#32 8 = c0FinalX inp := by
    rw [readWords_eq_of_agreeOutside hag45 (by simp) (by simp)
      (.inl (by
              dsimp only [c5c, c5b, setSReg, BioRegs.set]
              simp))]
    exact hX4
  have hJ5 := coreIoExec_jal4_tgt 0 0x75c .x1 (-302) 2 0x75e#32 0x62e#32 c6 im5
    c0P5_dec.2.2.1 (by decide) (by decide)
    hld5 hnt6 hnp6 hpc6'
  let c6b : BioCoreState := { setSReg c6 .x1 0x75e#32 with pc := 0x62e#32 }
  have ⟨c7, im6, hexMul, hAffX, _, hld6, hnt7, hnp7, hpc7, _, _, h7x10⟩ :=
    c0_mul_0_32_exec c6b im5 (c0FinalX inp) inp.zInv hld5 hnt6 hnp6 rfl h6x2 hX5 hZ5
  have hpc7' : c7.pc = 0x75e#32 := by
    rw [hpc7]
    dsimp only [c6b, setSReg, BioRegs.set]
    decide
  have hJ6 := coreIoExec_jal4_tgt 0 0x75e .x1 (-318) 2 0x760#32 0x620#32 c7 im6
    c0P5_dec.2.2.2.1 (by decide) (by decide)
    hld6 hnt7 hnp7 hpc7'
  let c7b : BioCoreState := { setSReg c7 .x1 0x760#32 with pc := 0x620#32 }
  have hAffLen : (c0FinalAffX inp).length = 8 := by
    unfold c0FinalAffX
    rw [← hAffX, readWords_length]
  have ⟨c8, hexPushX, hnt8, hnp8, hpc8, _, _, _, _, _⟩ :=
    c0_push_x18_exec c7b im6 (c0FinalAffX inp) hAffLen hld6 hnt7 hnp7 rfl
      (by
        change c7.regs.X10.toNat + 32 ≤ 0x1000
        rw [h7x10]
        simp)
      (by
        change c7.regs.X10.toNat % 4 = 0
        rw [h7x10]
        simp)
      (by
        change readWords im6 c7.regs.X10 8 = _
        rw [h7x10]
        exact hAffX)
  have hpc8' : c8.pc = 0x760#32 := by
    rw [hpc8]
    dsimp only [c7b, setSReg, BioRegs.set]
    decide
  have hJ7 := coreIoExec_jal4_tgt 0 0x760 .x1 (-286) 2 0x762#32 0x642#32 c8 im6
    c0P5_dec.2.2.2.2.1 (by decide) (by decide)
    hld6 hnt8 hnp8 hpc8'
  let c8b : BioCoreState := { setSReg c8 .x1 0x762#32 with pc := 0x642#32 }
  have hW2 := c0_wait_ev2_exec c8b im6 hld6 hnt8 hnp8 rfl
  have hHalt : CoreIoExec 0 [(0x762#32, .halt)]
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c8b with pc := c8b.regs.X1 &&& ~~~1#32
                         regs := { c8b.regs with X10 := 4#32, X11 := aggVal }
                         eventMask := 4#32 }) ∧ im = im6)
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x762#32 ∧ coreImemLoaded 0 im) := by
    refine (coreIoExec_exists_left (P := fun aggVal c im =>
        c = { c8b with pc := c8b.regs.X1 &&& ~~~1#32
                       regs := { c8b.regs with X10 := 4#32, X11 := aggVal }
                       eventMask := 4#32 } ∧ im = im6) fun aggVal => ?_).conseq
      (fun _ _ ⟨⟨a, hc⟩, hi⟩ => ⟨a, hc, hi⟩) (fun _ _ h => h)
    let c9 : BioCoreState :=
      { c8b with pc := c8b.regs.X1 &&& ~~~1#32
                 regs := { c8b.regs with X10 := 4#32, X11 := aggVal }
                 eventMask := 4#32 }
    have hpc9 : c9.pc = 0x762#32 := by
      dsimp only [c9, c8b, setSReg, BioRegs.set]
      decide
    have hH := coreIoExec_halt4 0 0x762 c9 im6
      c0P5_dec.2.2.2.2.2 hld6 hnt8 hnp8 hpc9
    exact hH.conseq (fun _ _ h => h) (by
      rintro c im ⟨rfl, rfl⟩
      exact ⟨by simp [CoreEndState], hpc9, hld6⟩)
  have hP5All := ((((((hexP5.trans hJ4).trans hexPopZ).trans hJ5).trans hexMul).trans hJ6).trans
    hexPushX).trans (hJ7.trans (hW2.trans hHalt))
  refine coreIoExec_cast_tr ?_ hP5All
  have hAssoc : ∀ {α : Type} (a1 a2 tPZ a3 tMul a4 tPX a5 tW2 a6 : List α),
      ((((((a1 ++ a2) ++ tPZ) ++ a3) ++ tMul) ++ a4) ++ tPX) ++ (a5 ++ (tW2 ++ a6)) =
      (a1 ++ a2) ++ tPZ ++ a3 ++ tMul ++ a4 ++ tPX ++ a5 ++ tW2 ++ a6 :=
    fun _ _ _ _ _ _ _ _ _ _ => by simp only [List.append_assoc]
  exact hAssoc [(0x756#32, .pure), (0x758#32, .pure)] [(0x75a#32, .pure)] (c0PopX16Tr inp.zInv)
    [(0x75c#32, .pure)] c0Mul032Tr [(0x75e#32, .pure)] (c0PushX18Tr (c0FinalAffX inp))
    [(0x760#32, .pure)] c0WaitEv2Tr [(0x762#32, .halt)]

private theorem c0_postLoop_exec (inp : C0RunInputs) (hv : inp.Valid) :
    CoreIoExec 0 (c0PostLoopTr inp)
      (C0PostCombState (c0FinalX inp))
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x762#32 ∧ coreImemLoaded 0 im) := by
  refine (coreIoExec_exists2_left (P := fun c0 im0 c im =>
      c = c0 ∧ im = im0 ∧ C0PostCombState (c0FinalX inp) c0 im0) fun c0 im0 => ?_).conseq
    (fun c im h => ⟨c, im, rfl, rfl, h⟩) (fun _ _ h => h)
  refine (coreIoExec_prop_left (PropA := C0PostCombState (c0FinalX inp) c0 im0)
      (P := fun c im => c = c0 ∧ im = im0) fun ⟨hX0, hld0, hnt0, hnp0, hpc0, hsp0⟩ => ?_).conseq
    (fun _ _ ⟨hc, hi, hs⟩ => ⟨hs, hc, hi⟩) (fun _ _ h => h)
  have ⟨c5, im4, hex4, hX4, hld4, hnt5, hnp5, hpc5, h5x2⟩ :=
    c0_phase4_exec c0 im0 inp hv hX0 hld0 hnt0 hnp0 hpc0 hsp0
  have hex5 := c0_phase5_exec c5 im4 inp hv hX4 hld4 hnt5 hnp5 hpc5 h5x2
  refine coreIoExec_cast_tr ?_ (hex4.trans hex5)
  unfold c0PostLoopTr
  have hAssoc : ∀ {α : Type} (p1 tZ p2 tP1 p3 tSg p4 tPD p5 tPZ p6 tMul p7 tPX p8 tW2 p9 : List α),
      (p1 ++ tZ ++ p2 ++ tP1 ++ p3 ++ tSg ++ p4 ++ tPD) ++
      (p5 ++ tPZ ++ p6 ++ tMul ++ p7 ++ tPX ++ p8 ++ tW2 ++ p9) =
      p1 ++ tZ ++ p2 ++ tP1 ++ p3 ++ tSg ++ p4 ++ tPD ++
      p5 ++ tPZ ++ p6 ++ tMul ++ p7 ++ tPX ++ p8 ++ tW2 ++ p9 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp only [List.append_assoc]
  exact hAssoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[expose] public section

/-! ## 6. Headline End-to-End Core 0 Driver Theorem (`c0_driver_exec`) -/

/-- **Full Instruction-by-Instruction Core 0 Driver (`c0_driver_exec`):**
Starting from any clean reset state (`pc = 0x0`, `trapped = false`, `pendingWb = none`,
`coreImemLoaded 0 im0`), `ed25519_4core_c0.S` executes the exact IO trace `c0FullTr inp`
through intentional BIO halt (`pc = 0x762`, `trapped = true`, `CoreEndState 0`), with:
- `0` `.host _` / `.readClk` / `.fifoPushAny` ops (`c0FullTr_no_readClk_or_any`),
- `NoQuantumAccess` and `NoGpioAccess` at every retired instruction,
- `coreImemLoaded 0` preserved through halt,
- secret-independent communication events (`c0FullTr_commEvents_ct`),
- exact PicoRV32 RTL-cycle balance (`26 + 455 == 481` cyc in `c0_addsub_ct`,
  `c0FullTr_picoRv32Cycles_ct`),
- PC-uniformity everywhere outside `c0_addsub_ct` (`c0FullTr_outsideAddSubCt_pcs_ct`), and
- identical data memory accesses on both branches of `c0_addsub_ct` and all stack slots,
  with `tbl_ymx` reads strictly within Core 0's private constant-latency local SRAM
  (`c0_addsub_ct_dataAddrs_ct`, `c0TblAddr_in_local_sram`). -/
theorem c0_driver_exec (c0 : BioCoreState) (im0 : Imem) (inp : C0RunInputs) (hv : inp.Valid)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0#32) :
    CoreIoExec 0 (c0FullTr inp)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x762#32 ∧ coreImemLoaded 0 im) := by
  have hPre := c0_preLoop_exec c0 im0 inp hv hload hnt hnp hpc
  have hLoop := c0_combLoop_exec inp.combRounds
    (by
      rw [hv.2.2.2.1]
      decide)
    (by
      rw [hv.2.2.2.1]
      decide)
    hv.2.2.2.2.1 (c0AfterJ21X inp)
  rw [hv.2.2.2.1] at hLoop
  have hPost := c0_postLoop_exec inp hv
  exact (hPre.trans hLoop).trans hPost

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
