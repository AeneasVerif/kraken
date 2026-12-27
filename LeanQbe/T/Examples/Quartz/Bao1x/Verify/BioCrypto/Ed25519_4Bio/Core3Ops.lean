/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedMulWrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.RodataCert
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 3 Subroutines (`Ed25519_4Bio.Core3Ops`)

Zero-Kraken-TCB `CoreIoExec` specifications for every Core 3 (`cid = 3`) subroutine:
- `c3_wait_ev` (`0x0006`), `sg_limb0` (`0x04ac`), `sg_update_fg` (`0x04e2`),
- `c3_pop_x19` (`0x054c`), `c3_pop_x16` (`0x055a`), `c3_push_x18` (`0x056c`),
- `c3_add_x18_x19` (`0x0588`), `c3_sub_pop_x19_push_x17` (`0x05e6`), `c3_madd_s1` (`0x0638`).
All Core 3 traces are 100% PC-uniform (zero secret-dependent branches).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)

@[expose] public section

/-! ## 1. Exact Core 3 Subroutine IO Traces (100% Secret-Independent PCs) -/

/-- Exact IO trace of `c3_wait_ev` (`0x0006 -> ret`). -/
def c3WaitEvTr (mask : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0x0006#32, .pure), (0x0008#32, .evWait mask),
   (0x000a#32, .evClr (mask.extractLsb' 0 24)), (0x000c#32, .pure)]

/-- Exact pure-PC trace of `sg_limb0` (`0x04ac -> ret`). -/
def sgLimb0Tr : List (BitVec 32 × BioIoOp) :=
  purePcs ([0x4ac, 0x4ae, 0x4b0, 0x4b4, 0x4b8, 0x4bc, 0x4c0, 0x4c2, 0x4c6, 0x4c8,
    0x4ca, 0x4cc, 0x4ce, 0x4d0, 0x4d4, 0x4d8, 0x4da, 0x4dc, 0x4de, 0x4e0].map (BitVec.ofNat 32))

/-- Exact pure-PC trace of `sg_update_fg` (`0x04e2 -> ret`) for `n` (`n ≥ 1`, `n + 1` limbs). -/
def sgUpdateFgTr (n : Nat) : List (BitVec 32 × BioIoOp) :=
  let macMid := [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a]
  let firstIter := [0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++ macMid ++ [0x52a, 0x52e,
    0x530]
  let midIter := [0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++ macMid ++
    [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]
  let lastIter := [0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x53e, 0x542, 0x546, 0x54a] ++ macMid ++
    [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]
  purePcs (([0x4e2, 0x4e4] ++ firstIter ++ (List.replicate (n - 1) midIter).flatten ++
    lastIter ++ [0x534, 0x536, 0x53a, 0x53c]).map (BitVec.ofNat 32))

/-- Exact IO trace of `c3_pop_x19` (`0x054c -> ret`, pops 8 words from FIFO3). -/
def c3PopX19Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x54c#32, .pure)] ++
  (xs.map fun v => [(0x54e#32, .fifoPop 3 v), (0x550#32, .pure), (0x552#32, .pure),
    (0x554#32, .pure), (0x556#32, .pure)]).flatten ++ [(0x558#32, .pure)]

/-- Exact IO trace of `c3_pop_x16` (`0x055a -> ret`, 2×-unrolled pop 8 words from FIFO0). -/
def c3PopX16Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    let pair (a b : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(0x55c#32, .fifoPop 0 a), (0x55e#32, .pure), (0x560#32, .fifoPop 0 b), (0x562#32, .pure),
       (0x564#32, .pure), (0x566#32, .pure), (0x568#32, .pure)]
    [(0x55a#32, .pure)] ++ pair x0 x1 ++ pair x2 x3 ++ pair x4 x5 ++ pair x6 x7 ++
      [(0x56a#32, .pure)]
  | _ => []

/-- Exact IO trace of `c3_push_x18` (`0x056c -> ret`, 4×-unrolled push 8 words to FIFO2). -/
def c3PushX18Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    let quad (a b c d : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(0x56e#32, .pure), (0x570#32, .fifoPush 2 a), (0x572#32, .pure), (0x574#32, .fifoPush 2 b),
       (0x576#32, .pure), (0x578#32, .fifoPush 2 c), (0x57a#32, .pure), (0x57c#32, .fifoPush 2 d),
       (0x57e#32, .pure), (0x580#32, .pure), (0x582#32, .pure)]
    [(0x56c#32, .pure)] ++ quad x0 x1 x2 x3 ++ quad x4 x5 x6 x7 ++ [(0x584#32, .pure)]
  | _ => []

/-- Exact IO trace of `c3_add_x18_x19` (`0x0588 -> ret`, limb-7-first pops X<-FIFO2, Y<-FIFO3). -/
def c3AddX18X19Tr (xs ys : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match xs, ys with
  | [x0, x1, x2, x3, x4, x5, x6, x7], [y0, y1, y2, y3, y4, y5, y6, y7] =>
    let step (pc : Nat) (x y : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(BitVec.ofNat 32 pc, .fifoPop 2 x), (BitVec.ofNat 32 (pc + 2), .fifoPop 3 y)] ++
      purePcs ([4, 6, 8, 12, 16, 18].map fun d => BitVec.ofNat 32 (pc + d))
    let tail := purePcs ([0x5d8, 0x5da, 0x5dc].map (BitVec.ofNat 32))
    [(0x588#32, .fifoPop 2 x7), (0x58a#32, .fifoPop 3 y7)] ++
    purePcs ([0x58c, 0x590, 0x594, 0x598, 0x59a, 0x59c, 0x5a0, 0x5a2, 0x5a4, 0x5a8, 0x5aa,
      0x5ac].map (BitVec.ofNat 32)) ++
    step 0x5c4 x0 y0 ++ tail ++
    step 0x5b0 x1 y1 ++ step 0x5c4 x2 y2 ++ tail ++
    step 0x5b0 x3 y3 ++ step 0x5c4 x4 y4 ++ tail ++
    step 0x5b0 x5 y5 ++ step 0x5c4 x6 y6 ++ tail ++
    purePcs ([0x5de, 0x5e0, 0x5e2, 0x5e4].map (BitVec.ofNat 32))
  | _, _ => []

/-- Exact IO trace of `c3_sub_pop_x19_push_x17` (`0x05e6 -> ret`, limb-7-first pops H'<-FIFO3,
pushes `E_neg = pfSub8 S H'` to FIFO1). -/
def c3SubPopX19PushX17Tr (sVals hVals : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match pfSub8 sVals hVals, hVals with
  | [e0, e1, e2, e3, e4, e5, e6, e7], [h0, h1, h2, h3, h4, h5, h6, h7] =>
    let step (h e : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(0x60c#32, .pure), (0x60e#32, .fifoPop 3 h)] ++
      purePcs ([0x610, 0x614, 0x616, 0x618, 0x61c, 0x61e].map (BitVec.ofNat 32)) ++
      [(0x620#32, .fifoPush 1 e)] ++
      purePcs ([0x622, 0x624, 0x626, 0x628, 0x62a].map (BitVec.ofNat 32))
    [(0x5e6#32, .pure), (0x5e8#32, .fifoPop 3 h7)] ++
    purePcs ([0x5ea, 0x5ee, 0x5f0, 0x5f2, 0x5f6, 0x5f8, 0x5fa, 0x5fc, 0x5fe, 0x602, 0x606,
      0x60a].map (BitVec.ofNat 32)) ++
    step h0 e0 ++ step h1 e1 ++ step h2 e2 ++ step h3 e3 ++ step h4 e4 ++ step h5 e5 ++
    step h6 e6 ++
    [(0x62c#32, .pure), (0x630#32, .pure), (0x632#32, .fifoPush 1 e7),
     (0x634#32, .pure), (0x636#32, .pure)]
  | _, _ => []

/-- Exact IO trace of `c3_madd_s1` (`0x0638 -> ret`, pops cmd<-FIFO3, mul T*tbl_2dxy, push
C->FIFO2). -/
def c3MaddS1Tr (cmd : BitVec 32) (cOut : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x638#32, .pure), (0x63a#32, .pure), (0x63e#32, .pure)] ++
  c3WaitEvTr 512#32 ++
  [(0x640#32, .fifoPop 3 cmd), (0x642#32, .pure), (0x646#32, .pure),
   (0x64a#32, .pure), (0x64c#32, .pure), (0x64e#32, .pure)] ++
  feMulTr 3 ++ [(0x650#32, .pure), (0x652#32, .pure)] ++ c3PushX18Tr cOut

end

/-! ## 2. `c3_wait_ev`, `sg_limb0`, and `sg_update_fg` -/

private theorem rvMulhsu_eq_bv32Mulhsu' (a b : BitVec 32) :
    Kraken.RISCV.rvMulhsu a b = bv32Mulhsu a b := rfl

private theorem rvMulh_eq_bv32Mulh' (a b : BitVec 32) :
    Kraken.RISCV.rvMulh a b = bv32Mulh a b := rfl

private noncomputable def sgLimb0AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4ac, .lw .x13 .x11 0, 2), (0x4ae, .lw .x14 .x12 0, 2),
   (0x4b0, .bin .mul .x15 .x8 .x13, 4), (0x4b4, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x4b8, .bin .mul .x13 .x9 .x14, 4), (0x4bc, .bin .mulhsu .x4 .x9 .x14, 4),
   (0x4c0, .bin .add .x15 .x15 .x13, 2), (0x4c2, .bin .sltu .x13 .x15 .x13, 4),
   (0x4c6, .bin .add .x3 .x3 .x4, 2), (0x4c8, .bin .add .x3 .x3 .x13, 2)]

private noncomputable def sgLimb0BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4ca, .imm .srli .x15 .x15 30, 2), (0x4cc, .lw .x13 .x11 4, 2),
   (0x4ce, .lw .x14 .x12 4, 2), (0x4d0, .bin .mul .x13 .x8 .x13, 4),
   (0x4d4, .bin .mul .x14 .x9 .x14, 4), (0x4d8, .bin .add .x13 .x13 .x14, 2),
   (0x4da, .bin .add .x13 .x13 .x3, 2), (0x4dc, .imm .slli .x13 .x13 2, 2),
   (0x4de, .bin .or .x13 .x13 .x15, 2)]

private noncomputable def sgFgInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4e2, .imm .addi .x5 .x0 0, 2), (0x4e4, .imm .addi .x7 .x0 (-1), 2)]

private noncomputable def sgFgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4e6, .lw .x13 .x11 0, 2), (0x4e8, .lw .x14 .x12 0, 2), (0x4ea, .bin .mul .x15 .x8 .x13, 4)]

private noncomputable def sgFgUOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4f2, .bin .mulhsu .x3 .x8 .x13, 4), (0x4f6, .bin .mul .x13 .x9 .x14, 4),
   (0x4fa, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgFgSOps : List (Nat × MiniOp4 × Nat) :=
  [(0x53e, .bin .mulh .x3 .x8 .x13, 4), (0x542, .bin .mul .x13 .x9 .x14, 4),
   (0x546, .bin .mulh .x4 .x9 .x14, 4)]

private noncomputable def sgFgMacAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4fe, .bin .add .x15 .x15 .x13, 2), (0x500, .imm .addi .x11 .x11 4, 2),
   (0x502, .bin .sltu .x13 .x15 .x13, 4), (0x506, .bin .add .x15 .x15 .x5, 2),
   (0x508, .imm .addi .x12 .x12 4, 2), (0x50a, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def sgFgMacBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x50e, .imm .srai .x5 .x5 31, 4), (0x512, .bin .add .x3 .x3 .x4, 2),
   (0x514, .bin .add .x5 .x5 .x3, 2), (0x516, .bin .add .x5 .x5 .x13, 2),
   (0x518, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def sgFgStoreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x51e, .imm .slli .x13 .x15 2, 4), (0x522, .bin .or .x13 .x13 .x7, 4),
   (0x526, .sw .x13 .x10 0, 2), (0x528, .imm .addi .x10 .x10 4, 2)]

private noncomputable def sgFgNextOps : List (Nat × MiniOp4 × Nat) :=
  [(0x52a, .imm .srli .x7 .x15 30, 4), (0x52e, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def sgFgEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x534, .imm .slli .x5 .x5 2, 2), (0x536, .bin .or .x15 .x7 .x5, 4),
   (0x53a, .sw .x15 .x10 0, 2)]

set_option maxRecDepth 4000 in
private theorem c3Sg_dec :
    decodeSLBlock4 3 0x006 1 = some [(0x006, .bin .add .x27 .x0 .x10, 2)] ∧
    checkEvWait4At 3 0x008 .x11 2 = true ∧
    decodeSLBlock4 3 0x00a 1 = some [(0x00a, .evClr .x10, 2)] ∧
    checkJalr4At 3 0x00c .x1 = true ∧
    decodeSLBlock4 3 0x4ac 10 = some sgLimb0AOps ∧
    decodeSLBlock4 3 0x4ca 9 = some sgLimb0BOps ∧
    checkJalr4At 3 0x4e0 .x1 = true ∧
    decodeSLBlock4 3 0x4e2 2 = some sgFgInitOps ∧
    decodeSLBlock4 3 0x4e6 3 = some sgFgHeadOps ∧
    checkBranch4At 3 0x4ee 0 .x6 .x0 80 4 = true ∧
    decodeSLBlock4 3 0x4f2 3 = some sgFgUOps ∧
    decodeSLBlock4 3 0x53e 3 = some sgFgSOps ∧
    checkJal4At 3 0x54a .x0 (-76) 2 = true ∧
    decodeSLBlock4 3 0x4fe 6 = some sgFgMacAOps ∧
    decodeSLBlock4 3 0x50e 5 = some sgFgMacBOps ∧
    checkBranch4At 3 0x51a 2 .x7 .x0 16 4 = true ∧
    decodeSLBlock4 3 0x51e 4 = some sgFgStoreOps ∧
    decodeSLBlock4 3 0x52a 2 = some sgFgNextOps ∧
    checkBranch4At 3 0x530 3 .x6 .x0 (-74) 4 = true ∧
    decodeSLBlock4 3 0x534 3 = some sgFgEndOps ∧
    checkJalr4At 3 0x53c .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl⟩

public section

/-- **Core 3 `c3_wait_ev` (`0x0006 -> ret`):** waits on nonzero `mask = a0 (X10)` and clears it. -/
theorem c3_wait_ev_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0006#32) (hmask : c0.regs.X10 ≠ 0#32) :
    CoreIoExec 3 (c3WaitEvTr c0.regs.X10)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => ∃ v : BitVec 32,
        c = { c0 with
          pc := c0.regs.X1 &&& ~~~1#32
          regs := { c0.regs with X11 := v }
          eventMask := c0.regs.X10 } ∧ im = im0) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hmask ⊢
  subst tr; subst pw; subst pc'
  have h1 := coreIoExec_of_slBlock4 3 1 0x006 [(0x006, .bin .add .x27 .x0 .x10, 2)]
    ⟨0x0006#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] c3Sg_dec.1 hload rfl rfl rfl (by
       dsimp only [SLBlock4Pre, Mini4Pre]
       trivial)
  dsimp only [evalSLBlock4, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at h1
  rcases h1 with ⟨he1, _, _, _, _⟩
  simp only [BitVec.zero_add, show (0x0006#32 : BitVec 32) + 2#32 = 0x0008#32 from by decide] at he1
  let c1' : BioCoreState :=
    ⟨0x0008#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, x10, false, none⟩
  have hW := coreIoExec_evWait4 3 0x008 .x11 2 0x000a#32 c1' im0 c3Sg_dec.2.1 (by decide)
    hmask hload rfl rfl rfl
  have hTail : ∀ v : BitVec 32,
      CoreIoExec 3 [(0x000a#32, .evClr (x10.extractLsb' 0 24)), (0x000c#32, .pure)]
        (fun c im => c = { setSReg c1' .x11 v with pc := 0x000a#32 } ∧ im = im0)
        (fun c im => ∃ v' : BitVec 32,
          c = ⟨x1 &&& ~~~1#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, v', x12, x13, x14, x15⟩,
            gm, x10, false, none⟩ ∧ im = im0) := by
    intro v
    let cv : BioCoreState :=
      ⟨0x000a#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, v, x12, x13, x14, x15⟩,
       gm, x10, false, none⟩
    have hC := coreIoExec_of_slBlock4 3 1 0x00a [(0x00a, .evClr .x10, 2)] cv im0 []
      c3Sg_dec.2.2.1 hload rfl rfl rfl (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set, cv] at hC
    rcases hC with ⟨heC, _, _, _, _⟩
    simp only [show (0x000a#32 : BitVec 32) + 2#32 = 0x000c#32 from by decide] at heC
    let cv2 : BioCoreState := { cv with pc := 0x000c#32 }
    have hR := coreIoExec_jalr4 3 0x00c .x1 cv2 im0 c3Sg_dec.2.2.2.1 hload rfl rfl rfl
    exact (heC.trans hR).conseq
      (fun c im ⟨hc, him⟩ => ⟨by simpa only [setSReg, BioRegs.set, c1', cv] using hc, him⟩)
      (fun c im ⟨hc, him⟩ => ⟨v, hc, him⟩)
  exact (he1.trans hW).trans ((coreIoExec_exists_left hTail).conseq
    (fun _ _ ⟨⟨a, hc⟩, hm⟩ => ⟨a, hc, hm⟩) (fun _ _ h => h))

/-- **Core 3 `sg_limb0` (`0x04ac -> ret`):** computes `a3 = sgLimb0 u v f0 f1 g0 g1`
preserving `s0 (X8)`, `s1 (X9)`, `a1 (X11)`, `a2 (X12)`, `sp (X2)`, `ra (X1)`, and `im0`. -/
theorem sg_limb0_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x04ac#32)
    (hfHi : c0.regs.X11.toNat + 8 ≤ 0x1000) (hfAl : c0.regs.X11.toNat % 4 = 0)
    (hgHi : c0.regs.X12.toNat + 8 ≤ 0x1000) (hgAl : c0.regs.X12.toNat % 4 = 0) :
    let f0 := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let f1 := im0.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10)
    let g0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let g1 := im0.readWord ((c0.regs.X12 + 4#32).extractLsb' 2 10)
    ∃ c1 : BioCoreState,
      CoreIoExec 3 sgLimb0Tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = c0.regs.X1 &&& ~~~1#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X13 = sgLimb0 c0.regs.X8 c0.regs.X9 f0 f1 g0 g1 := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, x5, x6, x7, u, v, x10, fp, gp_, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hfHi hfAl hgHi hgAl ⊢
  subst tr; subst pw; subst pc'
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hA := coreIoExec_of_slBlock4 3 10 0x4ac sgLimb0AOps
    ⟨0x4ac#32, ⟨x1, sp, x3, x4, x5, x6, x7, u, v, x10, fp, gp_, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] c3Sg_dec.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgLimb0AOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      simp only [h0, BitVec.add_zero]
      exact ⟨by
          simpa [BitVec.add_zero] using isLocalWordAddr_add (p := fp) (k := 0)
            (by omega) hfAl (by decide),
        by
          simpa [BitVec.add_zero] using isLocalWordAddr_add (p := gp_) (k := 0)
            (by omega) hgAl (by decide),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, sgLimb0AOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA
  rcases hA with ⟨heA, _, _, _, _⟩
  simp only [h0, BitVec.add_zero, rvMulhsu_eq_bv32Mulhsu',
    show (0x4ac#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 4#32 + 2#32 +
      2#32 = 0x4ca#32 from by decide] at heA
  let f0 := im0.readWord (fp.extractLsb' 2 10)
  let g0 := im0.readWord (gp_.extractLsb' 2 10)
  let lo0 := u * f0 + v * g0
  let c0' : BitVec 32 := if lo0.ult (v * g0) then 1#32 else 0#32
  let hi0 := bv32Mulhsu u f0 + bv32Mulhsu v g0 + c0'
  let cA : BioCoreState :=
    ⟨0x4ca#32, ⟨x1, sp, hi0, bv32Mulhsu v g0, x5, x6, x7, u, v, x10, fp, gp_, c0', g0, lo0⟩,
     gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 3 9 0x4ca sgLimb0BOps cA im0 [] c3Sg_dec.2.2.2.2.2.1 hload
    rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgLimb0BOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA]
      rw [h4]
      exact ⟨trivial, isLocalWordAddr_add (by omega) hfAl (by decide),
        isLocalWordAddr_add (by omega) hgAl (by decide), trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, sgLimb0BOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨heB, _, _, _, _⟩
  simp only [h4, show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    show (0x4ca#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x4e0#32 from by decide] at heB
  let f1 := im0.readWord ((fp + 4#32).extractLsb' 2 10)
  let g1 := im0.readWord ((gp_ + 4#32).extractLsb' 2 10)
  let res := ((u * f1 + v * g1 + hi0) <<< 2) ||| lo0.ushiftRight 30
  let cB : BioCoreState :=
    ⟨0x4e0#32, ⟨x1, sp, hi0, bv32Mulhsu v g0, x5, x6, x7, u, v, x10, fp, gp_, res, v * g1,
      lo0.ushiftRight 30⟩, gm, em, false, none⟩
  have hR := coreIoExec_jalr4 3 0x4e0 .x1 cB im0 c3Sg_dec.2.2.2.2.2.2.1 hload rfl rfl rfl
  have hFull := (heA.trans heB).trans hR
  exact ⟨_, hFull, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

set_option maxRecDepth 4000 in
private theorem sgFgIter_exec (c0 : BioCoreState) (im0 : Imem) (cnt : Nat) (isFirst : Bool)
    (hcntLe : cnt ≤ 8) (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x4e6#32)
    (hcnt : c0.regs.X6 = BitVec.ofNat 32 cnt)
    (hFirst : isFirst = true → c0.regs.X7 = 0xffffffff#32)
    (hNotFirst : isFirst = false → c0.regs.X7.toNat < 4)
    (hf : isLocalWordAddr c0.regs.X11) (hg : isLocalWordAddr c0.regs.X12)
    (ho : isFirst = false → isCoreStackAddr 3 c0.regs.X10) :
    let fi := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let gi := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let st := if cnt = 0 then sgMacS c0.regs.X8 c0.regs.X9 fi gi c0.regs.X5
      else sgMacU c0.regs.X8 c0.regs.X9 fi gi c0.regs.X5
    let macMid := [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518,
      0x51a]
    let pcs := [0x4e6, 0x4e8, 0x4ea, 0x4ee] ++
      (if cnt = 0 then [0x53e, 0x542, 0x546, 0x54a] else [0x4f2, 0x4f6, 0x4fa]) ++ macMid ++
      (if isFirst then [] else [0x51e, 0x522, 0x526, 0x528]) ++ [0x52a, 0x52e, 0x530]
    let im1 := if isFirst then im0
      else im0.writeWord (c0.regs.X10.extractLsb' 2 10) ((st.1 <<< 2) ||| c0.regs.X7)
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs (pcs.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if cnt = 0 then 0x534#32 else 0x4e6#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X6 = BitVec.ofNat 32 cnt + 0xffffffff#32 ∧
      c1.regs.X7 = st.1.ushiftRight 30 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X10 = (if isFirst then c0.regs.X10 else c0.regs.X10 + 4#32) ∧
      c1.regs.X11 = c0.regs.X11 + 4#32 ∧ c1.regs.X12 = c0.regs.X12 + 4#32 ∧
      c1.regs.X15 = st.1 := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, acc, x6, prev, u, v, outP, fp, gp_, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hcnt hFirst hNotFirst hf hg ho ⊢
  subst tr; subst pw; subst pc'; subst x6
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hH := coreIoExec_of_slBlock4 3 3 0x4e6 sgFgHeadOps
    ⟨0x4e6#32, ⟨x1, sp, x3, x4, acc, BitVec.ofNat 32 cnt, prev, u, v, outP, fp, gp_, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] c3Sg_dec.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgFgHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      simp only [h0, BitVec.add_zero]
      exact ⟨hf, hg, trivial, trivial⟩)
  dsimp only [evalSLBlock4, sgFgHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hH
  rcases hH with ⟨heH, _, _, _, _⟩
  simp only [h0, BitVec.add_zero,
    show (0x4e6#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x4ee#32 from by decide] at heH
  let fi := im0.readWord (fp.extractLsb' 2 10)
  let gi := im0.readWord (gp_.extractLsb' 2 10)
  let cH : BioCoreState :=
    ⟨0x4ee#32, ⟨x1, sp, x3, x4, acc, BitVec.ofNat 32 cnt, prev, u, v, outP, fp, gp_, fi, gi,
      u * fi⟩,
     gm, em, false, none⟩
  have hBr0 := coreIoExec_branch4_tgt 3 0x4ee 0 .x6 .x0 80 4 0x53e#32 0x4f2#32 cH im0
    c3Sg_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload rfl rfl rfl
  have hcntZero : (BitVec.ofNat 32 cnt == 0#32) = decide (cnt = 0) := by
    have hcc : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨
      cnt = 7 ∨ cnt = 8 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- Branch on `cnt = 0` (`sgFgSOps` + `j 0x4fe`) vs `cnt ≠ 0` (`sgFgUOps`)
  let hProd := if cnt = 0 then (bv32Mulh u fi, bv32Mulh v gi) else (bv32Mulhsu u fi,
    bv32Mulhsu v gi)
  let cM0 : BioCoreState :=
    ⟨0x4fe#32, ⟨x1, sp, hProd.1, hProd.2, acc, BitVec.ofNat 32 cnt, prev, u, v, outP, fp, gp_,
      v * gi, gi, u * fi⟩, gm, em, false, none⟩
  have hMidBranch : CoreIoExec 3 (purePcs (([0x4ee] ++ if cnt = 0 then [0x53e, 0x542, 0x546, 0x54a]
      else [0x4f2, 0x4f6, 0x4fa]).map (BitVec.ofNat 32)))
      (fun c im => c = cH ∧ im = im0) (fun c im => c = cM0 ∧ im = im0) := by
    by_cases hz : cnt = 0
    · subst hz
      simp only [getSReg, BioRegs.get, cH, hcntZero, decide_true, ↓reduceIte] at hBr0
      have hS := coreIoExec_of_slBlock4 3 3 0x53e sgFgSOps { cH with pc := 0x53e#32 } im0 []
        c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, sgFgSOps, Mini4Pre, execMini4]; trivial)
      dsimp only [evalSLBlock4, sgFgSOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cH] at hS
      rcases hS with ⟨heS, _, _, _, _⟩
      simp only [rvMulh_eq_bv32Mulh',
        show (0x53e#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x54a#32 from by decide] at heS
      have hJ := coreIoExec_jal4_tgt 3 0x54a .x0 (-76) 2 0x54c#32 0x4fe#32
        { cM0 with pc := 0x54a#32 } im0 c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hload rfl rfl rfl
      dsimp only [setSReg, cM0, hProd] at hJ ⊢
      exact (hBr0.trans (heS.trans hJ))
    · simp only [getSReg, BioRegs.get, cH, hcntZero, hz, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hBr0
      have hU := coreIoExec_of_slBlock4 3 3 0x4f2 sgFgUOps { cH with pc := 0x4f2#32 } im0 []
        c3Sg_dec.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, sgFgUOps, Mini4Pre, execMini4]; trivial)
      dsimp only [evalSLBlock4, sgFgUOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cH] at hU
      rcases hU with ⟨heU, _, _, _, _⟩
      simp only [rvMulhsu_eq_bv32Mulhsu',
        show (0x4f2#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x4fe#32 from by decide] at heU
      simpa only [hz, ↓reduceIte, hProd, cM0, purePcs, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append] using hBr0.trans heU
  -- Common MAC body (0x4fe..0x518) + bltz t2, 0x52a (0x51a)
  have hMA := coreIoExec_of_slBlock4 3 6 0x4fe sgFgMacAOps cM0 im0 []
    c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgFgMacAOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgFgMacAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cM0] at hMA
  rcases hMA with ⟨heMA, _, _, _, _⟩
  simp only [h4, show (0x4fe#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
    0x50e#32 from by decide] at heMA
  let s1 := u * fi + v * gi
  let k1 : BitVec 32 := if s1.ult (v * gi) then 1#32 else 0#32
  let s2 := s1 + acc
  let k2 : BitVec 32 := if s2.ult acc then 1#32 else 0#32
  let cM1 : BioCoreState :=
    ⟨0x50e#32, ⟨x1, sp, hProd.1, hProd.2, acc, BitVec.ofNat 32 cnt, prev, u, v, outP,
      fp + 4#32, gp_ + 4#32, k1, k2, s2⟩, gm, em, false, none⟩
  have hMB := coreIoExec_of_slBlock4 3 5 0x50e sgFgMacBOps cM1 im0 []
    c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgFgMacBOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgFgMacBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cM1] at hMB
  rcases hMB with ⟨heMB, _, _, _, _⟩
  simp only [show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0x50e#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x51a#32 from by decide] at heMB
  let acc' := acc.sshiftRight 31 + (hProd.1 + hProd.2) + k1 + k2
  let cM2 : BioCoreState :=
    ⟨0x51a#32, ⟨x1, sp, hProd.1 + hProd.2, hProd.2, acc', BitVec.ofNat 32 cnt, prev, u, v, outP,
      fp + 4#32, gp_ + 4#32, k1, k2, s2⟩, gm, em, false, none⟩
  have hBr1 := coreIoExec_branch4_tgt 3 0x51a 2 .x7 .x0 16 4 0x52a#32 0x51e#32 cM2 im0
    c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload rfl rfl rfl
  -- Store block (skipped if isFirst) + next block (0x52a..0x530)
  let im1 := if isFirst then im0 else im0.writeWord (outP.extractLsb' 2 10) ((s2 <<< 2) ||| prev)
  let cPreN : BioCoreState :=
    ⟨0x52a#32, ⟨x1, sp, hProd.1 + hProd.2, hProd.2, acc', BitVec.ofNat 32 cnt, prev, u, v,
      if isFirst then outP else outP + 4#32, fp + 4#32, gp_ + 4#32,
      if isFirst then k1 else (s2 <<< 2) ||| prev, k2, s2⟩, gm, em, false, none⟩
  have hStore : CoreIoExec 3 (purePcs (([0x51a] ++ if isFirst then [] else [0x51e, 0x522, 0x526,
    0x528]).map (BitVec.ofNat 32)))
      (fun c im => c = cM2 ∧ im = im0) (fun c im => c = cPreN ∧ im = im1) ∧
      coreImemLoaded 3 im1 := by
    cases isFirst
    · have hlt0 : prev.slt 0#32 = false := by
        have hlt := hNotFirst rfl
        simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond,
          show (0#32 : BitVec 32).toNat = 0 from rfl,
          decide_eq_false_iff_not]; omega
      simp only [getSReg, BioRegs.get, cM2, hlt0, Bool.false_eq_true, ↓reduceIte] at hBr1
      have hSt := coreIoExec_of_slBlock4 3 4 0x51e sgFgStoreOps { cM2 with pc := 0x51e#32 } im0 []
        c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, sgFgStoreOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, cM2]
          simp only [h0, BitVec.add_zero]
          exact ⟨trivial, trivial, ho rfl, trivial, trivial⟩)
      dsimp only [evalSLBlock4, sgFgStoreOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cM2] at hSt
      rcases hSt with ⟨heSt, hld1, _, _, _⟩
      simp only [h0, h4, BitVec.add_zero, show (2 : Int64).toBitVec.toNat = 2 from rfl,
        show (0x51e#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 =
          0x52a#32 from by decide] at heSt hld1
      exact ⟨hBr1.trans heSt, hld1⟩
    · have hlt1 : prev.slt 0#32 = true := by rw [hFirst rfl]; decide
      simp only [getSReg, BioRegs.get, cM2, hlt1, ↓reduceIte] at hBr1
      exact ⟨hBr1, hload⟩
  have hN := coreIoExec_of_slBlock4 3 2 0x52a sgFgNextOps cPreN im1 []
    c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hStore.2 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgFgNextOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgFgNextOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cPreN] at hN
  rcases hN with ⟨heN, _, _, _, _⟩
  simp only [hm1, show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (0x52a#32 : BitVec 32) + 4#32 + 2#32 = 0x530#32 from by decide] at heN
  let cN : BioCoreState :=
    { cPreN with
      pc := 0x530#32
      regs :=
        { cPreN.regs with
          X6 := BitVec.ofNat 32 cnt + 0xffffffff#32, X7 := s2.ushiftRight 30 } }
  have hBr2 := coreIoExec_branch4_tgt 3 0x530 3 .x6 .x0 (-74) 4 0x4e6#32 0x534#32 cN im1
    c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hStore.2 rfl rfl rfl
  have hge0 : (!(BitVec.ofNat 32 cnt + 0xffffffff#32).slt 0#32) = decide (cnt ≠ 0) := by
    have hcc : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨
      cnt = 7 ∨ cnt = 8 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpcFin : (if (!(getSReg cN .x6).slt (getSReg cN .x0)) = true then 0x4e6#32 else 0x534#32) =
      (if cnt = 0 then 0x534#32 else 0x4e6#32) := by
    change (if (!(BitVec.ofNat 32 cnt + 0xffffffff#32).slt 0#32) =
      true then 0x4e6#32 else 0x534#32) = _
    rw [hge0]; by_cases hz : cnt = 0 <;> simp [hz]
  have hFull :=
    (((heH.trans hMidBranch).trans (heMA.trans heMB)).trans hStore.1).trans (heN.trans hBr2)
  have hstEq : (s2, acc') = if cnt = 0 then sgMacS u v fi gi acc else sgMacU u v fi gi acc := by
    by_cases hz : cnt = 0 <;> (simp only [hz, ↓reduceIte, s2, acc', s1, k1, k2, hProd]; rfl)
  have htr : ((([(0x4e6#32, BioIoOp.pure), (0x4e8#32, .pure), (0x4ea#32, .pure)] ++
      purePcs (([0x4ee] ++ if cnt = 0 then [0x53e, 0x542, 0x546, 0x54a] else [0x4f2, 0x4f6,
        0x4fa]).map (BitVec.ofNat 32))) ++
      ([(0x4fe#32, .pure), (0x500#32, .pure), (0x502#32, .pure), (0x506#32, .pure),
        (0x508#32, .pure), (0x50a#32, .pure)] ++
       [(0x50e#32, .pure), (0x512#32, .pure), (0x514#32, .pure), (0x516#32, .pure),
         (0x518#32, .pure)])) ++
      purePcs (([0x51a] ++ if isFirst then [] else [0x51e, 0x522, 0x526,
        0x528]).map (BitVec.ofNat 32))) ++
      ([(0x52a#32, .pure), (0x52e#32, .pure)] ++ [(0x530#32, .pure)]) =
      purePcs (([0x4e6, 0x4e8, 0x4ea, 0x4ee] ++
        (if cnt = 0 then [0x53e, 0x542, 0x546, 0x54a] else [0x4f2, 0x4f6, 0x4fa]) ++
        [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
        (if isFirst then [] else [0x51e, 0x522, 0x526, 0x528]) ++ [0x52a, 0x52e,
          0x530]).map (BitVec.ofNat 32)) := by
    by_cases hz : cnt = 0 <;> cases isFirst <;>
      (simp only [hz, Bool.false_eq_true, ↓reduceIte]; rfl)
  rw [htr] at hFull
  have hs1 : s2 = (if cnt = 0 then sgMacS u v fi gi acc else sgMacU u v fi gi acc).1 :=
    congrArg Prod.fst hstEq
  have hs2 : acc' = (if cnt = 0 then sgMacS u v fi gi acc else sgMacU u v fi gi acc).2 :=
    congrArg Prod.snd hstEq
  let cFin : BioCoreState :=
    { cN with pc := if (!(getSReg cN .x6).slt (getSReg cN .x0)) = true then 0x4e6#32 else 0x534#32 }
  refine ⟨cFin, ?_, ?_, rfl, rfl, by dsimp only [cFin]; exact hpcFin, rfl, rfl, hs2, rfl,
    congrArg (·.ushiftRight 30) hs1, rfl, rfl, rfl, rfl, rfl, hs1⟩
  · rw [← hs1]; exact hFull
  · rw [← hs1]; exact hStore.2

private theorem sgFgLoop_exec (u v out0 fp0 gp0 : BitVec 32) (n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hOLo : coreStackBase 3 ≤ out0.toNat) (hOHi : out0.toNat + 4 * (n + 1) ≤ 0x1000)
    (hOAl : out0.toNat % 4 = 0)
    (hfHi : fp0.toNat + 4 * (n + 1) ≤ 0x1000) (hfAl : fp0.toNat % 4 = 0)
    (hgHi : gp0.toNat + 4 * (n + 1) ≤ 0x1000) (hgAl : gp0.toNat % 4 = 0)
    (hAliasF : out0 = fp0 ∨ out0.toNat + 4 * (n + 1) ≤ fp0.toNat ∨
      fp0.toNat + 4 * (n + 1) ≤ out0.toNat)
    (hAliasG : out0 = gp0 ∨ out0.toNat + 4 * (n + 1) ≤ gp0.toNat ∨
      gp0.toNat + 4 * (n + 1) ≤ out0.toNat)
    (k : Nat) (hkLe : k ≤ n - 1) (c0 : BioCoreState) (im0 : Imem) (prev acc : BitVec 32)
    (fs gs : List (BitVec 32)) (hfl : fs.length = k + 1) (hgl : gs.length = k + 1)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x4e6#32) (hacc : c0.regs.X5 = acc) (hcnt : c0.regs.X6 = BitVec.ofNat 32 k)
    (hprev : c0.regs.X7 = prev.ushiftRight 30) (hu : c0.regs.X8 = u) (hv : c0.regs.X9 = v)
    (h10 : c0.regs.X10 = out0 + BitVec.ofNat 32 (4 * (n - 1 - k)))
    (h11 : c0.regs.X11 = fp0 + BitVec.ofNat 32 (4 * (n - k)))
    (h12 : c0.regs.X12 = gp0 + BitVec.ofNat 32 (4 * (n - k)))
    (hrF : readWords im0 (fp0 + BitVec.ofNat 32 (4 * (n - k))) (k + 1) = fs)
    (hrG : readWords im0 (gp0 + BitVec.ofNat 32 (4 * (n - k))) (k + 1) = gs) :
    let macMid := [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518,
      0x51a]
    let midIter := [0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++ macMid ++
      [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]
    let lastIter := [0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x53e, 0x542, 0x546, 0x54a] ++ macMid ++
      [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]
    let outL := sgFgLoop u v fs gs prev acc
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 (purePcs (((List.replicate k midIter).flatten ++ lastIter ++
        [0x534, 0x536, 0x53a, 0x53c]).map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (out0 + BitVec.ofNat 32 (4 * (n - 1 - k))) (k + 2) = outL ∧
      imemAgreeOutside im0 imF (out0.toNat / 4 + (n - 1 - k)) (out0.toNat / 4 + (n + 1)) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X15 = outL.getLastD 0#32 := by
  induction k generalizing c0 im0 prev acc fs gs with
  | zero =>
    rcases fs with _ | ⟨fn, _ | _⟩ <;> try simp at hfl
    rcases gs with _ | ⟨gn, _ | _⟩ <;> try simp at hgl
    have hprevLt : c0.regs.X7.toNat < 4 := by
      rw [hprev]; simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      have := prev.isLt; omega
    have hIt := sgFgIter_exec c0 im0 0 false (by omega) hload hnt hnp hpc hcnt
      (fun h => by cases h) (fun _ => hprevLt)
      (by rw [h11]; exact isLocalWordAddr_add (by omega) hfAl (by omega))
      (by rw [h12]; exact isLocalWordAddr_add (by omega) hgAl (by omega))
      (fun _ => by rw [h10]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by omega))
    rcases hIt with ⟨c1, he1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, _, h1x7, _, _, h1x10, _, _,
      _⟩
    have hfn : im0.readWord (c0.regs.X11.extractLsb' 2 10) = fn := by
      rw [h11]; simp only [readWords, List.cons.injEq] at hrF; exact hrF.1
    have hgn : im0.readWord (c0.regs.X12.extractLsb' 2 10) = gn := by
      rw [h12]; simp only [readWords, List.cons.injEq] at hrG; exact hrG.1
    simp only [↓reduceIte, Bool.false_eq_true, hfn, hgn, hu, hv, hacc, hprev,
      h10] at he1 hld1 hpc1 h1x5 h1x7 h1x10
    rcases hms : sgMacS u v fn gn acc with ⟨a5, acc'⟩
    simp only [hms] at he1 hld1 h1x5 h1x7
    have hEnd := coreIoExec_of_slBlock4 3 3 0x534 sgFgEndOps c1 _ []
      c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt1 hnp1 hpc1 (by
        dsimp only [SLBlock4Pre, sgFgEndOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h1x10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide, BitVec.add_zero,
          BitVec.add_assoc, show BitVec.ofNat 32 (4 * (n - 1 - 0)) + 4#32 =
            BitVec.ofNat 32 (4 * n) from by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
        exact ⟨trivial, trivial, isCoreStackAddr_add hOLo (by omega) hOAl (by omega), trivial⟩)
    dsimp only [evalSLBlock4, sgFgEndOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hEnd
    rcases hEnd with ⟨heEnd, hld2, _, _, _⟩
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have haddN : out0 + BitVec.ofNat 32 (4 * (n - 1 - 0)) + 4#32 = out0 + BitVec.ofNat 32 (4 * n) :=
      by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    let wLast := a5.ushiftRight 30 ||| (acc' <<< 2)
    have hacc2 : c1.regs.X5 <<< 2 = acc' <<< 2 := by rw [h1x5]
    have hwLast : c1.regs.X7 ||| (c1.regs.X5 <<< 2) = wLast := by rw [h1x7, h1x5]
    have haddrN : c1.regs.X10 + 0#32 = out0 + BitVec.ofNat 32 (4 * n) := by
      rw [BitVec.add_zero, h1x10, haddN]
    simp only [h0_64, show (2 : Int64).toBitVec.toNat = 2 from rfl, haddrN, hpc1,
      show (0x534#32 : BitVec 32) + 2#32 + 4#32 + 2#32 = 0x53c#32 from by decide] at heEnd hld2
    rw [hwLast] at heEnd hld2; rw [hacc2] at heEnd
    let im1 := im0.writeWord ((out0 + BitVec.ofNat 32 (4 * (n - 1 - 0))).extractLsb' 2 10)
      ((a5 <<< 2) ||| prev.ushiftRight 30)
    let im2 := im1.writeWord ((out0 + BitVec.ofNat 32 (4 * n)).extractLsb' 2 10) wLast
    let cPre : BioCoreState :=
      { c1 with pc := 0x53c#32, regs := { c1.regs with X5 := acc' <<< 2, X15 := wLast } }
    have heEnd' : CoreIoExec 3 [(0x534#32, .pure), (0x536#32, .pure), (0x53a#32, .pure)]
        (fun c im => c = c1 ∧ im = im1) (fun c im => c = cPre ∧ im = im2) := heEnd
    have hRet := coreIoExec_jalr4 3 0x53c .x1 cPre im2
      c3Sg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hld2 hnt1 hnp1 rfl
    have hFull := (he1.trans heEnd').trans hRet
    have htr : (purePcs (([0x4e6, 0x4e8, 0x4ea, 0x4ee] ++ [0x53e, 0x542, 0x546, 0x54a] ++
        [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
        [0x51e, 0x522, 0x526, 0x528] ++ [0x52a, 0x52e, 0x530]).map (BitVec.ofNat 32)) ++
        [(0x534#32, BioIoOp.pure), (0x536#32, .pure), (0x53a#32, .pure)]) ++ [(0x53c#32, .pure)] =
        purePcs (((List.replicate 0 ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
          [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
          [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530])).flatten ++
          ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x53e, 0x542, 0x546, 0x54a] ++
            [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
            [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]) ++
          [0x534, 0x536, 0x53a, 0x53c]).map (BitVec.ofNat 32)) := rfl
    rw [htr] at hFull
    have hne : (out0 + BitVec.ofNat 32 (4 * (n - 1 - 0))).extractLsb' 2 10 ≠
        (out0 + BitVec.ofNat 32 (4 * n)).extractLsb' 2 10 :=
      writeWord_idx_ne (i := n - 1 - 0) (j := n) (by omega) hOAl (by omega) hOAl (by omega)
    refine ⟨_, im2, hFull, ?_, ?_, hld2, hnt1, hnp1,
      by change c1.regs.X1 &&& ~~~1#32 = _; rw [h1x1],
      h1x1, h1x2, by simp [cPre, sgFgLoop, hms, List.getLastD, wLast]⟩
    · simp only [readWords, haddN, im2, im1, readWord_writeWord_ite, beq_false_of_ne hne,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, sgFgLoop, hms, wLast,
        BitVec.or_comm (a5 <<< 2)]
    · intro idx hidx
      have hne1 : idx ≠ (out0 + BitVec.ofNat 32 (4 * (n - 1 - 0))).extractLsb' 2 10 := fun heq => by
        have ht := congrArg BitVec.toNat heq; rw [bv32_idx_add_k out0 (n - 1 - 0) (by omega) hOAl]
          at ht; omega
      have hne2 : idx ≠ (out0 + BitVec.ofNat 32 (4 * n)).extractLsb' 2 10 := fun heq => by
        have ht :=
          congrArg BitVec.toNat heq; rw [bv32_idx_add_k out0 n (by omega) hOAl] at ht; omega
      simp only [im2, im1, readWord_writeWord_ite, beq_false_of_ne hne2, beq_false_of_ne hne1,
        Bool.false_eq_true, ↓reduceIte]
  | succ m ih =>
    rcases fs with _ | ⟨fi, frest⟩; · simp at hfl
    rcases gs with _ | ⟨gi, grest⟩; · simp at hgl
    have hprevLt : c0.regs.X7.toNat < 4 := by
      rw [hprev]; simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      have := prev.isLt; omega
    have hIt := sgFgIter_exec c0 im0 (m + 1) false (by omega) hload hnt hnp hpc hcnt
      (fun h => by cases h) (fun _ => hprevLt)
      (by rw [h11]; exact isLocalWordAddr_add (by omega) hfAl (by omega))
      (by rw [h12]; exact isLocalWordAddr_add (by omega) hgAl (by omega))
      (fun _ => by rw [h10]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by omega))
    rcases hIt with ⟨c1, he1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x6, h1x7, h1x8, h1x9,
      h1x10, h1x11, h1x12, _⟩
    have hfi : im0.readWord (c0.regs.X11.extractLsb' 2 10) = fi := by
      rw [h11]; simp only [readWords, List.cons.injEq] at hrF; exact hrF.1
    have hgi : im0.readWord (c0.regs.X12.extractLsb' 2 10) = gi := by
      rw [h12]; simp only [readWords, List.cons.injEq] at hrG; exact hrG.1
    simp only [show m + 1 ≠ 0 by omega, Bool.false_eq_true, ↓reduceIte, hfi, hgi, hu, hv, hacc,
      hprev, h10] at he1 hld1 hpc1 h1x5 h1x7 h1x10
    rcases hmu : sgMacU u v fi gi acc with ⟨a5, acc'⟩
    simp only [hmu] at he1 hld1 h1x5 h1x7
    let im1 := im0.writeWord ((out0 + BitVec.ofNat 32 (4 * (n - 1 - (m + 1)))).extractLsb' 2 10)
      ((a5 <<< 2) ||| prev.ushiftRight 30)
    have hag01 : imemAgreeOutside im0 im1 (out0.toNat / 4 + (n - 1 - (m + 1)))
        (out0.toNat / 4 + (n - 1 - (m + 1)) + 1) := by
      have hi := bv32_idx_add_k out0 (n - 1 - (m + 1)) (by omega) hOAl
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hstepP : ∀ (p : BitVec 32) (hAl : p.toNat % 4 = 0) (hHi : p.toNat + 4 * (n + 1) ≤ 0x1000)
        (hAlP : out0 = p ∨ out0.toNat + 4 * (n + 1) ≤ p.toNat ∨ p.toNat + 4 * (n + 1) ≤ out0.toNat)
        (hd : BitVec 32) (rs : List (BitVec 32)),
        readWords im0 (p + BitVec.ofNat 32 (4 * (n - (m + 1)))) (m + 2) = hd :: rs →
        readWords im1 (p + BitVec.ofNat 32 (4 * (n - m))) (m + 1) = rs := by
      intro p hAl hHi hAlP _ rs hr
      simp only [readWords, List.cons.injEq] at hr
      have hadd : p + BitVec.ofNat 32 (4 * (n - (m + 1))) + 4#32 =
        p + BitVec.ofNat 32 (4 * (n - m)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [hadd] at hr; rw [← hr.2]
      apply readWords_eq_of_agreeOutside hag01
      · rw [bv32_add_k_toNat p (4 * (n - m)) (by omega)]; omega
      · rw [bv32_add_k_toNat p (4 * (n - m)) (by omega)]; omega
      · rw [bv32_add_k_toNat p (4 * (n - m)) (by omega)]
        rcases hAlP with rfl | h1 | h2 <;> omega
    have haddO : out0 + BitVec.ofNat 32 (4 * (n - 1 - (m + 1))) + 4#32 =
        out0 + BitVec.ofNat 32 (4 * (n - 1 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have haddF : fp0 + BitVec.ofNat 32 (4 * (n - (m + 1))) + 4#32 =
      fp0 + BitVec.ofNat 32 (4 * (n - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have haddG : gp0 + BitVec.ofNat 32 (4 * (n - (m + 1))) + 4#32 =
      gp0 + BitVec.ofNat 32 (4 * (n - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hcnt' : c1.regs.X6 = BitVec.ofNat 32 m := by
      rw [h1x6]; exact bv32_ofNat_sub1 (m + 1) (by omega) (by omega)
    have ⟨cF, imF, he2, hr2, hag1F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx15⟩ :=
      ih (by omega) c1 im1 a5 acc' frest grest (by simpa using hfl) (by simpa using hgl)
        hld1 hnt1 hnp1 hpc1 h1x5 hcnt' h1x7 (h1x8.trans hu) (h1x9.trans hv)
        (h1x10.trans haddO) (h1x11.trans (h11 ▸ haddF)) (h1x12.trans (h12 ▸ haddG))
        (hstepP fp0 hfAl hfHi hAliasF fi frest hrF) (hstepP gp0 hgAl hgHi hAliasG gi grest hrG)
    have hfne : frest ≠ [] := by intro h; rw [h] at hfl; simp at hfl
    have hgne : grest ≠ [] := by intro h; rw [h] at hgl; simp at hgl
    rcases frest with _ | ⟨f1', frest'⟩; · exact absurd rfl hfne
    rcases grest with _ | ⟨g1', grest'⟩; · exact absurd rfl hgne
    have hFull := he1.trans he2
    have hrep : (List.replicate (m + 1) ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
        [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
        [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530])).flatten =
        ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
          [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
          [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]) ++
        (List.replicate m ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
          [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
          [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530])).flatten := by
            simp [List.replicate_succ]
    refine ⟨cF, imF, ?_, ?_, (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
      (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)), hldF, hntF, hnpF,
      h1x1 ▸ hpcF, hfx1.trans h1x1, hfx2.trans h1x2, ?_⟩
    · rw [hrep]
      have htr' : purePcs (([0x4e6, 0x4e8, 0x4ea, 0x4ee] ++ [0x4f2, 0x4f6, 0x4fa] ++
          [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
          [0x51e, 0x522, 0x526, 0x528] ++ [0x52a, 0x52e, 0x530]).map (BitVec.ofNat 32)) ++
        purePcs (((List.replicate m ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
          [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
          [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530])).flatten ++
          ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x53e, 0x542, 0x546, 0x54a] ++
            [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
            [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]) ++
          [0x534, 0x536, 0x53a, 0x53c]).map (BitVec.ofNat 32)) =
        purePcs (((([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
            [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
            [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]) ++
          (List.replicate m ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
            [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
            [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530])).flatten) ++
          ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x53e, 0x542, 0x546, 0x54a] ++
            [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
            [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]) ++
          [0x534, 0x536, 0x53a, 0x53c]).map (BitVec.ofNat 32)) := by
        generalize (List.replicate m _).flatten = r
        simp only [purePcs, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append]
      rw [htr'] at hFull
      exact hFull
    · conv => lhs; unfold readWords
      rw [haddO, hr2]
      simp only [sgFgLoop, hmu, List.cons.injEq, and_true]
      rw [hag1F _ (.inl (by rw [bv32_idx_add_k out0 (n - 1 - (m + 1)) (by omega) hOAl]; omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, BitVec.or_comm]
    · rw [hfx15]; simp only [sgFgLoop, hmu]
      have hneL : sgFgLoop u v (f1' :: frest') (g1' :: grest') a5 acc' ≠ [] := by
        cases frest' <;> cases grest' <;> simp [sgFgLoop]
      rcases hL : sgFgLoop u v (f1' :: frest') (g1' :: grest') a5 acc' with _ | ⟨_, _⟩
      · exact absurd hL hneL
      · rfl

public section

/-- **Core 3 `sg_update_fg` (`0x04e2 -> ret`):** computes `out[0..n] = sgUpdateFg u v f g`
(for `1 ≤ n ≤ 8`, in-place safe when `out = g` or disjoint!), returning `a5 (X15) = out[n]`. -/
theorem sg_update_fg_exec (c0 : BioCoreState) (im0 : Imem) (n : Nat) (f g : List (BitVec 32))
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hfl : f.length = n + 1) (hgl : g.length = n + 1)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x04e2#32) (hcnt : c0.regs.X6 = BitVec.ofNat 32 n)
    (hOLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hOHi : c0.regs.X10.toNat + 4 * (n + 1) ≤ 0x1000)
    (hOAl : c0.regs.X10.toNat % 4 = 0)
    (hfHi : c0.regs.X11.toNat + 4 * (n + 1) ≤ 0x1000) (hfAl : c0.regs.X11.toNat % 4 = 0)
    (hgHi : c0.regs.X12.toNat + 4 * (n + 1) ≤ 0x1000) (hgAl : c0.regs.X12.toNat % 4 = 0)
    (hAliasF : c0.regs.X10 = c0.regs.X11 ∨ c0.regs.X10.toNat + 4 * (n + 1) ≤ c0.regs.X11.toNat ∨
      c0.regs.X11.toNat + 4 * (n + 1) ≤ c0.regs.X10.toNat)
    (hAliasG : c0.regs.X10 = c0.regs.X12 ∨ c0.regs.X10.toNat + 4 * (n + 1) ≤ c0.regs.X12.toNat ∨
      c0.regs.X12.toNat + 4 * (n + 1) ≤ c0.regs.X10.toNat)
    (hF : readWords im0 c0.regs.X11 (n + 1) = f) (hG : readWords im0 c0.regs.X12 (n + 1) = g) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 (sgUpdateFgTr n) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 (n + 1) = sgUpdateFg c0.regs.X8 c0.regs.X9 f g ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + (n + 1)) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X15 = (sgUpdateFg c0.regs.X8 c0.regs.X9 f g).getLastD 0#32 := by
  rcases f with _ | ⟨f0, fs⟩; · simp at hfl
  rcases g with _ | ⟨g0, gs⟩; · simp at hgl
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, x5, x6, x7, u, v, out0, fp0, gp0, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hcnt hOLo hOHi hOAl hfHi hfAl hgHi hgAl hAliasF hAliasG hF hG ⊢
  subst tr; subst pw; subst pc'; subst x6
  have hInit := coreIoExec_of_slBlock4 3 2 0x4e2 sgFgInitOps
    ⟨0x4e2#32, ⟨x1, sp, x3, x4, x5, BitVec.ofNat 32 n, x7, u, v, out0, fp0, gp0, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] c3Sg_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgFgInitOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgFgInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hInit
  rcases hInit with ⟨heI, _, _, _, _⟩
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from by decide, BitVec.zero_add,
    show (0x4e2#32 : BitVec 32) + 2#32 + 2#32 = 0x4e6#32 from by decide] at heI
  let cI : BioCoreState :=
    ⟨0x4e6#32, ⟨x1, sp, x3, x4, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, out0, fp0, gp0,
      x13, x14, x15⟩, gm, em, false, none⟩
  have hIt0 := sgFgIter_exec cI im0 n true hn8 hload rfl rfl rfl rfl (fun _ => rfl)
    (fun h => by cases h)
    (by simpa [cI, BitVec.add_zero] using isLocalWordAddr_add (p := fp0) (k :=
      0) (by omega) hfAl (by decide))
    (by simpa [cI, BitVec.add_zero] using isLocalWordAddr_add (p := gp0) (k :=
      0) (by omega) hgAl (by decide))
    (fun h => by cases h)
  rcases hIt0 with ⟨c1, he0, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x6, h1x7, h1x8, h1x9,
    h1x10, h1x11, h1x12, _⟩
  have hf0 : im0.readWord (fp0.extractLsb' 2 10) = f0 := by
    simp only [readWords, List.cons.injEq] at hF; exact hF.1
  have hg0 : im0.readWord (gp0.extractLsb' 2 10) = g0 := by
    simp only [readWords, List.cons.injEq] at hG; exact hG.1
  simp only [cI, show n ≠ 0 by omega, ↓reduceIte, hf0,
    hg0] at he0 hld1 hpc1 h1x5 h1x6 h1x7 h1x8 h1x9 h1x10 h1x11 h1x12
  have h0mac : sgMacU u v f0 g0 0#32 =
      (u * f0 + v * g0, bv32Mulhsu u f0 + bv32Mulhsu v g0 +
        if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32) := by
    unfold sgMacU
    simp only [BitVec.add_zero, show (0#32 : BitVec 32).sshiftRight 31 = 0#32 from rfl,
      BitVec.zero_add, show (u * f0 + v * g0).ult 0#32 = false from by simp [BitVec.ult],
      Bool.false_eq_true, ↓reduceIte]
  rw [h0mac] at h1x5 h1x7
  have hcnt1 : c1.regs.X6 = BitVec.ofNat 32 (n - 1) := by
    rw [h1x6]; exact bv32_ofNat_sub1 n hn1 (by omega)
  have hFrest : readWords im0 (fp0 + BitVec.ofNat 32 (4 * (n - (n - 1)))) (n - 1 + 1) = fs := by
    rw [show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]
    simp only [readWords, List.cons.injEq] at hF; exact hF.2
  have hGrest : readWords im0 (gp0 + BitVec.ofNat 32 (4 * (n - (n - 1)))) (n - 1 + 1) = gs := by
    rw [show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]
    simp only [readWords, List.cons.injEq] at hG; exact hG.2
  have ⟨cF, imF, heL, hrL, hagL, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx15⟩ :=
    sgFgLoop_exec u v out0 fp0 gp0 n hn1 hn8 hOLo hOHi hOAl hfHi hfAl hgHi hgAl hAliasF hAliasG
      (n - 1) (Nat.le_refl _) c1 im0 (u * f0 + v * g0)
      (bv32Mulhsu u f0 + bv32Mulhsu v g0 + if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
      fs gs (by simp at hfl; omega) (by simp at hgl; omega) hld1 hnt1 hnp1 hpc1 h1x5 hcnt1 h1x7
      h1x8 h1x9 (by rw [h1x10, show n - 1 - (n - 1) = 0 by omega]; simp)
      (by rw [h1x11, show n - (n - 1) = 1 by omega]) (by rw [h1x12, show n - (n - 1) = 1 by omega])
      hFrest hGrest
  have hFull := (heI.trans he0).trans heL
  have htr : ([(0x4e2#32, BioIoOp.pure), (0x4e4#32, .pure)] ++
      purePcs (([0x4e6, 0x4e8, 0x4ea, 0x4ee] ++ [0x4f2, 0x4f6, 0x4fa] ++
        [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
        [] ++ [0x52a, 0x52e, 0x530]).map (BitVec.ofNat 32))) ++
      purePcs (((List.replicate (n - 1) ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x4f2, 0x4f6, 0x4fa] ++
        [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
        [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530])).flatten ++
        ([0x4e6, 0x4e8, 0x4ea, 0x4ee, 0x53e, 0x542, 0x546, 0x54a] ++
          [0x4fe, 0x500, 0x502, 0x506, 0x508, 0x50a, 0x50e, 0x512, 0x514, 0x516, 0x518, 0x51a] ++
          [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52e, 0x530]) ++
        [0x534, 0x536, 0x53a, 0x53c]).map (BitVec.ofNat 32)) = sgUpdateFgTr n := by
    dsimp only [sgUpdateFgTr, purePcs]
    generalize (List.replicate (n - 1) _).flatten = r
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  rw [htr] at hFull
  dsimp only [cI] at h1x1 h1x2
  refine ⟨cF, imF, hFull, ?_, ?_, hldF, hntF, hnpF, h1x1 ▸ hpcF, hfx1.trans h1x1, hfx2.trans h1x2,
    hfx15⟩
  · unfold sgUpdateFg; dsimp only
    simpa only [show n - 1 - (n - 1) = 0 by omega, Nat.mul_zero, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, show n - 1 + 2 = n + 1 by omega] using hrL
  · simpa only [show n - 1 - (n - 1) = 0 by omega, Nat.add_zero] using hagL

end

/-! ## 3. Core 3 FIFO Helpers (`c3_pop_x19`, `c3_pop_x16`, `c3_push_x18`) -/

private noncomputable def c3Pop19StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x54e, .fifoPop .x14 3, 2), (0x550, .sw .x14 .x10 0, 2),
   (0x552, .imm .addi .x10 .x10 4, 2), (0x554, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c3Pop16StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x55c, .fifoPop .x14 0, 2), (0x55e, .sw .x14 .x10 0, 2),
   (0x560, .fifoPop .x14 0, 2), (0x562, .sw .x14 .x10 4, 2),
   (0x564, .imm .addi .x10 .x10 8, 2), (0x566, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c3Push18StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x56e, .lw .x14 .x10 0, 2), (0x570, .fifoPush 2 .x14, 2),
   (0x572, .lw .x14 .x10 4, 2), (0x574, .fifoPush 2 .x14, 2),
   (0x576, .lw .x14 .x10 8, 2), (0x578, .fifoPush 2 .x14, 2),
   (0x57a, .lw .x14 .x10 12, 2), (0x57c, .fifoPush 2 .x14, 2),
   (0x57e, .imm .addi .x10 .x10 16, 2), (0x580, .imm .addi .x11 .x11 (-1), 2)]

set_option maxRecDepth 4000 in
private theorem c3Fifo_dec :
    decodeSLBlock4 3 0x54c 1 = some [(0x54c, .imm .addi .x11 .x0 8, 2)] ∧
    decodeSLBlock4 3 0x54e 4 = some c3Pop19StepOps ∧
    checkBranch4At 3 0x556 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 3 0x558 .x1 = true ∧
    decodeSLBlock4 3 0x55a 1 = some [(0x55a, .imm .addi .x11 .x0 4, 2)] ∧
    decodeSLBlock4 3 0x55c 6 = some c3Pop16StepOps ∧
    checkBranch4At 3 0x568 1 .x11 .x0 (-12) 2 = true ∧
    checkJalr4At 3 0x56a .x1 = true ∧
    decodeSLBlock4 3 0x56c 1 = some [(0x56c, .imm .addi .x11 .x0 2, 2)] ∧
    decodeSLBlock4 3 0x56e 10 = some c3Push18StepOps ∧
    checkBranch4At 3 0x582 1 .x11 .x0 (-20) 2 = true ∧
    checkJalr4At 3 0x584 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3Pop19Loop_exec (p0 : BitVec 32) (hLo : coreStackBase 3 ≤ p0.toNat)
    (hHi : p0.toNat + 32 ≤ 0x1000) (hAl : p0.toNat % 4 = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxl : xs.length = k) (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x54e#32)
    (h10 : c0.regs.X10 = p0 + BitVec.ofNat 32 (4 * (8 - k))) (h11 : c0.regs.X11 =
      BitVec.ofNat 32 k) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 ((xs.map fun v => [(0x54e#32, .fifoPop 3 v), (0x550#32, .pure),
        (0x552#32, .pure), (0x554#32, .pure), (0x556#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = xs ∧
      imemAgreeOutside im0 imF (p0.toNat / 4 + (8 - k)) (p0.toNat / 4 + 8) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = 0x558#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 := by
  induction k generalizing c0 im0 xs with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨v, rest⟩; · simp at hxl
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hB := coreIoExec_of_slBlock4 3 4 0x54e c3Pop19StepOps c0 im0 [v] c3Fifo_dec.2.1
      hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c3Pop19StepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0, BitVec.add_zero, h10]
        exact ⟨List.cons_ne_nil _ _, isCoreStackAddr_add hLo (by omega) hAl (by omega),
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c3Pop19StepOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨heS, hld1, _, _, _⟩
    have hadd : p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
      p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hcnt' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h11]; exact bv32_ofNat_sub1 (m + 1) (by omega) (by omega)
    simp only [h0, h4, hm1, BitVec.add_zero, hpc, h10, hadd, hcnt',
      show (0x54e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x556#32 from by decide] at heS hld1
    let im1 := im0.writeWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) v
    let c1 : BioCoreState :=
      { c0 with
        pc := 0x556#32
        regs := { c0.regs with
          X10 := p0 + BitVec.ofNat 32 (4 * (8 - m))
          X11 := BitVec.ofNat 32 m
          X14 := v } }
    have hBr := coreIoExec_branch4_tgt 3 0x556 1 .x11 .x0 (-8) 2 0x54e#32 0x558#32 c1 im1
      c3Fifo_dec.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hag01 : imemAgreeOutside im0 im1 (p0.toNat / 4 + (8 - (m + 1))) (p0.toNat / 4 +
      (8 - (m + 1)) + 1) := by
      have hi := bv32_idx_add_k p0 (8 - (m + 1)) (by omega) hAl
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      let cFin : BioCoreState := { c1 with pc := 0x558#32 }
      refine ⟨cFin, im1, by simpa only [List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.cons_append, List.nil_append] using heS.trans hBr,
        ?_, hag01, hld1, hnt, hnp, rfl, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
    | succ m' =>
      rw [show (decide (m' + 1 ≠ 0)) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      let cNext : BioCoreState := { c1 with pc := 0x54e#32 }
      have ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx1, hfx2⟩ :=
        ih (by omega) (by omega) cNext im1 rest (by simpa using hxl) hld1 hnt hnp rfl rfl rfl
      refine ⟨cF, imF, by simpa only [List.map_cons, List.flatten_cons, List.cons_append,
          List.nil_append] using (heS.trans hBr).trans heR, ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2⟩
      conv => lhs; unfold readWords
      rw [hadd, hrR, List.cons.injEq]
      refine ⟨?_, rfl⟩
      rw [hag1F _ (.inl (by rw [bv32_idx_add_k p0 (8 - (m' + 1 + 1)) (by omega) hAl]; omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

public section

/-- **Core 3 `c3_pop_x19` (`0x054c -> ret`):** pops 8 words from FIFO3 to `a0[0..7]`. -/
theorem c3_pop_x19_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxl : xs.length = 8) (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x54c#32)
    (hLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 (c3PopX19Tr xs) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = xs ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 := by
  have hI := coreIoExec_of_slBlock4 3 1 0x54c [(0x54c, .imm .addi .x11 .x0 8, 2)] c0 im0 []
    c3Fifo_dec.1 hload hnt hnp hpc (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨heI, _, _, _, _⟩
  simp only [hpc, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide, BitVec.zero_add,
    show (0x54c#32 : BitVec 32) + 2#32 = 0x54e#32 from by decide] at heI
  let cI : BioCoreState := { c0 with pc := 0x54e#32, regs := { c0.regs with X11 := 8#32 } }
  have ⟨cL, imF, heL, hrF, hagF, hldF, hntF, hnpF, hpcL, hlx1, hlx2⟩ :=
    c3Pop19Loop_exec c0.regs.X10 hLo hHi hAl 8 (by decide) (by decide) cI im0 xs hxl
      hload hnt hnp rfl (by simp [cI]) rfl
  have hR := coreIoExec_jalr4 3 0x558 .x1 cL imF c3Fifo_dec.2.2.2.1 hldF hntF hnpF hpcL
  exact ⟨_, imF, (heI.trans heL).trans hR, by simpa using hrF, by simpa using hagF, hldF, hntF,
    hnpF, by change cL.regs.X1 &&& ~~~1#32 = _; rw [hlx1], hlx1, hlx2⟩

/-- **Core 3 `c3_pop_x16` (`0x055a -> ret`):** 2×-unrolled pop 8 words from FIFO0 to `a0[0..7]`. -/
theorem c3_pop_x16_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxl : xs.length = 8) (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x55a#32)
    (hLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 (c3PopX16Tr xs) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = xs ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 := by
  rcases xs with _ | ⟨x0,
    _ | ⟨x1', _ | ⟨x2', _ | ⟨x3', _ | ⟨x4', _ | ⟨x5', _ | ⟨x6', _ | ⟨x7', _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let p0 := c0.regs.X10
  have hI := coreIoExec_of_slBlock4 3 1 0x55a [(0x55a, .imm .addi .x11 .x0 4, 2)] c0 im0 []
    c3Fifo_dec.2.2.2.2.1 hload hnt hnp hpc (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨heI, _, _, _, _⟩
  simp only [hpc, h4, BitVec.zero_add,
    show (0x55a#32 : BitVec 32) + 2#32 = 0x55c#32 from by decide] at heI
  let cI : BioCoreState := { c0 with pc := 0x55c#32, regs := { c0.regs with X11 := 4#32 } }
  have hPair : ∀ (c : BioCoreState) (im : Imem) (k : Nat) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (a b : BitVec 32),
      coreImemLoaded 3 im → c.trapped = false → c.pendingWb = none → c.pc = 0x55c#32 →
      c.regs.X10 = p0 + BitVec.ofNat 32 (8 * (4 - k)) → c.regs.X11 = BitVec.ofNat 32 k →
      let im' := (im.writeWord ((p0 + BitVec.ofNat 32 (8 * (4 - k))).extractLsb' 2 10) a).writeWord
        ((p0 + BitVec.ofNat 32 (8 * (4 - k) + 4)).extractLsb' 2 10) b
      ∃ c' : BioCoreState,
        CoreIoExec 3 [(0x55c#32, .fifoPop 0 a), (0x55e#32, .pure), (0x560#32, .fifoPop 0 b),
          (0x562#32, .pure), (0x564#32, .pure), (0x566#32, .pure), (0x568#32, .pure)]
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if k - 1 ≠ 0 then 0x55c#32 else 0x56a#32) ∧
        c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
        c'.regs.X10 = p0 + BitVec.ofNat 32 (8 * (4 - (k - 1))) ∧
        c'.regs.X11 = BitVec.ofNat 32 (k - 1) := by
    intro c im k hk hk4 a b hld ht hp hpc' hx10 hx11
    have hadd4 : p0 + BitVec.ofNat 32 (8 * (4 - k)) + 4#32 =
      p0 + BitVec.ofNat 32 (8 * (4 - k) + 4) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hadd8 : p0 + BitVec.ofNat 32 (8 * (4 - k)) + 8#32 =
      p0 + BitVec.ofNat 32 (8 * (4 - (k - 1))) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hcnt' : c.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
      rw [hx11]; exact bv32_ofNat_sub1 k hk (by omega)
    have hS := coreIoExec_of_slBlock4 3 6 0x55c c3Pop16StepOps c im [a, b]
      c3Fifo_dec.2.2.2.2.2.1 hld ht hp hpc' (by
        dsimp only [SLBlock4Pre, c3Pop16StepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, List.tail_cons]
        rw [h0, h4, BitVec.add_zero, hx10, hadd4]
        dsimp only [p0]
        exact ⟨List.cons_ne_nil _ _, isCoreStackAddr_add hLo (by omega) hAl (by omega),
          List.cons_ne_nil _ _, isCoreStackAddr_add hLo (by omega) hAl (by omega),
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c3Pop16StepOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hS
    rcases hS with ⟨heS, hld', _, _, _⟩
    simp only [h0, h4, h8, hm1, BitVec.add_zero, hpc', hx10, hadd4, hadd8, hcnt',
      show (0x55c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x568#32 from by decide] at heS hld'
    let im' := (im.writeWord ((p0 + BitVec.ofNat 32 (8 * (4 - k))).extractLsb' 2 10) a).writeWord
      ((p0 + BitVec.ofNat 32 (8 * (4 - k) + 4)).extractLsb' 2 10) b
    let c1 : BioCoreState :=
      { c with pc := 0x568#32, regs := { c.regs with
        X10 := p0 + BitVec.ofNat 32 (8 * (4 - (k - 1))), X11 := BitVec.ofNat 32 (k - 1), X14 :=
          b } }
    have hBr := coreIoExec_branch4_tgt 3 0x568 1 .x11 .x0 (-12) 2 0x55c#32 0x56a#32 c1 im'
      c3Fifo_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld' ht hp rfl
    have hcond : (BitVec.ofNat 32 (k - 1) != 0#32) = decide (k - 1 ≠ 0) := by
      have hcc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hcc with rfl | rfl | rfl | rfl <;> decide
    have hpcE : (if (getSReg c1 .x11 != getSReg c1 .x0) = true then 0x55c#32 else 0x56a#32) =
        (if k - 1 ≠ 0 then 0x55c#32 else 0x56a#32) := by
      dsimp only [getSReg, BioRegs.get, c1]; simp only [hcond]
      by_cases hz : k - 1 ≠ 0 <;> simp [hz]
    exact ⟨_, heS.trans hBr, hld', ht, hp, hpcE, rfl, rfl, rfl, rfl⟩
  have ⟨c1, he1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x10, h1x11⟩ :=
    hPair cI im0 4 (by omega) (by omega) x0 x1' hload hnt hnp rfl (by simp [cI, p0]) rfl
  have ⟨c2, he2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x10, h2x11⟩ :=
    hPair c1 _ 3 (by omega) (by omega) x2' x3' hld1 hnt1 hnp1 (by simpa using hpc1) h1x10 h1x11
  have ⟨c3, he3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x10, h3x11⟩ :=
    hPair c2 _ 2 (by omega) (by omega) x4' x5' hld2 hnt2 hnp2 (by simpa using hpc2) h2x10 h2x11
  have ⟨c4, he4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, _, _⟩ :=
    hPair c3 _ 1 (by omega) (by omega) x6' x7' hld3 hnt3 hnp3 (by simpa using hpc3) h3x10 h3x11
  have hR := coreIoExec_jalr4 3 0x56a .x1 c4 _ c3Fifo_dec.2.2.2.2.2.2.2.1 hld4 hnt4 hnp4 (by simpa
    using hpc4)
  have ⟨hR8, hAg8⟩ := readWords_write8 im0 p0 hHi hAl x0 x1' x2' x3' x4' x5' x6' x7'
  have hFull := (((((heI.trans he1).trans he2).trans he3).trans he4).trans hR)
  exact ⟨_, _, hFull, hR8, hAg8, hld4, hnt4, hnp4,
    by change c4.regs.X1 &&& ~~~1#32 = _; rw [h4x1, h3x1, h2x1, h1x1],
    h4x1.trans (h3x1.trans (h2x1.trans h1x1)), h4x2.trans (h3x2.trans (h2x2.trans h1x2))⟩

/-- **Core 3 `c3_push_x18` (`0x056c -> ret`):** 4×-unrolled push `a0[0..7]` to FIFO2. -/
theorem c3_push_x18_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x56c#32)
    (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (hX : readWords im0 c0.regs.X10 8 = xs) :
    ∃ cF : BioCoreState,
      CoreIoExec 3 (c3PushX18Tr xs) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = c0.regs.X1 &&& ~~~1#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 := by
  have hxl : xs.length = 8 := by rw [← hX, readWords_length]
  rcases xs with _ | ⟨x0,
    _ | ⟨x1', _ | ⟨x2', _ | ⟨x3', _ | ⟨x4', _ | ⟨x5', _ | ⟨x6', _ | ⟨x7', _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  have hr : ∀ k (hk : k <
    8), im0.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [x0, x1', x2', x3', x4', x5', x6', x7'][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hX hHi hAl k hk
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h2 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hI := coreIoExec_of_slBlock4 3 1 0x56c [(0x56c, .imm .addi .x11 .x0 2, 2)] c0 im0 []
    c3Fifo_dec.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨heI, _, _, _, _⟩
  simp only [hpc, h2, BitVec.zero_add,
    show (0x56c#32 : BitVec 32) + 2#32 = 0x56e#32 from by decide] at heI
  let cI : BioCoreState := { c0 with pc := 0x56e#32, regs := { c0.regs with X11 := 2#32 } }
  have hQ0 := coreIoExec_of_slBlock4 3 10 0x56e c3Push18StepOps cI im0 []
    c3Fifo_dec.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl (by
      dsimp only [SLBlock4Pre, c3Push18StepOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cI]
      rw [h0, h4, h8, h12]
      exact ⟨isLocalWordAddr_add (by omega) hAl (by decide), trivial,
        isLocalWordAddr_add (by omega) hAl (by decide), trivial,
        isLocalWordAddr_add (by omega) hAl (by decide), trivial,
        isLocalWordAddr_add (by omega) hAl (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3Push18StepOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cI] at hQ0
  rcases hQ0 with ⟨heQ0, _, _, _, _⟩
  simp only [h0, h4, h8, h12, h16, hm1, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide),
    hr 3 (by decide), show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from by decide,
    show (0x56e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 = 0x582#32 from by decide] at heQ0
  let c1 : BioCoreState := { c0 with pc := 0x582#32, regs := { c0.regs with
    X10 := c0.regs.X10 + 16#32, X11 := 1#32, X14 := x3' } }
  have hBr0 := coreIoExec_branch4_tgt 3 0x582 1 .x11 .x0 (-20) 2 0x56e#32 0x584#32 c1 im0
    c3Fifo_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  simp only [getSReg, BioRegs.get, c1, show (1#32 != 0#32) = true from rfl, ↓reduceIte] at hBr0
  let c1b : BioCoreState := { c1 with pc := 0x56e#32 }
  have h16k : ∀ k, c0.regs.X10 + 16#32 + BitVec.ofNat 32 (4 * k) =
    c0.regs.X10 + BitVec.ofNat 32 (4 * (4 + k)) := fun k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hQ1 := coreIoExec_of_slBlock4 3 10 0x56e c3Push18StepOps c1b im0 []
    c3Fifo_dec.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl (by
      dsimp only [SLBlock4Pre, c3Push18StepOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c1b, c1]
      rw [h0, h4, h8, h12,
        show c0.regs.X10 + 16#32 + 0#32 = c0.regs.X10 + 16#32 from BitVec.add_zero _,
        h16k 1, h16k 2, h16k 3]
      exact ⟨isLocalWordAddr_add (by omega) hAl (by decide), trivial,
        isLocalWordAddr_add (by omega) hAl (by decide), trivial,
        isLocalWordAddr_add (by omega) hAl (by decide), trivial,
        isLocalWordAddr_add (by omega) hAl (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3Push18StepOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1b, c1] at hQ1
  rcases hQ1 with ⟨heQ1, _, _, _, _⟩
  simp only [h0, h4, h8, h12, h16, hm1, BitVec.add_zero, h16k 1, h16k 2, h16k 3,
    hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 7 (by decide),
    show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from by decide,
    show (0x56e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 = 0x582#32 from by decide] at heQ1
  let c2 : BioCoreState := { c0 with pc := 0x582#32, regs := { c0.regs with
    X10 := c0.regs.X10 + 16#32 + 16#32, X11 := 0#32, X14 := x7' } }
  have hBr1 := coreIoExec_branch4_tgt 3 0x582 1 .x11 .x0 (-20) 2 0x56e#32 0x584#32 c2 im0
    c3Fifo_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  simp only [getSReg, BioRegs.get, c2, show (0#32 != 0#32) = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at hBr1
  let c2b : BioCoreState := { c2 with pc := 0x584#32 }
  have hR := coreIoExec_jalr4 3 0x584 .x1 c2b im0 c3Fifo_dec.2.2.2.2.2.2.2.2.2.2.2 hload hnt hnp rfl
  let cF : BioCoreState := { c2b with pc := c0.regs.X1 &&& ~~~1#32 }
  have hFull := (((heI.trans heQ0).trans hBr0).trans (heQ1.trans hBr1)).trans hR
  exact ⟨cF, by simpa only [c3PushX18Tr, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, getSReg, BioRegs.get, c2b, c2] using hFull,
    hnt, hnp, rfl, rfl, rfl⟩

end

/-! ## 4. `c3_add_x18_x19`, `c3_sub_pop_x19_push_x17`, and `c3_madd_s1` -/

private theorem pfAddStep_c3_eq (a b cin : BitVec 32) :
    let a4 := b + cin
    let a3 := a + a4
    let t0 : BitVec 32 := if a4.ult cin then 1#32 else 0#32
    let s1 : BitVec 32 := if a3.ult a4 then 1#32 else 0#32
    (a3, t0 + s1) = pfAddStepA a b cin ∧ pfAddStepA a b cin = pfAddStepB a b cin := by
  have h1 := bv32_add3_step a b cin
  have h2 := bv32_add3_step_comm b a cin
  have h3 := bv32_add3_step_comm a b cin
  have hs1 : a + (b + cin) = a + b + cin := by ac_rfl
  have hs2 : b + cin + a = a + b + cin := by ac_rfl
  have hs3 : a + cin + b = a + b + cin := by ac_rfl
  have hc : (if (a + (b + cin)).ult (b + cin) then (1#32 : BitVec 32) else 0#32) =
      (if (b + cin + a).ult a then 1#32 else 0#32) := by
    have ha := X25519_1Bio.bv32_add_carry_eq a (b + cin)
    have hb := X25519_1Bio.bv32_add_carry_eq (b + cin) a
    have hcomm : a + (b + cin) = b + cin + a := BitVec.add_comm a (b + cin)
    rw [hcomm] at ha ⊢
    cases h1' : (b + cin + a).ult (b + cin) <;> cases h2' : (b + cin + a).ult a <;>
      simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at ha hb ⊢ <;> omega
  constructor
  · unfold pfAddStepA; dsimp only at h1 h2 ⊢
    rw [hc, hs1]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_comm ((if (b + cin).ult cin then (1#32 : BitVec 32) else 0#32))]
    rw [hs2] at h2 ⊢; omega
  · unfold pfAddStepA pfAddStepB; dsimp only at h1 h3 ⊢
    rw [hs3]; congr 1; apply BitVec.eq_of_toNat_eq; rw [hs3] at h3; omega

private noncomputable def c3AddInit1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x588, .fifoPop .x13 2, 2), (0x58a, .fifoPop .x14 3, 2),
   (0x58c, .bin .add .x15 .x13 .x14, 4), (0x590, .bin .sltu .x5 .x15 .x14, 4),
   (0x594, .imm .srli .x13 .x15 31, 4), (0x598, .imm .slli .x5 .x5 1, 2)]

private noncomputable def c3AddInit2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x59a, .imm .slli .x15 .x15 1, 2), (0x59c, .bin .or .x5 .x5 .x13, 4),
   (0x5a0, .imm .addi .x9 .x0 19, 2), (0x5a2, .imm .srli .x15 .x15 1, 2),
   (0x5a4, .bin .mul .x5 .x5 .x9, 4), (0x5a8, .imm .addi .x10 .x10 (-4), 2),
   (0x5aa, .imm .addi .x8 .x0 4, 2)]

private noncomputable def c3AddStepOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .fifoPop .x13 2, 2), (pc + 2, .fifoPop .x14 3, 2),
   (pc + 4, .bin .add .x14 .x14 .x5, 2), (pc + 6, .bin .add .x13 .x13 .x14, 2),
   (pc + 8, .bin .sltu .x5 .x14 .x5, 4), (pc + 12, .bin .sltu .x9 .x13 .x14, 4),
   (pc + 16, .sw .x13 .x10 ofs, 2), (pc + 18, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def c3AddTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x5d8, .imm .addi .x10 .x10 8, 2), (0x5da, .imm .addi .x8 .x8 (-1), 2)]

private noncomputable def c3AddEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x5de, .bin .add .x15 .x15 .x5, 2), (0x5e0, .sw .x15 .x10 0, 2),
   (0x5e2, .imm .addi .x10 .x10 (-28), 2)]

private noncomputable def c3SubInit1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x5e6, .lw .x13 .x10 28, 2), (0x5e8, .fifoPop .x14 3, 2),
   (0x5ea, .bin .sltu .x8 .x13 .x14, 4), (0x5ee, .bin .sub .x13 .x13 .x14, 2),
   (0x5f0, .sw .x14 .x12 28, 2), (0x5f2, .imm .srli .x9 .x13 31, 4),
   (0x5f6, .imm .slli .x8 .x8 1, 2)]

private noncomputable def c3SubInit2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x5f8, .bin .sub .x8 .x8 .x9, 2), (0x5fa, .imm .addi .x9 .x0 19, 2),
   (0x5fc, .imm .addi .x8 .x8 1, 2), (0x5fe, .bin .mul .x8 .x8 .x9, 4),
   (0x602, .imm .lui .x5 .x0 524288, 4), (0x606, .bin .or .x5 .x5 .x13, 4),
   (0x60a, .imm .addi .x15 .x0 7, 2)]

private noncomputable def c3SubStep1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x60c, .lw .x13 .x10 0, 2), (0x60e, .fifoPop .x14 3, 2),
   (0x610, .bin .sltu .x9 .x13 .x8, 4), (0x614, .bin .sub .x13 .x13 .x8, 2),
   (0x616, .sw .x14 .x12 0, 2), (0x618, .bin .sltu .x8 .x13 .x14, 4),
   (0x61c, .bin .sub .x13 .x13 .x14, 2)]

private noncomputable def c3SubStep2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x61e, .sw .x13 .x10 0, 2), (0x620, .fifoPush 1 .x13, 2),
   (0x622, .bin .add .x8 .x8 .x9, 2), (0x624, .imm .addi .x10 .x10 4, 2),
   (0x626, .imm .addi .x12 .x12 4, 2), (0x628, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def c3SubEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x62c, .bin .sub .x15 .x5 .x8, 4), (0x630, .sw .x15 .x10 0, 2),
   (0x632, .fifoPush 1 .x15, 2), (0x634, .imm .addi .x10 .x10 (-28), 2)]

private noncomputable def c3MaddS1PreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x638, .sw .x1 .x2 68, 2), (0x63a, .imm .addi .x10 .x0 512, 4)]

private noncomputable def c3MaddS1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x640, .fifoPop .x14 3, 2),
   (0x642, .imm .andi .x13 .x14 2047, 4), (0x646, .imm .addi .x12 .x13 1896, 4),
   (0x64a, .imm .addi .x10 .x2 32, 2), (0x64c, .bin .add .x11 .x0 .x2, 2)]

set_option maxRecDepth 4000 in
private theorem c3AddSubMadd_dec :
    decodeSLBlock4 3 0x588 6 = some c3AddInit1Ops ∧
    decodeSLBlock4 3 0x59a 7 = some c3AddInit2Ops ∧
    checkJal4At 3 0x5ac .x0 24 4 = true ∧
    decodeSLBlock4 3 0x5b0 8 = some (c3AddStepOps 0x5b0 0) ∧
    decodeSLBlock4 3 0x5c4 8 = some (c3AddStepOps 0x5c4 4) ∧
    decodeSLBlock4 3 0x5d8 2 = some c3AddTailOps ∧
    checkBranch4At 3 0x5dc 1 .x8 .x0 (-44) 2 = true ∧
    decodeSLBlock4 3 0x5de 3 = some c3AddEndOps ∧
    checkJalr4At 3 0x5e4 .x1 = true ∧
    decodeSLBlock4 3 0x5e6 7 = some c3SubInit1Ops ∧
    decodeSLBlock4 3 0x5f8 7 = some c3SubInit2Ops ∧
    decodeSLBlock4 3 0x60c 7 = some c3SubStep1Ops ∧
    decodeSLBlock4 3 0x61e 6 = some c3SubStep2Ops ∧
    checkBranch4At 3 0x62a 1 .x15 .x0 (-30) 2 = true ∧
    decodeSLBlock4 3 0x62c 4 = some c3SubEndOps ∧
    checkJalr4At 3 0x636 .x1 = true ∧
    decodeSLBlock4 3 0x638 2 = some c3MaddS1PreOps ∧
    checkJal4At 3 0x63e .x1 (-1592) 2 = true ∧
    decodeSLBlock4 3 0x640 5 = some c3MaddS1Ops ∧
    checkJal4At 3 0x64e .x1 (-1582) 2 = true ∧
    decodeSLBlock4 3 0x650 1 = some [(0x650, .lw .x1 .x2 68, 2)] ∧
    checkJal4At 3 0x652 .x0 (-230) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3_madd_s1_tail_exec (c0 : BioCoreState) (im0 im1 : Imem)
    (h : Fin 2) (idx : Fin 32) (neg : Bool) (tVals : List (BitVec 32))
    (hload : coreImemLoaded 3 im1) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hspLo : coreStackBase 3 + 64 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 72 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) (hspNe0 : c0.regs.X2 ≠ 0#32)
    (him1 : im1 = im0.writeWord ((c0.regs.X2 + 68#32).extractLsb' 2 10) c0.regs.X1)
    (hT1 : readWords im1 c0.regs.X2 8 = tVals)
    (hag01 : imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4 + 17) (c0.regs.X2.toNat / 4 + 18)) :
    let cmd : BitVec 32 := (if neg then 0x80000000#32 else 0#32) |||
      BitVec.ofNat 32 (32 * (32 * h.val + idx.val))
    let tbl := coreTblWords 3 h idx
    let cOut := reduce512_8 (win4Mul16 tVals tbl)
    CoreIoExec 3
      ([(0x640#32, .fifoPop 3 cmd), (0x642#32, .pure), (0x646#32, .pure),
        (0x64a#32, .pure), (0x64c#32, .pure), (0x64e#32, .pure)] ++
       feMulTr 3 ++ [(0x650#32, .pure), (0x652#32, .pure)] ++ c3PushX18Tr cOut)
      (fun c im => ∃ v : BitVec 32,
        c = { c0 with
          pc := 0x640#32
          regs := { c0.regs with X1 := 0x640#32, X10 := 512#32, X11 := v }
          eventMask := 512#32 } ∧ im = im1)
      (fun c im =>
        readWords im c0.regs.X2 8 = tVals ∧
        readWords im (c0.regs.X2 + 32#32) 8 = cOut ∧
        (∀ w : BitVec 10,
          (w.toNat < c0.regs.X2.toNat / 4 - 16 ∨ c0.regs.X2.toNat / 4 ≤ w.toNat) →
          (w.toNat < c0.regs.X2.toNat / 4 + 8 ∨ w.toNat = c0.regs.X2.toNat / 4 + 16 ∨
            c0.regs.X2.toNat / 4 + 18 ≤ w.toNat) →
          im.readWord w = im0.readWord w) ∧
        coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.regs.X1 = c0.regs.X1 ∧ c.regs.X2 = c0.regs.X2) := by
  dsimp only
  refine coreIoExec_exists_left fun v => ?_
  let cw : BioCoreState :=
    { c0 with
      pc := 0x640#32
      regs := { c0.regs with X1 := 0x640#32, X10 := 512#32, X11 := v }
      eventMask := 512#32 }
  let cmd : BitVec 32 := (if neg then 0x80000000#32 else 0#32) |||
    BitVec.ofNat 32 (32 * (32 * h.val + idx.val))
  have hCmdMask : cmd &&& (2047 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (32 * (32 * h.val + idx.val)) := by
    have hall : ∀ (h' : Fin 2) (i' : Fin 32) (n' : Bool),
        (((if n' then 0x80000000#32 else 0#32) |||
          BitVec.ofNat 32 (32 * (32 * h'.val + i'.val))) &&&
          (2047 : Int64).toBitVec.setWidth 32) = BitVec.ofNat 32 (32 * (32 * h'.val + i'.val)) := by
      decide
    exact hall h idx neg
  have hTblAddr : BitVec.ofNat 32 (32 * (32 * h.val + idx.val)) +
    (1896 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (coreRodataBase 3 + 4 * (8 * (32 * h.val + idx.val))) := by
    rw [show (1896 : Int64).toBitVec.setWidth 32 = 1896#32 from by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, coreRodataBase, coreRodataWord, coreHwLen,
      coreTextBytes]
    have := h.isLt; have := idx.isLt; omega
  have h68 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h1 := coreIoExec_of_slBlock4 3 5 0x640 c3MaddS1Ops cw im1 [cmd]
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl (by
      dsimp only [SLBlock4Pre, c3MaddS1Ops, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3MaddS1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons, cw] at h1
  rcases h1 with ⟨he1, _, _, _, _⟩
  simp only [h32, hCmdMask, hTblAddr, BitVec.zero_add,
    show (0x640#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = 0x64e#32 from by decide] at he1
  let tblPtr := BitVec.ofNat 32 (coreRodataBase 3 + 4 * (8 * (32 * h.val + idx.val)))
  let c1 : BioCoreState :=
    { cw with
      pc := 0x64e#32
      regs := { cw.regs with
        X10 := c0.regs.X2 + 32#32, X11 := c0.regs.X2, X12 := tblPtr,
        X13 := BitVec.ofNat 32 (32 * (32 * h.val + idx.val)), X14 := cmd } }
  have hJ1 := coreIoExec_jal4_tgt 3 0x64e .x1 (-1582) 2 0x650#32 0x020#32 c1 im1
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      hload hnt hnp rfl
  let c2 : BioCoreState := { setSReg c1 .x1 0x650#32 with pc := 0x020#32 }
  have hTbl1 : readWords im1 tblPtr 8 = coreTblWords 3 h idx := by
    have h := readWords_rodata 3 hload (8 * (32 * h.val + idx.val)) 8 (by
      have := h.isLt; have := idx.isLt; simp [coreRodataLen]; omega)
    exact h
  have hrb3 : coreRodataBase 3 = 1896 := rfl
  have hsb3 : coreStackBase 3 = 0x0f78 := rfl
  have hTblNat : tblPtr.toNat = 1896 + 4 * (8 * (32 * h.val + idx.val)) := by
    dsimp only [tblPtr]; rw [hrb3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := h.isLt; have := idx.isLt; omega
  have hsp32 : (c0.regs.X2 + 32#32).toNat = c0.regs.X2.toNat + 32 :=
    bv32_add_k_toNat _ 32 (by omega)
  have hMul := fe_mul_exec_all 3 c2 im1 tVals (coreTblWords 3 h idx) hload hnt hnp rfl
    (by dsimp only [c2, setSReg, BioRegs.set, c1, cw]; exact hspLo)
    (by dsimp only [c2, setSReg, BioRegs.set, c1, cw]; omega)
    (by dsimp only [c2, setSReg, BioRegs.set, c1, cw]; exact hspAl)
    (by change coreStackBase 3 ≤ (c0.regs.X2 + 32#32).toNat; omega)
    (by change (c0.regs.X2 + 32#32).toNat + 32 ≤ 0x1000; omega)
    (by change (c0.regs.X2 + 32#32).toNat % 4 = 0; omega)
    (by change c0.regs.X2.toNat ≤ (c0.regs.X2 + 32#32).toNat ∨ _; omega)
    hspNe0 (by dsimp only [c2, setSReg, BioRegs.set, c1, cw]; omega)
    (by dsimp only [c2, setSReg, BioRegs.set, c1, cw]; exact hspAl) (.inl (Nat.le_refl _))
    (by change tblPtr.toNat + 32 ≤ 0x1000; rw [hTblNat]; have := h.isLt; have := idx.isLt; omega)
    (by change tblPtr.toNat % 4 = 0; rw [hTblNat]; omega)
    (by change _ ∨ tblPtr.toNat + 32 ≤ c0.regs.X2.toNat - 64; right; rw [hTblNat]
        have := h.isLt; have := idx.isLt; rw [hsb3] at hspLo; omega)
    hT1 hTbl1
  rcases hMul with ⟨c3, im2, heM, hrC, hAgM, hld2, hnt3, hnp3, hpc3, h3x1, h3x2, h3x10⟩
  dsimp only [c2, setSReg, BioRegs.set, c1, cw] at hpc3 h3x1 h3x2 h3x10 hrC hAgM
  have hpc650 : c3.pc = 0x650#32 := by rw [hpc3]; decide
  have hLw := coreIoExec_of_slBlock4 3 1 0x650 [(0x650, .lw .x1 .x2 68, 2)] c3 im2 []
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt3 hnp3 hpc650 (by
      dsimp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h68, h3x2]; exact ⟨isLocalWordAddr_add (by omega) hspAl (by decide), trivial⟩)
  dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hLw
  rcases hLw with ⟨heLw, _, _, _, _⟩
  have hra2 : im2.readWord ((c3.regs.X2 + 68#32).extractLsb' 2 10) = c0.regs.X1 := by
    rw [h3x2]
    have hi : ((c0.regs.X2 + 68#32).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 + 17 :=
      bv32_idx_add_k c0.regs.X2 17 (by omega) hspAl
    rw [hAgM _ (.inr (by omega)) (.inr (by rw [hsp32]; omega))]
    simp only [him1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  let c4 : BioCoreState := { c3 with pc := 0x652#32, regs := { c3.regs with X1 := c0.regs.X1 } }
  have heLw' : CoreIoExec 3 [(0x650#32, .pure)] (fun c im => c = c3 ∧ im = im2)
      (fun c im => c = c4 ∧ im = im2) := by
    have hpc652 : c3.pc + 2#32 = 0x652#32 := by rw [hpc650]; decide
    simpa only [h68, hra2, hpc652] using heLw
  have hJ2 := coreIoExec_jal4_tgt 3 0x652 .x0 (-230) 2 0x654#32 0x56c#32 c4 im2
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
      hld2 hnt3 hnp3 rfl
  dsimp only [setSReg] at hJ2
  have ⟨cF, heP, hntF, hnpF, hpcF, hfx1, hfx2⟩ :=
    c3_push_x18_exec { c4 with pc :=
      0x56c#32 } im2 (reduce512_8 (win4Mul16 tVals (coreTblWords 3 h idx)))
      hld2 hnt3 hnp3 rfl (by change c3.regs.X10.toNat + 32 ≤ 0x1000; rw [h3x10]; omega)
      (by change c3.regs.X10.toNat % 4 = 0; rw [h3x10]; omega)
      (by change readWords im2 c3.regs.X10 8 = _; rw [h3x10]; exact hrC)
  have hFull := ((((he1.trans hJ1).trans heM).trans heLw').trans hJ2).trans heP
  have hT2 : readWords im2 c0.regs.X2 8 = tVals := by
    have hEqT : readWords im2 c0.regs.X2 8 = readWords im1 c0.regs.X2 8 := by
      have hR : ∀ k (hk : k <
        8), im2.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
          im1.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk =>
        hAgM _ (.inr (by rw [bv32_idx_add_k c0.regs.X2 k (by omega) hspAl]; omega))
          (.inl (by rw [bv32_idx_add_k c0.regs.X2 k (by omega) hspAl, hsp32]; omega))
      have hReadEq : ∀ n (hn : n ≤ 8),
          readWords im2 (c0.regs.X2 + BitVec.ofNat 32 (4 * (8 - n))) n =
          readWords im1 (c0.regs.X2 + BitVec.ofNat 32 (4 * (8 - n))) n := by
        intro n hn; induction n with
        | zero => rfl
        | succ m ih =>
          unfold readWords
          have hadd : c0.regs.X2 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
              c0.regs.X2 + BitVec.ofNat 32 (4 * (8 - m)) := by
            rw [BitVec.add_assoc]; exact congrArg (c0.regs.X2 + ·)
              (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
          rw [hR (8 - (m + 1)) (by omega), hadd, ih (by omega)]
      have h8 := hReadEq 8 (Nat.le_refl _)
      have hz : c0.regs.X2 + BitVec.ofNat 32 (4 * (8 - 8)) = c0.regs.X2 := by simp
      rw [hz] at h8; exact h8
    exact hEqT.trans hT1
  have htr :
      ((((([(0x640#32, BioIoOp.fifoPop 3 cmd), (0x642#32, .pure), (0x646#32, .pure),
        (0x64a#32, .pure), (0x64c#32, .pure)] ++ [(0x64e#32, .pure)]) ++
        feMulTr 3) ++ [(0x650#32, .pure)]) ++ [(0x652#32, .pure)]) ++
        c3PushX18Tr (reduce512_8 (win4Mul16 tVals (coreTblWords 3 h idx)))) =
      [(0x640#32, BioIoOp.fifoPop 3 cmd), (0x642#32, .pure), (0x646#32, .pure),
        (0x64a#32, .pure), (0x64c#32, .pure), (0x64e#32, .pure)] ++
      feMulTr 3 ++ [(0x650#32, .pure), (0x652#32, .pure)] ++
      c3PushX18Tr (reduce512_8 (win4Mul16 tVals (coreTblWords 3 h idx))) := by
    generalize feMulTr 3 = m; generalize c3PushX18Tr _ = p
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [htr] at hFull
  refine hFull.conseq (fun _ _ h => h) ?_
  rintro c im ⟨rfl, rfl⟩
  refine ⟨hT2, hrC, fun w hw1 hw2 => ?_, hld2, hntF, hnpF, hpcF, hfx1, hfx2.trans h3x2⟩
  rw [hAgM w hw1 (by
      rw [hsp32]
      rcases hw2 with h | h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
      · exact .inr (by omega)),
    hag01 w (by
      rcases hw2 with h | h | h
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inr (by omega))]

public section

/-- **Core 3 `c3_madd_s1` (`0x0638 -> ret`):** waits `ev9`, pops `cmd` from FIFO3, computes
`C = reduce512_8 (win4Mul16 T tbl_2dxy[cmd & 0x7ff])` at `sp+32`, pushes `C` to FIFO2. -/
theorem c3_madd_s1_exec (c0 : BioCoreState) (im0 : Imem)
    (h : Fin 2) (idx : Fin 32) (neg : Bool) (tVals : List (BitVec 32))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x638#32)
    (hspLo : coreStackBase 3 + 64 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 72 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) (hspNe0 : c0.regs.X2 ≠ 0#32)
    (hT : readWords im0 c0.regs.X2 8 = tVals) :
    let cmd : BitVec 32 := (if neg then 0x80000000#32 else 0#32) |||
      BitVec.ofNat 32 (32 * (32 * h.val + idx.val))
    let tbl := coreTblWords 3 h idx
    let cOut := reduce512_8 (win4Mul16 tVals tbl)
    CoreIoExec 3 (c3MaddS1Tr cmd cOut) (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        readWords im c0.regs.X2 8 = tVals ∧
        readWords im (c0.regs.X2 + 32#32) 8 = cOut ∧
        (∀ w : BitVec 10,
          (w.toNat < c0.regs.X2.toNat / 4 - 16 ∨ c0.regs.X2.toNat / 4 ≤ w.toNat) →
          (w.toNat < c0.regs.X2.toNat / 4 + 8 ∨ w.toNat = c0.regs.X2.toNat / 4 + 16 ∨
            c0.regs.X2.toNat / 4 + 18 ≤ w.toNat) →
          im.readWord w = im0.readWord w) ∧
        coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.regs.X1 = c0.regs.X1 ∧ c.regs.X2 = c0.regs.X2) := by
  have h68 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
  have h512 : (512 : Int64).toBitVec.setWidth 32 = 512#32 := by decide
  have hPre := coreIoExec_of_slBlock4 3 2 0x638 c3MaddS1PreOps c0 im0 []
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c3MaddS1PreOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h68]
      exact ⟨isCoreStackAddr_add (by omega) (by omega) hspAl (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3MaddS1PreOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hPre
  rcases hPre with ⟨hePre, hld1, _, _, _⟩
  simp only [hpc, h68, h512, BitVec.zero_add,
    show (0x638#32 : BitVec 32) + 2#32 + 4#32 = 0x63e#32 from by decide] at hePre hld1
  let im1 := im0.writeWord ((c0.regs.X2 + 68#32).extractLsb' 2 10) c0.regs.X1
  let c0a : BioCoreState := { c0 with pc := 0x63e#32, regs := { c0.regs with X10 := 512#32 } }
  have hJ0 := coreIoExec_jal4_tgt 3 0x63e .x1 (-1592) 2 0x640#32 0x0006#32 c0a im1
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  let c0b : BioCoreState := { setSReg c0a .x1 0x640#32 with pc := 0x0006#32 }
  have hW := c3_wait_ev_exec c0b im1 hld1 hnt hnp rfl (by
    dsimp only [c0b, c0a, setSReg, BioRegs.set]; decide)
  have hW' : CoreIoExec 3 (c3WaitEvTr 512#32) (fun c im => c = c0b ∧ im = im1)
      (fun c im => ∃ v : BitVec 32,
        c = { c0 with
          pc := 0x640#32
          regs := { c0.regs with X1 := 0x640#32, X10 := 512#32, X11 := v }
          eventMask := 512#32 } ∧ im = im1) :=
    hW.conseq (fun _ _ h => h) fun c im ⟨v, hc, him⟩ => by
      refine ⟨v, ?_, him⟩
      rw [hc]
      dsimp only [c0b, c0a, setSReg, BioRegs.set]
      have hpcAnd : (0x640#32 : BitVec 32) &&& ~~~1#32 = 0x640#32 := by decide
      rw [hpcAnd]
  have hag01 : imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4 + 17) (c0.regs.X2.toNat / 4 + 18) :=
    by
    have hi : ((c0.regs.X2 + 68#32).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 + 17 :=
      bv32_idx_add_k c0.regs.X2 17 (by omega) hspAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hT1 : readWords im1 c0.regs.X2 8 = tVals := by
    rw [readWords_eq_of_agreeOutside hag01 (by omega) hspAl (.inl (by omega))]; exact hT
  have hTail := c3_madd_s1_tail_exec c0 im0 im1 h idx neg tVals hld1 hnt hnp hspLo hspHi hspAl
    hspNe0 rfl hT1 hag01
  have hAll := ((hePre.trans hJ0).trans hW').trans hTail
  simpa only [c3MaddS1Tr, List.append_assoc, List.cons_append, List.nil_append] using hAll

/-- **Core 3 `c3_add_x18_x19` (`0x0588 -> ret`):** pops `xs`<-FIFO2 and `ys`<-FIFO3 limb-7-first,
writes `pfAdd8 xs ys` to `a0[0..7]`, preserving `a0`, `sp`, `ra`. -/
theorem c3_add_x18_x19_exec (c0 : BioCoreState) (im0 : Imem) (xs ys : List (BitVec 32))
    (hxl : xs.length = 8) (hyl : ys.length = 8)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x588#32)
    (hOLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hOHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 (c3AddX18X19Tr xs ys) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = pfAdd8 xs ys ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  rcases xs with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  rcases ys with _ | ⟨y0,
    _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hyl
  rcases c0 with ⟨pc', ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, r11, r12, r13, r14, r15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hOLo hOHi hOAl ⊢
  subst tr; subst pw; subst pc'
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hm4_64 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hm28_64 : (-28 : Int64).toBitVec.setWidth 32 = 0xffffffe4#32 := by decide
  -- Init1 (0x588..0x598) + Init2 (0x59a..0x5aa) + j 0x5c4 (0x5ac)
  have hI1 := coreIoExec_of_slBlock4 3 6 0x588 c3AddInit1Ops
    ⟨0x588#32, ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, r11, r12, r13, r14, r15⟩,
     gm, em, false, none⟩ im0 [x7, y7] c3AddSubMadd_dec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3AddInit1Ops, Mini4Pre, execMini4, List.tail_cons]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial,
        trivial⟩)
  dsimp only [evalSLBlock4, c3AddInit1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hI1
  rcases hI1 with ⟨heI1, _, _, _, _⟩
  simp only [show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (0x588#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 =
      0x59a#32 from by decide] at heI1
  let cI1 : BioCoreState :=
    ⟨0x59a#32, ⟨ra, sp, r3', r4, (if (x7 + y7).ult y7 then 1#32 else 0#32) <<< 1, r6, r7, r8, r9,
      out0, r11, r12, (x7 + y7).ushiftRight 31, y7, x7 + y7⟩, gm, em, false, none⟩
  have hI2 := coreIoExec_of_slBlock4 3 7 0x59a c3AddInit2Ops cI1 im0 [] c3AddSubMadd_dec.2.1
    hload rfl rfl rfl (by dsimp only [SLBlock4Pre, c3AddInit2Ops, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, c3AddInit2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cI1] at hI2
  rcases hI2 with ⟨heI2, _, _, _, _⟩
  simp only [hm4_64, BitVec.zero_add, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide,
    show (0x59a#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      0x5ac#32 from by decide] at heI2
  let cin0 := ((if (x7 + y7).ult y7 then 1#32 else 0#32) <<< 1 ||| (x7 + y7).ushiftRight 31) * 19#32
  let hi7 := ((x7 + y7) <<< 1).ushiftRight 1
  let cI2 : BioCoreState :=
    ⟨0x5ac#32, ⟨ra, sp, r3', r4, cin0, r6, r7, 4#32, 19#32, out0 + 0xfffffffc#32, r11, r12,
      (x7 + y7).ushiftRight 31, y7, hi7⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt 3 0x5ac .x0 24 4 0x5b0#32 0x5c4#32 cI2 im0 c3AddSubMadd_dec.2.2.1
    (by decide) (by decide) hload rfl rfl rfl
  dsimp only [setSReg] at hJ
  -- Reusable step helper (0x5b0 ofs=0 or 0x5c4 ofs=4) + tail helper (0x5d8..0x5dc)
  have hStep : ∀ (pc : Nat) (ofs : Int64) (hpcOk : (pc = 0x5b0 ∧ ofs = 0) ∨ (pc = 0x5c4 ∧ ofs = 4))
      (c : BioCoreState) (im : Imem) (x y : BitVec 32) (hld : coreImemLoaded 3 im)
      (ht : c.trapped = false) (hp : c.pendingWb = none) (hpc' : c.pc = BitVec.ofNat 32 pc)
      (hOut : isCoreStackAddr 3 (c.regs.X10 + ofs.toBitVec.setWidth 32)),
      let st := pfAddStepA x y c.regs.X5
      let im' := im.writeWord ((c.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) st.1
      ∃ c' : BioCoreState,
        CoreIoExec 3 ([(BitVec.ofNat 32 pc, .fifoPop 2 x),
          (BitVec.ofNat 32 (pc + 2), .fifoPop 3 y)] ++
          purePcs ([4, 6, 8, 12, 16, 18].map fun d => BitVec.ofNat 32 (pc + d)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 20) ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
        c'.regs.X5 = st.2 ∧ c'.regs.X8 = c.regs.X8 ∧ c'.regs.X10 = c.regs.X10 ∧
          c'.regs.X15 = c.regs.X15 := by
    intro pc ofs hpcOk c im x y hld ht hp hpc' hOut
    rcases c with ⟨pcC, ⟨y1, y2, y3, y4, cin, y6, y7', y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩
    dsimp only at ht hp hpc' hOut ⊢; subst tr'; subst pw'; subst pcC
    have hst := (pfAddStep_c3_eq x y cin).1
    rcases hpcOk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hB := coreIoExec_of_slBlock4 3 8 0x5b0 (c3AddStepOps 0x5b0 0)
        ⟨0x5b0#32, ⟨y1, y2, y3, y4, cin, y6, y7', y8, y9, y10, y11, y12, y13, y14, y15⟩,
         gm', em', false, none⟩ im [x, y] c3AddSubMadd_dec.2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c3AddStepOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, List.tail_cons]
          exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial,
            hOut, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c3AddStepOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
      rcases hB with ⟨he, hld', _, _, _⟩
      have h1 : x + (y + cin) = (pfAddStepA x y cin).1 := congrArg Prod.fst hst
      have h2 : (if (y + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
          (if (x + (y + cin)).ult (y + cin) then 1#32 else 0#32) = (pfAddStepA x y cin).2 :=
        congrArg Prod.snd hst
      rw [h2, h1] at he; rw [h1] at hld'
      simp only [show (0x5b0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
        2#32 =
        BitVec.ofNat 32 (0x5b0 + 20) from by decide] at he hld'
      exact ⟨_, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hB := coreIoExec_of_slBlock4 3 8 0x5c4 (c3AddStepOps 0x5c4 4)
        ⟨0x5c4#32, ⟨y1, y2, y3, y4, cin, y6, y7', y8, y9, y10, y11, y12, y13, y14, y15⟩,
         gm', em', false, none⟩ im [x, y] c3AddSubMadd_dec.2.2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c3AddStepOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, List.tail_cons]
          exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial,
            hOut, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c3AddStepOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
      rcases hB with ⟨he, hld', _, _, _⟩
      have h1 : x + (y + cin) = (pfAddStepA x y cin).1 := congrArg Prod.fst hst
      have h2 : (if (y + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
          (if (x + (y + cin)).ult (y + cin) then 1#32 else 0#32) = (pfAddStepA x y cin).2 :=
        congrArg Prod.snd hst
      rw [h2, h1] at he; rw [h1] at hld'
      simp only [show (0x5c4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
        2#32 =
        BitVec.ofNat 32 (0x5c4 + 20) from by decide] at he hld'
      exact ⟨_, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTail : ∀ (c : BioCoreState) (im : Imem) (cnt : Nat) (h1 : 1 ≤ cnt) (h4 : cnt ≤ 4),
      coreImemLoaded 3 im → c.trapped = false → c.pendingWb = none → c.pc = 0x5d8#32 →
      c.regs.X8 = BitVec.ofNat 32 cnt →
      ∃ c' : BioCoreState,
        CoreIoExec 3 (purePcs ([0x5d8, 0x5da, 0x5dc].map (BitVec.ofNat 32)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im) ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt - 1 ≠ 0 then 0x5b0#32 else 0x5de#32) ∧
        c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧ c'.regs.X5 = c.regs.X5 ∧
        c'.regs.X8 = BitVec.ofNat 32 (cnt - 1) ∧ c'.regs.X10 = c.regs.X10 + 8#32 ∧
          c'.regs.X15 = c.regs.X15 := by
    intro c im cnt h1 h4 hld ht hp hpc' hcnt
    have hT := coreIoExec_of_slBlock4 3 2 0x5d8 c3AddTailOps c im [] c3AddSubMadd_dec.2.2.2.2.2.1
      hld ht hp hpc' (by dsimp only [SLBlock4Pre, c3AddTailOps, Mini4Pre, execMini4]; trivial)
    dsimp only [evalSLBlock4, c3AddTailOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hT
    rcases hT with ⟨heT, _, _, _, _⟩
    have hcnt' : c.regs.X8 + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) := by
      rw [hcnt]; exact bv32_ofNat_sub1 cnt h1 (by omega)
    simp only [hpc', h8_64, hm1_64, hcnt',
      show (0x5d8#32 : BitVec 32) + 2#32 + 2#32 = 0x5dc#32 from by decide] at heT
    let c1 : BioCoreState := { c with pc := 0x5dc#32, regs := { c.regs with
      X8 := BitVec.ofNat 32 (cnt - 1), X10 := c.regs.X10 + 8#32 } }
    have hBr := coreIoExec_branch4_tgt 3 0x5dc 1 .x8 .x0 (-44) 2 0x5b0#32 0x5de#32 c1 im
      c3AddSubMadd_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld ht hp rfl
    have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
      have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
      rcases hcc with rfl | rfl | rfl | rfl <;> decide
    have hpcE : (if (getSReg c1 .x8 != getSReg c1 .x0) = true then 0x5b0#32 else 0x5de#32) =
        (if cnt - 1 ≠ 0 then 0x5b0#32 else 0x5de#32) := by
      dsimp only [getSReg, BioRegs.get, c1]; simp only [hcond]
      by_cases hz : cnt - 1 ≠ 0 <;> simp [hz]
    exact ⟨_, heT.trans hBr, ht, hp, hpcE, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Unroll 1 + 2 + 2 + 2 steps cleanly via `rcases hst_i : pfAddStepA ...`
  rcases hst0 : pfAddStepA x0 y0 cin0 with ⟨r0, k1⟩
  rcases hst1 : pfAddStepA x1 y1 k1 with ⟨r1, k2⟩
  rcases hst2 : pfAddStepA x2 y2 k2 with ⟨r2, k3⟩
  rcases hst3 : pfAddStepA x3 y3 k3 with ⟨r3, k4⟩
  rcases hst4 : pfAddStepA x4 y4 k4 with ⟨r4', k5⟩
  rcases hst5 : pfAddStepA x5 y5 k5 with ⟨r5', k6⟩
  rcases hst6 : pfAddStepA x6 y6 k6 with ⟨r6', k7⟩
  have hAddC : ∀ k : Nat, out0 + 0xfffffffc#32 + BitVec.ofNat 32 (k + 4) =
    out0 + BitVec.ofNat 32 k := fun k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  -- Step 0 (limb 0) + Tail 0 (cnt 4 -> 3)
  have ⟨cS0, heS0, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x8, h1x10, h1x15⟩ :=
    hStep 0x5c4 4 (.inr ⟨rfl, rfl⟩) { cI2 with pc := 0x5c4#32 } im0 x0 y0 hload rfl rfl rfl
      (by
        dsimp only [cI2]; rw [h4_64, hAddC 0]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [cI2, h4_64, hAddC 0, BitVec.add_zero, hst0] at heS0 hld1 h1x5 h1x10
  have ⟨cT0, heT0, hntT0, hnpT0, hpcT0, ht0x1, ht0x2, ht0x5, ht0x8, ht0x10, ht0x15⟩ :=
    hTail cS0 _ 4 (by omega) (by omega) hld1 hnt1 hnp1 hpc1 h1x8
  -- Pair 1 (limbs 1, 2) + Tail 1 (cnt 3 -> 2)
  have hp1 : cT0.regs.X10 = out0 + 4#32 := by rw [ht0x10, h1x10]; exact hAddC 4
  have ⟨cS1, heS1, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x8, h2x10, h2x15⟩ :=
    hStep 0x5b0 0 (.inl ⟨rfl, rfl⟩) cT0 _ x1 y1 hld1 hntT0 hnpT0 (by simpa using hpcT0)
      (by
        rw [hp1, h0_64, BitVec.add_zero]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [hp1, h0_64, BitVec.add_zero, ht0x5, h1x5, hst1] at heS1 hld2 h2x5 h2x10
  have ⟨cS2, heS2, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x8, h3x10, h3x15⟩ :=
    hStep 0x5c4 4 (.inr ⟨rfl, rfl⟩) cS1 _ x2 y2 hld2 hnt2 hnp2 hpc2
      (by
        rw [h2x10, h4_64, show out0 + 4#32 + 4#32 = out0 + 8#32 from by rw [BitVec.add_assoc]; rfl]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h2x10, h4_64, show out0 + 4#32 + 4#32 = out0 + 8#32 from by rw [BitVec.add_assoc]; rfl,
    h2x5, hst2] at heS2 hld3 h3x5 h3x10
  have ⟨cT1, heT1, hntT1, hnpT1, hpcT1, ht1x1, ht1x2, ht1x5, ht1x8, ht1x10, ht1x15⟩ :=
    hTail cS2 _ 3 (by omega) (by omega) hld3 hnt3 hnp3 hpc3 (h3x8.trans (h2x8.trans ht0x8))
  -- Pair 2 (limbs 3, 4) + Tail 2 (cnt 2 -> 1)
  have hp2 : cT1.regs.X10 = out0 + 12#32 := by rw [ht1x10, h3x10, BitVec.add_assoc]; rfl
  have ⟨cS3, heS3, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x8, h4x10, h4x15⟩ :=
    hStep 0x5b0 0 (.inl ⟨rfl, rfl⟩) cT1 _ x3 y3 hld3 hntT1 hnpT1 (by simpa using hpcT1)
      (by
        rw [hp2, h0_64, BitVec.add_zero]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [hp2, h0_64, BitVec.add_zero, ht1x5, h3x5, hst3] at heS3 hld4 h4x5 h4x10
  have ⟨cS4, heS4, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x8, h5x10, h5x15⟩ :=
    hStep 0x5c4 4 (.inr ⟨rfl, rfl⟩) cS3 _ x4 y4 hld4 hnt4 hnp4 hpc4
      (by
        rw [h4x10, h4_64,
          show out0 + 12#32 + 4#32 = out0 + 16#32 from by rw [BitVec.add_assoc]; rfl]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h4x10, h4_64,
    show out0 + 12#32 + 4#32 = out0 + 16#32 from by rw [BitVec.add_assoc]; rfl,
    h4x5, hst4] at heS4 hld5 h5x5 h5x10
  have ⟨cT2, heT2, hntT2, hnpT2, hpcT2, ht2x1, ht2x2, ht2x5, ht2x8, ht2x10, ht2x15⟩ :=
    hTail cS4 _ 2 (by omega) (by omega) hld5 hnt5 hnp5 hpc5 (h5x8.trans (h4x8.trans ht1x8))
  -- Pair 3 (limbs 5, 6) + Tail 3 (cnt 1 -> 0)
  have hp3 : cT2.regs.X10 = out0 + 20#32 := by rw [ht2x10, h5x10, BitVec.add_assoc]; rfl
  have ⟨cS5, heS5, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x8, h6x10, h6x15⟩ :=
    hStep 0x5b0 0 (.inl ⟨rfl, rfl⟩) cT2 _ x5 y5 hld5 hntT2 hnpT2 (by simpa using hpcT2)
      (by
        rw [hp3, h0_64, BitVec.add_zero]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [hp3, h0_64, BitVec.add_zero, ht2x5, h5x5, hst5] at heS5 hld6 h6x5 h6x10
  have ⟨cS6, heS6, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, h7x5, h7x8, h7x10, h7x15⟩ :=
    hStep 0x5c4 4 (.inr ⟨rfl, rfl⟩) cS5 _ x6 y6 hld6 hnt6 hnp6 hpc6
      (by
        rw [h6x10, h4_64,
          show out0 + 20#32 + 4#32 = out0 + 24#32 from by rw [BitVec.add_assoc]; rfl]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h6x10, h4_64,
    show out0 + 20#32 + 4#32 = out0 + 24#32 from by rw [BitVec.add_assoc]; rfl,
    h6x5, hst6] at heS6 hld7 h7x5 h7x10
  have ⟨cT3, heT3, hntT3, hnpT3, hpcT3, ht3x1, ht3x2, ht3x5, _, ht3x10, ht3x15⟩ :=
    hTail cS6 _ 1 (by omega) (by omega) hld7 hnt7 hnp7 hpc7 (h7x8.trans (h6x8.trans ht2x8))
  -- End (0x5de..0x5e2) + ret (0x5e4)
  have hp4 : cT3.regs.X10 = out0 + 28#32 := by rw [ht3x10, h7x10, BitVec.add_assoc]; rfl
  have hx15eq : cT3.regs.X15 = hi7 := by
    rw [ht3x15, h7x15, h6x15, ht2x15, h5x15, h4x15, ht1x15, h3x15, h2x15, ht0x15, h1x15]
  have hx5eq : cT3.regs.X5 = k7 := by rw [ht3x5, h7x5]
  have hx1eq : cT3.regs.X1 = ra := by
    rw [ht3x1, h7x1, h6x1, ht2x1, h5x1, h4x1, ht1x1, h3x1, h2x1, ht0x1, h1x1]
  have hx2eq : cT3.regs.X2 = sp := by
    rw [ht3x2, h7x2, h6x2, ht2x2, h5x2, h4x2, ht1x2, h3x2, h2x2, ht0x2, h1x2]
  have hEnd :=
    coreIoExec_of_slBlock4 3 3 0x5de c3AddEndOps cT3 _ [] c3AddSubMadd_dec.2.2.2.2.2.2.2.1
    hld7 hntT3 hnpT3 (by simpa using hpcT3) (by
      dsimp only [SLBlock4Pre, c3AddEndOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h0_64, BitVec.add_zero, hp4]
      exact ⟨trivial, isCoreStackAddr_add hOLo (by omega) hOAl (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3AddEndOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEnd
  rcases hEnd with ⟨heE, hld8, _, _, _⟩
  have h28m28 : cT3.regs.X10 + 0xffffffe4#32 = out0 := by
    rw [hp4, BitVec.add_assoc, show (28#32 : BitVec 32) + 0xffffffe4#32 = 0#32 from by decide,
      BitVec.add_zero]
  have hsum7 : cT3.regs.X15 + cT3.regs.X5 = hi7 + k7 := by rw [hx15eq, hx5eq]
  have haddr7 : cT3.regs.X10 + 0#32 = out0 + 28#32 := by rw [BitVec.add_zero, hp4]
  simp only [h0_64, hm28_64, h28m28, hsum7, haddr7,
    show cT3.pc = 0x5de#32 by simpa using hpcT3,
    show (0x5de#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x5e4#32 from by decide] at heE hld8
  let imFin := writeWords8 im0 out0 r0 r1 r2 r3 r4' r5' r6' (hi7 + k7)
  have himFinEq : ((((((((im0.writeWord (out0.extractLsb' 2 10) r0).writeWord ((out0 +
    4#32).extractLsb' 2 10) r1).writeWord
      ((out0 + 8#32).extractLsb' 2 10) r2).writeWord ((out0 + 12#32).extractLsb' 2 10) r3).writeWord
      ((out0 + 16#32).extractLsb' 2 10) r4').writeWord ((out0 + 20#32).extractLsb' 2 10)
        r5').writeWord
      ((out0 + 24#32).extractLsb' 2 10) r6').writeWord ((out0 + 28#32).extractLsb' 2 10) (hi7 +
        k7)) = imFin := by
    simp only [imFin, writeWords8, BitVec.add_zero]
  rw [himFinEq] at hld8 heE
  have hld8' : coreImemLoaded 3 imFin := hld8
  let cPre : BioCoreState :=
    { cT3 with pc := 0x5e4#32, regs := { cT3.regs with X10 := out0, X15 := hi7 + k7 } }
  have hRet :=
    coreIoExec_jalr4 3 0x5e4 .x1 cPre imFin c3AddSubMadd_dec.2.2.2.2.2.2.2.2.1 hld8' hntT3 hnpT3 rfl
  let cF : BioCoreState := { cPre with pc := cT3.regs.X1 &&& ~~~1#32 }
  have hRet' : CoreIoExec 3 [(0x5e4#32, .pure)] (fun c im => c = cPre ∧ im = imFin)
      (fun c im => c = cF ∧ im = imFin) := hRet
  have heE' : CoreIoExec 3 (purePcs ([0x5de, 0x5e0, 0x5e2].map (BitVec.ofNat 32)))
      (fun c im => c = cT3 ∧ im = _) (fun c im => c = cPre ∧ im = imFin) := heE
  have hInitJ : CoreIoExec 3
      ([(0x588#32, .fifoPop 2 x7), (0x58a#32, .fifoPop 3 y7)] ++
       purePcs ([0x58c, 0x590, 0x594, 0x598, 0x59a, 0x59c, 0x5a0, 0x5a2, 0x5a4, 0x5a8, 0x5aa,
         0x5ac].map (BitVec.ofNat 32)))
      (fun c im => c = ⟨0x588#32,
        ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, r11, r12, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0)
      (fun c im => c = { cI2 with pc := 0x5c4#32 } ∧ im = im0) :=
    (heI1.trans heI2).trans hJ
  have hEndRet : CoreIoExec 3 (purePcs ([0x5de, 0x5e0, 0x5e2, 0x5e4].map (BitVec.ofNat 32)))
      (fun c im => c = cT3 ∧ im = _) (fun c im => c = cF ∧ im = imFin) := heE'.trans hRet'
  have hFull : CoreIoExec 3 (c3AddX18X19Tr [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5,
    y6, y7])
      (fun c im => c = ⟨0x588#32,
        ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, r11, r12, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0) (fun c im => c = cF ∧ im = imFin) :=
    (((((((((((hInitJ.trans heS0).trans heT0).trans heS1).trans heS2).trans heT1).trans
      heS3).trans heS4).trans heT2).trans heS5).trans heS6).trans heT3).trans hEndRet
  have hPfEq : [r0, r1, r2, r3, r4', r5', r6', hi7 + k7] =
      pfAdd8 [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5, y6, y7] := by
    unfold pfAdd8; dsimp only [cin0, hi7] at hst0 ⊢
    rw [hst0, ← (pfAddStep_c3_eq _ _ _).2, hst1, hst2, ← (pfAddStep_c3_eq _ _ _).2, hst3,
      hst4, ← (pfAddStep_c3_eq _ _ _).2, hst5, hst6]
  have ⟨hR8, hAg8⟩ := readWords_write8 im0 out0 hOHi hOAl r0 r1 r2 r3 r4' r5' r6' (hi7 + k7)
  exact ⟨cF, imFin, hFull, hPfEq ▸ hR8, hAg8, hld8, hntT3, hnpT3,
    by change cT3.regs.X1 &&& ~~~1#32 = _; rw [hx1eq],
    hx1eq, hx2eq, rfl⟩

private theorem c3SubStep_exec (c : BioCoreState) (im : Imem) (cnt : Nat)
    (h1 : 1 ≤ cnt) (h7le : cnt ≤ 7) (hv : BitVec 32)
    (hld : coreImemLoaded 3 im) (ht : c.trapped = false) (hp : c.pendingWb = none)
    (hpc' : c.pc = 0x60c#32) (hcnt : c.regs.X15 = BitVec.ofNat 32 cnt)
    (hO : isCoreStackAddr 3 c.regs.X10) (hD : isCoreStackAddr 3 c.regs.X12) :
    let sv := im.readWord (c.regs.X10.extractLsb' 2 10)
    let st := pfSubStep sv hv c.regs.X8
    let im' := (im.writeWord (c.regs.X12.extractLsb' 2 10) hv).writeWord
      (c.regs.X10.extractLsb' 2 10) st.1
    ∃ c' : BioCoreState,
      CoreIoExec 3 ([(0x60c#32, .pure), (0x60e#32, .fifoPop 3 hv)] ++
        purePcs ([0x610, 0x614, 0x616, 0x618, 0x61c, 0x61e].map (BitVec.ofNat 32)) ++
        [(0x620#32, .fifoPush 1 st.1)] ++
        purePcs ([0x622, 0x624, 0x626, 0x628, 0x62a].map (BitVec.ofNat 32)))
        (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
      coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if cnt - 1 ≠ 0 then 0x60c#32 else 0x62c#32) ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧ c'.regs.X5 = c.regs.X5 ∧
      c'.regs.X8 = st.2 ∧ c'.regs.X10 = c.regs.X10 + 4#32 ∧ c'.regs.X12 = c.regs.X12 + 4#32 ∧
      c'.regs.X15 = BitVec.ofNat 32 (cnt - 1) := by
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rcases c with ⟨pcC, ⟨y1, y2, y3, y4, y5, y6, y7', bor, y9, p0, y11, p2, y13, y14, y15⟩,
    gm', em', tr', pw'⟩
  dsimp only at ht hp hpc' hcnt hO hD ⊢; subst tr'; subst pw'; subst pcC; subst y15
  have hS1 := coreIoExec_of_slBlock4 3 7 0x60c c3SubStep1Ops
    ⟨0x60c#32, ⟨y1, y2, y3, y4, y5, y6, y7', bor, y9, p0, y11, p2, y13, y14, BitVec.ofNat 32 cnt⟩,
     gm', em', false, none⟩ im [hv] c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubStep1Ops, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨⟨hO.2.1, hO.2.2⟩, List.cons_ne_nil _ _, trivial, trivial, hD, trivial, trivial,
        trivial⟩)
  dsimp only [evalSLBlock4, c3SubStep1Ops, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hS1
  rcases hS1 with ⟨heS1, hld1, _, _, _⟩
  simp only [h0_64, BitVec.add_zero,
    show (0x60c#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 = 0x61e#32
      from by decide] at heS1 hld1
  let sv := im.readWord (p0.extractLsb' 2 10)
  let b1 : BitVec 32 := if sv.ult bor then 1#32 else 0#32
  let d1 := sv - bor
  let b2 : BitVec 32 := if d1.ult hv then 1#32 else 0#32
  let d2 := d1 - hv
  let im1 := im.writeWord (p2.extractLsb' 2 10) hv
  let c1 : BioCoreState :=
    ⟨0x61e#32, ⟨y1, y2, y3, y4, y5, y6, y7', b2, b1, p0, y11, p2, d2, hv, BitVec.ofNat 32 cnt⟩,
     gm', em', false, none⟩
  have hS2 := coreIoExec_of_slBlock4 3 6 0x61e c3SubStep2Ops c1 im1 []
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubStep2Ops, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c1]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨hO, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3SubStep2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1] at hS2
  rcases hS2 with ⟨heS2, hld2, _, _, _⟩
  have hcnt' : BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) :=
    bv32_ofNat_sub1 cnt h1 (by omega)
  simp only [h0_64, h4_64, hm1_64, BitVec.add_zero, hcnt',
    show (0x61e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x62a#32
      from by decide] at heS2 hld2
  let im2 := im1.writeWord (p0.extractLsb' 2 10) d2
  let c2 : BioCoreState :=
    ⟨0x62a#32, ⟨y1, y2, y3, y4, y5, y6, y7', b2 + b1, b1, p0 + 4#32, y11, p2 + 4#32, d2, hv,
      BitVec.ofNat 32 (cnt - 1)⟩, gm', em', false, none⟩
  have hBr := coreIoExec_branch4_tgt 3 0x62a 1 .x15 .x0 (-30) 2 0x60c#32 0x62c#32 c2 im2
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 rfl rfl rfl
  have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
    have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨ cnt = 7 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpcE : (if (getSReg c2 .x15 != getSReg c2 .x0) = true then 0x60c#32 else 0x62c#32) =
      (if cnt - 1 ≠ 0 then 0x60c#32 else 0x62c#32) := by
    dsimp only [getSReg, BioRegs.get, c2]; simp only [hcond]
    by_cases hz : cnt - 1 ≠ 0 <;> simp [hz]
  exact ⟨_, (heS1.trans heS2).trans hBr, hld2, rfl, rfl, hpcE, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def c3SubImF (im0 : Imem) (out0 dst2 : BitVec 32)
    (e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 32) : Imem :=
  let imI := im0.writeWord ((dst2 + 28#32).extractLsb' 2 10) h7
  let im0' := (imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10) e0
  let im1' := (im0'.writeWord ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord
    ((out0 + 4#32).extractLsb' 2 10) e1
  let im2' := (im1'.writeWord ((dst2 + 8#32).extractLsb' 2 10) h2).writeWord
    ((out0 + 8#32).extractLsb' 2 10) e2
  let im3' := (im2'.writeWord ((dst2 + 12#32).extractLsb' 2 10) h3).writeWord
    ((out0 + 12#32).extractLsb' 2 10) e3
  let im4' := (im3'.writeWord ((dst2 + 16#32).extractLsb' 2 10) h4).writeWord
    ((out0 + 16#32).extractLsb' 2 10) e4
  let im5' := (im4'.writeWord ((dst2 + 20#32).extractLsb' 2 10) h5).writeWord
    ((out0 + 20#32).extractLsb' 2 10) e5
  let im6' := (im5'.writeWord ((dst2 + 24#32).extractLsb' 2 10) h6).writeWord
    ((out0 + 24#32).extractLsb' 2 10) e6
  im6'.writeWord ((out0 + 28#32).extractLsb' 2 10) e7

private theorem c3Sub_mem_spec (im0 : Imem) (out0 dst2 : BitVec 32)
    (e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 32)
    (ha0Hi : out0.toNat + 32 ≤ 0x1000) (ha0Al : out0.toNat % 4 = 0)
    (ha2Hi : dst2.toNat + 32 ≤ 0x1000) (ha2Al : dst2.toNat % 4 = 0)
    (hDisj : out0.toNat + 32 ≤ dst2.toNat ∨ dst2.toNat + 32 ≤ out0.toNat) :
    let imF := c3SubImF im0 out0 dst2 e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 h5 h6 h7
    readWords imF out0 8 = [e0, e1, e2, e3, e4, e5, e6, e7] ∧
    readWords imF dst2 8 = [h0, h1, h2, h3, h4, h5, h6, h7] ∧
    (∀ w : BitVec 10,
      (w.toNat < out0.toNat / 4 ∨ out0.toNat / 4 + 8 ≤ w.toNat) →
      (w.toNat < dst2.toNat / 4 ∨ dst2.toNat / 4 + 8 ≤ w.toNat) →
      imF.readWord w = im0.readWord w) := by
  intro imF
  have hWr : ∀ (m : Imem) (x w : BitVec 10) (v : BitVec 32) (k : Nat),
      x.toNat = k → (m.writeWord x v).readWord w = if w.toNat = k then v else m.readWord w := by
    intro m x w v k hx
    rw [readWord_writeWord_ite, ← hx]
    by_cases h : w = x
    · subst h; simp
    · have hn : w.toNat ≠ x.toNat := fun ht => h (BitVec.eq_of_toNat_eq ht)
      simp [beq_false_of_ne h, hn]
  have hOidx : ∀ j < 8, ((out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10).toNat =
      out0.toNat / 4 + j := fun j hj => bv32_idx_add_k out0 j (by omega) ha0Al
  have hDidx : ∀ j < 8, ((dst2 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10).toNat =
      dst2.toNat / 4 + j := fun j hj => bv32_idx_add_k dst2 j (by omega) ha2Al
  have hO0 : (out0.extractLsb' 2 10).toNat = out0.toNat / 4 + 0 := by
    simpa [BitVec.add_zero] using hOidx 0 (by decide)
  have hD0 : (dst2.extractLsb' 2 10).toNat = dst2.toNat / 4 + 0 := by
    simpa [BitVec.add_zero] using hDidx 0 (by decide)
  have hFlat : ∀ w : BitVec 10, imF.readWord w =
      if w.toNat = out0.toNat / 4 + 7 then e7
      else if w.toNat = out0.toNat / 4 + 6 then e6
      else if w.toNat = dst2.toNat / 4 + 6 then h6
      else if w.toNat = out0.toNat / 4 + 5 then e5
      else if w.toNat = dst2.toNat / 4 + 5 then h5
      else if w.toNat = out0.toNat / 4 + 4 then e4
      else if w.toNat = dst2.toNat / 4 + 4 then h4
      else if w.toNat = out0.toNat / 4 + 3 then e3
      else if w.toNat = dst2.toNat / 4 + 3 then h3
      else if w.toNat = out0.toNat / 4 + 2 then e2
      else if w.toNat = dst2.toNat / 4 + 2 then h2
      else if w.toNat = out0.toNat / 4 + 1 then e1
      else if w.toNat = dst2.toNat / 4 + 1 then h1
      else if w.toNat = out0.toNat / 4 + 0 then e0
      else if w.toNat = dst2.toNat / 4 + 0 then h0
      else if w.toNat = dst2.toNat / 4 + 7 then h7
      else im0.readWord w := fun w => by
    dsimp only [imF, c3SubImF]
    rw [hWr _ _ w _ _ (hOidx 7 (by decide)), hWr _ _ w _ _ (hOidx 6 (by decide)),
      hWr _ _ w _ _ (hDidx 6 (by decide)), hWr _ _ w _ _ (hOidx 5 (by decide)),
      hWr _ _ w _ _ (hDidx 5 (by decide)), hWr _ _ w _ _ (hOidx 4 (by decide)),
      hWr _ _ w _ _ (hDidx 4 (by decide)), hWr _ _ w _ _ (hOidx 3 (by decide)),
      hWr _ _ w _ _ (hDidx 3 (by decide)), hWr _ _ w _ _ (hOidx 2 (by decide)),
      hWr _ _ w _ _ (hDidx 2 (by decide)), hWr _ _ w _ _ (hOidx 1 (by decide)),
      hWr _ _ w _ _ (hDidx 1 (by decide)), hWr _ _ w _ _ hO0,
      hWr _ _ w _ _ hD0, hWr _ _ w _ _ (hDidx 7 (by decide))]
  have hO : ∀ j (hj : j < 8), imF.readWord ((out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      [e0, e1, e2, e3, e4, e5, e6, e7][j]'(by simp; omega) := fun j hj => by
    rw [hFlat, hOidx j hj]
    have hcc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact ite_eq_left rfl | rw [ite_eq_right (by omega)])
  have hD : ∀ j (hj : j < 8), imF.readWord ((dst2 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      [h0, h1, h2, h3, h4, h5, h6, h7][j]'(by simp; omega) := fun j hj => by
    rw [hFlat, hDidx j hj]
    have hcc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact ite_eq_left rfl | rw [ite_eq_right (by omega)])
  refine ⟨?_, ?_, fun w hwo hwd => ?_⟩
  · simp only [readWords, BitVec.add_assoc,
      show (4#32 : BitVec 32) + 4#32 = 8#32 from by decide,
      show (8#32 : BitVec 32) + 4#32 = 12#32 from by decide,
      show (12#32 : BitVec 32) + 4#32 = 16#32 from by decide,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from by decide,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from by decide,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from by decide]
    rw [show imF.readWord (out0.extractLsb' 2 10) = e0 by
        simpa [BitVec.add_zero] using hO 0 (by decide),
      hO 1 (by decide), hO 2 (by decide), hO 3 (by decide), hO 4 (by decide),
      hO 5 (by decide), hO 6 (by decide), hO 7 (by decide)]
    rfl
  · simp only [readWords, BitVec.add_assoc,
      show (4#32 : BitVec 32) + 4#32 = 8#32 from by decide,
      show (8#32 : BitVec 32) + 4#32 = 12#32 from by decide,
      show (12#32 : BitVec 32) + 4#32 = 16#32 from by decide,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from by decide,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from by decide,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from by decide]
    rw [show imF.readWord (dst2.extractLsb' 2 10) = h0 by
        simpa [BitVec.add_zero] using hD 0 (by decide),
      hD 1 (by decide), hD 2 (by decide), hD 3 (by decide), hD 4 (by decide),
      hD 5 (by decide), hD 6 (by decide), hD 7 (by decide)]
    rfl
  · rw [hFlat]
    repeat (rw [ite_eq_right (by omega)])

/-- **Core 3 `c3_sub_pop_x19_push_x17` (`0x05e6 -> ret`):** pops `hVals`<-FIFO3 limb-7-first into
`a2[0..7]` (disjoint from `a0`), overwrites `a0[0..7]` with `E_neg = pfSub8 sVals hVals`, and
pushes `E_neg[0..7]` to FIFO1, preserving `a0`, `sp`, `ra`. -/
theorem c3_sub_pop_x19_push_x17_exec (c0 : BioCoreState) (im0 : Imem)
    (sVals hVals : List (BitVec 32))
    (hhl : hVals.length = 8) (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x5e6#32)
    (ha0Lo : coreStackBase 3 ≤ c0.regs.X10.toNat) (ha0Hi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (ha0Al : c0.regs.X10.toNat % 4 = 0)
    (ha2Lo : coreStackBase 3 ≤ c0.regs.X12.toNat) (ha2Hi : c0.regs.X12.toNat + 32 ≤ 0x1000)
    (ha2Al : c0.regs.X12.toNat % 4 = 0)
    (hDisj : c0.regs.X10.toNat + 32 ≤ c0.regs.X12.toNat ∨
      c0.regs.X12.toNat + 32 ≤ c0.regs.X10.toNat)
    (hS : readWords im0 c0.regs.X10 8 = sVals) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 3 (c3SubPopX19PushX17Tr sVals hVals) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = pfSub8 sVals hVals ∧
      readWords imF c0.regs.X12 8 = hVals ∧
      (∀ w : BitVec 10,
        (w.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
        (w.toNat < c0.regs.X12.toNat / 4 ∨ c0.regs.X12.toNat / 4 + 8 ≤ w.toNat) →
        imF.readWord w = im0.readWord w) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hsl : sVals.length = 8 := by rw [← hS, readWords_length]
  rcases sVals with _ | ⟨s0,
    _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hsl
  rcases hVals with _ | ⟨h0,
    _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hhl
  rcases c0 with ⟨pc', ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, out0, r11, dst2, r13, r14, r15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ha0Lo ha0Hi ha0Al ha2Lo ha2Hi ha2Al hDisj hS ⊢
  subst tr; subst pw; subst pc'
  have hrS : ∀ k (hk : k < 8), im0.readWord ((out0 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [s0, s1, s2, s3, s4, s5, s6, s7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hS ha0Hi ha0Al k hk
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm28_64 : (-28 : Int64).toBitVec.setWidth 32 = 0xffffffe4#32 := by decide
  -- Init1 (0x5e6..0x5f6) + Init2 (0x5f8..0x60a)
  have hI1 := coreIoExec_of_slBlock4 3 7 0x5e6 c3SubInit1Ops
    ⟨0x5e6#32, ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, out0, r11, dst2, r13, r14, r15⟩,
     gm, em, false, none⟩ im0 [h7] c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubInit1Ops, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h28_64]
      exact ⟨isLocalWordAddr_add (by omega) ha0Al (by decide), List.cons_ne_nil _ _, trivial,
        trivial, isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide), trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3SubInit1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hI1
  rcases hI1 with ⟨heI1, hldI1, _, _, _⟩
  simp only [h28_64, hrS 7 (by decide), show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (0x5e6#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 =
      0x5f8#32 from by decide] at heI1 hldI1
  let imI := im0.writeWord ((dst2 + 28#32).extractLsb' 2 10) h7
  let cI1 : BioCoreState :=
    ⟨0x5f8#32, ⟨ra, sp, r3, r4, r5, r6, r7, (if s7.ult h7 then 1#32 else 0#32) <<< 1,
      (s7 - h7).ushiftRight 31, out0, r11, dst2, s7 - h7, h7, r15⟩, gm, em, false, none⟩
  have hI2 := coreIoExec_of_slBlock4 3 7 0x5f8 c3SubInit2Ops cI1 imI []
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.1 hldI1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubInit2Ops, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, c3SubInit2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cI1] at hI2
  rcases hI2 with ⟨heI2, _, _, _, _⟩
  simp only [BitVec.zero_add, show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 from by decide,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 from by decide,
    show (0x5f8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 =
      0x60c#32 from by decide] at heI2
  let bor0 := ((if s7.ult h7 then 1#32 else 0#32) <<< 1 - (s7 - h7).ushiftRight 31 + 1#32) * 19#32
  let hi7 := 0x80000000#32 ||| (s7 - h7)
  let cI2 : BioCoreState :=
    ⟨0x60c#32, ⟨ra, sp, r3, r4, hi7, r6, r7, bor0, 19#32, out0, r11, dst2, s7 - h7, h7, 7#32⟩,
     gm, em, false, none⟩
  have hStep := c3SubStep_exec
  -- Unroll 7 steps cleanly via `rcases hst_i : pfSubStep ...`
  rcases hst0 : pfSubStep s0 h0 bor0 with ⟨e0, bor1⟩
  rcases hst1 : pfSubStep s1 h1 bor1 with ⟨e1, bor2⟩
  rcases hst2 : pfSubStep s2 h2 bor2 with ⟨e2, bor3⟩
  rcases hst3 : pfSubStep s3 h3 bor3 with ⟨e3, bor4⟩
  rcases hst4 : pfSubStep s4 h4 bor4 with ⟨e4, bor5⟩
  rcases hst5 : pfSubStep s5 h5 bor5 with ⟨e5, bor6⟩
  rcases hst6 : pfSubStep s6 h6 bor6 with ⟨e6, bor7⟩
  have hNeOD : ∀ i j : Nat, i < 8 → j < 8 →
      (out0 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (dst2 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj =>
    writeWord_idx_ne (by omega) ha0Al (by omega) ha2Al (by rcases hDisj with h | h <;> omega)
  have hNeOO : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      (out0 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj hij =>
    writeWord_idx_ne (by omega) ha0Al (by omega) ha0Al (by omega)
  -- Execute 7 steps (k = 0..6)
  have hS0 := hStep cI2 imI 7 (by omega) (by omega) h0 hldI1 rfl rfl rfl rfl
    (by simpa [cI2, BitVec.add_zero] using isCoreStackAddr_add (p := out0) (k :=
      0) ha0Lo (by omega) ha0Al (by decide))
    (by simpa [cI2, BitVec.add_zero] using isCoreStackAddr_add (p := dst2) (k :=
      0) ha2Lo (by omega) ha2Al (by decide))
  rcases hS0 with ⟨c0', he0, hld0, hnt0, hnp0, hpc0, h0x1, h0x2, h0x5, h0x8, h0x10, h0x12, h0x15⟩
  dsimp only [cI2] at h0x1 h0x2 h0x5 h0x10 h0x12
  have hr0 : imI.readWord (out0.extractLsb' 2 10) = s0 := by
    have hn := hNeOD 0 7 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn
    simp only [imI, readWord_writeWord_ite, beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]
    simpa [BitVec.add_zero] using hrS 0 (by decide)
  simp only [cI2, hr0, hst0] at he0 hld0 h0x8
  have hS1 := hStep c0' _ 6 (by omega) (by omega) h1 hld0 hnt0 hnp0 (by simpa using hpc0) h0x15
    (by rw [h0x10]; exact isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide))
    (by rw [h0x12]; exact isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide))
  rcases hS1 with ⟨c1', he1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x8, h1x10, h1x12, h1x15⟩
  have hr1 : ((imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10)
    e0).readWord
      ((out0 + 4#32).extractLsb' 2 10) = s1 := by
    have hn1 := hNeOO 1 0 (by decide) (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn1
    have hn2 := hNeOD 1 0 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn2
    simp only [imI, readWord_writeWord_ite, beq_false_of_ne hn1, beq_false_of_ne hn2,
      beq_false_of_ne (hNeOD 1 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrS 1 (by decide)
  simp only [h0x10, h0x12, h0x8, hr1, hst1] at he1 hld1 h1x8 h1x10 h1x12
  simp only [BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl] at h1x10 h1x12
  have hS2 := hStep c1' _ 5 (by omega) (by omega) h2 hld1 hnt1 hnp1 (by simpa using hpc1) h1x15
    (by rw [h1x10]; exact isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide))
    (by rw [h1x12]; exact isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide))
  rcases hS2 with ⟨c2', he2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x8, h2x10, h2x12, h2x15⟩
  have hr2 : ((((imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10)
    e0).writeWord
      ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord ((out0 + 4#32).extractLsb' 2 10) e1).readWord
      ((out0 + 8#32).extractLsb' 2 10) = s2 := by
    have hn1 := hNeOO 2 0 (by decide) (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn1
    have hn2 := hNeOD 2 0 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn2
    simp only [imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 2 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 2 1 (by decide) (by decide)), beq_false_of_ne hn1, beq_false_of_ne hn2,
      beq_false_of_ne (hNeOD 2 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrS 2 (by decide)
  simp only [h1x10, h1x12, h1x8, hr2, hst2] at he2 hld2 h2x8 h2x10 h2x12
  simp only [BitVec.add_assoc, show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl] at h2x10 h2x12
  have hS3 := hStep c2' _ 4 (by omega) (by omega) h3 hld2 hnt2 hnp2 (by simpa using hpc2) h2x15
    (by rw [h2x10]; exact isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide))
    (by rw [h2x12]; exact isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide))
  rcases hS3 with ⟨c3', he3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x8, h3x10, h3x12, h3x15⟩
  have hr3 : ((((((imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10)
    e0).writeWord
      ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord ((out0 + 4#32).extractLsb' 2 10) e1).writeWord
      ((dst2 + 8#32).extractLsb' 2 10) h2).writeWord ((out0 + 8#32).extractLsb' 2 10) e2).readWord
      ((out0 + 12#32).extractLsb' 2 10) = s3 := by
    have hn1 := hNeOO 3 0 (by decide) (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn1
    have hn2 := hNeOD 3 0 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn2
    simp only [imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 3 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 3 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 3 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 3 1 (by decide) (by decide)),
      beq_false_of_ne hn1, beq_false_of_ne hn2,
      beq_false_of_ne (hNeOD 3 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrS 3 (by decide)
  simp only [h2x10, h2x12, h2x8, hr3, hst3] at he3 hld3 h3x8 h3x10 h3x12
  simp only [BitVec.add_assoc, show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl] at h3x10 h3x12
  have hS4 := hStep c3' _ 3 (by omega) (by omega) h4 hld3 hnt3 hnp3 (by simpa using hpc3) h3x15
    (by rw [h3x10]; exact isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide))
    (by rw [h3x12]; exact isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide))
  rcases hS4 with ⟨c4', he4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x8, h4x10, h4x12, h4x15⟩
  have hr4 : ((((((((imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10)
    e0).writeWord
      ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord ((out0 + 4#32).extractLsb' 2 10) e1).writeWord
      ((dst2 + 8#32).extractLsb' 2 10) h2).writeWord ((out0 + 8#32).extractLsb' 2 10) e2).writeWord
      ((dst2 + 12#32).extractLsb' 2 10) h3).writeWord ((out0 + 12#32).extractLsb' 2 10) e3).readWord
      ((out0 + 16#32).extractLsb' 2 10) = s4 := by
    have hn1 := hNeOO 4 0 (by decide) (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn1
    have hn2 := hNeOD 4 0 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn2
    simp only [imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 4 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 3 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 4 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 4 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 1 (by decide) (by decide)),
      beq_false_of_ne hn1, beq_false_of_ne hn2,
      beq_false_of_ne (hNeOD 4 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrS 4 (by decide)
  simp only [h3x10, h3x12, h3x8, hr4, hst4] at he4 hld4 h4x8 h4x10 h4x12
  simp only [BitVec.add_assoc, show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl] at h4x10 h4x12
  have hS5 := hStep c4' _ 2 (by omega) (by omega) h5 hld4 hnt4 hnp4 (by simpa using hpc4) h4x15
    (by rw [h4x10]; exact isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide))
    (by rw [h4x12]; exact isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide))
  rcases hS5 with ⟨c5', he5, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x8, h5x10, h5x12, h5x15⟩
  have hr5 : ((((((((((imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10)
    e0).writeWord
      ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord ((out0 + 4#32).extractLsb' 2 10) e1).writeWord
      ((dst2 + 8#32).extractLsb' 2 10) h2).writeWord ((out0 + 8#32).extractLsb' 2 10) e2).writeWord
      ((dst2 + 12#32).extractLsb' 2 10) h3).writeWord ((out0 + 12#32).extractLsb' 2 10)
        e3).writeWord
      ((dst2 + 16#32).extractLsb' 2 10) h4).writeWord ((out0 + 16#32).extractLsb' 2 10) e4).readWord
      ((out0 + 20#32).extractLsb' 2 10) = s5 := by
    have hn1 := hNeOO 5 0 (by decide) (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn1
    have hn2 := hNeOD 5 0 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn2
    simp only [imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 5 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 4 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 5 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 3 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 5 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 5 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 1 (by decide) (by decide)),
      beq_false_of_ne hn1, beq_false_of_ne hn2,
      beq_false_of_ne (hNeOD 5 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrS 5 (by decide)
  simp only [h4x10, h4x12, h4x8, hr5, hst5] at he5 hld5 h5x8 h5x10 h5x12
  simp only [BitVec.add_assoc, show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl] at h5x10 h5x12
  have hS6 := hStep c5' _ 1 (by omega) (by omega) h6 hld5 hnt5 hnp5 (by simpa using hpc5) h5x15
    (by rw [h5x10]; exact isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide))
    (by rw [h5x12]; exact isCoreStackAddr_add ha2Lo (by omega) ha2Al (by decide))
  rcases hS6 with ⟨c6', he6, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x8, h6x10, h6x12, _⟩
  have hr6 : ((((((((((((imI.writeWord (dst2.extractLsb' 2 10) h0).writeWord (out0.extractLsb' 2 10)
    e0).writeWord
      ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord ((out0 + 4#32).extractLsb' 2 10) e1).writeWord
      ((dst2 + 8#32).extractLsb' 2 10) h2).writeWord ((out0 + 8#32).extractLsb' 2 10) e2).writeWord
      ((dst2 + 12#32).extractLsb' 2 10) h3).writeWord ((out0 + 12#32).extractLsb' 2 10)
        e3).writeWord
      ((dst2 + 16#32).extractLsb' 2 10) h4).writeWord ((out0 + 16#32).extractLsb' 2 10)
        e4).writeWord
      ((dst2 + 20#32).extractLsb' 2 10) h5).writeWord ((out0 + 20#32).extractLsb' 2 10) e5).readWord
      ((out0 + 24#32).extractLsb' 2 10) = s6 := by
    have hn1 := hNeOO 6 0 (by decide) (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn1
    have hn2 := hNeOD 6 0 (by decide) (by decide); rw [show (4 * 0 : Nat) = 0 from rfl,
      BitVec.add_zero] at hn2
    simp only [imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 6 5 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 5 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 4 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 3 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 1 (by decide) (by decide)),
      beq_false_of_ne hn1, beq_false_of_ne hn2,
      beq_false_of_ne (hNeOD 6 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrS 6 (by decide)
  simp only [h5x10, h5x12, h5x8, hr6, hst6] at he6 hld6 h6x8 h6x10 h6x12
  simp only [BitVec.add_assoc, show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl] at h6x10 h6x12
  -- End (0x62c..0x634) + ret (0x636)
  have hx5eq : c6'.regs.X5 = hi7 := by
    rw [h6x5, h5x5, h4x5, h3x5, h2x5, h1x5, h0x5]
  have hx1eq : c6'.regs.X1 = ra := by
    rw [h6x1, h5x1, h4x1, h3x1, h2x1, h1x1, h0x1]
  have hx2eq : c6'.regs.X2 = sp := by
    rw [h6x2, h5x2, h4x2, h3x2, h2x2, h1x2, h0x2]
  have hEnd := coreIoExec_of_slBlock4 3 4 0x62c c3SubEndOps c6' _ []
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld6 hnt6 hnp6 (by simpa using hpc6) (by
      dsimp only [SLBlock4Pre, c3SubEndOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h0_64, BitVec.add_zero, h6x10]
      exact ⟨trivial, isCoreStackAddr_add ha0Lo (by omega) ha0Al (by decide), trivial, trivial,
        trivial⟩)
  dsimp only [evalSLBlock4, c3SubEndOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEnd
  rcases hEnd with ⟨heE, hldF, _, _, _⟩
  have h28m28 : c6'.regs.X10 + 0xffffffe4#32 = out0 := by
    rw [h6x10, BitVec.add_assoc, show (28#32 : BitVec 32) + 0xffffffe4#32 = 0#32 from by decide,
      BitVec.add_zero]
  have hdiff7 : c6'.regs.X5 - c6'.regs.X8 = hi7 - bor7 := by rw [hx5eq, h6x8]
  have haddr7 : c6'.regs.X10 + 0#32 = out0 + 28#32 := by rw [BitVec.add_zero, h6x10]
  simp only [h0_64, hm28_64, h28m28, hdiff7, haddr7,
    show c6'.pc = 0x62c#32 by simpa using hpc6,
    show (0x62c#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 = 0x636#32 from by decide] at heE hldF
  let imFin := ((((((((((((((imI.writeWord (dst2.extractLsb' 2 10)
    h0).writeWord (out0.extractLsb' 2 10) e0).writeWord
    ((dst2 + 4#32).extractLsb' 2 10) h1).writeWord ((out0 + 4#32).extractLsb' 2 10) e1).writeWord
    ((dst2 + 8#32).extractLsb' 2 10) h2).writeWord ((out0 + 8#32).extractLsb' 2 10) e2).writeWord
    ((dst2 + 12#32).extractLsb' 2 10) h3).writeWord ((out0 + 12#32).extractLsb' 2 10) e3).writeWord
    ((dst2 + 16#32).extractLsb' 2 10) h4).writeWord ((out0 + 16#32).extractLsb' 2 10) e4).writeWord
    ((dst2 + 20#32).extractLsb' 2 10) h5).writeWord ((out0 + 20#32).extractLsb' 2 10) e5).writeWord
    ((dst2 + 24#32).extractLsb' 2 10) h6).writeWord ((out0 + 24#32).extractLsb' 2 10) e6).writeWord
    ((out0 + 28#32).extractLsb' 2 10) (hi7 - bor7)
  let cPre : BioCoreState :=
    { c6' with pc := 0x636#32, regs := { c6'.regs with X10 := out0, X15 := hi7 - bor7 } }
  have hRet := coreIoExec_jalr4 3 0x636 .x1 cPre imFin
    c3AddSubMadd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hldF hnt6 hnp6 rfl
  let cF : BioCoreState := { cPre with pc := c6'.regs.X1 &&& ~~~1#32 }
  have hRet' : CoreIoExec 3 [(0x636#32, .pure)] (fun c im => c = cPre ∧ im = imFin)
      (fun c im => c = cF ∧ im = imFin) := hRet
  have hPfSub : pfSub8 [s0, s1, s2, s3, s4, s5, s6, s7] [h0, h1, h2, h3, h4, h5, h6, h7] =
      [e0, e1, e2, e3, e4, e5, e6, hi7 - bor7] := by
    unfold pfSub8; dsimp only [bor0, hi7] at hst0 ⊢
    rw [hst0, hst1, hst2, hst3, hst4, hst5, hst6]
  have hInit : CoreIoExec 3
      ([(0x5e6#32, .pure), (0x5e8#32, .fifoPop 3 h7)] ++
       purePcs ([0x5ea, 0x5ee, 0x5f0, 0x5f2, 0x5f6, 0x5f8, 0x5fa, 0x5fc, 0x5fe, 0x602, 0x606,
         0x60a].map (BitVec.ofNat 32)))
      (fun c im => c = ⟨0x5e6#32,
        ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, out0, r11, dst2, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0) (fun c im => c = cI2 ∧ im = imI) := heI1.trans heI2
  have hEndRet : CoreIoExec 3
      [(0x62c#32, .pure), (0x630#32, .pure), (0x632#32, .fifoPush 1 (hi7 - bor7)),
       (0x634#32, .pure), (0x636#32, .pure)]
      (fun c im => c = c6' ∧ im = _) (fun c im => c = cF ∧ im = imFin) := heE.trans hRet'
  have hFull : CoreIoExec 3 (c3SubPopX19PushX17Tr [s0, s1, s2, s3, s4, s5, s6, s7] [h0, h1, h2, h3,
    h4, h5, h6, h7])
      (fun c im => c = ⟨0x5e6#32,
        ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, out0, r11, dst2, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0) (fun c im => c = cF ∧ im = imFin) := by
    unfold c3SubPopX19PushX17Tr; rw [hPfSub]; dsimp only
    exact (((((((hInit.trans he0).trans he1).trans he2).trans he3).trans he4).trans he5).trans
      he6).trans hEndRet
  obtain ⟨hR_O, hR_D, hFrame⟩ := c3Sub_mem_spec im0 out0 dst2
    e0 e1 e2 e3 e4 e5 e6 (hi7 - bor7) h0 h1 h2 h3 h4 h5 h6 h7 ha0Hi ha0Al ha2Hi ha2Al hDisj
  exact ⟨cF, imFin, hFull, hPfSub ▸ hR_O, hR_D, hFrame,
    hldF, hnt6, hnp6, by change c6'.regs.X1 &&& ~~~1#32 = _; rw [hx1eq], hx1eq, hx2eq, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
