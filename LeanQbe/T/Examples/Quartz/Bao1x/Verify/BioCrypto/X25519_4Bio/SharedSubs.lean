/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath2
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Shared Multi-Core Machine-Code Kernels (`X25519_4Bio.SharedSubs`)

Zero-Kraken-TCB verified `CoreIoExec` specifications for kernels shared across
`x25519_4core_c{0,1,2,3}`:
1. `cswap2x_exec`: 4×-unrolled 2-iteration `CSWAP_SP_FUSED_2X` (C0, C1, C3).
2. `reduce512_exec`: 91-instruction single-pass limb-7-first `.Lreduce512` + `ret` (C0, C1, C2).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord getSReg setSReg bv32_even_and_not1)

/-! ## 1. Pure-BitVec Trace Builders & `CSWAP_SP_FUSED_2X` (C0, C1, C3) -/

@[expose] public section

/-- Helper: trace of pure-local PCs. -/
def purePcs (pcs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pcs.map (·, .pure)

/-- Exact 7-instruction IO trace of one limb of `CSWAP_SP_FUSED_2X`. -/
def cswapLimbTr (pc : Nat) (pushFid popFid : FifoId) (a b : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure),
   (BitVec.ofNat 32 (pc + 2), .fifoPush pushFid a),
   (BitVec.ofNat 32 (pc + 4), .fifoPop popFid b),
   (BitVec.ofNat 32 (pc + 6), .pure),
   (BitVec.ofNat 32 (pc + 8), .pure),
   (BitVec.ofNat 32 (pc + 10), .pure),
   (BitVec.ofNat 32 (pc + 12), .pure)]

/-- Exact 31-instruction IO trace of one 4-limb iteration of `CSWAP_SP_FUSED_2X`. -/
def cswap4Tr (pc : Nat) (pushFid popFid : FifoId)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  cswapLimbTr pc pushFid popFid a0 b0 ++
  cswapLimbTr (pc + 14) pushFid popFid a1 b1 ++
  cswapLimbTr (pc + 28) pushFid popFid a2 b2 ++
  cswapLimbTr (pc + 42) pushFid popFid a3 b3 ++
  [(BitVec.ofNat 32 (pc + 56), .pure),
   (BitVec.ofNat 32 (pc + 58), .pure),
   (BitVec.ofNat 32 (pc + 60), .pure)]

/-- Exact 62-instruction IO trace of full 8-limb `CSWAP_SP_FUSED_2X` (2 × 4 limbs). -/
def cswap2xTr (pc : Nat) (pushFid popFid : FifoId) (a b : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  match a, b with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    cswap4Tr pc pushFid popFid a0 a1 a2 a3 b0 b1 b2 b3 ++
    cswap4Tr pc pushFid popFid a4 a5 a6 a7 b4 b5 b6 b7
  | _, _ => []

/-- Base PC and FIFO IDs of `CSWAP_SP_FUSED_2X` for cores 0, 1, 3. -/
def cswap2xCfg (cid : CoreId) : Nat × FifoId × FifoId :=
  match cid.val with
  | 0 => (0x0d20, 2, 0)
  | 1 => (0x0c8c, 3, 1)
  | _ => (0x0eb4, 1, 3)

theorem cswap2xTr_pcs (pc : Nat) (pushFid popFid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    (cswap2xTr pc pushFid popFid a b).map Prod.fst =
      (cswap2xTr pc pushFid popFid (List.replicate 8 0#32) (List.replicate 8 0#32)).map
        Prod.fst := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hb
  rfl

end

private noncomputable def cswapLimbOps (pc : Nat) (ofs : Int64) (pushFid popFid : FifoId) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x10 ofs, 2),
   (pc + 2, .fifoPush pushFid .x13, 2),
   (pc + 4, .fifoPop .x14 popFid, 2),
   (pc + 6, .bin .xor .x14 .x14 .x13, 2),
   (pc + 8, .bin .and .x14 .x14 .x12, 2),
   (pc + 10, .bin .xor .x13 .x13 .x14, 2),
   (pc + 12, .sw .x13 .x10 ofs, 2)]

private noncomputable def cswapTailOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .imm .addi .x10 .x10 16, 2), (pc + 2, .imm .addi .x11 .x11 (-1), 2)]

private theorem bv32_add_ofNat_step (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem isLocalWordAddr_of_stack {cid : CoreId} {a : BitVec 32}
    (h : isCoreStackAddr cid a) : isLocalWordAddr a :=
  ⟨h.2.1, h.2.2⟩

private theorem cswapLimb_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (pushFid popFid : FifoId)
    (c0 : BioCoreState) (im0 : Imem) (bVal : BitVec 32)
    (hdec : decodeSLBlock4 cid pc 7 = some (cswapLimbOps pc ofs pushFid popFid))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (haddr : isCoreStackAddr cid (c0.regs.X10 + ofs.toBitVec.setWidth 32)) :
    let idx := (c0.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10
    let aVal := im0.readWord idx
    let wVal := aVal ^^^ ((bVal ^^^ aVal) &&& c0.regs.X12)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (cswapLimbTr pc pushFid popFid aVal bVal)
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord idx wVal ∧
      coreImemLoaded cid im1 ∧ imemAgreeOutside im0 im1 (coreStackWord cid) 1024 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 14) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1', x2', x3', x4', x5', x6', x7', x8', x9', x10', x11', x12', x13', x14',
    x15'⟩,
    gm', em', tr', pw'⟩
  dsimp only at hnt hnp hpc haddr ⊢
  subst tr'; subst pw'; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1', x2', x3', x4', x5', x6', x7', x8', x9', x10', x11', x12', x13', x14',
      x15'⟩,
     gm', em', false, none⟩
  have hpre : SLBlock4Pre cid (cswapLimbOps pc ofs pushFid popFid) c0' im0 [bVal] := by
    dsimp only [SLBlock4Pre, cswapLimbOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg, c0']
    exact ⟨isLocalWordAddr_of_stack haddr, trivial, by simp, trivial, trivial, trivial, haddr,
      trivial⟩
  have h := coreIoExec_of_slBlock4 cid 7 pc (cswapLimbOps pc ofs pushFid popFid) c0' im0 [bVal]
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, cswapLimbOps, execMini4, evalBinOp4, getSReg, setSReg,
    List.headD, List.tail, c0'] at h
  rcases h with ⟨hexec, hld1, hag1, hnt1, hnp1⟩
  refine ⟨_, _, hexec, rfl, hld1, hag1, hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [bv32_add_ofNat_step]

private theorem cswapTailBr_exec (cid : CoreId) (pc : Nat)
    (c4 : BioCoreState) (im4 : Imem)
    (hdt : decodeSLBlock4 cid (pc + 56) 2 = some (cswapTailOps (pc + 56)))
    (hbr : checkBranch4At cid (pc + 60) 1 .x11 .x0 (-60) 2 = true)
    (hload : coreImemLoaded cid im4) (hnt : c4.trapped = false) (hnp : c4.pendingWb = none)
    (hpc : c4.pc = BitVec.ofNat 32 (pc + 56))
    (hpclt : pc + 62 < 2 ^ 32) (hpceven : pc % 2 = 0) :
    ∃ c5 : BioCoreState,
      CoreIoExec cid
        [(BitVec.ofNat 32 (pc + 56), .pure), (BitVec.ofNat 32 (pc + 58), .pure),
         (BitVec.ofNat 32 (pc + 60), .pure)]
        (fun c im => c = c4 ∧ im = im4)
        (fun c im => c = c5 ∧ im = im4) ∧
      c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = (if (c4.regs.X11 + 0xffffffff#32 != 0#32) then BitVec.ofNat 32 pc
        else BitVec.ofNat 32 (pc + 62)) ∧
      c5.regs.X1 = c4.regs.X1 ∧ c5.regs.X2 = c4.regs.X2 ∧ c5.regs.X6 = c4.regs.X6 ∧
      c5.regs.X10 = c4.regs.X10 + 16#32 ∧ c5.regs.X11 = c4.regs.X11 + 0xffffffff#32 ∧
      c5.regs.X12 = c4.regs.X12 ∧ c5.gpioMask = c4.gpioMask ∧ c5.eventMask = c4.eventMask := by
  rcases c4 with ⟨pc4, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc4
  let c4' : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 56), ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have htPre : SLBlock4Pre cid (cswapTailOps (pc + 56)) c4' im4 [] := by
    dsimp only [SLBlock4Pre, cswapTailOps, Mini4Pre, execMini4]; exact ⟨trivial, trivial, trivial⟩
  have ht := coreIoExec_of_slBlock4 cid 2 (pc + 56) (cswapTailOps (pc + 56)) c4' im4 []
    hdt hload rfl rfl rfl htPre
  dsimp only [evalSLBlock4, cswapTailOps, execMini4, evalImmOp4, getSReg, setSReg, c4'] at ht
  rcases ht with ⟨het, hld5, _, hnt5, hnp5⟩
  let c4'' : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 56) + 2#32 + 2#32,
     ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9,
      x10 + (16 : Int64).toBitVec.setWidth 32,
      x11 + (-1 : Int64).toBitVec.setWidth 32, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpc5 : c4''.pc = BitVec.ofNat 32 (pc + 60) := by
    dsimp only [c4'']; simp only [bv32_add_ofNat_step]
  have h60 : ((-60 : Int64).toBitVec.setWidth 32).toNat = 4294967236 := by decide
  have hbrExec := coreIoExec_branch4_tgt cid (pc + 60) 1 .x11 .x0 (-60) 2
    (BitVec.ofNat 32 pc) (BitVec.ofNat 32 (pc + 62)) c4'' im4 hbr
    (by
      have hsub : BitVec.ofNat 32 (pc + 60) + (-60 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 pc := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h60]
        omega
      rw [hsub]; exact bv32_even_and_not1 hpceven (by omega))
    (by simp only [bv32_add_ofNat_step])
    hld5 rfl rfl hpc5
  dsimp only [getSReg, c4''] at hbrExec
  have hcomp := het.trans hbrExec
  have htr : [(BitVec.ofNat 32 (pc + 56), BioIoOp.pure), (BitVec.ofNat 32 (pc + 56 + 2), .pure)] ++
      [(BitVec.ofNat 32 (pc + 60), .pure)] =
      [(BitVec.ofNat 32 (pc + 56), .pure), (BitVec.ofNat 32 (pc + 58), .pure),
       (BitVec.ofNat 32 (pc + 60), .pure)] := by
    simp [Nat.add_assoc]
  rw [htr] at hcomp
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  refine ⟨_, hcomp, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · dsimp only [c4'']; rw [hm1]; rfl
  · dsimp only [c4'']; rw [h16]
  · dsimp only [c4'']; rw [hm1]

private theorem cswap4_exec (cid : CoreId) (pc : Nat) (pushFid popFid : FifoId)
    (c0 : BioCoreState) (im0 : Imem) (b0 b1 b2 b3 : BitVec 32)
    (hd0 : decodeSLBlock4 cid pc 7 = some (cswapLimbOps pc 0 pushFid popFid))
    (hd1 : decodeSLBlock4 cid (pc + 14) 7 = some (cswapLimbOps (pc + 14) 4 pushFid popFid))
    (hd2 : decodeSLBlock4 cid (pc + 28) 7 = some (cswapLimbOps (pc + 28) 8 pushFid popFid))
    (hd3 : decodeSLBlock4 cid (pc + 42) 7 = some (cswapLimbOps (pc + 42) 12 pushFid popFid))
    (hdt : decodeSLBlock4 cid (pc + 56) 2 = some (cswapTailOps (pc + 56)))
    (hbr : checkBranch4At cid (pc + 60) 1 .x11 .x0 (-60) 2 = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hpclt : pc + 62 < 2 ^ 32) (hpceven : pc % 2 = 0)
    (hbase : coreStackBase cid ≤ c0.regs.X10.toNat) (hhi : c0.regs.X10.toNat + 16 ≤ 0x1000)
    (hal : c0.regs.X10.toNat % 4 = 0) :
    let idx0 := c0.regs.X10.extractLsb' 2 10
    let idx1 := (c0.regs.X10 + 4#32).extractLsb' 2 10
    let idx2 := (c0.regs.X10 + 8#32).extractLsb' 2 10
    let idx3 := (c0.regs.X10 + 12#32).extractLsb' 2 10
    let a0 := im0.readWord idx0
    let a1 := im0.readWord idx1
    let a2 := im0.readWord idx2
    let a3 := im0.readWord idx3
    let m := c0.regs.X12
    ∃ (c5 : BioCoreState) (im4 : Imem),
      CoreIoExec cid (cswap4Tr pc pushFid popFid a0 a1 a2 a3 b0 b1 b2 b3)
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c5 ∧ im = im4) ∧
      im4.readWord idx0 = (a0 ^^^ ((b0 ^^^ a0) &&& m)) ∧
      im4.readWord idx1 = (a1 ^^^ ((b1 ^^^ a1) &&& m)) ∧
      im4.readWord idx2 = (a2 ^^^ ((b2 ^^^ a2) &&& m)) ∧
      im4.readWord idx3 = (a3 ^^^ ((b3 ^^^ a3) &&& m)) ∧
      imemAgreeOutside im0 im4 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 4) ∧
      coreImemLoaded cid im4 ∧
      c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = (if (c0.regs.X11 + 0xffffffff#32 != 0#32) then BitVec.ofNat 32 pc
        else BitVec.ofNat 32 (pc + 62)) ∧
      c5.regs.X1 = c0.regs.X1 ∧ c5.regs.X2 = c0.regs.X2 ∧ c5.regs.X6 = c0.regs.X6 ∧
      c5.regs.X10 = c0.regs.X10 + 16#32 ∧ c5.regs.X11 = c0.regs.X11 + 0xffffffff#32 ∧
      c5.regs.X12 = m ∧ c5.gpioMask = c0.gpioMask ∧ c5.eventMask = c0.eventMask := by
  dsimp only
  have hi0 : c0.regs.X10 + (0 : Int64).toBitVec.setWidth 32 = c0.regs.X10 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
  have hi12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
  have ha0 : isCoreStackAddr cid (c0.regs.X10 + (0 : Int64).toBitVec.setWidth 32) := by
    rw [hi0]; exact ⟨hbase, by omega, hal⟩
  have ha1 : isCoreStackAddr cid (c0.regs.X10 + (4 : Int64).toBitVec.setWidth 32) := by
    rw [hi4]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl]; omega)
  have ha2 : isCoreStackAddr cid (c0.regs.X10 + (8 : Int64).toBitVec.setWidth 32) := by
    rw [hi8]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl]; omega)
  have ha3 : isCoreStackAddr cid (c0.regs.X10 + (12 : Int64).toBitVec.setWidth 32) := by
    rw [hi12]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [BitVec.toNat_add, show (12#32 : BitVec 32).toNat = 12 from rfl]; omega)
  have hidxEq : ∀ k : Nat, k < 4 →
      ((c0.regs.X10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 +
        k := by
    intro k hk
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  have hne : ∀ k1 k2 : Nat, k1 < 4 → k2 < 4 → k1 ≠ k2 →
      (c0.regs.X10 + BitVec.ofNat 32 (4 * k1)).extractLsb' 2 10 ≠
      (c0.regs.X10 + BitVec.ofNat 32 (4 * k2)).extractLsb' 2 10 := by
    intro k1 k2 hk1 hk2 hne heq
    have := congrArg BitVec.toNat heq
    rw [hidxEq k1 hk1, hidxEq k2 hk2] at this; omega
  have hne01 : (c0.regs.X10 + 4#32).extractLsb' 2 10 ≠ c0.regs.X10.extractLsb' 2 10 := by
    simpa [BitVec.add_zero] using hne 1 0 (by omega) (by omega) (by omega)
  have hne02 : (c0.regs.X10 + 8#32).extractLsb' 2 10 ≠ c0.regs.X10.extractLsb' 2 10 := by
    simpa [BitVec.add_zero] using hne 2 0 (by omega) (by omega) (by omega)
  have hne12 : (c0.regs.X10 + 8#32).extractLsb' 2 10 ≠ (c0.regs.X10 + 4#32).extractLsb' 2 10 :=
    hne 2 1 (by omega) (by omega) (by omega)
  have hne03 : (c0.regs.X10 + 12#32).extractLsb' 2 10 ≠ c0.regs.X10.extractLsb' 2 10 := by
    simpa [BitVec.add_zero] using hne 3 0 (by omega) (by omega) (by omega)
  have hne13 : (c0.regs.X10 + 12#32).extractLsb' 2 10 ≠ (c0.regs.X10 + 4#32).extractLsb' 2 10 :=
    hne 3 1 (by omega) (by omega) (by omega)
  have hne23 : (c0.regs.X10 + 12#32).extractLsb' 2 10 ≠ (c0.regs.X10 + 8#32).extractLsb' 2 10 :=
    hne 3 2 (by omega) (by omega) (by omega)
  have h0 := cswapLimb_exec cid pc 0 pushFid popFid c0 im0 b0 hd0 hload hnt hnp hpc ha0
  rcases h0 with ⟨c1, im1, he0, him1, hld1, _, hnt1, hnp1, hpc1, hx1_1, hx2_1, hx6_1, hx10_1,
    hx11_1, hx12_1, hgm1, hem1⟩
  rw [hi0] at he0 him1
  have h1 := cswapLimb_exec cid (pc +
    14) 4 pushFid popFid c1 im1 b1 hd1 hld1 hnt1 hnp1 hpc1 (hx10_1 ▸ ha1)
  rcases h1 with ⟨c2, im2, he1, him2, hld2, _, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx6_2, hx10_2,
    hx11_2, hx12_2, hgm2, hem2⟩
  rw [hx10_1, hi4] at he1 him2; rw [hx12_1] at him2
  have hr1 : im1.readWord ((c0.regs.X10 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X10 + 4#32).extractLsb' 2 10) := by
    rw [him1, readWord_writeWord_ite, beq_false_of_ne hne01]; rfl
  rw [hr1] at he1 him2
  have h2 := cswapLimb_exec cid (pc +
    28) 8 pushFid popFid c2 im2 b2 hd2 hld2 hnt2 hnp2 hpc2 (hx10_2 ▸ hx10_1 ▸ ha2)
  rcases h2 with ⟨c3, im3, he2, him3, hld3, _, hnt3, hnp3, hpc3, hx1_3, hx2_3, hx6_3, hx10_3,
    hx11_3, hx12_3, hgm3, hem3⟩
  rw [hx10_2, hx10_1, hi8] at he2 him3; rw [hx12_2, hx12_1] at him3
  have hr2 : im2.readWord ((c0.regs.X10 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X10 + 8#32).extractLsb' 2 10) := by
    rw [him2, readWord_writeWord_ite, beq_false_of_ne hne12, him1, readWord_writeWord_ite,
      beq_false_of_ne hne02]; rfl
  rw [hr2] at he2 him3
  have h3 := cswapLimb_exec cid (pc + 42) 12 pushFid popFid c3 im3 b3 hd3 hld3 hnt3 hnp3 hpc3
    (hx10_3 ▸ hx10_2 ▸ hx10_1 ▸ ha3)
  rcases h3 with ⟨c4, im4, he3, him4, hld4, _, hnt4, hnp4, hpc4, hx1_4, hx2_4, hx6_4, hx10_4,
    hx11_4, hx12_4, hgm4, hem4⟩
  rw [hx10_3, hx10_2, hx10_1, hi12] at he3 him4; rw [hx12_3, hx12_2, hx12_1] at him4
  have hr3 : im3.readWord ((c0.regs.X10 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X10 + 12#32).extractLsb' 2 10) := by
    rw [him3, readWord_writeWord_ite, beq_false_of_ne hne23, him2, readWord_writeWord_ite,
      beq_false_of_ne hne13, him1, readWord_writeWord_ite, beq_false_of_ne hne03]; rfl
  rw [hr3] at he3 him4
  -- Tail + branch (`addi a0, a0, 16; addi a1, a1, -1; bnez a1, loop`)
  have htb := cswapTailBr_exec cid pc c4 im4 hdt hbr hld4 hnt4 hnp4
    (by simpa [Nat.add_assoc] using hpc4) hpclt hpceven
  rcases htb with ⟨c5, hetb, hnt5, hnp5, hpc5, hx1_5, hx2_5, hx6_5, hx10_5, hx11_5, hx12_5, hgm5,
    hem5⟩
  have hcomp := ((((he0.trans he1).trans he2).trans he3).trans hetb)
  have htr : cswapLimbTr pc pushFid popFid (im0.readWord (c0.regs.X10.extractLsb' 2 10)) b0 ++
      cswapLimbTr (pc + 14) pushFid popFid (im0.readWord ((c0.regs.X10 +
        4#32).extractLsb' 2 10)) b1 ++
      cswapLimbTr (pc + 28) pushFid popFid (im0.readWord ((c0.regs.X10 +
        8#32).extractLsb' 2 10)) b2 ++
      cswapLimbTr (pc + 42) pushFid popFid (im0.readWord ((c0.regs.X10 +
        12#32).extractLsb' 2 10)) b3 ++
      [(BitVec.ofNat 32 (pc + 56), .pure), (BitVec.ofNat 32 (pc + 58), .pure),
       (BitVec.ofNat 32 (pc + 60), .pure)] =
      cswap4Tr pc pushFid popFid
        (im0.readWord (c0.regs.X10.extractLsb' 2 10)) (im0.readWord ((c0.regs.X10 +
          4#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X10 + 8#32).extractLsb' 2 10)) (im0.readWord ((c0.regs.X10 +
          12#32).extractLsb' 2 10))
        b0 b1 b2 b3 := by
    simp [cswap4Tr, List.append_assoc]
  rw [htr] at hcomp
  have hag : imemAgreeOutside im0 im4 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 4) := by
    have g0 : imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 4) := by
      rw [him1]
      have h0 := hidxEq 0 (by omega); rw [BitVec.add_zero] at h0
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have g1 : imemAgreeOutside im1 im2 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 4) := by
      rw [him2]
      have h1 : ((c0.regs.X10 + 4#32).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 + 1 :=
        hidxEq 1 (by omega)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have g2 : imemAgreeOutside im2 im3 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 4) := by
      rw [him3]
      have h2 : ((c0.regs.X10 + 8#32).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 + 2 :=
        hidxEq 2 (by omega)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have g3 : imemAgreeOutside im3 im4 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 4) := by
      rw [him4]
      have h3 : ((c0.regs.X10 + 12#32).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 + 3 :=
        hidxEq 3 (by omega)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    exact ((g0.trans g1).trans g2).trans g3
  refine ⟨c5, im4, hcomp, ?_, ?_, ?_, ?_, hag, hld4, hnt5, hnp5, ?_,
    hx1_5.trans (hx1_4.trans (hx1_3.trans (hx1_2.trans hx1_1))),
    hx2_5.trans (hx2_4.trans (hx2_3.trans (hx2_2.trans hx2_1))),
    hx6_5.trans (hx6_4.trans (hx6_3.trans (hx6_2.trans hx6_1))), ?_, ?_,
    hx12_5.trans (hx12_4.trans (hx12_3.trans (hx12_2.trans hx12_1))),
    hgm5.trans (hgm4.trans (hgm3.trans (hgm2.trans hgm1))),
    hem5.trans (hem4.trans (hem3.trans (hem2.trans hem1)))⟩
  · rw [him4, readWord_writeWord_ite, beq_false_of_ne hne03.symm, him3, readWord_writeWord_ite,
      beq_false_of_ne hne02.symm, him2, readWord_writeWord_ite, beq_false_of_ne hne01.symm,
      him1, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rw [him4, readWord_writeWord_ite, beq_false_of_ne hne13.symm, him3, readWord_writeWord_ite,
      beq_false_of_ne hne12.symm, him2, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rw [him4, readWord_writeWord_ite, beq_false_of_ne hne23.symm, him3, readWord_writeWord_ite,
      beq_self_eq_true]; rfl
  · rw [him4, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rwa [hx11_4, hx11_3, hx11_2, hx11_1] at hpc5
  · rwa [hx10_4, hx10_3, hx10_2, hx10_1] at hx10_5
  · rwa [hx11_4, hx11_3, hx11_2, hx11_1] at hx11_5

private theorem cswap2x_dec_c0 :
    decodeSLBlock4 0 0x0d20 7 = some (cswapLimbOps 0x0d20 0 2 0) ∧
    decodeSLBlock4 0 (0x0d20 + 14) 7 = some (cswapLimbOps (0x0d20 + 14) 4 2 0) ∧
    decodeSLBlock4 0 (0x0d20 + 28) 7 = some (cswapLimbOps (0x0d20 + 28) 8 2 0) ∧
    decodeSLBlock4 0 (0x0d20 + 42) 7 = some (cswapLimbOps (0x0d20 + 42) 12 2 0) ∧
    decodeSLBlock4 0 (0x0d20 + 56) 2 = some (cswapTailOps (0x0d20 + 56)) ∧
    checkBranch4At 0 (0x0d20 + 60) 1 .x11 .x0 (-60) 2 = true := by decide

private theorem cswap2x_dec_c1 :
    decodeSLBlock4 1 0x0c8c 7 = some (cswapLimbOps 0x0c8c 0 3 1) ∧
    decodeSLBlock4 1 (0x0c8c + 14) 7 = some (cswapLimbOps (0x0c8c + 14) 4 3 1) ∧
    decodeSLBlock4 1 (0x0c8c + 28) 7 = some (cswapLimbOps (0x0c8c + 28) 8 3 1) ∧
    decodeSLBlock4 1 (0x0c8c + 42) 7 = some (cswapLimbOps (0x0c8c + 42) 12 3 1) ∧
    decodeSLBlock4 1 (0x0c8c + 56) 2 = some (cswapTailOps (0x0c8c + 56)) ∧
    checkBranch4At 1 (0x0c8c + 60) 1 .x11 .x0 (-60) 2 = true := by decide

private theorem cswap2x_dec_c3 :
    decodeSLBlock4 3 0x0eb4 7 = some (cswapLimbOps 0x0eb4 0 1 3) ∧
    decodeSLBlock4 3 (0x0eb4 + 14) 7 = some (cswapLimbOps (0x0eb4 + 14) 4 1 3) ∧
    decodeSLBlock4 3 (0x0eb4 + 28) 7 = some (cswapLimbOps (0x0eb4 + 28) 8 1 3) ∧
    decodeSLBlock4 3 (0x0eb4 + 42) 7 = some (cswapLimbOps (0x0eb4 + 42) 12 1 3) ∧
    decodeSLBlock4 3 (0x0eb4 + 56) 2 = some (cswapTailOps (0x0eb4 + 56)) ∧
    checkBranch4At 3 (0x0eb4 + 60) 1 .x11 .x0 (-60) 2 = true := by decide

public section

/-- **Shared `CSWAP_SP_FUSED_2X` Specification (Zero-Kraken-TCB, C0 / C1 / C3):**
Executes both 4-limb iterations, pushing `a[0..7]` → `pushFid`, popping `b[0..7]` ← `popFid`,
and updating `0..28(sp)` in place to `cswap8 mask a b` while preserving all other memory! -/
theorem cswap2x_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem) (b : List (BitVec 32)) (hb : b.length = 8)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (cswap2xCfg cid).1)
    (ha0 : c0.regs.X10 = c0.regs.X2) (ha1 : c0.regs.X11 = 2#32)
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 32 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let (pc, pushFid, popFid) := cswap2xCfg cid
    let a := readWords im0 c0.regs.X2 8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (cswap2xTr pc pushFid popFid a b)
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X2 8 = cswap8 c0.regs.X12 a b ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 62) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X2 + 32#32 ∧ c1.regs.X11 = 0#32 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hb
  have hdec : let (pc, pf, qf) := cswap2xCfg cid
      decodeSLBlock4 cid pc 7 = some (cswapLimbOps pc 0 pf qf) ∧
      decodeSLBlock4 cid (pc + 14) 7 = some (cswapLimbOps (pc + 14) 4 pf qf) ∧
      decodeSLBlock4 cid (pc + 28) 7 = some (cswapLimbOps (pc + 28) 8 pf qf) ∧
      decodeSLBlock4 cid (pc + 42) 7 = some (cswapLimbOps (pc + 42) 12 pf qf) ∧
      decodeSLBlock4 cid (pc + 56) 2 = some (cswapTailOps (pc + 56)) ∧
      checkBranch4At cid (pc + 60) 1 .x11 .x0 (-60) 2 = true ∧
      pc + 62 < 2 ^ 32 ∧ pc % 2 = 0 := by
    rcases hcid with rfl | rfl | rfl
    · exact ⟨cswap2x_dec_c0.1, cswap2x_dec_c0.2.1, cswap2x_dec_c0.2.2.1, cswap2x_dec_c0.2.2.2.1,
        cswap2x_dec_c0.2.2.2.2.1, cswap2x_dec_c0.2.2.2.2.2, by decide, by decide⟩
    · exact ⟨cswap2x_dec_c1.1, cswap2x_dec_c1.2.1, cswap2x_dec_c1.2.2.1, cswap2x_dec_c1.2.2.2.1,
        cswap2x_dec_c1.2.2.2.2.1, cswap2x_dec_c1.2.2.2.2.2, by decide, by decide⟩
    · exact ⟨cswap2x_dec_c3.1, cswap2x_dec_c3.2.1, cswap2x_dec_c3.2.2.1, cswap2x_dec_c3.2.2.2.1,
        cswap2x_dec_c3.2.2.2.2.1, cswap2x_dec_c3.2.2.2.2.2, by decide, by decide⟩
  rcases hcfg : cswap2xCfg cid with ⟨pc, pf, qf⟩
  rw [hcfg] at hdec hpc
  dsimp only at hdec hpc ⊢
  have hit1 := cswap4_exec cid pc pf qf c0 im0 b0 b1 b2 b3
    hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hdec.2.2.2.2.1 hdec.2.2.2.2.2.1
    hload hnt hnp hpc hdec.2.2.2.2.2.2.1 hdec.2.2.2.2.2.2.2 (ha0 ▸
      hspLo) (by rw [ha0]; omega) (ha0 ▸ hspAl)
  rcases hit1 with ⟨c1, im1, he1, hw0, hw1, hw2, hw3, hag1, hld1, hnt1, hnp1, hpc1, hx1_1, hx2_1,
    hx6_1, hx10_1, hx11_1, hx12_1, hgm1, hem1⟩
  rw [ha1] at hpc1 hx11_1
  simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
    show ((1#32 : BitVec 32) != 0#32) = true from rfl, ↓reduceIte] at hpc1 hx11_1
  have hsp16Lo : coreStackBase cid ≤ (c0.regs.X2 + 16#32).toNat := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have hsp16Hi : (c0.regs.X2 + 16#32).toNat + 16 ≤ 0x1000 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have hsp16Al : (c0.regs.X2 + 16#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have hit2 := cswap4_exec cid pc pf qf c1 im1 b4 b5 b6 b7
    hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hdec.2.2.2.2.1 hdec.2.2.2.2.2.1
    hld1 hnt1 hnp1 hpc1 hdec.2.2.2.2.2.2.1 hdec.2.2.2.2.2.2.2
    (by rw [hx10_1, ha0]; exact hsp16Lo) (by rw [hx10_1, ha0]; exact hsp16Hi)
    (by rw [hx10_1, ha0]; exact hsp16Al)
  rcases hit2 with ⟨c2, im2, he2, hw4, hw5, hw6, hw7, hag2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2,
    hx6_2, hx10_2, hx11_2, hx12_2, hgm2, hem2⟩
  rw [hx11_1] at hpc2 hx11_2
  simp only [show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
    show ((0#32 : BitVec 32) != 0#32) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hpc2 hx11_2
  have haddK : ∀ a b : Nat, c0.regs.X2 + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      c0.regs.X2 + BitVec.ofNat 32 (a + b) := fun a b => by
    rw [BitVec.add_assoc, bv32_add_ofNat_step]
  have hidxEq : ∀ k : Nat, k < 8 →
      ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 +
        k := by
    intro k hk
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  rw [ha0] at he1 hw0 hw1 hw2 hw3 hag1
  rw [hx10_1, ha0] at he2 hw4 hw5 hw6 hw7 hag2
  rw [hx12_1] at hw4 hw5 hw6 hw7
  have hsp16div : (c0.regs.X2 + 16#32).toNat / 4 = c0.regs.X2.toNat / 4 + 4 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  rw [hsp16div] at hag2
  have hag1_8 : imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 8) :=
    fun idx h => hag1 idx (by rcases h with h | h <;> omega)
  have hag2_8 : imemAgreeOutside im1 im2 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 8) :=
    fun idx h => hag2 idx (by rcases h with h | h <;> omega)
  have hr4 : im1.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10) :=
    hag1 _ (Or.inr (by change ((c0.regs.X2 + BitVec.ofNat 32 (4 *
      4)).extractLsb' 2 10).toNat ≥ _; rw [hidxEq 4 (by omega)]; omega))
  have hr5 : im1.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10) :=
    hag1 _ (Or.inr (by change ((c0.regs.X2 + BitVec.ofNat 32 (4 *
      5)).extractLsb' 2 10).toNat ≥ _; rw [hidxEq 5 (by omega)]; omega))
  have hr6 : im1.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10) :=
    hag1 _ (Or.inr (by change ((c0.regs.X2 + BitVec.ofNat 32 (4 *
      6)).extractLsb' 2 10).toNat ≥ _; rw [hidxEq 6 (by omega)]; omega))
  have hr7 : im1.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) :=
    hag1 _ (Or.inr (by change ((c0.regs.X2 + BitVec.ofNat 32 (4 *
      7)).extractLsb' 2 10).toNat ≥ _; rw [hidxEq 7 (by omega)]; omega))
  simp only [haddK, hr4, hr5, hr6, hr7] at he2 hw4 hw5 hw6 hw7
  have hw0' : im2.readWord (c0.regs.X2.extractLsb' 2 10) =
      im0.readWord (c0.regs.X2.extractLsb' 2 10) ^^^ ((b0 ^^^ im0.readWord (c0.regs.X2.extractLsb' 2
        10)) &&& c0.regs.X12) := by
    have h0 := hidxEq 0 (by omega); rw [BitVec.add_zero] at h0
    rw [hag2 (c0.regs.X2.extractLsb' 2 10) (Or.inl (by omega)), hw0]
  have hw1' : im2.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10) ^^^ ((b1 ^^^ im0.readWord ((c0.regs.X2 +
        4#32).extractLsb' 2 10)) &&& c0.regs.X12) := by
    have h1 := hidxEq 1 (by omega)
    have hlt : ((c0.regs.X2 + 4#32).extractLsb' 2 10).toNat < c0.regs.X2.toNat / 4 + 4 := by
      change ((c0.regs.X2 + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10).toNat < _; omega
    rw [hag2 ((c0.regs.X2 + 4#32).extractLsb' 2 10) (Or.inl hlt), hw1]
  have hw2' : im2.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10) ^^^ ((b2 ^^^ im0.readWord ((c0.regs.X2 +
        8#32).extractLsb' 2 10)) &&& c0.regs.X12) := by
    have h2 := hidxEq 2 (by omega)
    have hlt : ((c0.regs.X2 + 8#32).extractLsb' 2 10).toNat < c0.regs.X2.toNat / 4 + 4 := by
      change ((c0.regs.X2 + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10).toNat < _; omega
    rw [hag2 ((c0.regs.X2 + 8#32).extractLsb' 2 10) (Or.inl hlt), hw2]
  have hw3' : im2.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10) ^^^ ((b3 ^^^ im0.readWord ((c0.regs.X2 +
        12#32).extractLsb' 2 10)) &&& c0.regs.X12) := by
    have h3 := hidxEq 3 (by omega)
    have hlt : ((c0.regs.X2 + 12#32).extractLsb' 2 10).toNat < c0.regs.X2.toNat / 4 + 4 := by
      change ((c0.regs.X2 + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10).toNat < _; omega
    rw [hag2 ((c0.regs.X2 + 12#32).extractLsb' 2 10) (Or.inl hlt), hw3]
  have hw5' : im2.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10) ^^^ ((b5 ^^^ im0.readWord ((c0.regs.X2 +
        20#32).extractLsb' 2 10)) &&& c0.regs.X12) := hw5
  have hw6' : im2.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10) ^^^ ((b6 ^^^ im0.readWord ((c0.regs.X2 +
        24#32).extractLsb' 2 10)) &&& c0.regs.X12) := hw6
  have hw7' : im2.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) ^^^ ((b7 ^^^ im0.readWord ((c0.regs.X2 +
        28#32).extractLsb' 2 10)) &&& c0.regs.X12) := hw7
  have hreadIm0 : readWords im0 c0.regs.X2 8 =
      [im0.readWord (c0.regs.X2.extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)] := by
    simp only [readWords, haddK]
  refine ⟨c2, im2, by simpa [cswap2xTr, hreadIm0] using he1.trans he2, hld2, hag1_8.trans hag2_8,
    ?_, hnt2, hnp2, hpc2, hx1_2.trans hx1_1, hx2_2.trans hx2_1, hx6_2.trans hx6_1,
    by rw [hx10_2, hx10_1, ha0, haddK], hx11_2, hx12_2.trans hx12_1,
    hgm2.trans hgm1, hem2.trans hem1⟩
  rw [hreadIm0]
  simp only [readWords, cswap8, List.zipWith_cons_cons, List.zipWith_nil_left, haddK,
    hw0', hw1', hw2', hw3', hw4, hw5', hw6', hw7']

end

/-! ## 2. Shared `.Lreduce512` Kernel (C0 `0x044c`, C1 `0x05a8`, C2 `0x0698`) -/

@[expose] public section

/-- Base PC and stack frame size of `.Lreduce512` for cores 0, 1, 2. -/
def red512Cfg (cid : CoreId) : Nat × Nat :=
  match cid.val with
  | 0 => (0x044c, 56)
  | 1 => (0x05a8, 60)
  | _ => (0x0698, 56)

/-- Byte offsets of all 92 instructions in `.Lreduce512` (including final `ret`). -/
def red512Offsets : List Nat :=
  [0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 32, 34, 36, 40,
   44, 46, 48, 52, 56, 58, 60, 64, 68, 70, 72,
   74, 76, 80, 84, 86, 88, 92, 94, 96, 100, 102,
   104, 106, 108, 112, 116, 118, 120, 124, 128, 130, 132,
   134, 136, 140, 144, 146, 148, 152, 154, 156, 160, 162,
   164, 168, 172, 174, 176, 180, 182, 184, 188, 190,
   192, 196, 200, 202, 204, 208, 210, 212, 216, 218,
   220, 224, 228, 230, 232, 236, 238, 240, 244, 246,
   248, 250, 252, 256]

/-- Exact 92-instruction pure trace of `.Lreduce512` + `ret`. -/
def reduce512Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  red512Offsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure))

end

private noncomputable def redHeadOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .imm .addi .x8 .x0 38, 4), (pc + 4, .bin .mul .x15 .x13 .x8, 4),
   (pc + 8, .bin .mulhu .x5 .x13 .x8, 4), (pc + 12, .lw .x14 .x2 28, 2),
   (pc + 14, .bin .add .x14 .x14 .x15, 2), (pc + 16, .bin .sltu .x7 .x14 .x15, 4),
   (pc + 20, .bin .add .x5 .x5 .x7, 2), (pc + 22, .imm .slli .x5 .x5 1, 2),
   (pc + 24, .imm .srli .x13 .x14 31, 4), (pc + 28, .bin .or .x5 .x5 .x13, 4),
   (pc + 32, .imm .slli .x14 .x14 1, 2), (pc + 34, .imm .addi .x15 .x0 19, 2),
   (pc + 36, .imm .srli .x12 .x14 1, 4), (pc + 40, .bin .mul .x5 .x5 .x15, 4)]

private noncomputable def redLimbAOps (pc : Nat) (ofsHi ofsLo : Int64) : List (Nat × MiniOp4 ×
    Nat) :=
  [(pc, .lw .x13 .x2 ofsHi, 2), (pc + 2, .lw .x14 .x2 ofsLo, 2),
   (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
   (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
   (pc + 28, .sw .x14 .x10 ofsLo, 2)]

private noncomputable def redLimbBOps (pc : Nat) (ofsHi ofsLo : Int64) : List (Nat × MiniOp4 ×
    Nat) :=
  [(pc, .lw .x13 .x2 ofsHi, 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
   (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 ofsLo, 2),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
   (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 ofsLo, 2),
   (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
   (pc + 28, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redLimbRegOps (pc : Nat) (hiReg : Kraken.RISCV.Reg) (ofsLo : Int64) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x15 hiReg .x8, 4), (pc + 4, .bin .mulhu .x9 hiReg .x8, 4),
   (pc + 8, .lw .x14 .x2 ofsLo, 2), (pc + 10, .bin .add .x15 .x15 .x5, 2),
   (pc + 12, .bin .sltu .x5 .x15 .x5, 4), (pc + 16, .bin .add .x14 .x14 .x15, 2),
   (pc + 18, .sw .x14 .x10 ofsLo, 2), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redTailOps (pc : Nat) (frameSz : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .add .x12 .x12 .x5, 2), (pc + 2, .sw .x12 .x10 28, 2),
   (pc + 4, .imm .addi .x2 .x2 frameSz, 4)]

private theorem redHead_exec (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 14 = some (redHeadOps pc))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (h28 : isLocalWordAddr (c0.regs.X2 + 28#32)) :
    let t7 := im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)
    let t15 := c0.regs.X13
    let pLo := t15 * 38#32
    let pHi := bv32Mulhu t15 38#32
    let a4 := t7 + pLo
    let top := ((pHi + if a4.ult pLo then 1#32 else 0#32) <<< 1) ||| a4.ushiftRight 31
    ∃ c1 : BioCoreState,
      CoreIoExec cid
        ([0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 32, 34, 36, 40].map
          (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 44) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X5 = top * 19#32 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = (a4 <<< 1).ushiftRight 1 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h28 ⊢
  subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hpre : SLBlock4Pre cid (redHeadOps pc) c0' im0 [] := by
    dsimp only [SLBlock4Pre, redHeadOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
      getSReg, setSReg, c0']
    exact ⟨trivial, trivial, trivial, by rw [h28']; exact h28, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 14 pc (redHeadOps pc) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, redHeadOps, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hexec, _, _, hnt1, hnp1⟩
  refine ⟨_, by simpa only [List.map_cons, List.map_nil, Nat.add_zero] using hexec,
    hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · simp only [bv32_add_ofNat_step]
  · change (((Kraken.RISCV.rvMulhu x13 (0#32 + (38 : Int64).toBitVec.setWidth 32) +
        if (im0.readWord ((x2 + (28 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) +
          x13 * (0#32 + (38 : Int64).toBitVec.setWidth 32)).ult
          (x13 * (0#32 + (38 : Int64).toBitVec.setWidth 32)) then 1#32 else 0#32) <<<
        (1 : Int64).toBitVec.toNat) |||
        (im0.readWord ((x2 + (28 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) +
          x13 * (0#32 + (38 : Int64).toBitVec.setWidth 32)).ushiftRight
          (31 : Int64).toBitVec.toNat) *
        (0#32 + (19 : Int64).toBitVec.setWidth 32) = _
    have h38 : (0#32 : BitVec 32) + (38 : Int64).toBitVec.setWidth 32 = 38#32 := by decide
    have h19 : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
    have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
    have h31n : (31 : Int64).toBitVec.toNat = 31 := by decide
    rw [h38, h19, h28', h1n, h31n]; rfl
  · exact show (0#32 : BitVec 32) + (38 : Int64).toBitVec.setWidth 32 = 38#32 by decide
  · change (((im0.readWord ((x2 + (28 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) +
        x13 * (0#32 + (38 : Int64).toBitVec.setWidth 32)) <<<
        (1 : Int64).toBitVec.toNat).ushiftRight (1 : Int64).toBitVec.toNat) = _
    have h38 : (0#32 : BitVec 32) + (38 : Int64).toBitVec.setWidth 32 = 38#32 := by decide
    have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
    have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
    rw [h38, h28', h1n]

private theorem redLimbA_exec (cid : CoreId) (pc : Nat) (ofsHi ofsLo : Int64)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 11 = some (redLimbAOps pc ofsHi ofsLo))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hHi : isLocalWordAddr (c0.regs.X2 + ofsHi.toBitVec.setWidth 32))
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr cid (c0.regs.X10 + ofsLo.toBitVec.setWidth 32)) :
    let hi := im0.readWord ((c0.regs.X2 + ofsHi.toBitVec.setWidth 32).extractLsb' 2 10)
    let lo := im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10)
    let step := red512Step lo hi c0.regs.X5
    let dstIdx := (c0.regs.X10 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid
        ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx step.1 ∧ coreImemLoaded cid im1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 30) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X5 = step.2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hHi hLo hDst ⊢
  subst tr; subst pw; subst pc'; subst hx8
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (redLimbAOps pc ofsHi ofsLo) c0' im0 [] := by
    dsimp only [SLBlock4Pre, redLimbAOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg, c0']
    exact ⟨hHi, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hDst,
      trivial⟩
  have h := coreIoExec_of_slBlock4 cid 11 pc (redLimbAOps pc ofsHi ofsLo) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, redLimbAOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hexec, hld1, _, hnt1, hnp1⟩
  have hexec' := by simpa only [List.map_cons, List.map_nil, Nat.add_zero] using hexec
  refine ⟨_, _, hexec', ?_, hld1, hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  · dsimp only [red512Step]
  · simp only [bv32_add_ofNat_step]
  · dsimp only [red512Step]; rfl

private theorem redLimbB_exec (cid : CoreId) (pc : Nat) (ofsHi ofsLo : Int64)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 11 = some (redLimbBOps pc ofsHi ofsLo))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hHi : isLocalWordAddr (c0.regs.X2 + ofsHi.toBitVec.setWidth 32))
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr cid (c0.regs.X10 + ofsLo.toBitVec.setWidth 32)) :
    let hi := im0.readWord ((c0.regs.X2 + ofsHi.toBitVec.setWidth 32).extractLsb' 2 10)
    let lo := im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10)
    let step := red512Step lo hi c0.regs.X5
    let dstIdx := (c0.regs.X10 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid
        ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx step.1 ∧ coreImemLoaded cid im1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 30) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X5 = step.2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hHi hLo hDst ⊢
  subst tr; subst pw; subst pc'; subst hx8
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (redLimbBOps pc ofsHi ofsLo) c0' im0 [] := by
    dsimp only [SLBlock4Pre, redLimbBOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg, c0']
    exact ⟨hHi, trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
      trivial⟩
  have h := coreIoExec_of_slBlock4 cid 11 pc (redLimbBOps pc ofsHi ofsLo) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, redLimbBOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hexec, hld1, _, hnt1, hnp1⟩
  have hexec' := by simpa only [List.map_cons, List.map_nil, Nat.add_zero] using hexec
  refine ⟨_, _, hexec', ?_, hld1, hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  · dsimp only [red512Step]
  · simp only [bv32_add_ofNat_step]
  · dsimp only [red512Step]; rfl

private theorem redLimbReg_exec (cid : CoreId) (pc : Nat) (hiReg : Kraken.RISCV.Reg) (ofsLo : Int64)
    (hreg : hiReg = .x3 ∨ hiReg = .x27 ∨ hiReg = .x6)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 10 = some (redLimbRegOps pc hiReg ofsLo))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr cid (c0.regs.X10 + ofsLo.toBitVec.setWidth 32)) :
    let hi := getSReg c0 hiReg
    let lo := im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10)
    let step := red512Step lo hi c0.regs.X5
    let dstIdx := (c0.regs.X10 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid
        ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx step.1 ∧ coreImemLoaded cid im1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 28) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X5 = step.2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hLo hDst ⊢
  subst tr; subst pw; subst pc'; subst hx8
  rcases hreg with rfl | rfl | rfl
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre cid (redLimbRegOps pc .x3 ofsLo) c0' im0 [] := by
      dsimp only [SLBlock4Pre, redLimbRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 cid 10 pc (redLimbRegOps pc .x3 ofsLo) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, redLimbRegOps, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, hld1, _, hnt1, hnp1⟩
    have hexec' := by simpa only [List.map_cons, List.map_nil, Nat.add_zero] using hexec
    refine ⟨_, _, hexec', ?_, hld1, hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
    · dsimp only [red512Step, getSReg, BioRegs.get]
    · simp only [bv32_add_ofNat_step]
    · dsimp only [red512Step, getSReg, BioRegs.get]; rfl
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre cid (redLimbRegOps pc .x27 ofsLo) c0' im0 [] := by
      dsimp only [SLBlock4Pre, redLimbRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 cid 10 pc (redLimbRegOps pc .x27 ofsLo) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, redLimbRegOps, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, hld1, _, hnt1, hnp1⟩
    have hexec' := by simpa only [List.map_cons, List.map_nil, Nat.add_zero] using hexec
    refine ⟨_, _, hexec', ?_, hld1, hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
    · dsimp only [red512Step, getSReg, BioRegs.get]
    · simp only [bv32_add_ofNat_step]
    · dsimp only [red512Step, getSReg, BioRegs.get]; rfl
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre cid (redLimbRegOps pc .x6 ofsLo) c0' im0 [] := by
      dsimp only [SLBlock4Pre, redLimbRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 cid 10 pc (redLimbRegOps pc .x6 ofsLo) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, redLimbRegOps, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, hld1, _, hnt1, hnp1⟩
    have hexec' := by simpa only [List.map_cons, List.map_nil, Nat.add_zero] using hexec
    refine ⟨_, _, hexec', ?_, hld1, hnt1, hnp1, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
    · dsimp only [red512Step, getSReg, BioRegs.get]
    · simp only [bv32_add_ofNat_step]
    · dsimp only [red512Step, getSReg, BioRegs.get]; rfl

private theorem redTailRet_exec (cid : CoreId) (pc : Nat) (frameSz : Int64)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 3 = some (redTailOps pc frameSz))
    (hret : checkJalr4At cid (pc + 8) .x1 = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hDst : isCoreStackAddr cid (c0.regs.X10 + 28#32)) :
    let dstIdx := (c0.regs.X10 + 28#32).extractLsb' 2 10
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid
        ([(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure),
          (BitVec.ofNat 32 (pc + 4), .pure), (BitVec.ofNat 32 (pc + 8), .pure)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx (c0.regs.X12 + c0.regs.X5) ∧ coreImemLoaded cid im1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 + frameSz.toBitVec.setWidth 32 ∧
      c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = c0.regs.X12 + c0.regs.X5 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hDst ⊢
  subst tr; subst pw; subst pc'
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (redTailOps pc frameSz) c0' im0 [] := by
    dsimp only [SLBlock4Pre, redTailOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
      getSReg, setSReg, c0']
    exact ⟨trivial, by rw [h28]; exact hDst, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 3 pc (redTailOps pc frameSz) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, redTailOps, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hexec, hld1, _, hnt1, hnp1⟩
  let im1 := im0.writeWord ((x10 + (28 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) (x12 + x5)
  let c1' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32,
     ⟨x1, x2 + frameSz.toBitVec.setWidth 32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12 + x5,
      x13, x14, x15⟩, gm, em, false, none⟩
  have hpc1 : c1'.pc = BitVec.ofNat 32 (pc + 8) := by
    dsimp only [c1']; simp only [bv32_add_ofNat_step]
  have hjalr := coreIoExec_jalr4 cid (pc + 8) .x1 c1' im1 hret hld1 rfl rfl hpc1
  have hcomp := hexec.trans hjalr
  refine ⟨_, im1, by simpa only [List.cons_append, List.nil_append] using hcomp,
    by dsimp only [im1]; rw [h28], hld1, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem red512_dec_c0 :
    decodeSLBlock4 0 0x044c 14 = some (redHeadOps 0x044c) ∧
    decodeSLBlock4 0 (0x044c + 44) 11 = some (redLimbAOps (0x044c + 44) 32 0) ∧
    decodeSLBlock4 0 (0x044c + 74) 11 = some (redLimbBOps (0x044c + 74) 36 4) ∧
    decodeSLBlock4 0 (0x044c + 104) 11 = some (redLimbAOps (0x044c + 104) 40 8) ∧
    decodeSLBlock4 0 (0x044c + 134) 11 = some (redLimbBOps (0x044c + 134) 44 12) ∧
    decodeSLBlock4 0 (0x044c + 164) 10 = some (redLimbRegOps (0x044c + 164) .x3 16) ∧
    decodeSLBlock4 0 (0x044c + 192) 10 = some (redLimbRegOps (0x044c + 192) .x27 20) ∧
    decodeSLBlock4 0 (0x044c + 220) 10 = some (redLimbRegOps (0x044c + 220) .x6 24) ∧
    decodeSLBlock4 0 (0x044c + 248) 3 = some (redTailOps (0x044c + 248) 56) ∧
    checkJalr4At 0 (0x044c + 256) .x1 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem red512_dec_c1 :
    decodeSLBlock4 1 0x05a8 14 = some (redHeadOps 0x05a8) ∧
    decodeSLBlock4 1 (0x05a8 + 44) 11 = some (redLimbAOps (0x05a8 + 44) 32 0) ∧
    decodeSLBlock4 1 (0x05a8 + 74) 11 = some (redLimbBOps (0x05a8 + 74) 36 4) ∧
    decodeSLBlock4 1 (0x05a8 + 104) 11 = some (redLimbAOps (0x05a8 + 104) 40 8) ∧
    decodeSLBlock4 1 (0x05a8 + 134) 11 = some (redLimbBOps (0x05a8 + 134) 44 12) ∧
    decodeSLBlock4 1 (0x05a8 + 164) 10 = some (redLimbRegOps (0x05a8 + 164) .x3 16) ∧
    decodeSLBlock4 1 (0x05a8 + 192) 10 = some (redLimbRegOps (0x05a8 + 192) .x27 20) ∧
    decodeSLBlock4 1 (0x05a8 + 220) 10 = some (redLimbRegOps (0x05a8 + 220) .x6 24) ∧
    decodeSLBlock4 1 (0x05a8 + 248) 3 = some (redTailOps (0x05a8 + 248) 60) ∧
    checkJalr4At 1 (0x05a8 + 256) .x1 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem red512_dec_c2 :
    decodeSLBlock4 2 0x0698 14 = some (redHeadOps 0x0698) ∧
    decodeSLBlock4 2 (0x0698 + 44) 11 = some (redLimbAOps (0x0698 + 44) 32 0) ∧
    decodeSLBlock4 2 (0x0698 + 74) 11 = some (redLimbBOps (0x0698 + 74) 36 4) ∧
    decodeSLBlock4 2 (0x0698 + 104) 11 = some (redLimbAOps (0x0698 + 104) 40 8) ∧
    decodeSLBlock4 2 (0x0698 + 134) 11 = some (redLimbBOps (0x0698 + 134) 44 12) ∧
    decodeSLBlock4 2 (0x0698 + 164) 10 = some (redLimbRegOps (0x0698 + 164) .x3 16) ∧
    decodeSLBlock4 2 (0x0698 + 192) 10 = some (redLimbRegOps (0x0698 + 192) .x27 20) ∧
    decodeSLBlock4 2 (0x0698 + 220) 10 = some (redLimbRegOps (0x0698 + 220) .x6 24) ∧
    decodeSLBlock4 2 (0x0698 + 248) 3 = some (redTailOps (0x0698 + 248) 56) ∧
    checkJalr4At 2 (0x0698 + 256) .x1 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem bv32_stack_idx_eq (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k < 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  omega

private theorem isCoreStackAddr_ofs (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem map_pure_shift (pc k : Nat) (ds : List Nat) :
    ds.map (fun d => (BitVec.ofNat 32 (pc + k + d), BioIoOp.pure)) =
    (ds.map (k + ·)).map (fun d => (BitVec.ofNat 32 (pc + d), BioIoOp.pure)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons]; rw [ih, Nat.add_assoc]

private theorem readWord_writeWord_ne {im : Imem} {i j : BitVec 10} {v : BitVec 32} (h : i ≠ j) :
    (im.writeWord j v).readWord i = im.readWord i := by
  rw [readWord_writeWord_ite, beq_false_of_ne h]; rfl

private theorem readWord_writeWord_eq {im : Imem} {i : BitVec 10} {v : BitVec 32} :
    (im.writeWord i v).readWord i = v := by
  rw [readWord_writeWord_ite, beq_self_eq_true]; rfl

private theorem red512_tr_eq (pc : Nat) :
    ([0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 32, 34, 36, 40].map (fun d =>
      (BitVec.ofNat 32 (pc + d), BioIoOp.pure))) ++
    ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map (fun d =>
      (BitVec.ofNat 32 (pc + 44 + d), BioIoOp.pure))) ++
    ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map (fun d =>
      (BitVec.ofNat 32 (pc + 74 + d), BioIoOp.pure))) ++
    ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map (fun d =>
      (BitVec.ofNat 32 (pc + 104 + d), BioIoOp.pure))) ++
    ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map (fun d =>
      (BitVec.ofNat 32 (pc + 134 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
      (BitVec.ofNat 32 (pc + 164 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
      (BitVec.ofNat 32 (pc + 192 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
      (BitVec.ofNat 32 (pc + 220 + d), BioIoOp.pure))) ++
    [(BitVec.ofNat 32 (pc + 248), BioIoOp.pure), (BitVec.ofNat 32 (pc + 248 + 2), BioIoOp.pure),
     (BitVec.ofNat 32 (pc + 248 + 4), BioIoOp.pure), (BitVec.ofNat 32 (pc + 248 + 8),
       BioIoOp.pure)] =
    reduce512Tr pc := by
  have ht :
      [(BitVec.ofNat 32 (pc + 248), BioIoOp.pure), (BitVec.ofNat 32 (pc + 248 + 2), BioIoOp.pure),
       (BitVec.ofNat 32 (pc + 248 + 4), BioIoOp.pure), (BitVec.ofNat 32 (pc + 248 + 8),
         BioIoOp.pure)] =
      ([248, 250, 252, 256]).map (fun d => (BitVec.ofNat 32 (pc + d), BioIoOp.pure)) := by
    simp only [List.map_cons, Nat.add_assoc]
    rfl
  rw [ht, map_pure_shift, map_pure_shift, map_pure_shift, map_pure_shift,
    map_pure_shift, map_pure_shift, map_pure_shift]
  simp only [← List.map_append, reduce512Tr]
  rfl

public section

/-- **Shared `.Lreduce512` + `ret` Specification (Zero-Kraken-TCB, C0 / C1 / C2):**
Reduces the 16-limb 512-bit product (`0..44(sp)` + `x3, x27, x6, x13`) modulo `2^255 - 19` into
`0..28(a0)`, restores `sp += frameSz`, and returns to `ra &&& ~~~1#32`! -/
theorem reduce512_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (red512Cfg cid).1)
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 48 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hdisj : c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X2.toNat / 4 ∨
      c0.regs.X2.toNat / 4 + 12 ≤ c0.regs.X10.toNat / 4) :
    let (pc, frameSz) := red512Cfg cid
    let t := readWords im0 c0.regs.X2 12 ++ [c0.regs.X3, c0.eventMask, c0.regs.X6, c0.regs.X13]
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (reduce512Tr pc)
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 = reduce512_8 t ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 + BitVec.ofNat 32 frameSz ∧
      c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = im1.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have hdec : let (pc, fs) := red512Cfg cid
      decodeSLBlock4 cid pc 14 = some (redHeadOps pc) ∧
      decodeSLBlock4 cid (pc + 44) 11 = some (redLimbAOps (pc + 44) 32 0) ∧
      decodeSLBlock4 cid (pc + 74) 11 = some (redLimbBOps (pc + 74) 36 4) ∧
      decodeSLBlock4 cid (pc + 104) 11 = some (redLimbAOps (pc + 104) 40 8) ∧
      decodeSLBlock4 cid (pc + 134) 11 = some (redLimbBOps (pc + 134) 44 12) ∧
      decodeSLBlock4 cid (pc + 164) 10 = some (redLimbRegOps (pc + 164) .x3 16) ∧
      decodeSLBlock4 cid (pc + 192) 10 = some (redLimbRegOps (pc + 192) .x27 20) ∧
      decodeSLBlock4 cid (pc + 220) 10 = some (redLimbRegOps (pc + 220) .x6 24) ∧
      decodeSLBlock4 cid (pc + 248) 3 = some (redTailOps (pc + 248) (Int64.ofNat fs)) ∧
      checkJalr4At cid (pc + 256) .x1 = true ∧
      (Int64.ofNat fs).toBitVec.setWidth 32 = BitVec.ofNat 32 fs := by
    rcases hcid with rfl | rfl | rfl
    · exact ⟨red512_dec_c0.1, red512_dec_c0.2.1, red512_dec_c0.2.2.1, red512_dec_c0.2.2.2.1,
        red512_dec_c0.2.2.2.2.1, red512_dec_c0.2.2.2.2.2.1, red512_dec_c0.2.2.2.2.2.2.1,
        red512_dec_c0.2.2.2.2.2.2.2.1, red512_dec_c0.2.2.2.2.2.2.2.2.1,
        red512_dec_c0.2.2.2.2.2.2.2.2.2, by decide⟩
    · exact ⟨red512_dec_c1.1, red512_dec_c1.2.1, red512_dec_c1.2.2.1, red512_dec_c1.2.2.2.1,
        red512_dec_c1.2.2.2.2.1, red512_dec_c1.2.2.2.2.2.1, red512_dec_c1.2.2.2.2.2.2.1,
        red512_dec_c1.2.2.2.2.2.2.2.1, red512_dec_c1.2.2.2.2.2.2.2.2.1,
        red512_dec_c1.2.2.2.2.2.2.2.2.2, by decide⟩
    · exact ⟨red512_dec_c2.1, red512_dec_c2.2.1, red512_dec_c2.2.2.1, red512_dec_c2.2.2.2.1,
        red512_dec_c2.2.2.2.2.1, red512_dec_c2.2.2.2.2.2.1, red512_dec_c2.2.2.2.2.2.2.1,
        red512_dec_c2.2.2.2.2.2.2.2.1, red512_dec_c2.2.2.2.2.2.2.2.2.1,
        red512_dec_c2.2.2.2.2.2.2.2.2.2, by decide⟩
  rcases hcfg : red512Cfg cid with ⟨pc, fs⟩
  rw [hcfg] at hdec hpc
  dsimp only at hdec hpc ⊢
  -- Address helpers
  have hspAddr : ∀ k : Nat, k < 12 → isLocalWordAddr (c0.regs.X2 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_of_stack (isCoreStackAddr_ofs cid c0.regs.X2 (4 *
      k) hspLo (by omega) hspAl (by omega))
  have hdAddr : ∀ k : Nat, k < 8 → isCoreStackAddr cid (c0.regs.X10 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs cid c0.regs.X10 (4 * k) hdLo (by omega) hdAl (by omega)
  have hspIdx : ∀ k : Nat, k < 12 →
      ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 + k :=
    fun k hk => bv32_stack_idx_eq c0.regs.X2 k (by omega) hspAl
  have hdIdx : ∀ k : Nat, k < 8 →
      ((c0.regs.X10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 +
        k :=
    fun k hk => bv32_stack_idx_eq c0.regs.X10 k (by omega) hdAl
  have hneDS : ∀ j k : Nat, j < 8 → k < 12 →
      (c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ≠
      (c0.regs.X10 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := by
    intro j k hj hk heq
    have := congrArg BitVec.toNat heq; rw [hspIdx k hk, hdIdx j hj] at this; omega
  have hneDD : ∀ j1 j2 : Nat, j1 < 8 → j2 < 8 → j1 ≠ j2 →
      (c0.regs.X10 + BitVec.ofNat 32 (4 * j1)).extractLsb' 2 10 ≠
      (c0.regs.X10 + BitVec.ofNat 32 (4 * j2)).extractLsb' 2 10 := by
    intro j1 j2 h1 h2 hne heq
    have := congrArg BitVec.toNat heq; rw [hdIdx j1 h1, hdIdx j2 h2] at this; omega
  have haddK : ∀ base : BitVec 32, ∀ a b : Nat, base + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      base + BitVec.ofNat 32 (a + b) := fun base a b =>
        by rw [BitVec.add_assoc, bv32_add_ofNat_step]
  have hi0 : (0 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 0) := by decide
  have hi4 : (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 1) := by decide
  have hi8 : (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 2) := by decide
  have hi12 : (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) := by decide
  have hi16 : (16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 4) := by decide
  have hi20 : (20 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 5) := by decide
  have hi24 : (24 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 6) := by decide
  have hi32 : (32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 8) := by decide
  have hi36 : (36 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 9) := by decide
  have hi40 : (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 10) := by decide
  have hi44 : (44 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 11) := by decide
  -- Head (14 insns)
  have hH := redHead_exec cid pc c0 im0 hdec.1 hload hnt hnp hpc (hspAddr 7 (by omega))
  rcases hH with ⟨c1, heH, hnt1, hnp1, hpc1, hx1_1, hx2_1, hx3_1, hx4_1, hx5_1, hx6_1, hx8_1,
    hx10_1, hx11_1, hx12_1, hgm1, hem1⟩
  -- Limb 0 (A: ofsHi=32, ofsLo=0)
  have hL0 := redLimbA_exec cid (pc + 44) 32 0 c1 im0 hdec.2.1 hload hnt1 hnp1 hpc1 hx8_1
    (by rw [hx2_1, hi32]; exact hspAddr 8 (by omega))
    (by rw [hx2_1, hi0]; exact hspAddr 0 (by omega))
    (by rw [hx10_1, hi0]; exact hdAddr 0 (by omega))
  rcases hL0 with ⟨c2, im1, he0, him1, hld1, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx3_2, hx4_2, hx5_2,
    hx6_2, hx8_2, hx10_2, hx11_2, hx12_2, hgm2, hem2⟩
  rw [hx10_1] at him1; rw [hx2_1, hx5_1, hi32, hi0] at him1 hx5_2
  -- Helper: im1 agrees with im0 outside [dst/4, dst/4+8)
  have hag01 : imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him1]; have := hdIdx 0 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  -- Limb 1 (B: ofsHi=36, ofsLo=4)
  have hL1 := redLimbB_exec cid (pc + 74) 36 4 c2 im1 hdec.2.2.1 hld1 hnt2 hnp2
    (by simpa [Nat.add_assoc] using hpc2) hx8_2
    (by rw [hx2_2, hx2_1, hi36]; exact hspAddr 9 (by omega))
    (by rw [hx2_2, hx2_1, hi4]; exact hspAddr 1 (by omega))
    (by rw [hx10_2, hx10_1, hi4]; exact hdAddr 1 (by omega))
  rcases hL1 with ⟨c3, im2, he1, him2, hld2, hnt3, hnp3, hpc3, hx1_3, hx2_3, hx3_3, hx4_3, hx5_3,
    hx6_3, hx8_3, hx10_3, hx11_3, hx12_3, hgm3, hem3⟩
  rw [hx10_2, hx10_1] at him2; rw [hx2_2, hx2_1, hx5_2, hi36, hi4] at him2 hx5_3
  have hr1_9 : im1.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 9)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 9)).extractLsb' 2 10) :=
    hag01 _ (by
      have := hspIdx 9 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hr1_1 : im1.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) :=
    hag01 _ (by
      have := hspIdx 1 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hr1_9, hr1_1] at him2 hx5_3
  have hag12 : imemAgreeOutside im1 im2 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him2]; have := hdIdx 1 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag02 := hag01.trans hag12
  -- Limb 2 (A: ofsHi=40, ofsLo=8)
  have hL2 := redLimbA_exec cid (pc + 104) 40 8 c3 im2 hdec.2.2.2.1 hld2 hnt3 hnp3
    (by simpa [Nat.add_assoc] using hpc3) hx8_3
    (by rw [hx2_3, hx2_2, hx2_1, hi40]; exact hspAddr 10 (by omega))
    (by rw [hx2_3, hx2_2, hx2_1, hi8]; exact hspAddr 2 (by omega))
    (by rw [hx10_3, hx10_2, hx10_1, hi8]; exact hdAddr 2 (by omega))
  rcases hL2 with ⟨c4, im3, he2, him3, hld3, hnt4, hnp4, hpc4, hx1_4, hx2_4, hx3_4, hx4_4, hx5_4,
    hx6_4, hx8_4, hx10_4, hx11_4, hx12_4, hgm4, hem4⟩
  rw [hx10_3, hx10_2, hx10_1] at him3; rw [hx2_3, hx2_2, hx2_1, hx5_3, hi40, hi8] at him3 hx5_4
  have hr2_10 : im2.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 10)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 10)).extractLsb' 2 10) :=
    hag02 _ (by
      have := hspIdx 10 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hr2_2 : im2.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) :=
    hag02 _ (by
      have := hspIdx 2 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hr2_10, hr2_2] at him3 hx5_4
  have hag23 : imemAgreeOutside im2 im3 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him3]; have := hdIdx 2 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03 := hag02.trans hag23
  -- Limb 3 (B: ofsHi=44, ofsLo=12)
  have hL3 := redLimbB_exec cid (pc + 134) 44 12 c4 im3 hdec.2.2.2.2.1 hld3 hnt4 hnp4
    (by simpa [Nat.add_assoc] using hpc4) hx8_4
    (by rw [hx2_4, hx2_3, hx2_2, hx2_1, hi44]; exact hspAddr 11 (by omega))
    (by rw [hx2_4, hx2_3, hx2_2, hx2_1, hi12]; exact hspAddr 3 (by omega))
    (by rw [hx10_4, hx10_3, hx10_2, hx10_1, hi12]; exact hdAddr 3 (by omega))
  rcases hL3 with ⟨c5, im4, he3, him4, hld4, hnt5, hnp5, hpc5, hx1_5, hx2_5, hx3_5, hx4_5, hx5_5,
    hx6_5, hx8_5, hx10_5, hx11_5, hx12_5, hgm5, hem5⟩
  rw [hx10_4, hx10_3, hx10_2, hx10_1] at him4
  rw [hx2_4, hx2_3, hx2_2, hx2_1, hx5_4, hi44, hi12] at him4 hx5_5
  have hr3_11 : im3.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 11)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 11)).extractLsb' 2 10) :=
    hag03 _ (by
      have := hspIdx 11 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hr3_3 : im3.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) :=
    hag03 _ (by
      have := hspIdx 3 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hr3_11, hr3_3] at him4 hx5_5
  have hag34 : imemAgreeOutside im3 im4 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him4]; have := hdIdx 3 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag04 := hag03.trans hag34
  -- Limb 4 (Reg .x3, ofsLo=16)
  have hx2_c5 : c5.regs.X2 = c0.regs.X2 :=
    hx2_5.trans (hx2_4.trans (hx2_3.trans (hx2_2.trans hx2_1)))
  have hx10_c5 : c5.regs.X10 = c0.regs.X10 :=
    hx10_5.trans (hx10_4.trans (hx10_3.trans (hx10_2.trans hx10_1)))
  have hx3_c5 : c5.regs.X3 = c0.regs.X3 :=
    hx3_5.trans (hx3_4.trans (hx3_3.trans (hx3_2.trans hx3_1)))
  have hL4 := redLimbReg_exec cid (pc +
    164) .x3 16 (Or.inl rfl) c5 im4 hdec.2.2.2.2.2.1 hld4 hnt5 hnp5
    (by simpa [Nat.add_assoc] using hpc5) hx8_5
    (by rw [hx2_c5, hi16]; exact hspAddr 4 (by omega))
    (by rw [hx10_c5, hi16]; exact hdAddr 4 (by omega))
  rcases hL4 with ⟨c6, im5, he4, him5, hld5, hnt6, hnp6, hpc6, hx1_6, hx2_6, hx3_6, hx4_6, hx5_6,
    hx6_6, hx8_6, hx10_6, hx11_6, hx12_6, hgm6, hem6⟩
  dsimp only [getSReg, BioRegs.get] at him5 hx5_6
  rw [hx10_c5] at him5; rw [hx2_c5, hx3_c5, hx5_5, hi16] at him5 hx5_6
  have hr4_4 : im4.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag04 _ (by
      have := hspIdx 4 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hr4_4] at him5 hx5_6
  have hag45 : imemAgreeOutside im4 im5 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him5]; have := hdIdx 4 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag05 := hag04.trans hag45
  -- Limb 5 (Reg .x27 = eventMask, ofsLo=20)
  have hx2_c6 : c6.regs.X2 = c0.regs.X2 := hx2_6.trans hx2_c5
  have hx10_c6 : c6.regs.X10 = c0.regs.X10 := hx10_6.trans hx10_c5
  have hem_c6 : c6.eventMask = c0.eventMask :=
    hem6.trans (hem5.trans (hem4.trans (hem3.trans (hem2.trans hem1))))
  have hL5 := redLimbReg_exec cid (pc +
    192) .x27 20 (Or.inr (Or.inl rfl)) c6 im5 hdec.2.2.2.2.2.2.1 hld5 hnt6 hnp6
    (by simpa [Nat.add_assoc] using hpc6) hx8_6
    (by rw [hx2_c6, hi20]; exact hspAddr 5 (by omega))
    (by rw [hx10_c6, hi20]; exact hdAddr 5 (by omega))
  rcases hL5 with ⟨c7, im6, he5, him6, hld6, hnt7, hnp7, hpc7, hx1_7, hx2_7, hx3_7, hx4_7, hx5_7,
    hx6_7, hx8_7, hx10_7, hx11_7, hx12_7, hgm7, hem7⟩
  dsimp only [getSReg, BioRegs.get] at him6 hx5_7
  rw [hx10_c6] at him6; rw [hx2_c6, hem_c6, hx5_6, hi20] at him6 hx5_7
  have hr5_5 : im5.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) :=
    hag05 _ (by
      have := hspIdx 5 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hr5_5] at him6 hx5_7
  have hag56 : imemAgreeOutside im5 im6 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him6]; have := hdIdx 5 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag06 := hag05.trans hag56
  -- Limb 6 (Reg .x6, ofsLo=24)
  have hx2_c7 : c7.regs.X2 = c0.regs.X2 := hx2_7.trans hx2_c6
  have hx10_c7 : c7.regs.X10 = c0.regs.X10 := hx10_7.trans hx10_c6
  have hx6_c7 : c7.regs.X6 = c0.regs.X6 :=
    hx6_7.trans (hx6_6.trans (hx6_5.trans (hx6_4.trans (hx6_3.trans (hx6_2.trans hx6_1)))))
  have hL6 := redLimbReg_exec cid (pc +
    220) .x6 24 (Or.inr (Or.inr rfl)) c7 im6 hdec.2.2.2.2.2.2.2.1 hld6 hnt7 hnp7
    (by simpa [Nat.add_assoc] using hpc7) hx8_7
    (by rw [hx2_c7, hi24]; exact hspAddr 6 (by omega))
    (by rw [hx10_c7, hi24]; exact hdAddr 6 (by omega))
  rcases hL6 with ⟨c8, im7, he6, him7, hld7, hnt8, hnp8, hpc8, hx1_8, hx2_8, hx3_8, hx4_8, hx5_8,
    hx6_8, hx8_8, hx10_8, hx11_8, hx12_8, hgm8, hem8⟩
  dsimp only [getSReg, BioRegs.get] at him7 hx5_8
  rw [hx10_c7] at him7; rw [hx2_c7, hx6_c7, hx5_7, hi24] at him7 hx5_8
  have hr6_6 : im6.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) :=
    hag06 _ (by
      have := hspIdx 6 (by omega)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hr6_6] at him7 hx5_8
  have hag67 : imemAgreeOutside im6 im7 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him7]; have := hdIdx 6 (by omega); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag07 := hag06.trans hag67
  -- Tail + ret (4 insns)
  have hx2_c8 : c8.regs.X2 = c0.regs.X2 := hx2_8.trans hx2_c7
  have hx10_c8 : c8.regs.X10 = c0.regs.X10 := hx10_8.trans hx10_c7
  have hx12_c8 : c8.regs.X12 = c1.regs.X12 :=
    hx12_8.trans (hx12_7.trans (hx12_6.trans (hx12_5.trans (hx12_4.trans (hx12_3.trans hx12_2)))))
  have hT := redTailRet_exec cid (pc + 248) (Int64.ofNat fs) c8 im7
    hdec.2.2.2.2.2.2.2.2.1 (by simpa [Nat.add_assoc] using hdec.2.2.2.2.2.2.2.2.2.1)
    hld7 hnt8 hnp8 (by simpa [Nat.add_assoc] using hpc8)
    (by rw [hx10_c8]; exact hdAddr 7 (by omega))
  rcases hT with ⟨c9, im8, heT, him8, hld8, hnt9, hnp9, hpc9, hx1_9, hx2_9, hx3_9, hx4_9, hx6_9,
    hx10_9, hx11_9, hx12_9, hgm9, hem9⟩
  have h28eq : (28#32 : BitVec 32) = BitVec.ofNat 32 (4 * 7) := rfl
  rw [hx10_c8, hx12_c8, hx12_1, hx5_8, h28eq] at him8
  rw [hx12_c8, hx12_1, hx5_8] at hx12_9
  have hag78 : imemAgreeOutside im7 im8 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him8]; have := hdIdx 7 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  -- Compose execution trace
  have hcomp :=
    (((((((heH.trans he0).trans he1).trans he2).trans he3).trans he4).trans he5).trans he6).trans
      heT
  rw [red512_tr_eq pc] at hcomp
  have hx1_c8 : c8.regs.X1 = c0.regs.X1 :=
    hx1_8.trans (hx1_7.trans (hx1_6.trans (hx1_5.trans (hx1_4.trans (hx1_3.trans (hx1_2.trans
      hx1_1))))))
  have hx3_c8 : c8.regs.X3 = c0.regs.X3 := hx3_8.trans (hx3_7.trans (hx3_6.trans hx3_c5))
  have hx4_c8 : c8.regs.X4 = c0.regs.X4 :=
    hx4_8.trans (hx4_7.trans (hx4_6.trans (hx4_5.trans (hx4_4.trans (hx4_3.trans (hx4_2.trans
      hx4_1))))))
  have hx11_c8 : c8.regs.X11 = c0.regs.X11 :=
    hx11_8.trans (hx11_7.trans (hx11_6.trans (hx11_5.trans (hx11_4.trans (hx11_3.trans (hx11_2.trans
      hx11_1))))))
  have hgm_c8 : c8.gpioMask = c0.gpioMask :=
    hgm8.trans (hgm7.trans (hgm6.trans (hgm5.trans (hgm4.trans (hgm3.trans (hgm2.trans hgm1))))))
  refine ⟨c9, im8, hcomp, hld8, hag07.trans hag78, ?_, hnt9, hnp9,
    by rw [hpc9, hx1_c8], hx1_9.trans hx1_c8,
    by rw [hx2_9, hx2_c8, hdec.2.2.2.2.2.2.2.2.2.2],
    hx3_9.trans hx3_c8, hx4_9.trans hx4_c8, hx6_9.trans (hx6_8.trans hx6_c7),
    hx10_9.trans hx10_c8, hx11_9.trans hx11_c8,
    by rw [hx12_9, him8, h28eq, readWord_writeWord_eq],
    hgm9.trans hgm_c8, hem9.trans (hem8.trans (hem7.trans hem_c6))⟩
  -- Match readWords im8 X10 8 = reduce512_8 t
  have hrm0 : readWords im8 c0.regs.X10 8 =
      [im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10),
       im8.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10)] := by
    simp only [readWords, haddK, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hrSp : readWords im0 c0.regs.X2 12 =
      [im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 8)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 9)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 10)).extractLsb' 2 10),
       im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * 11)).extractLsb' 2 10)] := by
    simp only [readWords, haddK, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  rw [hrm0, hrSp]
  dsimp only [reduce512_8, List.cons_append, List.nil_append]
  have hne : ∀ j1 j2 : Nat, j1 < 8 → j2 < 8 → j1 ≠ j2 →
      (c0.regs.X10 + BitVec.ofNat 32 (4 * j1)).extractLsb' 2 10 ≠
      (c0.regs.X10 + BitVec.ofNat 32 (4 * j2)).extractLsb' 2 10 := hneDD
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [him8, readWord_writeWord_ne (hne 0 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_ne (hne 0 6 (by decide) (by decide) (by decide)),
      him6, readWord_writeWord_ne (hne 0 5 (by decide) (by decide) (by decide)),
      him5, readWord_writeWord_ne (hne 0 4 (by decide) (by decide) (by decide)),
      him4, readWord_writeWord_ne (hne 0 3 (by decide) (by decide) (by decide)),
      him3, readWord_writeWord_ne (hne 0 2 (by decide) (by decide) (by decide)),
      him2, readWord_writeWord_ne (hne 0 1 (by decide) (by decide) (by decide)),
      him1, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_ne (hne 1 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_ne (hne 1 6 (by decide) (by decide) (by decide)),
      him6, readWord_writeWord_ne (hne 1 5 (by decide) (by decide) (by decide)),
      him5, readWord_writeWord_ne (hne 1 4 (by decide) (by decide) (by decide)),
      him4, readWord_writeWord_ne (hne 1 3 (by decide) (by decide) (by decide)),
      him3, readWord_writeWord_ne (hne 1 2 (by decide) (by decide) (by decide)),
      him2, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_ne (hne 2 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_ne (hne 2 6 (by decide) (by decide) (by decide)),
      him6, readWord_writeWord_ne (hne 2 5 (by decide) (by decide) (by decide)),
      him5, readWord_writeWord_ne (hne 2 4 (by decide) (by decide) (by decide)),
      him4, readWord_writeWord_ne (hne 2 3 (by decide) (by decide) (by decide)),
      him3, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_ne (hne 3 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_ne (hne 3 6 (by decide) (by decide) (by decide)),
      him6, readWord_writeWord_ne (hne 3 5 (by decide) (by decide) (by decide)),
      him5, readWord_writeWord_ne (hne 3 4 (by decide) (by decide) (by decide)),
      him4, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_ne (hne 4 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_ne (hne 4 6 (by decide) (by decide) (by decide)),
      him6, readWord_writeWord_ne (hne 4 5 (by decide) (by decide) (by decide)),
      him5, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_ne (hne 5 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_ne (hne 5 6 (by decide) (by decide) (by decide)),
      him6, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_ne (hne 6 7 (by decide) (by decide) (by decide)),
      him7, readWord_writeWord_eq]
  · rw [him8, readWord_writeWord_eq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
