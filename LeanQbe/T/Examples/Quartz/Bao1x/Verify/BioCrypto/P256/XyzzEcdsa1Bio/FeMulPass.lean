/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMulMath
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared 4-Limb CIOS Pass `.Le14_sh_pass` (`P256.XyzzEcdsa1Bio.FeMulPass`)

Exact `XyzzRun` contract and radix-`2^32` algebraic correctness for `.Le14_sh_pass`
(`0x01f4..0x02d0`, `294` steps) in `p256_1core_xyzz_ecdsa`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 2. Shared Pass `.Le14_sh_pass` (`0x01f4..0x02d0`, `294` steps) -/

noncomputable def feMulLoadASteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x8 .x11 0#32), (2, .lw .x9 .x11 4#32), (4, .lw .x10 .x12 0#32)
  , (4, .lw .x3 .x11 8#32), (4, .lw .x4 .x11 12#32)
  , (4, .mul .x13 .x8 .x10), (4, .mulhu .x1 .x8 .x10)
  , (4, .addFifoPop .x14 .x13 0), (4, .sltu .x15 .x14 .x13)
  , (2, .fifoPush 0 .x14), (2, .add .x1 .x1 .x15) ]

noncomputable def feMulLoadBSteps : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x5 .x9 .x10), (4, .mulhu .x14 .x9 .x10)
  , (4, .add .x5 .x5 .x1), (4, .sltu .x15 .x5 .x1)
  , (4, .mul .x6 .x3 .x10), (4, .mulhu .x1 .x3 .x10)
  , (2, .add .x14 .x14 .x15), (2, .add .x6 .x6 .x14), (4, .sltu .x15 .x6 .x14) ]

noncomputable def feMulLoadCSteps : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x7 .x4 .x10), (4, .mulhu .x26 .x4 .x10)
  , (2, .add .x1 .x1 .x15), (2, .add .x7 .x7 .x1), (4, .sltu .x15 .x7 .x1)
  , (2, .add .x26 .x26 .x15), (2, .lw .x10 .x12 4#32)
  , (2, .addi .x12 .x12 4#32), (2, .addi .x11 .x0 7#32) ]

noncomputable def feMulPassLoadSteps : List (Nat × XyzzFastOp) :=
  feMulLoadASteps ++ feMulLoadBSteps ++ feMulLoadCSteps

noncomputable def feMulStepL0Steps : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x13 .x8 .x10), (4, .mulhu .x1 .x8 .x10)
  , (4, .addFifoPop .x14 .x13 0), (4, .sltu .x15 .x14 .x13)
  , (2, .add .x14 .x14 .x5), (2, .fifoPush 0 .x14), (4, .sltu .x13 .x14 .x5)
  , (2, .add .x1 .x1 .x15), (2, .add .x1 .x1 .x13) ]

noncomputable def feMulStepL1Steps : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x13 .x9 .x10), (4, .mulhu .x14 .x9 .x10)
  , (4, .add .x13 .x13 .x1), (4, .sltu .x15 .x13 .x1)
  , (4, .add .x5 .x6 .x13), (4, .sltu .x13 .x5 .x13)
  , (2, .add .x14 .x14 .x15), (2, .add .x14 .x14 .x13) ]

noncomputable def feMulStepL2Steps : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x13 .x3 .x10), (4, .mulhu .x1 .x3 .x10)
  , (4, .add .x13 .x13 .x14), (4, .sltu .x15 .x13 .x14)
  , (4, .add .x6 .x7 .x13), (4, .sltu .x13 .x6 .x13)
  , (2, .add .x1 .x1 .x15), (2, .add .x1 .x1 .x13) ]

noncomputable def feMulStepL3Steps : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x13 .x4 .x10), (4, .mulhu .x14 .x4 .x10)
  , (4, .add .x13 .x13 .x1), (4, .sltu .x15 .x13 .x1)
  , (4, .add .x7 .x26 .x13), (4, .sltu .x13 .x7 .x13)
  , (4, .add .x26 .x14 .x15), (4, .add .x26 .x26 .x13)
  , (2, .addi .x12 .x12 4#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def feMulPassStepSteps : List (Nat × XyzzFastOp) :=
  feMulStepL0Steps ++ feMulStepL1Steps ++ feMulStepL2Steps ++ feMulStepL3Steps

private theorem feMulLoadA_chk : checkXyzzBlock 0x01f4 feMulLoadASteps = true := by decide +kernel
private theorem feMulLoadB_chk : checkXyzzBlock 0x0218 feMulLoadBSteps = true := by decide +kernel
private theorem feMulLoadC_chk : checkXyzzBlock 0x0238 feMulLoadCSteps = true := by decide +kernel
private theorem feMulStepL0_chk : checkXyzzBlock 0x0250 feMulStepL0Steps = true := by decide +kernel
private theorem feMulStepL1_chk : checkXyzzBlock 0x026c feMulStepL1Steps = true := by decide +kernel
private theorem feMulStepL2_chk : checkXyzzBlock 0x0288 feMulStepL2Steps = true := by decide +kernel
private theorem feMulStepL3_chk : checkXyzzBlock 0x02a4 feMulStepL3Steps = true := by decide +kernel
private theorem feMulPass_beq_chk :
    checkXyzzStep 0x02c8 4 (.beq .x11 .x0 8#32) = true := by decide +kernel
private theorem feMulPass_lw_chk :
    checkXyzzStep 0x02cc 2 (.lw .x10 .x12 0#32) = true := by decide +kernel
private theorem feMulPass_j_chk :
    checkXyzzStep 0x02ce 2 (.jal .x0 0xffffff82#32) = true := by decide +kernel
private theorem feMulPass_sub32_chk :
    checkXyzzStep 0x02d0 4 (.addi .x12 .x12 0xffffffe0#32) = true := by decide +kernel

noncomputable def feMulPassIterPcs (j : Nat) : List (BitVec 32) :=
  blockPcs 0x0250 feMulStepL0Steps ++ blockPcs 0x026c feMulStepL1Steps ++
  blockPcs 0x0288 feMulStepL2Steps ++ blockPcs 0x02a4 feMulStepL3Steps ++ [0x02c8#32] ++
  (if j < 6 then [0x02cc#32, 0x02ce#32] else [])

noncomputable def feMulPassPcs : List (BitVec 32) :=
  blockPcs 0x01f4 feMulLoadASteps ++ blockPcs 0x0218 feMulLoadBSteps ++
  blockPcs 0x0238 feMulLoadCSteps ++ (List.range 7).flatMap feMulPassIterPcs ++ [0x02d0#32]

noncomputable def feMulLoadAObs (aPtr bPtr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }
  [ ld 0x01f4#32 aPtr, ld 0x01f6#32 (aPtr + 4#32), ld 0x01f8#32 bPtr
  , ld 0x01fc#32 (aPtr + 8#32), ld 0x0200#32 (aPtr + 12#32)
  , ns 0x0204#32, ns 0x0208#32, ns 0x020c#32, ns 0x0210#32, ns 0x0214#32, ns 0x0216#32 ]

noncomputable def feMulLoadCObs (bPtr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }
  [ ns 0x0238#32, ns 0x023c#32, ns 0x0240#32, ns 0x0242#32, ns 0x0244#32, ns 0x0248#32
  , ld 0x024a#32 (bPtr + 4#32), ns 0x024c#32, ns 0x024e#32 ]

noncomputable def feMulPassLoadObs (aPtr bPtr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  feMulLoadAObs aPtr bPtr ++ (blockPcs 0x0218 feMulLoadBSteps).map ns ++ feMulLoadCObs bPtr

noncomputable def feMulPassIterObs (bPtr : BitVec 32) (j : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let bodyObs :=
    (blockPcs 0x0250 feMulStepL0Steps).map ns ++ (blockPcs 0x026c feMulStepL1Steps).map ns ++
    (blockPcs 0x0288 feMulStepL2Steps).map ns ++ (blockPcs 0x02a4 feMulStepL3Steps).map ns ++
    [ns 0x02c8#32]
  if j < 6 then
    bodyObs ++
    [ { pc := 0x02cc#32
        memClass := classifyXyzzMemAccess (some (false, bPtr + BitVec.ofNat 32 (4 * (j + 2)), 4))
        status := some .stepped }
    , ns 0x02ce#32 ]
  else bodyObs

noncomputable def feMulPassObs (aPtr bPtr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  feMulPassLoadObs aPtr bPtr ++ (List.range 7).flatMap (feMulPassIterObs bPtr) ++ [ns 0x02d0#32]

private theorem feMulLoadA_spec {fs : XyzzFastState} {aPtr bPtr w0 : BitVec 32}
    {wRest : List (BitVec 32)} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01f4#32) (ha : fs.getR .x11 = aPtr) (hb : fs.getR .x12 = bPtr)
    (hf0 : fs.f0.entries = w0 :: wRest) (hwLen : wRest.length = 7)
    (haAl : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 16 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 11) :
    let a0 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4))
    let a1 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 1))
    let a2 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 2))
    let a3 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 3))
    let b0 := fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4))
    let s0 := a0 * b0 + w0
    let cr0 := rvMulhu a0 b0 + if s0 < a0 * b0 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x01f4 feMulLoadASteps) (feMulLoadAObs aPtr bPtr) fs clks fs1 ∧
      fs1.pc = 0x0218#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = a0 ∧ fs1.getR .x9 = a1 ∧ fs1.getR .x3 = a2 ∧ fs1.getR .x4 = a3 ∧
      fs1.getR .x10 = b0 ∧ fs1.getR .x12 = bPtr ∧ fs1.getR .x1 = cr0 ∧
      fs1.getR .x27 = fs.getR .x27 ∧ fs1.f0.entries = wRest ++ [s0] ∧
      F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have ha0 := bv32_aligned_extract haAl (off := 0) (by decide) (by omega)
  have ha1 := bv32_aligned_extract haAl (off := 4) (by decide) (by omega)
  have ha2 := bv32_aligned_extract haAl (off := 8) (by decide) (by omega)
  have ha3 := bv32_aligned_extract haAl (off := 12) (by decide) (by omega)
  have hb0 := bv32_aligned_extract hbAl (off := 0) (by decide) (by omega)
  rw [BitVec.add_zero] at ha0 hb0
  have hRun := xyzzRun_block_anyClks 0x01f4 feMulLoadASteps clks fs hpc
    (by simp [feMulLoadASteps, hclks]) rfl feMulLoadA_chk
  have hpc1 := execXyzzBlock0_pc feMulLoadASteps 0x01f4 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulLoadASteps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x01f4 feMulLoadASteps fs = feMulLoadAObs aPtr bPtr := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at ha hb
      dsimp only at hpc hf0; subst pc0 f0e
      simp only [blockObs0, blockObs, feMulLoadASteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, ha, hb, BitVec.add_zero, feMulLoadAObs]
    rw [← hObs]
    apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at ha hb
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, feMulLoadASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop,
      BioFifo.readable, BioFifo.writable, ha, hb, BitVec.add_zero]
    exact ⟨⟨ha0.1, ha0.2.1⟩, ⟨ha1.1, ha1.2.1⟩, ⟨hb0.1, hb0.2.1⟩, ⟨ha2.1, ha2.2.1⟩,
      ⟨ha3.1, ha3.2.1⟩, trivial, trivial, by simp, trivial, by rw [hwLen]; decide, trivial, trivial⟩
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at ha hb
    dsimp only at hpc hf0; subst pc0 f0e
    have hwOk : ({ entries := wRest, lastRead := w0 } : BioFifo).writable = true := by
      simp [BioFifo.writable, bioFifoDepth, hwLen]
    simp only [execXyzzBlock0, execXyzzBlock, feMulLoadASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, BioFifo.push, hwOk, ↓reduceIte,
      ha, hb, BitVec.add_zero, F123Eq, ha0.2.2, ha1.2.2, ha2.2.2, ha3.2.2, hb0.2.2]
    repeat (first | constructor | rfl | trivial)

private theorem feMulLoadB_spec {fs : XyzzFastState} {a1 a2 b0 cr0 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0218#32)
    (hr9 : fs.getR .x9 = a1) (hr3 : fs.getR .x3 = a2) (hr10 : fs.getR .x10 = b0)
    (hr1 : fs.getR .x1 = cr0) (hclks : clks.length = 9) :
    let nt0 := a1 * b0 + cr0
    let cr1 := rvMulhu a1 b0 + if nt0 < cr0 then 1#32 else 0#32
    let nt1 := a2 * b0 + cr1
    let c2 : BitVec 32 := if nt1 < cr1 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0218 feMulLoadBSteps)
        ((blockPcs 0x0218 feMulLoadBSteps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x0238#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = fs.getR .x8 ∧ fs1.getR .x9 = a1 ∧ fs1.getR .x3 = a2 ∧
      fs1.getR .x4 = fs.getR .x4 ∧ fs1.getR .x10 = b0 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x5 = nt0 ∧ fs1.getR .x6 = nt1 ∧ fs1.getR .x1 = rvMulhu a2 b0 ∧
      fs1.getR .x15 = c2 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x0218 feMulLoadBSteps clks fs hpc
    (by simp [feMulLoadBSteps, hclks]) rfl feMulLoadB_chk
    (by simp [blockReady0, blockReady, feMulLoadBSteps, fastOpReady])
  have hpc1 := execXyzzBlock0_pc feMulLoadBSteps 0x0218 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulLoadBSteps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0218 feMulLoadBSteps fs =
        (blockPcs 0x0218 feMulLoadBSteps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, feMulLoadBSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr9 hr3 hr10 hr1
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feMulLoadBSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr9, hr3, hr10, hr1, FifosEq]
    repeat (first | constructor | rfl | trivial)

private theorem feMulLoadC_spec {fs : XyzzFastState} {a3 b0 bPtr h2 c2 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0238#32)
    (hr4 : fs.getR .x4 = a3) (hr10 : fs.getR .x10 = b0) (hr12 : fs.getR .x12 = bPtr)
    (hr1 : fs.getR .x1 = h2) (hr15 : fs.getR .x15 = c2)
    (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 9) :
    let cr2 := h2 + c2
    let nt2 := a3 * b0 + cr2
    let nt3 := rvMulhu a3 b0 + if nt2 < cr2 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0238 feMulLoadCSteps) (feMulLoadCObs bPtr) fs clks fs1 ∧
      fs1.pc = 0x0250#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = fs.getR .x8 ∧ fs1.getR .x9 = fs.getR .x9 ∧
      fs1.getR .x3 = fs.getR .x3 ∧ fs1.getR .x4 = a3 ∧
      fs1.getR .x10 = fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + 1)) ∧
      fs1.getR .x11 = 7#32 ∧ fs1.getR .x12 = bPtr + 4#32 ∧
      fs1.getR .x5 = fs.getR .x5 ∧ fs1.getR .x6 = fs.getR .x6 ∧
      fs1.getR .x7 = nt2 ∧ fs1.getR .x26 = nt3 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
  have hb1 := bv32_aligned_extract hbAl (off := 4) (by decide) (by omega)
  have hRun := xyzzRun_block_anyClks 0x0238 feMulLoadCSteps clks fs hpc
    (by simp [feMulLoadCSteps, hclks]) rfl feMulLoadC_chk
  have hpc1 := execXyzzBlock0_pc feMulLoadCSteps 0x0238 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulLoadCSteps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0238 feMulLoadCSteps fs = feMulLoadCObs bPtr := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr12
      simp only [blockObs0, blockObs, feMulLoadCSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hr12, feMulLoadCObs]
    rw [← hObs]
    apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr12
    simp only [blockReady0, blockReady, feMulLoadCSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hr12]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, ⟨hb1.1, hb1.2.1⟩,
      trivial, trivial, trivial⟩
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr4 hr10 hr12 hr1 hr15
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feMulLoadCSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr4, hr10, hr12, hr1, hr15, hb1.2.2, BitVec.zero_add, FifosEq]
    repeat (first | constructor | rfl | trivial)

private theorem feMulPass_load_spec {fs : XyzzFastState} {aPtr bPtr w0 : BitVec 32}
    {wRest : List (BitVec 32)} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01f4#32)
    (ha : fs.getR .x11 = aPtr) (hb : fs.getR .x12 = bPtr)
    (hf0 : fs.f0.entries = w0 :: wRest) (hwLen : wRest.length = 7)
    (haAl : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 16 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 29) :
    let a0 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4))
    let a1 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 1))
    let a2 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 2))
    let a3 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 3))
    let b0 := fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4))
    let b1 := fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + 1))
    let st := mac4x1Step a0 a1 a2 a3 b0 w0 0#32 0#32 0#32 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x01f4 feMulLoadASteps ++ blockPcs 0x0218 feMulLoadBSteps ++
        blockPcs 0x0238 feMulLoadCSteps) (feMulPassLoadObs aPtr bPtr) fs clks fs1 ∧
      fs1.pc = 0x0250#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = a0 ∧ fs1.getR .x9 = a1 ∧ fs1.getR .x3 = a2 ∧ fs1.getR .x4 = a3 ∧
      fs1.getR .x10 = b1 ∧ fs1.getR .x11 = 7#32 ∧ fs1.getR .x12 = bPtr + 4#32 ∧
      fs1.getR .x5 = st.2.1 ∧ fs1.getR .x6 = st.2.2.1 ∧
      fs1.getR .x7 = st.2.2.2.1 ∧ fs1.getR .x26 = st.2.2.2.2 ∧
      fs1.getR .x27 = fs.getR .x27 ∧
      fs1.f0.entries = wRest ++ [st.1] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  intro a0 a1 a2 a3 b0 b1 st
  let cA := clks.take 11; let cB := (clks.drop 11).take 9; let cC := clks.drop 20
  have hSplit : clks = cA ++ cB ++ cC := by
    calc clks = cA ++ clks.drop 11 := (List.take_append_drop 11 clks).symm
      _ = _ := by rw [xyzz_drop_cut clks 11 9]; simp [cB, cC]
  obtain ⟨fsA, hA, hApc, hAr2, hAr8, hAr9, hAr3, hAr4, hAr10, hAr12, hAr1, hAr27, hAf0, hAf123,
    hAm⟩ := feMulLoadA_spec (clks :=
      cA) hpc ha hb hf0 hwLen haAl haHi hbAl hbHi (by simp [cA, hclks])
  obtain ⟨fsB, hB, hBpc, hBr2, hBr8, hBr9, hBr3, hBr4, hBr10, hBr12, hBr5, hBr6, hBr1, hBr15,
    hBr27, hBf, hBm⟩ :=
    feMulLoadB_spec (clks := cB) hApc hAr9 hAr3 hAr10 hAr1 (by simp [cB, hclks])
  obtain ⟨fsC, hC, hCpc, hCr2, hCr8, hCr9, hCr3, hCr4, hCr10, hCr11, hCr12, hCr5, hCr6, hCr7,
    hCr26, hCr27, hCf, hCm⟩ :=
    feMulLoadC_spec (clks := cC) hBpc (hBr4.trans hAr4) hBr10 (hBr12.trans hAr12) hBr1 hBr15
      hbAl hbHi (by simp [cC, hclks])
  have hfull := (hA.trans hB).trans hC; rw [← hSplit] at hfull
  have heq : st = mac4x1J0 a0 a1 a2 a3 b0 w0 := (mac4x1J0_eq a0 a1 a2 a3 b0 w0).symm
  refine ⟨fsC, hfull, hCpc, hCr2.trans (hBr2.trans hAr2), hCr8.trans (hBr8.trans hAr8),
    hCr9.trans hBr9, hCr3.trans hBr3, hCr4, by rw [hCr10, hBm, hAm], hCr11, hCr12,
    by rw [heq]; exact hCr5.trans hBr5, by rw [heq]; exact hCr6.trans hBr6,
    by rw [heq]; exact hCr7, by rw [heq]; exact hCr26, hCr27.trans (hBr27.trans hAr27),
    by rw [heq, hCf.1, hBf.1]; exact hAf0,
    ⟨hCf.2.1.trans (hBf.2.1.trans hAf123.1), hCf.2.2.1.trans (hBf.2.2.1.trans hAf123.2.1),
     hCf.2.2.2.trans (hBf.2.2.2.trans hAf123.2.2)⟩, hCm.trans (hBm.trans hAm)⟩

private theorem feMulStepL0_spec {fs : XyzzFastState} {a0 bCur t0 wCur : BitVec 32}
    {wRest : List (BitVec 32)} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0250#32) (hr8 : fs.getR .x8 = a0) (hr10 : fs.getR .x10 = bCur)
    (hr5 : fs.getR .x5 = t0) (hf0 : fs.f0.entries = wCur :: wRest) (hwLen : wRest.length = 7)
    (hclks : clks.length = 9) :
    let s0a := a0 * bCur + wCur
    let s0 := s0a + t0
    let cr0 := (rvMulhu a0 bCur + if s0a < a0 * bCur then 1#32 else 0#32) +
      if s0 < t0 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0250 feMulStepL0Steps)
        ((blockPcs 0x0250 feMulStepL0Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x026c#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = a0 ∧ fs1.getR .x9 = fs.getR .x9 ∧ fs1.getR .x3 = fs.getR .x3 ∧
      fs1.getR .x4 = fs.getR .x4 ∧ fs1.getR .x10 = bCur ∧
      fs1.getR .x11 = fs.getR .x11 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x6 = fs.getR .x6 ∧ fs1.getR .x7 = fs.getR .x7 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.getR .x1 = cr0 ∧ fs1.f0.entries = wRest ++ [s0] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x0250 feMulStepL0Steps clks fs hpc
    (by simp [feMulStepL0Steps, hclks]) rfl feMulStepL0_chk
  have hpc1 := execXyzzBlock0_pc feMulStepL0Steps 0x0250 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulStepL0Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0250 feMulStepL0Steps fs =
        (blockPcs 0x0250 feMulStepL0Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, feMulStepL0Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rw [← hObs]
    apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, lr⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    have hwOk : ({ entries := wRest, lastRead := wCur } : BioFifo).writable = true := by
      simp [BioFifo.writable, bioFifoDepth, hwLen]
    have hrOk : ({ entries := wCur :: wRest, lastRead := lr } : BioFifo).readable = true := by
      simp [BioFifo.readable]
    simp only [blockReady0, blockReady, feMulStepL0Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpReady, getFifo_0, setFifo_0, BioFifo.pop]
    exact ⟨trivial, trivial, hrOk, trivial, trivial, hwOk, trivial, trivial, trivial, trivial⟩
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr8 hr10 hr5
    dsimp only at hpc hf0; subst pc0 f0e
    have hwOk : ({ entries := wRest, lastRead := wCur } : BioFifo).writable = true := by
      simp [BioFifo.writable, bioFifoDepth, hwLen]
    simp only [execXyzzBlock0, execXyzzBlock, feMulStepL0Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, BioFifo.push, hwOk, ↓reduceIte,
      hr8, hr10, hr5, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem feMulStepL1_spec {fs : XyzzFastState} {a1 bCur t1 cr0 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x026c#32) (hr9 : fs.getR .x9 = a1) (hr10 : fs.getR .x10 = bCur)
    (hr6 : fs.getR .x6 = t1) (hr1 : fs.getR .x1 = cr0) (hclks : clks.length = 8) :
    let u1 := a1 * bCur + cr0
    let nt0 := t1 + u1
    let cr1 := (rvMulhu a1 bCur + if u1 < cr0 then 1#32 else 0#32) + if nt0 < u1 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x026c feMulStepL1Steps)
        ((blockPcs 0x026c feMulStepL1Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x0288#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = fs.getR .x8 ∧ fs1.getR .x9 = a1 ∧ fs1.getR .x3 = fs.getR .x3 ∧
      fs1.getR .x4 = fs.getR .x4 ∧ fs1.getR .x10 = bCur ∧
      fs1.getR .x11 = fs.getR .x11 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x5 = nt0 ∧ fs1.getR .x7 = fs.getR .x7 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.getR .x14 = cr1 ∧ FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x026c feMulStepL1Steps clks fs hpc
    (by simp [feMulStepL1Steps, hclks]) rfl feMulStepL1_chk
    (by simp [blockReady0, blockReady, feMulStepL1Steps, fastOpReady])
  have hpc1 := execXyzzBlock0_pc feMulStepL1Steps 0x026c fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulStepL1Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x026c feMulStepL1Steps fs =
        (blockPcs 0x026c feMulStepL1Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, feMulStepL1Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr9 hr10 hr6 hr1
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feMulStepL1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr9, hr10, hr6, hr1, FifosEq]
    repeat (first | constructor | rfl | trivial)

private theorem feMulStepL2_spec {fs : XyzzFastState} {a2 bCur t2 cr1 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0288#32) (hr3 : fs.getR .x3 = a2) (hr10 : fs.getR .x10 = bCur)
    (hr7 : fs.getR .x7 = t2) (hr14 : fs.getR .x14 = cr1) (hclks : clks.length = 8) :
    let u2 := a2 * bCur + cr1
    let nt1 := t2 + u2
    let cr2 := (rvMulhu a2 bCur + if u2 < cr1 then 1#32 else 0#32) + if nt1 < u2 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0288 feMulStepL2Steps)
        ((blockPcs 0x0288 feMulStepL2Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x02a4#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = fs.getR .x8 ∧ fs1.getR .x9 = fs.getR .x9 ∧ fs1.getR .x3 = a2 ∧
      fs1.getR .x4 = fs.getR .x4 ∧ fs1.getR .x10 = bCur ∧
      fs1.getR .x11 = fs.getR .x11 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x5 = fs.getR .x5 ∧ fs1.getR .x6 = nt1 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.getR .x1 = cr2 ∧ FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x0288 feMulStepL2Steps clks fs hpc
    (by simp [feMulStepL2Steps, hclks]) rfl feMulStepL2_chk
    (by simp [blockReady0, blockReady, feMulStepL2Steps, fastOpReady])
  have hpc1 := execXyzzBlock0_pc feMulStepL2Steps 0x0288 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulStepL2Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0288 feMulStepL2Steps fs =
        (blockPcs 0x0288 feMulStepL2Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, feMulStepL2Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr3 hr10 hr7 hr14
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feMulStepL2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr3, hr10, hr7, hr14, FifosEq]
    repeat (first | constructor | rfl | trivial)

private theorem feMulStepL3_spec {fs : XyzzFastState} {a3 bCur t3 cr2 cnt bAddr : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x02a4#32) (hr4 : fs.getR .x4 = a3) (hr10 : fs.getR .x10 = bCur)
    (hr26 : fs.getR .x26 = t3) (hr1 : fs.getR .x1 = cr2)
    (hr11 : fs.getR .x11 = cnt) (hr12 : fs.getR .x12 = bAddr) (hclks : clks.length = 10) :
    let u3 := a3 * bCur + cr2
    let nt2 := t3 + u3
    let nt3 := (rvMulhu a3 bCur + if u3 < cr2 then 1#32 else 0#32) + if nt2 < u3 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x02a4 feMulStepL3Steps)
        ((blockPcs 0x02a4 feMulStepL3Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x02c8#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = fs.getR .x8 ∧ fs1.getR .x9 = fs.getR .x9 ∧
      fs1.getR .x3 = fs.getR .x3 ∧ fs1.getR .x4 = a3 ∧
      fs1.getR .x11 = cnt + 0xffffffff#32 ∧ fs1.getR .x12 = bAddr + 4#32 ∧
      fs1.getR .x5 = fs.getR .x5 ∧ fs1.getR .x6 = fs.getR .x6 ∧
      fs1.getR .x7 = nt2 ∧ fs1.getR .x26 = nt3 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x02a4 feMulStepL3Steps clks fs hpc
    (by simp [feMulStepL3Steps, hclks]) rfl feMulStepL3_chk
    (by simp [blockReady0, blockReady, feMulStepL3Steps, fastOpReady])
  have hpc1 := execXyzzBlock0_pc feMulStepL3Steps 0x02a4 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulStepL3Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x02a4 feMulStepL3Steps fs =
        (blockPcs 0x02a4 feMulStepL3Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, feMulStepL3Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr4 hr10 hr1 hr11 hr12
    dsimp only [XyzzFastState.getR] at hr26
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feMulStepL3Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr4, hr10, hr26, hr1, hr11, hr12, FifosEq]
    repeat (first | constructor | rfl | trivial)

private theorem feMulPass_step_iter {fs : XyzzFastState}
    {a0 a1 a2 a3 bCur bPtr t0 t1 t2 t3 wCur : BitVec 32} {wRest : List (BitVec 32)}
    {j : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0250#32)
    (hr8 : fs.getR .x8 = a0) (hr9 : fs.getR .x9 = a1)
    (hr3 : fs.getR .x3 = a2) (hr4 : fs.getR .x4 = a3)
    (hr10 : fs.getR .x10 = bCur) (hr11 : fs.getR .x11 = BitVec.ofNat 32 (7 - j))
    (hr12 : fs.getR .x12 = bPtr + BitVec.ofNat 32 (4 * (j + 1)))
    (hr5 : fs.getR .x5 = t0) (hr6 : fs.getR .x6 = t1)
    (hr7 : fs.getR .x7 = t2) (hr26 : fs.getR .x26 = t3)
    (hf0 : fs.f0.entries = wCur :: wRest) (hwLen : wRest.length = 7)
    (hj : j < 7) (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = if j < 6 then 38 else 36) :
    let st := mac4x1Step a0 a1 a2 a3 bCur wCur t0 t1 t2 t3
    ∃ fs' : XyzzFastState,
      XyzzRun (feMulPassIterPcs j) (feMulPassIterObs bPtr j) fs clks fs' ∧
      fs'.pc = (if j < 6 then 0x0250#32 else 0x02d0#32) ∧
      fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x8 = a0 ∧ fs'.getR .x9 = a1 ∧ fs'.getR .x3 = a2 ∧ fs'.getR .x4 = a3 ∧
      (j < 6 → fs'.getR .x10 = fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + (j + 2)))) ∧
      fs'.getR .x11 = BitVec.ofNat 32 (6 - j) ∧
      fs'.getR .x12 = bPtr + BitVec.ofNat 32 (4 * (j + 2)) ∧
      fs'.getR .x5 = st.2.1 ∧ fs'.getR .x6 = st.2.2.1 ∧
      fs'.getR .x7 = st.2.2.2.1 ∧ fs'.getR .x26 = st.2.2.2.2 ∧
      fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0.entries = wRest ++ [st.1] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  intro st
  let c0 := clks.take 9; let c1 := (clks.drop 9).take 8
  let c2 := (clks.drop 17).take 8; let c3 := (clks.drop 25).take 10
  let cBeq := clks[35]'(by split at hclks <;> omega)
  obtain ⟨fsA, hA, hApc, hAr2, hAr8, hAr9, hAr3, hAr4, hAr10, hAr11, hAr12, hAr6, hAr7, hAr26,
    hAr27, hAr1, hAf0, hAf123, hAm⟩ :=
    feMulStepL0_spec (clks := c0) hpc hr8 hr10 hr5 hf0 hwLen
      (by simp [c0]; split at hclks <;> omega)
  obtain ⟨fsB, hB, hBpc, hBr2, hBr8, hBr9, hBr3, hBr4, hBr10, hBr11, hBr12, hBr5, hBr7, hBr26,
    hBr27, hBr14, hBf, hBm⟩ :=
    feMulStepL1_spec (clks := c1) hApc (hAr9.trans hr9) hAr10 (hAr6.trans hr6) hAr1
      (by simp [c1]; split at hclks <;> omega)
  obtain ⟨fsC, hC, hCpc, hCr2, hCr8, hCr9, hCr3, hCr4, hCr10, hCr11, hCr12, hCr5, hCr6, hCr26,
    hCr27, hCr1, hCf, hCm⟩ :=
    feMulStepL2_spec (clks := c2) hBpc (hBr3.trans (hAr3.trans hr3)) hBr10
      (hBr7.trans (hAr7.trans hr7)) hBr14 (by simp [c2]; split at hclks <;> omega)
  obtain ⟨fs1, hD, hpc1, h1r2, h1r8, h1r9, h1r3, h1r4, h1r11, h1r12, h1r5, h1r6, h1r7, h1r26,
    h1r27, h1f, h1m⟩ :=
    feMulStepL3_spec (clks := c3) hCpc (hCr4.trans (hBr4.trans (hAr4.trans hr4))) hCr10
      (hCr26.trans (hBr26.trans (hAr26.trans hr26))) hCr1
      (hCr11.trans (hBr11.trans (hAr11.trans hr11)))
      (hCr12.trans (hBr12.trans (hAr12.trans hr12)))
      (by simp [c3]; split at hclks <;> omega)
  have hBodyRun := ((hA.trans hB).trans hC).trans hD
  have hsub1 : BitVec.ofNat 32 (7 - j) + 0xffffffff#32 = BitVec.ofNat 32 (6 - j) := by
    rw [show 7 - j = (6 - j) + 1 by omega, bv32_sub1_ofNat]
  have hadd4 : bPtr + BitVec.ofNat 32 (4 * (j + 1)) + 4#32 = bPtr + BitVec.ofNat 32 (4 * (j +
    2)) := by
    rw [BitVec.add_assoc, show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
      show 4 * (j + 1) + 4 = 4 * (j + 2) by omega]
  rw [hsub1] at h1r11; rw [hadd4] at h1r12
  have h1r2' : fs1.getR .x2 = fs.getR .x2 := h1r2.trans (hCr2.trans (hBr2.trans hAr2))
  have h1r8' : fs1.getR .x8 = a0 := h1r8.trans (hCr8.trans (hBr8.trans hAr8))
  have h1r9' : fs1.getR .x9 = a1 := h1r9.trans (hCr9.trans hBr9)
  have h1r3' : fs1.getR .x3 = a2 := h1r3.trans hCr3
  have h1r27' : fs1.getR .x27 = fs.getR .x27 := h1r27.trans (hCr27.trans (hBr27.trans hAr27))
  have h1f0' : fs1.f0.entries = wRest ++ [st.1] := by
    rw [h1f.1, hCf.1, hBf.1]; exact hAf0
  have h1f123' : F123Eq fs1 fs :=
    ⟨h1f.2.1.trans (hCf.2.1.trans (hBf.2.1.trans hAf123.1)),
     h1f.2.2.1.trans (hCf.2.2.1.trans (hBf.2.2.1.trans hAf123.2.1)),
     h1f.2.2.2.trans (hCf.2.2.2.trans (hBf.2.2.2.trans hAf123.2.2))⟩
  have h1m' : fs1.mem = fs.mem := h1m.trans (hCm.trans (hBm.trans hAm))
  have hBeq := xyzzRun_step1 0x02c8 4 (.beq .x11 .x0 8#32) cBeq fs1 hpc1 feMulPass_beq_chk
    (fun _ _ _ h => by cases h) trivial
  let fs2 := execXyzzOp cBeq (.beq .x11 .x0 8#32) 4 fs1
  by_cases hlt6 : j < 6
  · have hne0 : (BitVec.ofNat 32 (6 - j) == 0#32) = false := by
      apply beq_false_of_ne; intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 6 - j < 2 ^ 32),
        Nat.zero_mod] at hn; omega
    have hfs2Eq : fs2 = { fs1 with pc := 0x02cc#32 } := by
      dsimp only [fs2, execXyzzOp]; rw [hpc1, h1r11, show fs1.getR .x0 = 0#32 from rfl, hne0]
      simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
    let cLw := clks[36]'(by simp [hlt6] at hclks; omega)
    let cJ := clks[37]'(by simp [hlt6] at hclks; omega)
    have hSplit : clks = c0 ++ c1 ++ c2 ++ c3 ++ [cBeq] ++ [cLw] ++ [cJ] := by
      have hlen38 : clks.length = 38 := by simpa [hlt6] using hclks
      calc clks = c0 ++ clks.drop 9 := (List.take_append_drop 9 clks).symm
        _ = c0 ++ c1 ++ clks.drop 17 := by rw [xyzz_drop_cut clks 9 8]; simp [c1]
        _ = c0 ++ c1 ++ c2 ++ clks.drop 25 := by rw [xyzz_drop_cut clks 17 8]; simp [c2]
        _ = c0 ++ c1 ++ c2 ++ c3 ++ clks.drop 35 := by rw [xyzz_drop_cut clks 25 10]; simp [c3]
        _ = c0 ++ c1 ++ c2 ++ c3 ++ [cBeq] ++ clks.drop 36 := by
            rw [xyzz_drop_split1 clks 35 (by omega)]; simp [cBeq]
        _ = c0 ++ c1 ++ c2 ++ c3 ++ [cBeq] ++ [cLw] ++ clks.drop 37 := by
            rw [xyzz_drop_split1 clks 36 (by omega)]; simp [cLw]
        _ = _ := by
            rw [xyzz_drop_split1 clks 37 (by omega), List.drop_eq_nil_of_le (by omega),
              List.append_nil]
    have hfs2r12 : fs2.getR .x12 = bPtr + BitVec.ofNat 32 (4 * (j + 2)) := by
      rw [hfs2Eq]; exact h1r12
    have hEx := bv32_aligned_extract hbAl (off := 4 * (j + 2)) (by omega) (by omega)
    have hLw := xyzzRun_step1 0x02cc 2 (.lw .x10 .x12 0#32) cLw fs2
      (by rw [hfs2Eq]) feMulPass_lw_chk (fun _ _ _ h => by cases h)
      (by dsimp only [fastOpReady]; rw [hfs2r12, BitVec.add_zero]; exact ⟨hEx.1, hEx.2.1⟩)
    let fs3 := execXyzzOp cLw (.lw .x10 .x12 0#32) 2 fs2
    have hpc3 : fs3.pc = 0x02ce#32 := by simp only [fs3, execXyzzOp, hfs2Eq]; decide
    have hJ := xyzzRun_step1 0x02ce 2 (.jal .x0 0xffffff82#32) cJ fs3 hpc3 feMulPass_j_chk
      (fun _ _ _ h => by cases h) trivial
    let fs4 := execXyzzOp cJ (.jal .x0 0xffffff82#32) 2 fs3
    have hfull := ((hBodyRun.trans hBeq).trans hLw).trans hJ
    rw [← hSplit] at hfull
    refine ⟨fs4, ?_, ?_⟩
    · simp only [feMulPassIterPcs, feMulPassIterObs, hlt6, ↓reduceIte]
      have hLwObs : fastOpObs (BitVec.ofNat 32 0x02cc) (.lw .x10 .x12 0#32) fs2 =
          { pc := 0x02cc#32
            memClass :=
              classifyXyzzMemAccess (some (false, bPtr + BitVec.ofNat 32 (4 * (j + 2)), 4))
            status := some .stepped } := by
        dsimp only [fastOpObs]; rw [hfs2r12, BitVec.add_zero]
      rw [hLwObs] at hfull
      simpa only [fastOpObs, List.append_assoc, List.cons_append, List.nil_append] using hfull
    · have hfs4Eq : fs4 = { fs3 with pc := 0x0250#32 } := by
        simp only [fs4, execXyzzOp, XyzzFastState.setR, hpc3]; congr 1
      have hdiv4 : 4 * (j + 2) / 4 = j + 2 := by omega
      have h3r10 : fs3.getR .x10 = fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + (j + 2))) := by
        have hset : ∀ (s : XyzzFastState) (v : BitVec 32), (s.setR .x10 v).getR .x10 = v := by
          intro s v
          rcases s with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩; rfl
        dsimp only [fs3, execXyzzOp]
        change ((fs2.setR .x10 _).getR .x10) = _
        rw [hset, hfs2r12, BitVec.add_zero, hEx.2.2, hdiv4, hfs2Eq, h1m']
      have hfs3Other : fs3.getR .x2 = fs1.getR .x2 ∧ fs3.getR .x8 = fs1.getR .x8 ∧
          fs3.getR .x9 = fs1.getR .x9 ∧ fs3.getR .x3 = fs1.getR .x3 ∧ fs3.getR .x4 = fs1.getR .x4 ∧
          fs3.getR .x11 = fs1.getR .x11 ∧ fs3.getR .x12 = fs1.getR .x12 ∧
          fs3.getR .x5 = fs1.getR .x5 ∧ fs3.getR .x6 = fs1.getR .x6 ∧ fs3.getR .x7 = fs1.getR .x7 ∧
          fs3.getR .x26 = fs1.getR .x26 ∧ fs3.getR .x27 = fs1.getR .x27 ∧
          fs3.f0.entries = fs1.f0.entries ∧ F123Eq fs3 fs1 ∧ fs3.mem = fs1.mem := by
        dsimp only [fs3, execXyzzOp]; rw [hfs2Eq]
        rcases fs1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        repeat (first | constructor | rfl | trivial)
      rw [hfs4Eq]; simp only [hlt6, ↓reduceIte]
      exact ⟨trivial, hfs3Other.1.trans h1r2', hfs3Other.2.1.trans h1r8',
        hfs3Other.2.2.1.trans h1r9',
        hfs3Other.2.2.2.1.trans h1r3', hfs3Other.2.2.2.2.1.trans h1r4, fun _ => h3r10,
        hfs3Other.2.2.2.2.2.1.trans h1r11, hfs3Other.2.2.2.2.2.2.1.trans h1r12,
        hfs3Other.2.2.2.2.2.2.2.1.trans (h1r5.trans (hCr5.trans hBr5)),
        hfs3Other.2.2.2.2.2.2.2.2.1.trans (h1r6.trans hCr6),
        hfs3Other.2.2.2.2.2.2.2.2.2.1.trans h1r7, hfs3Other.2.2.2.2.2.2.2.2.2.2.1.trans h1r26,
        hfs3Other.2.2.2.2.2.2.2.2.2.2.2.1.trans h1r27',
        hfs3Other.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1f0',
        ⟨hfs3Other.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans h1f123'.1,
         hfs3Other.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.trans h1f123'.2.1,
         hfs3Other.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.trans h1f123'.2.2⟩,
        hfs3Other.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1m'⟩
  · have hj6 : j = 6 := by omega
    have heq0 : (BitVec.ofNat 32 (6 - j) == 0#32) = true := by rw [hj6]; decide
    have hfs2Eq : fs2 = { fs1 with pc := 0x02d0#32 } := by
      dsimp only [fs2, execXyzzOp]; rw [hpc1, h1r11, show fs1.getR .x0 = 0#32 from rfl, heq0]
      simp only [↓reduceIte]; congr 1
    have hSplit : clks = c0 ++ c1 ++ c2 ++ c3 ++ [cBeq] := by
      have hlen36 : clks.length = 36 := by simpa [hlt6] using hclks
      calc clks = c0 ++ clks.drop 9 := (List.take_append_drop 9 clks).symm
        _ = c0 ++ c1 ++ clks.drop 17 := by rw [xyzz_drop_cut clks 9 8]; simp [c1]
        _ = c0 ++ c1 ++ c2 ++ clks.drop 25 := by rw [xyzz_drop_cut clks 17 8]; simp [c2]
        _ = c0 ++ c1 ++ c2 ++ c3 ++ clks.drop 35 := by rw [xyzz_drop_cut clks 25 10]; simp [c3]
        _ = _ := by
            rw [xyzz_drop_split1 clks 35 (by omega), List.drop_eq_nil_of_le (by omega),
              List.append_nil]
    have hfull := hBodyRun.trans hBeq
    rw [← hSplit] at hfull
    refine ⟨fs2, ?_, ?_⟩
    · simp only [feMulPassIterPcs, feMulPassIterObs, hlt6, ↓reduceIte, List.append_nil]
      simpa only [fastOpObs, List.append_assoc] using hfull
    · rw [hfs2Eq]; simp only [hlt6, ↓reduceIte]
      exact ⟨trivial, h1r2', h1r8', h1r9', h1r3', h1r4, False.elim, h1r11, h1r12,
        h1r5.trans (hCr5.trans hBr5), h1r6.trans hCr6, h1r7, h1r26, h1r27', h1f0', h1f123', h1m'⟩

/-- **Exact `.Le14_sh_pass` (`0x01f4..0x02d0`, `294` steps) Contract:**
Computes `S[0..7]` (in `FIFO0`) and `(t0, t1, t2, x26)` satisfying
`S + 2^256 * T = W + A_4 * B_8`, restoring `a2 = bPtr`. -/
theorem xyzz_feMul_pass_spec {fs : XyzzFastState} {aPtr bPtr : BitVec 32}
    {wWs : List (BitVec 32)} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01f4#32)
    (ha : fs.getR .x11 = aPtr) (hb : fs.getR .x12 = bPtr)
    (hf0 : fs.f0.entries = wWs) (hwLen : wWs.length = 8)
    (haAl : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 16 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 294) :
    let aWs := fsReadWords fs (aPtr.toNat / 4) 4
    let bWs := fsReadWords fs (bPtr.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (sWs : List (BitVec 32)),
      XyzzRun feMulPassPcs (feMulPassObs aPtr bPtr) fs clks fs' ∧
      sWs.length = 8 ∧
      xyzzWordsVal sWs + 2 ^ 256 *
          xyzzWordsVal [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x26] =
        xyzzWordsVal wWs + xyzzWordsVal aWs * xyzzWordsVal bWs ∧
      fs'.pc = 0x02d4#32 ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x12 = bPtr ∧
      fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0.entries = sWs ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  intro aWs bWs
  rcases list_eq_8 hwLen with ⟨w0, w1, w2, w3, w4, w5, w6, w7, hwEq⟩
  let wRest := [w1, w2, w3, w4, w5, w6, w7]
  have hwHead : wWs = w0 :: wRest := hwEq
  let cLoad := clks.take 29
  let cMid := (clks.drop 29).take 228
  let cLast := (clks.drop 257).take 36
  let cSub := clks[293]'(by omega)
  have hSplit : clks = cLoad ++ cMid ++ cLast ++ [cSub] := by
    calc clks = cLoad ++ clks.drop 29 := (List.take_append_drop 29 clks).symm
      _ = cLoad ++ cMid ++ clks.drop 257 := by
          rw [xyzz_drop_cut clks 29 228]; simp only [List.append_assoc]; rfl
      _ = cLoad ++ cMid ++ cLast ++ clks.drop 293 := by
          rw [xyzz_drop_cut clks 257 36]; simp only [List.append_assoc]; rfl
      _ = _ := by
          rw [xyzz_drop_split1 clks 293 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  obtain ⟨fs1, hLoad, h1pc, h1r2, h1r8, h1r9, h1r3, h1r4, h1r10, h1r11, h1r12, h1r5, h1r6, h1r7,
    h1r26, h1r27, h1f0, h1f123, h1m⟩ :=
    feMulPass_load_spec (w0 := w0) (wRest := wRest) (clks := cLoad)
      hpc ha hb (hf0.trans hwHead) rfl haAl haHi hbAl hbHi (by simp [cLoad, hclks])
  let a0 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4))
  let a1 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 1))
  let a2 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 2))
  let a3 := fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + 3))
  have haWsEq : aWs = [a0, a1, a2, a3] := by
    apply List.ext_getElem (by simp [aWs, fsReadWords_length])
    intro i hi _
    rw [fsReadWords_getElem fs (aPtr.toNat / 4) 4 i (by omega)]
    match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hMidLen : cMid.length = 6 * 38 := by simp [cMid, hclks]
  have hInd : ∀ k ≤ 6,
      let r := mac4x8Loop a0 a1 a2 a3 (bWs.take (k + 1)) (wWs.take (k + 1)) (0#32, 0#32, 0#32, 0#32)
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap feMulPassIterPcs)
          ((List.range k).flatMap (feMulPassIterObs bPtr))
          fs1 ((List.range k).flatMap fun i => (cMid.drop (i * 38)).take 38) fsK ∧
        fsK.pc = 0x0250#32 ∧ fsK.getR .x2 = fs.getR .x2 ∧
        fsK.getR .x8 = a0 ∧ fsK.getR .x9 = a1 ∧ fsK.getR .x3 = a2 ∧ fsK.getR .x4 = a3 ∧
        fsK.getR .x10 = fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + (k + 1))) ∧
        fsK.getR .x11 = BitVec.ofNat 32 (7 - k) ∧
        fsK.getR .x12 = bPtr + BitVec.ofNat 32 (4 * (k + 1)) ∧
        fsK.getR .x5 = r.2.1 ∧ fsK.getR .x6 = r.2.2.1 ∧
        fsK.getR .x7 = r.2.2.2.1 ∧ fsK.getR .x26 = r.2.2.2.2 ∧
        fsK.getR .x27 = fs.getR .x27 ∧
        fsK.f0.entries = wWs.drop (k + 1) ++ r.1 ∧ F123Eq fsK fs ∧ fsK.mem = fs.mem := by
    intro k hk
    induction k with
    | zero =>
      have hb0 : bWs.take 1 = [fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4))] := by
        simp [bWs, fsReadWords]
      have hw0t : wWs.take 1 = [w0] := by rw [hwHead]; rfl
      have hw0d : wWs.drop 1 = wRest := by rw [hwHead]; rfl
      rw [hb0, hw0t, hw0d]
      exact ⟨fs1, XyzzRun.refl fs1, h1pc, h1r2, h1r8, h1r9, h1r3, h1r4, h1r10, h1r11, h1r12,
        h1r5, h1r6, h1r7, h1r26, h1r27, h1f0, h1f123, h1m⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr2, hMr8, hMr9, hMr3, hMr4, hMr10, hMr11, hMr12, hMr5, hMr6,
        hMr7, hMr26, hMr27, hMf0, hMf123, hMm⟩ := ih (by omega)
      have hdropM : wWs.drop (m + 1) = wWs[m + 1]'(by rw [hwLen]; omega) :: wWs.drop (m + 2) := by
        rw [xyzz_drop_split1 wWs (m + 1) (by rw [hwLen]; omega)]; rfl
      have hrbLen : (mac4x8Loop a0 a1 a2 a3 (bWs.take (m + 1)) (wWs.take (m + 1))
          (0#32, 0#32, 0#32, 0#32)).1.length = m + 1 := by
        have hbL : (bWs.take (m + 1)).length = m + 1 := by
          rw [List.length_take, fsReadWords_length]; omega
        have hwL : (wWs.take (m + 1)).length = m + 1 := by
          rw [List.length_take, hwLen]; omega
        have hsp := (mac4x8Loop_spec a0 a1 a2 a3 (bWs.take (m + 1)) (wWs.take (m + 1))
          0#32 0#32 0#32 0#32 (by omega)).1
        omega
      have hremLen : (wWs.drop (m + 2) ++
          (mac4x8Loop a0 a1 a2 a3 (bWs.take (m + 1)) (wWs.take (m + 1))
            (0#32, 0#32, 0#32, 0#32)).1).length = 7 := by
        rw [List.length_append, List.length_drop, hwLen, hrbLen]; omega
      obtain ⟨fsN, hstepN, hNpc, hNr2, hNr8, hNr9, hNr3, hNr4, hNr10, hNr11, hNr12, hNr5, hNr6,
        hNr7, hNr26, hNr27, hNf0, hNf123, hNm⟩ :=
        feMulPass_step_iter (j := m) (clks := (cMid.drop (m * 38)).take 38)
          hMpc hMr8 hMr9 hMr3 hMr4 hMr10 hMr11 hMr12 hMr5 hMr6 hMr7 hMr26
          (by rw [hMf0, hdropM, List.cons_append]) hremLen (by omega) hbAl hbHi
          (by simp only [show m < 6 by omega, ↓reduceIte]; exact chunk_length hMidLen (by omega))
      have hbAt : fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + (m + 1))) =
          bWs[m + 1]'(by rw [fsReadWords_length]; omega) :=
        (fsReadWords_getElem fs (bPtr.toNat / 4) 8 (m + 1) (by omega)).symm
      have happ := mac4x8Loop_append a0 a1 a2 a3 (bWs.take (m + 1)) (wWs.take (m + 1))
        (bWs[m + 1]'(by rw [fsReadWords_length]; omega)) (wWs[m + 1]'(by rw [hwLen]; omega))
        (0#32, 0#32, 0#32, 0#32) (by rw [List.length_take, List.length_take, fsReadWords_length,
          hwLen])
      dsimp only at happ
      rw [hbAt] at hNr5 hNr6 hNr7 hNr26 hNf0
      rw [List.take_succ_eq_append_getElem (i := m + 1) (by rw [fsReadWords_length]; omega),
        List.take_succ_eq_append_getElem (i := m + 1) (by rw [hwLen]; omega), happ]
      refine ⟨fsN, ?_, by simpa [show m < 6 by omega] using hNpc, hNr2.trans hMr2,
        hNr8, hNr9, hNr3, hNr4, by rw [hNr10 (by omega), hMm],
        by simpa [show 7 - (m + 1) = 6 - m by omega] using hNr11, hNr12,
        hNr5, hNr6, hNr7, hNr26, hNr27.trans hMr27, by rwa [List.append_assoc] at hNf0,
        ⟨hNf123.1.trans hMf123.1, hNf123.2.1.trans hMf123.2.1, hNf123.2.2.trans hMf123.2.2⟩,
        hNm.trans hMm⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
      exact hrunM.trans hstepN
  obtain ⟨fs6, hMidRun, h6pc, h6r2, h6r8, h6r9, h6r3, h6r4, h6r10, h6r11, h6r12, h6r5, h6r6, h6r7,
    h6r26, h6r27, h6f0, h6f123, h6m⟩ := hInd 6 (Nat.le_refl 6)
  rw [flatMap_chunks_eq 6 38 cMid hMidLen] at hMidRun
  have hdrop7 : wWs.drop 7 = [wWs[7]'(by omega)] := by
    rw [xyzz_drop_split1 wWs 7 (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hrb7Len : (mac4x8Loop a0 a1 a2 a3 (bWs.take 7) (wWs.take 7)
      (0#32, 0#32, 0#32, 0#32)).1.length = 7 := by
    have hbL : (bWs.take 7).length = 7 := by rw [List.length_take, fsReadWords_length]; omega
    have hwL : (wWs.take 7).length = 7 := by rw [List.length_take, hwLen]; omega
    have hsp := (mac4x8Loop_spec a0 a1 a2 a3 (bWs.take 7) (wWs.take 7)
      0#32 0#32 0#32 0#32 (by omega)).1
    omega
  obtain ⟨fs7, hLastRun, h7pc, h7r2, _, _, _, _, _, _, h7r12, h7r5, h7r6, h7r7, h7r26, h7r27,
    h7f0, h7f123, h7m⟩ :=
    feMulPass_step_iter (j := 6) (clks := cLast)
      h6pc h6r8 h6r9 h6r3 h6r4 h6r10 h6r11 h6r12 h6r5 h6r6 h6r7 h6r26
      (by rw [h6f0, hdrop7, List.singleton_append]) hrb7Len (by omega) hbAl hbHi
      (by simp [cLast, hclks])
  have h7pc' : fs7.pc = 0x02d0#32 := by simpa using h7pc
  have hSub := xyzzRun_step1 0x02d0 4 (.addi .x12 .x12 0xffffffe0#32) cSub fs7 h7pc'
    feMulPass_sub32_chk (fun _ _ _ h => by cases h) trivial
  let fsF := execXyzzOp cSub (.addi .x12 .x12 0xffffffe0#32) 4 fs7
  have hfull := ((hLoad.trans hMidRun).trans hLastRun).trans hSub
  rw [← hSplit] at hfull
  have hb7At : fs.mem (BitVec.ofNat 10 (bPtr.toNat / 4 + 7)) =
      bWs[7]'(by rw [fsReadWords_length]; omega) :=
    (fsReadWords_getElem fs (bPtr.toNat / 4) 8 7 (by omega)).symm
  have happ7 := mac4x8Loop_append a0 a1 a2 a3 (bWs.take 7) (wWs.take 7)
    (bWs[7]'(by rw [fsReadWords_length]; omega)) (wWs[7]'(by omega))
    (0#32, 0#32, 0#32, 0#32) (by rw [List.length_take, List.length_take, fsReadWords_length, hwLen])
  dsimp only at happ7
  have htakeB8 : bWs.take 7 ++ [bWs[7]'(by rw [fsReadWords_length]; omega)] = bWs := by
    rw [← List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
      List.take_of_length_le (Nat.le_of_eq (fsReadWords_length ..))]
  have htakeW8 : wWs.take 7 ++ [wWs[7]'(by omega)] = wWs := by
    rw [← List.take_succ_eq_append_getElem (by omega),
      List.take_of_length_le (Nat.le_of_eq hwLen)]
  rw [htakeB8, htakeW8] at happ7
  have hloopSpec := mac4x8Loop_spec a0 a1 a2 a3 bWs wWs 0#32 0#32 0#32 0#32
    (by rw [fsReadWords_length, hwLen])
  dsimp only at hloopSpec
  rw [fsReadWords_length] at hloopSpec
  have hzero4 : xyzzWordsVal [0#32, 0#32, 0#32, 0#32] = 0 := by decide
  rw [hzero4, Nat.add_zero, ← haWsEq] at hloopSpec
  let rAll := mac4x8Loop a0 a1 a2 a3 bWs wWs (0#32, 0#32, 0#32, 0#32)
  have hfsFOther : fsF.pc = 0x02d4#32 ∧ fsF.getR .x2 = fs7.getR .x2 ∧ fsF.getR .x12 = bPtr ∧
      fsF.getR .x5 = fs7.getR .x5 ∧ fsF.getR .x6 = fs7.getR .x6 ∧ fsF.getR .x7 = fs7.getR .x7 ∧
      fsF.getR .x26 = fs7.getR .x26 ∧ fsF.getR .x27 = fs7.getR .x27 ∧
      fsF.f0.entries = fs7.f0.entries ∧ F123Eq fsF fs7 ∧ fsF.mem = fs7.mem := by
    have h32 : BitVec.ofNat 32 (4 * (6 + 2)) + 0xffffffe0#32 = 0#32 := by decide
    have h12 : fs7.getR .x12 + 0xffffffe0#32 = bPtr := by
      rw [h7r12, BitVec.add_assoc, h32, BitVec.add_zero]
    rcases fs7 with ⟨pc7, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at h7pc' h12; subst pc7
    simp only [fsF, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, F123Eq] at h12 ⊢
    exact ⟨by decide, trivial, h12, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, trivial⟩
  have h61 : (6 + 1 : Nat) = 7 := rfl
  rw [h61] at h7r5 h7r6 h7r7 h7r26 h7f0
  have hfsFr5 : fsF.getR .x5 = rAll.2.1 := by
    rw [hfsFOther.2.2.2.1, h7r5, hb7At]; exact (congrArg (fun p => p.2.1) happ7).symm
  have hfsFr6 : fsF.getR .x6 = rAll.2.2.1 := by
    rw [hfsFOther.2.2.2.2.1, h7r6, hb7At]; exact (congrArg (fun p => p.2.2.1) happ7).symm
  have hfsFr7 : fsF.getR .x7 = rAll.2.2.2.1 := by
    rw [hfsFOther.2.2.2.2.2.1, h7r7, hb7At]; exact (congrArg (fun p => p.2.2.2.1) happ7).symm
  have hfsFr26 : fsF.getR .x26 = rAll.2.2.2.2 := by
    rw [hfsFOther.2.2.2.2.2.2.1, h7r26, hb7At]; exact (congrArg (fun p => p.2.2.2.2) happ7).symm
  have hfsFf0 : fsF.f0.entries = rAll.1 := by
    rw [hfsFOther.2.2.2.2.2.2.2.2.1, h7f0, hb7At]; exact (congrArg Prod.fst happ7).symm
  refine ⟨fsF, rAll.1, ?_, hloopSpec.1, ?_, hfsFOther.1, hfsFOther.2.1.trans (h7r2.trans h6r2),
    hfsFOther.2.2.1, hfsFOther.2.2.2.2.2.2.2.1.trans (h7r27.trans h6r27), hfsFf0,
    ⟨hfsFOther.2.2.2.2.2.2.2.2.2.1.1.trans (h7f123.1.trans h6f123.1),
     hfsFOther.2.2.2.2.2.2.2.2.2.1.2.1.trans (h7f123.2.1.trans h6f123.2.1),
     hfsFOther.2.2.2.2.2.2.2.2.2.1.2.2.trans (h7f123.2.2.trans h6f123.2.2)⟩,
    hfsFOther.2.2.2.2.2.2.2.2.2.2.trans (h7m.trans h6m)⟩
  · have hr7 : List.range 7 = List.range 6 ++ [6] := List.range_succ
    simpa only [feMulPassPcs, feMulPassObs, hr7, List.flatMap_append, List.flatMap_singleton,
      fastOpObs, List.append_assoc] using hfull
  · rw [hfsFr5, hfsFr6, hfsFr7, hfsFr26]
    exact hloopSpec.2

/-! ## 3. Shared 4-Limb P-256 Montgomery Reduction `.Le14_mont_red4` (`0x02d4..0x03cc`) -/

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
