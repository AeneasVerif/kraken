/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMulRed
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldBasic
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Lazy 1-FIFO P-256 Montgomery Multiplier `fe_mul` / `fe_sqr` (`P256.XyzzEcdsa1Bio.FeMul`)

Exact alias-safe `XyzzRun` contracts and mod-`p256` Montgomery correctness for all 4 entry points
of the `E14_MUL_SH_1X_J0` 2×4-limb CIOS multiplier in `p256_1core_xyzz_ecdsa`:
1. `fe_mul` (`0x01d8`, `815` steps): `out ≡ montMul a b (mod p256)`, `out < 2^256`.
2. `fe_mul_ip` (`0x01d6`, `816` steps): `dst := montMul dst b (mod p256)`.
3. `fe_sqr_ip` (`0x01d4`, `817` steps): `dst := montMul dst dst (mod p256)`.
4. `fe_sqr` (`0x01d0`, `817` steps): `dst := montMul a a (mod p256)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Prolog, Pass-1 Loop-Back, Epilog, & Entry Wrappers -/

noncomputable def feMulPrologSaveSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x2 .x2 0xfffffff4#32), (2, .sw .x1 .x2 0#32)
  , (2, .sw .x10 .x2 4#32), (2, .sw .x11 .x2 8#32) ]

noncomputable def feMulPrologZeroSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x13 .x0 0#32)
  , (2, .fifoPush 0 .x13), (2, .fifoPush 0 .x13), (2, .fifoPush 0 .x13), (2, .fifoPush 0 .x13)
  , (2, .fifoPush 0 .x13), (2, .fifoPush 0 .x13), (2, .fifoPush 0 .x13), (2, .fifoPush 0 .x13)
  , (2, .addi .x27 .x0 0#32) ]

noncomputable def feMulPrologSteps : List (Nat × XyzzFastOp) :=
  feMulPrologSaveSteps ++ feMulPrologZeroSteps

noncomputable def feMulLoopBackSteps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x0 .x2 8#32), (2, .addi .x11 .x11 16#32) ]

noncomputable def feMulEpilogPopSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x15 .x0 .x27)
  , (2, .fifoPop .x8 0), (2, .fifoPop .x9 0), (2, .fifoPop .x3 0), (2, .fifoPop .x4 0)
  , (2, .fifoPop .x26 0), (2, .fifoPop .x27 0), (2, .fifoPop .x11 0), (2, .fifoPop .x12 0) ]

noncomputable def feMulEpilogLoadSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x1 .x2 0#32), (2, .lw .x10 .x2 4#32), (2, .addi .x2 .x2 12#32) ]

noncomputable def feMulEpilogSteps : List (Nat × XyzzFastOp) :=
  feMulEpilogPopSteps ++ feMulEpilogLoadSteps

private theorem feMulPrologSave_chk :
    checkXyzzBlock 0x01d8 feMulPrologSaveSteps = true := by decide +kernel
private theorem feMulPrologZero_chk :
    checkXyzzBlock 0x01e0 feMulPrologZeroSteps = true := by decide +kernel
private theorem feMul_beq_chk :
    checkXyzzStep 0x03d0 4 (.beq .x11 .x0 12#32) = true := by decide +kernel
private theorem feMulLoopBack_chk :
    checkXyzzBlock 0x03d4 feMulLoopBackSteps = true := by decide +kernel
private theorem feMulLoopBack_j_chk :
    checkXyzzStep 0x03d8 2 (.jal .x0 0xfffffe1c#32) = true := by decide +kernel
private theorem feMulEpilogPop_chk :
    checkXyzzBlock 0x03dc feMulEpilogPopSteps = true := by decide +kernel
private theorem feMulEpilogLoad_chk :
    checkXyzzBlock 0x03ee feMulEpilogLoadSteps = true := by decide +kernel
private theorem feMulEpilog_j_chk :
    checkXyzzStep 0x03f4 2 (.jal .x0 0xfffffd80#32) = true := by decide +kernel
private theorem feSqr_mv_chk :
    checkXyzzStep 0x01d0 2 (.add .x12 .x0 .x11) = true := by decide +kernel
private theorem feSqr_j_chk :
    checkXyzzStep 0x01d2 2 (.jal .x0 6#32) = true := by decide +kernel
private theorem feSqrIp_mv_chk :
    checkXyzzStep 0x01d4 2 (.add .x12 .x0 .x10) = true := by decide +kernel
private theorem feMulIp_mv_chk :
    checkXyzzStep 0x01d6 2 (.add .x11 .x0 .x10) = true := by decide +kernel

noncomputable def feMulPcs : List (BitVec 32) :=
  blockPcs 0x01d8 feMulPrologSteps ++
  feMulPassPcs ++ montRed4Pcs ++
  [0x03d0#32, 0x03d4#32, 0x03d6#32, 0x03d8#32] ++
  feMulPassPcs ++ montRed4Pcs ++
  [0x03d0#32] ++ blockPcs 0x03dc feMulEpilogSteps ++ [0x03f4#32] ++ lazyFoldAddPcs

noncomputable def feMulObs (sp dst aPtr bPtr : BitVec 32) : List XyzzObsStepClass :=
  let sp' := sp + 0xfffffff4#32
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }
  let st (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .exact true addr 4, status := some .stepped }
  [ ns 0x01d8#32, st 0x01da#32 sp', st 0x01dc#32 (sp' + 4#32), st 0x01de#32 (sp' + 8#32)
  , ns 0x01e0#32, ns 0x01e2#32, ns 0x01e4#32, ns 0x01e6#32, ns 0x01e8#32
  , ns 0x01ea#32, ns 0x01ec#32, ns 0x01ee#32, ns 0x01f0#32, ns 0x01f2#32 ] ++
  feMulPassObs aPtr bPtr ++ montRed4Obs sp' ++
  [ ns 0x03d0#32, st 0x03d4#32 (sp' + 8#32), ns 0x03d6#32, ns 0x03d8#32 ] ++
  feMulPassObs (aPtr + 16#32) bPtr ++ montRed4Obs sp' ++
  [ ns 0x03d0#32, ns 0x03dc#32, ns 0x03de#32, ns 0x03e0#32, ns 0x03e2#32, ns 0x03e4#32
  , ns 0x03e6#32, ns 0x03e8#32, ns 0x03ea#32, ns 0x03ec#32
  , ld 0x03ee#32 sp', ld 0x03f0#32 (sp' + 4#32), ns 0x03f2#32, ns 0x03f4#32 ] ++
  lazyFoldAddObs dst

noncomputable def feMulIpPcs : List (BitVec 32) := 0x01d6#32 :: feMulPcs
noncomputable def feMulIpObs (sp dst bPtr : BitVec 32) : List XyzzObsStepClass :=
  { pc := 0x01d6#32, memClass := .none, status := some .stepped } :: feMulObs sp dst dst bPtr

noncomputable def feSqrIpPcs : List (BitVec 32) := 0x01d4#32 :: 0x01d6#32 :: feMulPcs
noncomputable def feSqrIpObs (sp dst : BitVec 32) : List XyzzObsStepClass :=
  { pc := 0x01d4#32, memClass := .none, status := some .stepped } ::
  { pc := 0x01d6#32, memClass := .none, status := some .stepped } :: feMulObs sp dst dst dst

noncomputable def feSqrPcs : List (BitVec 32) := 0x01d0#32 :: 0x01d2#32 :: feMulPcs
noncomputable def feSqrObs (sp dst aPtr : BitVec 32) : List XyzzObsStepClass :=
  { pc := 0x01d0#32, memClass := .none, status := some .stepped } ::
  { pc := 0x01d2#32, memClass := .none, status := some .stepped } :: feMulObs sp dst aPtr aPtr

/-! ## 2. Prolog, Loop-Back, & Epilog Block Specs -/

private theorem bv32_sp_sub12 {sp : BitVec 32}
    (hAl : sp.toNat % 4 = 0) (hLo : 0x0ee8 ≤ sp.toNat) (hHi : sp.toNat ≤ 0x1000) :
    let sp' := sp + 0xfffffff4#32
    sp'.toNat = sp.toNat - 12 ∧ sp'.toNat % 4 = 0 ∧ 0x0edc ≤ sp'.toNat ∧
    sp'.toNat + 12 ≤ 0x1000 ∧ sp' + 12#32 = sp := by
  dsimp only
  have hneg12 : (0xfffffff4#32 : BitVec 32).toNat = 4294967284 := rfl
  have h1 : (sp + 0xfffffff4#32).toNat = sp.toNat - 12 := by
    rw [BitVec.toNat_add, hneg12]; omega
  refine ⟨h1, by omega, by omega, by omega, ?_⟩
  rw [BitVec.add_assoc, show (0xfffffff4#32 + 12#32 : BitVec 32) = 0#32 by decide +kernel,
    BitVec.add_zero]

private theorem bioFifo_push_0 (lr v : BitVec 32) :
    BioFifo.push { entries := [], lastRead := lr } v = { entries := [v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_1 (a lr v : BitVec 32) :
    BioFifo.push { entries := [a], lastRead := lr } v = { entries := [a, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_2 (a b lr v : BitVec 32) :
    BioFifo.push { entries := [a, b], lastRead := lr } v =
      { entries := [a, b, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_3 (a b c lr v : BitVec 32) :
    BioFifo.push { entries := [a, b, c], lastRead := lr } v =
      { entries := [a, b, c, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_4 (a b c d lr v : BitVec 32) :
    BioFifo.push { entries := [a, b, c, d], lastRead := lr } v =
      { entries := [a, b, c, d, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_5 (a b c d e lr v : BitVec 32) :
    BioFifo.push { entries := [a, b, c, d, e], lastRead := lr } v =
      { entries := [a, b, c, d, e, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_6 (a b c d e f lr v : BitVec 32) :
    BioFifo.push { entries := [a, b, c, d, e, f], lastRead := lr } v =
      { entries := [a, b, c, d, e, f, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
private theorem bioFifo_push_7 (a b c d e f g lr v : BitVec 32) :
    BioFifo.push { entries := [a, b, c, d, e, f, g], lastRead := lr } v =
      { entries := [a, b, c, d, e, f, g, v], lastRead := lr } := by
  simp [BioFifo.push, BioFifo.writable, bioFifoDepth]

private theorem feMul_prolog_zero_spec {fs : XyzzFastState} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01e0#32) (hf0 : fs.f0.entries = []) (hclks : clks.length = 10) :
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x01e0 feMulPrologZeroSteps)
        [ ns 0x01e0#32, ns 0x01e2#32, ns 0x01e4#32, ns 0x01e6#32, ns 0x01e8#32
        , ns 0x01ea#32, ns 0x01ec#32, ns 0x01ee#32, ns 0x01f0#32, ns 0x01f2#32 ] fs clks fs1 ∧
      fs1.pc = 0x01f4#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x11 = fs.getR .x11 ∧
      fs1.getR .x12 = fs.getR .x12 ∧ fs1.getR .x27 = 0#32 ∧
      fs1.f0.entries = List.replicate 8 0#32 ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  intro ns
  have hRun := xyzzRun_block_anyClks 0x01e0 feMulPrologZeroSteps clks fs hpc
    (by simp [feMulPrologZeroSteps, hclks]) rfl feMulPrologZero_chk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      dsimp only at hpc hf0; subst pc0 f0e
      simp only [blockReady0, blockReady, feMulPrologZeroSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set,
        bioFifo_push_0, bioFifo_push_1, bioFifo_push_2, bioFifo_push_3, bioFifo_push_4,
        bioFifo_push_5, bioFifo_push_6, BioFifo.writable, bioFifoDepth]
      exact ⟨trivial, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, trivial, trivial⟩)
  have hpc1 := execXyzzBlock0_pc feMulPrologZeroSteps 0x01e0 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulPrologZeroSteps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x01e0 feMulPrologZeroSteps fs =
        [ ns 0x01e0#32, ns 0x01e2#32, ns 0x01e4#32, ns 0x01e6#32, ns 0x01e8#32
        , ns 0x01ea#32, ns 0x01ec#32, ns 0x01ee#32, ns 0x01f0#32, ns 0x01f2#32 ] := by
      simp only [blockObs0, blockObs, feMulPrologZeroSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, ns]
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, feMulPrologZeroSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set,
      bioFifo_push_0, bioFifo_push_1, bioFifo_push_2, bioFifo_push_3, bioFifo_push_4,
      bioFifo_push_5, bioFifo_push_6, bioFifo_push_7, BitVec.zero_add, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem feMul_prolog_spec {fs : XyzzFastState} {sp dst aPtr bPtr ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01d8#32)
    (hsp : fs.getR .x2 = sp) (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = aPtr)
    (hb : fs.getR .x12 = bPtr) (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hclks : clks.length = 14) :
    let sp' := sp + 0xfffffff4#32
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    let st (pc addr : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .exact true addr 4, status := some .stepped }
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x01d8 feMulPrologSteps)
        [ ns 0x01d8#32, st 0x01da#32 sp', st 0x01dc#32 (sp' + 4#32), st 0x01de#32 (sp' + 8#32)
        , ns 0x01e0#32, ns 0x01e2#32, ns 0x01e4#32, ns 0x01e6#32, ns 0x01e8#32
        , ns 0x01ea#32, ns 0x01ec#32, ns 0x01ee#32, ns 0x01f0#32, ns 0x01f2#32 ] fs clks fs1 ∧
      fs1.pc = 0x01f4#32 ∧ fs1.getR .x2 = sp' ∧ fs1.getR .x11 = aPtr ∧ fs1.getR .x12 = bPtr ∧
      fs1.getR .x27 = 0#32 ∧ fs1.f0.entries = List.replicate 8 0#32 ∧ F123Eq fs1 fs ∧
      fs1.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, aPtr] := by
  intro sp' ns st
  have hsp' := bv32_sp_sub12 hspAl hspLo hspHi
  dsimp only at hsp'
  have h0 := bv32_aligned_extract hsp'.2.1 (off := 0) (by decide) (by omega)
  have h1 := bv32_aligned_extract hsp'.2.1 (off := 4) (by decide) (by omega)
  have h2 := bv32_aligned_extract hsp'.2.1 (off := 8) (by decide) (by omega)
  rw [BitVec.add_zero, show (0 : Nat) / 4 = 0 from rfl, Nat.add_zero] at h0
  rw [show (4 : Nat) / 4 = 1 from rfl] at h1
  rw [show (8 : Nat) / 4 = 2 from rfl] at h2
  have h4 : (4#32 : BitVec 32).toNat = 4 := rfl
  have h8 : (8#32 : BitVec 32).toNat = 8 := rfl
  have hlo1 : 0x0edc ≤ (sp' + 4#32).toNat := by dsimp only [sp']; rw [BitVec.toNat_add, h4]; omega
  have hlo2 : 0x0edc ≤ (sp' + 8#32).toNat := by dsimp only [sp']; rw [BitVec.toNat_add, h8]; omega
  let c1 := clks.take 4; let c2 := clks.drop 4
  have hSplit : clks = c1 ++ c2 := (List.take_append_drop 4 clks).symm
  have hRun1 := xyzzRun_block_anyClks 0x01d8 feMulPrologSaveSteps c1 fs hpc
    (by simp [c1, feMulPrologSaveSteps, hclks]) rfl feMulPrologSave_chk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, feMulPrologSaveSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.add_zero]
      exact ⟨trivial, ⟨hsp'.2.2.1, h0.1, h0.2.1⟩, ⟨hlo1, h1.1, h1.2.1⟩, ⟨hlo2, h2.1, h2.2.1⟩,
        trivial⟩)
  let fsA := execXyzzBlock0 feMulPrologSaveSteps fs
  have hpcA : fsA.pc = 0x01e0#32 :=
    execXyzzBlock0_pc feMulPrologSaveSteps 0x01d8 fs hpc (by decide) rfl
  have hAst : fsA.getR .x2 = sp' ∧ fsA.getR .x11 = aPtr ∧ fsA.getR .x12 = bPtr ∧
      fsA.f0.entries = [] ∧ F123Eq fsA fs ∧
      fsA.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, aPtr] := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hdst ha hb hra
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [fsA, execXyzzBlock0, execXyzzBlock, feMulPrologSaveSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp, hdst, ha, hb, hra,
      BitVec.add_zero, F123Eq, sp']
    refine ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, ?_⟩
    funext a
    simp only [memWriteWords, h0.2.2, h1.2.2, h2.2.2, Nat.add_assoc]
  obtain ⟨fs1, hRun2, hpc1, h2sp, h2a, h2b, h2r27, h2f0, h2f123, h2m⟩ :=
    feMul_prolog_zero_spec (fs := fsA) (clks := c2) hpcA hAst.2.2.2.1 (by simp [c2, hclks])
  have hfull := hRun1.trans hRun2; rw [← hSplit] at hfull
  refine ⟨fs1, ?_, hpc1, ?_⟩
  · have hObs1 : blockObs0 0x01d8 feMulPrologSaveSteps fs =
        [ ns 0x01d8#32, st 0x01da#32 sp', st 0x01dc#32 (sp' + 4#32), st 0x01de#32 (sp' + 8#32) ] :=
          by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockObs0, blockObs, feMulPrologSaveSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.add_zero,
        ns, st, sp']
    have hPcs : blockPcs 0x01d8 feMulPrologSaveSteps ++ blockPcs 0x01e0 feMulPrologZeroSteps =
        blockPcs 0x01d8 feMulPrologSteps := rfl
    rwa [hPcs, hObs1] at hfull
  · exact ⟨h2sp.trans hAst.1, h2a.trans hAst.2.1, h2b.trans hAst.2.2.1, h2r27, h2f0,
      ⟨h2f123.1.trans hAst.2.2.2.2.1.1, h2f123.2.1.trans hAst.2.2.2.2.1.2.1,
       h2f123.2.2.trans hAst.2.2.2.2.1.2.2⟩,
      h2m.trans hAst.2.2.2.2.2⟩

private theorem feMul_epilog_load_spec {fs : XyzzFastState}
    {sp ra dst : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x03ee#32) (hsp : fs.getR .x2 = sp + 0xfffffff4#32)
    (hm0 : fs.mem (BitVec.ofNat 10 ((sp + 0xfffffff4#32).toNat / 4)) = ra)
    (hm1 : fs.mem (BitVec.ofNat 10 ((sp + 0xfffffff4#32).toNat / 4 + 1)) = dst)
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hclks : clks.length = 3) :
    let sp' := sp + 0xfffffff4#32
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status :=
        some .stepped }
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x03ee feMulEpilogLoadSteps)
        [ ld 0x03ee#32 sp', ld 0x03f0#32 (sp' + 4#32), ns 0x03f2#32 ] fs clks fs1 ∧
      fs1.pc = 0x03f4#32 ∧ fs1.getR .x1 = ra ∧ fs1.getR .x2 = sp ∧ fs1.getR .x10 = dst ∧
      fs1.getR .x8 = fs.getR .x8 ∧ fs1.getR .x9 = fs.getR .x9 ∧
      fs1.getR .x3 = fs.getR .x3 ∧ fs1.getR .x4 = fs.getR .x4 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.getR .x11 = fs.getR .x11 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x15 = fs.getR .x15 ∧ fs1.f0.entries = fs.f0.entries ∧
      F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  intro sp' ns ld
  have hspInfo := bv32_sp_sub12 hspAl hspLo hspHi
  dsimp only at hspInfo
  have h0 := bv32_aligned_extract hspInfo.2.1 (off := 0) (by decide) (by omega)
  have h1 := bv32_aligned_extract hspInfo.2.1 (off := 4) (by decide) (by omega)
  rw [BitVec.add_zero, show (0 : Nat) / 4 = 0 from rfl, Nat.add_zero] at h0
  rw [show (4 : Nat) / 4 = 1 from rfl] at h1
  have hRun := xyzzRun_block_anyClks 0x03ee feMulEpilogLoadSteps clks fs hpc
    (by simp [feMulEpilogLoadSteps, hclks]) rfl feMulEpilogLoad_chk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, feMulEpilogLoadSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.add_zero]
      exact ⟨⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩, trivial, trivial⟩)
  have hpc1 := execXyzzBlock0_pc feMulEpilogLoadSteps 0x03ee fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 feMulEpilogLoadSteps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x03ee feMulEpilogLoadSteps fs =
        [ ld 0x03ee#32 sp', ld 0x03f0#32 (sp' + 4#32), ns 0x03f2#32 ] := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockObs0, blockObs, feMulEpilogLoadSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.add_zero, ns, ld, sp']
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    dsimp only at hpc hm0 hm1
    simp only [execXyzzBlock0, execXyzzBlock, feMulEpilogLoadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.add_zero, h0.2.2, h1.2.2,
      hm0, hm1, hspInfo.2.2.2.2, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

private theorem feMul_epilog_spec {fs : XyzzFastState}
    {sp sp' ra dst c8 w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x03dc#32)
    (hsp : fs.getR .x2 = sp') (hsp' : sp' = sp + 0xfffffff4#32)
    (hr27 : fs.getR .x27 = c8) (hf0 : fs.f0.entries = [w0, w1, w2, w3, w4, w5, w6, w7])
    (hm0 : fs.mem (BitVec.ofNat 10 (sp'.toNat / 4)) = ra)
    (hm1 : fs.mem (BitVec.ofNat 10 (sp'.toNat / 4 + 1)) = dst)
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hclks : clks.length = 13) :
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status :=
        some .stepped }
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x03dc feMulEpilogSteps ++ [0x03f4#32])
        [ ns 0x03dc#32, ns 0x03de#32, ns 0x03e0#32, ns 0x03e2#32, ns 0x03e4#32
        , ns 0x03e6#32, ns 0x03e8#32, ns 0x03ea#32, ns 0x03ec#32
        , ld 0x03ee#32 sp', ld 0x03f0#32 (sp' + 4#32), ns 0x03f2#32, ns 0x03f4#32 ] fs clks fs' ∧
      fs'.pc = 0x0174#32 ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = sp ∧ fs'.getR .x10 = dst ∧
      fs'.getR .x8 = w0 ∧ fs'.getR .x9 = w1 ∧ fs'.getR .x3 = w2 ∧ fs'.getR .x4 = w3 ∧
      fs'.getR .x26 = w4 ∧ fs'.getR .x27 = w5 ∧ fs'.getR .x11 = w6 ∧ fs'.getR .x12 = w7 ∧
      fs'.getR .x15 = c8 ∧ fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  intro ns ld
  subst hsp'
  have hspInfo := bv32_sp_sub12 hspAl hspLo hspHi
  have h0 := bv32_aligned_extract hspInfo.2.1 (off := 0) (by decide) (by omega)
  have h1 := bv32_aligned_extract hspInfo.2.1 (off := 4) (by decide) (by omega)
  rw [BitVec.add_zero] at h0
  let c1 := clks.take 9; let c2 := (clks.drop 9).take 3; let cJ := clks[12]'(by omega)
  have hSplit : clks = c1 ++ c2 ++ [cJ] := by
    calc clks = c1 ++ clks.drop 9 := (List.take_append_drop 9 clks).symm
      _ = c1 ++ c2 ++ clks.drop 12 := by rw [xyzz_drop_cut clks 9 3]; simp [c2]
      _ = _ := by
          rw [xyzz_drop_split1 clks 12 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hB1 := xyzzRun_block_anyClks 0x03dc feMulEpilogPopSteps c1 fs hpc
    (by simp [c1, feMulEpilogPopSteps, hclks]) rfl feMulEpilogPop_chk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      dsimp only at hpc hf0; subst pc0 f0e
      simp only [blockReady0, blockReady, feMulEpilogPopSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.setR,
        getFifo_0, setFifo_0, BioFifo.pop, BioFifo.readable, List.isEmpty]
      simp)
  let fsA := execXyzzBlock0 feMulEpilogPopSteps fs
  have hpcA : fsA.pc = 0x03ee#32 :=
    execXyzzBlock0_pc feMulEpilogPopSteps 0x03dc fs hpc (by decide) rfl
  have hAst : fsA.getR .x2 = sp + 0xfffffff4#32 ∧ fsA.getR .x8 = w0 ∧ fsA.getR .x9 = w1 ∧
      fsA.getR .x3 = w2 ∧ fsA.getR .x4 = w3 ∧ fsA.getR .x26 = w4 ∧ fsA.getR .x27 = w5 ∧
      fsA.getR .x11 = w6 ∧ fsA.getR .x12 = w7 ∧ fsA.getR .x15 = c8 ∧ fsA.f0.entries = [] ∧
      F123Eq fsA fs ∧ fsA.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    dsimp only [XyzzFastState.getR] at hr27
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [fsA, execXyzzBlock0, execXyzzBlock, feMulEpilogPopSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, hsp, hr27,
      BitVec.zero_add, F123Eq]
    repeat (first | constructor | rfl | trivial)
  obtain ⟨fs1, hB2, hpc1, h1r1, h1r2, h1r10, h1r8, h1r9, h1r3, h1r4, h1r26, h1r27, h1r11, h1r12,
      h1r15, h1f0, h1f123, h1m⟩ :=
    feMul_epilog_load_spec (fs := fsA) (ra := ra) (dst := dst) (clks := c2) hpcA hAst.1
      (by rw [hAst.2.2.2.2.2.2.2.2.2.2.2.2]; exact hm0)
      (by rw [hAst.2.2.2.2.2.2.2.2.2.2.2.2]; exact hm1) hspAl hspLo hspHi (by simp [c2, hclks])
  have hJ := xyzzRun_step1 0x03f4 2 (.jal .x0 0xfffffd80#32) cJ fs1 hpc1 feMulEpilog_j_chk
    (fun _ _ _ h => by cases h) trivial
  let fs2 := execXyzzOp cJ (.jal .x0 0xfffffd80#32) 2 fs1
  have hfull := (hB1.trans hB2).trans hJ; rw [← hSplit] at hfull
  refine ⟨fs2, ?_, ?_⟩
  · have hObs1 : blockObs0 0x03dc feMulEpilogPopSteps fs =
        [ ns 0x03dc#32, ns 0x03de#32, ns 0x03e0#32, ns 0x03e2#32, ns 0x03e4#32
        , ns 0x03e6#32, ns 0x03e8#32, ns 0x03ea#32, ns 0x03ec#32 ] := by
      simp only [blockObs0, blockObs, feMulEpilogPopSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, ns]
    have hPcs : blockPcs 0x03dc feMulEpilogPopSteps ++ blockPcs 0x03ee feMulEpilogLoadSteps =
        blockPcs 0x03dc feMulEpilogSteps := rfl
    have hObsJ : fastOpObs 0x03f4#32 (.jal .x0 0xfffffd80#32) fs1 = ns 0x03f4#32 := rfl
    rwa [hPcs, hObs1, hObsJ] at hfull
  · have hfs2Eq : fs2 = { fs1 with pc := 0x0174#32 } := by
      simp only [fs2, execXyzzOp, XyzzFastState.setR, hpc1]; congr 1
    rw [hfs2Eq]
    exact ⟨rfl, h1r1, h1r2, h1r10,
      h1r8.trans hAst.2.1, h1r9.trans hAst.2.2.1,
      h1r3.trans hAst.2.2.2.1, h1r4.trans hAst.2.2.2.2.1,
      h1r26.trans hAst.2.2.2.2.2.1, h1r27.trans hAst.2.2.2.2.2.2.1,
      h1r11.trans hAst.2.2.2.2.2.2.2.1, h1r12.trans hAst.2.2.2.2.2.2.2.2.1,
      h1r15.trans hAst.2.2.2.2.2.2.2.2.2.1, h1f0.trans hAst.2.2.2.2.2.2.2.2.2.2.1,
      ⟨h1f123.1.trans hAst.2.2.2.2.2.2.2.2.2.2.2.1.1,
       h1f123.2.1.trans hAst.2.2.2.2.2.2.2.2.2.2.2.1.2.1,
       h1f123.2.2.trans hAst.2.2.2.2.2.2.2.2.2.2.2.1.2.2⟩,
      h1m.trans hAst.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 3. Full `fe_mul` (`0x01d8`), `fe_mul_ip` (`0x01d6`), `fe_sqr_ip` (`0x01d4`), `fe_sqr`
(`0x01d0`) -/

private theorem xyzzWordsVal_split4 {ws : List (BitVec 32)} (hlen : ws.length = 8) :
    xyzzWordsVal ws = xyzzWordsVal (ws.take 4) + 2 ^ 128 * xyzzWordsVal (ws.drop 4) ∧
    xyzzWordsVal (ws.take 4) = xyzzWordsVal ws % 2 ^ 128 ∧
    xyzzWordsVal (ws.drop 4) = xyzzWordsVal ws / 2 ^ 128 := by
  have h1 : ws = ws.take 4 ++ ws.drop 4 := (List.take_append_drop 4 ws).symm
  have htLen : (ws.take 4).length = 4 := by rw [List.length_take, hlen]; omega
  have hval : xyzzWordsVal ws = xyzzWordsVal (ws.take 4) + 2 ^ 128 * xyzzWordsVal (ws.drop 4) := by
    conv => lhs; rw [h1]
    rw [xyzzWordsVal_append, htLen]
  have htLt : xyzzWordsVal (ws.take 4) < 2 ^ 128 := by
    have := xyzzWordsVal_lt (ws.take 4); rwa [htLen] at this
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htLt]
  · rw [hval, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt htLt,
      Nat.zero_add]

/-- **Exact `fe_mul` (`0x01d8`, `815` steps) Contract:**
Computes `out = feLazyMul A B < 2^256` with `out % p256 = montMul A B`, completely alias-safe
(`dst`, `aPtr`, `bPtr` may alias arbitrarily, requiring only disjointness from `[sp - 12, sp)`). -/
theorem xyzz_fe_mul_spec {fs : XyzzFastState} {sp dst aPtr bPtr ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01d8#32)
    (hsp : fs.getR .x2 = sp) (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = aPtr)
    (hb : fs.getR .x12 = bPtr) (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haAl : aPtr.toNat % 4 = 0) (haNe : aPtr ≠ 0#32) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat + 32 ≤ sp.toNat - 12 ∨ sp.toNat ≤ aPtr.toNat)
    (hbDisj : bPtr.toNat + 32 ≤ sp.toNat - 12 ∨ sp.toNat ≤ bPtr.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 815) :
    let aWs := fsReadWords fs (aPtr.toNat / 4) 8
    let bWs := fsReadWords fs (bPtr.toNat / 4) 8
    let sp' := sp + 0xfffffff4#32
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feMulPcs (feMulObs sp dst aPtr bPtr) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) ∧
      xyzzWordsVal outWs % p256 = montMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = sp ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32])
        (dst.toNat / 4) outWs := by
  intro aWs bWs sp'
  have hspInfo := bv32_sp_sub12 hspAl hspLo hspHi
  dsimp only at hspInfo
  have hspFit : sp'.toNat / 4 + 3 ≤ 1024 := by dsimp only [sp']; omega
  have hloSp2 : 0x0edc ≤ (sp' + 8#32).toNat := by
    have h8 : (8#32 : BitVec 32).toNat = 8 := rfl
    dsimp only [sp']; rw [BitVec.toNat_add, h8]; omega
  have hExSp2 := bv32_aligned_extract hspInfo.2.1 (off := 8) (by decide) (by omega)
  rw [show (8 : Nat) / 4 = 2 from rfl] at hExSp2
  have ha16Nat : (aPtr + 16#32).toNat = aPtr.toNat + 16 := by
    have h16 : (16#32 : BitVec 32).toNat = 16 := rfl
    rw [BitVec.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
  have ha16Al : (aPtr + 16#32).toNat % 4 = 0 := by omega
  have ha16Hi : (aPtr + 16#32).toNat + 16 ≤ 0x1000 := by omega
  have ha16Div : (aPtr + 16#32).toNat / 4 = aPtr.toNat / 4 + 4 := by omega
  have ha1Out : ∀ k < 4, (BitVec.ofNat 10 (aPtr.toNat / 4 + k)).toNat < sp'.toNat / 4 ∨
      sp'.toNat / 4 + 3 ≤ (BitVec.ofNat 10 (aPtr.toNat / 4 + k)).toNat := by
    intro k hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : aPtr.toNat / 4 + k < 1024)]
    dsimp only [sp']; omega
  have ha2Out : ∀ k < 4, (BitVec.ofNat 10 (aPtr.toNat / 4 + 4 + k)).toNat < sp'.toNat / 4 ∨
      sp'.toNat / 4 + 3 ≤ (BitVec.ofNat 10 (aPtr.toNat / 4 + 4 + k)).toNat := by
    intro k hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : aPtr.toNat / 4 + 4 + k < 1024)]
    dsimp only [sp']; omega
  have hbOut : ∀ k < 8, (BitVec.ofNat 10 (bPtr.toNat / 4 + k)).toNat < sp'.toNat / 4 ∨
      sp'.toNat / 4 + 3 ≤ (BitVec.ofNat 10 (bPtr.toNat / 4 + k)).toNat := by
    intro k hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bPtr.toNat / 4 + k < 1024)]
    dsimp only [sp']; omega
  let cPro := clks.take 14
  let cP1 := (clks.drop 14).take 294
  let cR1 := (clks.drop 308).take 84
  let cBeq1 := clks[392]'(by omega)
  let cLb := (clks.drop 393).take 2
  let cJ1 := clks[395]'(by omega)
  let cP2 := (clks.drop 396).take 294
  let cR2 := (clks.drop 690).take 84
  let cBeq2 := clks[774]'(by omega)
  let cEpi := (clks.drop 775).take 13
  let cFold := clks.drop 788
  have hSplit : clks = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ [cJ1] ++
      cP2 ++ cR2 ++ [cBeq2] ++ cEpi ++ cFold := by
    calc clks = cPro ++ clks.drop 14 := (List.take_append_drop 14 clks).symm
      _ = cPro ++ cP1 ++ clks.drop 308 := by rw [xyzz_drop_cut clks 14 294]; simp [cP1]
      _ = cPro ++ cP1 ++ cR1 ++ clks.drop 392 := by rw [xyzz_drop_cut clks 308 84]; simp [cR1]
      _ = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ clks.drop 393 := by
          rw [xyzz_drop_split1 clks 392 (by omega)]; simp [cBeq1]
      _ = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ clks.drop 395 := by
          rw [xyzz_drop_cut clks 393 2]; simp [cLb]
      _ = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ [cJ1] ++ clks.drop 396 := by
          rw [xyzz_drop_split1 clks 395 (by omega)]; simp [cJ1]
      _ = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ [cJ1] ++ cP2 ++ clks.drop 690 := by
          rw [xyzz_drop_cut clks 396 294]; simp [cP2]
      _ = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ [cJ1] ++ cP2 ++ cR2 ++ clks.drop 774 := by
          rw [xyzz_drop_cut clks 690 84]; simp [cR2]
      _ = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ [cJ1] ++ cP2 ++ cR2 ++ [cBeq2] ++
            clks.drop 775 := by
          rw [xyzz_drop_split1 clks 774 (by omega)]; simp [cBeq2]
      _ = _ := by rw [xyzz_drop_cut clks 775 13]; simp [cEpi, cFold]
  obtain ⟨fs1, hPro, h1pc, h1sp, h1a, h1b, h1r27, h1f0, h1f123, h1m⟩ :=
    feMul_prolog_spec (clks := cPro) hpc hsp hdst ha hb hra hf0 hspAl hspLo hspHi
      (by simp [cPro, hclks])
  obtain ⟨fs2, s1Ws, hP1, hs1Len, hs1Val, h2pc, h2sp, h2b, h2r27, h2f0, h2f123, h2m⟩ :=
    xyzz_feMul_pass_spec (fs := fs1) (aPtr := aPtr) (bPtr := bPtr) (wWs := List.replicate 8 0#32)
      (clks := cP1) h1pc h1a h1b h1f0 rfl haAl (by omega) hbAl hbHi (by simp [cP1, hclks])
  obtain ⟨fs3, w1Ws, hR1, hw1Len, hw1Val, _, h3pc, h3sp, h3r11, h3b, h3f0, h3f123, h3m⟩ :=
    xyzz_montRed4_spec (fs := fs2) (sp := sp') (t0 := fs2.getR .x5) (t1 := fs2.getR .x6)
      (t2 := fs2.getR .x7) (t3 := fs2.getR .x26) (w8 := 0#32) (sWs := s1Ws) (clks := cR1)
      h2pc (h2sp.trans h1sp) rfl rfl rfl rfl (h2r27.trans h1r27) h2f0 hs1Len (by decide)
      hspInfo.2.1 hspInfo.2.2.2.1 (by simp [cR1, hclks])
  have hm3Eq : fs3.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, aPtr] :=
    h3m.trans (h2m.trans h1m)
  have h3r11Eq : fs3.getR .x11 = aPtr := by
    rw [h3r11, h2m, h1m]
    exact memWriteWords_get hspFit (k := 2) (by simp)
  have hneA : (fs3.getR .x11 == 0#32) = false := by
    rw [h3r11Eq]; exact beq_false_of_ne haNe
  have hBeq1 := xyzzRun_step1 0x03d0 4 (.beq .x11 .x0 12#32) cBeq1 fs3 h3pc feMul_beq_chk
    (fun _ _ _ h => by cases h) trivial
  let fs3b := execXyzzOp cBeq1 (.beq .x11 .x0 12#32) 4 fs3
  have h3bEq : fs3b = { fs3 with pc := 0x03d4#32 } := by
    have h0eq : fs3.getR .x0 = 0#32 := rfl
    simp only [fs3b, execXyzzOp, h3pc, h0eq, hneA, Bool.false_eq_true, ↓reduceIte]; congr 1
  have h3bsp : fs3b.getR .x2 = sp' := by rw [h3bEq]; exact h3sp
  have hLb := xyzzRun_block_anyClks 0x03d4 feMulLoopBackSteps cLb fs3b (by rw [h3bEq])
    (by simp [cLb, feMulLoopBackSteps, hclks]) rfl feMulLoopBack_chk (by
      simp only [blockReady0, blockReady, feMulLoopBackSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, h3bsp]
      exact ⟨⟨hloSp2, hExSp2.1, hExSp2.2.1⟩, trivial, trivial⟩)
  let fs3c := execXyzzBlock0 feMulLoopBackSteps fs3b
  have hpc3c : fs3c.pc = 0x03d8#32 :=
    execXyzzBlock0_pc feMulLoopBackSteps 0x03d4 fs3b (by rw [h3bEq]) (by decide) rfl
  have hJ1 := xyzzRun_step1 0x03d8 2 (.jal .x0 0xfffffe1c#32) cJ1 fs3c hpc3c feMulLoopBack_j_chk
    (fun _ _ _ h => by cases h) trivial
  let fs4 := execXyzzOp cJ1 (.jal .x0 0xfffffe1c#32) 2 fs3c
  have hfs4Eq : fs4 = { fs3c with pc := 0x01f4#32 } := by
    simp only [fs4, execXyzzOp, XyzzFastState.setR, hpc3c]; congr 1
  have h4State : fs4.pc = 0x01f4#32 ∧ fs4.getR .x2 = sp' ∧ fs4.getR .x11 = aPtr + 16#32 ∧
      fs4.getR .x12 = bPtr ∧ fs4.getR .x27 = fs3.getR .x27 ∧ fs4.f0.entries = w1Ws ∧
      F123Eq fs4 fs3 ∧
      fs4.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32] := by
    rw [hfs4Eq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, h3bEq, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set]
      exact h3sp
    · simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, h3bEq, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set]
      change fs3.getR .x11 + 16#32 = aPtr + 16#32; rw [h3r11Eq]
    · simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, h3bEq, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set]
      exact h3b.trans h2b
    · simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, h3bEq, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem]
    · simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, h3bEq, XyzzFastState.setR,
        XyzzFastState.writeMem]
      exact h3f0
    · simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, h3bEq, XyzzFastState.setR,
        XyzzFastState.writeMem, F123Eq]
      exact ⟨trivial, trivial, trivial⟩
    · funext a
      have h3b0 : fs3b.getR .x0 = 0#32 := rfl
      have h3bm : fs3b.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, aPtr] := by
        rw [h3bEq]; exact hm3Eq
      simp only [fs3c, execXyzzBlock0, execXyzzBlock, feMulLoopBackSteps, List.length_cons,
        List.length_nil, List.replicate, execXyzzOp, XyzzFastState.setR,
        XyzzFastState.writeMem, h3bsp, h3b0, h3bm, memWriteWords, Nat.add_assoc]
      dsimp only [sp']
      rw [hExSp2.2.2]
      by_cases h2a : a = BitVec.ofNat 10 ((sp + 0xfffffff4#32).toNat / 4 + 2) <;>
        simp only [beq_iff_eq, h2a, ↓reduceIte]
  -- Algebraic Pass 1 value = feLazyMulPass1 A B
  have haRead1 : fsReadWords fs1 (aPtr.toNat / 4) 4 = aWs.take 4 := by
    rw [show aWs.take 4 = fsReadWords fs (aPtr.toNat / 4) 4 from by
      apply List.ext_getElem (by simp [aWs, fsReadWords_length])
      intro i hi _
      have hi4 : i < 4 := by simp [aWs, fsReadWords_length] at hi; exact hi
      rw [List.getElem_take, fsReadWords_getElem fs _ 8 i (by omega),
        fsReadWords_getElem fs _ 4 i hi4]]
    apply fsReadWords_congr; intro k hk
    rw [h1m, memWriteWords_out hspFit (ha1Out k hk)]
  have hbRead1 : fsReadWords fs1 (bPtr.toNat / 4) 8 = bWs := by
    apply fsReadWords_congr; intro k hk
    rw [h1m, memWriteWords_out hspFit (hbOut k hk)]
  have haSplit := xyzzWordsVal_split4 (ws := aWs) (fsReadWords_length ..)
  have hbLt : xyzzWordsVal bWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt bWs; rwa [fsReadWords_length] at this
  have haLt : xyzzWordsVal aWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt aWs; rwa [fsReadWords_length] at this
  have hPass1Eq : xyzzWordsVal w1Ws + (fs3.getR .x27).toNat * 2 ^ 256 =
      feLazyMulPass1 (xyzzWordsVal aWs) (xyzzWordsVal bWs) := by
    have h0rep : xyzzWordsVal (List.replicate 8 0#32) = 0 := by decide
    rw [haRead1, hbRead1, h0rep, Nat.zero_add] at hs1Val
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, hs1Val, haSplit.2.1] at hw1Val
    exact hw1Val
  have hc8_1Le : (fs3.getR .x27).toNat ≤ 1 := by
    have hp1Div := (feLazyMulPass1_le_max (a := xyzzWordsVal aWs) hbLt).2
    have hw1Lt : xyzzWordsVal w1Ws < 2 ^ 256 := by
      have := xyzzWordsVal_lt w1Ws; rwa [hw1Len] at this
    rw [← hPass1Eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hw1Lt, Nat.zero_add] at hp1Div
    exact hp1Div
  -- Pass 2
  obtain ⟨fs5, s2Ws, hP2, hs2Len, hs2Val, h5pc, h5sp, h5b, h5r27, h5f0, h5f123, h5m⟩ :=
    xyzz_feMul_pass_spec (fs := fs4) (aPtr := aPtr + 16#32) (bPtr := bPtr) (wWs := w1Ws)
      (clks := cP2) h4State.1 h4State.2.2.1 h4State.2.2.2.1 h4State.2.2.2.2.2.1 hw1Len
      ha16Al ha16Hi hbAl hbHi (by simp [cP2, hclks])
  obtain ⟨fs6, w2Ws, hR2, hw2Len, hw2Val, hc8_2, h6pc, h6sp, h6r11, _, h6f0, h6f123, h6m⟩ :=
    xyzz_montRed4_spec (fs := fs5) (sp := sp') (t0 := fs5.getR .x5) (t1 := fs5.getR .x6)
      (t2 := fs5.getR .x7) (t3 := fs5.getR .x26) (w8 := fs3.getR .x27) (sWs := s2Ws) (clks := cR2)
      h5pc (h5sp.trans h4State.2.1) rfl rfl rfl rfl (h5r27.trans h4State.2.2.2.2.1) h5f0 hs2Len
      hc8_1Le hspInfo.2.1 hspInfo.2.2.2.1 (by simp [cR2, hclks])
  have hm6Eq : fs6.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32] :=
    h6m.trans (h5m.trans h4State.2.2.2.2.2.2.2)
  have h6r11Eq : fs6.getR .x11 = 0#32 := by
    rw [h6r11, h5m, h4State.2.2.2.2.2.2.2]
    exact memWriteWords_get hspFit (k := 2) (by simp)
  have hBeq2 := xyzzRun_step1 0x03d0 4 (.beq .x11 .x0 12#32) cBeq2 fs6 h6pc feMul_beq_chk
    (fun _ _ _ h => by cases h) trivial
  let fs6b := execXyzzOp cBeq2 (.beq .x11 .x0 12#32) 4 fs6
  have h6bEq : fs6b = { fs6 with pc := 0x03dc#32 } := by
    have h0eq : fs6.getR .x0 = 0#32 := rfl
    simp only [fs6b, execXyzzOp, h6pc, h0eq, h6r11Eq, beq_self_eq_true, ↓reduceIte]; congr 1
  rcases list_eq_8 hw2Len with ⟨u0, u1, u2, u3, u4, u5, u6, u7, hw2Eq⟩
  have h6bm0 : fs6b.mem (BitVec.ofNat 10 (sp'.toNat / 4)) = ra := by
    rw [h6bEq, hm6Eq]
    have h := memWriteWords_get (m := fs.mem) (wIdx := sp'.toNat / 4)
      (vs := [ra, dst, 0#32]) (k := 0) hspFit (Nat.zero_lt_succ 2)
    rw [Nat.add_zero] at h; exact h
  have h6bm1 : fs6b.mem (BitVec.ofNat 10 (sp'.toNat / 4 + 1)) = dst := by
    rw [h6bEq, hm6Eq]
    exact memWriteWords_get (m := fs.mem) (wIdx := sp'.toNat / 4)
      (vs := [ra, dst, 0#32]) (k := 1) hspFit (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  obtain ⟨fs7, hEpi, h7pc, h7r1, h7sp, h7dst, h7r8, h7r9, h7r3, h7r4, h7r26, h7r27, h7r11, h7r12,
    h7r15, h7f0, h7f123, h7m⟩ :=
    feMul_epilog_spec (fs := fs6b) (sp := sp) (sp' := sp') (ra := ra) (dst := dst)
      (c8 := fs6.getR .x27) (clks := cEpi) (by rw [h6bEq]) (by rw [h6bEq]; exact h6sp) rfl
      (by rw [h6bEq]; rfl) (by rw [h6bEq]; exact h6f0.trans hw2Eq)
      h6bm0 h6bm1 hspAl hspLo hspHi (by simp [cEpi, hclks])
  obtain ⟨fs8, hFold, h8pc, h8r1, h8sp, h8dst, h8f, h8m⟩ :=
    xyzz_lazy_fold_add_reg_spec (fs := fs7) (dst := dst) (ra := ra) (clks := cFold)
      h7pc h7dst h7r1 hdAl hdLo hdHi hret (by simp [cFold, hclks])
  have hfull := (((((((((hPro.trans hP1).trans hR1).trans hBeq1).trans hLb).trans hJ1).trans
    hP2).trans hR2).trans hBeq2).trans hEpi).trans hFold
  rw [← hSplit] at hfull
  -- Algebraic Pass 2 value = feLazyMulPass2 A B -> lazyFoldAddWords = feLazyMul A B
  have haRead2 : fsReadWords fs4 ((aPtr + 16#32).toNat / 4) 4 = aWs.drop 4 := by
    rw [ha16Div]
    rw [show aWs.drop 4 = fsReadWords fs (aPtr.toNat / 4 + 4) 4 from by
      apply List.ext_getElem (by simp [aWs, fsReadWords_length])
      intro i hi _
      have hi4 : i < 4 := by simp [aWs, fsReadWords_length] at hi; exact hi
      have hi8 : 4 + i < 8 := Nat.add_lt_add_left hi4 4
      rw [List.getElem_drop, fsReadWords_getElem fs _ 8 (4 + i) hi8,
        fsReadWords_getElem fs _ 4 i hi4, Nat.add_assoc]]
    apply fsReadWords_congr; intro k hk
    rw [h4State.2.2.2.2.2.2.2, memWriteWords_out hspFit (ha2Out k hk)]
  have hbRead2 : fsReadWords fs4 (bPtr.toNat / 4) 8 = bWs := by
    apply fsReadWords_congr; intro k hk
    rw [h4State.2.2.2.2.2.2.2, memWriteWords_out hspFit (hbOut k hk)]
  have hPass2Eq : xyzzWordsVal w2Ws + (fs6.getR .x27).toNat * 2 ^ 256 =
      feLazyMulPass2 (xyzzWordsVal aWs) (xyzzWordsVal bWs) := by
    rw [haRead2, hbRead2] at hs2Val
    have hS2 : xyzzWordsVal s2Ws + 2 ^ 256 *
        (xyzzWordsVal [fs5.getR .x5, fs5.getR .x6, fs5.getR .x7, fs5.getR .x26] +
          (fs3.getR .x27).toNat) =
        feLazyMulPass1 (xyzzWordsVal aWs) (xyzzWordsVal bWs) +
          (xyzzWordsVal aWs / 2 ^ 128) * xyzzWordsVal bWs := by
      rw [Nat.mul_add, ← Nat.add_assoc, hs2Val, haSplit.2.2, ← hPass1Eq,
        Nat.mul_comm (2 ^ 256) (fs3.getR .x27).toNat, Nat.add_right_comm]
    rw [hS2] at hw2Val
    exact hw2Val
  have hSpec := feLazyMul_spec haLt hbLt
  have hw2Lt : xyzzWordsVal w2Ws < 2 ^ 256 := by
    have := xyzzWordsVal_lt w2Ws; rwa [hw2Len] at this
  have hmodDiv : xyzzWordsVal w2Ws =
    feLazyMulPass2 (xyzzWordsVal aWs) (xyzzWordsVal bWs) % 2 ^ 256 ∧
      (fs6.getR .x27).toNat = feLazyMulPass2 (xyzzWordsVal aWs) (xyzzWordsVal bWs) / 2 ^ 256 := by
    refine ⟨?_, ?_⟩
    · rw [← hPass2Eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw2Lt]
    · rw [← hPass2Eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hw2Lt, Nat.zero_add]
  have hc8_2Le : (fs6.getR .x27).toNat < 2 ^ 31 := Nat.lt_of_le_of_lt hc8_2 (by decide)
  let outWs := lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 (fs6.getR .x27)
  have houtVal : xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) := by
    have hfold := lazyFoldAddWords_val u0 u1 u2 u3 u4 u5 u6 u7 (fs6.getR .x27) hc8_2Le
    rw [← hw2Eq, hmodDiv.1, hmodDiv.2] at hfold
    change xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) % 2 ^ 256 at hfold
    rw [hfold, Nat.mod_eq_of_lt hSpec.1]
  rw [h7r8, h7r9, h7r3, h7r4, h7r26, h7r27, h7r11, h7r12, h7r15, h7m, h6bEq, hm6Eq] at h8m
  have hfull' : XyzzRun feMulPcs (feMulObs sp dst aPtr bPtr) fs clks fs8 := by
    have hLbObs : blockObs0 0x03d4 feMulLoopBackSteps fs3b =
        [ { pc := 0x03d4#32, memClass := .exact true (sp' + 8#32) 4, status := some .stepped }
        , { pc := 0x03d6#32, memClass := .none, status := some .stepped } ] := by
      simp only [blockObs0, blockObs, feMulLoopBackSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, h3bsp]
    have hPcsEq : blockPcs 0x01d8 feMulPrologSteps ++ feMulPassPcs ++ montRed4Pcs ++
        [0x03d0#32] ++ blockPcs 0x03d4 feMulLoopBackSteps ++ [0x03d8#32] ++
        feMulPassPcs ++ montRed4Pcs ++ [0x03d0#32] ++
        (blockPcs 0x03dc feMulEpilogSteps ++ [0x03f4#32]) ++ lazyFoldAddPcs = feMulPcs := by
      simp only [feMulPcs, blockPcs, feMulLoopBackSteps, List.append_assoc, List.cons_append,
        List.nil_append]
    have hObsEq :
        [ { pc := 0x01d8#32, memClass := .none, status := some .stepped }
        , { pc := 0x01da#32, memClass := .exact true sp' 4, status := some .stepped }
        , { pc := 0x01dc#32, memClass := .exact true (sp' + 4#32) 4, status := some .stepped }
        , { pc := 0x01de#32, memClass := .exact true (sp' + 8#32) 4, status := some .stepped }
        , { pc := 0x01e0#32, memClass := .none, status := some .stepped }
        , { pc := 0x01e2#32, memClass := .none, status := some .stepped }
        , { pc := 0x01e4#32, memClass := .none, status := some .stepped }
        , { pc := 0x01e6#32, memClass := .none, status := some .stepped }
        , { pc := 0x01e8#32, memClass := .none, status := some .stepped }
        , { pc := 0x01ea#32, memClass := .none, status := some .stepped }
        , { pc := 0x01ec#32, memClass := .none, status := some .stepped }
        , { pc := 0x01ee#32, memClass := .none, status := some .stepped }
        , { pc := 0x01f0#32, memClass := .none, status := some .stepped }
        , { pc := 0x01f2#32, memClass := .none, status := some .stepped } ] ++
        feMulPassObs aPtr bPtr ++ montRed4Obs sp' ++
        [{ pc := 0x03d0#32, memClass := .none, status := some .stepped }] ++
        [ { pc := 0x03d4#32, memClass := .exact true (sp' + 8#32) 4, status := some .stepped }
        , { pc := 0x03d6#32, memClass := .none, status := some .stepped } ] ++
        [{ pc := 0x03d8#32, memClass := .none, status := some .stepped }] ++
        feMulPassObs (aPtr + 16#32) bPtr ++ montRed4Obs sp' ++
        [{ pc := 0x03d0#32, memClass := .none, status := some .stepped }] ++
        [ { pc := 0x03dc#32, memClass := .none, status := some .stepped }
        , { pc := 0x03de#32, memClass := .none, status := some .stepped }
        , { pc := 0x03e0#32, memClass := .none, status := some .stepped }
        , { pc := 0x03e2#32, memClass := .none, status := some .stepped }
        , { pc := 0x03e4#32, memClass := .none, status := some .stepped }
        , { pc := 0x03e6#32, memClass := .none, status := some .stepped }
        , { pc := 0x03e8#32, memClass := .none, status := some .stepped }
        , { pc := 0x03ea#32, memClass := .none, status := some .stepped }
        , { pc := 0x03ec#32, memClass := .none, status := some .stepped }
        , { pc := 0x03ee#32, memClass := classifyXyzzMemAccess (some (false, sp', 4))
            status := some .stepped }
        , { pc := 0x03f0#32, memClass := classifyXyzzMemAccess (some (false, sp' + 4#32, 4))
            status := some .stepped }
        , { pc := 0x03f2#32, memClass := .none, status := some .stepped }
        , { pc := 0x03f4#32, memClass := .none, status := some .stepped } ] ++
        lazyFoldAddObs dst = feMulObs sp dst aPtr bPtr := by
      unfold feMulObs
      dsimp only [sp']
      simp only [List.append_assoc]
      rfl
    rw [hPcsEq, hLbObs] at hfull
    dsimp only [fastOpObs] at hfull
    rw [hObsEq] at hfull
    exact hfull
  refine ⟨fs8, outWs, hfull', rfl, houtVal, by rw [houtVal]; exact hSpec.2, h8pc, h8r1,
    h8sp.trans h7sp, h8dst, (congrArg BioFifo.entries h8f.1).trans h7f0, ?_, h8m⟩
  · refine ⟨h8f.2.1.trans (h7f123.1.trans (h6f123.1.trans (h5f123.1.trans
        (h4State.2.2.2.2.2.2.1.1.trans (h3f123.1.trans (h2f123.1.trans h1f123.1)))))),
      h8f.2.2.1.trans (h7f123.2.1.trans (h6f123.2.1.trans (h5f123.2.1.trans
        (h4State.2.2.2.2.2.2.1.2.1.trans (h3f123.2.1.trans (h2f123.2.1.trans h1f123.2.1)))))),
      h8f.2.2.2.trans (h7f123.2.2.trans (h6f123.2.2.trans (h5f123.2.2.trans
        (h4State.2.2.2.2.2.2.1.2.2.trans (h3f123.2.2.trans (h2f123.2.2.trans h1f123.2.2))))))⟩

/-- **Exact `fe_mul_ip` (`0x01d6`, `816` steps) Contract:** `dst := montMul dst bPtr (mod p256)`. -/
theorem xyzz_fe_mul_ip_spec {fs : XyzzFastState} {sp dst bPtr ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01d6#32)
    (hsp : fs.getR .x2 = sp) (hdst : fs.getR .x10 = dst) (hb : fs.getR .x12 = bPtr)
    (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hdDisj : dst.toNat + 32 ≤ sp.toNat - 12 ∨ sp.toNat ≤ dst.toNat)
    (hbDisj : bPtr.toNat + 32 ≤ sp.toNat - 12 ∨ sp.toNat ≤ bPtr.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 816) :
    let aWs := fsReadWords fs (dst.toNat / 4) 8
    let bWs := fsReadWords fs (bPtr.toNat / 4) 8
    let sp' := sp + 0xfffffff4#32
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feMulIpPcs (feMulIpObs sp dst bPtr) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) ∧
      xyzzWordsVal outWs % p256 = montMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = sp ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32])
        (dst.toNat / 4) outWs := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have h1 := xyzzRun_step1 0x01d6 2 (.add .x11 .x0 .x10) c0 fs hpc feMulIp_mv_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.add .x11 .x0 .x10) 2 fs
    have hdNe : dst ≠ 0#32 := by
      intro h; subst h; simp at hdLo
    have h1st : fs1.pc = 0x01d8#32 ∧ fs1.getR .x2 = sp ∧ fs1.getR .x10 = dst ∧
        fs1.getR .x11 = dst ∧ fs1.getR .x12 = bPtr ∧ fs1.getR .x1 = ra ∧
        fs1.f0.entries = [] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hdst hb hra
      dsimp only at hpc hf0; subst pc0 f0e
      simp only [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set, hsp, hdst, hb, hra, BitVec.zero_add, F123Eq]
      exact ⟨by decide, trivial, trivial, trivial, trivial, trivial, trivial,
        ⟨trivial, trivial, trivial⟩, trivial⟩
    obtain ⟨fs', outWs, hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_spec (fs := fs1) (clks := cs) h1st.1 h1st.2.1 h1st.2.2.1 h1st.2.2.2.1
        h1st.2.2.2.2.1 h1st.2.2.2.2.2.1 h1st.2.2.2.2.2.2.1 hspAl hspLo hspHi hdAl hdLo hdHi
        hdAl hdNe hdHi hbAl hbHi hdDisj hbDisj hret (Nat.succ.inj hclks)
    have hfull := h1.trans hM
    have haEq : fsReadWords fs1 (dst.toNat / 4) 8 = fsReadWords fs (dst.toNat / 4) 8 :=
      fsReadWords_congr fun k _ => congrFun h1st.2.2.2.2.2.2.2.2 _
    have hbEq : fsReadWords fs1 (bPtr.toNat / 4) 8 = fsReadWords fs (bPtr.toNat / 4) 8 :=
      fsReadWords_congr fun k _ => congrFun h1st.2.2.2.2.2.2.2.2 _
    rw [haEq, hbEq] at hVal hMod
    rw [h1st.2.2.2.2.2.2.2.2] at hm'
    refine ⟨fs', outWs, by simpa only [feMulIpPcs, feMulIpObs, fastOpObs, List.singleton_append]
      using hfull, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0',
      ⟨hf123'.1.trans h1st.2.2.2.2.2.2.2.1.1, hf123'.2.1.trans h1st.2.2.2.2.2.2.2.1.2.1,
       hf123'.2.2.trans h1st.2.2.2.2.2.2.2.1.2.2⟩, hm'⟩

/-- **Exact `fe_sqr_ip` (`0x01d4`, `817` steps) Contract:** `dst := montMul dst dst (mod p256)`. -/
theorem xyzz_fe_sqr_ip_spec {fs : XyzzFastState} {sp dst ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01d4#32)
    (hsp : fs.getR .x2 = sp) (hdst : fs.getR .x10 = dst) (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = [])
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hdDisj : dst.toNat + 32 ≤ sp.toNat - 12 ∨ sp.toNat ≤ dst.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 817) :
    let aWs := fsReadWords fs (dst.toNat / 4) 8
    let sp' := sp + 0xfffffff4#32
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feSqrIpPcs (feSqrIpObs sp dst) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal aWs) ∧
      xyzzWordsVal outWs % p256 = montMul (xyzzWordsVal aWs) (xyzzWordsVal aWs) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = sp ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32])
        (dst.toNat / 4) outWs := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have h1 := xyzzRun_step1 0x01d4 2 (.add .x12 .x0 .x10) c0 fs hpc feSqrIp_mv_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.add .x12 .x0 .x10) 2 fs
    have h1st : fs1.pc = 0x01d6#32 ∧ fs1.getR .x2 = sp ∧ fs1.getR .x10 = dst ∧
        fs1.getR .x12 = dst ∧ fs1.getR .x1 = ra ∧ fs1.f0.entries = [] ∧
        F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hdst hra
      dsimp only at hpc hf0; subst pc0 f0e
      simp only [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set, hsp, hdst, hra, BitVec.zero_add, F123Eq]
      exact ⟨by decide, trivial, trivial, trivial, trivial, trivial,
        ⟨trivial, trivial, trivial⟩, trivial⟩
    obtain ⟨fs', outWs, hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_ip_spec (fs := fs1) (clks := cs) h1st.1 h1st.2.1 h1st.2.2.1 h1st.2.2.2.1
        h1st.2.2.2.2.1 h1st.2.2.2.2.2.1 hspAl hspLo hspHi hdAl hdLo hdHi hdAl hdHi hdDisj hdDisj
        hret (Nat.succ.inj hclks)
    have hfull := h1.trans hM
    have haEq : fsReadWords fs1 (dst.toNat / 4) 8 = fsReadWords fs (dst.toNat / 4) 8 :=
      fsReadWords_congr fun k _ => congrFun h1st.2.2.2.2.2.2.2 _
    rw [haEq] at hVal hMod
    rw [h1st.2.2.2.2.2.2.2] at hm'
    refine ⟨fs', outWs, by simpa only [feSqrIpPcs, feSqrIpObs, feMulIpPcs, feMulIpObs, fastOpObs,
      List.singleton_append] using hfull, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0',
      ⟨hf123'.1.trans h1st.2.2.2.2.2.2.1.1, hf123'.2.1.trans h1st.2.2.2.2.2.2.1.2.1,
       hf123'.2.2.trans h1st.2.2.2.2.2.2.1.2.2⟩, hm'⟩

/-- **Exact `fe_sqr` (`0x01d0`, `817` steps) Contract:** `dst := montMul aPtr aPtr (mod p256)`. -/
theorem xyzz_fe_sqr_spec {fs : XyzzFastState} {sp dst aPtr ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x01d0#32)
    (hsp : fs.getR .x2 = sp) (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = aPtr)
    (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hspAl : sp.toNat % 4 = 0) (hspLo : 0x0ee8 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haAl : aPtr.toNat % 4 = 0) (haNe : aPtr ≠ 0#32) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat + 32 ≤ sp.toNat - 12 ∨ sp.toNat ≤ aPtr.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 817) :
    let aWs := fsReadWords fs (aPtr.toNat / 4) 8
    let sp' := sp + 0xfffffff4#32
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feSqrPcs (feSqrObs sp dst aPtr) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal aWs) ∧
      xyzzWordsVal outWs % p256 = montMul (xyzzWordsVal aWs) (xyzzWordsVal aWs) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = sp ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32])
        (dst.toNat / 4) outWs := by
  rcases clks with _ | ⟨c0, _ | ⟨c1, cs⟩⟩
  · simp at hclks
  · simp at hclks
  · have h1 := xyzzRun_step1 0x01d0 2 (.add .x12 .x0 .x11) c0 fs hpc feSqr_mv_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.add .x12 .x0 .x11) 2 fs
    have hpc1 : fs1.pc = 0x01d2#32 := by simp only [fs1, execXyzzOp, hpc]; decide
    have h2 := xyzzRun_step1 0x01d2 2 (.jal .x0 6#32) c1 fs1 hpc1 feSqr_j_chk
      (fun _ _ _ h => by cases h) trivial
    let fs2 := execXyzzOp c1 (.jal .x0 6#32) 2 fs1
    have h2st : fs2.pc = 0x01d8#32 ∧ fs2.getR .x2 = sp ∧ fs2.getR .x10 = dst ∧
        fs2.getR .x11 = aPtr ∧ fs2.getR .x12 = aPtr ∧ fs2.getR .x1 = ra ∧
        fs2.f0.entries = [] ∧ F123Eq fs2 fs ∧ fs2.mem = fs.mem := by
      have hfs2Eq : fs2 = { fs1 with pc := 0x01d8#32 } := by
        simp only [fs2, execXyzzOp, XyzzFastState.setR, hpc1]; congr 1
      rw [hfs2Eq]
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hdst ha hra
      dsimp only at hpc hf0; subst pc0 f0e
      simp only [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set, hsp, hdst, ha, hra, BitVec.zero_add, F123Eq]
      repeat (first | constructor | rfl | trivial)
    obtain ⟨fs', outWs, hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_spec (fs := fs2) (clks := cs) h2st.1 h2st.2.1 h2st.2.2.1 h2st.2.2.2.1
        h2st.2.2.2.2.1 h2st.2.2.2.2.2.1 h2st.2.2.2.2.2.2.1 hspAl hspLo hspHi hdAl hdLo hdHi
        haAl haNe haHi haAl haHi haDisj haDisj hret (Nat.succ.inj (Nat.succ.inj hclks))
    have hfull := (h1.trans h2).trans hM
    have haEq : fsReadWords fs2 (aPtr.toNat / 4) 8 = fsReadWords fs (aPtr.toNat / 4) 8 :=
      fsReadWords_congr fun k _ => congrFun h2st.2.2.2.2.2.2.2.2 _
    rw [haEq] at hVal hMod
    rw [h2st.2.2.2.2.2.2.2.2] at hm'
    refine ⟨fs', outWs, by simpa only [feSqrPcs, feSqrObs, fastOpObs, List.singleton_append,
      List.cons_append, List.nil_append] using hfull, hLen, hVal, hMod, hpc', hr1', hr2', hr10',
      hf0', ⟨hf123'.1.trans h2st.2.2.2.2.2.2.2.1.1, hf123'.2.1.trans h2st.2.2.2.2.2.2.2.1.2.1,
       hf123'.2.2.trans h2st.2.2.2.2.2.2.2.1.2.2⟩, hm'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
