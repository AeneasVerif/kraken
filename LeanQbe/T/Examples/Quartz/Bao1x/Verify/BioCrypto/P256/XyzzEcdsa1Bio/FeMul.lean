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
private theorem feMulPrologZero_parts_chk :
    checkXyzzBlock 0x01e0 (feMulPrologZeroSteps.take 5) = true ∧
    checkXyzzBlock 0x01ea (feMulPrologZeroSteps.drop 5) = true := by decide +kernel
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
  have h1 : (sp + 0xfffffff4#32).toNat = sp.toNat - 12 := by
    rw [BitVec.toNat_add, show (0xfffffff4#32 : BitVec 32).toNat = 4294967284 from rfl]; omega
  refine ⟨h1, by omega, by omega, by omega, ?_⟩
  rw [BitVec.add_assoc, show (0xfffffff4#32 + 12#32 : BitVec 32) = 0#32 by decide +kernel,
    BitVec.add_zero]

private theorem feMul_run_cast {p1 p2 : List (BitVec 32)} {o1 o2 : List XyzzObsStepClass}
    {c1 c2 : List (BitVec 30)} {fs fs' : XyzzFastState}
    (h : XyzzRun p1 o1 fs c1 fs') (hp : p1 = p2) (ho : o1 = o2) (hc : c1 = c2) :
    XyzzRun p2 o2 fs c2 fs' := by
  subst hp ho hc; exact h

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
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x01e0#32 at hpc; change f0e = [] at hf0; subst pc0 f0e
  let fs0 : XyzzFastState :=
    ⟨0x01e0#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
  let c1 := clks.take 5; let c2 := clks.drop 5
  have hRun1 := xyzzRun_block_anyClks 0x01e0 (feMulPrologZeroSteps.take 5) c1 fs0 rfl
    (by simp [c1, feMulPrologZeroSteps, hclks]) rfl feMulPrologZero_parts_chk.1
    ⟨trivial, rfl, rfl, rfl, rfl, trivial⟩
  let fsA := execXyzzBlock0 (feMulPrologZeroSteps.take 5) fs0
  have hpcA : fsA.pc = 0x01ea#32 :=
    execXyzzBlock0_pc (feMulPrologZeroSteps.take 5) 0x01e0 fs0 rfl (by decide) rfl
  have hAeq : execXyzzBlock0 (feMulPrologZeroSteps.take 5) fs0 =
      ⟨0x01ea#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, 0#32, r14, r15⟩,
      r26, r27, m0, ⟨[0#32, 0#32, 0#32, 0#32], f0l⟩, f1, f2, f3⟩ := by
    cases h : execXyzzBlock0 (feMulPrologZeroSteps.take 5) fs0 with
    | mk pcA rgA x26A x27A mA f0A f1A f2A f3A =>
    have hp : pcA = 0x01ea#32 := (congrArg XyzzFastState.pc h.symm).trans hpcA
    have hrg : rgA = ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, 0#32, r14, r15⟩ :=
      (congrArg XyzzFastState.regs h.symm).trans (by
        have hr : fsA.regs = ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, 0#32 + 0#32, r14,
          r15⟩ := rfl
        rw [hr, BitVec.zero_add])
    have hx26 : x26A = r26 := (congrArg XyzzFastState.x26 h.symm).trans rfl
    have hx27 : x27A = r27 := (congrArg XyzzFastState.x27 h.symm).trans rfl
    have hm : mA = m0 := (congrArg XyzzFastState.mem h.symm).trans rfl
    have hf0 : f0A = ⟨[0#32, 0#32, 0#32, 0#32], f0l⟩ :=
      (congrArg XyzzFastState.f0 h.symm).trans (by
        have hf : fsA.f0 = ⟨[0#32 + 0#32, 0#32 + 0#32, 0#32 + 0#32, 0#32 + 0#32], f0l⟩ := rfl
        rw [hf, BitVec.zero_add])
    have hf1 : f1A = f1 := (congrArg XyzzFastState.f1 h.symm).trans rfl
    have hf2 : f2A = f2 := (congrArg XyzzFastState.f2 h.symm).trans rfl
    have hf3 : f3A = f3 := (congrArg XyzzFastState.f3 h.symm).trans rfl
    subst hp hrg hx26 hx27 hm hf0 hf1 hf2 hf3; rfl
  rw [hAeq] at hRun1
  let fsA' : XyzzFastState :=
    ⟨0x01ea#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, 0#32, r14, r15⟩,
      r26, r27, m0, ⟨[0#32, 0#32, 0#32, 0#32], f0l⟩, f1, f2, f3⟩
  have hRun2 := xyzzRun_block_anyClks 0x01ea (feMulPrologZeroSteps.drop 5) c2 fsA' rfl
    (by simp [c2, feMulPrologZeroSteps, hclks]) rfl feMulPrologZero_parts_chk.2
    ⟨rfl, rfl, rfl, rfl, trivial, trivial⟩
  have hObs1 : blockObs0 0x01e0 (feMulPrologZeroSteps.take 5) fs0 =
      [ { pc := 0x01e0#32, memClass := .none, status := some .stepped }
      , { pc := 0x01e2#32, memClass := .none, status := some .stepped }
      , { pc := 0x01e4#32, memClass := .none, status := some .stepped }
      , { pc := 0x01e6#32, memClass := .none, status := some .stepped }
      , { pc := 0x01e8#32, memClass := .none, status := some .stepped } ] := rfl
  have hObs2 : blockObs0 0x01ea (feMulPrologZeroSteps.drop 5) fsA' =
      [ { pc := 0x01ea#32, memClass := .none, status := some .stepped }
      , { pc := 0x01ec#32, memClass := .none, status := some .stepped }
      , { pc := 0x01ee#32, memClass := .none, status := some .stepped }
      , { pc := 0x01f0#32, memClass := .none, status := some .stepped }
      , { pc := 0x01f2#32, memClass := .none, status := some .stepped } ] := rfl
  rw [hObs1] at hRun1; rw [hObs2] at hRun2
  have hRun : XyzzRun (blockPcs 0x01e0 feMulPrologZeroSteps)
      [ ns 0x01e0#32, ns 0x01e2#32, ns 0x01e4#32, ns 0x01e6#32, ns 0x01e8#32
      , ns 0x01ea#32, ns 0x01ec#32, ns 0x01ee#32, ns 0x01f0#32, ns 0x01f2#32 ] fs0 clks
      (execXyzzBlock0 (feMulPrologZeroSteps.drop 5) fsA') :=
    feMul_run_cast (hRun1.trans hRun2) rfl rfl (List.take_append_drop 5 clks)
  let fs1 := execXyzzBlock0 (feMulPrologZeroSteps.drop 5) fsA'
  exact ⟨fs1, hRun, execXyzzBlock0_pc (feMulPrologZeroSteps.drop 5) 0x01ea fsA' rfl (by decide) rfl,
    (rfl : fs1.getR .x2 = r2), (rfl : fs1.getR .x11 = r11), (rfl : fs1.getR .x12 = r12),
    BitVec.zero_add 0#32, rfl,
    ⟨(rfl : fs1.f1 = f1), (rfl : fs1.f2 = f2), (rfl : fs1.f3 = f3)⟩, (rfl : fs1.mem = m0)⟩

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
  have hsp' := bv32_sp_sub12 hspAl hspLo hspHi; dsimp only at hsp'
  have h0 := bv32_aligned_extract hsp'.2.1 (off := 0) (by decide) (by omega)
  have h1 := bv32_aligned_extract hsp'.2.1 (off := 4) (by decide) (by omega)
  have h2 := bv32_aligned_extract hsp'.2.1 (off := 8) (by decide) (by omega)
  have hlo0 : 0x0edc ≤ (sp' + 0#32).toNat := by rw [BitVec.add_zero]; exact hsp'.2.2.1
  have hlo1 : 0x0edc ≤ (sp' + 4#32).toNat := by
    dsimp only [sp']; rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl]; omega
  have hlo2 : 0x0edc ≤ (sp' + 8#32).toNat := by
    dsimp only [sp']; rw [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl]; omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x01d8#32 at hpc; change r2 = sp at hsp; change r10 = dst at hdst
  change r11 = aPtr at ha; change r12 = bPtr at hb; change r1 = ra at hra; change f0e = [] at hf0
  subst pc0 r2 r10 r11 r12 r1 f0e
  let fs0 : XyzzFastState :=
    ⟨0x01d8#32, ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, dst, aPtr, bPtr, r13, r14, r15⟩,
      r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
  let c1 := clks.take 4; let c2 := clks.drop 4
  have hRun1 := xyzzRun_block_anyClks 0x01d8 feMulPrologSaveSteps c1 fs0 rfl
    (by simp [c1, feMulPrologSaveSteps, hclks]) rfl feMulPrologSave_chk
    ⟨trivial, ⟨hlo0, h0.1, h0.2.1⟩, ⟨hlo1, h1.1, h1.2.1⟩, ⟨hlo2, h2.1, h2.2.1⟩, trivial⟩
  let fsA := execXyzzBlock0 feMulPrologSaveSteps fs0
  have hAf1 : fsA.f1 = f1 := rfl; have hAf2 : fsA.f2 = f2 := rfl; have hAf3 : fsA.f3 = f3 := rfl
  obtain ⟨fs1, hRun2, hpc1, h2sp, h2a, h2b, h2r27, h2f0, h2f123, h2m⟩ :=
    feMul_prolog_zero_spec (fs := fsA) (clks := c2)
      (execXyzzBlock0_pc feMulPrologSaveSteps 0x01d8 fs0 rfl (by decide) rfl) rfl
      (by simp [c2, hclks])
  have hObs1 : blockObs0 0x01d8 feMulPrologSaveSteps fs0 =
      [ ns 0x01d8#32, st 0x01da#32 sp', st 0x01dc#32 (sp' + 4#32), st 0x01de#32 (sp' + 8#32) ] := by
    change [_, XyzzObsStepClass.mk 0x01da#32 (.exact true (sp' + 0#32) 4) _, _, _] = _
    rw [BitVec.add_zero]; rfl
  rw [hObs1] at hRun1
  have hfull : XyzzRun (blockPcs 0x01d8 feMulPrologSteps)
      [ ns 0x01d8#32, st 0x01da#32 sp', st 0x01dc#32 (sp' + 4#32), st 0x01de#32 (sp' + 8#32)
      , ns 0x01e0#32, ns 0x01e2#32, ns 0x01e4#32, ns 0x01e6#32, ns 0x01e8#32
      , ns 0x01ea#32, ns 0x01ec#32, ns 0x01ee#32, ns 0x01f0#32, ns 0x01f2#32 ] fs0 clks fs1 :=
    feMul_run_cast (hRun1.trans hRun2) rfl rfl (List.take_append_drop 4 clks)
  dsimp only [F123Eq] at h2f123; rw [hAf1, hAf2, hAf3] at h2f123
  refine ⟨fs1, hfull, hpc1, h2sp.trans (rfl : fsA.getR .x2 = sp'),
    h2a.trans (rfl : fsA.getR .x11 = aPtr), h2b.trans (rfl : fsA.getR .x12 = bPtr),
    h2r27, h2f0, h2f123, ?_⟩
  rw [h2m]; funext a
  change (if a == (sp' + 8#32).extractLsb' 2 10 then aPtr else
    if a == (sp' + 4#32).extractLsb' 2 10 then dst else
    if a == (sp' + 0#32).extractLsb' 2 10 then ra else m0 a) = _
  have e0 : (sp' + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (sp'.toNat / 4) := by
    rw [h0.2.2, Nat.zero_div, Nat.add_zero]
  have e2 : (sp' + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (sp'.toNat / 4 + 1 + 1) := by
    rw [h2.2.2, show sp'.toNat / 4 + 8 / 4 = sp'.toNat / 4 + 1 + 1 by omega]
  rw [e0, h1.2.2, e2]; rfl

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
  have hspInfo := bv32_sp_sub12 hspAl hspLo hspHi; dsimp only at hspInfo
  have h0 := bv32_aligned_extract hspInfo.2.1 (off := 0) (by decide) (by omega)
  have h1 := bv32_aligned_extract hspInfo.2.1 (off := 4) (by decide) (by omega)
  have e0 : (sp' + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (sp'.toNat / 4) := by
    rw [h0.2.2, Nat.zero_div, Nat.add_zero]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x03ee#32 at hpc; change r2 = sp' at hsp; subst pc0 r2
  let fs0 : XyzzFastState :=
    ⟨0x03ee#32, ⟨r1, sp', r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  have hRun := xyzzRun_block_anyClks 0x03ee feMulEpilogLoadSteps clks fs0 rfl
    (by simp [feMulEpilogLoadSteps, hclks]) rfl feMulEpilogLoad_chk
    ⟨⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩, trivial, trivial⟩
  have hObs : blockObs0 0x03ee feMulEpilogLoadSteps fs0 =
      [ ld 0x03ee#32 sp', ld 0x03f0#32 (sp' + 4#32), ns 0x03f2#32 ] := by
    change [XyzzObsStepClass.mk 0x03ee#32 (classifyXyzzMemAccess (some (false, sp' + 0#32, 4))) _,
      _, _] = _
    rw [BitVec.add_zero]; rfl
  rw [hObs] at hRun
  let fs1 := execXyzzBlock0 feMulEpilogLoadSteps fs0
  exact ⟨fs1, hRun, execXyzzBlock0_pc feMulEpilogLoadSteps 0x03ee fs0 rfl (by decide) rfl,
    by change m0 ((sp' + 0#32).extractLsb' 2 10) = ra; rw [e0]; exact hm0, hspInfo.2.2.2.2,
    by change m0 ((sp' + 4#32).extractLsb' 2 10) = dst; rw [h1.2.2]; exact hm1,
    (rfl : fs1.getR .x8 = r8), (rfl : fs1.getR .x9 = r9), (rfl : fs1.getR .x3 = r3),
    (rfl : fs1.getR .x4 = r4), (rfl : fs1.getR .x26 = r26), (rfl : fs1.getR .x27 = r27),
    (rfl : fs1.getR .x11 = r11), (rfl : fs1.getR .x12 = r12), (rfl : fs1.getR .x15 = r15),
    (rfl : fs1.f0.entries = f0.entries),
    ⟨(rfl : fs1.f1 = f1), (rfl : fs1.f2 = f2), (rfl : fs1.f3 = f3)⟩, (rfl : fs1.mem = m0)⟩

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
  intro ns ld; subst hsp'
  let c1 := clks.take 9; let c2 := (clks.drop 9).take 3; let cJ := clks[12]'(by omega)
  have hSplit : clks = c1 ++ c2 ++ [cJ] := by
    calc clks = c1 ++ clks.drop 9 := (List.take_append_drop 9 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 9 3, xyzz_drop_split1 clks 12 (by omega),
          show clks.drop (12 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [c2, cJ]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x03dc#32 at hpc; change r2 = sp + 0xfffffff4#32 at hsp; change r27 = c8 at hr27
  change f0e = [w0, w1, w2, w3, w4, w5, w6, w7] at hf0; subst pc0 r2 r27 f0e
  let fs0 : XyzzFastState :=
    ⟨0x03dc#32, ⟨r1, sp + 0xfffffff4#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, c8, m0, ⟨[w0, w1, w2, w3, w4, w5, w6, w7], f0l⟩, f1, f2, f3⟩
  have hB1 := xyzzRun_block_anyClks 0x03dc feMulEpilogPopSteps c1 fs0 rfl
    (by simp [c1, feMulEpilogPopSteps, hclks]) rfl feMulEpilogPop_chk
    ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  let fsA := execXyzzBlock0 feMulEpilogPopSteps fs0
  have hAf1 : fsA.f1 = f1 := rfl; have hAf2 : fsA.f2 = f2 := rfl; have hAf3 : fsA.f3 = f3 := rfl
  have hAm : fsA.mem = m0 := rfl
  obtain ⟨fs1, hB2, hpc1, h1r1, h1r2, h1r10, h1r8, h1r9, h1r3, h1r4, h1r26, h1r27, h1r11, h1r12,
      h1r15, h1f0, h1f123, h1m⟩ :=
    feMul_epilog_load_spec (fs := fsA) (ra := ra) (dst := dst) (clks := c2)
      (execXyzzBlock0_pc feMulEpilogPopSteps 0x03dc fs0 rfl (by decide) rfl)
      rfl hm0 hm1 hspAl hspLo hspHi (by simp [c2, hclks])
  have hJ := xyzzRun_step1 0x03f4 2 (.jal .x0 0xfffffd80#32) cJ fs1 hpc1 feMulEpilog_j_chk
    (fun _ _ _ h => by cases h) trivial
  have hfs2Eq : execXyzzOp cJ (.jal .x0 0xfffffd80#32) 2 fs1 = { fs1 with pc := 0x0174#32 } := by
    change { fs1 with pc := (fs1.pc + 0xfffffd80#32) &&& ~~~1#32 } = _; rw [hpc1]; congr 1
  have hObsPop : blockObs0 0x03dc feMulEpilogPopSteps fs0 =
      [ ns 0x03dc#32, ns 0x03de#32, ns 0x03e0#32, ns 0x03e2#32, ns 0x03e4#32
      , ns 0x03e6#32, ns 0x03e8#32, ns 0x03ea#32, ns 0x03ec#32 ] := rfl
  have hObsJ : fastOpObs 0x03f4#32 (.jal .x0 0xfffffd80#32) fs1 = ns 0x03f4#32 := rfl
  rw [hObsPop] at hB1; rw [hObsJ, hfs2Eq] at hJ
  have hfull : XyzzRun (blockPcs 0x03dc feMulEpilogSteps ++ [0x03f4#32])
      [ ns 0x03dc#32, ns 0x03de#32, ns 0x03e0#32, ns 0x03e2#32, ns 0x03e4#32
      , ns 0x03e6#32, ns 0x03e8#32, ns 0x03ea#32, ns 0x03ec#32
      , ld 0x03ee#32 (sp + 0xfffffff4#32), ld 0x03f0#32 (sp + 0xfffffff4#32 + 4#32)
      , ns 0x03f2#32, ns 0x03f4#32 ] fs0 clks { fs1 with pc := 0x0174#32 } :=
    feMul_run_cast ((hB1.trans hB2).trans hJ) rfl rfl hSplit.symm
  dsimp only [F123Eq] at h1f123; rw [hAf1, hAf2, hAf3] at h1f123; rw [hAm] at h1m
  exact ⟨{ fs1 with pc := 0x0174#32 }, hfull, rfl, h1r1, h1r2, h1r10,
    h1r8.trans (rfl : fsA.getR .x8 = w0), h1r9.trans (rfl : fsA.getR .x9 = w1),
    h1r3.trans (rfl : fsA.getR .x3 = w2), h1r4.trans (rfl : fsA.getR .x4 = w3),
    h1r26.trans (rfl : fsA.getR .x26 = w4), h1r27.trans (rfl : fsA.getR .x27 = w5),
    h1r11.trans (rfl : fsA.getR .x11 = w6), h1r12.trans (rfl : fsA.getR .x12 = w7),
    h1r15.trans (BitVec.zero_add c8), h1f0.trans (rfl : fsA.f0.entries = []), h1f123, h1m⟩

/-! ## 3. Full `fe_mul` (`0x01d8`), `fe_mul_ip` (`0x01d6`), `fe_sqr_ip` (`0x01d4`), `fe_sqr`
(`0x01d0`) -/

private theorem xyzzWordsVal_split4 {ws : List (BitVec 32)} (hlen : ws.length = 8) :
    xyzzWordsVal ws = xyzzWordsVal (ws.take 4) + 2 ^ 128 * xyzzWordsVal (ws.drop 4) ∧
    xyzzWordsVal (ws.take 4) = xyzzWordsVal ws % 2 ^ 128 ∧
    xyzzWordsVal (ws.drop 4) = xyzzWordsVal ws / 2 ^ 128 := by
  have htLen : (ws.take 4).length = 4 := by rw [List.length_take, hlen]; omega
  have hval : xyzzWordsVal ws = xyzzWordsVal (ws.take 4) + 2 ^ 128 * xyzzWordsVal (ws.drop 4) := by
    conv => lhs; rw [← List.take_append_drop 4 ws]
    rw [xyzzWordsVal_append, htLen]
  have htLt : xyzzWordsVal (ws.take 4) < 2 ^ 128 := by
    have := xyzzWordsVal_lt (ws.take 4); rwa [htLen] at this
  exact ⟨hval, by rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htLt],
    by rw [hval, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt htLt,
      Nat.zero_add]⟩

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
  have hspInfo := bv32_sp_sub12 hspAl hspLo hspHi; dsimp only at hspInfo
  have hspFit : sp'.toNat / 4 + 3 ≤ 1024 := by dsimp only [sp']; omega
  have hloSp2 : 0x0edc ≤ (sp' + 8#32).toNat := by
    dsimp only [sp']; rw [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl]; omega
  have hExSp2 := bv32_aligned_extract hspInfo.2.1 (off := 8) (by decide) (by omega)
  rw [show (8 : Nat) / 4 = 2 from rfl] at hExSp2
  have ha16Nat : (aPtr + 16#32).toNat = aPtr.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha16Div : (aPtr + 16#32).toNat / 4 = aPtr.toNat / 4 + 4 := by omega
  have hOut : ∀ (base len : Nat), base + len ≤ 1024 →
      (base + len ≤ sp'.toNat / 4 ∨ sp'.toNat / 4 + 3 ≤ base) →
      ∀ k < len, (BitVec.ofNat 10 (base + k)).toNat < sp'.toNat / 4 ∨
        sp'.toNat / 4 + 3 ≤ (BitVec.ofNat 10 (base + k)).toNat := by
    intro base len hfit hdisj k hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + k < 1024)]; omega
  let cPro := clks.take 14; let cP1 := (clks.drop 14).take 294; let cR1 := (clks.drop 308).take 84
  let cBeq1 := clks[392]'(by omega); let cLb := (clks.drop 393).take 2
  let cJ1 := clks[395]'(by omega); let cP2 := (clks.drop 396).take 294
  let cR2 := (clks.drop 690).take 84; let cBeq2 := clks[774]'(by omega)
  let cEpi := (clks.drop 775).take 13; let cFold := clks.drop 788
  have hSplit : clks = cPro ++ cP1 ++ cR1 ++ [cBeq1] ++ cLb ++ [cJ1] ++
      cP2 ++ cR2 ++ [cBeq2] ++ cEpi ++ cFold := by
    calc clks = cPro ++ clks.drop 14 := (List.take_append_drop 14 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 14 294, xyzz_drop_cut clks 308 84,
          xyzz_drop_split1 clks 392 (by omega), xyzz_drop_cut clks 393 2,
          xyzz_drop_split1 clks 395 (by omega), xyzz_drop_cut clks 396 294,
          xyzz_drop_cut clks 690 84, xyzz_drop_split1 clks 774 (by omega),
          xyzz_drop_cut clks 775 13]
        simp [cP1, cR1, cBeq1, cLb, cJ1, cP2, cR2, cBeq2, cEpi, cFold]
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
    rw [h3r11, h2m, h1m]; exact memWriteWords_get hspFit (k := 2) (by simp)
  have hBeq1 := xyzzRun_step1 0x03d0 4 (.beq .x11 .x0 12#32) cBeq1 fs3 h3pc feMul_beq_chk
    (fun _ _ _ h => by cases h) trivial
  let fs3b := execXyzzOp cBeq1 (.beq .x11 .x0 12#32) 4 fs3
  have h3bEq : fs3b = { fs3 with pc := 0x03d4#32 } := by
    change { fs3 with pc := if (fs3.getR .x11 == 0#32) = true
      then (fs3.pc + 12#32) &&& ~~~1#32 else (fs3.pc + 4#32) &&& ~~~1#32 } = _
    rw [h3pc, h3r11Eq, beq_false_of_ne haNe]; congr 1
  have h3bsp : fs3b.getR .x2 = sp' := by rw [h3bEq]; exact h3sp
  have hLb := xyzzRun_block_anyClks 0x03d4 feMulLoopBackSteps cLb fs3b (by rw [h3bEq])
    (by simp [cLb, feMulLoopBackSteps, hclks]) rfl feMulLoopBack_chk
    ⟨by change 0x0edc ≤ (fs3b.getR .x2 + 8#32).toNat ∧ (fs3b.getR .x2 + 8#32).toNat < 0x1000 ∧
          (fs3b.getR .x2 + 8#32).extractLsb' 0 2 = 0#2
        rw [h3bsp]; exact ⟨hloSp2, hExSp2.1, hExSp2.2.1⟩,
      trivial, trivial⟩
  let fs3c := execXyzzBlock0 feMulLoopBackSteps fs3b
  have hpc3c : fs3c.pc = 0x03d8#32 :=
    execXyzzBlock0_pc feMulLoopBackSteps 0x03d4 fs3b (by rw [h3bEq]) (by decide) rfl
  have hJ1 := xyzzRun_step1 0x03d8 2 (.jal .x0 0xfffffe1c#32) cJ1 fs3c hpc3c feMulLoopBack_j_chk
    (fun _ _ _ h => by cases h) trivial
  let fs4 := execXyzzOp cJ1 (.jal .x0 0xfffffe1c#32) 2 fs3c
  have hfs4Eq : fs4 = { fs3c with pc := 0x01f4#32 } := by
    change { fs3c with pc := (fs3c.pc + 0xfffffe1c#32) &&& ~~~1#32 } = _; rw [hpc3c]; congr 1
  have h4State : fs4.pc = 0x01f4#32 ∧ fs4.getR .x2 = sp' ∧ fs4.getR .x11 = aPtr + 16#32 ∧
      fs4.getR .x12 = bPtr ∧ fs4.getR .x27 = fs3.getR .x27 ∧ fs4.f0.entries = w1Ws ∧
      F123Eq fs4 fs3 ∧ fs4.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32] := by
    rw [hfs4Eq]
    have h3b_fields : fs3c.getR .x2 = sp' ∧ fs3c.getR .x11 = aPtr + 16#32 ∧
        fs3c.getR .x12 = bPtr ∧ fs3c.getR .x27 = fs3.getR .x27 ∧ fs3c.f0.entries = w1Ws ∧
        F123Eq fs3c fs3 ∧ fs3c.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32] := by
      have h3bm : fs3b.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, aPtr] := by
        rw [h3bEq]; exact hm3Eq
      have h3br11 : fs3b.getR .x11 = aPtr := by rw [h3bEq]; exact h3r11Eq
      have h3br12 : fs3b.getR .x12 = bPtr := by rw [h3bEq]; exact h3b.trans h2b
      have h3br27 : fs3b.getR .x27 = fs3.getR .x27 := by rw [h3bEq]; rfl
      have h3bf0 : fs3b.f0.entries = w1Ws := by rw [h3bEq]; exact h3f0
      have h3bf123 : F123Eq fs3b fs3 := by rw [h3bEq]; exact ⟨rfl, rfl, rfl⟩
      rcases fs3b with ⟨pc3b, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, m3b, f0b, f1b, f2b, f3b⟩
      change r2 = sp' at h3bsp; change r11 = aPtr at h3br11; change r12 = bPtr at h3br12
      change r27 = fs3.getR .x27 at h3br27; change m3b = _ at h3bm
      refine ⟨h3bsp, by change r11 + 16#32 = aPtr + 16#32; rw [h3br11], h3br12, h3br27, h3bf0,
        h3bf123, ?_⟩
      funext a
      change (if a == (r2 + 8#32).extractLsb' 2 10 then 0#32 else m3b a) = _
      rw [h3bsp, hExSp2.2.2, h3bm]
      dsimp only [sp', memWriteWords]
      by_cases h2a : a = BitVec.ofNat 10 ((sp + 0xfffffff4#32).toNat / 4 + 2) <;>
        simp only [beq_iff_eq, h2a, ↓reduceIte, Nat.add_assoc]
    exact ⟨rfl, h3b_fields⟩
  -- Algebraic Pass 1 value = feLazyMulPass1 A B
  have haRead1 : fsReadWords fs1 (aPtr.toNat / 4) 4 = aWs.take 4 := by
    rw [show aWs.take 4 = fsReadWords fs (aPtr.toNat / 4) 4 from by
      apply List.ext_getElem (by simp [aWs, fsReadWords_length])
      intro i hi _
      have hi4 : i < 4 := by simp [aWs, fsReadWords_length] at hi; exact hi
      rw [List.getElem_take, fsReadWords_getElem fs _ 8 i (by omega),
        fsReadWords_getElem fs _ 4 i hi4]]
    apply fsReadWords_congr; intro k hk
    rw [h1m,
      memWriteWords_out hspFit (hOut (aPtr.toNat / 4) 4 (by omega) (by dsimp only [sp']; omega) k
                                                                       hk)]
  have hbRead1 : fsReadWords fs1 (bPtr.toNat / 4) 8 = bWs := by
    apply fsReadWords_congr; intro k hk
    rw [h1m,
      memWriteWords_out hspFit (hOut (bPtr.toNat / 4) 8 (by omega) (by dsimp only [sp']; omega) k
                                                                       hk)]
  have haSplit := xyzzWordsVal_split4 (ws := aWs) (fsReadWords_length ..)
  have hbLt : xyzzWordsVal bWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt bWs
    rwa [fsReadWords_length] at this
  have haLt : xyzzWordsVal aWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt aWs
    rwa [fsReadWords_length] at this
  have hPass1Eq : xyzzWordsVal w1Ws + (fs3.getR .x27).toNat * 2 ^ 256 =
      feLazyMulPass1 (xyzzWordsVal aWs) (xyzzWordsVal bWs) := by
    rw [haRead1, hbRead1, show xyzzWordsVal (List.replicate 8 0#32) = 0 by decide,
      Nat.zero_add] at hs1Val
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, hs1Val, haSplit.2.1] at hw1Val
    exact hw1Val
  have hc8_1Le : (fs3.getR .x27).toNat ≤ 1 := by
    have hp1Div := (feLazyMulPass1_le_max (a := xyzzWordsVal aWs) hbLt).2
    have hw1Lt : xyzzWordsVal w1Ws < 2 ^ 256 := by
      have := xyzzWordsVal_lt w1Ws
      rwa [hw1Len] at this
    rw [← hPass1Eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hw1Lt, Nat.zero_add] at hp1Div
    exact hp1Div
  -- Pass 2
  obtain ⟨fs5, s2Ws, hP2, hs2Len, hs2Val, h5pc, h5sp, h5b, h5r27, h5f0, h5f123, h5m⟩ :=
    xyzz_feMul_pass_spec (fs := fs4) (aPtr := aPtr + 16#32) (bPtr := bPtr) (wWs := w1Ws)
      (clks := cP2) h4State.1 h4State.2.2.1 h4State.2.2.2.1 h4State.2.2.2.2.2.1 hw1Len
      (by omega) (by omega) hbAl hbHi (by simp [cP2, hclks])
  obtain ⟨fs6, w2Ws, hR2, hw2Len, hw2Val, hc8_2, h6pc, h6sp, h6r11, _, h6f0, h6f123, h6m⟩ :=
    xyzz_montRed4_spec (fs := fs5) (sp := sp') (t0 := fs5.getR .x5) (t1 := fs5.getR .x6)
      (t2 := fs5.getR .x7) (t3 := fs5.getR .x26) (w8 := fs3.getR .x27) (sWs := s2Ws) (clks := cR2)
      h5pc (h5sp.trans h4State.2.1) rfl rfl rfl rfl (h5r27.trans h4State.2.2.2.2.1) h5f0 hs2Len
      hc8_1Le hspInfo.2.1 hspInfo.2.2.2.1 (by simp [cR2, hclks])
  have hm6Eq : fs6.mem = memWriteWords fs.mem (sp'.toNat / 4) [ra, dst, 0#32] :=
    h6m.trans (h5m.trans h4State.2.2.2.2.2.2.2)
  have h6r11Eq : fs6.getR .x11 = 0#32 := by
    rw [h6r11, h5m, h4State.2.2.2.2.2.2.2]; exact memWriteWords_get hspFit (k := 2) (by simp)
  have hBeq2 := xyzzRun_step1 0x03d0 4 (.beq .x11 .x0 12#32) cBeq2 fs6 h6pc feMul_beq_chk
    (fun _ _ _ h => by cases h) trivial
  let fs6b := execXyzzOp cBeq2 (.beq .x11 .x0 12#32) 4 fs6
  have h6bEq : fs6b = { fs6 with pc := 0x03dc#32 } := by
    change { fs6 with pc := if (fs6.getR .x11 == 0#32) = true
      then (fs6.pc + 12#32) &&& ~~~1#32 else (fs6.pc + 4#32) &&& ~~~1#32 } = _
    rw [h6pc, h6r11Eq]; congr 1
  rcases list_eq_8 hw2Len with ⟨u0, u1, u2, u3, u4, u5, u6, u7, hw2Eq⟩
  have h6bm0 : fs6b.mem (BitVec.ofNat 10 (sp'.toNat / 4)) = ra := by
    rw [h6bEq, hm6Eq]
    have h := memWriteWords_get (m := fs.mem) (wIdx := sp'.toNat / 4)
      (vs := [ra, dst, 0#32]) (k := 0) hspFit (Nat.zero_lt_succ 2)
    rwa [Nat.add_zero] at h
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
  have haRead2 : fsReadWords fs4 ((aPtr + 16#32).toNat / 4) 4 = aWs.drop 4 := by
    rw [ha16Div, show aWs.drop 4 = fsReadWords fs (aPtr.toNat / 4 + 4) 4 from by
      apply List.ext_getElem (by simp [aWs, fsReadWords_length])
      intro i hi _
      have hi4 : i < 4 := by simp [aWs, fsReadWords_length] at hi; exact hi
      rw [List.getElem_drop, fsReadWords_getElem fs _ 8 (4 + i) (by omega),
        fsReadWords_getElem fs _ 4 i hi4, Nat.add_assoc]]
    apply fsReadWords_congr; intro k hk
    rw [h4State.2.2.2.2.2.2.2,
      memWriteWords_out hspFit (hOut (aPtr.toNat / 4 +
        4) 4 (by omega) (by dsimp only [sp']; omega) k hk)]
  have hbRead2 : fsReadWords fs4 (bPtr.toNat / 4) 8 = bWs := by
    apply fsReadWords_congr; intro k hk
    rw [h4State.2.2.2.2.2.2.2,
      memWriteWords_out hspFit (hOut (bPtr.toNat / 4) 8 (by omega) (by dsimp only [sp']; omega) k
                                                                       hk)]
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
    rwa [hS2] at hw2Val
  have hSpec := feLazyMul_spec haLt hbLt
  have hw2Lt : xyzzWordsVal w2Ws < 2 ^ 256 := by have := xyzzWordsVal_lt w2Ws; rwa [hw2Len] at this
  have hmodDiv : xyzzWordsVal w2Ws =
      feLazyMulPass2 (xyzzWordsVal aWs) (xyzzWordsVal bWs) % 2 ^ 256 ∧
      (fs6.getR .x27).toNat = feLazyMulPass2 (xyzzWordsVal aWs) (xyzzWordsVal bWs) / 2 ^ 256 :=
    ⟨by rw [← hPass2Eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw2Lt],
     by rw [← hPass2Eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
       Nat.div_eq_of_lt hw2Lt, Nat.zero_add]⟩
  let outWs := lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 (fs6.getR .x27)
  have houtVal : xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) := by
    have hfold := lazyFoldAddWords_val u0 u1 u2 u3 u4 u5 u6 u7 (fs6.getR .x27)
      (Nat.lt_of_le_of_lt hc8_2 (by decide))
    rw [← hw2Eq, hmodDiv.1, hmodDiv.2] at hfold
    change xyzzWordsVal outWs = feLazyMul (xyzzWordsVal aWs) (xyzzWordsVal bWs) % 2 ^ 256 at hfold
    rw [hfold, Nat.mod_eq_of_lt hSpec.1]
  rw [h7r8, h7r9, h7r3, h7r4, h7r26, h7r27, h7r11, h7r12, h7r15, h7m, h6bEq, hm6Eq] at h8m
  have hLbObs : blockObs0 0x03d4 feMulLoopBackSteps fs3b =
      [ { pc := 0x03d4#32, memClass := .exact true (sp' + 8#32) 4, status := some .stepped }
      , { pc := 0x03d6#32, memClass := .none, status := some .stepped } ] := by
    change [XyzzObsStepClass.mk 0x03d4#32 (.exact true (fs3b.getR .x2 + 8#32) 4) _, _] = _
    rw [h3bsp]; rfl
  have hB1Obs : fastOpObs 0x03d0#32 (.beq .x11 .x0 12#32) fs3 =
      { pc := 0x03d0#32, memClass := .none, status := some .stepped } := rfl
  have hJ1Obs : fastOpObs 0x03d8#32 (.jal .x0 0xfffffe1c#32) fs3c =
      { pc := 0x03d8#32, memClass := .none, status := some .stepped } := rfl
  have hB2Obs : fastOpObs 0x03d0#32 (.beq .x11 .x0 12#32) fs6 =
      { pc := 0x03d0#32, memClass := .none, status := some .stepped } := rfl
  rw [hLbObs, hB1Obs, hJ1Obs, hB2Obs] at hfull
  have hfull' : XyzzRun feMulPcs (feMulObs sp dst aPtr bPtr) fs clks fs8 := by
    simpa only [feMulPcs, feMulObs, blockPcs, feMulLoopBackSteps, List.append_assoc,
      List.cons_append, List.nil_append] using hfull
  refine ⟨fs8, outWs, hfull', rfl, houtVal, by rw [houtVal]; exact hSpec.2, h8pc, h8r1,
    h8sp.trans h7sp, h8dst, (congrArg BioFifo.entries h8f.1).trans h7f0,
    ⟨h8f.2.1.trans (h7f123.1.trans (h6f123.1.trans (h5f123.1.trans
        (h4State.2.2.2.2.2.2.1.1.trans (h3f123.1.trans (h2f123.1.trans h1f123.1)))))),
     h8f.2.2.1.trans (h7f123.2.1.trans (h6f123.2.1.trans (h5f123.2.1.trans
        (h4State.2.2.2.2.2.2.1.2.1.trans (h3f123.2.1.trans (h2f123.2.1.trans h1f123.2.1)))))),
     h8f.2.2.2.trans (h7f123.2.2.trans (h6f123.2.2.trans (h5f123.2.2.trans
        (h4State.2.2.2.2.2.2.1.2.2.trans (h3f123.2.2.trans (h2f123.2.2.trans h1f123.2.2))))))⟩,
    h8m⟩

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
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
    change pc0 = 0x01d6#32 at hpc; change r2 = sp at hsp; change r10 = dst at hdst
    change r12 = bPtr at hb; change r1 = ra at hra; change f0e = [] at hf0
    subst pc0 r2 r10 r12 r1 f0e
    let fs0 : XyzzFastState :=
      ⟨0x01d6#32, ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, dst, r11, bPtr, r13, r14, r15⟩,
        r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
    have h1 := xyzzRun_step1 0x01d6 2 (.add .x11 .x0 .x10) c0 fs0 rfl feMulIp_mv_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.add .x11 .x0 .x10) 2 fs0
    have hdNe : dst ≠ 0#32 := fun h => by subst h; simp at hdLo
    obtain ⟨fs', outWs, hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_spec (fs := fs1) (sp := sp) (dst := dst) (aPtr := dst) (bPtr := bPtr) (ra := ra)
        (clks := cs)
        (by change (0x01d6#32 + 2#32) &&& ~~~1#32 = 0x01d8#32; decide)
        rfl rfl (BitVec.zero_add dst) rfl rfl rfl hspAl hspLo hspHi hdAl hdLo hdHi
        hdAl hdNe hdHi hbAl hbHi hdDisj hbDisj hret (Nat.succ.inj hclks)
    have h1m : fs1.mem = m0 := rfl
    have h1f1 : fs1.f1 = f1 := rfl; have h1f2 : fs1.f2 = f2 := rfl; have h1f3 : fs1.f3 = f3 := rfl
    rw [h1m] at hm'; dsimp only [F123Eq] at hf123'; rw [h1f1, h1f2, h1f3] at hf123'
    exact ⟨fs', outWs, h1.trans hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩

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
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
    change pc0 = 0x01d4#32 at hpc; change r2 = sp at hsp; change r10 = dst at hdst
    change r1 = ra at hra; change f0e = [] at hf0; subst pc0 r2 r10 r1 f0e
    let fs0 : XyzzFastState :=
      ⟨0x01d4#32, ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, r15⟩,
        r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
    have h1 := xyzzRun_step1 0x01d4 2 (.add .x12 .x0 .x10) c0 fs0 rfl feSqrIp_mv_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.add .x12 .x0 .x10) 2 fs0
    obtain ⟨fs', outWs, hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_ip_spec (fs := fs1) (sp := sp) (dst := dst) (bPtr := dst) (ra := ra) (clks := cs)
        (by change (0x01d4#32 + 2#32) &&& ~~~1#32 = 0x01d6#32; decide)
        rfl rfl (BitVec.zero_add dst) rfl rfl hspAl hspLo hspHi hdAl hdLo hdHi hdAl hdHi
        hdDisj hdDisj hret (Nat.succ.inj hclks)
    have h1m : fs1.mem = m0 := rfl
    have h1f1 : fs1.f1 = f1 := rfl; have h1f2 : fs1.f2 = f2 := rfl; have h1f3 : fs1.f3 = f3 := rfl
    rw [h1m] at hm'; dsimp only [F123Eq] at hf123'; rw [h1f1, h1f2, h1f3] at hf123'
    exact ⟨fs', outWs, h1.trans hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩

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
  · rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
    change pc0 = 0x01d0#32 at hpc; change r2 = sp at hsp; change r10 = dst at hdst
    change r11 = aPtr at ha; change r1 = ra at hra; change f0e = [] at hf0
    subst pc0 r2 r10 r11 r1 f0e
    let fs0 : XyzzFastState :=
      ⟨0x01d0#32, ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, dst, aPtr, r12, r13, r14, r15⟩,
        r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
    have h1 := xyzzRun_step1 0x01d0 2 (.add .x12 .x0 .x11) c0 fs0 rfl feSqr_mv_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.add .x12 .x0 .x11) 2 fs0
    have hpc1 : fs1.pc = 0x01d2#32 := by change (0x01d0#32 + 2#32) &&& ~~~1#32 = 0x01d2#32; decide
    have h2 := xyzzRun_step1 0x01d2 2 (.jal .x0 6#32) c1 fs1 hpc1 feSqr_j_chk
      (fun _ _ _ h => by cases h) trivial
    let fs2 := execXyzzOp c1 (.jal .x0 6#32) 2 fs1
    have hpc2 : fs2.pc = 0x01d8#32 := by
      change (fs1.pc + 6#32) &&& ~~~1#32 = 0x01d8#32; rw [hpc1]; decide
    obtain ⟨fs', outWs, hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_spec (fs := fs2) (sp := sp) (dst := dst) (aPtr := aPtr) (bPtr := aPtr) (ra := ra)
        (clks := cs) hpc2 rfl rfl rfl (BitVec.zero_add aPtr) rfl rfl
        hspAl hspLo hspHi hdAl hdLo hdHi haAl haNe haHi haAl haHi haDisj haDisj hret
        (Nat.succ.inj (Nat.succ.inj hclks))
    have h2m : fs2.mem = m0 := rfl
    have h2f1 : fs2.f1 = f1 := rfl; have h2f2 : fs2.f2 = f2 := rfl; have h2f3 : fs2.f3 = f3 := rfl
    rw [h2m] at hm'; dsimp only [F123Eq] at hf123'; rw [h2f1, h2f2, h2f3] at hf123'
    exact ⟨fs', outWs, (h1.trans h2).trans hM, hLen, hVal, hMod, hpc', hr1', hr2', hr10', hf0',
      hf123', hm'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
