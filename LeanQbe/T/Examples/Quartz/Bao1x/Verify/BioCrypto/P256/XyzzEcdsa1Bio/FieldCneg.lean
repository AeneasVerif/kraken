/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldBasic
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.RodataCert

/-!
# Unified Constant-Time `fe_cneg_p`, `cneg_n`, `fe_freeze`, & `csub_n`
(`P256.XyzzEcdsa1Bio.FieldCneg`)

Exact alias-safe `XyzzRun` contracts for the 4 unified modular negation & canonicalization
subroutines of `p256_1core_xyzz_ecdsa` (sharing `const_P` at `0x0a6c` and `const_N` at `0x0a8c`):
1. `fe_cneg_p` (`0x04f4`, `136` steps) & `cneg_n` (`0x0502`, `134` steps): constant-time
   conditional negation `mask ? M - x : x` (zero FIFOs touched!).
2. `fe_freeze` (`0x0538`, `190` steps) & `csub_n` (`0x0544`, `188` steps): constant-time
   canonical reduction `x % M` (`< M`) for any `x < 2^256`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem bv32_cmov_mask (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    a ^^^ ((b ^^^ a) &&& m) = if m = 0#32 then a else b := by
  rcases hm with rfl | rfl
  · simp [BitVec.and_zero, BitVec.xor_zero]
  · simp only [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes,
      show (BitVec.allOnes 32 = 0#32) = false from by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem feSub_exact_of_le {mWs xWs : List (BitVec 32)}
    (hm : mWs.length = 8) (hx : xWs.length = 8) (hle : xyzzWordsVal xWs ≤ xyzzWordsVal mWs) :
    let r := feSubLoopAux mWs xWs 0#32
    r.1.length = 8 ∧ r.2 = 0#32 ∧ xyzzWordsVal r.1 = xyzzWordsVal mWs - xyzzWordsVal xWs := by
  have hspec := feSubLoopAux_spec mWs xWs 0#32 (hm.trans hx.symm) (by decide)
  dsimp only at hspec
  rw [hm] at hspec
  have hrLt : xyzzWordsVal (feSubLoopAux mWs xWs 0#32).1 < 2 ^ 256 := by
    have := xyzzWordsVal_lt (feSubLoopAux mWs xWs 0#32).1; rw [hspec.1] at this; exact this
  have hmLt : xyzzWordsVal mWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt mWs; rw [hm] at this; exact this
  have hbr0 : (feSubLoopAux mWs xWs 0#32).2.toNat = 0 := by
    have h1 := hspec.2.2; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at h1; omega
  have hbrEq : (feSubLoopAux mWs xWs 0#32).2 = 0#32 := BitVec.eq_of_toNat_eq hbr0
  refine ⟨hspec.1, hbrEq, ?_⟩
  have h1 := hspec.2.2; rw [hbr0] at h1
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.zero_mul] at h1; omega

theorem feSub_borrow_iff_lt {xWs mWs : List (BitVec 32)}
    (hx : xWs.length = 8) (hm : mWs.length = 8) :
    let r := feSubLoopAux xWs mWs 0#32
    r.1.length = 8 ∧
    ((xyzzWordsVal mWs ≤ xyzzWordsVal xWs ∧ r.2 = 0#32 ∧
        xyzzWordsVal r.1 = xyzzWordsVal xWs - xyzzWordsVal mWs) ∨
     (xyzzWordsVal xWs < xyzzWordsVal mWs ∧ r.2 = 1#32)) := by
  have hspec := feSubLoopAux_spec xWs mWs 0#32 (hx.trans hm.symm) (by decide)
  dsimp only at hspec; rw [hx] at hspec
  have hrLt : xyzzWordsVal (feSubLoopAux xWs mWs 0#32).1 < 2 ^ 256 := by
    have := xyzzWordsVal_lt (feSubLoopAux xWs mWs 0#32).1; rw [hspec.1] at this; exact this
  have hxLt : xyzzWordsVal xWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt xWs; rw [hx] at this; exact this
  have hmLt : xyzzWordsVal mWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt mWs; rw [hm] at this; exact this
  have h1 := hspec.2.2; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at h1
  refine ⟨hspec.1, ?_⟩
  by_cases hle : xyzzWordsVal mWs ≤ xyzzWordsVal xWs
  · have hb0 : (feSubLoopAux xWs mWs 0#32).2.toNat = 0 := by omega
    exact Or.inl ⟨hle, BitVec.eq_of_toNat_eq hb0, by rw [hb0] at h1; omega⟩
  · have hb1 : (feSubLoopAux xWs mWs 0#32).2.toNat = 1 := by omega
    exact Or.inr ⟨by omega, BitVec.eq_of_toNat_eq hb1⟩

/-! ## 1. Shared Conditional Negation Core (`0x050a..0x0536`, `fe_cneg_p` & `cneg_n`) -/

noncomputable def cnegInitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x15 .x0 .x10), (2, .addi .x8 .x0 0#32), (2, .addi .x6 .x0 8#32) ]

noncomputable def cnegBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x14 .x12 0#32), (2, .lw .x13 .x11 0#32)
  , (2, .addi .x12 .x12 4#32), (2, .addi .x11 .x11 4#32)
  , (4, .sltu .x5 .x14 .x8), (2, .sub .x14 .x14 .x8)
  , (4, .sltu .x8 .x14 .x13), (2, .sub .x14 .x14 .x13), (2, .add .x8 .x8 .x5)
  , (2, .xor_ .x14 .x14 .x13), (2, .and_ .x14 .x14 .x9), (2, .xor_ .x13 .x13 .x14)
  , (2, .sw .x13 .x15 0#32), (2, .addi .x15 .x15 4#32), (2, .addi .x6 .x6 0xffffffff#32) ]

noncomputable def feCnegPHeadSteps : List (Nat × XyzzFastOp) :=
  [ (4, .sub .x9 .x0 .x12), (4, .lui .x12 1#32), (4, .addi .x12 .x12 0xfffffa6c#32) ]

noncomputable def cnegNHeadSteps : List (Nat × XyzzFastOp) :=
  [ (4, .lui .x12 1#32), (4, .addi .x12 .x12 0xfffffa8c#32) ]

private theorem cnegInit_chk : checkXyzzBlock 0x050a cnegInitSteps = true := by decide +kernel
private theorem cnegBody_chk : checkXyzzBlock 0x0510 cnegBodySteps = true := by decide +kernel
private theorem cneg_bne_chk :
    checkXyzzStep 0x0532 4 (.bne .x6 .x0 0xffffffde#32) = true := by decide +kernel
private theorem cneg_ret_chk :
    checkXyzzStep 0x0536 2 (.jalr .x0 .x1 0#32) = true := by decide +kernel
private theorem feCnegPHead_chk : checkXyzzBlock 0x04f4 feCnegPHeadSteps = true := by decide +kernel
private theorem feCnegP_j_chk :
    checkXyzzStep 0x0500 2 (.jal .x0 10#32) = true := by decide +kernel
private theorem cnegNHead_chk : checkXyzzBlock 0x0502 cnegNHeadSteps = true := by decide +kernel

noncomputable def cnegCorePcs : List (BitVec 32) :=
  blockPcs 0x050a cnegInitSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x0510 cnegBodySteps ++ [0x0532#32]) ++ [0x0536#32]

noncomputable def cnegIterObs (dst src modAddr : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x0510#32
      memClass := classifyXyzzMemAccess (some (false, modAddr + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , { pc := 0x0512#32
      memClass := classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x0514#32, ns 0x0516#32, ns 0x0518#32, ns 0x051c#32, ns 0x051e#32
  , ns 0x0522#32, ns 0x0524#32, ns 0x0526#32, ns 0x0528#32, ns 0x052a#32
  , { pc := 0x052c#32
      memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
      status := some .stepped }
  , ns 0x052e#32, ns 0x0530#32, ns 0x0532#32 ]

noncomputable def cnegCoreObs (dst src modAddr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x050a#32, ns 0x050c#32, ns 0x050e#32] ++
  (List.range 8).flatMap (cnegIterObs dst src modAddr) ++ [ns 0x0536#32]

noncomputable def feCnegPPcs : List (BitVec 32) :=
  blockPcs 0x04f4 feCnegPHeadSteps ++ [0x0500#32] ++ cnegCorePcs

noncomputable def feCnegPObs (dst src : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x04f4#32, ns 0x04f8#32, ns 0x04fc#32, ns 0x0500#32] ++ cnegCoreObs dst src 0x0a6c#32

noncomputable def cnegNPcs : List (BitVec 32) :=
  blockPcs 0x0502 cnegNHeadSteps ++ cnegCorePcs

noncomputable def cnegNObs (dst src : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x0502#32, ns 0x0506#32] ++ cnegCoreObs dst src 0x0a8c#32

private theorem cneg_loop_step {fs : XyzzFastState} {dst src modAddr mask bin : BitVec 32}
    {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0510#32)
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 (8 - i)) (hx8 : fs.getR .x8 = bin)
    (hx9 : fs.getR .x9 = mask)
    (hx11 : fs.getR .x11 = src + BitVec.ofNat 32 (4 * i))
    (hx12 : fs.getR .x12 = modAddr + BitVec.ofNat 32 (4 * i))
    (hx15 : fs.getR .x15 = dst + BitVec.ofNat 32 (4 * i))
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) (hi : i < 8)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (hmAl : modAddr.toNat % 4 = 0) (hmHi : modAddr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 16) :
    let mw := fs.mem (BitVec.ofNat 10 (modAddr.toNat / 4 + i))
    let sw := fs.mem (BitVec.ofNat 10 (src.toNat / 4 + i))
    let br1 : BitVec 32 := if mw < bin then 1#32 else 0#32
    let d1 := mw - bin
    let br2 : BitVec 32 := if d1 < sw then 1#32 else 0#32
    let d := d1 - sw
    let outW := if mask = 0#32 then sw else d
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x0510 cnegBodySteps ++ [0x0532#32]) (cnegIterObs dst src modAddr i)
        fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0536#32 else 0x0510#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x9 = mask ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.getR .x6 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x8 = br2 + br1 ∧
      fs'.getR .x11 = src + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x12 = modAddr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x15 = dst + BitVec.ofNat 32 (4 * (i + 1)) ∧
      FifosEq fs' fs ∧
      fs'.mem = (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i) then outW else fs.mem a) := by
  let c15 := clks.take 15; let cb := clks[15]'(by omega)
  have hsp : clks = c15 ++ [cb] := by
    have h := (List.take_append_drop 15 clks).symm
    rwa [xyzz_drop_split1 clks 15 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
  have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
  have hmEx := bv32_aligned_extract hmAl (off := 4 * i) (by omega) (by omega)
  have hloD : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx6 hx8 hx9 hx11 hx12 hx15
  dsimp only at hpc; subst pc0 r6 r8 r9 r11 r12 r15
  let fs0 : XyzzFastState :=
    ⟨0x0510#32, ⟨r1, r2, r3, r4, r5, BitVec.ofNat 32 (8 - i), r7, bin, mask, r10,
      src + BitVec.ofNat 32 (4 * i), modAddr + BitVec.ofNat 32 (4 * i), r13, r14,
      dst + BitVec.ofNat 32 (4 * i)⟩, r26, r27, m0, f0, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x0510 cnegBodySteps c15 fs0 rfl
    (by simp [c15, cnegBodySteps, hclks]) rfl cnegBody_chk (by
      simp only [fs0, blockReady0, blockReady, cnegBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero]
      exact ⟨⟨hmEx.1, hmEx.2.1⟩, ⟨hsEx.1, hsEx.2.1⟩, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, ⟨hloD, hdEx.1, hdEx.2.1⟩, trivial, trivial,
        trivial⟩)
  have hpc15 : (execXyzzBlock0 cnegBodySteps fs0).pc = 0x0532#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, cnegBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set]
    decide
  have hbne := xyzzRun_step1 0x0532 4 (.bne .x6 .x0 0xffffffde#32) cb
    (execXyzzBlock0 cnegBodySteps fs0) hpc15 cneg_bne_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hblk.trans hbne
  rw [← hsp] at hstep
  have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
      then (0x0532#32 + 0xffffffde#32) &&& ~~~1#32 else (0x0532#32 + 4#32) &&& ~~~1#32) =
      if i + 1 = 8 then 0x0536#32 else 0x0510#32 := by
    rw [show (0x0532#32 + 0xffffffde#32) &&& ~~~1#32 = 0x0510#32 by decide,
      show (0x0532#32 + 4#32) &&& ~~~1#32 = 0x0536#32 by decide]
    by_cases hlast : i + 1 = 8
    · simp [hlast]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]
  have hobs : blockObs0 0x0510 cnegBodySteps fs0 ++
      [fastOpObs 0x0532#32 (.bne .x6 .x0 0xffffffde#32) (execXyzzBlock0 cnegBodySteps fs0)] =
      cnegIterObs dst src modAddr i := by
    simp only [fs0, cnegIterObs, blockObs0, blockObs, cnegBodySteps, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      BitVec.add_zero, List.cons_append, List.nil_append]
  rw [hobs] at hstep
  let mw := m0 (BitVec.ofNat 10 (modAddr.toNat / 4 + i))
  let sw := m0 (BitVec.ofNat 10 (src.toNat / 4 + i))
  let d := mw - bin - sw
  have hcmov := bv32_cmov_mask sw d mask hmask
  have hpres :
      let fs1 := execXyzzOp cb (.bne .x6 .x0 0xffffffde#32) 4 (execXyzzBlock0 cnegBodySteps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧ fs1.getR .x9 = mask ∧
      fs1.getR .x26 = r26 ∧ fs1.getR .x27 = r27 ∧
      fs1.getR .x6 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs1.getR .x8 = (if mw - bin < sw then 1#32 else 0#32) + (if mw < bin then 1#32 else 0#32) ∧
      fs1.getR .x11 = src + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x12 = modAddr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x15 = dst + BitVec.ofNat 32 (4 * (i + 1)) ∧ FifosEq fs1 fs0 := by
    simp only [fs0, mw, sw, execXyzzBlock0, execXyzzBlock, cnegBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero,
      hmEx.2.2, hsEx.2.2, h4i, hsub, bv32_sub1_ofNat, bv32_add4_ofNat, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
    hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  · dsimp only [execXyzzOp]; rw [hpc15]
    simp only [fs0, execXyzzBlock0, execXyzzBlock, cnegBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsub, bv32_sub1_ofNat, hbnePc]
  · funext a
    simp only [fs0, execXyzzBlock0, execXyzzBlock, cnegBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero,
      hmEx.2.2, hsEx.2.2, hdEx.2.2, h4i]
    rw [show sw ^^^ ((d ^^^ sw) &&& mask) = if mask = 0#32 then sw else d from hcmov]

private theorem xyzz_cneg_core_spec {fs : XyzzFastState} {dst src modAddr mask ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x050a#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hmod : fs.getR .x12 = modAddr)
    (hmk : fs.getR .x9 = mask) (hra : fs.getR .x1 = ra)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (hmAl : modAddr.toNat % 4 = 0) (hmHi : modAddr.toNat + 32 ≤ 0x0edc)
    (halias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 132) :
    let mWs := fsReadWords fs (modAddr.toNat / 4) 8
    let sWs := fsReadWords fs (src.toNat / 4) 8
    let outWs := if mask = 0#32 then sWs else (feSubLoopAux mWs sWs 0#32).1
    ∃ fs' : XyzzFastState,
      XyzzRun cnegCorePcs (cnegCoreObs dst src modAddr) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = dst ∧ fs'.getR .x9 = mask ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro mWs sWs outWs
  let cInit := clks.take 3; let cLp := (clks.drop 3).take 128; let cRet := clks[131]'(by omega)
  have hSplit : clks = cInit ++ cLp ++ [cRet] := by
    calc clks
        = cInit ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = cInit ++ cLp ++ clks.drop 131 := by
          rw [xyzz_drop_cut clks 3 128]; simp only [List.append_assoc]; rfl
      _ = _ := by
          rw [xyzz_drop_split1 clks 131 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hInit := xyzzRun_block_anyClks 0x050a cnegInitSteps cInit fs hpc
    (by simp [cInit, cnegInitSteps, hclks]) rfl cnegInit_chk
    (by simp [blockReady0, blockReady, cnegInitSteps, fastOpReady])
  let fs1 := execXyzzBlock0 cnegInitSteps fs
  have hfs1 : fs1.pc = 0x0510#32 ∧ fs1.getR .x6 = 8#32 ∧ fs1.getR .x8 = 0#32 ∧
      fs1.getR .x9 = mask ∧ fs1.getR .x11 = src + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x12 = modAddr + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x15 = dst + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x1 = ra ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = dst ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc hmod hmk hra
    dsimp only at hpc; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, cnegInitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hsrc, hmod, hmk, hra, FifosEq, BitVec.zero_add]
    exact ⟨by decide, trivial, trivial, trivial, (BitVec.add_zero src).symm,
      (BitVec.add_zero modAddr).symm, (BitVec.add_zero dst).symm, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  have hLpLen : cLp.length = 8 * 16 := by simp [cLp, hclks]
  have hLpInd : ∀ k ≤ 8,
      let r := feSubLoopAux (mWs.take k) (sWs.take k) 0#32
      let wPref := if mask = 0#32 then sWs.take k else r.1
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x0510 cnegBodySteps ++ [0x0532#32])
          ((List.range k).flatMap (cnegIterObs dst src modAddr))
          fs1 ((List.range k).flatMap fun i => (cLp.drop (i * 16)).take 16) fsK ∧
        fsK.pc = (if k = 8 then 0x0536#32 else 0x0510#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = fs.getR .x2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x9 = mask ∧ fsK.getR .x26 = fs.getR .x26 ∧ fsK.getR .x27 = fs.getR .x27 ∧
        fsK.getR .x6 = BitVec.ofNat 32 (8 - k) ∧ fsK.getR .x8 = r.2 ∧
        fsK.getR .x11 = src + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x12 = modAddr + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x15 = dst + BitVec.ofNat 32 (4 * k) ∧
        FifosEq fsK fs ∧ fsK.mem = memWriteWords fs.mem (dst.toNat / 4) wPref := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1, hfs1.1, hfs1.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.2.2.1, hfs1.2.1, hfs1.2.2.1, hfs1.2.2.2.2.1, hfs1.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by split <;> exact hfs1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr1, hMr2, hMr10, hMr9, hMr26, hMr27, hMr6, hMr8, hMr11, hMr12,
        hMr15, hMf, hMm⟩ := ih (by omega)
      have hmLen : (mWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hsLen : (sWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hrLen : (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).1.length = m := by
        have := (feSubLoopAux_spec (mWs.take m) (sWs.take m) 0#32 (by omega) (by decide)).1; omega
      have hwLen : (if mask = 0#32 then sWs.take m else
          (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).1).length = m := by
        split <;> assumption
      obtain ⟨fsN, hstepN, hNpc, hNr1, hNr2, hNr10, hNr9, hNr26, hNr27, hNr6, hNr8, hNr11, hNr12,
        hNr15, hNf, hNm⟩ :=
        cneg_loop_step (i := m) (clks := (cLp.drop (m * 16)).take 16)
          (by simpa [show m ≠ 8 by omega] using hMpc) hMr6 hMr8 hMr9 hMr11 hMr12 hMr15
          hmask (by omega) hdAl hdLo hdHi hsAl hsHi hmAl (by omega) (chunk_length hLpLen (by omega))
      have hmAt : fsM.mem (BitVec.ofNat 10 (modAddr.toNat / 4 + m)) =
          mWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm, memWriteWords_out (by omega) (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : modAddr.toNat / 4 + m < 1024)]
          omega)]
        exact (fsReadWords_getElem fs (modAddr.toNat / 4) 8 m (by omega)).symm
      have hsAt : fsM.mem (BitVec.ofNat 10 (src.toNat / 4 + m)) =
          sWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm, memWriteWords_out (by omega) (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src.toNat / 4 + m < 1024)]
          rcases halias with rfl | h | h <;> omega)]
        exact (fsReadWords_getElem fs (src.toNat / 4) 8 m (by omega)).symm
      have happ := feSubLoopAux_append (mWs.take m) (sWs.take m)
        (mWs[m]'(by rw [fsReadWords_length]; omega)) (sWs[m]'(by rw [fsReadWords_length]; omega))
        0#32 (by omega)
      dsimp only at happ
      rw [hmAt, hsAt] at hNr8 hNm
      refine ⟨fsN, ?_, hNpc, hNr1.trans hMr1, hNr2.trans hMr2, hNr10.trans hMr10, hNr9,
        hNr26.trans hMr26, hNr27.trans hMr27, hNr6, ?_, hNr11, hNr12, hNr15,
        ⟨hNf.1.trans hMf.1, hNf.2.1.trans hMf.2.1, hNf.2.2.1.trans hMf.2.2.1,
         hNf.2.2.2.trans hMf.2.2.2⟩, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
          List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
        exact hrunM.trans hstepN
      · rw [List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
          List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ]
        exact hNr8
      · rw [List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
          List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ]
        rw [hNm, hMm]
        let dM := mWs[m]'(by rw [fsReadWords_length]; omega) -
          (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).2 -
            sWs[m]'(by rw [fsReadWords_length]; omega)
        have hsnoc : (if mask = 0#32 then sWs.take m ++ [sWs[m]'(by rw [fsReadWords_length]; omega)]
            else (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).1 ++ [dM]) =
            (if mask = 0#32 then sWs.take m else (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).1) ++
            [if mask = 0#32 then sWs[m]'(by rw [fsReadWords_length]; omega) else dM] := by
          split <;> rfl
        rw [hsnoc, ← memWriteWords_append, hwLen, memWriteWords_single]
  obtain ⟨fs8, hLpRun, h8pc, h8r1, h8r2, h8r10, h8r9, h8r26, h8r27, _, _, _, _, _, h8f, h8m⟩ :=
    hLpInd 8 (Nat.le_refl 8)
  rw [flatMap_chunks_eq 8 16 cLp hLpLen] at hLpRun
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (modAddr.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (src.toNat / 4) 8))] at h8m
  have hRet := xyzzRun_ret_eq (clk := cRet) (by simpa using h8pc) h8r1 hret.1 hret.2.1 hret.2.2
    cneg_ret_chk
  have hfull := (hInit.trans hLpRun).trans hRet
  rw [← hSplit] at hfull
  refine ⟨{ fs8 with pc := ra }, ?_, rfl, h8r1, h8r2, h8r10, h8r9, h8r26, h8r27, h8f, h8m⟩
  simpa [cnegCorePcs, cnegCoreObs, blockPcs, blockObs0, blockObs, cnegInitSteps,
    fastOpObs] using hfull

theorem bv32_and_not1_even {x : BitVec 32} (h : x.toNat % 2 = 0) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    simp only [BitVec.getLsbD, Nat.testBit_zero, h]
    rfl
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 1 < 2 ^ (k + 1) := by have := Nat.le_self_pow (Nat.succ_ne_zero k) 2; omega
      rw [Nat.div_eq_of_lt this]; rfl
    simp [h1]

private theorem feCnegP_head_step {fs : XyzzFastState} {dst src neg ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x04f4#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hneg : fs.getR .x12 = neg)
    (hra : fs.getR .x1 = ra) (hclks : clks.length = 4) :
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    ∃ fs2 : XyzzFastState,
      XyzzRun (blockPcs 0x04f4 feCnegPHeadSteps ++ [0x0500#32])
        [ns 0x04f4#32, ns 0x04f8#32, ns 0x04fc#32, ns 0x0500#32] fs clks fs2 ∧
      fs2.pc = 0x050a#32 ∧ fs2.getR .x10 = dst ∧ fs2.getR .x11 = src ∧
      fs2.getR .x12 = 0x0a6c#32 ∧ fs2.getR .x9 = 0#32 - neg ∧ fs2.getR .x1 = ra ∧
      fs2.getR .x2 = fs.getR .x2 ∧ fs2.getR .x26 = fs.getR .x26 ∧ fs2.getR .x27 = fs.getR .x27 ∧
      FifosEq fs2 fs ∧ fs2.mem = fs.mem := by
  let cH := clks.take 3; let cJ := clks[3]'(by omega)
  have hsp : clks = cH ++ [cJ] := by
    have h := (List.take_append_drop 3 clks).symm
    rwa [xyzz_drop_split1 clks 3 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hH := xyzzRun_block_anyClks 0x04f4 feCnegPHeadSteps cH fs hpc
    (by simp [cH, feCnegPHeadSteps, hclks]) rfl feCnegPHead_chk
    (by simp [blockReady0, blockReady, feCnegPHeadSteps, fastOpReady])
  obtain ⟨fs1, hfs1Eq⟩ : ∃ s, execXyzzBlock0 feCnegPHeadSteps fs = s := ⟨_, rfl⟩
  rw [hfs1Eq] at hH
  have hpc1 : fs1.pc = 0x0500#32 := by
    rw [← hfs1Eq]
    simp only [execXyzzBlock0, execXyzzBlock, feCnegPHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, hpc]
    decide +kernel
  have hJ := xyzzRun_step1 0x0500 2 (.jal .x0 10#32) cJ fs1 hpc1 feCnegP_j_chk
    (fun _ _ _ h => by cases h) trivial
  obtain ⟨fs2, hfs2Eq⟩ : ∃ s, execXyzzOp cJ (.jal .x0 10#32) 2 fs1 = s := ⟨_, rfl⟩
  rw [hfs2Eq] at hJ
  have hrun := hH.trans hJ
  rw [← hsp] at hrun
  refine ⟨fs2, ?_, ?_⟩
  · have hobs : blockObs0 0x04f4 feCnegPHeadSteps fs ++
        [fastOpObs 0x0500#32 (.jal .x0 10#32) fs1] =
        [ { pc := 0x04f4#32, memClass := .none, status := some .stepped }
        , { pc := 0x04f8#32, memClass := .none, status := some .stepped }
        , { pc := 0x04fc#32, memClass := .none, status := some .stepped }
        , { pc := 0x0500#32, memClass := .none, status := some .stepped } ] := by
      simp only [blockObs0, blockObs, feCnegPHeadSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.cons_append, List.nil_append]
    rw [← hobs]
    exact hrun
  · have hfs2_eq : fs2 = { fs1 with pc := 0x050a#32 } := by
      rw [← hfs2Eq]
      simp only [execXyzzOp, XyzzFastState.setR, hpc1,
        show (0x0500#32 + 10#32) &&& ~~~1#32 = 0x050a#32 by decide +kernel]
    rw [hfs2_eq, ← hfs1Eq]
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc hneg hra
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feCnegPHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hsrc, hneg, hra, FifosEq]
    exact ⟨trivial, trivial, trivial, by decide +kernel, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩

/-- **Exact `fe_cneg_p` (`0x04f4`, `136` steps) Contract:** `neg ? (p256 - x) : x` (zero FIFOs). -/
theorem xyzz_fe_cneg_p_spec {fs : XyzzFastState} {dst src neg ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x04f4#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hneg : fs.getR .x12 = neg)
    (hra : fs.getR .x1 = ra) (hneg01 : neg = 0#32 ∨ neg = 1#32)
    (hconstP : fsReadWords fs 667 8 = roConstPWords)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (halias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hle : xyzzWordsVal (fsReadWords fs (src.toNat / 4) 8) ≤ p256)
    (hret : ValidRetPc ra) (hclks : clks.length = 136) :
    let sWs := fsReadWords fs (src.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feCnegPPcs (feCnegPObs dst src) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = (if neg = 0#32 then xyzzWordsVal sWs else p256 - xyzzWordsVal sWs) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = dst ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro sWs
  let cH := clks.take 4; let cCore := clks.drop 4
  have hSplit : clks = cH ++ cCore := (List.take_append_drop 4 clks).symm
  obtain ⟨fs2, hH, hfs2⟩ :=
    feCnegP_head_step (clks := cH) hpc hdst hsrc hneg hra (by simp [cH, hclks])
  let mask := 0#32 - neg
  have hmask01 : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    rcases hneg01 with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  obtain ⟨fs', hCore, hpc', hr1', hr2', hr10', _, hr26', hr27', hf', hm'⟩ :=
    xyzz_cneg_core_spec (fs := fs2) (clks := cCore) hfs2.1 hfs2.2.1 hfs2.2.2.1 hfs2.2.2.2.1
      hfs2.2.2.2.2.1 hfs2.2.2.2.2.2.1 hmask01 hdAl hdLo hdHi hsAl hsHi (by decide) (by decide)
      halias hret (by simp [cCore, hclks])
  have hfull := hH.trans hCore
  rw [← hSplit] at hfull
  have hmEq : fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8 = roConstPWords := by
    change fsReadWords fs2 667 8 = roConstPWords
    rw [show fsReadWords fs2 667 8 = fsReadWords fs 667 8 from
      fsReadWords_congr fun k _ => congrFun hfs2.2.2.2.2.2.2.2.2.2.2 _]
    exact hconstP
  have hsEq : fsReadWords fs2 (src.toNat / 4) 8 = sWs :=
    fsReadWords_congr fun k _ => congrFun hfs2.2.2.2.2.2.2.2.2.2.2 _
  rw [hmEq, hsEq, hfs2.2.2.2.2.2.2.2.2.2.2] at hm'
  have hsub := feSub_exact_of_le roConst_lengths.1 (fsReadWords_length ..)
    (by rw [roConst_values_cert.1]; exact hle)
  rw [roConst_values_cert.1] at hsub
  refine ⟨fs', if mask = 0#32 then sWs else (feSubLoopAux roConstPWords sWs 0#32).1, hfull,
    by split <;> first | exact fsReadWords_length .. | exact hsub.1, ?_, hpc', hr1',
    hr2'.trans hfs2.2.2.2.2.2.2.1, hr10', hr26'.trans hfs2.2.2.2.2.2.2.2.1,
    hr27'.trans hfs2.2.2.2.2.2.2.2.2.1,
    ⟨hf'.1.trans hfs2.2.2.2.2.2.2.2.2.2.1.1, hf'.2.1.trans hfs2.2.2.2.2.2.2.2.2.2.1.2.1,
     hf'.2.2.1.trans hfs2.2.2.2.2.2.2.2.2.2.1.2.2.1,
       hf'.2.2.2.trans hfs2.2.2.2.2.2.2.2.2.2.1.2.2.2⟩,
    hm'⟩
  rcases hneg01 with rfl | rfl
  · have h0 : mask = 0#32 := by decide
    simp only [h0, ↓reduceIte]
  · have hm : mask ≠ 0#32 := by decide
    have h1 : (1#32 : BitVec 32) ≠ 0#32 := by decide
    simp only [hm, h1, ↓reduceIte]
    exact hsub.2.2

/-- **Exact `cneg_n` (`0x0502`, `134` steps) Contract:** `mask ? (n256 - x) : x` (zero FIFOs). -/
theorem xyzz_cneg_n_spec {fs : XyzzFastState} {dst src mask ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0502#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hmk : fs.getR .x9 = mask)
    (hra : fs.getR .x1 = ra) (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hconstN : fsReadWords fs 675 8 = roConstNWords)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (halias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hle : xyzzWordsVal (fsReadWords fs (src.toNat / 4) 8) ≤ n256)
    (hret : ValidRetPc ra) (hclks : clks.length = 134) :
    let sWs := fsReadWords fs (src.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun cnegNPcs (cnegNObs dst src) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = (if mask = 0#32 then xyzzWordsVal sWs else n256 - xyzzWordsVal sWs) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = dst ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro sWs
  let cH := clks.take 2; let cCore := clks.drop 2
  have hSplit : clks = cH ++ cCore := (List.take_append_drop 2 clks).symm
  have hH := xyzzRun_block_anyClks 0x0502 cnegNHeadSteps cH fs hpc
    (by simp [cH, cnegNHeadSteps, hclks]) rfl cnegNHead_chk
    (by simp [blockReady0, blockReady, cnegNHeadSteps, fastOpReady])
  let fs1 := execXyzzBlock0 cnegNHeadSteps fs
  have hfs1 : fs1.pc = 0x050a#32 ∧ fs1.getR .x10 = dst ∧ fs1.getR .x11 = src ∧
      fs1.getR .x12 = 0x0a8c#32 ∧ fs1.getR .x9 = mask ∧ fs1.getR .x1 = ra ∧
      fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc hmk hra
    dsimp only at hpc; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, cnegNHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hsrc, hmk, hra, FifosEq]
    exact ⟨by decide, trivial, trivial, by decide, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  obtain ⟨fs', hCore, hpc', hr1', hr2', hr10', _, hr26', hr27', hf', hm'⟩ :=
    xyzz_cneg_core_spec (fs := fs1) (clks := cCore) hfs1.1 hfs1.2.1 hfs1.2.2.1 hfs1.2.2.2.1
      hfs1.2.2.2.2.1 hfs1.2.2.2.2.2.1 hmask hdAl hdLo hdHi hsAl hsHi (by decide) (by decide)
      halias hret (by simp [cCore, hclks])
  have hfull := hH.trans hCore; rw [← hSplit] at hfull
  have hmEq : fsReadWords fs1 ((0x0a8c#32).toNat / 4) 8 = roConstNWords := by
    change fsReadWords fs1 675 8 = roConstNWords
    rw [show fsReadWords fs1 675 8 = fsReadWords fs 675 8 from
      fsReadWords_congr fun k _ => congrFun hfs1.2.2.2.2.2.2.2.2.2.2 _]; exact hconstN
  have hsEq : fsReadWords fs1 (src.toNat / 4) 8 = sWs :=
    fsReadWords_congr fun k _ => congrFun hfs1.2.2.2.2.2.2.2.2.2.2 _
  rw [hmEq, hsEq, hfs1.2.2.2.2.2.2.2.2.2.2] at hm'
  have hsub := feSub_exact_of_le roConst_lengths.2.1 (fsReadWords_length ..)
    (by rw [roConst_values_cert.2.1]; exact hle)
  rw [roConst_values_cert.2.1] at hsub
  refine ⟨fs', if mask = 0#32 then sWs else (feSubLoopAux roConstNWords sWs 0#32).1, ?_,
    by split <;> first | exact fsReadWords_length .. | exact hsub.1, ?_, hpc', hr1',
    hr2'.trans hfs1.2.2.2.2.2.2.1, hr10', hr26'.trans hfs1.2.2.2.2.2.2.2.1,
    hr27'.trans hfs1.2.2.2.2.2.2.2.2.1,
    ⟨hf'.1.trans hfs1.2.2.2.2.2.2.2.2.2.1.1, hf'.2.1.trans hfs1.2.2.2.2.2.2.2.2.2.1.2.1,
     hf'.2.2.1.trans hfs1.2.2.2.2.2.2.2.2.2.1.2.2.1,
       hf'.2.2.2.trans hfs1.2.2.2.2.2.2.2.2.2.1.2.2.2⟩,
    hm'⟩
  · simpa [cnegNPcs, cnegNObs, blockPcs, blockObs0, blockObs, cnegNHeadSteps, fastOpObs] using hfull
  · by_cases hm : mask = 0#32
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact hsub.2.2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
