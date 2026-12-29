/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldCneg

/-!
# Unified Constant-Time `fe_freeze` & `csub_n` (`P256.XyzzEcdsa1Bio.FieldFreeze`)

Exact alias-safe `XyzzRun` contracts for `fe_freeze` (`0x0538`, `190` steps) and `csub_n`
(`0x0544`, `188` steps) computing canonical `x % p256` (`< p256`) and `x % n256` (`< n256`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 2. Shared Canonical Reduction Core (`0x054c..0x0592`, `fe_freeze` & `csub_n`) -/

noncomputable def csubInitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x5 .x0 .x14), (2, .add .x15 .x0 .x11), (2, .addi .x8 .x0 0#32)
  , (2, .addi .x9 .x0 8#32) ]

noncomputable def csubL1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x15 0#32), (2, .lw .x14 .x12 0#32)
  , (4, .sltu .x3 .x13 .x8), (2, .sub .x13 .x13 .x8)
  , (4, .sltu .x8 .x13 .x14), (2, .sub .x13 .x13 .x14)
  , (2, .fifoPush 0 .x13), (2, .add .x8 .x8 .x3)
  , (2, .addi .x15 .x15 4#32), (2, .addi .x12 .x12 4#32), (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def csubMidSteps : List (Nat × XyzzFastOp) :=
  [ (4, .sub .x8 .x5 .x8), (2, .srai .x8 .x8 31), (4, .xori .x8 .x8 0xffffffff#32)
  , (2, .add .x15 .x0 .x10), (2, .addi .x9 .x0 8#32) ]

noncomputable def csubL2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x11 0#32), (2, .fifoPop .x14 0)
  , (2, .xor_ .x14 .x14 .x13), (2, .and_ .x14 .x14 .x8), (2, .xor_ .x13 .x13 .x14)
  , (2, .sw .x13 .x15 0#32), (2, .addi .x11 .x11 4#32), (2, .addi .x15 .x15 4#32)
  , (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def feFreezeHeadSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x14 .x0 0#32), (4, .lui .x12 1#32), (4, .addi .x12 .x12 0xfffffa6c#32) ]

noncomputable def csubNHeadSteps : List (Nat × XyzzFastOp) :=
  [ (4, .lui .x12 1#32), (4, .addi .x12 .x12 0xfffffa8c#32) ]

private theorem csubInit_chk : checkXyzzBlock 0x054c csubInitSteps = true := by decide +kernel
private theorem csubL1_chk : checkXyzzBlock 0x0554 csubL1Steps = true := by decide +kernel
private theorem csubL1_bne_chk :
    checkXyzzStep 0x056e 2 (.bne .x9 .x0 0xffffffe6#32) = true := by decide +kernel
private theorem csubMid_chk : checkXyzzBlock 0x0570 csubMidSteps = true := by decide +kernel
private theorem csubL2_chk : checkXyzzBlock 0x057e csubL2Steps = true := by decide +kernel
private theorem csubL2_bne_chk :
    checkXyzzStep 0x0590 2 (.bne .x9 .x0 0xffffffee#32) = true := by decide +kernel
private theorem csub_ret_chk :
    checkXyzzStep 0x0592 2 (.jalr .x0 .x1 0#32) = true := by decide +kernel
private theorem feFreezeHead_chk : checkXyzzBlock 0x0538 feFreezeHeadSteps = true := by
  decide +kernel
private theorem feFreeze_j_chk :
    checkXyzzStep 0x0542 2 (.jal .x0 10#32) = true := by decide +kernel
private theorem csubNHead_chk : checkXyzzBlock 0x0544 csubNHeadSteps = true := by decide +kernel

noncomputable def csubCorePcs : List (BitVec 32) :=
  blockPcs 0x054c csubInitSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x0554 csubL1Steps ++ [0x056e#32]) ++
  blockPcs 0x0570 csubMidSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x057e csubL2Steps ++ [0x0590#32]) ++ [0x0592#32]

noncomputable def csubL1IterObs (src modAddr : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x0554#32
      memClass := classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , { pc := 0x0556#32
      memClass := classifyXyzzMemAccess (some (false, modAddr + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x0558#32, ns 0x055c#32, ns 0x055e#32, ns 0x0562#32, ns 0x0564#32
  , ns 0x0566#32, ns 0x0568#32, ns 0x056a#32, ns 0x056c#32, ns 0x056e#32 ]

noncomputable def csubL2IterObs (dst src : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x057e#32
      memClass := classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x0580#32, ns 0x0582#32, ns 0x0584#32, ns 0x0586#32
  , { pc := 0x0588#32
      memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
      status := some .stepped }
  , ns 0x058a#32, ns 0x058c#32, ns 0x058e#32, ns 0x0590#32 ]

noncomputable def csubCoreObs (dst src modAddr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x054c#32, ns 0x054e#32, ns 0x0550#32, ns 0x0552#32] ++
  (List.range 8).flatMap (csubL1IterObs src modAddr) ++
  [ns 0x0570#32, ns 0x0574#32, ns 0x0576#32, ns 0x057a#32, ns 0x057c#32] ++
  (List.range 8).flatMap (csubL2IterObs dst src) ++ [ns 0x0592#32]

noncomputable def feFreezePcs : List (BitVec 32) :=
  blockPcs 0x0538 feFreezeHeadSteps ++ [0x0542#32] ++ csubCorePcs

noncomputable def feFreezeObs (dst src : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x0538#32, ns 0x053a#32, ns 0x053e#32, ns 0x0542#32] ++ csubCoreObs dst src 0x0a6c#32

noncomputable def csubNPcs : List (BitVec 32) :=
  blockPcs 0x0544 csubNHeadSteps ++ csubCorePcs

noncomputable def csubNObs (dst src : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x0544#32, ns 0x0548#32] ++ csubCoreObs dst src 0x0a8c#32

private theorem csub_l1_step {fs : XyzzFastState} {src modAddr bin : BitVec 32}
    {acc : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0554#32)
    (hx8 : fs.getR .x8 = bin) (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hx12 : fs.getR .x12 = modAddr + BitVec.ofNat 32 (4 * i))
    (hx15 : fs.getR .x15 = src + BitVec.ofNat 32 (4 * i))
    (hf0 : fs.f0.entries = acc) (haccLen : acc.length = i) (hi : i < 8)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (hmAl : modAddr.toNat % 4 = 0) (hmHi : modAddr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 12) :
    let sw := fs.mem (BitVec.ofNat 10 (src.toNat / 4 + i))
    let mw := fs.mem (BitVec.ofNat 10 (modAddr.toNat / 4 + i))
    let br1 : BitVec 32 := if sw < bin then 1#32 else 0#32
    let d1 := sw - bin
    let br2 : BitVec 32 := if d1 < mw then 1#32 else 0#32
    let d := d1 - mw
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x0554 csubL1Steps ++ [0x056e#32]) (csubL1IterObs src modAddr i)
        fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0570#32 else 0x0554#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x5 = fs.getR .x5 ∧ fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.getR .x8 = br2 + br1 ∧ fs'.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x12 = modAddr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x15 = src + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.f0.entries = acc ++ [d] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  let c11 := clks.take 11; let cb := clks[11]'(by omega)
  have hsp : clks = c11 ++ [cb] := by
    have h := (List.take_append_drop 11 clks).symm
    rwa [xyzz_drop_split1 clks 11 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
  have hmEx := bv32_aligned_extract hmAl (off := 4 * i) (by omega) (by omega)
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx9 hx12 hx15
  dsimp only at hpc hf0; subst pc0 r8 r9 r12 r15 f0e
  have hwr : ({ entries := acc, lastRead := f0l } : BioFifo).writable = true :=
    decide_eq_true (by simp only [bioFifoDepth]; omega)
  let fs0 : XyzzFastState :=
    ⟨0x0554#32, ⟨r1, r2, r3, r4, r5, r6, r7, bin, BitVec.ofNat 32 (8 - i), r10, r11,
      modAddr + BitVec.ofNat 32 (4 * i), r13, r14, src + BitVec.ofNat 32 (4 * i)⟩,
      r26, r27, m0, ⟨acc, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x0554 csubL1Steps c11 fs0 rfl
    (by simp [c11, csubL1Steps, hclks]) rfl csubL1_chk (by
      simp only [fs0, blockReady0, blockReady, csubL1Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero]
      exact ⟨⟨hsEx.1, hsEx.2.1⟩, ⟨hmEx.1, hmEx.2.1⟩, trivial, trivial, trivial, trivial,
        hwr, trivial, trivial, trivial, trivial, trivial⟩)
  have hpc11 : (execXyzzBlock0 csubL1Steps fs0).pc = 0x056e#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, csubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set]
    decide
  have hbne := xyzzRun_step1 0x056e 2 (.bne .x9 .x0 0xffffffe6#32) cb
    (execXyzzBlock0 csubL1Steps fs0) hpc11 csubL1_bne_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hblk.trans hbne; rw [← hsp] at hstep
  have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
      then (0x056e#32 + 0xffffffe6#32) &&& ~~~1#32 else (0x056e#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 8 then 0x0570#32 else 0x0554#32 := by
    rw [show (0x056e#32 + 0xffffffe6#32) &&& ~~~1#32 = 0x0554#32 by decide,
      show (0x056e#32 + 2#32) &&& ~~~1#32 = 0x0570#32 by decide]
    by_cases hlast : i + 1 = 8
    · simp [hlast]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]
  have hobs : blockObs0 0x0554 csubL1Steps fs0 ++
      [fastOpObs 0x056e#32 (.bne .x9 .x0 0xffffffe6#32) (execXyzzBlock0 csubL1Steps fs0)] =
      csubL1IterObs src modAddr i := by
    simp only [fs0, csubL1IterObs, blockObs0, blockObs, csubL1Steps, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero,
      List.cons_append, List.nil_append]
  rw [hobs] at hstep
  let sw := m0 (BitVec.ofNat 10 (src.toNat / 4 + i))
  let mw := m0 (BitVec.ofNat 10 (modAddr.toNat / 4 + i))
  have hpres :
      let fs1 := execXyzzOp cb (.bne .x9 .x0 0xffffffe6#32) 2 (execXyzzBlock0 csubL1Steps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x5 = r5 ∧ fs1.getR .x10 = r10 ∧
      fs1.getR .x11 = r11 ∧ fs1.getR .x26 = r26 ∧ fs1.getR .x27 = r27 ∧
      fs1.getR .x8 = (if sw - bin < mw then 1#32 else 0#32) + (if sw < bin then 1#32 else 0#32) ∧
      fs1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs1.getR .x12 = modAddr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x15 = src + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.f0.entries = acc ++ [sw - bin - mw] ∧ F123Eq fs1 fs0 ∧ fs1.mem = m0 := by
    simp only [fs0, sw, mw, execXyzzBlock0, execXyzzBlock, csubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.push, hwr, ↓reduceIte,
      BitVec.add_zero, hsEx.2.2, hmEx.2.2, h4i, hsub, bv32_sub1_ofNat, bv32_add4_ofNat, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
    hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  dsimp only [execXyzzOp]; rw [hpc11]
  simp only [fs0, execXyzzBlock0, execXyzzBlock, csubL1Steps, List.length_cons,
    List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
    getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, hsub, bv32_sub1_ofNat, hbnePc]

private theorem csub_l2_step {fs : XyzzFastState} {dst src mask dw : BitVec 32}
    {rem : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x057e#32)
    (hx8 : fs.getR .x8 = mask) (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hx11 : fs.getR .x11 = src + BitVec.ofNat 32 (4 * i))
    (hx15 : fs.getR .x15 = dst + BitVec.ofNat 32 (4 * i))
    (hf0 : fs.f0.entries = dw :: rem)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) (hi : i < 8)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 10) :
    let sw := fs.mem (BitVec.ofNat 10 (src.toNat / 4 + i))
    let outW := if mask = 0#32 then sw else dw
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x057e csubL2Steps ++ [0x0590#32]) (csubL2IterObs dst src i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0592#32 else 0x057e#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x8 = mask ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x11 = src + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x15 = dst + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.f0.entries = rem ∧ F123Eq fs' fs ∧
      fs'.mem = (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i) then outW else fs.mem a) := by
  let c9 := clks.take 9; let cb := clks[9]'(by omega)
  have hsp : clks = c9 ++ [cb] := by
    have h := (List.take_append_drop 9 clks).symm
    rwa [xyzz_drop_split1 clks 9 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
  have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
  have hloD : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx9 hx11 hx15
  dsimp only at hpc hf0; subst pc0 r8 r9 r11 r15 f0e
  let fs0 : XyzzFastState :=
    ⟨0x057e#32, ⟨r1, r2, r3, r4, r5, r6, r7, mask, BitVec.ofNat 32 (8 - i), r10,
      src + BitVec.ofNat 32 (4 * i), r12, r13, r14, dst + BitVec.ofNat 32 (4 * i)⟩,
      r26, r27, m0, ⟨dw :: rem, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x057e csubL2Steps c9 fs0 rfl
    (by simp [c9, csubL2Steps, hclks]) rfl csubL2_chk (by
      simp only [fs0, blockReady0, blockReady, csubL2Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.readable,
        BioFifo.pop, List.isEmpty, Bool.not_false, BitVec.add_zero]
      exact ⟨⟨hsEx.1, hsEx.2.1⟩, trivial, trivial, trivial, trivial, ⟨hloD, hdEx.1, hdEx.2.1⟩,
        trivial, trivial, trivial, trivial⟩)
  have hpc9 : (execXyzzBlock0 csubL2Steps fs0).pc = 0x0590#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, csubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop]
    decide
  have hbne := xyzzRun_step1 0x0590 2 (.bne .x9 .x0 0xffffffee#32) cb
    (execXyzzBlock0 csubL2Steps fs0) hpc9 csubL2_bne_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hblk.trans hbne; rw [← hsp] at hstep
  have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
      then (0x0590#32 + 0xffffffee#32) &&& ~~~1#32 else (0x0590#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 8 then 0x0592#32 else 0x057e#32 := by
    rw [show (0x0590#32 + 0xffffffee#32) &&& ~~~1#32 = 0x057e#32 by decide,
      show (0x0590#32 + 2#32) &&& ~~~1#32 = 0x0592#32 by decide]
    by_cases hlast : i + 1 = 8
    · simp [hlast]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]
  have hobs : blockObs0 0x057e csubL2Steps fs0 ++
      [fastOpObs 0x0590#32 (.bne .x9 .x0 0xffffffee#32) (execXyzzBlock0 csubL2Steps fs0)] =
      csubL2IterObs dst src i := by
    simp only [fs0, csubL2IterObs, blockObs0, blockObs, csubL2Steps, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, BitVec.add_zero, List.cons_append, List.nil_append]
  rw [hobs] at hstep
  let sw := m0 (BitVec.ofNat 10 (src.toNat / 4 + i))
  have hcmov := bv32_cmov_mask sw dw mask hmask
  have hpres :
      let fs1 := execXyzzOp cb (.bne .x9 .x0 0xffffffee#32) 2 (execXyzzBlock0 csubL2Steps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧ fs1.getR .x8 = mask ∧
      fs1.getR .x26 = r26 ∧ fs1.getR .x27 = r27 ∧
      fs1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs1.getR .x11 = src + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x15 = dst + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.f0.entries = rem ∧ F123Eq fs1 fs0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, csubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, hsub, bv32_sub1_ofNat, bv32_add4_ofNat, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial⟩⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
    hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2, ?_⟩
  · dsimp only [execXyzzOp]; rw [hpc9]
    simp only [fs0, execXyzzBlock0, execXyzzBlock, csubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, hsub, bv32_sub1_ofNat, hbnePc]
  · funext a
    simp only [fs0, execXyzzBlock0, execXyzzBlock, csubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, BitVec.add_zero, hsEx.2.2, hdEx.2.2, h4i]
    dsimp only [sw] at hcmov ⊢; rw [hcmov]

private theorem xyzz_csub_core_spec {fs : XyzzFastState} {dst src modAddr top ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x054c#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hmod : fs.getR .x12 = modAddr)
    (htop : fs.getR .x14 = top) (htop01 : top = 0#32 ∨ top = 1#32)
    (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (hmAl : modAddr.toNat % 4 = 0) (hmHi : modAddr.toNat + 32 ≤ 0x0edc)
    (halias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hbound : xyzzWordsVal (fsReadWords fs (src.toNat / 4) 8) + top.toNat * 2 ^ 256 <
      2 * xyzzWordsVal (fsReadWords fs (modAddr.toNat / 4) 8))
    (hret : ValidRetPc ra) (hclks : clks.length = 186) :
    let sWs := fsReadWords fs (src.toNat / 4) 8
    let mWs := fsReadWords fs (modAddr.toNat / 4) 8
    let M := xyzzWordsVal mWs
    let V := xyzzWordsVal sWs + top.toNat * 2 ^ 256
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun csubCorePcs (csubCoreObs dst src modAddr) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = (if M ≤ V then V - M else V) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = dst ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs :=
        by
  intro sWs mWs M V
  let cInit := clks.take 4; let cL1 := (clks.drop 4).take 96
  let cMid := (clks.drop 100).take 5; let cL2 := (clks.drop 105).take 80
  let cRet := clks[185]'(by omega)
  have hSplit : clks = cInit ++ cL1 ++ cMid ++ cL2 ++ [cRet] := by
    calc clks
        = cInit ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = cInit ++ cL1 ++ clks.drop 100 := by
          rw [xyzz_drop_cut clks 4 96]; simp only [List.append_assoc]; rfl
      _ = cInit ++ cL1 ++ cMid ++ clks.drop 105 := by
          rw [xyzz_drop_cut clks 100 5]; simp only [List.append_assoc]; rfl
      _ = cInit ++ cL1 ++ cMid ++ cL2 ++ clks.drop 185 := by
          rw [xyzz_drop_cut clks 105 80]; simp only [List.append_assoc]; rfl
      _ = _ := by
          rw [xyzz_drop_split1 clks 185 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hInit := xyzzRun_block_anyClks 0x054c csubInitSteps cInit fs hpc
    (by simp [cInit, csubInitSteps, hclks]) rfl csubInit_chk
    (by simp [blockReady0, blockReady, csubInitSteps, fastOpReady])
  let fs1 := execXyzzBlock0 csubInitSteps fs
  have hfs1 : fs1.pc = 0x0554#32 ∧ fs1.getR .x5 = top ∧ fs1.getR .x8 = 0#32 ∧
      fs1.getR .x9 = 8#32 ∧ fs1.getR .x12 = modAddr + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x15 = src + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x1 = ra ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = dst ∧
      fs1.getR .x11 = src ∧ fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.f0.entries = [] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc hmod htop hra
    dsimp only at hpc hf0; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, csubInitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hsrc, hmod, htop, hra, hf0, F123Eq,
      BitVec.zero_add]
    exact ⟨by decide, trivial, trivial, trivial, (BitVec.add_zero modAddr).symm,
      (BitVec.add_zero src).symm, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, trivial⟩
  have hL1Len : cL1.length = 8 * 12 := by simp [cL1, hclks]
  have hL1Ind : ∀ k ≤ 8,
      let r := feSubLoopAux (sWs.take k) (mWs.take k) 0#32
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x0554 csubL1Steps ++ [0x056e#32])
          ((List.range k).flatMap (csubL1IterObs src modAddr))
          fs1 ((List.range k).flatMap fun i => (cL1.drop (i * 12)).take 12) fsK ∧
        fsK.pc = (if k = 8 then 0x0570#32 else 0x0554#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = fs.getR .x2 ∧ fsK.getR .x5 = top ∧
        fsK.getR .x10 = dst ∧ fsK.getR .x11 = src ∧
        fsK.getR .x26 = fs.getR .x26 ∧ fsK.getR .x27 = fs.getR .x27 ∧
        fsK.getR .x8 = r.2 ∧ fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x12 = modAddr + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x15 = src + BitVec.ofNat 32 (4 * k) ∧
        fsK.f0.entries = r.1 ∧ F123Eq fsK fs ∧ fsK.mem = fs.mem := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1, hfs1.1, hfs1.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.1, hfs1.2.1,
        hfs1.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.1, hfs1.2.2.2.1, hfs1.2.2.2.2.1, hfs1.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr1, hMr2, hMr5, hMr10, hMr11, hMr26, hMr27, hMr8, hMr9, hMr12,
        hMr15, hMf0, hMf123, hMm⟩ := ih (by omega)
      have hsLen : (sWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hmLen : (mWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hrLen : (feSubLoopAux (sWs.take m) (mWs.take m) 0#32).1.length = m := by
        have := (feSubLoopAux_spec (sWs.take m) (mWs.take m) 0#32 (by omega) (by decide)).1; omega
      obtain ⟨fsN, hstepN, hNpc, hNr1, hNr2, hNr5, hNr10, hNr11, hNr26, hNr27, hNr8, hNr9, hNr12,
        hNr15, hNf0, hNf123, hNm⟩ :=
        csub_l1_step (i := m) (clks := (cL1.drop (m * 12)).take 12)
          (by simpa [show m ≠ 8 by omega] using hMpc) hMr8 hMr9 hMr12 hMr15 hMf0 hrLen (by omega)
          hsAl hsHi hmAl (by omega) (chunk_length hL1Len (by omega))
      have hsAt : fsM.mem (BitVec.ofNat 10 (src.toNat / 4 + m)) =
          sWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (src.toNat / 4) 8 m (by omega)).symm
      have hmAt : fsM.mem (BitVec.ofNat 10 (modAddr.toNat / 4 + m)) =
          mWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (modAddr.toNat / 4) 8 m (by omega)).symm
      have happ := feSubLoopAux_append (sWs.take m) (mWs.take m)
        (sWs[m]'(by rw [fsReadWords_length]; omega)) (mWs[m]'(by rw [fsReadWords_length]; omega))
        0#32 (by omega)
      dsimp only at happ
      rw [hsAt, hmAt] at hNr8 hNf0
      rw [List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
        List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ]
      refine ⟨fsN, ?_, hNpc, hNr1.trans hMr1, hNr2.trans hMr2, hNr5.trans hMr5,
        hNr10.trans hMr10, hNr11.trans hMr11, hNr26.trans hMr26, hNr27.trans hMr27, hNr8, hNr9,
        hNr12, hNr15, hNf0, ⟨hNf123.1.trans hMf123.1, hNf123.2.1.trans hMf123.2.1,
        hNf123.2.2.trans hMf123.2.2⟩, hNm.trans hMm⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
      exact hrunM.trans hstepN
  obtain ⟨fs8, hL1Run, h8pc, h8r1, h8r2, h8r5, h8r10, h8r11, h8r26, h8r27, h8r8, _, _, _,
    h8f0, h8f123, h8m⟩ := hL1Ind 8 (Nat.le_refl 8)
  rw [flatMap_chunks_eq 8 12 cL1 hL1Len] at hL1Run
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (src.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs
      (modAddr.toNat / 4) 8))] at h8r8 h8f0
  have hsubSpec := feSubLoopAux_spec sWs mWs 0#32
    ((fsReadWords_length ..).trans (fsReadWords_length ..).symm) (by decide)
  dsimp only at hsubSpec; rw [fsReadWords_length] at hsubSpec
  have hbr := feSub_borrow_iff_lt (xWs := sWs) (mWs :=
    mWs) (fsReadWords_length ..) (fsReadWords_length ..)
  dsimp only at hbr
  let diffWs := (feSubLoopAux sWs mWs 0#32).1
  let b8 := (feSubLoopAux sWs mWs 0#32).2
  let mask : BitVec 32 := if top = 0#32 ∧ b8 = 1#32 then 0#32 else 0xffffffff#32
  have hmask01 : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    by_cases h : top = 0#32 ∧ b8 = 1#32 <;> simp [mask, h]
  have hMid := xyzzRun_block_anyClks 0x0570 csubMidSteps cMid fs8 (by simpa using h8pc)
    (by simp [cMid, csubMidSteps, hclks]) rfl csubMid_chk
    (by simp [blockReady0, blockReady, csubMidSteps, fastOpReady])
  let fsM := execXyzzBlock0 csubMidSteps fs8
  have hMst : fsM.pc = 0x057e#32 ∧ fsM.getR .x8 = mask ∧ fsM.getR .x9 = 8#32 ∧
      fsM.getR .x11 = src + BitVec.ofNat 32 (4 * 0) ∧
      fsM.getR .x15 = dst + BitVec.ofNat 32 (4 * 0) ∧
      fsM.getR .x1 = ra ∧ fsM.getR .x2 = fs.getR .x2 ∧ fsM.getR .x10 = dst ∧
      fsM.getR .x26 = fs.getR .x26 ∧ fsM.getR .x27 = fs.getR .x27 ∧
      fsM.f0.entries = diffWs ∧ F123Eq fsM fs ∧ fsM.mem = fs.mem := by
    rcases fs8 with ⟨pc8, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at h8r1 h8r2 h8r5 h8r10 h8r11 h8r26 h8r27 h8r8
    dsimp only at h8pc h8f0 h8f123 h8m
    have hpc8' : pc8 = 0x0570#32 := by simpa using h8pc
    simp only [fsM, execXyzzBlock0, execXyzzBlock, csubMidSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hpc8', h8r1, h8r2, h8r5, h8r10, h8r11, h8r26, h8r27,
      h8r8, h8f0, h8m, F123Eq, BitVec.zero_add]
    refine ⟨by decide, ?_, trivial, (BitVec.add_zero src).symm, (BitVec.add_zero dst).symm,
      trivial, trivial, trivial, trivial, trivial, rfl,
      ⟨h8f123.1, h8f123.2.1, h8f123.2.2⟩, trivial⟩
    rcases htop01 with rfl | rfl <;> rcases hbr.2 with ⟨_, hb0, _⟩ | ⟨_, hb1⟩
    · have hb0' : b8 = 0#32 := hb0; simp only [mask, hb0']; rw [hb0]; decide
    · have hb1' : b8 = 1#32 := hb1; simp only [mask, hb1']; rw [hb1]; decide
    · have hb0' : b8 = 0#32 := hb0; simp only [mask, hb0']; rw [hb0]; decide
    · have hb1' : b8 = 1#32 := hb1; simp only [mask, hb1']; rw [hb1]; decide
  have hL2Len : cL2.length = 8 * 10 := by simp [cL2, hclks]
  let outWs := if mask = 0#32 then sWs else diffWs
  have hL2Ind : ∀ k ≤ 8,
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x057e csubL2Steps ++ [0x0590#32])
          ((List.range k).flatMap (csubL2IterObs dst src))
          fsM ((List.range k).flatMap fun i => (cL2.drop (i * 10)).take 10) fsK ∧
        fsK.pc = (if k = 8 then 0x0592#32 else 0x057e#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = fs.getR .x2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x8 = mask ∧ fsK.getR .x26 = fs.getR .x26 ∧ fsK.getR .x27 = fs.getR .x27 ∧
        fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x11 = src + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x15 = dst + BitVec.ofNat 32 (4 * k) ∧
        fsK.f0.entries = diffWs.drop k ∧ F123Eq fsK fs ∧
        fsK.mem = memWriteWords fs.mem (dst.toNat / 4) (outWs.take k) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fsM, XyzzRun.refl fsM, hMst.1, hMst.2.2.2.2.2.1, hMst.2.2.2.2.2.2.1,
        hMst.2.2.2.2.2.2.2.1, hMst.2.1, hMst.2.2.2.2.2.2.2.2.1, hMst.2.2.2.2.2.2.2.2.2.1,
        hMst.2.2.1, hMst.2.2.2.1, hMst.2.2.2.2.1, hMst.2.2.2.2.2.2.2.2.2.2.1,
        hMst.2.2.2.2.2.2.2.2.2.2.2.1, hMst.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | succ m ih =>
      obtain ⟨fsK, hrunK, hKpc, hKr1, hKr2, hKr10, hKr8, hKr26, hKr27, hKr9, hKr11, hKr15,
        hKf0, hKf123, hKm⟩ := ih (by omega)
      have hdiffLen : diffWs.length = 8 := hbr.1
      have houtLen : outWs.length = 8 := by
        dsimp [outWs]; split <;> first | exact fsReadWords_length .. | exact hdiffLen
      have htkLen : (outWs.take m).length = m := by rw [List.length_take, houtLen]; omega
      have hdropM : diffWs.drop m = diffWs[m]'(by omega) :: diffWs.drop (m + 1) := by
        rw [xyzz_drop_split1 diffWs m (by omega)]; rfl
      obtain ⟨fsN, hstepN, hNpc, hNr1, hNr2, hNr10, hNr8, hNr26, hNr27, hNr9, hNr11, hNr15,
        hNf0, hNf123, hNm⟩ :=
        csub_l2_step (i := m) (clks := (cL2.drop (m * 10)).take 10)
          (by simpa [show m ≠ 8 by omega] using hKpc) hKr8 hKr9 hKr11 hKr15 (hKf0.trans hdropM)
          hmask01 (by omega) hdAl hdLo hdHi hsAl hsHi (chunk_length hL2Len (by omega))
      have hsAt : fsK.mem (BitVec.ofNat 10 (src.toNat / 4 + m)) =
          sWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hKm, memWriteWords_out (by omega) (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src.toNat / 4 + m < 1024)]
          rcases halias with rfl | h | h <;> omega)]
        exact (fsReadWords_getElem fs (src.toNat / 4) 8 m (by omega)).symm
      rw [hsAt, hKm] at hNm
      have houtM : (if mask = 0#32 then sWs[m]'(by rw [fsReadWords_length]; omega) else
          diffWs[m]'(by omega)) = outWs[m]'(by omega) := by
        dsimp only [outWs]; split <;> rfl
      refine ⟨fsN, ?_, hNpc, hNr1.trans hKr1, hNr2.trans hKr2, hNr10.trans hKr10, hNr8,
        hNr26.trans hKr26, hNr27.trans hKr27, hNr9, hNr11, hNr15, hNf0,
        ⟨hNf123.1.trans hKf123.1, hNf123.2.1.trans hKf123.2.1, hNf123.2.2.trans hKf123.2.2⟩, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
          List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
        exact hrunK.trans hstepN
      · rw [List.take_succ_eq_append_getElem (by omega), ← memWriteWords_append, htkLen,
          memWriteWords_single, ← houtM]
        exact hNm
  obtain ⟨fsF, hL2Run, hFpc, hFr1, hFr2, hFr10, _, hFr26, hFr27, _, _, _, hFf0, hFf123, hFm⟩ :=
    hL2Ind 8 (Nat.le_refl 8)
  rw [flatMap_chunks_eq 8 10 cL2 hL2Len] at hL2Run
  have houtLen : outWs.length = 8 := by
    dsimp [outWs]; split <;> first | exact fsReadWords_length .. | exact hbr.1
  rw [List.take_of_length_le (Nat.le_of_eq houtLen)] at hFm
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq hbr.1)] at hFf0
  have hRet := xyzzRun_ret_eq (clk := cRet) (by simpa using hFpc) hFr1 hret.1 hret.2.1 hret.2.2
    csub_ret_chk
  have hfull := (((hInit.trans hL1Run).trans hMid).trans hL2Run).trans hRet
  rw [← hSplit] at hfull
  refine ⟨{ fsF with pc := ra }, outWs, ?_, houtLen, ?_, rfl, hFr1, hFr2, hFr10, hFr26, hFr27,
    hFf0, hFf123, hFm⟩
  · simpa [csubCorePcs, csubCoreObs, blockPcs, blockObs0, blockObs, csubInitSteps, csubMidSteps,
      fastOpObs] using hfull
  · have hmLt : M < 2 ^ 256 := by
      have h := xyzzWordsVal_lt mWs; rw [fsReadWords_length] at h; exact h
    rcases htop01 with rfl | rfl
    · have hV : V = xyzzWordsVal sWs := by simp [V]
      rw [hV]
      rcases hbr.2 with ⟨hle, hb0, hval⟩ | ⟨hlt, hb1⟩
      · have hmF : mask = 0xffffffff#32 := by simp [mask, b8, hb0]
        simp [outWs, diffWs, hmF, M, hle, hval]
      · have hm0 : mask = 0#32 := by simp [mask, b8, hb1]
        have hnle : ¬ (M ≤ xyzzWordsVal sWs) := by omega
        simp [outWs, hm0, hnle]
    · have hne01 : ¬ ((1#32 : BitVec 32) = 0#32 ∧ b8 = 1#32) := fun h => absurd h.1 (by decide)
      have hmF : mask = 0xffffffff#32 := by simp only [mask, hne01, ↓reduceIte]
      have h1nat : (1#32 : BitVec 32).toNat = 1 := rfl
      have hV : V = xyzzWordsVal sWs + 2 ^ 256 := by dsimp only [V]; rw [h1nat, Nat.one_mul]
      have hbound' : xyzzWordsVal sWs + 2 ^ 256 < 2 * M := by
        have h := hbound; rw [h1nat, Nat.one_mul] at h; exact h
      have hMleV : M ≤ V := by
        rw [hV]; exact Nat.le_trans (Nat.le_of_lt hmLt) (Nat.le_add_left _ _)
      have hlt : xyzzWordsVal sWs < M := by
        have h2 : xyzzWordsVal sWs + M < M + M := by
          calc xyzzWordsVal sWs + M < xyzzWordsVal sWs + 2 ^ 256 := Nat.add_lt_add_left hmLt _
            _ < 2 * M := hbound'
            _ = M + M := Nat.two_mul M
        exact Nat.lt_of_add_lt_add_right h2
      have hb1 : b8 = 1#32 := by
        rcases hbr.2 with ⟨hle, _, _⟩ | ⟨_, hb1⟩
        · exact absurd hle (Nat.not_le.mpr hlt)
        · exact hb1
      have hval : xyzzWordsVal diffWs = V - M := by
        have h1 := hsubSpec.2.2
        have hb1n : (feSubLoopAux sWs mWs 0#32).2.toNat = 1 := by
          change b8.toNat = 1; rw [hb1]; rfl
        rw [hb1n] at h1
        have h1' : xyzzWordsVal diffWs + M = xyzzWordsVal sWs + 2 ^ 256 := by
          simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.one_mul] using h1
        rw [hV, ← h1', Nat.add_sub_cancel]
      have hne : mask ≠ 0#32 := by rw [hmF]; decide
      have houtEq : outWs = diffWs := by simp only [outWs, hne, ↓reduceIte]
      rw [houtEq]; simp only [hMleV, ↓reduceIte]
      exact hval

private theorem nat_sub_ite_eq_mod {x m : Nat} (hlt : x < 2 * m) :
    (if m ≤ x then x - m else x) = x % m := by
  by_cases h : m ≤ x
  · simp only [h, ↓reduceIte]; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]

/-- **Exact `fe_freeze` (`0x0538`, `190` steps) Contract:** canonical `x % p256` (`< p256`). -/
theorem xyzz_fe_freeze_spec {fs : XyzzFastState} {dst src ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0538#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = []) (hconstP : fsReadWords fs 667 8 = roConstPWords)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (halias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 190) :
    let sWs := fsReadWords fs (src.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feFreezePcs (feFreezeObs dst src) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = xyzzWordsVal sWs % p256 ∧
      xyzzWordsVal outWs < p256 ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = dst ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs :=
        by
  intro sWs
  let cH := clks.take 3; let cJ := clks[3]'(by omega); let cCore := clks.drop 4
  have hSplit : clks = cH ++ [cJ] ++ cCore := by
    calc clks = cH ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = _ := by rw [xyzz_drop_split1 clks 3 (by omega)]; simp only [List.append_assoc]; rfl
  have hH := xyzzRun_block_anyClks 0x0538 feFreezeHeadSteps cH fs hpc
    (by simp [cH, feFreezeHeadSteps, hclks]) rfl feFreezeHead_chk
    (by simp [blockReady0, blockReady, feFreezeHeadSteps, fastOpReady])
  obtain ⟨fs1, hfs1Eq⟩ : ∃ s, execXyzzBlock0 feFreezeHeadSteps fs = s := ⟨_, rfl⟩
  rw [hfs1Eq] at hH
  have hpc1 : fs1.pc = 0x0542#32 := by
    rw [← hfs1Eq]
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feFreezeHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp]; decide +kernel
  have hJ := xyzzRun_step1 0x0542 2 (.jal .x0 10#32) cJ fs1 hpc1 feFreeze_j_chk
    (fun _ _ _ h => by cases h) trivial
  obtain ⟨fs2, hfs2Eq⟩ : ∃ s, execXyzzOp cJ (.jal .x0 10#32) 2 fs1 = s := ⟨_, rfl⟩
  rw [hfs2Eq] at hJ
  have hfs2 : fs2.pc = 0x054c#32 ∧ fs2.getR .x10 = dst ∧ fs2.getR .x11 = src ∧
      fs2.getR .x12 = 0x0a6c#32 ∧ fs2.getR .x14 = 0#32 ∧ fs2.getR .x1 = ra ∧
      fs2.getR .x2 = fs.getR .x2 ∧ fs2.getR .x26 = fs.getR .x26 ∧ fs2.getR .x27 = fs.getR .x27 ∧
      fs2.f0.entries = [] ∧ F123Eq fs2 fs ∧ fs2.mem = fs.mem := by
    have hfs2_eq : fs2 = { fs1 with pc := 0x054c#32 } := by
      rw [← hfs2Eq]
      simp only [execXyzzOp, XyzzFastState.setR, hpc1,
        show (0x0542#32 + 10#32) &&& ~~~1#32 = 0x054c#32 by decide +kernel]
    rw [hfs2_eq, ← hfs1Eq]
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc hra
    dsimp only at hpc hf0; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, feFreezeHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hsrc, hra, hf0, F123Eq, BitVec.zero_add]
    exact ⟨trivial, trivial, trivial, by decide +kernel, trivial, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hsLt256 : xyzzWordsVal sWs < 2 ^ 256 := by
    have h := xyzzWordsVal_lt sWs; rw [fsReadWords_length] at h; exact h
  have hfs2mEq : fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8 = roConstPWords := by
    change fsReadWords fs2 667 8 = roConstPWords
    rw [show fsReadWords fs2 667 8 = fsReadWords fs 667 8 from
      fsReadWords_congr fun k _ => congrFun hfs2.2.2.2.2.2.2.2.2.2.2.2 _]; exact hconstP
  have hfs2sEq : fsReadWords fs2 (src.toNat / 4) 8 = sWs :=
    fsReadWords_congr fun k _ => congrFun hfs2.2.2.2.2.2.2.2.2.2.2.2 _
  have hbound2 : xyzzWordsVal (fsReadWords fs2 (src.toNat / 4) 8) + (0#32 : BitVec 32).toNat *
    2 ^ 256 <
      2 * xyzzWordsVal (fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8) := by
    rw [hfs2sEq, hfs2mEq, roConst_values_cert.1]
    simpa using Nat.lt_trans hsLt256 pow256_lt_two_p256
  obtain ⟨fs', outWs, hCore, houtLen, hval, hpc', hr1', hr2', hr10', hr26', hr27', hf0', hf123',
    hm'⟩ :=
    xyzz_csub_core_spec (fs := fs2) (clks := cCore) hfs2.1 hfs2.2.1 hfs2.2.2.1 hfs2.2.2.2.1
      hfs2.2.2.2.2.1 (Or.inl rfl) hfs2.2.2.2.2.2.1 hfs2.2.2.2.2.2.2.2.2.2.1 hdAl hdLo hdHi hsAl hsHi
      (by decide) (by decide) halias hbound2 hret (by simp [cCore, hclks])
  have hfull := (hH.trans hJ).trans hCore; rw [← hSplit] at hfull
  rw [hfs2mEq, hfs2sEq, roConst_values_cert.1] at hval
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hval
  rw [hfs2.2.2.2.2.2.2.2.2.2.2.2] at hm'
  have hsLt : xyzzWordsVal sWs < 2 * p256 := Nat.lt_trans hsLt256 pow256_lt_two_p256
  have hmod : xyzzWordsVal outWs = xyzzWordsVal sWs % p256 :=
    hval.trans (nat_sub_ite_eq_mod hsLt)
  refine ⟨fs', outWs, ?_, houtLen, hmod, hmod ▸ Nat.mod_lt _ p256_pos, hpc', hr1',
    hr2'.trans hfs2.2.2.2.2.2.2.1, hr10', hr26'.trans hfs2.2.2.2.2.2.2.2.1,
    hr27'.trans hfs2.2.2.2.2.2.2.2.2.1, hf0',
    ⟨hf123'.1.trans hfs2.2.2.2.2.2.2.2.2.2.2.1.1, hf123'.2.1.trans hfs2.2.2.2.2.2.2.2.2.2.2.1.2.1,
     hf123'.2.2.trans hfs2.2.2.2.2.2.2.2.2.2.2.1.2.2⟩, hm'⟩
  simpa [feFreezePcs, feFreezeObs, blockPcs, blockObs0, blockObs, feFreezeHeadSteps, fastOpObs,
    execXyzzOp] using hfull

/-- **Exact `csub_n` (`0x0544`, `188` steps) Contract:** canonical `(x + top*2^256) % n256` (`<
n256`). -/
theorem xyzz_csub_n_spec {fs : XyzzFastState} {dst src top ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0544#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (htop : fs.getR .x14 = top)
    (htop01 : top = 0#32 ∨ top = 1#32)
    (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hconstN : fsReadWords fs 675 8 = roConstNWords)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (halias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hbound : xyzzWordsVal (fsReadWords fs (src.toNat / 4) 8) + top.toNat * 2 ^ 256 < 2 * n256)
    (hret : ValidRetPc ra) (hclks : clks.length = 188) :
    let sWs := fsReadWords fs (src.toNat / 4) 8
    let V := xyzzWordsVal sWs + top.toNat * 2 ^ 256
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun csubNPcs (csubNObs dst src) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs = V % n256 ∧
      xyzzWordsVal outWs < n256 ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = dst ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs :=
        by
  intro sWs V
  let cH := clks.take 2; let cCore := clks.drop 2
  have hSplit : clks = cH ++ cCore := (List.take_append_drop 2 clks).symm
  have hH := xyzzRun_block_anyClks 0x0544 csubNHeadSteps cH fs hpc
    (by simp [cH, csubNHeadSteps, hclks]) rfl csubNHead_chk
    (by simp [blockReady0, blockReady, csubNHeadSteps, fastOpReady])
  let fs1 := execXyzzBlock0 csubNHeadSteps fs
  have hfs1 : fs1.pc = 0x054c#32 ∧ fs1.getR .x10 = dst ∧ fs1.getR .x11 = src ∧
      fs1.getR .x12 = 0x0a8c#32 ∧ fs1.getR .x14 = top ∧ fs1.getR .x1 = ra ∧
      fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.f0.entries = [] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc htop hra
    dsimp only at hpc hf0; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, csubNHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hsrc, htop, hra, hf0, F123Eq]
    exact ⟨by decide, trivial, trivial, by decide, trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hmEq : fsReadWords fs1 ((0x0a8c#32).toNat / 4) 8 = roConstNWords := by
    change fsReadWords fs1 675 8 = roConstNWords
    rw [show fsReadWords fs1 675 8 = fsReadWords fs 675 8 from
      fsReadWords_congr fun k _ => congrFun hfs1.2.2.2.2.2.2.2.2.2.2.2 _]; exact hconstN
  have hsEq : fsReadWords fs1 (src.toNat / 4) 8 = sWs :=
    fsReadWords_congr fun k _ => congrFun hfs1.2.2.2.2.2.2.2.2.2.2.2 _
  have hbound1 : xyzzWordsVal (fsReadWords fs1 (src.toNat / 4) 8) + top.toNat * 2 ^ 256 <
      2 * xyzzWordsVal (fsReadWords fs1 ((0x0a8c#32).toNat / 4) 8) := by
    rw [hsEq, hmEq, roConst_values_cert.2.1]; exact hbound
  obtain ⟨fs', outWs, hCore, houtLen, hval, hpc', hr1', hr2', hr10', hr26', hr27', hf0', hf123',
    hm'⟩ :=
    xyzz_csub_core_spec (fs := fs1) (clks := cCore) hfs1.1 hfs1.2.1 hfs1.2.2.1 hfs1.2.2.2.1
      hfs1.2.2.2.2.1 htop01 hfs1.2.2.2.2.2.1 hfs1.2.2.2.2.2.2.2.2.2.1 hdAl hdLo hdHi hsAl hsHi
      (by decide) (by decide) halias hbound1 hret (by simp [cCore, hclks])
  have hfull := hH.trans hCore; rw [← hSplit] at hfull
  rw [hmEq, hsEq, roConst_values_cert.2.1] at hval
  rw [hfs1.2.2.2.2.2.2.2.2.2.2.2] at hm'
  have hmod : xyzzWordsVal outWs = V % n256 :=
    hval.trans (nat_sub_ite_eq_mod hbound)
  refine ⟨fs', outWs, ?_, houtLen, hmod, hmod ▸ Nat.mod_lt _ n256_pos, hpc', hr1',
    hr2'.trans hfs1.2.2.2.2.2.2.1, hr10', hr26'.trans hfs1.2.2.2.2.2.2.2.1,
    hr27'.trans hfs1.2.2.2.2.2.2.2.2.1, hf0',
    ⟨hf123'.1.trans hfs1.2.2.2.2.2.2.2.2.2.2.1.1, hf123'.2.1.trans hfs1.2.2.2.2.2.2.2.2.2.2.1.2.1,
     hf123'.2.2.trans hfs1.2.2.2.2.2.2.2.2.2.2.1.2.2⟩, hm'⟩
  simpa [csubNPcs, csubNObs, blockPcs, blockObs0, blockObs, csubNHeadSteps, fastOpObs] using hfull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
