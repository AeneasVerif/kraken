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

private theorem exec_bne_pc {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    (execXyzzOp clk (.bne r1 r2 off) sz fs).pc =
      if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := rfl

private theorem exec_jal_pc {clk : BitVec 30} {rd : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    (execXyzzOp clk (.jal rd off) sz fs).pc = (fs.pc + off) &&& ~~~1#32 := rfl

private theorem bne8_pc {tgt fall : BitVec 32} {i : Nat} (hi : i < 8) :
    (if (BitVec.ofNat 32 (8 - i) + 0xffffffff#32 != 0#32) = true then tgt else fall) =
      if i + 1 = 8 then fall else tgt := by
  rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  by_cases hlast : i + 1 = 8
  · simp [hlast]
  · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]

private theorem execBlk_pc :
    ∀ (steps : List (Nat × XyzzFastOp)) (pc : Nat) (fs : XyzzFastState),
      fs.pc = BitVec.ofNat 32 pc → pc % 2 = 0 →
      steps.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true →
      (execXyzzBlock0 steps fs).pc = BitVec.ofNat 32 (pc + (steps.map Prod.fst).sum)
  | [], _, _, hpc, _, _ => hpc
  | (sz, fop) :: rest, pc, fs, hpc, hev, hall => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨⟨hstr, hsz⟩, hrest⟩
    have hmask : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 (pc + sz) := by
      rw [← BitVec.ofNat_add]
      exact bv32_and_not1_even (by rw [BitVec.toNat_ofNat]; rcases hsz with rfl | rfl <;> omega)
    have hpc1 : (execXyzzOp 0#30 fop sz fs).pc = BitVec.ofNat 32 (pc + sz) := by
      cases fop <;> (try exact absurd hstr Bool.false_ne_true) <;>
        (change (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = _; rw [hpc, hmask])
    have hrec := execBlk_pc rest (pc + sz) (execXyzzOp 0#30 fop sz fs) hpc1
      (by rcases hsz with rfl | rfl <;> omega) hrest
    change (execXyzzBlock0 rest (execXyzzOp 0#30 fop sz fs)).pc = _
    rw [hrec, List.map_cons, List.sum_cons, Nat.add_assoc]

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
  have hsp : clks = clks.take 11 ++ [clks[11]'(by omega)] := by
    have h := (List.take_append_drop 11 clks).symm
    rwa [xyzz_drop_split1 clks 11 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
  have hmEx := bv32_aligned_extract hmAl (off := 4 * i) (by omega) (by omega)
  have hs0 : src + BitVec.ofNat 32 (4 * i) + 0#32 = src + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have hm0 : modAddr + BitVec.ofNat 32 (4 * i) + 0#32 = modAddr + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x0554#32 at hpc; change r8 = bin at hx8; change r9 = BitVec.ofNat 32 (8 - i) at hx9
  change r12 = modAddr + BitVec.ofNat 32 (4 * i) at hx12
  change r15 = src + BitVec.ofNat 32 (4 * i) at hx15; change f0e = acc at hf0
  subst pc0 r8 r9 r12 r15 f0e
  have hwr : ({ entries := acc, lastRead := f0l } : BioFifo).writable = true :=
    decide_eq_true (by simp only [bioFifoDepth]; omega)
  let fs0 : XyzzFastState :=
    ⟨0x0554#32, ⟨r1, r2, r3, r4, r5, r6, r7, bin, BitVec.ofNat 32 (8 - i), r10, r11,
      modAddr + BitVec.ofNat 32 (4 * i), r13, r14, src + BitVec.ofNat 32 (4 * i)⟩,
      r26, r27, m0, ⟨acc, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x0554 csubL1Steps (clks.take 11) fs0 rfl
    (by simp [csubL1Steps, hclks]) rfl csubL1_chk (by
      change ((src + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
          (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
        ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
          (modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
        True ∧ True ∧ True ∧ True ∧ ({ entries := acc, lastRead :=
          f0l } : BioFifo).writable = true ∧
        True ∧ True ∧ True ∧ True ∧ True
      rw [hs0, hm0]
      exact ⟨⟨hsEx.1, hsEx.2.1⟩, ⟨hmEx.1, hmEx.2.1⟩, trivial, trivial, trivial, trivial, hwr,
        trivial, trivial, trivial, trivial, trivial⟩)
  have hpc11 : (execXyzzBlock0 csubL1Steps fs0).pc = 0x056e#32 :=
    execBlk_pc csubL1Steps 0x0554 fs0 rfl (by decide) (by decide)
  have hstep := hblk.trans (xyzzRun_step1 0x056e 2 (.bne .x9 .x0 0xffffffe6#32)
    (clks[11]'(by omega)) _ hpc11 csubL1_bne_chk (fun _ _ _ h => by cases h) trivial)
  rw [← hsp] at hstep
  have hobs : blockObs0 0x0554 csubL1Steps fs0 ++
      [fastOpObs 0x056e#32 (.bne .x9 .x0 0xffffffe6#32) (execXyzzBlock0 csubL1Steps fs0)] =
      csubL1IterObs src modAddr i := by
    change [XyzzObsStepClass.mk 0x0554#32
        (classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i) + 0#32, 4))) _,
      XyzzObsStepClass.mk 0x0556#32
        (classifyXyzzMemAccess (some (false, modAddr + BitVec.ofNat 32 (4 * i) + 0#32, 4))) _,
      _, _, _, _, _, _, _, _, _, _] = _
    rw [hs0, hm0]; rfl
  rw [hobs] at hstep
  have hEs : (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (src.toNat / 4 + i) := by rw [hs0, hsEx.2.2, h4i]
  have hEm : (modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (modAddr.toNat / 4 + i) := by rw [hm0, hmEx.2.2, h4i]
  refine ⟨_, hstep, ?_, (rfl : r1 = r1), (rfl : r2 = r2), (rfl : r5 = r5), (rfl : r10 = r10),
    (rfl : r11 = r11), (rfl : r26 = r26), (rfl : r27 = r27),
    ?_, ?_, ?_, ?_, ?_, ⟨(rfl : f1 = f1), (rfl : f2 = f2), (rfl : f3 = f3)⟩, (rfl : m0 = m0)⟩
  · rw [exec_bne_pc, hpc11, show (0x056e#32 + 0xffffffe6#32) &&& ~~~1#32 = 0x0554#32 by decide,
      show (0x056e#32 + 2#32) &&& ~~~1#32 = 0x0570#32 by decide]
    exact bne8_pc hi
  · change (if m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) - bin <
        m0 ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) then 1#32 else 0#32) +
      (if m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) < bin
        then 1#32 else 0#32) = _
    rw [hEs, hEm]
  · change BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = _
    rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  · exact bv32_add4_ofNat modAddr i
  · exact bv32_add4_ofNat src i
  · change (({ entries := acc, lastRead := f0l } : BioFifo).push
      (m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) - bin -
        m0 ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10))).entries = _
    simp only [BioFifo.push, hwr, ↓reduceIte, hEs, hEm]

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
  have hsp : clks = clks.take 9 ++ [clks[9]'(by omega)] := by
    have h := (List.take_append_drop 9 clks).symm
    rwa [xyzz_drop_split1 clks 9 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
  have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
  have hd0 : dst + BitVec.ofNat 32 (4 * i) + 0#32 = dst + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have hs0 : src + BitVec.ofNat 32 (4 * i) + 0#32 = src + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have hloD : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x057e#32 at hpc; change r8 = mask at hx8; change r9 = BitVec.ofNat 32 (8 - i) at hx9
  change r11 = src + BitVec.ofNat 32 (4 * i) at hx11
  change r15 = dst + BitVec.ofNat 32 (4 * i) at hx15; change f0e = dw :: rem at hf0
  subst pc0 r8 r9 r11 r15 f0e
  let fs0 : XyzzFastState :=
    ⟨0x057e#32, ⟨r1, r2, r3, r4, r5, r6, r7, mask, BitVec.ofNat 32 (8 - i), r10,
      src + BitVec.ofNat 32 (4 * i), r12, r13, r14, dst + BitVec.ofNat 32 (4 * i)⟩,
      r26, r27, m0, ⟨dw :: rem, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x057e csubL2Steps (clks.take 9) fs0 rfl
    (by simp [csubL2Steps, hclks]) rfl csubL2_chk
    ⟨⟨by change (src + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000; rw [hs0]; exact hsEx.1,
      by change (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2
         rw [hs0]; exact hsEx.2.1⟩, rfl, trivial, trivial, trivial,
      ⟨by change 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat; rw [hd0]; exact hloD,
       by change (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000; rw [hd0]; exact hdEx.1,
       by change (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2
          rw [hd0]; exact hdEx.2.1⟩,
      trivial, trivial, trivial, trivial⟩
  have hpc9 : (execXyzzBlock0 csubL2Steps fs0).pc = 0x0590#32 :=
    execBlk_pc csubL2Steps 0x057e fs0 rfl (by decide) (by decide)
  have hstep := hblk.trans (xyzzRun_step1 0x0590 2 (.bne .x9 .x0 0xffffffee#32)
    (clks[9]'(by omega)) _ hpc9 csubL2_bne_chk (fun _ _ _ h => by cases h) trivial)
  rw [← hsp] at hstep
  have hobs : blockObs0 0x057e csubL2Steps fs0 ++
      [fastOpObs 0x0590#32 (.bne .x9 .x0 0xffffffee#32) (execXyzzBlock0 csubL2Steps fs0)] =
      csubL2IterObs dst src i := by
    change [XyzzObsStepClass.mk 0x057e#32
        (classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i) + 0#32, 4))) _,
      _, _, _, _,
      XyzzObsStepClass.mk 0x0588#32 (.exact true (dst + BitVec.ofNat 32 (4 * i) + 0#32) 4) _,
      _, _, _, _] = _
    rw [hs0, hd0]; rfl
  rw [hobs] at hstep
  have hEs : (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (src.toNat / 4 + i) := by rw [hs0, hsEx.2.2, h4i]
  have hEd : (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (dst.toNat / 4 + i) := by rw [hd0, hdEx.2.2, h4i]
  refine ⟨_, hstep, ?_, (rfl : r1 = r1), (rfl : r2 = r2), (rfl : r10 = r10), (rfl : mask = mask),
    (rfl : r26 = r26), (rfl : r27 = r27), ?_, ?_, ?_, rfl,
    ⟨(rfl : f1 = f1), (rfl : f2 = f2), (rfl : f3 = f3)⟩, ?_⟩
  · rw [exec_bne_pc, hpc9, show (0x0590#32 + 0xffffffee#32) &&& ~~~1#32 = 0x057e#32 by decide,
      show (0x0590#32 + 2#32) &&& ~~~1#32 = 0x0592#32 by decide]
    exact bne8_pc hi
  · change BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = _
    rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  · exact bv32_add4_ofNat src i
  · exact bv32_add4_ofNat dst i
  · funext a
    change (if a == (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 then
        m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) ^^^
          ((dw ^^^ m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)) &&& mask)
      else m0 a) = _
    rw [hEd, hEs, bv32_cmov_mask _ dw mask hmask]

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
    calc clks = cInit ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 4 96, xyzz_drop_cut clks 100 5, xyzz_drop_cut clks 105 80,
          xyzz_drop_split1 clks 185 (by omega),
          show clks.drop (185 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cL1, cMid, cL2, cRet]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x054c#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r12 = modAddr at hmod; change r14 = top at htop; change r1 = ra at hra
  change f0e = [] at hf0
  subst pc0 r10 r11 r12 r14 r1 f0e
  let fs0 : XyzzFastState :=
    ⟨0x054c#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, modAddr, r13, top, r15⟩,
      r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
  have hInit := xyzzRun_block_anyClks 0x054c csubInitSteps cInit fs0 rfl
    (by simp [cInit, csubInitSteps, hclks]) rfl csubInit_chk
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  let fs1 := execXyzzBlock0 csubInitSteps fs0
  have hL1Len : cL1.length = 8 * 12 := by simp [cL1, hclks]
  have hL1Ind : ∀ k ≤ 8,
      let r := feSubLoopAux (sWs.take k) (mWs.take k) 0#32
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x0554 csubL1Steps ++ [0x056e#32])
          ((List.range k).flatMap (csubL1IterObs src modAddr))
          fs1 ((List.range k).flatMap fun i => (cL1.drop (i * 12)).take 12) fsK ∧
        fsK.pc = (if k = 8 then 0x0570#32 else 0x0554#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = r2 ∧ fsK.getR .x5 = top ∧
        fsK.getR .x10 = dst ∧ fsK.getR .x11 = src ∧
        fsK.getR .x26 = r26 ∧ fsK.getR .x27 = r27 ∧
        fsK.getR .x8 = r.2 ∧ fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x12 = modAddr + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x15 = src + BitVec.ofNat 32 (4 * k) ∧
        fsK.f0.entries = r.1 ∧ F123Eq fsK fs0 ∧ fsK.mem = m0 := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1,
        execBlk_pc csubInitSteps 0x054c fs0 rfl (by decide) (by decide),
        rfl, rfl, BitVec.zero_add top, rfl, rfl, rfl, rfl, BitVec.zero_add 0#32,
        BitVec.zero_add 8#32, (BitVec.add_zero modAddr).symm,
        by change 0#32 + src = src + 0#32; rw [BitVec.zero_add, BitVec.add_zero],
        rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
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
        rw [hMm]; exact (fsReadWords_getElem fs0 (src.toNat / 4) 8 m (by omega)).symm
      have hmAt : fsM.mem (BitVec.ofNat 10 (modAddr.toNat / 4 + m)) =
          mWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs0 (modAddr.toNat / 4) 8 m (by omega)).symm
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
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs0 (src.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs0
      (modAddr.toNat / 4) 8))] at h8r8 h8f0
  have hsubSpec := feSubLoopAux_spec sWs mWs 0#32
    ((fsReadWords_length ..).trans (fsReadWords_length ..).symm) (by decide)
  dsimp only at hsubSpec; rw [fsReadWords_length] at hsubSpec
  have hbr := feSub_borrow_iff_lt (xWs := sWs) (mWs := mWs)
    (fsReadWords_length ..) (fsReadWords_length ..)
  dsimp only at hbr
  let diffWs := (feSubLoopAux sWs mWs 0#32).1
  let b8 := (feSubLoopAux sWs mWs 0#32).2
  let mask : BitVec 32 := if top = 0#32 ∧ b8 = 1#32 then 0#32 else 0xffffffff#32
  have hmask01 : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    by_cases h : top = 0#32 ∧ b8 = 1#32 <;> simp [mask, h]
  rcases fs8 with ⟨pc8, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, ⟨qf0e, qf0l⟩, qf1, qf2, qf3⟩
  have hpc8' : pc8 = 0x0570#32 := by simpa using h8pc
  change q1 = ra at h8r1; change q2 = r2 at h8r2; change q5 = top at h8r5
  change q10 = dst at h8r10; change q11 = src at h8r11; change q26 = r26 at h8r26
  change q27 = r27 at h8r27; change q8 = b8 at h8r8; change qf0e = diffWs at h8f0
  change mq = m0 at h8m
  subst pc8 q1 q2 q5 q10 q11 q26 q27 q8 qf0e mq
  let fs8' : XyzzFastState :=
    ⟨0x0570#32, ⟨ra, r2, q3, q4, top, q6, q7, b8, q9, dst, src, q12, q13, q14, q15⟩,
      r26, r27, m0, ⟨diffWs, qf0l⟩, qf1, qf2, qf3⟩
  have hMid := xyzzRun_block_anyClks 0x0570 csubMidSteps cMid fs8' rfl
    (by simp [cMid, csubMidSteps, hclks]) rfl csubMid_chk
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  let fsM := execXyzzBlock0 csubMidSteps fs8'
  have hMaskEq : BitVec.sshiftRight (top - b8) 31 ^^^ 0xffffffff#32 = mask := by
    rcases htop01 with rfl | rfl <;> rcases hbr.2 with ⟨_, hb0, _⟩ | ⟨_, hb1⟩
    · simp only [mask, b8, hb0]; decide
    · simp only [mask, b8, hb1]; decide
    · simp only [mask, b8, hb0]; decide
    · simp only [mask, b8, hb1]; decide
  have hL2Len : cL2.length = 8 * 10 := by simp [cL2, hclks]
  let outWs := if mask = 0#32 then sWs else diffWs
  have hL2Ind : ∀ k ≤ 8,
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x057e csubL2Steps ++ [0x0590#32])
          ((List.range k).flatMap (csubL2IterObs dst src))
          fsM ((List.range k).flatMap fun i => (cL2.drop (i * 10)).take 10) fsK ∧
        fsK.pc = (if k = 8 then 0x0592#32 else 0x057e#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = r2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x8 = mask ∧ fsK.getR .x26 = r26 ∧ fsK.getR .x27 = r27 ∧
        fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x11 = src + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x15 = dst + BitVec.ofNat 32 (4 * k) ∧
        fsK.f0.entries = diffWs.drop k ∧ F123Eq fsK fs0 ∧
        fsK.mem = memWriteWords m0 (dst.toNat / 4) (outWs.take k) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fsM, XyzzRun.refl fsM,
        execBlk_pc csubMidSteps 0x0570 fs8' rfl (by decide) (by decide),
        rfl, rfl, rfl, hMaskEq, rfl, rfl, BitVec.zero_add 8#32, (BitVec.add_zero src).symm,
        by change 0#32 + dst = dst + 0#32; rw [BitVec.zero_add, BitVec.add_zero],
        rfl, h8f123, rfl⟩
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
        exact (fsReadWords_getElem fs0 (src.toNat / 4) 8 m (by omega)).symm
      rw [hsAt, hKm] at hNm
      have houtM : (if mask = 0#32 then sWs[m]'(by rw [fsReadWords_length]; omega) else
          diffWs[m]'(by omega)) = outWs[m]'(by omega) := by dsimp only [outWs]; split <;> rfl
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
  · have hobsI : blockObs0 0x054c csubInitSteps fs0 =
        [{ pc := 0x054c#32, memClass := .none, status := some .stepped },
         { pc := 0x054e#32, memClass := .none, status := some .stepped },
         { pc := 0x0550#32, memClass := .none, status := some .stepped },
         { pc := 0x0552#32, memClass := .none, status := some .stepped }] := rfl
    have hobsM : blockObs0 0x0570 csubMidSteps fs8' =
        [{ pc := 0x0570#32, memClass := .none, status := some .stepped },
         { pc := 0x0574#32, memClass := .none, status := some .stepped },
         { pc := 0x0576#32, memClass := .none, status := some .stepped },
         { pc := 0x057a#32, memClass := .none, status := some .stepped },
         { pc := 0x057c#32, memClass := .none, status := some .stepped }] := rfl
    rw [hobsI, hobsM] at hfull
    simpa [csubCorePcs, csubCoreObs, blockPcs] using hfull
  · have hmLt : M < 2 ^ 256 := by
      have h := xyzzWordsVal_lt mWs; rw [fsReadWords_length] at h; exact h
    rcases htop01 with rfl | rfl
    · have hV : V = xyzzWordsVal sWs := by simp [V]
      rw [hV]
      rcases hbr.2 with ⟨hle, hb0, hval⟩ | ⟨hlt, hb1⟩
      · simp [outWs, diffWs, mask, b8, hb0, M, hle, hval]
      · have hnle : ¬ (M ≤ xyzzWordsVal sWs) := by omega
        simp [outWs, mask, b8, hb1, hnle]
    · have hne01 : ¬ ((1#32 : BitVec 32) = 0#32 ∧ b8 = 1#32) := fun h => absurd h.1 (by decide)
      have hmF : mask = 0xffffffff#32 := by simp only [mask, hne01, ↓reduceIte]
      have h1nat : (1#32 : BitVec 32).toNat = 1 := rfl
      have hV : V = xyzzWordsVal sWs + 2 ^ 256 := by dsimp only [V]; rw [h1nat, Nat.one_mul]
      have hbound' : xyzzWordsVal sWs + 2 ^ 256 < 2 * M := by
        have h := hbound; rwa [h1nat, Nat.one_mul] at h
      have hMleV : M ≤ V := by
        rw [hV]; exact Nat.le_trans (Nat.le_of_lt hmLt) (Nat.le_add_left _ _)
      have hlt : xyzzWordsVal sWs < M := by
        have h1 : xyzzWordsVal sWs + M < xyzzWordsVal sWs + 2 ^ 256 :=
          Nat.add_lt_add_left hmLt _
        have h2 : xyzzWordsVal sWs + M < M + M :=
          Nat.lt_trans h1 (by simpa [Nat.two_mul] using hbound')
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
      rw [show outWs = diffWs by simp only [outWs, hne, ↓reduceIte]]
      simp only [hMleV, ↓reduceIte]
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
      _ = _ := by rw [xyzz_drop_split1 clks 3 (by omega)]; simp [cJ, cCore]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x0538#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r1 = ra at hra; change f0e = [] at hf0; subst pc0 r10 r11 r1 f0e
  let fs0 : XyzzFastState :=
    ⟨0x0538#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
  have hH := xyzzRun_block_anyClks 0x0538 feFreezeHeadSteps cH fs0 rfl
    (by simp [cH, feFreezeHeadSteps, hclks]) rfl feFreezeHead_chk ⟨trivial, trivial, trivial,
        trivial⟩
  have hpc1 : (execXyzzBlock0 feFreezeHeadSteps fs0).pc = 0x0542#32 :=
    execBlk_pc feFreezeHeadSteps 0x0538 fs0 rfl (by decide) (by decide)
  have hJ := xyzzRun_step1 0x0542 2 (.jal .x0 10#32) cJ _ hpc1 feFreeze_j_chk
    (fun _ _ _ h => by cases h) trivial
  let fs2 := execXyzzOp cJ (.jal .x0 10#32) 2 (execXyzzBlock0 feFreezeHeadSteps fs0)
  have hsLt256 : xyzzWordsVal sWs < 2 ^ 256 := by
    have h := xyzzWordsVal_lt sWs; rwa [fsReadWords_length] at h
  have hfs2mEq : fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8 = roConstPWords := hconstP
  have hbound2 : xyzzWordsVal (fsReadWords fs2 (src.toNat / 4) 8) +
      (0#32 : BitVec 32).toNat * 2 ^ 256 <
      2 * xyzzWordsVal (fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8) := by
    change xyzzWordsVal sWs + 0 * 2 ^ 256 <
      2 * xyzzWordsVal (fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8)
    rw [hfs2mEq, roConst_values_cert.1]
    simpa using Nat.lt_trans hsLt256 pow256_lt_two_p256
  obtain ⟨fs', outWs, hCore, houtLen, hval, hpc', hr1', hr2', hr10', hr26', hr27', hf0', hf123',
    hm'⟩ :=
    xyzz_csub_core_spec (fs := fs2) (dst := dst) (src := src) (modAddr := 0x0a6c#32) (top := 0#32)
      (ra := ra) (clks := cCore)
      (by rw [exec_jal_pc, hpc1]; decide)
      rfl rfl (by change (1#32 <<< 12) + 0xfffffa6c#32 = 0x0a6c#32; decide)
      (BitVec.zero_add 0#32) (Or.inl rfl) rfl rfl hdAl hdLo hdHi hsAl hsHi
      (by decide) (by decide) halias hbound2 hret (by simp [cCore, hclks])
  have hfull := (hH.trans hJ).trans hCore; rw [← hSplit] at hfull
  have hmVal : xyzzWordsVal (fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8) = p256 := by
    rw [hfs2mEq]; exact roConst_values_cert.1
  rw [hmVal] at hval
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hval
  have hmod : xyzzWordsVal outWs = xyzzWordsVal sWs % p256 :=
    hval.trans (nat_sub_ite_eq_mod (Nat.lt_trans hsLt256 pow256_lt_two_p256))
  have h2m : fs2.mem = m0 := rfl
  have h2r2 : fs2.getR .x2 = r2 := rfl; have h2r26 : fs2.getR .x26 = r26 := rfl
  have h2r27 : fs2.getR .x27 = r27 := rfl
  have h2f1 : fs2.f1 = f1 := rfl; have h2f2 : fs2.f2 = f2 := rfl; have h2f3 : fs2.f3 = f3 := rfl
  rw [h2m] at hm'; dsimp only [F123Eq] at hf123'; rw [h2f1, h2f2, h2f3] at hf123'
  refine ⟨fs', outWs, ?_, houtLen, hmod, hmod ▸ Nat.mod_lt _ p256_pos, hpc', hr1',
    hr2'.trans h2r2, hr10', hr26'.trans h2r26, hr27'.trans h2r27, hf0', hf123', hm'⟩
  have hobsH : blockObs0 0x0538 feFreezeHeadSteps fs0 =
      [{ pc := 0x0538#32, memClass := .none, status := some .stepped },
       { pc := 0x053a#32, memClass := .none, status := some .stepped },
       { pc := 0x053e#32, memClass := .none, status := some .stepped }] := rfl
  have hobsJ : fastOpObs 0x0542#32 (.jal .x0 10#32) (execXyzzBlock0 feFreezeHeadSteps fs0) =
      { pc := 0x0542#32, memClass := .none, status := some .stepped } := rfl
  rw [hobsH, hobsJ] at hfull
  simpa [feFreezePcs, feFreezeObs, blockPcs] using hfull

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
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x0544#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r14 = top at htop; change r1 = ra at hra; change f0e = [] at hf0
  subst pc0 r10 r11 r14 r1 f0e
  let fs0 : XyzzFastState :=
    ⟨0x0544#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, top, r15⟩,
      r26, r27, m0, ⟨[], f0l⟩, f1, f2, f3⟩
  have hH := xyzzRun_block_anyClks 0x0544 csubNHeadSteps cH fs0 rfl
    (by simp [cH, csubNHeadSteps, hclks]) rfl csubNHead_chk ⟨trivial, trivial, trivial⟩
  let fs1 := execXyzzBlock0 csubNHeadSteps fs0
  have hmEq : fsReadWords fs1 ((0x0a8c#32).toNat / 4) 8 = roConstNWords := hconstN
  have hbound1 : xyzzWordsVal (fsReadWords fs1 (src.toNat / 4) 8) + top.toNat * 2 ^ 256 <
      2 * xyzzWordsVal (fsReadWords fs1 ((0x0a8c#32).toNat / 4) 8) := by
    rw [hmEq, roConst_values_cert.2.1]; exact hbound
  obtain ⟨fs', outWs, hCore, houtLen, hval, hpc', hr1', hr2', hr10', hr26', hr27', hf0', hf123',
    hm'⟩ :=
    xyzz_csub_core_spec (fs := fs1) (dst := dst) (src := src) (modAddr := 0x0a8c#32) (top := top)
      (ra := ra) (clks := cCore)
      (execBlk_pc csubNHeadSteps 0x0544 fs0 rfl (by decide) (by decide))
      rfl rfl (by change (1#32 <<< 12) + 0xfffffa8c#32 = 0x0a8c#32; decide)
      rfl htop01 rfl rfl hdAl hdLo hdHi hsAl hsHi
      (by decide) (by decide) halias hbound1 hret (by simp [cCore, hclks])
  have hfull := hH.trans hCore; rw [← hSplit] at hfull
  rw [hmEq, roConst_values_cert.2.1] at hval
  have hmod : xyzzWordsVal outWs = V % n256 := hval.trans (nat_sub_ite_eq_mod hbound)
  have h1m : fs1.mem = m0 := rfl
  have h1r2 : fs1.getR .x2 = r2 := rfl; have h1r26 : fs1.getR .x26 = r26 := rfl
  have h1r27 : fs1.getR .x27 = r27 := rfl
  have h1f1 : fs1.f1 = f1 := rfl; have h1f2 : fs1.f2 = f2 := rfl; have h1f3 : fs1.f3 = f3 := rfl
  rw [h1m] at hm'; dsimp only [F123Eq] at hf123'; rw [h1f1, h1f2, h1f3] at hf123'
  refine ⟨fs', outWs, ?_, houtLen, hmod, hmod ▸ Nat.mod_lt _ n256_pos, hpc', hr1',
    hr2'.trans h1r2, hr10', hr26'.trans h1r26, hr27'.trans h1r27, hf0', hf123', hm'⟩
  have hobsH : blockObs0 0x0544 csubNHeadSteps fs0 =
      [{ pc := 0x0544#32, memClass := .none, status := some .stepped },
       { pc := 0x0548#32, memClass := .none, status := some .stepped }] := rfl
  rw [hobsH] at hfull
  simpa [csubNPcs, csubNObs, blockPcs] using hfull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
