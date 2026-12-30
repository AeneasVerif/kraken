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
      show (BitVec.allOnes 32 = 0#32) = false from by decide, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem feSub_exact_of_le {mWs xWs : List (BitVec 32)}
    (hm : mWs.length = 8) (hx : xWs.length = 8) (hle : xyzzWordsVal xWs ≤ xyzzWordsVal mWs) :
    let r := feSubLoopAux mWs xWs 0#32
    r.1.length = 8 ∧ r.2 = 0#32 ∧ xyzzWordsVal r.1 = xyzzWordsVal mWs - xyzzWordsVal xWs := by
  have hspec := feSubLoopAux_spec mWs xWs 0#32 (hm.trans hx.symm) (by decide)
  dsimp only at hspec; rw [hm] at hspec
  have hrLt : xyzzWordsVal (feSubLoopAux mWs xWs 0#32).1 < 2 ^ 256 := by
    have := xyzzWordsVal_lt (feSubLoopAux mWs xWs 0#32).1; rwa [hspec.1] at this
  have hmLt : xyzzWordsVal mWs < 2 ^ 256 := by
    have := xyzzWordsVal_lt mWs; rwa [hm] at this
  have h1 := hspec.2.2; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at h1
  have hbr0 : (feSubLoopAux mWs xWs 0#32).2.toNat = 0 := by omega
  exact ⟨hspec.1, BitVec.eq_of_toNat_eq hbr0, by rw [hbr0] at h1; omega⟩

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
    have := xyzzWordsVal_lt (feSubLoopAux xWs mWs 0#32).1; rwa [hspec.1] at this
  have hxLt : xyzzWordsVal xWs < 2 ^ 256 := by have := xyzzWordsVal_lt xWs; rwa [hx] at this
  have hmLt : xyzzWordsVal mWs < 2 ^ 256 := by have := xyzzWordsVal_lt mWs; rwa [hm] at this
  have h1 := hspec.2.2; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at h1
  refine ⟨hspec.1, ?_⟩
  by_cases hle : xyzzWordsVal mWs ≤ xyzzWordsVal xWs
  · have hb0 : (feSubLoopAux xWs mWs 0#32).2.toNat = 0 := by omega
    exact Or.inl ⟨hle, BitVec.eq_of_toNat_eq hb0, by rw [hb0] at h1; omega⟩
  · have hb1 : (feSubLoopAux xWs mWs 0#32).2.toNat = 1 := by omega
    exact Or.inr ⟨by omega, BitVec.eq_of_toNat_eq hb1⟩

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
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases i with
      | zero =>
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
        have hm : (pc + sz) % 2 ^ 32 % 2 = 0 := by rcases hsz with rfl | rfl <;> omega
        rw [hm]; rfl
      | succ k =>
        have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
            Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
            (Nat.le_self_pow (Nat.succ_ne_zero k) 2))]
          rfl
        simp [h1]
    have hpc1 : (execXyzzOp 0#30 fop sz fs).pc = BitVec.ofNat 32 (pc + sz) := by
      cases fop <;> (try exact absurd hstr Bool.false_ne_true) <;>
        (change (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = _; rw [hpc, hmask])
    have hrec := execBlk_pc rest (pc + sz) (execXyzzOp 0#30 fop sz fs) hpc1
      (by rcases hsz with rfl | rfl <;> omega) hrest
    change (execXyzzBlock0 rest (execXyzzOp 0#30 fop sz fs)).pc = _
    rw [hrec, List.map_cons, List.sum_cons, Nat.add_assoc]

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
  have hsp : clks = clks.take 15 ++ [clks[15]'(by omega)] := by
    have h := (List.take_append_drop 15 clks).symm
    rwa [xyzz_drop_split1 clks 15 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
  have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
  have hmEx := bv32_aligned_extract hmAl (off := 4 * i) (by omega) (by omega)
  have hd0 : dst + BitVec.ofNat 32 (4 * i) + 0#32 = dst + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have hs0 : src + BitVec.ofNat 32 (4 * i) + 0#32 = src + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have hm0 : modAddr + BitVec.ofNat 32 (4 * i) + 0#32 = modAddr + BitVec.ofNat 32 (4 * i) :=
    BitVec.add_zero _
  have hloD : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0510#32 at hpc; change r6 = BitVec.ofNat 32 (8 - i) at hx6; change r8 = bin at hx8
  change r9 = mask at hx9; change r11 = src + BitVec.ofNat 32 (4 * i) at hx11
  change r12 = modAddr + BitVec.ofNat 32 (4 * i) at hx12
  change r15 = dst + BitVec.ofNat 32 (4 * i) at hx15
  subst pc0 r6 r8 r9 r11 r12 r15
  let fs0 : XyzzFastState :=
    ⟨0x0510#32, ⟨r1, r2, r3, r4, r5, BitVec.ofNat 32 (8 - i), r7, bin, mask, r10,
      src + BitVec.ofNat 32 (4 * i), modAddr + BitVec.ofNat 32 (4 * i), r13, r14,
      dst + BitVec.ofNat 32 (4 * i)⟩, r26, r27, m0, f0, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x0510 cnegBodySteps (clks.take 15) fs0 rfl
    (by simp [cnegBodySteps, hclks]) rfl cnegBody_chk (by
      change ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
          (modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
        ((src + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
          (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
        True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
        (0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat ∧
          (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
          (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
        True ∧ True ∧ True
      rw [hm0, hs0, hd0]
      exact ⟨⟨hmEx.1, hmEx.2.1⟩, ⟨hsEx.1, hsEx.2.1⟩, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, ⟨hloD, hdEx.1, hdEx.2.1⟩, trivial, trivial,
        trivial⟩)
  have hpc15 : (execXyzzBlock0 cnegBodySteps fs0).pc = 0x0532#32 :=
    execBlk_pc cnegBodySteps 0x0510 fs0 rfl (by decide) (by decide)
  have hstep := hblk.trans (xyzzRun_step1 0x0532 4 (.bne .x6 .x0 0xffffffde#32)
    (clks[15]'(by omega)) _ hpc15 cneg_bne_chk (fun _ _ _ h => by cases h) trivial)
  rw [← hsp] at hstep
  have hobs : blockObs0 0x0510 cnegBodySteps fs0 ++
      [fastOpObs 0x0532#32 (.bne .x6 .x0 0xffffffde#32) (execXyzzBlock0 cnegBodySteps fs0)] =
      cnegIterObs dst src modAddr i := by
    change [XyzzObsStepClass.mk 0x0510#32
        (classifyXyzzMemAccess (some (false, modAddr + BitVec.ofNat 32 (4 * i) + 0#32, 4))) _,
      XyzzObsStepClass.mk 0x0512#32
        (classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i) + 0#32, 4))) _,
      _, _, _, _, _, _, _, _, _, _,
      XyzzObsStepClass.mk 0x052c#32 (.exact true (dst + BitVec.ofNat 32 (4 * i) + 0#32) 4) _,
      _, _, _] = _
    rw [hm0, hs0, hd0]; rfl
  rw [hobs] at hstep
  have hEm : (modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (modAddr.toNat / 4 + i) := by rw [hm0, hmEx.2.2, h4i]
  have hEs : (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (src.toNat / 4 + i) := by rw [hs0, hsEx.2.2, h4i]
  have hEd : (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (dst.toNat / 4 + i) := by rw [hd0, hdEx.2.2, h4i]
  refine ⟨_, hstep, ?_, (rfl : r1 = r1), (rfl : r2 = r2), (rfl : r10 = r10), (rfl : mask = mask),
    (rfl : r26 = r26), (rfl : r27 = r27), ?_, ?_, ?_, ?_, ?_,
    ⟨(rfl : f0 = f0), (rfl : f1 = f1), (rfl : f2 = f2), (rfl : f3 = f3)⟩, ?_⟩
  · rw [exec_bne_pc, hpc15, show (0x0532#32 + 0xffffffde#32) &&& ~~~1#32 = 0x0510#32 by decide,
      show (0x0532#32 + 4#32) &&& ~~~1#32 = 0x0536#32 by decide]
    exact bne8_pc hi
  · change BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = _
    rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  · change (if m0 ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) - bin <
        m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) then 1#32 else 0#32) +
      (if m0 ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) < bin
        then 1#32 else 0#32) = _
    rw [hEm, hEs]
  · exact bv32_add4_ofNat src i
  · exact bv32_add4_ofNat modAddr i
  · exact bv32_add4_ofNat dst i
  · funext a
    change (if a == (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 then
        m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) ^^^
          ((m0 ((modAddr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) - bin -
            m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) ^^^
            m0 ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)) &&& mask)
      else m0 a) = _
    rw [hEd, hEs, hEm, bv32_cmov_mask _ _ mask hmask]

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
    calc clks = cInit ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 3 128, xyzz_drop_split1 clks 131 (by omega),
          show clks.drop (131 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cLp, cRet]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x050a#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r12 = modAddr at hmod; change r9 = mask at hmk; change r1 = ra at hra
  subst pc0 r10 r11 r12 r9 r1
  let fs0 : XyzzFastState :=
    ⟨0x050a#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, mask, dst, src, modAddr, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  have hInit := xyzzRun_block_anyClks 0x050a cnegInitSteps cInit fs0 rfl
    (by simp [cInit, cnegInitSteps, hclks]) rfl cnegInit_chk ⟨trivial, trivial, trivial, trivial⟩
  let fs1 := execXyzzBlock0 cnegInitSteps fs0
  have hLpLen : cLp.length = 8 * 16 := by simp [cLp, hclks]
  have hLpInd : ∀ k ≤ 8,
      let r := feSubLoopAux (mWs.take k) (sWs.take k) 0#32
      let wPref := if mask = 0#32 then sWs.take k else r.1
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x0510 cnegBodySteps ++ [0x0532#32])
          ((List.range k).flatMap (cnegIterObs dst src modAddr))
          fs1 ((List.range k).flatMap fun i => (cLp.drop (i * 16)).take 16) fsK ∧
        fsK.pc = (if k = 8 then 0x0536#32 else 0x0510#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = r2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x9 = mask ∧ fsK.getR .x26 = r26 ∧ fsK.getR .x27 = r27 ∧
        fsK.getR .x6 = BitVec.ofNat 32 (8 - k) ∧ fsK.getR .x8 = r.2 ∧
        fsK.getR .x11 = src + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x12 = modAddr + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x15 = dst + BitVec.ofNat 32 (4 * k) ∧
        FifosEq fsK fs0 ∧ fsK.mem = memWriteWords m0 (dst.toNat / 4) wPref := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1, execBlk_pc cnegInitSteps 0x050a fs0 rfl (by decide) (by decide),
        rfl, rfl, rfl, rfl, rfl, rfl, BitVec.zero_add 8#32, BitVec.zero_add 0#32,
        (BitVec.add_zero src).symm, (BitVec.add_zero modAddr).symm,
        by change 0#32 + dst = dst + 0#32; rw [BitVec.zero_add, BitVec.add_zero],
        ⟨rfl, rfl, rfl, rfl⟩, by split <;> rfl⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr1, hMr2, hMr10, hMr9, hMr26, hMr27, hMr6, hMr8, hMr11, hMr12,
        hMr15, hMf, hMm⟩ := ih (by omega)
      have hmLen : (mWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hsLen : (sWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hrLen : (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).1.length = m := by
        have := (feSubLoopAux_spec (mWs.take m) (sWs.take m) 0#32 (by omega) (by decide)).1; omega
      have hwLen : (if mask = 0#32 then sWs.take m else
          (feSubLoopAux (mWs.take m) (sWs.take m) 0#32).1).length = m := by split <;> assumption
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
        exact (fsReadWords_getElem fs0 (modAddr.toNat / 4) 8 m (by omega)).symm
      have hsAt : fsM.mem (BitVec.ofNat 10 (src.toNat / 4 + m)) =
          sWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm, memWriteWords_out (by omega) (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src.toNat / 4 + m < 1024)]
          rcases halias with rfl | h | h <;> omega)]
        exact (fsReadWords_getElem fs0 (src.toNat / 4) 8 m (by omega)).symm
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
          List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ, hNm, hMm]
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
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs0 (modAddr.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs0 (src.toNat / 4) 8))] at h8m
  have hRet := xyzzRun_ret_eq (clk := cRet) (by simpa using h8pc) h8r1 hret.1 hret.2.1 hret.2.2
    cneg_ret_chk
  have hfull := (hInit.trans hLpRun).trans hRet
  rw [← hSplit] at hfull
  refine ⟨{ fs8 with pc := ra }, ?_, rfl, h8r1, h8r2, h8r10, h8r9, h8r26, h8r27, h8f, h8m⟩
  have hobsI : blockObs0 0x050a cnegInitSteps fs0 =
      [{ pc := 0x050a#32, memClass := .none, status := some .stepped },
       { pc := 0x050c#32, memClass := .none, status := some .stepped },
       { pc := 0x050e#32, memClass := .none, status := some .stepped }] := rfl
  rw [hobsI] at hfull
  simpa [cnegCorePcs, cnegCoreObs, blockPcs] using hfull

theorem bv32_and_not1_even {x : BitVec 32} (h : x.toNat % 2 = 0) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero => simp only [BitVec.getLsbD, Nat.testBit_zero, h]; rfl
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
        (Nat.le_self_pow (Nat.succ_ne_zero k) 2))]
      rfl
    simp [h1]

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
  let cH := clks.take 3; let cJ := clks[3]'(by omega); let cCore := clks.drop 4
  have hSplit : clks = cH ++ [cJ] ++ cCore := by
    calc clks = cH ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = _ := by rw [xyzz_drop_split1 clks 3 (by omega)]; simp [cJ, cCore]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x04f4#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r12 = neg at hneg; change r1 = ra at hra; subst pc0 r10 r11 r12 r1
  let fs0 : XyzzFastState :=
    ⟨0x04f4#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, neg, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  have hH := xyzzRun_block_anyClks 0x04f4 feCnegPHeadSteps cH fs0 rfl
    (by simp [cH, feCnegPHeadSteps, hclks]) rfl feCnegPHead_chk ⟨trivial, trivial, trivial, trivial⟩
  have hpc1 : (execXyzzBlock0 feCnegPHeadSteps fs0).pc = 0x0500#32 :=
    execBlk_pc feCnegPHeadSteps 0x04f4 fs0 rfl (by decide) (by decide)
  have hJ := xyzzRun_step1 0x0500 2 (.jal .x0 10#32) cJ _ hpc1 feCnegP_j_chk
    (fun _ _ _ h => by cases h) trivial
  let fs2 := execXyzzOp cJ (.jal .x0 10#32) 2 (execXyzzBlock0 feCnegPHeadSteps fs0)
  let mask := 0#32 - neg
  have hmask01 : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    rcases hneg01 with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  obtain ⟨fs', hCore, hpc', hr1', hr2', hr10', _, hr26', hr27', hf', hm'⟩ :=
    xyzz_cneg_core_spec (fs := fs2) (dst := dst) (src := src) (modAddr := 0x0a6c#32) (mask := mask)
      (ra := ra) (clks := cCore)
      (by rw [exec_jal_pc, hpc1]; decide)
      rfl rfl (by change (1#32 <<< 12) + 0xfffffa6c#32 = 0x0a6c#32; decide)
      rfl rfl hmask01 hdAl hdLo hdHi hsAl hsHi (by decide) (by decide)
      halias hret (by simp [cCore, hclks])
  have hfull := (hH.trans hJ).trans hCore
  rw [← hSplit] at hfull
  have hmEq : fsReadWords fs2 ((0x0a6c#32).toNat / 4) 8 = roConstPWords := hconstP
  have hsub := feSub_exact_of_le roConst_lengths.1 (fsReadWords_length ..)
    (by rw [roConst_values_cert.1]; exact hle)
  rw [roConst_values_cert.1] at hsub
  have h2m : fs2.mem = m0 := rfl
  have h2f0 : fs2.f0 = f0 := rfl; have h2f1 : fs2.f1 = f1 := rfl
  have h2f2 : fs2.f2 = f2 := rfl; have h2f3 : fs2.f3 = f3 := rfl
  rw [hmEq, h2m] at hm'; dsimp only [FifosEq] at hf'; rw [h2f0, h2f1, h2f2, h2f3] at hf'
  refine ⟨fs', if mask = 0#32 then sWs else (feSubLoopAux roConstPWords sWs 0#32).1, ?_,
    by split <;> first | exact fsReadWords_length .. | exact hsub.1, ?_,
    hpc', hr1', hr2'.trans (rfl : fs2.getR .x2 = r2), hr10',
    hr26'.trans (rfl : fs2.getR .x26 = r26), hr27'.trans (rfl : fs2.getR .x27 = r27),
    hf', hm'⟩
  · have hobsH : blockObs0 0x04f4 feCnegPHeadSteps fs0 =
        [{ pc := 0x04f4#32, memClass := .none, status := some .stepped },
         { pc := 0x04f8#32, memClass := .none, status := some .stepped },
         { pc := 0x04fc#32, memClass := .none, status := some .stepped }] := rfl
    have hobsJ : fastOpObs 0x0500#32 (.jal .x0 10#32) (execXyzzBlock0 feCnegPHeadSteps fs0) =
        { pc := 0x0500#32, memClass := .none, status := some .stepped } := rfl
    rw [hobsH, hobsJ] at hfull
    simpa [feCnegPPcs, feCnegPObs, blockPcs] using hfull
  · rcases hneg01 with rfl | rfl
    · simp [mask]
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
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0502#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r9 = mask at hmk; change r1 = ra at hra; subst pc0 r10 r11 r9 r1
  let fs0 : XyzzFastState :=
    ⟨0x0502#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, mask, dst, src, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  have hH := xyzzRun_block_anyClks 0x0502 cnegNHeadSteps cH fs0 rfl
    (by simp [cH, cnegNHeadSteps, hclks]) rfl cnegNHead_chk ⟨trivial, trivial, trivial⟩
  let fs1 := execXyzzBlock0 cnegNHeadSteps fs0
  obtain ⟨fs', hCore, hpc', hr1', hr2', hr10', _, hr26', hr27', hf', hm'⟩ :=
    xyzz_cneg_core_spec (fs := fs1) (dst := dst) (src := src) (modAddr := 0x0a8c#32) (mask := mask)
      (ra := ra) (clks := cCore)
      (execBlk_pc cnegNHeadSteps 0x0502 fs0 rfl (by decide) (by decide))
      rfl rfl (by change (1#32 <<< 12) + 0xfffffa8c#32 = 0x0a8c#32; decide)
      rfl rfl hmask hdAl hdLo hdHi hsAl hsHi (by decide) (by decide)
      halias hret (by simp [cCore, hclks])
  have hfull := hH.trans hCore; rw [← hSplit] at hfull
  have hmEq : fsReadWords fs1 ((0x0a8c#32).toNat / 4) 8 = roConstNWords := by
    have h1m : fs1.mem = m0 := rfl
    change fsReadWords fs1 675 8 = roConstNWords
    rw [fsReadWords_congr (fs₂ := fs0) fun k _ => congrFun h1m _]; exact hconstN
  have hsEq : fsReadWords fs1 (src.toNat / 4) 8 = sWs := by
    have h1m : fs1.mem = m0 := rfl
    exact fsReadWords_congr fun k _ => congrFun h1m _
  have hsub := feSub_exact_of_le roConst_lengths.2.1 (fsReadWords_length ..)
    (by rw [roConst_values_cert.2.1]; exact hle)
  rw [roConst_values_cert.2.1] at hsub
  have h1m : fs1.mem = m0 := rfl
  have h1r2 : fs1.getR .x2 = r2 := rfl
  have h1r26 : fs1.getR .x26 = r26 := rfl
  have h1r27 : fs1.getR .x27 = r27 := rfl
  have h1f0 : fs1.f0 = f0 := rfl; have h1f1 : fs1.f1 = f1 := rfl
  have h1f2 : fs1.f2 = f2 := rfl; have h1f3 : fs1.f3 = f3 := rfl
  rw [hmEq, hsEq, h1m] at hm'; dsimp only [FifosEq] at hf'; rw [h1f0, h1f1, h1f2, h1f3] at hf'
  refine ⟨fs', if mask = 0#32 then sWs else (feSubLoopAux roConstNWords sWs 0#32).1, ?_,
    by split <;> first | exact fsReadWords_length .. | exact hsub.1, ?_,
    hpc', hr1', hr2'.trans h1r2, hr10', hr26'.trans h1r26, hr27'.trans h1r27, hf', hm'⟩
  · have hobsH : blockObs0 0x0502 cnegNHeadSteps fs0 =
        [{ pc := 0x0502#32, memClass := .none, status := some .stepped },
         { pc := 0x0506#32, memClass := .none, status := some .stepped }] := rfl
    rw [hobsH] at hfull
    simpa [cnegNPcs, cnegNObs, blockPcs] using hfull
  · by_cases hm : mask = 0#32
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]; exact hsub.2.2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
