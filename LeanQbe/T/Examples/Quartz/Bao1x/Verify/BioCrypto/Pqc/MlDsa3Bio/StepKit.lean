/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.SubrLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 3-BIO ML-DSA Sub-Image Decode & Pure `CoreIoExec` Step Kit (`Pqc.MlDsa3Bio.StepKit`)

Shared machine-code stepping infrastructure across ALL **15** Baochip-1x 3-BIO ML-DSA binaries:
1. `mldsa3Bio_codeMatchesImage`: `ImemMatchesImage → bioCodeMatchesImage` for every binary in
   `allMlDsa3BioImages`.
2. `bioFetchHalf_of_code`, `bioFetchWord32_of_code`, `bioDecode_of_code`: O(subr) instruction
   fetch/decode directly from certified `SubImageAt` slices.
3. `bioCodeMatchesImage_writeWord_disjoint` & `bioCodeMatchesImage_of_imem_eq`: IMEM framing
   for both stack writes (`lane3_v5`, `w5_dz3`, `w5_fused`) and self-DMA overlay writes
   (`w5_ovl3_c{0,1,2}` writing `[0..16)` while executing from `0x0fc0`).
4. 1-step `CoreIoExec` rules for pure RV32IMC instructions (`JAL`, `JALR x0`, `ADDI`, `LUI`,
   `ANDI`, `SRLI`, `SUB`, `BEQ`/`BNE`), avoiding chained `RegFile.set` and keeping every step
   linear-time.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Generic `ImemMatchesImage` → `bioCodeMatchesImage` → `bioDecode` (ALL 15 Binaries) -/

theorem vec4_get_set_eq {α : Type} (v : Vec4 α) (i : CoreId) (x : α) :
    (v.set i x).get i = x := by
  cases v
  rcases coreId_four_cases i with rfl | rfl | rfl | rfl <;> rfl

private theorem packHalfwords_eq_bioHalfwords (hs : List (BitVec 16)) (hev : hs.length % 2 = 0) :
    packHalfwordsToWords32 hs = bioHalfwordsToWords hs := by
  match hs with
  | [] => rfl
  | [_] => simp at hev
  | lo :: hi :: rest =>
    simp only [packHalfwordsToWords32, bioHalfwordsToWords]
    congr 1
    exact packHalfwords_eq_bioHalfwords rest (by
      simp at hev
      omega)

private theorem mldsa3Bio_regions_props {img : BioCryptoImage} (hmem : img ∈ allMlDsa3BioImages) :
    regionsHwCount img.textRegions ≤ 2048 ∧ regionsHwCount img.textRegions % 2 = 0 ∧
    img.textHalfwords.length % 2 = 0 := by
  simp only [allMlDsa3BioImages, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide +kernel

/-- `ImemMatchesImage` implies `bioCodeMatchesImage` for EVERY binary in `allMlDsa3BioImages`. -/
theorem mldsa3Bio_codeMatchesImage {img : BioCryptoImage} (hmem : img ∈ allMlDsa3BioImages)
    {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) img) :
    bioCodeMatchesImage cid sh (bioImageTextBytes img) 0#32 := by
  have ⟨hfit, heven, hthEv⟩ := mldsa3Bio_regions_props hmem
  have hpk : packHalfwordsToWords32 img.textHalfwords = bioImageTextWords img :=
    packHalfwords_eq_bioHalfwords img.textHalfwords hthEv
  have hld : BioImemLoaded img (sh.imems.get cid) := by
    intro i hi
    have hi' : i < (imemWordsOfImage img).length := by
      unfold imemWordsOfImage
      rw [hpk, List.length_append]
      omega
    have hr := him i hi'
    unfold imemWordsOfImage at hr
    rw [hr]
    simp only [hpk, List.getElem_append_left hi]
  exact bioCodeMatchesImage_of_imemLoaded cid sh img hfit heven hld

private theorem extract2_of_even_bit1 (pc : BitVec 32) (hev : pc.toNat % 2 = 0) :
    (pc.extractLsb' 0 2).toNat = if pc.getLsbD 1 then 2 else 0 := by
  have hb1 : pc.getLsbD 1 = decide ((pc.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb1]
  simp only [decide_eq_true_eq]
  split <;> wnf_omega

private theorem extract2_succ_of_even_bit1 (pc : BitVec 32) (hev : pc.toNat % 2 = 0)
    (ha : pc.toNat < 0x1000) :
    ((pc + 1#32).extractLsb' 0 2).toNat = if pc.getLsbD 1 then 3 else 1 := by
  have hb1 : pc.getLsbD 1 = decide ((pc.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb1]
  simp only [decide_eq_true_eq]
  split <;> wnf_omega

/-- Fetch a 16-bit halfword directly from `bioCodeMatchesImage cid sh subr subrBase`. -/
theorem bioFetchHalf_of_code {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (hcm : bioCodeMatchesImage cid sh subr subrBase)
    (off : Nat) (heven : (subrBase.toNat + off) % 2 = 0) (hoff : off + 2 ≤ subr.size)
    (hfit : subrBase.toNat + subr.size ≤ 0x1000) :
    bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off) = readU16LE subr off := by
  have h0 := hcm.2.2 (off + 0) (by omega)
  have h1 := hcm.2.2 (off + 1) (by omega)
  have hb0 : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : off % 2 ^ 32 = off := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  have hb1 : (subrBase + BitVec.ofNat 32 (off + 1)) = (subrBase + BitVec.ofNat 32 off) + 1#32 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have hlo : (bioReadByte cid sh (subrBase + BitVec.ofNat 32 off)) =
      (bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off)).extractLsb' 0 8 := by
    have hev : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := hb0 ▸ heven
    unfold bioReadByte bioFetchHalf bioReadHalf
    generalize hpc : subrBase + BitVec.ofNat 32 off = pc at hev ⊢
    rw [extract2_of_even_bit1 pc hev]
    split
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
      grind
  have hhi : (bioReadByte cid sh ((subrBase + BitVec.ofNat 32 off) + 1#32)) =
      (bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off)).extractLsb' 8 8 := by
    have ha : (subrBase + BitVec.ofNat 32 off).toNat < 0x1000 := by omega
    have hev : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := hb0 ▸ heven
    unfold bioReadByte bioFetchHalf bioReadHalf
    generalize hpc : subrBase + BitVec.ofNat 32 off = pc at ha hev ⊢
    have hsameW : bioReadWord32 cid sh (pc + 1#32) = bioReadWord32 cid sh pc := by
      unfold bioReadWord32 routeAddr
      rw [show (pc + 1#32) &&& ~~~3#32 = pc &&& ~~~3#32 by wnf_omega]
    rw [hsameW, extract2_succ_of_even_bit1 pc hev ha]
    split
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
      grind
  rw [Nat.add_zero] at h0
  rw [hb1] at h1
  unfold readU16LE
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · have hEq := congrArg (fun bv : BitVec 8 => bv.getLsbD i) (hlo.symm.trans h0)
    simp only [BitVec.getLsbD_extractLsb', h8, decide_true, Bool.true_and, Nat.zero_add] at hEq
    simpa [h8] using hEq
  · have h8' : i - 8 < 8 := by omega
    have hEq := congrArg (fun bv : BitVec 8 => bv.getLsbD (i - 8)) (hhi.symm.trans h1)
    simp only [BitVec.getLsbD_extractLsb', h8', decide_true, Bool.true_and,
      show 8 + (i - 8) = i by omega] at hEq
    simpa [h8] using hEq

/-- Decode instruction at `subrBase + off` directly from `bioCodeMatchesImage`. -/
theorem bioDecode_of_code {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (hcm : bioCodeMatchesImage cid sh subr subrBase)
    (off : Nat) (heven : (subrBase.toNat + off) % 2 = 0) (hoff : off + 4 ≤ subr.size)
    (hfit : subrBase.toNat + subr.size ≤ 0x1000) :
    bioDecode (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32))
      (bioFetchWord32 cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32)) =
    bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) := by
  have hb0 : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : off % 2 ^ 32 = off := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  have hmask : (subrBase + BitVec.ofNat 32 off) &&& ~~~1#32 = subrBase + BitVec.ofNat 32 off := by
    have hev : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := hb0 ▸ heven
    wnf_omega
  have hadd2 : (subrBase + BitVec.ofNat 32 off) + 2#32 = subrBase + BitVec.ofNat 32 (off + 2) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := bioFetchHalf_of_code hcm off heven (by omega) hfit
  have h2 := bioFetchHalf_of_code hcm (off + 2) (by omega) hoff hfit
  rw [hmask]
  unfold bioFetchWord32
  change bioDecode (bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off))
    (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) + 2#32) ++
      bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off)) = _
  rw [hadd2, h0, h2]

/-- Boolean checker verifying exact decoded `(op, size)`, `bioWellFormedInstr`, and
`decodedNoGpio3Bio` at byte offset `off` inside a small `SubImageAt` slice. -/
def checkSubInstr3 (subr : ByteArray) (off : Nat) (op : Operation) (sz : Nat) : Bool :=
  match bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) with
  | some d => decide (d.instr.op = op) && decide (d.size = sz) &&
      bioWellFormedInstr d && decodedNoGpio3Bio d
  | none => false

/-- One-shot decoder extracting `d`, `hdec`, `hop`, `hsz`, `hwf`, `hng` from `checkSubInstr3`. -/
theorem decode_of_checkSubInstr3 {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32} {off : Nat} {op : Operation} {sz : Nat}
    (hcm : bioCodeMatchesImage cid sh subr subrBase)
    (heven : (subrBase.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubInstr3 subr off op sz = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32))
        (bioFetchWord32 cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32)) = some d ∧
      d.instr.op = op ∧ d.size = sz ∧ bioWellFormedInstr d = true ∧ decodedNoGpio3Bio d = true := by
  unfold checkSubInstr3 at hchk
  cases hdec : bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) with
  | none =>
    rw [hdec] at hchk
    cases hchk
  | some d =>
    rw [hdec] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨d, (bioDecode_of_code hcm off heven hoff hfit).trans hdec,
      hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩

/-- Writing IMEM word `widx` preserves `bioCodeMatchesImage` when disjoint from `subr`. -/
theorem bioCodeMatchesImage_writeWord_disjoint {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (hcm : bioCodeMatchesImage cid sh subr subrBase)
    {widx : Nat} (hw : widx < 1024)
    (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (hdisj : 4 * widx + 4 ≤ subrBase.toNat ∨ subrBase.toNat + subr.size ≤ 4 * widx)
    (v : BitVec 32) :
    bioCodeMatchesImage cid
      { sh with imems := sh.imems.set cid ((sh.imems.get cid).writeWord (BitVec.ofNat 10 widx) v) }
      subr subrBase := by
  refine ⟨hcm.1, hcm.2.1, fun i hi => ?_⟩
  have ha : (subrBase + BitVec.ofNat 32 i).toNat = subrBase.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  have hne : BitVec.ofNat 10 widx ≠
      ((subrBase + BitVec.ofNat 32 i) &&& ~~~3#32).extractLsb' 2 10 := by
    intro heq
    have hto := congrArg BitVec.toNat heq
    have hidx : (((subrBase + BitVec.ofNat 32 i) &&& ~~~3#32).extractLsb' 2 10).toNat =
        (subrBase.toNat + i) / 4 := by
      have h1 : (subrBase + BitVec.ofNat 32 i).toNat < 0x1000 := by omega
      wnf_omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, hidx] at hto
    omega
  have hrd : bioReadByte cid
      { sh with imems := sh.imems.set cid ((sh.imems.get cid).writeWord (BitVec.ofNat 10 widx) v) }
      (subrBase + BitVec.ofNat 32 i) = bioReadByte cid sh (subrBase + BitVec.ofNat 32 i) := by
    unfold bioReadByte bioReadWord32 routeAddr
    dsimp only
    have htop : (((subrBase + BitVec.ofNat 32 i) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      have h1 : (subrBase + BitVec.ofNat 32 i).toNat < 0x1000 := by omega
      wnf_omega
    rw [htop]
    simp only [beq_self_eq_true, ↓reduceIte, vec4_get_set_eq,
      WordMem.readWord_writeWord_ne _ hne]
  rw [hrd]
  exact hcm.2.2 i hi

/-- `bioCodeMatchesImage` is preserved by any shared-state update preserving `imems.get cid`. -/
theorem bioCodeMatchesImage_of_imem_eq {cid : CoreId} {sh₁ sh₂ : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (hcm : bioCodeMatchesImage cid sh₁ subr subrBase)
    (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (him : sh₂.imems.get cid = sh₁.imems.get cid) :
    bioCodeMatchesImage cid sh₂ subr subrBase := by
  refine ⟨hcm.1, fun off hoff => Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt : off % 2 ^ 32 = off := Nat.mod_eq_of_lt (by omega)
      rw [hlt, Nat.mod_eq_of_lt (by omega)]
      omega),
    fun i hi => ?_⟩
  have ha : (subrBase + BitVec.ofNat 32 i).toNat < 0x1000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
    omega
  have hrd : bioReadByte cid sh₂ (subrBase + BitVec.ofNat 32 i) =
      bioReadByte cid sh₁ (subrBase + BitVec.ofNat 32 i) := by
    unfold bioReadByte bioReadWord32 routeAddr
    dsimp only
    have htop : (((subrBase + BitVec.ofNat 32 i) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      wnf_omega
    rw [htop]
    simp only [beq_self_eq_true, ↓reduceIte, him]
  rw [hrd]
  exact hcm.2.2 i hi

/-! ## 2. Clean 1-Step Pure RV32IMC Combinators (`CoreIoExec`) -/

private theorem pc_jal_back3 (pc : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (Int64.ofBitVec (BitVec.zeroExtend 64 (pc &&& ~~~1#32)) + imm).toBitVec
          &&& ~~~1#32))).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  wnf_bv

private theorem pc_next_back_kit (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  wnf_omega

private theorem reg_lt16_f (r : Reg) (hr : r.toNat < 16) : fifoMaskOfReg r = 0#4 := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_e (r : Reg) (hr : r.toNat < 16) : (r == .x30) = false := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_cw (sh : BioSharedState) (e : BioCoreEnv) (r : Reg) (hr : r.toNat < 16) :
    checkWriteBlock sh e r = none := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_dw (c : BioCoreState) (sh : BioSharedState) (r : Reg)
    (h0 : r ≠ .x0) (hr : r.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite c sh r v = ({ c with regs := c.regs.set r v }, sh) := by
  cases r with
  | x0 => exact absurd rfl h0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_bf (r : Reg) (h0 : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h0 | rfl

/-- 1-step `CoreIoExec` for `JAL rd, imm` (`rd < 16`). -/
theorem coreIoExec_jal {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .JAL rd (.int64 imm)) (hrd16 : rd.toNat < 16) :
    let tgt := ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    let link := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let regs' := if rd = .x0 then c.regs else c.regs.set rd link
    CoreIoExec cid c sh [clk] { c with pc := tgt, regs := regs' } sh [] [c.pc] := by
  intro tgt link regs'
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  unfold stepCoreCleanOp
  have hfm : archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 := rfl
  have hev : archEventRd (.JAL rd (.int64 imm)) = false := rfl
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.JAL rd (.int64 imm))) = sh := by
    rw [hfm]
    cases sh
    rfl
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [↓reduceIte, Option.map, pc_jal_back3, tgt, regs']
    rfl
  · have hlink : (Int64.ofBitVec (BitVec.zeroExtend 64
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&& ~~~1#32))).toBitVec.setWidth 32 =
          link := by
      dsimp only [link]
      wnf_omega
    simp only [reg_bf rd h0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ h0, Option.map,
      reg_lt16_cw sh e rd hrd16, reg_lt16_dw c sh rd h0 hrd16, hlink, pc_jal_back3, tgt, regs']
    simp [h0]

/-- 1-step `CoreIoExec` for `JALR x0, rs1, imm` (`rs1 < 16`). -/
theorem coreIoExec_jalr_x0 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .JALR .x0 rs1 (.int64 imm)) (hrs1 : rs1.toNat < 16) :
    let tgt := (c.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := tgt } sh [] [c.pc] := by
  intro tgt
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hge : ¬ rs1.toNat ≥ 16 := by omega
  have hfm : archFifoRdMask (.JALR .x0 rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_f rs1 hrs1]
    rfl
  have hev : archEventRd (.JALR .x0 rs1 (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_e rs1 hrs1]
  have hrb : checkArchReadBlock c sh (.JALR .x0 rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.JALR .x0 rs1 (.int64 imm))) = sh := by
    rw [hfm]
    cases sh
    rfl
  have hr1 : (archEvalRegs cid c sh e (.JALR .x0 rs1 (.int64 imm))).get rs1 = c.regs.get rs1 := by
    simp [archEvalRegs, opSrcRegs, hge, BioRegs.toRegFile_get_lt16 _ hrs1]
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1]
  have hpc : ∀ a : BitVec 32,
      BitVec.setWidth 32 (Int64.ofBitVec (BitVec.zeroExtend 64 (a &&& ~~~1#32))).toBitVec &&&
        ~~~1#32 = a &&& ~~~1#32 := fun a => by wnf_omega
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, Option.map, hpc, tgt]

/-- 1-step `CoreIoExec` for `ADDI rd, rs1, imm` (`rd, rs1 < 16`, `rd = x0` allowed for `nop`). -/
theorem coreIoExec_addi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADDI rd rs1 (.int64 imm)) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let regs' := if rd = .x0 then c.regs else c.regs.set rd v
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := regs' } sh [] [c.pc] := by
  intro nextPc v regs'
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hge : ¬ rs1.toNat ≥ 16 := by omega
  have hfm : archFifoRdMask (.ADDI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_f rs1 hrs1]
    rfl
  have hev : archEventRd (.ADDI rd rs1 (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_e rs1 hrs1]
  have hrb : checkArchReadBlock c sh (.ADDI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.ADDI rd rs1 (.int64 imm))) = sh := by
    rw [hfm]
    cases sh
    rfl
  have hr1 : (archEvalRegs cid c sh e (.ADDI rd rs1 (.int64 imm))).get rs1 = c.regs.get rs1 := by
    simp [archEvalRegs, opSrcRegs, hge, BioRegs.toRegFile_get_lt16 _ hrs1]
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [↓reduceIte, Option.map, pc_next_back_kit, regs', nextPc]
    rfl
  · simp only [reg_bf rd h0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ h0, Option.map,
      reg_lt16_cw sh e rd hrd16, reg_lt16_dw c sh rd h0 hrd16, pc_next_back_kit, regs', v, nextPc]
    simp [h0]

/-- 1-step `CoreIoExec` for `LUI rd, imm` (`rd < 16`, `rd ≠ x0`). -/
theorem coreIoExec_lui {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := (imm.toBitVec.setWidth 32 <<< 12).signExtend 32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro nextPc v
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  unfold stepCoreCleanOp
  have hfm : archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 := rfl
  have hev : archEventRd (.LUI rd (.int64 imm)) = false := rfl
  have hrb : checkArchReadBlock c sh (.LUI rd (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.LUI rd (.int64 imm))) = sh := by
    rw [hfm]
    cases sh
    rfl
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [reg_bf rd hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, reg_lt16_cw sh e rd hrd16, reg_lt16_dw c sh rd hrd0 hrd16, pc_next_back_kit,
    v, nextPc]

/-- 1-step `CoreIoExec` for `ANDI rd, rs1, imm` (`rd, rs1 < 16`, `rd ≠ x0`). -/
theorem coreIoExec_andi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ANDI rd rs1 (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hrs1 : rs1.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 &&& imm.toBitVec.setWidth 32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro nextPc v
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hge : ¬ rs1.toNat ≥ 16 := by omega
  have hfm : archFifoRdMask (.ANDI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_f rs1 hrs1]
    rfl
  have hev : archEventRd (.ANDI rd rs1 (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_e rs1 hrs1]
  have hrb : checkArchReadBlock c sh (.ANDI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.ANDI rd rs1 (.int64 imm))) = sh := by
    rw [hfm]
    cases sh
    rfl
  have hr1 : (archEvalRegs cid c sh e (.ANDI rd rs1 (.int64 imm))).get rs1 = c.regs.get rs1 := by
    simp [archEvalRegs, opSrcRegs, hge, BioRegs.toRegFile_get_lt16 _ hrs1]
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1]
  simp only [reg_bf rd hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, reg_lt16_cw sh e rd hrd16, reg_lt16_dw c sh rd hrd0 hrd16, pc_next_back_kit,
    v, nextPc]

/-- 1-step `CoreIoExec` for `SRLI rd, rs1, shamt` (`rd, rs1 < 16`, `rd ≠ x0`, `shamt < 32`). -/
theorem coreIoExec_srli {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {shamt : Nat} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .SRLI rd rs1 shamt) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hrs1 : rs1.toNat < 16) (hsh : shamt < 32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 >>> shamt
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro nextPc v
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hge : ¬ rs1.toNat ≥ 16 := by omega
  have hfm : archFifoRdMask (.SRLI rd rs1 shamt) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_f rs1 hrs1]
    rfl
  have hev : archEventRd (.SRLI rd rs1 shamt) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_e rs1 hrs1]
  have hrb : checkArchReadBlock c sh (.SRLI rd rs1 shamt) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.SRLI rd rs1 shamt)) = sh := by
    rw [hfm]
    cases sh
    rfl
  have hr1 : (archEvalRegs cid c sh e (.SRLI rd rs1 shamt)).get rs1 = c.regs.get rs1 := by
    simp [archEvalRegs, opSrcRegs, hge, BioRegs.toRegFile_get_lt16 _ hrs1]
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf]
  have hlt : decide (shamt < 32) = true := by simp [hsh]
  dsimp only [execBioDatapathOp, Operation.interp, Config.bits, Xlen.bits,
    opArchRd, bioDestReg, isFenceOp]
  rw [hlt]
  dsimp only [MachineData.setReg, evalBioEffects]
  rw [hr1]
  simp only [reg_bf rd hrd0, Bool.false_eq_true, ↓reduceIte,
    RegFile.get_set_same _ hrd0, Option.map, reg_lt16_cw sh e rd hrd16,
    reg_lt16_dw c sh rd hrd0 hrd16, pc_next_back_kit, v, nextPc]
  rfl

/-- 1-step `CoreIoExec` for `SUB rd, rs1, rs2` (`rd, rs1, rs2 < 16`, `rd ≠ x0`). -/
theorem coreIoExec_sub {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .SUB rd rs1 rs2) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 - c.regs.get rs2
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro nextPc v
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hge1 : ¬ rs1.toNat ≥ 16 := by omega
  have hge2 : ¬ rs2.toNat ≥ 16 := by omega
  have hfm : archFifoRdMask (.SUB rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_f rs1 hrs1, reg_lt16_f rs2 hrs2]
    rfl
  have hev : archEventRd (.SUB rd rs1 rs2) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_e rs1 hrs1, reg_lt16_e rs2 hrs2]
  have hrb : checkArchReadBlock c sh (.SUB rd rs1 rs2) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.SUB rd rs1 rs2)) = sh := by
    rw [hfm]
    cases sh
    rfl
  have hr1 : (archEvalRegs cid c sh e (.SUB rd rs1 rs2)).get rs1 = c.regs.get rs1 := by
    simp [archEvalRegs, opSrcRegs, hge1, hge2, BioRegs.toRegFile_get_lt16 _ hrs1]
  have hr2 : (archEvalRegs cid c sh e (.SUB rd rs1 rs2)).get rs2 = c.regs.get rs2 := by
    simp [archEvalRegs, opSrcRegs, hge1, hge2, BioRegs.toRegFile_get_lt16 _ hrs2]
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
    opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1, hr2]
  simp only [reg_bf rd hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, reg_lt16_cw sh e rd hrd16, reg_lt16_dw c sh rd hrd0 hrd16, pc_next_back_kit,
    v, nextPc]

/-- 1-step `CoreIoExec` for `BEQ` (`isNe = false`) or `BNE` (`isNe = true`) (`rs1, rs2 < 16`). -/
theorem coreIoExec_branch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 rs2 : Reg} {imm : Int64} (isNe : Bool) (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = if isNe then .BNE rs1 rs2 (.int64 imm) else .BEQ rs1 rs2 (.int64 imm))
    (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16) :
    let taken := if isNe then c.regs.get rs1 != c.regs.get rs2 else c.regs.get rs1 == c.regs.get rs2
    let tgt := ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    let seq := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let nextPc := if taken then tgt else seq
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh [] [c.pc] := by
  intro taken tgt seq nextPc
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hge1 : ¬ rs1.toNat ≥ 16 := by omega
  have hge2 : ¬ rs2.toNat ≥ 16 := by omega
  cases isNe
  · simp only [Bool.false_eq_true, ↓reduceIte] at hop
    have hfm : archFifoRdMask (.BEQ rs1 rs2 (.int64 imm)) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [reg_lt16_f rs1 hrs1, reg_lt16_f rs2 hrs2]
      rfl
    have hev : archEventRd (.BEQ rs1 rs2 (.int64 imm)) = false := by
      unfold archEventRd opSrcRegs
      simp [reg_lt16_e rs1 hrs1, reg_lt16_e rs2 hrs2]
    have hrb : checkArchReadBlock c sh (.BEQ rs1 rs2 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.BEQ rs1 rs2 (.int64 imm))) = sh := by
      rw [hfm]
      cases sh
      rfl
    have hr1 : (archEvalRegs cid c sh e (.BEQ rs1 rs2 (.int64 imm))).get rs1 = c.regs.get rs1 := by
      simp [archEvalRegs, opSrcRegs, hge1, hge2, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr2 : (archEvalRegs cid c sh e (.BEQ rs1 rs2 (.int64 imm))).get rs2 = c.regs.get rs2 := by
      simp [archEvalRegs, opSrcRegs, hge1, hge2, BioRegs.toRegFile_get_lt16 _ hrs2]
    rw [hop]
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hr1, hr2]
    cases ht : (c.regs.get rs1 == c.regs.get rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map, pc_next_back_kit,
        nextPc, taken, seq, ht]
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map, pc_jal_back3, nextPc,
        taken, tgt, ht]
  · simp only [↓reduceIte] at hop
    have hfm : archFifoRdMask (.BNE rs1 rs2 (.int64 imm)) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [reg_lt16_f rs1 hrs1, reg_lt16_f rs2 hrs2]
      rfl
    have hev : archEventRd (.BNE rs1 rs2 (.int64 imm)) = false := by
      unfold archEventRd opSrcRegs
      simp [reg_lt16_e rs1 hrs1, reg_lt16_e rs2 hrs2]
    have hrb : checkArchReadBlock c sh (.BNE rs1 rs2 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.BNE rs1 rs2 (.int64 imm))) = sh := by
      rw [hfm]
      cases sh
      rfl
    have hr1 : (archEvalRegs cid c sh e (.BNE rs1 rs2 (.int64 imm))).get rs1 = c.regs.get rs1 := by
      simp [archEvalRegs, opSrcRegs, hge1, hge2, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr2 : (archEvalRegs cid c sh e (.BNE rs1 rs2 (.int64 imm))).get rs2 = c.regs.get rs2 := by
      simp [archEvalRegs, opSrcRegs, hge1, hge2, BioRegs.toRegFile_get_lt16 _ hrs2]
    rw [hop]
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hr1, hr2]
    cases ht : (c.regs.get rs1 != c.regs.get rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map, pc_next_back_kit,
        nextPc, taken, seq, ht]
    · simp only [↓reduceIte, evalBioEffects, Option.map, pc_jal_back3, nextPc, taken, tgt, ht]

/-- 1-step `CoreIoExec` for `LUI rd, imm` writing scratch register `x26` (`gpioMask`) or `x27`
(`eventMask`), as used in `lane3_v5_c{0,1,2}` (`q` and `qInv`). -/
theorem coreIoExec_lui_scratch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm)) (hrd : rd = .x26 ∨ rd = .x27) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := (imm.toBitVec.setWidth 32 <<< 12).signExtend 32
    let c' := match rd with
      | .x26 => { c with pc := nextPc, gpioMask := v }
      | _ => { c with pc := nextPc, eventMask := v }
    CoreIoExec cid c sh [clk] c' sh [] [c.pc] := by
  intro nextPc v c'
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  unfold stepCoreCleanOp
  have hfm : archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 := rfl
  have hev : archEventRd (.LUI rd (.int64 imm)) = false := rfl
  have hrb : checkArchReadBlock c sh (.LUI rd (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.LUI rd (.int64 imm))) = sh := by
    rw [hfm]
    cases sh
    rfl
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rcases hrd with rfl | rfl
  · simp only [show (Reg.x26 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ (by decide : Reg.x26 ≠ Reg.x0), Option.map, checkWriteBlock,
      applyDeviceWrite, pc_next_back_kit, c', v, nextPc]
  · simp only [show (Reg.x27 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ (by decide : Reg.x27 ≠ Reg.x0), Option.map, checkWriteBlock,
      applyDeviceWrite, pc_next_back_kit, c', v, nextPc]

/-- 1-step `CoreIoExec` for `ADDI rd, rd, imm` on `rd ∈ {x26, x27}` (`lane3_v5`!). -/
theorem coreIoExec_addi_scratch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADDI rd rd (.int64 imm)) (hrd : rd = .x26 ∨ rd = .x27) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let c' := match rd with
      | .x26 => { c with pc := nextPc, gpioMask := c.gpioMask + imm.toBitVec.setWidth 32 }
      | _ => { c with pc := nextPc, eventMask := c.eventMask + imm.toBitVec.setWidth 32 }
    CoreIoExec cid c sh [clk] c' sh [] [c.pc] := by
  intro nextPc c'
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  rcases hrd with rfl | rfl
  · unfold stepCoreCleanOp
    have hfm : archFifoRdMask (.ADDI .x26 .x26 (.int64 imm)) = 0#4 := rfl
    have hev : archEventRd (.ADDI .x26 .x26 (.int64 imm)) = false := rfl
    have hrb : checkArchReadBlock c sh (.ADDI .x26 .x26 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADDI .x26 .x26 (.int64 imm))) = sh := by
      rw [hfm]
      cases sh
      rfl
    have hr1 : (archEvalRegs cid c sh e (.ADDI .x26 .x26 (.int64 imm))).get .x26 = c.gpioMask := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1]
    simp only [show (Reg.x26 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ (by decide : Reg.x26 ≠ Reg.x0), Option.map, checkWriteBlock,
      applyDeviceWrite, pc_next_back_kit, c', nextPc]
  · unfold stepCoreCleanOp
    have hfm : archFifoRdMask (.ADDI .x27 .x27 (.int64 imm)) = 0#4 := rfl
    have hev : archEventRd (.ADDI .x27 .x27 (.int64 imm)) = false := rfl
    have hrb : checkArchReadBlock c sh (.ADDI .x27 .x27 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADDI .x27 .x27 (.int64 imm))) = sh := by
      rw [hfm]
      cases sh
      rfl
    have hr1 : (archEvalRegs cid c sh e (.ADDI .x27 .x27 (.int64 imm))).get .x27 = c.eventMask := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1]
    simp only [show (Reg.x27 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ (by decide : Reg.x27 ≠ Reg.x0), Option.map, checkWriteBlock,
      applyDeviceWrite, pc_next_back_kit, c', nextPc]

/-- 1-step BIO IO rule for compressed `c.mv rd, x(16+fid)` (`.ADD rd .x0 (fifoReg fid)`). -/
theorem coreIoExec_cmv_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD rd .x0 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd v },
       { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ADD rd .x0 (fifoReg fid)) = (1#4 <<< fid.val) := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hev : archEventRd (.ADD rd .x0 (fifoReg fid)) = false := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 (fifoReg fid)) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl
      · simp [firstEmptyFifo, hr]
      · simp [firstEmptyFifo, hr]
      · simp [firstEmptyFifo, hr]
      · simp [firstEmptyFifo, hr, show (3 : Fin 4).val = 3 from rfl]
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) =
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
      rw [hfm]
      rcases sh with ⟨⟨f0, f1, f2, f3⟩, gp, eb, fe, im, ex, fl, iq⟩
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hr1 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 (fifoReg fid))).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) = v := by
      have hpk : (sh.fifos.get fid).peek = v := by
        cases hf : sh.fifos.get fid with
        | mk es lr =>
          simp only [hf] at hent
          simp [BioFifo.peek, hent]
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;>
        simp [archEvalRegs, opSrcRegs, fifoReg, Reg.toNat, readBioReg, RegFile.get_set_same, hpk]
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1, hr2, reg_bf rd hrd0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_cw _ _ rd hrd16, reg_lt16_dw c _ rd hrd0 hrd16, pc_next_back_kit]
  exact coreIoExec_of_stepped clk hnt hnp hdec hng hstep
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed `c.mv x(16+fid), rs` (`.ADD (fifoReg fid) .x0 rs`). -/
theorem coreIoExec_cmv_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) },
       .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [reg_lt16_f rs hrs]
      rfl
    have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
      unfold archEventRd opSrcRegs
      simp [reg_lt16_e rs hrs, show (Reg.x0 == Reg.x30) = false from rfl]
    have hrb : checkArchReadBlock c sh (.ADD (fifoReg fid) .x0 rs) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADD (fifoReg fid) .x0 rs)) = sh := by
      rw [hfm]
      cases sh
      rfl
    have hr1 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD (fifoReg fid) .x0 rs)).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD (fifoReg fid) .x0 rs)).get rs = c.regs.get rs := by
      have h1 : ¬ rs.toNat ≥ 16 := by omega
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs]
    have hne0 : (fifoReg fid == .x0) = false := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hne0' : fifoReg fid ≠ .x0 := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> decide
    have hcw : checkWriteBlock sh { quantum := false, clkCount := clk } (fifoReg fid) = none := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;>
        simp [checkWriteBlock, fifoReg, hw]
    have hdw : ∀ v, applyDeviceWrite c sh (fifoReg fid) v =
        (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }) := fun v => by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1, hr2, hne0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hne0',
      Option.map, hcw, hdw, pc_next_back_kit]
  exact coreIoExec_of_stepped clk hnt hnp hdec hng hstep
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed `c.mv rd, x31` (`.ADD rd .x0 .x31`). -/
theorem coreIoExec_cmv_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := rfl
    have hev : archEventRd (.ADD rd .x0 .x31) = false := rfl
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 .x31)) = sh := by
      rw [hfm]
      cases sh
      rfl
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    have hr1 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x31)).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x31)).get .x31 = (BitVec.ofNat 2 cid.val) ++ clk := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    rw [hr1, hr2, reg_bf rd hrd0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_cw sh _ rd hrd16, reg_lt16_dw c sh rd hrd0 hrd16, pc_next_back_kit]
  exact coreIoExec_of_stepped clk hnt hnp hdec hng hstep
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
