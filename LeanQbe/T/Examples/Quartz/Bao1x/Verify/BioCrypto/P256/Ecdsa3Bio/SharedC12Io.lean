/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.SharedC12SubrsB
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 1 / Core 2 Architectural Fetch, Control-Flow & Event `CoreIoExec` Kit (`SharedC12Io`)

Direct `ImemMatchesImage` → `bioDecode` fetch lemmas plus reusable 1-step & multi-step
`CoreIoExec` rules for `LUI`, `ADDI`, `JAL`, `JALR`, parked self-loop (`j .`), 2-step event
signal (`li; mv x28`), and 3-step/4-step event wait (`mv x27; mv a1, x30; mv x29 [; ret]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
noncomputable def ecdsa3WordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * ecdsa3WordsVal ws

/-- Little-endian `n`-word 32-bit encoding of a natural number `x`. -/
noncomputable def ecdsa3NatToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: ecdsa3NatToWords32 n (x / 2 ^ 32)

theorem ecdsa3NatToWords32_length (n x : Nat) : (ecdsa3NatToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [ecdsa3NatToWords32, ih]

theorem ecdsa3WordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    ecdsa3WordsVal (ecdsa3NatToWords32 n x) = x := by
  induction n generalizing x with
  | zero =>
    simp [ecdsa3NatToWords32, ecdsa3WordsVal]
    omega
  | succ k ih =>
    simp only [ecdsa3NatToWords32, ecdsa3WordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    rw [ih (x / 2 ^ 32) (by omega)]
    omega

/-! ## 1. Direct `ImemMatchesImage` → `bioFetchHalf` / `bioFetchWord32` / `bioDecode` -/

theorem bioReadWord32_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {off : Nat} (hoff : off / 4 < (imemWordsOfImage img).length) :
    bioReadWord32 cid sh (BitVec.ofNat 32 off) = (imemWordsOfImage img)[off / 4]'hoff := by
  have hoffLt : off < 4096 := by omega
  unfold bioReadWord32
  rw [show routeAddr sh.filter (BitVec.ofNat 32 off) = .localRam (BitVec.ofNat 10 (off / 4)) by
    unfold routeAddr
    have htop : (BitVec.ofNat 32 off &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
    dsimp only
    simp only [htop, beq_self_eq_true, ↓reduceIte]
    congr 1
    have hm : (BitVec.ofNat 32 off &&& ~~~3#32).toNat = 4 * (off / 4) := by wnf_omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hm]
    omega]
  exact hload (off / 4) hoff

theorem bioFetchHalf_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k : Nat} (hk : k < 2 * (imemWordsOfImage img).length) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k)) =
      (wordsToHalfwords (imemWordsOfImage img))[k]'((wordsToHalfwords_length _).symm ▸ hk) := by
  have h1 : 2 * k < 4096 := by omega
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_imemMatches hfit hload
      (by omega : 2 * k / 4 < (imemWordsOfImage img).length),
    wordsToHalfwords_getElem (imemWordsOfImage img) k hk]
  have hd : 2 * k / 4 = k / 2 := by omega
  simp only [hd]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hm | hm
  · have hb : (BitVec.ofNat 32 (2 * k)).getLsbD 1 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_succ,
        Nat.shiftRight_zero, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq]
      omega
    rw [hb, hm]
    rfl
  · have hb : (BitVec.ofNat 32 (2 * k)).getLsbD 1 = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_succ,
        Nat.shiftRight_zero, Nat.one_and_eq_mod_two, bne_iff_ne]
      omega
    rw [hb, hm]
    rfl

theorem bioFetchWord32_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k : Nat} (hk : k + 1 < 2 * (imemWordsOfImage img).length) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k)) =
      (wordsToHalfwords (imemWordsOfImage img))[k + 1]'((wordsToHalfwords_length _).symm ▸ hk) ++
      (wordsToHalfwords (imemWordsOfImage img))[k]'
        ((wordsToHalfwords_length _).symm ▸ Nat.lt_of_succ_lt hk) := by
  have h1 : 2 * k + 2 < 4096 := by omega
  have hlo := bioFetchHalf_of_imemMatches hfit hload (k := k) (by omega)
  have hhi := bioFetchHalf_of_imemMatches hfit hload (k := k + 1) hk
  have hadd : BitVec.ofNat 32 (2 * k) + 2#32 = BitVec.ofNat 32 (2 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold bioFetchWord32
  dsimp only
  change (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) + 2#32) ++
    bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k))) = (_ ++ _)
  rw [hadd, hhi, hlo]

theorem bioDecode_at_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k : Nat} (hk : k + 1 < 2 * (imemWordsOfImage img).length)
    {d : DecodedBioInstr}
    (hdec : bioDecode
      ((wordsToHalfwords (imemWordsOfImage img))[k]'
        ((wordsToHalfwords_length _).symm ▸ Nat.lt_of_succ_lt hk))
      ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'((wordsToHalfwords_length _).symm ▸ hk) ++
       (wordsToHalfwords (imemWordsOfImage img))[k]'
        ((wordsToHalfwords_length _).symm ▸ Nat.lt_of_succ_lt hk)) =
      some d) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = some d := by
  have heven : BitVec.ofNat 32 (2 * k) &&& ~~~1#32 = BitVec.ofNat 32 (2 * k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j => simp [hi, Nat.testBit_succ]
  rw [heven, bioFetchHalf_of_imemMatches hfit hload (by omega),
    bioFetchWord32_of_imemMatches hfit hload hk, hdec]

/-! ## 2. Clean 1-Step `CoreIoExec` Rules for Pure `LUI`, `ADDI`, `JAL`, `JALR` -/

private theorem bv32_mask_idem (a : BitVec 32) : (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem bv32_zeroExtend64_setWidth (v : BitVec 32) :
    (v.zeroExtend 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  have h64 : 2 ^ 64 = 18446744073709551616 := rfl
  have h32 : 2 ^ 32 = 4294967296 := rfl
  omega

private theorem bv32_setWidth_zeroExtend64 (v : BitVec 32) :
    (Int64.ofBitVec (v.zeroExtend 64)).toBitVec.setWidth 32 = v :=
  bv32_zeroExtend64_setWidth v

private theorem bv32_even_mask {pc : BitVec 32} (h : pc &&& ~~~1#32 = pc) :
    (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 = pc := by
  rw [bv32_setWidth_zeroExtend64, h]

private theorem checkWriteBlock_lt16 (s : BioSharedState) (env : BioCoreEnv) {rd : Reg}
    (h : rd.toNat < 16) : checkWriteBlock s env rd = none := by
  cases rd <;> first | rfl | exact absurd h (by decide)

private theorem applyDeviceWrite_lt16 (c : BioCoreState) (s : BioSharedState) {rd : Reg}
    (hrd0 : rd ≠ .x0) (h : rd.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite c s rd v = ({ c with regs := c.regs.set rd v }, s) := by
  cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd h (by decide)

theorem coreIoExec_lui_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := (imm.toBitVec.setWidth 32) <<< 12
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      stepCoreCleanOp cid c s env (.LUI rd (.int64 imm)) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) }, s, .stepped) := by
    intro s env
    have hrb : checkArchReadBlock c s (.LUI rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo s 0#4 = none from rfl,
        show archEventRd (.LUI rd (.int64 imm)) = false from rfl]
      rfl
    have hrd : opArchRd (.LUI rd (.int64 imm)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.LUI rd (.int64 imm)))
        (c.pc &&& ~~~1#32) (.LUI rd (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some ((imm.toBitVec.setWidth 32) <<< 12), s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true,
        ↓reduceIte]
      rw [RegFile.get_set_same _ hrd0, bv32_even_mask (bv32_mask_idem _)]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.signExtend_eq]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
    dsimp only
    rw [checkWriteBlock_lt16 s env hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 c s hrd0 hrd16]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

theorem coreIoExec_addi_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd rs1 (.int64 imm))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs1.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 + imm.toBitVec.setWidth 32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      stepCoreCleanOp cid c s env (.ADDI rd rs1 (.int64 imm)) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd (c.regs.get rs1 + imm.toBitVec.setWidth 32) },
         s, .stepped) := by
    intro s env
    have ham : archFifoRdMask (.ADDI rd rs1 (.int64 imm)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      cases rs1 <;> first | rfl | exact absurd hrs16 (by decide)
    have hrb : checkArchReadBlock c s (.ADDI rd rs1 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [ham]
      have hev : archEventRd (.ADDI rd rs1 (.int64 imm)) = false := by
        unfold archEventRd
        dsimp only [opSrcRegs]
        cases rs1 <;> first | rfl | exact absurd hrs16 (by decide)
      rw [hev]
      rfl
    have hrd : opArchRd (.ADDI rd rs1 (.int64 imm)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hval :
        (archEvalRegs cid c s env (.ADDI rd rs1 (.int64 imm))).get rs1 = c.regs.get rs1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (Nat.not_le.mpr hrs16)]
      exact BioRegs.toRegFile_get_lt16 _ hrs16
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.ADDI rd rs1 (.int64 imm)))
        (c.pc &&& ~~~1#32) (.ADDI rd rs1 (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some (c.regs.get rs1 + imm.toBitVec.setWidth 32), s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true,
        ↓reduceIte]
      rw [hval, RegFile.get_set_same _ hrd0, bv32_even_mask (bv32_mask_idem _)]
      simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, ham, show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
    dsimp only
    rw [checkWriteBlock_lt16 s env hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 c s hrd0 hrd16]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

theorem coreIoExec_jal_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL rd (.int64 imm)) (hrd16 : rd.toNat < 16) :
    let link := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let tgt :=
      ((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := tgt, regs := if rd = .x0 then c.regs else c.regs.set rd link }
      sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      let link := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
      let tgt :=
        ((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
      stepCoreCleanOp cid c s env (.JAL rd (.int64 imm)) d.size =
        ({ c with pc := tgt, regs := if rd = .x0 then c.regs else c.regs.set rd link },
         s, .stepped) := by
    intro s env
    let pc0 := c.pc &&& ~~~1#32
    let link := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    have hrb : checkArchReadBlock c s (.JAL rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo s 0#4 = none from rfl,
        show archEventRd (.JAL rd (.int64 imm)) = false from rfl]
      rfl
    have hdp0 : ∀ (ord : Option Reg),
        (match ord with | none => rd = .x0 | some r => r = rd ∧ rd ≠ .x0) →
        execBioDatapathOp cid s (archEvalRegs cid c s env (.JAL rd (.int64 imm)))
          pc0 (.JAL rd (.int64 imm)) d.size ord = some (tgt, ord.map fun _ => link, s) := by
      intro ord hord
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
        MachineData.setReg, evalBioEffects, Option.map, isFenceOp, Config.rv32imc, Config.bits,
        Config.ialign, Xlen.bits, Bool.false_eq_true, ↓reduceIte]
      simp only [Int64.toBitVec_ofBitVec, bv32_zeroExtend64_setWidth, bv32_mask_idem]
      cases ord with
      | none => rfl
      | some r =>
        rcases hord with ⟨rfl, hne⟩
        simp only [Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hne]
        rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl]
    by_cases hrd0 : rd = .x0
    · subst hrd0
      rw [show opArchRd (.JAL .x0 (.int64 imm)) = none from rfl, hdp0 none rfl]
      rfl
    · have hrd : opArchRd (.JAL rd (.int64 imm)) = some rd := by
        unfold opArchRd bioDestReg
        dsimp only
        cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
      rw [hrd, hdp0 (some rd) ⟨rfl, hrd0⟩]
      dsimp only [Option.map]
      rw [checkWriteBlock_lt16 s env hrd16]
      dsimp only
      rw [applyDeviceWrite_lt16 c s hrd0 hrd16, ite_eq_right hrd0]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

theorem coreIoExec_jalr_ret_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JALR .x0 .x1 (.int64 0)) :
    CoreIoExec cid c sh [clk] { c with pc := c.regs.get .x1 &&& ~~~1#32 } sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      stepCoreCleanOp cid c s env (.JALR .x0 .x1 (.int64 0)) d.size =
        ({ c with pc := c.regs.get .x1 &&& ~~~1#32 }, s, .stepped) := by
    intro s env
    have hget1 :
        (archEvalRegs cid c s env (.JALR .x0 .x1 (.int64 0))).get .x1 = c.regs.get .x1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x1 ≥ 16)]
      exact BioRegs.toRegFile_get_lt16 _ (by decide)
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.JALR .x0 .x1 (.int64 0)))
        (c.pc &&& ~~~1#32) (.JALR .x0 .x1 (.int64 0)) d.size none =
        some (c.regs.get .x1 &&& ~~~1#32, none, s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits]
      rw [hget1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      simp only [Int64.toBitVec_ofBitVec, bv32_zeroExtend64_setWidth, bv32_mask_idem]
    unfold stepCoreCleanOp
    dsimp only
    rw [show checkArchReadBlock c s (.JALR .x0 .x1 (.int64 0)) = none from rfl,
      show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl,
      show opArchRd (.JALR .x0 .x1 (.int64 0)) = none from rfl, hdp]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- N-step parked-core self-loop (`j .` = `JAL x0 0`) preserving every state field and emitting
zero IO ops with constant PC trace `List.replicate clks.length c.pc`. -/
theorem coreIoExec_parked_j_self_n {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clks : List (BitVec 30))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL .x0 (.int64 0)) :
    CoreIoExec cid c sh clks c sh [] (List.replicate clks.length c.pc) := by
  have htgt :
      (((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + (0 : Int64)).toBitVec.setWidth 32) &&&
        ~~~1#32) = c.pc := by
    rw [show Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + (0 : Int64) =
        Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) by simp,
      heven, bv32_even_mask heven]
  induction clks with
  | nil => exact CoreIoExec.refl cid c sh
  | cons clk rest ih =>
    have h1 := coreIoExec_jal_step (cid := cid) (c := c) (sh := sh) clk hnt hnp hdec hwf hop
      (by decide)
    dsimp only at h1
    rw [htgt, ite_eq_left rfl] at h1
    have hcEq : ({ c with pc := c.pc, regs := c.regs } : BioCoreState) = c := by
      cases c
      rfl
    rw [hcEq] at h1
    simpa [List.replicate_succ] using h1.trans ih

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
