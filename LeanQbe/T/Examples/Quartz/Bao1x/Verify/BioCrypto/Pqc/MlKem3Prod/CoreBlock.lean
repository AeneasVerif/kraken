/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core1Step
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Config, Verified Block Engine & Streaming IO (`MlKem3Prod.CoreBlock`)

Provides the unified Core 1 / Core 2 stepping infrastructure over `Core1Step` + `Core1Lift`:

1. `MlKemCoreCfg` (`c1Cfg` for Core 1 `FIFO1=x17`, `c2Cfg` for Core 2 `FIFO2=x18`) and O(1)
   `.rodata` word & `ZETAS_UP[i]` read lemmas directly from `ImemMatchesImage`.
2. `checkBioOpAt` / `checkBioBlock` / `evalBioBlockSafe` + `coreIoExec_bioBlock`: O(1)-per-op
   verified straight-line pure RV32IMC + `{x26, x27}` + local-SRAM execution directly over
   `CoreIoExec`, with automatic `ImemMatchesImage` preservation for all stores `≥ spInit`.
3. Unified 1-step IO wrappers (`fifoPop`, `fifoPush`, `evSet`, `evWait`) and composable
   `CoreStreamExec` for multi-word streaming FIFO commands.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Unified Core 1 / Core 2 Configuration -/

/-- Unified configuration capturing the exact parameterization between BaoWeb ML-KEM-768
Core 1 (`k4_mlkem3_768_prod_c1`) and Core 2 (`k4_mlkem3_768_prod_c2`). -/
structure MlKemCoreCfg where
  cid : CoreId
  img : BioCryptoImage
  maxBytes : Nat
  roBase : BitVec 32
  fifoId : FifoId
  ringInId : FifoId
  waitImm : Int64
  waitMask : BitVec 32
  barrierPc : Nat
  subrOff : Nat
  tailOff : Nat

/-- Core 1 (`cid = 1`, `FIFO = x17`, `ringIn = x16`, `ev[26]`, `subrOff = 0`). -/
def c1Cfg : MlKemCoreCfg :=
  { cid := ⟨1, by decide⟩
    img := k4_mlkem3_768_prod_c1
    maxBytes := 2384
    roBase := c1RodataBase
    fifoId := ⟨1, by decide⟩
    ringInId := ⟨0, by decide⟩
    waitImm := 16384
    waitMask := 0x04000000#32
    barrierPc := 0x58
    subrOff := 0
    tailOff := 0 }

/-- Core 2 (`cid = 2`, `FIFO = x18`, `ringIn = x17`, `ev[28]`, `subrOff = 0x18`,
`tailOff = 0x38`). -/
def c2Cfg : MlKemCoreCfg :=
  { cid := ⟨2, by decide⟩
    img := k4_mlkem3_768_prod_c2
    maxBytes := 2440
    roBase := c2RodataBase
    fifoId := ⟨2, by decide⟩
    ringInId := ⟨1, by decide⟩
    waitImm := 65536
    waitMask := 0x10000000#32
    barrierPc := 0x64
    subrOff := 0x18
    tailOff := 0x38 }

/-- Static structural invariants satisfied by both `c1Cfg` and `c2Cfg`. -/
structure MlKemCfgOk (cfg : MlKemCoreCfg) : Prop where
  textEven : cfg.img.textHalfwords.length % 2 = 0
  textFit : (packHalfwordsToWords32 cfg.img.textHalfwords).length ≤ 1024
  maxBytesEq : cfg.maxBytes = 2 * cfg.img.textHalfwords.length
  imemLenLt : 4 * (imemWordsOfImage cfg.img).length ≤ spInit.toNat
  roBaseEq : cfg.roBase.toNat = cfg.maxBytes
  roBaseAl : cfg.roBase.toNat % 4 = 0
  roLen : cfg.img.rodataWords.length = 84
  roConsts : cfg.img.rodataWords.take 76 = mlkemConstsWords
  waitMaskEq : cfg.waitImm.toBitVec.setWidth 32 <<< 12 = cfg.waitMask
  waitMaskNe0 : cfg.waitMask ≠ 0#32
  subrOffEven : cfg.subrOff % 2 = 0
  tailOffEven : cfg.tailOff % 2 = 0
  fifoNeRing : cfg.fifoId ≠ cfg.ringInId

theorem c1Cfg_ok : MlKemCfgOk c1Cfg :=
  { textEven := by dsimp [c1Cfg]; rw [c1_textHalfwords_len]
    textFit := by dsimp [c1Cfg]; rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; decide
    maxBytesEq := by dsimp [c1Cfg]; rw [c1_textHalfwords_len]
    imemLenLt := by dsimp [c1Cfg]; rw [c1_imemWords_len]; decide
    roBaseEq := by decide
    roBaseAl := by decide
    roLen := c1_rodata_len
    roConsts := c1_rodata_consts_eq
    waitMaskEq := by decide
    waitMaskNe0 := by decide
    subrOffEven := by decide
    tailOffEven := by decide
    fifoNeRing := by decide }

theorem c2Cfg_ok : MlKemCfgOk c2Cfg :=
  { textEven := by dsimp [c2Cfg]; rw [c2_textHalfwords_len]
    textFit := by dsimp [c2Cfg]; rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; decide
    maxBytesEq := by dsimp [c2Cfg]; rw [c2_textHalfwords_len]
    imemLenLt := by dsimp [c2Cfg]; rw [c2_imemWords_len]; decide
    roBaseEq := by decide
    roBaseAl := by decide
    roLen := c2_rodata_len
    roConsts := c2_rodata_consts_eq
    waitMaskEq := by decide
    waitMaskNe0 := by decide
    subrOffEven := by decide
    tailOffEven := by decide
    fifoNeRing := by decide }

/-- Direct `.rodata` word read from `ImemMatchesImage`: `bioReadWord32` at `roBase + 4 * k`
returns `mlkemConstsWords[k]` for every `k < 76`. -/
theorem rodata_word_eq {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {sh : BioSharedState} (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (k : Nat) (hk : k < 76) :
    bioReadWord32 cfg.cid sh (cfg.roBase + BitVec.ofNat 32 (4 * k)) =
      mlkemConstsWords[k]'(by rw [← hok.roConsts, List.length_take, hok.roLen]; omega) := by
  have hspVal : spInit.toNat = 0xbc0 := by decide
  have htwLen : (packHalfwordsToWords32 cfg.img.textHalfwords).length = cfg.roBase.toNat / 4 := by
    rw [packHalfwordsToWords32_length]
    have := hok.textEven
    have := hok.maxBytesEq
    have := hok.roBaseEq
    omega
  have himLen : (imemWordsOfImage cfg.img).length =
      (packHalfwordsToWords32 cfg.img.textHalfwords).length + cfg.img.rodataWords.length := by
    simp [imemWordsOfImage]
  have hroLt : cfg.roBase.toNat + 336 ≤ 0xbc0 := by
    have := hok.imemLenLt
    have := hok.roLen
    have := hok.roBaseAl
    omega
  have haddr : (cfg.roBase + BitVec.ofNat 32 (4 * k)).toNat = cfg.roBase.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlt1000 : (cfg.roBase + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
    rw [haddr]; omega
  have hidx : (cfg.roBase + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 (cfg.roBase.toNat / 4 + k) := by
    apply BitVec.eq_of_toNat_eq
    have := hok.roBaseAl
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, haddr]
    omega
  rw [bioReadWord32_local_lt cfg.cid sh _ hlt1000, hidx]
  have hi : cfg.roBase.toNat / 4 + k < (imemWordsOfImage cfg.img).length := by
    rw [himLen, htwLen, hok.roLen]; omega
  rw [him _ hi]
  have hget : (imemWordsOfImage cfg.img)[cfg.roBase.toNat / 4 + k]'hi =
      cfg.img.rodataWords[k]'(by rw [hok.roLen]; omega) := by
    simp only [imemWordsOfImage]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  rw [hget]
  have htk : cfg.img.rodataWords[k]'(by rw [hok.roLen]; omega) =
      (cfg.img.rodataWords.take 76)[k]'(by rw [List.length_take, hok.roLen]; omega) := by
    rw [List.getElem_take]
  rw [htk]
  simp [hok.roConsts]

/-- Direct `.rodata` halfword read (`ZETAS_UP[i]` at `roBase + 48 + 2 * i`) for all `i < 128`. -/
theorem rodata_zeta_eq {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {sh : BioSharedState} (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (i : Nat) (hi : i < 128) :
    bioReadHalf cfg.cid sh (cfg.roBase + BitVec.ofNat 32 (48 + 2 * i)) = roZetaUp i := by
  have hspVal : spInit.toNat = 0xbc0 := by decide
  have htwLen : (packHalfwordsToWords32 cfg.img.textHalfwords).length = cfg.roBase.toNat / 4 := by
    rw [packHalfwordsToWords32_length]
    have := hok.textEven
    have := hok.maxBytesEq
    have := hok.roBaseEq
    omega
  have himLen : (imemWordsOfImage cfg.img).length =
      (packHalfwordsToWords32 cfg.img.textHalfwords).length + cfg.img.rodataWords.length := by
    simp [imemWordsOfImage]
  have hroLt : cfg.roBase.toNat + 336 ≤ 0xbc0 := by
    have := hok.imemLenLt
    have := hok.roLen
    have := hok.roBaseAl
    omega
  have hMLen : mlkemConstsWords.length = 76 := by
    rw [← hok.roConsts, List.length_take, hok.roLen]
    omega
  have hk : 12 + i / 2 < 76 := by omega
  have hw := rodata_word_eq hok him (12 + i / 2) hk
  have haddr :
      (cfg.roBase + BitVec.ofNat 32 (48 + 2 * i)).toNat = cfg.roBase.toNat + 48 + 2 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have haddrW : (cfg.roBase + BitVec.ofNat 32 (4 * (12 + i / 2))).toNat =
      cfg.roBase.toNat + 48 + 4 * (i / 2) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hSameWord : bioReadWord32 cfg.cid sh (cfg.roBase + BitVec.ofNat 32 (48 + 2 * i)) =
      bioReadWord32 cfg.cid sh (cfg.roBase + BitVec.ofNat 32 (4 * (12 + i / 2))) := by
    have := hok.roBaseAl
    rw [bioReadWord32_local_lt cfg.cid sh _ (by omega),
      bioReadWord32_local_lt cfg.cid sh _ (by omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, haddr, haddrW]
    omega
  have hbit1 : (cfg.roBase + BitVec.ofNat 32 (48 + 2 * i)).getLsbD 1 = decide (i % 2 = 1) := by
    have := hok.roBaseAl
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, haddr]
    have : (cfg.roBase.toNat + 48 + 2 * i) / 2 % 2 = i % 2 := by omega
    rw [this]
  unfold bioReadHalf roZetaUp
  rw [hSameWord, hw, hbit1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hMLen]; omega),
    Option.getD_some]
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ## 2. Verified Pure Step & Straight-Line Block Engine (`coreIoExec_bioBlock`) -/

/-- Boolean certificate that `img`'s halfword chunks decode at `pc` to pure RV32IMC + `{x26, x27}`
instruction `(op, sz)`. Pass literal `cfg.maxBytes` (`2384` / `2440`) for instant `by decide`. -/
def checkBioOpAt (cs : List (List (BitVec 16))) (maxBytes : Nat)
    (pc : Nat) (op : Operation) (sz : Nat) : Bool :=
  decide (pc % 2 = 0) && decide (pc + 4 ≤ maxBytes) &&
    match bioDecode (chunksGetHw cs (pc / 2))
        (chunksGetHw cs (pc / 2 + 1) ++ chunksGetHw cs (pc / 2)) with
    | some d =>
      bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = sz) &&
        opUsesOnlyRv32eScratchRegs op
    | none => false

/-- Boolean certificate for a list of `(pc, op, sz)` pure instructions. -/
def checkBioBlock (cs : List (List (BitVec 16))) (maxBytes : Nat) :
    List (Nat × Operation × Nat) → Bool
  | [] => true
  | (pc, op, sz) :: rest =>
    checkBioOpAt cs maxBytes pc op sz && checkBioBlock cs maxBytes rest

/-- Safe 1-step evaluator enforcing that every `SW`/`SH` targets address `≥ minStore`
(automatically preserving `.text` + `.rodata` `ImemMatchesImage`!). -/
def evalBioOpSafe (cid : CoreId) (minStore : Nat) (op : Operation) (sz : Nat)
    (c : BioCoreState) (sh : BioSharedState) : Option (BioCoreState × BioSharedState) :=
  match op with
  | .SW _ ⟨base, .int64 k⟩ | .SH _ ⟨base, .int64 k⟩ =>
    if minStore ≤ (bioGetReg c base + k.toBitVec.setWidth 32).toNat then
      evalBioOp cid op sz c sh
    else none
  | _ => evalBioOp cid op sz c sh

/-- Executable straight-line pure block evaluator with automatic store-safety check. -/
def evalBioBlockSafe (cid : CoreId) (minStore : Nat) :
    List (Nat × Operation × Nat) → BioCoreState → BioSharedState →
      Option (BioCoreState × BioSharedState)
  | [], c, sh => some (c, sh)
  | (pc, op, sz) :: rest, c, sh =>
    if c.pc == BitVec.ofNat 32 pc then
      match evalBioOpSafe cid minStore op sz c sh with
      | some (c₁, sh₁) => evalBioBlockSafe cid minStore rest c₁ sh₁
      | none => none
    else none

theorem evalBioOp_trapped {cid : CoreId} {op : Operation} {sz : Nat}
    {c c' : BioCoreState} {sh sh' : BioSharedState}
    (hev : evalBioOp cid op sz c sh = some (c', sh')) :
    c'.trapped = c.trapped ∧ c'.pendingWb = c.pendingWb := by
  cases op with
  | LUI _ imm | ADDI _ _ imm | ANDI _ _ imm | XORI _ _ imm | JAL _ imm | JALR _ _ imm =>
    cases imm with
    | int64 _ =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rw [← hev.1]
      exact ⟨bioSetReg_trapped _ _ _, bioSetReg_pendingWb _ _ _⟩
    | _ => simp [evalBioOp] at hev
  | BEQ _ _ imm | BNE _ _ imm | BLT _ _ imm | BGE _ _ imm | BGEU _ _ imm =>
    cases imm with
    | int64 _ =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rw [← hev.1]
      exact ⟨rfl, rfl⟩
    | _ => simp [evalBioOp] at hev
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
    simp only [evalBioOp] at hev
    split at hev
    · simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rw [← hev.1]
      exact ⟨bioSetReg_trapped _ _ _, bioSetReg_pendingWb _ _ _⟩
    · cases hev
  | ADD _ _ _ | SUB _ _ _ | AND _ _ _ | OR _ _ _
  | XOR _ _ _ | SLL _ _ _ | SRL _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rw [← hev.1]
    exact ⟨bioSetReg_trapped _ _ _, bioSetReg_pendingWb _ _ _⟩
  | LW _ src | LHU _ src =>
    rcases src with ⟨_, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rw [← hev.1]
      exact ⟨bioSetReg_trapped _ _ _, bioSetReg_pendingWb _ _ _⟩
    | _ => simp [evalBioOp] at hev
  | SW _ dst | SH _ dst =>
    rcases dst with ⟨_, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp] at hev
      split at hev
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        rw [← hev.1]
        exact ⟨rfl, rfl⟩
      · cases hev
    | _ => simp [evalBioOp] at hev
  | _ => simp [evalBioOp] at hev

theorem evalBioOpSafe_sound {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {op : Operation} {sz : Nat} {c c' : BioCoreState} {sh sh' : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hev : evalBioOpSafe cfg.cid spInit.toNat op sz c sh = some (c', sh')) :
    evalBioOp cfg.cid op sz c sh = some (c', sh') ∧
    ImemMatchesImage (sh'.imems.get cfg.cid) cfg.img := by
  cases op with
  | LUI _ imm | ADDI _ _ imm | ANDI _ _ imm | XORI _ _ imm | JAL _ imm | JALR _ _ imm
  | BEQ _ _ imm | BNE _ _ imm | BLT _ _ imm | BGE _ _ imm | BGEU _ _ imm =>
    cases imm with
    | int64 _ =>
      simp only [evalBioOpSafe, evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev ⊢
      exact ⟨hev, hev.2 ▸ him⟩
    | _ => simp [evalBioOpSafe, evalBioOp] at hev
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
    simp only [evalBioOpSafe] at hev
    refine ⟨hev, ?_⟩
    simp only [evalBioOp] at hev
    split at hev
    · simp only [Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2 ▸ him
    · cases hev
  | ADD _ _ _ | SUB _ _ _ | AND _ _ _ | OR _ _ _
  | XOR _ _ _ | SLL _ _ _ | SRL _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    simp only [evalBioOpSafe, evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev ⊢
    exact ⟨hev, hev.2 ▸ him⟩
  | LW _ src | LHU _ src =>
    rcases src with ⟨_, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOpSafe, evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev ⊢
      exact ⟨hev, hev.2 ▸ him⟩
    | _ => simp [evalBioOpSafe, evalBioOp] at hev
  | SW rs dst =>
    rcases dst with ⟨base, off⟩
    cases off with
    | int64 k =>
      simp only [evalBioOpSafe] at hev
      split at hev
      · rename_i hge
        refine ⟨hev, ?_⟩
        simp only [evalBioOp] at hev
        split at hev
        · rename_i hloc
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rw [← hev.2]
          exact imemMatchesImage_bioWriteMasked him (Nat.le_trans hok.imemLenLt hge) hloc
        · cases hev
      · cases hev
    | _ => simp [evalBioOpSafe, evalBioOp] at hev
  | SH rs dst =>
    rcases dst with ⟨base, off⟩
    cases off with
    | int64 k =>
      simp only [evalBioOpSafe] at hev
      split at hev
      · rename_i hge
        refine ⟨hev, ?_⟩
        simp only [evalBioOp] at hev
        split at hev
        · rename_i hloc
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rw [← hev.2]
          exact imemMatchesImage_bioWriteMasked him (Nat.le_trans hok.imemLenLt hge) hloc
        · cases hev
      · cases hev
    | _ => simp [evalBioOpSafe, evalBioOp] at hev
  | _ => simp [evalBioOpSafe, evalBioOp] at hev

/-- Single pure instruction step at concrete PC `pc`. -/
theorem coreIoExec_pureStep_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c c' : BioCoreState} {sh sh' : BioSharedState}
    (pc : Nat) (op : Operation) (sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hchk : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes pc op sz = true)
    (hev : evalBioOp cfg.cid op sz c sh = some (c', sh')) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks c' sh' [] [BitVec.ofNat 32 pc] := by
  unfold checkBioOpAt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have ⟨⟨hpcEven, hlt⟩, hdecChk⟩ := hchk
  rw [hok.maxBytesEq] at hlt
  have hdec' : (match bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2))
      (chunksGetHw (imgHwChunks cfg.img) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks cfg.img) (pc / 2)) with
      | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = sz)
      | none => false) = true ∧ opUsesOnlyRv32eScratchRegs op = true := by
    cases hd : bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2))
        (chunksGetHw (imgHwChunks cfg.img) (pc / 2 + 1) ++
          chunksGetHw (imgHwChunks cfg.img) (pc / 2)) with
    | none => rw [hd] at hdecChk; cases hdecChk
    | some d =>
      rw [hd] at hdecChk
      simp only [Bool.and_eq_true] at hdecChk
      exact ⟨by simp [hdecChk.1], hdecChk.2⟩
  obtain ⟨d, hdec, hwf, hopEq, hszEq⟩ :=
    img_decode_op_at him hok.textEven hok.textFit pc hpcEven hlt op sz hdec'.1
  have heven : c.pc &&& ~~~1#32 = c.pc := by
    have htf := hok.textFit
    rw [packHalfwordsToWords32_length] at htf
    have hlt32 : pc < 2 ^ 32 := by omega
    rw [hpc]
    have hmod : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hpcEven]
    wnf_omega
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_evalBioOp clk hnt hnp heven hdec hwf (hopEq ▸ hdec'.2)
    (hopEq ▸ hszEq ▸ hev)
  rwa [hpc] at h

/-- **Verified Straight-Line Pure Block Theorem:** executes any list `ops` of pure RV32IMC +
`{x26, x27}` + local-SRAM instructions in one theorem call, automatically preserving `trapped`,
`pendingWb`, and `ImemMatchesImage`. -/
theorem coreIoExec_bioBlock {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (ops : List (Nat × Operation × Nat))
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hchk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes ops = true)
    (hev : evalBioBlockSafe cfg.cid spInit.toNat ops c₀ sh₀ = some (c₁, sh₁)) :
    (∀ clks : List (BitVec 30), clks.length = ops.length →
      CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] (ops.map (fun t => BitVec.ofNat 32 t.1))) ∧
    c₁.trapped = false ∧ c₁.pendingWb = none ∧
    ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img := by
  induction ops generalizing c₀ sh₀ with
  | nil =>
    simp only [evalBioBlockSafe, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    refine ⟨(fun clks hcl => by
      cases clks with
      | nil => exact CoreIoExec.refl _ _ _
      | cons _ _ => cases hcl), hnt, hnp, him⟩
  | cons hd rest ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [checkBioBlock, Bool.and_eq_true] at hchk
    simp only [evalBioBlockSafe] at hev
    split at hev
    · rename_i hpcB
      have hpc : c₀.pc = BitVec.ofNat 32 pc := beq_iff_eq.mp hpcB
      cases h1 : evalBioOpSafe cfg.cid spInit.toNat op sz c₀ sh₀ with
      | none => rw [h1] at hev; cases hev
      | some p =>
        rcases p with ⟨cM, shM⟩
        rw [h1] at hev
        have ⟨h1Raw, himM⟩ := evalBioOpSafe_sound hok him h1
        have ⟨hntM, hnpM⟩ := evalBioOp_trapped h1Raw
        have hstep1 := coreIoExec_pureStep_at hok pc op sz hpc hnt hnp him hchk.1 h1Raw
        have ⟨hrest, hnt1, hnp1, him1⟩ := ih (hntM.trans hnt) (hnpM.trans hnp) himM hchk.2 hev
        refine ⟨fun clks hcl => ?_, hnt1, hnp1, him1⟩
        have h := coreIoExec_seq hstep1 hrest clks (by simp at hcl ⊢; omega)
        simpa using h
    · cases hev

/-- 16-bit compressed decode at the very end of `.text` (`pc + 2 ≤ cfg.maxBytes`, e.g. `0x94e`
in `c1`, `0x986` in `c2`), where `lo.extractLsb' 0 2 ≠ 3#2` so `bioDecode` ignores the upper
half. -/
theorem img_decode_c16_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {sh : BioSharedState} (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 2 ≤ cfg.maxBytes)
    (op : Operation)
    (hloComp : (chunksGetHw (imgHwChunks cfg.img) (pc / 2)).extractLsb' 0 2 ≠ 3#2)
    (hchk : (match bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) 0#32 with
      | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = 2)
      | none => false) = true) :
    ∃ d, bioDecode (bioFetchHalf cfg.cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cfg.cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.instr.op = op ∧ d.size = 2 := by
  rw [hok.maxBytesEq] at hlt
  have hcode := imemMatchesImage_codeMatches him hok.textFit
  have hImgSz : (imgTextBytes cfg.img).size = 2 * cfg.img.textHalfwords.length := by
    rw [imgTextBytes_size]
    have := hok.textEven
    omega
  have htf := hok.textFit
  rw [packHalfwordsToWords32_length] at htf
  have hlt32 : pc < 2 ^ 32 := by omega
  have hal : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by
    have hmod : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hpcEven]
    wnf_omega
  have hHalf : bioFetchHalf cfg.cid sh (BitVec.ofNat 32 pc) =
      chunksGetHw (imgHwChunks cfg.img) (pc / 2) := by
    have hev : (BitVec.ofNat 32 pc).getLsbD 0 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, Nat.testBit_zero,
        decide_eq_false_iff_not]
      omega
    have h1 : BitVec.ofNat 32 pc + 1#32 = BitVec.ofNat 32 (pc + 1) := by
      apply BitVec.eq_of_toNat_eq; simp
    have hRead : ∀ a : BitVec 32, a.getLsbD 0 = false →
        bioReadHalf cfg.cid sh a =
          bioReadByte cfg.cid sh (a + 1#32) ++ bioReadByte cfg.cid sh a := by
      intro a ha
      have hwa : bioReadWord32 cfg.cid sh (a + 1#32) = bioReadWord32 cfg.cid sh a := by
        unfold bioReadWord32 routeAddr
        rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_bv]
      have hmod0 : a.toNat % 2 = 0 := by
        simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha; omega
      have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
        rw [hbit1, show (a.extractLsb' 0 2).toNat = a.toNat % 4 by simp [BitVec.extractLsb']]
        by_cases h1b : (a.toNat / 2) % 2 = 1 <;> simp [h1b] <;> omega
      have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
        rw [hbit1]
        have haLt := a.isLt
        have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
          omega
        rw [hex]
        by_cases h1b : (a.toNat / 2) % 2 = 1 <;> simp [h1b] <;> omega
      unfold bioReadHalf bioReadByte
      rw [hwa, hl0, hl1]
      cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
    change bioReadHalf cfg.cid sh (BitVec.ofNat 32 pc) = _
    rw [hRead _ hev, h1]
    have ha0 : BitVec.ofNat 32 pc = 0#32 + BitVec.ofNat 32 pc := by simp
    have ha1 : BitVec.ofNat 32 (pc + 1) = 0#32 + BitVec.ofNat 32 (pc + 1) := by simp
    rw [ha0, ha1, hcode.2.2 pc (by rw [hImgSz]; omega),
      hcode.2.2 (pc + 1) (by rw [hImgSz]; omega),
      byteAt_imgTextBytes_eq cfg.img pc hok.textEven (by omega),
      byteAt_imgTextBytes_eq cfg.img (pc + 1) hok.textEven (by omega),
      show (pc + 1) / 2 = pc / 2 by omega, show (pc + 1) % 2 = 1 by omega,
      show pc % 2 = 0 by omega]
    generalize chunksGetHw (imgHwChunks cfg.img) (pc / 2) = v
    wnf_omega
  have hdecIndep : ∀ w : BitVec 32,
      bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) w =
        bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) 0#32 := fun w => by
    unfold bioDecode
    simp [beq_false_of_ne hloComp]
  rw [hal, hHalf, hdecIndep]
  cases hd : bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) 0#32 with
  | none => rw [hd] at hchk; cases hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨d, rfl, hchk.1.1, hchk.1.2, hchk.2⟩

/-- Pure 1-step `CoreIoExec` for a compressed 16-bit instruction at the very end of `.text`. -/
theorem coreIoExec_pureC16_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c c' : BioCoreState} {sh sh' : BioSharedState}
    (pc : Nat) (op : Operation)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hpcEven : pc % 2 = 0) (hlt : pc + 2 ≤ cfg.maxBytes)
    (hloComp : (chunksGetHw (imgHwChunks cfg.img) (pc / 2)).extractLsb' 0 2 ≠ 3#2)
    (hchk : (match bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) 0#32 with
      | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = 2)
      | none => false) = true)
    (hopPure : opUsesOnlyRv32eScratchRegs op = true)
    (hev : evalBioOp cfg.cid op 2 c sh = some (c', sh')) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks c' sh' [] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hopEq, hszEq⟩ :=
    img_decode_c16_at hok him pc hpcEven hlt op hloComp hchk
  have heven : c.pc &&& ~~~1#32 = c.pc := by
    have htf := hok.textFit
    rw [packHalfwordsToWords32_length] at htf
    have := hok.maxBytesEq
    have hlt32 : pc < 2 ^ 32 := by omega
    rw [hpc]
    have hmod : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hpcEven]
    wnf_omega
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_evalBioOp clk hnt hnp heven hdec hwf (hopEq ▸ hopPure)
    (hopEq ▸ hszEq ▸ hev)
  rwa [hpc] at h

/-! ## 3. Unified 1-Step IO Wrappers (FIFO Pop/Push & Event Set/Wait) -/

/-- Boolean certificate for a non-pure IO instruction `(op, sz)` at `pc`. -/
def checkBioIoAt (cs : List (List (BitVec 16))) (maxBytes : Nat)
    (pc : Nat) (op : Operation) (sz : Nat) : Bool :=
  decide (pc % 2 = 0) && decide (pc + 4 ≤ maxBytes) &&
    match bioDecode (chunksGetHw cs (pc / 2))
        (chunksGetHw cs (pc / 2 + 1) ++ chunksGetHw cs (pc / 2)) with
    | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = sz)
    | none => false

theorem img_decode_io_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {sh : BioSharedState} (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (pc : Nat) (op : Operation) (sz : Nat)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes pc op sz = true) :
    ∃ d, bioDecode (bioFetchHalf cfg.cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cfg.cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.instr.op = op ∧ d.size = sz := by
  unfold checkBioIoAt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact img_decode_op_at him hok.textEven hok.textFit pc hchk.1.1
    (hok.maxBytesEq ▸ hchk.1.2) op sz hchk.2

/-- 1-step `CoreIoExec` for `addi rd, x(16+fid), 0` (`rd ∈ x1..x15`). -/
theorem coreIoExec_fifoPop_addi_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {fid : FifoId} {rd : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADDI rd (fifoReg fid) (.int64 0)) sz = true) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                 regs := c.regs.set rd v }
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
        [.fifoPop fid v] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_fifoPop clk hnt hnp hdec hwf hop hrd0 hrd16 hent
  simpa [hpc, hsz] using h

/-- 1-step `CoreIoExec` for `c.mv rd, x(16+fid)` (`ADD rd x0 x(16+fid)`, `rd ∈ x1..x15`). -/
theorem coreIoExec_fifoPop_cmv_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {fid : FifoId} {rd : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADD rd .x0 (fifoReg fid)) sz = true) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                 regs := c.regs.set rd v }
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
        [.fifoPop fid v] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_cmv_fifoPop clk hnt hnp hdec hwf hop hrd0 hrd16 hent
  simpa [hpc, hsz] using h

/-- 1-step `CoreIoExec` for `addi x26, x(16+fid), 0` (FIFO pop into scratch `x26`). -/
theorem coreIoExec_fifoPop_x26_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {fid : FifoId}
    {v : BitVec 32} {rest : List (BitVec 32)} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADDI .x26 (fifoReg fid) (.int64 0)) sz = true) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                 gpioMask := v }
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
        [.fifoPop fid v] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_addi_fifoPop_x26 clk hnt hnp hdec hwf hop hent
  simpa [hpc, hsz] using h

/-- 1-step `CoreIoExec` for `c.mv x(16+fid), rs` (`ADD x(16+fid) x0 rs`, `rs < 16`). -/
theorem coreIoExec_fifoPush_cmv_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {fid : FifoId} {rs : Reg} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADD (fifoReg fid) .x0 rs) sz = true) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) }
        [.fifoPush fid (c.regs.get rs)] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_cmv_fifoPush clk hnt hnp hdec hwf hop hrs hw
  simpa [hpc, hsz] using h

/-- 1-step `CoreIoExec` for `addi x(16+fid), rs, 0` (`rs ∈ {x26, x27}`). -/
theorem coreIoExec_fifoPush_scratch_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {fid : FifoId} {rs : Reg} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hrs : rs = .x26 ∨ rs = .x27) (hw : (sh.fifos.get fid).writable = true)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADDI (fifoReg fid) rs (.int64 0)) sz = true) :
    let v := if rs = .x26 then c.gpioMask else c.eventMask
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
        [.fifoPush fid v] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_addi_fifoPush_scratch clk hnt hnp hdec hwf hop hrs hw
  simpa [hpc, hsz] using h

/-- 1-step `CoreIoExec` for `c.mv x28, rs` (`evSet`, `rs < 16`). -/
theorem coreIoExec_evSet_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {rs : Reg} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hrs : rs.toNat < 16)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADD .x28 .x0 rs) sz = true) :
    let m24 := (c.regs.get rs).extractLsb' 0 24
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }
        { sh with eventBits := sh.eventBits ||| m24 }
        [.evSet m24] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_cmv_evSet clk hnt hnp hdec hwf hop hrs
  simpa [hpc, hsz] using h

/-- 1-step `CoreIoExec` for `c.mv rd, x30` (`evWait`, `rd ∈ x1..x15`). -/
theorem coreIoExec_evWait_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {rd : Reg} (pc sz : Nat)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADD rd .x0 .x30) sz = true) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks
        { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                 regs := c.regs.set rd sh.aggregatedEvents }
        sh [.evWait c.eventMask sh.aggregatedEvents] [BitVec.ofNat 32 pc] := by
  obtain ⟨d, hdec, hwf, hop, hsz⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  refine coreIoExec_one fun clk => ?_
  have h := coreIoExec_cmv_evWait clk hnt hnp hdec hwf hop hrd0 hrd16 hready
  simpa [hpc, hsz] using h

/-- Blocking lemma for `c.mv rd, x30` at `pc`. -/
theorem stepCore_evWait_blocked_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {rd : Reg} (pc sz : Nat) (env : BioCoreEnv)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32)
    (hchk : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.ADD rd .x0 .x30) sz = true) :
    stepCore cfg.cid c sh env = (c, sh, .blocked .event) := by
  obtain ⟨d, hdec, hwf, hop, _⟩ := img_decode_io_at hok him pc _ sz hchk
  rw [← hpc] at hdec
  exact stepCore_cmv_evWait_blocked env hnt hnp hdec hwf hop hm he

/-! ## 4. Composable Streaming Execution (`CoreStreamExec`) -/

/-- Composable multi-segment streaming execution of BIO core `cid`: interleaves verified
`CoreIoExec` segments of core `cid` with external host/peer FIFO & event transitions that
preserve core `cid`'s private 4 KiB local SRAM (`imems.get cid`) and address `filter`. -/
inductive CoreStreamExec (cid : CoreId) :
    BioCoreState → BioSharedState → List BioIoOp → BioCoreState → BioSharedState → Prop
  | refl (c : BioCoreState) (sh : BioSharedState) :
      CoreStreamExec cid c sh [] c sh
  | core {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
      {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)} {n : Nat}
      (hseg : ∀ clks : List (BitVec 30), clks.length = n →
        CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs)
      (hrest : CoreStreamExec cid c₁ sh₁ ops₂ c₂ sh₂) :
      CoreStreamExec cid c₀ sh₀ (ops₁ ++ ops₂) c₂ sh₂
  | env {c₀ c₁ : BioCoreState} {sh₀ sh₀' sh₁ : BioSharedState} {ops : List BioIoOp}
      (himem : sh₀'.imems.get cid = sh₀.imems.get cid)
      (hfilt : sh₀'.filter = sh₀.filter)
      (hrest : CoreStreamExec cid c₀ sh₀' ops c₁ sh₁) :
      CoreStreamExec cid c₀ sh₀ ops c₁ sh₁

theorem CoreStreamExec.trans {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {ops₁ ops₂ : List BioIoOp}
    (h1 : CoreStreamExec cid c₀ sh₀ ops₁ c₁ sh₁)
    (h2 : CoreStreamExec cid c₁ sh₁ ops₂ c₂ sh₂) :
    CoreStreamExec cid c₀ sh₀ (ops₁ ++ ops₂) c₂ sh₂ := by
  induction h1 with
  | refl => simpa using h2
  | core hseg _ ih =>
    rw [List.append_assoc]
    exact .core hseg (ih h2)
  | env him hf _ ih => exact .env him hf (ih h2)

theorem CoreStreamExec.of_coreIoExec {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ops : List BioIoOp} {pcs : List (BitVec 32)} {n : Nat}
    (h : ∀ clks : List (BitVec 30), clks.length = n →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs) :
    CoreStreamExec cid c₀ sh₀ ops c₁ sh₁ := by
  simpa using CoreStreamExec.core h (.refl c₁ sh₁)

/-- Construct a `BioSharedState` ready for an external FIFO refill/drain or event pulse,
preserving core `cid`'s private SRAM and BDMA filter. -/
noncomputable def withFifoAndEvents (sh : BioSharedState)
    (fifos' : Vec4 BioFifo) (ev' : BitVec 24) : BioSharedState :=
  { sh with fifos := fifos', eventBits := ev' }

theorem bioReadWord32_withFifoAndEvents (cid : CoreId) (sh : BioSharedState)
    (fifos' : Vec4 BioFifo) (ev' : BitVec 24) (a : BitVec 32) (ha : a.toNat < 0x1000) :
    bioReadWord32 cid (withFifoAndEvents sh fifos' ev') a = bioReadWord32 cid sh a := by
  rw [bioReadWord32_local_lt cid _ a ha, bioReadWord32_local_lt cid sh a ha]
  rfl

theorem readBioWords_withFifoAndEvents (cid : CoreId) (sh : BioSharedState)
    (fifos' : Vec4 BioFifo) (ev' : BitVec 24) (base : BitVec 32) (n : Nat)
    (hhi : base.toNat + 4 * n ≤ 0x1000) :
    readBioWords cid (withFifoAndEvents sh fifos' ev') base n = readBioWords cid sh base n := by
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid _ base hi, readBioWords_getElem cid sh base hi]
  have hbi : (base + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact bioReadWord32_withFifoAndEvents cid sh fifos' ev' _ hbi

/-- Four empty writable FIFOs. -/
noncomputable def emptyFifos : Vec4 BioFifo :=
  let e : BioFifo := { entries := [], lastRead := 0#32 }
  Vec4.mk e e e e

/-- Single FIFO `fid` loaded with `[v]` (others empty/writable). -/
noncomputable def fifoWithWord (fid : FifoId) (v : BitVec 32) : Vec4 BioFifo :=
  emptyFifos.set fid { entries := [v], lastRead := 0#32 }

theorem emptyFifos_writable (fid : FifoId) : (emptyFifos.get fid).writable = true := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem fifoWithWord_entries (fid : FifoId) (v : BitVec 32) :
    ((fifoWithWord fid v).get fid).entries = [v] := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem fifoWithWord_writable_ne {f1 f2 : FifoId} (hne : f1 ≠ f2) (v : BitVec 32) :
    ((fifoWithWord f1 v).get f2).writable = true := by
  rcases f1 with ⟨a, ha⟩
  rcases f2 with ⟨b, hb⟩
  have hab : a ≠ b := fun h => hne (Fin.ext h)
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hab
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
