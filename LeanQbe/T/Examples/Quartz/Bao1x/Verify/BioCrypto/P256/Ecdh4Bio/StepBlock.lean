/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Parametric 4-Core Reflective Stepping Engine (`Ecdh4Bio.StepBlock`)

Internal/private straight-line block & control-flow stepping engine over `BioIsa.stepCore`
producing `CoreObsIoExec cid` certificates (exact `(pc, memAccess, ioOp)` at every instruction):
1. Fast `coreImemLoaded` + `bioFetchHalf_core` / `bioFetchWord32_core` / `bioDecode_core`.
2. Reflective `MiniOp4` covering ALL RV32IMC+Zmmul ALU/mem ops, BIO FIFO `push`/`pop`,
   **direct ALU FIFO pop (`add rd, rs1, fid`)** for `fe_mul2`, and BIO `evSet`/`evClr`.
3. `decodeSLBlock4` + `evalSLBlock4` + `coreObsIoExec_of_slBlock4` for multi-instruction blocks.
4. Single-step rules for `evWait`, `readClk`, `jal`/`j`, `ret`, `branch` (`beq/bne/blt/bge`),
   `halt` (`.hword 0x0000`), and `park` (`c.j .Lc*_done`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   fifoReg regToFifoId? bv32_even_and_not1 mergeWordMask_all)

@[expose] public section

/-! ## 1. Fast `coreImemLoaded` & Instruction Fetch -/

/-- Fast halfword-level IMEM agreement predicate for core `cid`. -/
def coreImemLoaded (cid : CoreId) (im : Imem) : Prop :=
  ∀ (idx : Nat), idx < coreHwLen cid →
    (if idx % 2 = 1 then (im.readWord (BitVec.ofNat 10 (idx / 2))).extractLsb' 16 16
     else (im.readWord (BitVec.ofNat 10 (idx / 2))).extractLsb' 0 16) = coreHwAt cid idx

private theorem chunksGetHw_eq_flatten :
    ∀ (cs : List (List (BitVec 16))) (i : Nat) (hi : i < cs.flatten.length),
      chunksGetHw cs i = cs.flatten[i]'hi
  | [], _, hi => by simp at hi
  | c :: rest, i, hi => by
    unfold chunksGetHw
    by_cases hlt : i < c.length
    · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some, List.flatten_cons, List.getElem_append_left hlt]
    · simp only [hlt, ↓reduceIte, List.flatten_cons]
      have hge : c.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact chunksGetHw_eq_flatten rest (i - c.length) (by
        simp only [List.flatten_cons, List.length_append] at hi
        omega)

private theorem regionToHwChunks_flatten (r : BioTextRegion) :
    (regionToHwChunks r).flatten = r.toHalfwords := by
  cases r with
  | exec cs => rfl
  | haltTrap n => simp [regionToHwChunks, BioTextRegion.toHalfwords]
  | inlinePool ws => simp [regionToHwChunks, BioTextRegion.toHalfwords]

private theorem coreHwChunks_flatten (cid : CoreId) :
    (coreHwChunks cid).flatten = (imgOfCore cid).textHalfwords := by
  unfold coreHwChunks BioCryptoImage.textHalfwords
  induction (imgOfCore cid).textRegions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_append, regionToHwChunks_flatten, ih,
      regionsToHalfwords]

theorem coreHwAt_eq (cid : CoreId) (idx : Nat) (hi : idx < coreHwLen cid) :
    coreHwAt cid idx =
      (imgOfCore cid).textHalfwords[idx]'(by rw [coreTextHws_len]; exact hi) := by
  unfold coreHwAt
  have hlen : (coreHwChunks cid).flatten.length = coreHwLen cid := by
    rw [coreHwChunks_flatten, coreTextHws_len]
  have h1 := chunksGetHw_eq_flatten (coreHwChunks cid) idx (by omega)
  rw [h1]
  have hf := coreHwChunks_flatten cid
  grind

private theorem packHalfwords_getElem_full :
    ∀ (hws : List (BitVec 16)) (i : Nat) (hi : i < (packHalfwordsToWords32 hws).length),
      (packHalfwordsToWords32 hws)[i]'hi =
        (if h1 : 2 * i + 1 < hws.length then hws[2 * i + 1]'h1 else 0#16) ++
          hws[2 * i]'(by
            rw [packHalfwordsToWords32_length] at hi
            omega)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | [lo], 0, _ => rfl
  | [lo], i + 1, hi => by simp [packHalfwordsToWords32] at hi
  | lo :: hi :: rest, 0, _ => rfl
  | lo :: hi :: rest, i + 1, hlt => by
    simp only [packHalfwordsToWords32, List.getElem_cons_succ]
    have hlt' : i < (packHalfwordsToWords32 rest).length := by
      simp [packHalfwordsToWords32] at hlt
      omega
    have h2i : 2 * i < rest.length := by
      rw [packHalfwordsToWords32_length] at hlt'
      omega
    rw [packHalfwords_getElem_full rest i hlt']
    have hLo : (lo :: hi :: rest)[2 * (i + 1)]'(by simp; omega) = rest[2 * i]'h2i := by
      have h : (lo :: hi :: rest)[2 * i + 2]'(by simp; omega) = rest[2 * i]'h2i := rfl
      simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using h
    by_cases h1 : 2 * i + 1 < rest.length
    · have hHi : (hi :: rest)[2 * (i + 1)]'(by simp; omega) = rest[2 * i + 1]'h1 := by
        have h : (hi :: rest)[2 * i + 2]'(by simp; omega) = rest[2 * i + 1]'h1 := rfl
        simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using h
      have h1' : 2 * (i + 1) + 1 < (lo :: hi :: rest).length := by simp; omega
      simp only [h1, h1', ↓reduceDIte, hHi, hLo]
    · have h1' : ¬(2 * (i + 1) + 1 < (lo :: hi :: rest).length) := by simp; omega
      simp only [h1, h1', ↓reduceDIte, hLo]

theorem coreImemLoaded_of_imemMatchesImage (cid : CoreId) {im : Imem}
    (h : ImemMatchesImage im (imgOfCore cid)) : coreImemLoaded cid im := by
  intro idx hi
  have hhw := coreTextHws_len cid
  have hltPack : idx / 2 < (packHalfwordsToWords32 (imgOfCore cid).textHalfwords).length := by
    rw [packHalfwordsToWords32_length, hhw]
    omega
  have hltImem : idx / 2 < (imemWordsOfImage (imgOfCore cid)).length := by
    unfold imemWordsOfImage
    rw [List.length_append]
    omega
  have hw := h (idx / 2) hltImem
  have hget : (imemWordsOfImage (imgOfCore cid))[idx / 2]'hltImem =
      (packHalfwordsToWords32 (imgOfCore cid).textHalfwords)[idx / 2]'hltPack :=
    List.getElem_append_left hltPack
  rw [hw, hget, packHalfwords_getElem_full, coreHwAt_eq cid idx hi]
  by_cases hodd : idx % 2 = 1
  · have h1 : 2 * (idx / 2) + 1 < (imgOfCore cid).textHalfwords.length := by omega
    have hidx : 2 * (idx / 2) + 1 = idx := by omega
    simp only [hodd, ↓reduceIte, hidx]
    split
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      grind
    · next hnot => exact absurd (hidx ▸ h1) hnot
  · have hidx : 2 * (idx / 2) = idx := by omega
    simp only [hodd, ↓reduceIte, hidx]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind

theorem bioReadWord32_of_local (cid : CoreId) {sh : BioSharedState} {a : BitVec 32}
    (h : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hle : (a &&& ~~~3#32).toNat ≤ a.toNat := Nat.and_le_left
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hwIdx : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h3 : (~~~3#32 : BitVec 32).getLsbD (2 + i) = true := by
      have : ∀ k : Fin 30, (~~~3#32 : BitVec 32).getLsbD (2 + k.val) = true := by decide
      exact this ⟨i, by omega⟩
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and, h3, Bool.and_true]
  unfold bioReadWord32 routeAddr
  simp only [htop, ↓reduceIte, hwIdx]

theorem bioWriteWord32_of_local (cid : CoreId) (sh : BioSharedState) {a : BitVec 32}
    (h : a.toNat < 0x1000) (v : BitVec 32) :
    bioWriteWord32 cid sh a v =
      { sh with
        imems := sh.imems.set cid ((sh.imems.get cid).writeWord (a.extractLsb' 2 10) v) } := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hle : (a &&& ~~~3#32).toNat ≤ a.toNat := Nat.and_le_left
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hwIdx : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h3 : (~~~3#32 : BitVec 32).getLsbD (2 + i) = true := by
      have : ∀ k : Fin 30, (~~~3#32 : BitVec 32).getLsbD (2 + k.val) = true := by decide
      exact this ⟨i, by omega⟩
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and, h3, Bool.and_true]
  unfold bioWriteWord32 bioWriteMasked routeAddr
  simp only [htop, ↓reduceIte, hwIdx, WordMem.writeMasked,
    show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, mergeWordMask_all]

theorem bioFetchHalf_core (cid : CoreId) {sh : BioSharedState}
    (hload : coreImemLoaded cid (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < coreTextBytes cid) :
    bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32) = coreHwAt cid (pc / 2) := by
  have htb := coreTextBytes_lt_0x1000 cid
  have htbe := coreTextBytes_even cid
  have hmask := bv32_even_and_not1 heven (by omega)
  have hlt1000 : (BitVec.ofNat 32 pc).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]
    omega
  have hidx : (BitVec.ofNat 32 pc).extractLsb' 2 10 = BitVec.ofNat 10 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hb1 : (BitVec.ofNat 32 pc).getLsbD 1 = decide ((pc / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    by_cases hm : (pc / 2) % 2 = 1 <;> simp [hm]
  rw [hmask]
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_local cid hlt1000, hidx, hb1]
  have hhw := hload (pc / 2) (by unfold coreHwLen; omega)
  rw [show (pc / 2) / 2 = pc / 4 by omega] at hhw
  by_cases hm : (pc / 2) % 2 = 1 <;> simpa [hm] using hhw

theorem bioFetchWord32_core (cid : CoreId) {sh : BioSharedState}
    (hload : coreImemLoaded cid (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc + 2 < coreTextBytes cid) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32) =
      coreHwAt cid (pc / 2 + 1) ++ coreHwAt cid (pc / 2) := by
  have htb := coreTextBytes_lt_0x1000 cid
  have hmask := bv32_even_and_not1 heven (by omega)
  have hadd2 : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hmask2 := bv32_even_and_not1 (pc := pc + 2) (by omega) (by omega)
  have h1 := bioFetchHalf_core cid hload heven (by omega)
  have h2 := bioFetchHalf_core cid hload (pc := pc + 2) (by omega) hlt
  rw [hmask] at h1 ⊢
  rw [hmask2] at h2
  rw [show (pc + 2) / 2 = pc / 2 + 1 by omega] at h2
  unfold bioFetchWord32
  rw [hadd2]
  exact (congrArg (· ++ _) h2).trans (congrArg (_ ++ ·) h1)

theorem bioDecode_core (cid : CoreId) {sh : BioSharedState}
    (hload : coreImemLoaded cid (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < coreTextBytes cid)
    (h16 : pc + 2 < coreTextBytes cid ∨ (coreHwAt cid (pc / 2)).extractLsb' 0 2 ≠ 3#2) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
              (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) =
      coreDecodeAt cid pc := by
  rw [bioFetchHalf_core cid hload heven hlt]
  rcases h16 with hlt2 | hcomp
  · rw [bioFetchWord32_core cid hload heven hlt2]
    unfold coreDecodeAt bioDecode
    by_cases h32 : ((coreHwAt cid (pc / 2)).extractLsb' 0 2 == 3#2) = true <;> simp [h32]
  · unfold coreDecodeAt bioDecode
    simp [beq_false_of_ne hcomp]

theorem coreRodataLen_exact (cid : CoreId) :
    (imgOfCore cid).rodataWords.length = coreRodataLen cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem rodata_readWord_of_imem (cid : CoreId) {im : Imem}
    (him : ImemMatchesImage im (imgOfCore cid)) {j : Nat} (hj : j < coreRodataLen cid) :
    im.readWord (BitVec.ofNat 10 (coreRodataWord cid + j)) =
      (imgOfCore cid).rodataWords[j]'(by rw [coreRodataLen_exact]; exact hj) := by
  have hpack : (packHalfwordsToWords32 (imgOfCore cid).textHalfwords).length =
      coreRodataWord cid := by
    rw [packHalfwordsToWords32_length, coreTextHws_len]
    rfl
  have hlt : coreRodataWord cid + j < (imemWordsOfImage (imgOfCore cid)).length := by
    unfold imemWordsOfImage
    rw [List.length_append, hpack, coreRodataLen_exact]
    omega
  rw [him (coreRodataWord cid + j) hlt]
  have hge : (packHalfwordsToWords32 (imgOfCore cid).textHalfwords).length ≤
      coreRodataWord cid + j := by omega
  have hget : (imemWordsOfImage (imgOfCore cid))[coreRodataWord cid + j]'hlt =
      (imgOfCore cid).rodataWords[coreRodataWord cid + j -
        (packHalfwordsToWords32 (imgOfCore cid).textHalfwords).length]'(by
          rw [hpack, coreRodataLen_exact]
          omega) :=
    List.getElem_append_right hge
  rw [hget]
  congr 1
  omega

/-! ## 2. Reflective Straight-Line Micro-Operations (`MiniOp4`) & Decoder -/

/-- Binary register-register ALU/Zmmul operations across `p256_ecdh_4core_c{0,1,2,3}`. -/
inductive BinOp4 where
  | add | sub | xor | and | or | sltu | sll | srl | mul | mulh | mulhsu | mulhu
  deriving DecidableEq, Repr

/-- Immediate ALU/shift/LUI/AUIPC operations across `p256_ecdh_4core_c{0,1,2,3}`. -/
inductive ImmOp4 where
  | addi | andi | xori | sltiu | slli | srli | srai | lui | auipc
  deriving DecidableEq, Repr

/-- Straight-line micro-operation (including direct ALU FIFO pop `add rd, rs1, fid`). -/
inductive MiniOp4 where
  | nop
  | bin (op : BinOp4) (rd rs1 rs2 : Reg)
  | imm (op : ImmOp4) (rd rs1 : Reg) (v : Int64)
  | lw (rd base : Reg) (ofs : Int64)
  | sw (rs2 base : Reg) (ofs : Int64)
  | fifoPush (fid : FifoId) (rs : Reg)
  | fifoPushZero (fid : FifoId)
  | fifoPop (rd : Reg) (fid : FifoId)
  | addFifoPop (rd rs1 : Reg) (fid : FifoId)
  | evSet (rs : Reg)
  | evClr (rs : Reg)
  deriving DecidableEq, Repr

noncomputable def evalBinOp4 : BinOp4 → BitVec 32 → BitVec 32 → BitVec 32
  | .add,    a, b => a + b
  | .sub,    a, b => a - b
  | .xor,    a, b => a ^^^ b
  | .and,    a, b => a &&& b
  | .or,     a, b => a ||| b
  | .sltu,   a, b => if a.ult b then 1#32 else 0#32
  | .sll,    a, b => a <<< (b.toNat % 32)
  | .srl,    a, b => a.ushiftRight (b.toNat % 32)
  | .mul,    a, b => a * b
  | .mulh,   a, b => rvMulh a b
  | .mulhsu, a, b => rvMulhsu a b
  | .mulhu,  a, b => rvMulhu a b

noncomputable def evalImmOp4 (pc : BitVec 32) : ImmOp4 → BitVec 32 → Int64 → BitVec 32
  | .addi,  a, v => a + v.toBitVec.setWidth 32
  | .andi,  a, v => a &&& v.toBitVec.setWidth 32
  | .xori,  a, v => a ^^^ v.toBitVec.setWidth 32
  | .sltiu, a, v => if a.ult (v.toBitVec.setWidth 32) then 1#32 else 0#32
  | .slli,  a, v => a <<< v.toBitVec.toNat
  | .srli,  a, v => a.ushiftRight v.toBitVec.toNat
  | .srai,  a, v => a.sshiftRight v.toBitVec.toNat
  | .lui,   _, v => (v.toBitVec.setWidth 32) <<< 12
  | .auipc, _, v => pc + ((v.toBitVec.setWidth 32) <<< 12)

def noGpioReg (r : Reg) : Bool :=
  r != .x21 && r != .x22 && r != .x23 && r != .x24 && r != .x25

def noGpioDecoded (d : DecodedBioInstr) : Bool :=
  ((d.raddr1 != .x21 && d.raddr2 != .x21) ||
    (!d.ren1 && !d.ren2 &&
      match d.instr.op with
      | .JAL rd (.int64 _) => decide (d.rd = if rd == .x0 then none else some rd)
      | _ => false)) &&
  match d.rd with
  | some rd => noGpioReg rd
  | none => true

def opToMini4? : Operation → Option MiniOp4
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      if rd == .x28 then if isSReg rs2 then some (.evSet rs2) else none
      else if rd == .x29 then if isSReg rs2 then some (.evClr rs2) else none
      else match regToFifoId? rd, regToFifoId? rs2 with
      | some fid, none => if isSReg rs2 then some (.fifoPush fid rs2) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none => if isWritableSReg rd && isSReg rs2 then some (.bin .add rd rs1 rs2) else none
      | _, _ => none
    else match regToFifoId? rs2 with
    | some fid =>
      if isWritableSReg rd && isSReg rs1 then some (.addFifoPop rd rs1 fid) else none
    | none =>
      if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .add rd rs1 rs2) else none
  | .SUB rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sub rd rs1 rs2) else none
  | .XOR rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .xor rd rs1 rs2) else none
  | .AND rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .and rd rs1 rs2) else none
  | .OR rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .or rd rs1 rs2) else none
  | .SLTU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sltu rd rs1 rs2) else none
  | .SLL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sll rd rs1 rs2) else none
  | .SRL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .srl rd rs1 rs2) else none
  | .MUL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mul rd rs1 rs2) else none
  | .MULH rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulh rd rs1 rs2) else none
  | .MULHSU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhsu rd rs1 rs2) else none
  | .MULHU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhu rd rs1 rs2) else none
  | .ADDI rd rs1 (.int64 imm) =>
    if imm == 0 then
      if rd == .x0 && rs1 == .x0 then some .nop
      else match regToFifoId? rd, regToFifoId? rs1 with
      | some fid, none =>
        if rs1 == .x0 then some (.fifoPushZero fid)
        else if isSReg rs1 then some (.fifoPush fid rs1) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none => if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 0) else none
      | _, _ => none
    else if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 imm) else none
  | .ANDI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .andi rd rs1 imm) else none
  | .XORI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .xori rd rs1 imm) else none
  | .SLTIU rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .sltiu rd rs1 imm) else none
  | .SLLI rd rs1 sh =>
    if sh < 32 && isWritableSReg rd && isSReg rs1 then
      some (.imm .slli rd rs1 (Int64.ofNat sh))
    else none
  | .SRLI rd rs1 sh =>
    if sh < 32 && isWritableSReg rd && isSReg rs1 then
      some (.imm .srli rd rs1 (Int64.ofNat sh))
    else none
  | .SRAI rd rs1 sh =>
    if sh < 32 && isWritableSReg rd && isSReg rs1 then
      some (.imm .srai rd rs1 (Int64.ofNat sh))
    else none
  | .LUI rd (.int64 imm) =>
    if isWritableSReg rd then some (.imm .lui rd .x0 imm) else none
  | .AUIPC rd (.int64 imm) =>
    if isWritableSReg rd then some (.imm .auipc rd .x0 imm) else none
  | .LW rd ⟨base, .int64 ofs⟩ =>
    if isWritableSReg rd && isSReg base then some (.lw rd base ofs) else none
  | .SW rs2 ⟨base, .int64 ofs⟩ =>
    if isSReg rs2 && isSReg base then some (.sw rs2 base ofs) else none
  | _ => none

/-- Exact `bioCoreMemAccess` produced by `op` at state `c`. -/
def mini4MemAccess (op : MiniOp4) (c : BioCoreState) : Option (Bool × BitVec 32 × Nat) :=
  match op with
  | .lw _ base ofs => some (false, getSReg c base + ofs.toBitVec.setWidth 32, 4)
  | .sw _ base ofs => some (true, getSReg c base + ofs.toBitVec.setWidth 32, 4)
  | _ => none

/-- Decode a straight-line micro-op at byte offset `pc` of core `cid`, certifying
well-formedness, zero GPIO access, and exact `decodeMemAccessSpec` agreement! -/
noncomputable def decodeMini4At (cid : CoreId) (pc : Nat) : Option (MiniOp4 × Nat) :=
  if pc % 2 == 0 && pc < coreTextBytes cid &&
      (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) then
    let lo := coreHwAt cid (pc / 2)
    let hi := coreHwAt cid (pc / 2 + 1)
    let w32 := if lo.extractLsb' 0 2 == 3#2 then hi ++ lo else 0#16 ++ lo
    match bioDecode lo w32 with
    | some d =>
      if bioWellFormedInstr d && noGpioDecoded d &&
          (decodeMemAccessSpec lo w32 == opMemAccessSpec d.instr.op) then
        match opToMini4? d.instr.op with
        | some op => some (op, d.size)
        | none => none
      else none
    | none => none
  else none

noncomputable def decodeSLBlock4 (cid : CoreId) : Nat → Nat → Option (List (Nat × MiniOp4 × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match decodeMini4At cid pc with
    | none => none
    | some (op, sz) =>
      match decodeSLBlock4 cid (pc + sz) n with
      | none => none
      | some rest => some ((pc, op, sz) :: rest)

def Mini4Pre (cid : CoreId) (op : MiniOp4) (c : BioCoreState) (pops : List (BitVec 32)) : Prop :=
  match op with
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _
  | .evSet _ | .evClr _ => True
  | .lw _ base ofs => isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs => isCoreStackAddr cid (getSReg c base + ofs.toBitVec.setWidth 32)
  | .fifoPop _ _ | .addFifoPop _ _ _ => pops ≠ []

noncomputable def execMini4 (op : MiniOp4) (sz : Nat)
    (c : BioCoreState) (im : Imem) (pops : List (BitVec 32)) :
    BioCoreState × Imem × List (BitVec 32) × CoreStepSpec :=
  let nextPc := c.pc + BitVec.ofNat 32 sz
  let ma := mini4MemAccess op c
  match op with
  | .nop => ({ c with pc := nextPc }, im, pops, (c.pc, ma, .pure))
  | .bin bop rd rs1 rs2 =>
    ({ setSReg c rd (evalBinOp4 bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
     im, pops, (c.pc, ma, .pure))
  | .imm iop rd rs1 v =>
    ({ setSReg c rd (evalImmOp4 c.pc iop (getSReg c rs1) v) with pc := nextPc },
     im, pops, (c.pc, ma, .pure))
  | .lw rd base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    ({ setSReg c rd v with pc := nextPc }, im, pops, (c.pc, ma, .pure))
  | .sw rs2 base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := im.writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    ({ c with pc := nextPc }, im', pops, (c.pc, ma, .pure))
  | .fifoPush fid rs =>
    ({ c with pc := nextPc }, im, pops, (c.pc, ma, .fifoPush fid (getSReg c rs)))
  | .fifoPushZero fid =>
    ({ c with pc := nextPc }, im, pops, (c.pc, ma, .fifoPush fid 0#32))
  | .fifoPop rd fid =>
    let v := pops.headD 0#32
    ({ setSReg c rd v with pc := nextPc }, im, pops.tail, (c.pc, ma, .fifoPop fid v))
  | .addFifoPop rd rs1 fid =>
    let v := pops.headD 0#32
    ({ setSReg c rd (getSReg c rs1 + v) with pc := nextPc },
     im, pops.tail, (c.pc, ma, .fifoPop fid v))
  | .evSet rs =>
    ({ c with pc := nextPc }, im, pops, (c.pc, ma, .evSet ((getSReg c rs).setWidth 24)))
  | .evClr rs =>
    ({ c with pc := nextPc }, im, pops, (c.pc, ma, .evClr ((getSReg c rs).setWidth 24)))

noncomputable def evalSLBlock4 : List (Nat × MiniOp4 × Nat) →
    BioCoreState → Imem → List (BitVec 32) →
    BioCoreState × Imem × List (BitVec 32) × List CoreStepSpec
  | [], c, im, pops => (c, im, pops, [])
  | (_, op, sz) :: rest, c, im, pops =>
    let (c1, im1, pops1, st) := execMini4 op sz c im pops
    let (c2, im2, pops2, tr) := evalSLBlock4 rest c1 im1 pops1
    (c2, im2, pops2, st :: tr)

def SLBlock4Pre (cid : CoreId) : List (Nat × MiniOp4 × Nat) →
    BioCoreState → Imem → List (BitVec 32) → Prop
  | [], _, _, _ => True
  | (_, op, sz) :: rest, c, im, pops =>
    Mini4Pre cid op c pops ∧
    let (c1, im1, pops1, _) := execMini4 op sz c im pops
    SLBlock4Pre cid rest c1 im1 pops1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
