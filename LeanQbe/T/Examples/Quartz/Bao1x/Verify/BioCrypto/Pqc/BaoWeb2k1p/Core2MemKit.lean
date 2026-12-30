/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CodecMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.StaticCerts2k1p
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Image Layout, Word/Halfword SWAR `Mem 32` Model, & Fetch Certs (`Core2MemKit`)

Kraken `Mem 32` (`W32` + `W16` SWAR) SRAM framing and image-slice certificates for the live
BaoWeb `2K+1P` ML-KEM-768 Core 2 Poly Engine (`baoweb_2k1p_768_c2`):
- `.text` (`0x000..0x758`, `470` words), `.rodata` (`0x758..0x8c0`, `90` words = `180` u16),
- Stack (`0x9e0..0x1000`, `392` words = `784` u16): header `0..31(sp)`, `POLY1 = 32..543(sp)`
  (words `8..135`), `POLY0 = 544..1055(sp)` (words `136..263`), `ACC_HI = 1056..1567(sp)`
  (words `264..391`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `baoweb_2k1p_768_c2` IMEM Image & Fast Decode Table -/

/-- Exact 560-word 32-bit IMEM image of `baoweb_2k1p_768_c2` (`470` `.text` + `90` `.rodata`). -/
def core2ImemWords : List (BitVec 32) :=
  imemWordsOfImage baoweb_2k1p_768_c2

/-- Core 2 IMEM holds every 32-bit word of `baoweb_2k1p_768_c2` at words `0..559`. -/
def Core2ImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 2) baoweb_2k1p_768_c2

theorem core2TextWords_length :
    (packHalfwordsToWords32 baoweb_2k1p_768_c2.textHalfwords).length = 470 := by
  have hcert := checkPqcCryptoImage_sound baoweb_2k1p_768_c2 baoweb_2k1p_768_c2_cert
  have htxt := hcert.2.2.2.2.1
  have hsz := baoweb_2k1p_768_sizes_and_sram.2.2.2.2.2.2.2.2.1
  rw [hsz] at htxt
  rw [packHalfwordsToWords32_length]
  omega

theorem core2ImemWords_length : core2ImemWords.length = 560 := by
  simp only [core2ImemWords, imemWordsOfImage, List.length_append, core2TextWords_length]
  change 470 + core2RodataWords.length = 560
  rw [core2RodataWords_length]

theorem core2Rodata_in_imem (i : Nat) (hi : i < 90) :
    core2ImemWords[470 + i]'(by rw [core2ImemWords_length]; omega) =
      core2RodataWords[i]'(by rw [core2RodataWords_length]; exact hi) := by
  have hge : (packHalfwordsToWords32 baoweb_2k1p_768_c2.textHalfwords).length ≤ 470 + i := by
    rw [core2TextWords_length]; omega
  simp only [core2ImemWords, imemWordsOfImage]
  rw [List.getElem_append_right hge]
  simp only [core2TextWords_length, Nat.add_sub_cancel_left]
  rfl

/-- Exact 1,880-byte `.text` image of `baoweb_2k1p_768_c2` mapped at `0#32`. -/
def core2TextImg : ByteArray :=
  ByteArray.mk (words32ToBytes (core2ImemWords.take 470)).toArray

theorem core2TextImg_size : core2TextImg.size = 1880 := by
  have hlen : (core2ImemWords.take 470).length = 470 := by
    rw [List.length_take, core2ImemWords_length]; omega
  simp only [core2TextImg, ByteArray.size, List.size_toArray, words32ToBytes_length, hlen]

private theorem localWord2_eq_imem (sh : BioSharedState) (idx : Nat) (hidx : idx < 1024) :
    bioReadWord32 2 sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get 2).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  apply congrArg (sh.imems.get 2).readWord
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

private theorem bioReadByte2_local (sh : BioSharedState) (idx lane : Nat)
    (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte 2 sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get 2).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have hw : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get 2).readWord (BitVec.ofNat 10 idx) := by
    rw [← localWord2_eq_imem sh idx hidx]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte
  rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem words32ToBytes_getElem_bv (ws : List (BitVec 32)) (off : Nat)
    (hoff : off < 4 * ws.length) :
    ((words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact hoff)).toBitVec =
      (ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8 := by
  induction ws generalizing off with
  | nil => simp at hoff
  | cons w rest ih =>
    simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
    match off with
    | 0 | 1 | 2 | 3 => rfl
    | off' + 4 =>
      have ho' : off' < 4 * rest.length := by simp at hoff; omega
      simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'

theorem core2Text_codeMatches {sh : BioSharedState} (him : Core2ImemLoaded sh.imems) :
    bioCodeMatchesImage 2 sh core2TextImg 0#32 := by
  have hsz := core2TextImg_size
  have hlen : (core2ImemWords.take 470).length = 470 := by
    rw [List.length_take, core2ImemWords_length]; omega
  refine ⟨by rw [hsz]; decide, fun off hoff => Or.inl (by
      rw [hsz] at hoff; simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega), fun off hoff => ?_⟩
  have hoff' : off < 1880 := hsz ▸ hoff
  have haddr : 0#32 + BitVec.ofNat 32 off = BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zero_add, BitVec.toNat_ofNat]
    omega
  rw [haddr, bioReadByte2_local sh (off / 4) (off % 4) (by omega) (by omega)]
  have hidx : off / 4 < (imemWordsOfImage baoweb_2k1p_768_c2).length := by
    change off / 4 < core2ImemWords.length; rw [core2ImemWords_length]; omega
  rw [him (off / 4) hidx]
  unfold byteAt
  rw [dite_eq_left hoff]
  change _ = ((words32ToBytes (core2ImemWords.take 470))[off]'(by
    rw [words32ToBytes_length, hlen]; omega)).toBitVec
  rw [words32ToBytes_getElem_bv _ off (by rw [hlen]; omega)]
  simp [List.getElem_take, core2ImemWords]

/-- O(1) word-indexed fetch check for any aligned 32-bit (`sz = 4, pc % 4 = 0`) or 16-bit
compressed (`sz = 2, pc % 2 = 0`) instruction inside `core2ImemWords.take 470`. -/
def checkCore2InstrAt (pc sz : Nat) (ins : Instr) : Bool :=
  if pc + sz ≤ 1880 then
    let w := core2ImemWords.getD (pc / 4) 0#32
    if sz == 4 then
      (pc % 4 == 0) && ((w.extractLsb' 0 2) == 3#2) && decide (decode32 .RV32 w = some ins)
    else if sz == 2 then
      if pc % 4 == 0 then
        let lo := w.extractLsb' 0 16
        !(lo.extractLsb' 0 2 == 3#2) && decide (decode16 .RV32 lo = some ins)
      else if pc % 4 == 2 then
        let hi := w.extractLsb' 16 16
        !(hi.extractLsb' 0 2 == 3#2) && decide (decode16 .RV32 hi = some ins)
      else false
    else false
  else false

/-- Check a batch of `(pc, sz, ins)` entries against `core2ImemWords` in linear time. -/
def checkCore2Instrs (entries : List (Nat × Nat × Instr)) : Bool :=
  entries.all fun (pc, sz, ins) => checkCore2InstrAt pc sz ins

private theorem byteAt_core2TextImg (off : Nat) (hoff : off < 1880) :
    (byteAt core2TextImg off).toBitVec =
      (core2ImemWords.getD (off / 4) 0#32).extractLsb' (8 * (off % 4)) 8 := by
  have hsz := core2TextImg_size
  have hlen : (core2ImemWords.take 470).length = 470 := by
    rw [List.length_take, core2ImemWords_length]; omega
  unfold byteAt
  rw [dite_eq_left (by rw [hsz]; exact hoff)]
  change ((words32ToBytes (core2ImemWords.take 470))[off]'(by
    rw [words32ToBytes_length, hlen]; omega)).toBitVec = _
  rw [words32ToBytes_getElem_bv _ off (by rw [hlen]; omega), List.getElem_take]
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show off / 4 < core2ImemWords.length by rw [core2ImemWords_length]
                                                                      omega),
    Option.getD_some]

private theorem readU16LE_core2TextImg (pc : Nat) (h2 : pc + 2 ≤ 1880) (heven : pc % 2 = 0) :
    readU16LE core2TextImg pc =
      if pc % 4 = 0 then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
      else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16 := by
  unfold readU16LE
  rw [byteAt_core2TextImg (pc + 1) (by omega), byteAt_core2TextImg pc (by omega)]
  have hdiv : (pc + 1) / 4 = pc / 4 := by omega
  rw [hdiv]
  by_cases h4 : pc % 4 = 0
  · have hm1 : (pc + 1) % 4 = 1 := by omega
    simp only [h4, hm1, ↓reduceIte]
    generalize core2ImemWords.getD (pc / 4) 0#32 = w
    wnf_bv
  · have hm0 : pc % 4 = 2 := by omega
    have hm1 : (pc + 1) % 4 = 3 := by omega
    simp only [hm0, hm1]
    generalize core2ImemWords.getD (pc / 4) 0#32 = w
    wnf_bv

private theorem readU32LE_core2TextImg (pc : Nat) (h4 : pc + 4 ≤ 1880) (hal : pc % 4 = 0) :
    readU32LE core2TextImg pc = core2ImemWords.getD (pc / 4) 0#32 := by
  unfold readU32LE
  rw [byteAt_core2TextImg (pc + 3) (by omega), byteAt_core2TextImg (pc + 2) (by omega),
    byteAt_core2TextImg (pc + 1) (by omega), byteAt_core2TextImg pc (by omega)]
  rw [show (pc + 3) / 4 = pc / 4 by omega, show (pc + 2) / 4 = pc / 4 by omega,
    show (pc + 1) / 4 = pc / 4 by omega, show (pc + 3) % 4 = 3 by omega,
    show (pc + 2) % 4 = 2 by omega, show (pc + 1) % 4 = 1 by omega, hal]
  generalize core2ImemWords.getD (pc / 4) 0#32 = w
  wnf_bv

/-- Soundness of `checkCore2InstrAt`: O(1) fetch-decode into `Kraken.RISCV.ByteSem.fetchDecode`. -/
theorem fetchDecode_of_checkCore2InstrAt {pc sz : Nat} {ins : Instr}
    (h : checkCore2InstrAt pc sz ins = true) :
    fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) = some (sz, ins) := by
  unfold checkCore2InstrAt at h
  split at h
  · rename_i hfit
    have hpcU : (Int64.ofNat pc).toUInt64.toNat = pc := by
      have h1 : (Int64.ofNat pc).toUInt64 = UInt64.ofNat pc := rfl
      rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hin : pcInImage 0#32 1880 (Int64.ofNat pc) := by
      refine ⟨by decide, by rw [hpcU]; exact Nat.zero_le _, ?_⟩
      rw [hpcU]
      by_cases hsz0 : sz = 0
      · subst hsz0; simp at h
      · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega
    unfold fetchDecode
    rw [core2TextImg_size]
    simp only [hin, ↓reduceIte, Config.rv32imc, Config.ialign, hpcU, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.sub_zero]
    split at h
    · rename_i hsz4
      have hszEq : sz = 4 := beq_iff_eq.mp hsz4
      subst hszEq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨hal4, hlo3⟩, hdec⟩
      have hal2 : pc % 2 = 0 := by omega
      have h2 : pc + 2 ≤ 1880 := by omega
      simp only [hal2, h2, hfit, ↓reduceIte, readU16LE_core2TextImg pc h2 hal2, hal4,
        readU32LE_core2TextImg pc hfit hal4]
      have h32 : ((core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 = 3#2 := by
        rw [← hlo3]; generalize core2ImemWords.getD (pc / 4) 0#32 = w; wnf_bv
      simp only [h32, beq_self_eq_true, ↓reduceIte, Config.hasExt32, Bool.or_self, hdec]
    · split at h
      · rename_i _ hsz2
        have hszEq : sz = 2 := beq_iff_eq.mp hsz2
        subst hszEq
        split at h
        · rename_i h4
          have hal4 : pc % 4 = 0 := beq_iff_eq.mp h4
          have hal2 : pc % 2 = 0 := by omega
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
            decide_eq_true_eq] at h
          simp only [hal2, hfit, ↓reduceIte, readU16LE_core2TextImg pc hfit hal2, hal4,
            beq_false_of_ne h.1, Bool.false_eq_true, h.2]
        · split at h
          · rename_i hne0 h4
            have hal4 : pc % 4 = 2 := beq_iff_eq.mp h4
            have hal2 : pc % 2 = 0 := by omega
            have hne4 : ¬ (pc % 4 = 0) := by omega
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
              decide_eq_true_eq] at h
            simp only [hal2, hfit, ↓reduceIte, readU16LE_core2TextImg pc hfit hal2, hne4,
              beq_false_of_ne h.1, Bool.false_eq_true, h.2]
          · cases h
      · cases h
  · cases h

theorem fetchDecode_of_checkCore2Instrs {entries : List (Nat × Nat × Instr)} {pc sz : Nat}
    {ins : Instr} (h : checkCore2Instrs entries = true) (hm : (pc, sz, ins) ∈ entries) :
    fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) = some (sz, ins) :=
  fetchDecode_of_checkCore2InstrAt (List.all_eq_true.mp h (pc, sz, ins) hm)

/-! ## 2. Word- & Halfword-Backed Kraken `Mem 32` Model (`.rodata` + 1,568 B Stack) -/

/-- Functional 32-bit word update on the 392-word Core 2 stack (`0x9e0..0x1000`). -/
noncomputable def c2StackSet (st : Fin 392 → BitVec 32) (i : Fin 392) (v : BitVec 32) :
    Fin 392 → BitVec 32 :=
  fun j => if j = i then v else st j

@[simp] theorem c2StackSet_same (st : Fin 392 → BitVec 32) (i : Fin 392) (v : BitVec 32) :
    c2StackSet st i v i = v := by simp [c2StackSet]

@[simp] theorem c2StackSet_ne (st : Fin 392 → BitVec 32) {i j : Fin 392} (hne : j ≠ i)
    (v : BitVec 32) : c2StackSet st i v j = st j := by simp [c2StackSet, hne]

/-- Read the `h`-th 16-bit halfword (`h < 784`) from the Core 2 stack (`0x9e0 + 2*h`). -/
noncomputable def c2StackGet16 (st : Fin 392 → BitVec 32) (h : Fin 784) : BitVec 16 :=
  let w := st ⟨h.val / 2, by omega⟩
  if h.val % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

/-- Functional 16-bit SWAR halfword update on the Core 2 stack (`0x9e0 + 2*h`). -/
noncomputable def c2StackSet16 (st : Fin 392 → BitVec 32) (h : Fin 784) (v : BitVec 16) :
    Fin 392 → BitVec 32 :=
  let wi : Fin 392 := ⟨h.val / 2, by omega⟩
  let old := st wi
  let nw := if h.val % 2 = 0 then old.extractLsb' 16 16 ++ v else v ++ old.extractLsb' 0 16
  c2StackSet st wi nw

/-- Read the `h`-th 16-bit halfword (`h < 180`) from Core 2 `.rodata` (`0x758 + 2*h`). -/
noncomputable def c2RodataGet16 (h : Fin 180) : BitVec 16 :=
  let w := core2RodataWords.getD (h.val / 2) 0#32
  if h.val % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

theorem c2RodataGet16_zeta (k : Fin 128) :
    (c2RodataGet16 ⟨52 + k.val, by omega⟩).toNat = core2ZetaU16 k.val := by
  unfold c2RodataGet16 core2ZetaU16
  have hd : (52 + k.val) / 2 = 26 + k.val / 2 := by omega
  have hm : (52 + k.val) % 2 = k.val % 2 := by omega
  simp only [hd, hm]
  split <;> rfl

/-- Kraken `Mem 32` containing `.rodata` (`0x758..0x8c0`, 90 words) disjoint-unioned with
Core 2's 1,568-byte stack (`0x9e0..0x1000`, 392 words). -/
noncomputable def mkCore2Mem (st : Fin 392 → BitVec 32) : Mem 32 :=
  ((words32ToBytes core2RodataWords).At 0x0758#32).union
    ((words32ToBytes (List.ofFn st)).At 0x09e0#32)

/-- Extract `n` consecutive 32-bit words starting at stack word index `off`. -/
noncomputable def c2StackSlice (st : Fin 392 → BitVec 32) (off n : Nat) (h : off + n ≤ 392) :
    List (BitVec 32) :=
  List.ofFn fun k : Fin n => st ⟨off + k.val, by omega⟩

private theorem core2_rodata_stack_disjoint (st : Fin 392 → BitVec 32) :
    ((words32ToBytes core2RodataWords).At 0x0758#32).inter
      ((words32ToBytes (List.ofFn st)).At 0x09e0#32) = ∅ :=
  mem_words_disjoint core2RodataWords (List.ofFn st) 0x0758#32 0x09e0#32
    (by rw [core2RodataWords_length]; decide) (by rw [List.length_ofFn]; decide)
    (Or.inl (by rw [core2RodataWords_length]; decide))

theorem bioLocalSramDom_mkCore2Mem (st : Fin 392 → BitVec 32) :
    BioLocalSramDom (mkCore2Mem st) := by
  intro a ha
  unfold mkCore2Mem at ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with hro | hst
  · exact bioLocalSramDom_words core2RodataWords 0x0758#32
      (by rw [core2RodataWords_length]; decide) a hro
  · exact bioLocalSramDom_words (List.ofFn st) 0x09e0#32
      (by rw [List.length_ofFn]; decide) a hst

theorem codeDisj_mkCore2Mem (st : Fin 392 → BitVec 32) :
    ∀ a : BitVec 32, a ∈ mkCore2Mem st →
      ¬((0#32 : BitVec 32).toNat ≤ a.toNat ∧
        a.toNat < (0#32 : BitVec 32).toNat + core2TextImg.size) := by
  intro a ha ⟨_, hlt⟩
  rw [core2TextImg_size] at hlt
  unfold mkCore2Mem at ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, _root_.mem_At_iff, _root_.mem_At_iff,
    words32ToBytes_length, words32ToBytes_length, core2RodataWords_length, List.length_ofFn] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt; omega)

theorem bioMemAgrees_mkCore2Mem {sh : BioSharedState} (him : Core2ImemLoaded sh.imems)
    (st : Fin 392 → BitVec 32) (hst : readBioWords 2 sh 0x09e0#32 392 = List.ofFn st) :
    bioMemAgrees 2 sh (mkCore2Mem st) := by
  have hroWords : readBioWords 2 sh 0x0758#32 90 = core2RodataWords := by
    rw [readBioWords_localRam_eq_readImemWords 2 sh 0x0758#32 90 (by decide) (by decide)]
    apply List.ext_getElem (by rw [readImemWords_length, core2RodataWords_length])
    intro i hi _
    rw [readImemWords_length] at hi
    rw [readImemWords_getElem _ _ hi]
    have hidx : 470 + i < (imemWordsOfImage baoweb_2k1p_768_c2).length := by
      change 470 + i < core2ImemWords.length; rw [core2ImemWords_length]; omega
    exact (him (470 + i) hidx).trans (core2Rodata_in_imem i hi)
  have hagRo : bioMemAgrees 2 sh ((words32ToBytes core2RodataWords).At 0x0758#32) := by
    rw [← hroWords]; exact bioMemAgrees_of_readBioWords 2 sh 0x0758#32 90 (by decide) (by decide)
  have hagSt : bioMemAgrees 2 sh ((words32ToBytes (List.ofFn st)).At 0x09e0#32) := by
    rw [← hst]; exact bioMemAgrees_of_readBioWords 2 sh 0x09e0#32 392 (by decide) (by decide)
  intro a b hg
  unfold mkCore2Mem at hg
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hg
  cases h2 : ((words32ToBytes (List.ofFn st)).At 0x09e0#32)[a]? with
  | some b2 =>
    rw [h2, Option.some_or] at hg; cases hg
    exact hagSt a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])
  | none =>
    rw [h2, Option.none_or] at hg
    exact hagRo a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])

theorem readBioWords_of_bioMemAgrees_mkCore2Mem {sh : BioSharedState}
    {st : Fin 392 → BitVec 32} (hag : bioMemAgrees 2 sh (mkCore2Mem st)) :
    readBioWords 2 sh 0x09e0#32 392 = List.ofFn st := by
  have hStMem : ∀ (i : Fin 392) (lane : Nat), lane < 4 →
      bioReadByte 2 sh (0x09e0#32 + BitVec.ofNat 32 (4 * i.val + lane)) =
        (st i).extractLsb' (8 * lane) 8 := fun i lane hlane => by
    have hlen : (words32ToBytes (List.ofFn st)).length = 1568 := by
      rw [words32ToBytes_length, List.length_ofFn]
    have hgAt := get?_At_idx (words32ToBytes (List.ofFn st)) 0x09e0#32 (4 * i.val + lane)
      (by omega) (by rw [hlen]; decide)
    have hg : (mkCore2Mem st).get? (0x09e0#32 + BitVec.ofNat 32 (4 * i.val + lane)) =
        some ((words32ToBytes (List.ofFn st))[4 * i.val + lane]'(by rw [hlen]; omega)) := by
      unfold mkCore2Mem
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
      rw [Std.ExtHashMap.get?_eq_getElem?] at hgAt
      rw [hgAt, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.some_or]
    rw [hag _ _ hg, words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; omega)]
    simp only [show (4 * i.val + lane) / 4 = i.val by omega,
      show (4 * i.val + lane) % 4 = lane by omega, List.getElem_ofFn]
  apply List.ext_getElem (by rw [readBioWords_length, List.length_ofFn])
  intro idx hidx _
  rw [readBioWords_length] at hidx
  rw [readBioWords_getElem 2 sh 0x09e0#32 hidx, List.getElem_ofFn]
  let i : Fin 392 := ⟨idx, hidx⟩
  have hWordEq : ∀ lane < 4,
      bioReadWord32 2 sh (0x09e0#32 + BitVec.ofNat 32 (4 * idx + lane)) =
        bioReadWord32 2 sh (0x09e0#32 + BitVec.ofNat 32 (4 * idx)) := fun lane hlane => by
    unfold bioReadWord32 routeAddr
    rw [show (0x09e0#32 + BitVec.ofNat 32 (4 * idx + lane)) &&& ~~~3#32 =
      (0x09e0#32 + BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32 by wnf_omega]
  have hLaneEq : ∀ lane < 4,
      ((0x09e0#32 + BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane :=
    fun lane hlane => by wnf_omega
  have hExt : ∀ lane < 4,
      (bioReadWord32 2 sh (0x09e0#32 + BitVec.ofNat 32 (4 * idx))).extractLsb' (8 * lane) 8 =
        (st i).extractLsb' (8 * lane) 8 := fun lane hlane => by
    have hb := hStMem i lane hlane
    unfold bioReadByte at hb
    rw [hWordEq lane hlane, hLaneEq lane hlane] at hb
    have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> exact hb
  have hRecomb : ∀ w : BitVec 32,
      w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w :=
    fun w => by simpa [leBytesToU32] using leBytesToU32_u32ToLEBytes w
  rw [← hRecomb (bioReadWord32 2 sh (0x09e0#32 + BitVec.ofNat 32 (4 * idx))), ← hRecomb (st i),
    hExt 3 (by omega), hExt 2 (by omega), hExt 1 (by omega), hExt 0 (by omega)]

/-! ## 3. W32 & W16 SWAR `Mem.loadInt` / `Mem.storeInt` Rules on `mkCore2Mem` -/

/-- Little-endian 2-byte encoding of a 16-bit halfword. -/
def u16ToLEBytes (v : BitVec 16) : List UInt8 :=
  [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8)]

theorem u32ToLEBytes_eq_toBytes (v : BitVec 32) :
    u32ToLEBytes v = Int.toBytes 4 v.toInt := by
  have hlen : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
  apply List.ext_getElem (by simp [u32ToLEBytes, hlen])
  intro k hk _
  have hk4 : k < 4 := by simpa [u32ToLEBytes] using hk
  apply UInt8.toBitVec_inj.mp
  rw [LeanQbe.T.FC.Wnf.toBytes_getElem_toBitVec (n := 4) (w := 32) rfl v hk4]
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem u16ToLEBytes_eq_toBytes (v : BitVec 16) :
    u16ToLEBytes v = Int.toBytes 2 v.toInt := by
  have hlen : (Int.toBytes 2 v.toInt).length = 2 := Int.toBytes_length 2 v.toInt
  apply List.ext_getElem (by simp [u16ToLEBytes, hlen])
  intro k hk _
  have hk2 : k < 2 := by simpa [u16ToLEBytes] using hk
  apply UInt8.toBitVec_inj.mp
  rw [LeanQbe.T.FC.Wnf.toBytes_getElem_toBitVec (n := 2) (w := 16) rfl v hk2]
  have h2 : k = 0 ∨ k = 1 := by omega
  rcases h2 with rfl | rfl <;> rfl

theorem ofInt_ofBytes_u32LE (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (u32ToLEBytes v)) = v := by
  simp only [u32ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat]; wnf_omega

theorem ofInt_ofBytes_u16LE (v : BitVec 16) :
    BitVec.ofInt 16 (Int.ofBytes (u16ToLEBytes v)) = v := by
  simp only [u16ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat]; wnf_omega

private theorem get?_words_union_right {m1 : Mem 32} (ws : List (BitVec 32))
    (base : BitVec 32) (off : Nat) (hoff : off < 4 * ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    (m1.union ((words32ToBytes ws).At base)).get? (base + BitVec.ofNat 32 off) =
      some (UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8)) := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hg := get?_At_idx (words32ToBytes ws) base off (by omega)
    (by rw [words32ToBytes_length]; exact hfit)
  rw [Std.ExtHashMap.get?_eq_getElem?] at hg
  rw [hg, List.getElem?_eq_getElem (by rw [words32ToBytes_length]; omega), Option.some_or]
  congr 1
  apply UInt8.toBitVec_inj.mp
  exact words32ToBytes_getElem_bv ws off hoff

private theorem loadInt_words32_right {m1 : Mem 32} (ws : List (BitVec 32))
    (base : BitVec 32) (i : Nat) (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Mem.loadInt (m1.union ((words32ToBytes ws).At base)) (base + BitVec.ofNat 32 (4 * i)) 4 =
      some (Int.ofBytes (u32ToLEBytes ws[i])) := by
  have hg : ∀ k < 4,
      (m1.union ((words32ToBytes ws).At base)).get?
        (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k) =
      some (UInt8.ofBitVec (ws[i].extractLsb' (8 * k) 8)) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, get?_words_union_right ws base (4 * i + k)
      (by omega) hfit]
    simp only [show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega]
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, hg 0 (by omega), hg 1 (by omega),
    hg 2 (by omega), hg 3 (by omega), List.mapM_cons, List.mapM_nil, id_eq,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, u32ToLEBytes]

private theorem loadInt_words16_right {m1 : Mem 32} (ws : List (BitVec 32))
    (base : BitVec 32) (h : Nat) (hh : h < 2 * ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    let w := ws[h / 2]'(by omega)
    let hv : BitVec 16 := if h % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16
    Mem.loadInt (m1.union ((words32ToBytes ws).At base)) (base + BitVec.ofNat 32 (2 * h)) 2 =
      some (Int.ofBytes (u16ToLEBytes hv)) := by
  have hg : ∀ k < 2,
      (m1.union ((words32ToBytes ws).At base)).get?
        (base + BitVec.ofNat 32 (2 * h) + BitVec.ofNat 32 k) =
      some (UInt8.ofBitVec
        (((if h % 2 = 0 then (ws[h / 2]'(by omega)).extractLsb' 0 16
           else (ws[h / 2]'(by omega)).extractLsb' 16 16)).extractLsb' (8 * k) 8)) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, get?_words_union_right ws base (2 * h + k)
      (by omega) hfit]
    have hdiv : (2 * h + k) / 4 = h / 2 := by omega
    simp only [hdiv]
    congr 2
    generalize ws[h / 2]'(by omega) = w
    by_cases he : h % 2 = 0
    · have hm : (2 * h + k) % 4 = k := by omega
      simp only [he, hm, ↓reduceIte]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> wnf_bv
    · have hm : (2 * h + k) % 4 = 2 + k := by omega
      simp only [he, hm, ↓reduceIte]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> wnf_bv
  dsimp only
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
    show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, hg 0 (by omega), hg 1 (by omega),
    List.mapM_cons, List.mapM_nil, id_eq, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some, u16ToLEBytes]

theorem loadInt_mkCore2Mem_stack32 (st : Fin 392 → BitVec 32) (i : Fin 392) :
    Mem.loadInt (mkCore2Mem st) (0x09e0#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (st i))) := by
  have hld := loadInt_words32_right (m1 := (words32ToBytes core2RodataWords).At 0x0758#32)
    (List.ofFn st) 0x09e0#32 i.val (by rw [List.length_ofFn]; exact i.isLt)
    (by rw [List.length_ofFn]; decide)
  rw [List.getElem_ofFn] at hld
  exact hld

theorem loadInt_mkCore2Mem_rodata32 (st : Fin 392 → BitVec 32) (i : Fin 90) :
    Mem.loadInt (mkCore2Mem st) (0x0758#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (core2RodataWords.getD i.val 0#32))) := by
  have hcomm : mkCore2Mem st =
      ((words32ToBytes (List.ofFn st)).At 0x09e0#32).union
        ((words32ToBytes core2RodataWords).At 0x0758#32) :=
    Std.ExtHashMap.union_comm_of_disjoint _ _ (core2_rodata_stack_disjoint st)
  rw [hcomm]
  have hld := loadInt_words32_right (m1 := (words32ToBytes (List.ofFn st)).At 0x09e0#32)
    core2RodataWords 0x0758#32 i.val
    (by rw [core2RodataWords_length]; exact i.isLt) (by rw [core2RodataWords_length]; decide)
  have hget : core2RodataWords[i.val]'(by rw [core2RodataWords_length]; exact i.isLt) =
      core2RodataWords.getD i.val 0#32 := by
    simp [List.getD_eq_getElem?_getD, core2RodataWords_length, i.isLt]
  rwa [hget] at hld

theorem loadInt_mkCore2Mem_stack16 (st : Fin 392 → BitVec 32) (h : Fin 784) :
    Mem.loadInt (mkCore2Mem st) (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) 2 =
      some (Int.ofBytes (u16ToLEBytes (c2StackGet16 st h))) := by
  have hld := loadInt_words16_right (m1 := (words32ToBytes core2RodataWords).At 0x0758#32)
    (List.ofFn st) 0x09e0#32 h.val (by rw [List.length_ofFn]; omega)
    (by rw [List.length_ofFn]; decide)
  dsimp only at hld
  rw [List.getElem_ofFn] at hld
  exact hld

theorem loadInt_mkCore2Mem_rodata16 (st : Fin 392 → BitVec 32) (h : Fin 180) :
    Mem.loadInt (mkCore2Mem st) (0x0758#32 + BitVec.ofNat 32 (2 * h.val)) 2 =
      some (Int.ofBytes (u16ToLEBytes (c2RodataGet16 h))) := by
  have hcomm : mkCore2Mem st =
      ((words32ToBytes (List.ofFn st)).At 0x09e0#32).union
        ((words32ToBytes core2RodataWords).At 0x0758#32) :=
    Std.ExtHashMap.union_comm_of_disjoint _ _ (core2_rodata_stack_disjoint st)
  rw [hcomm]
  have hld := loadInt_words16_right (m1 := (words32ToBytes (List.ofFn st)).At 0x09e0#32)
    core2RodataWords 0x0758#32 h.val
    (by rw [core2RodataWords_length]; omega) (by rw [core2RodataWords_length]; decide)
  have hget : core2RodataWords[h.val / 2]'(by rw [core2RodataWords_length]; omega) =
      core2RodataWords.getD (h.val / 2) 0#32 := by
    simp [List.getD_eq_getElem?_getD, core2RodataWords_length, show h.val / 2 < 90 by omega]
  dsimp only at hld
  rw [hget] at hld
  exact hld

theorem storeInt_mkCore2Mem_stack32 (st : Fin 392 → BitVec 32) (i : Fin 392) (v : BitVec 32) :
    Mem.storeInt (mkCore2Mem st) (0x09e0#32 + BitVec.ofNat 32 (4 * i.val)) 4 v.toInt =
      mkCore2Mem (c2StackSet st i v) := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, ← u32ToLEBytes_eq_toBytes v]
  unfold mkCore2Mem
  apply Std.ExtHashMap.ext_getElem?; intro a
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hlenV : (u32ToLEBytes v).length = 4 := rfl
  have hlenSt : (words32ToBytes (List.ofFn st)).length = 1568 := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hlenUp : (words32ToBytes (List.ofFn (c2StackSet st i v))).length = 1568 := by
    rw [words32ToBytes_length, List.length_ofFn]
  rw [get?_At (u32ToLEBytes v) (0x09e0#32 + BitVec.ofNat 32 (4 * i.val)) a (by rw [hlenV]; decide),
    get?_At (words32ToBytes (List.ofFn st)) 0x09e0#32 a (by rw [hlenSt]; decide),
    get?_At (words32ToBytes (List.ofFn (c2StackSet st i v))) 0x09e0#32 a (by rw [hlenUp]; decide)]
  by_cases hhit : (a - (0x09e0#32 + BitVec.ofNat 32 (4 * i.val))).toNat < 4
  · let lane := (a - (0x09e0#32 + BitVec.ofNat 32 (4 * i.val))).toNat
    have hi := i.isLt; have hlane : lane < 4 := hhit
    have hoff : (a - 0x09e0#32).toNat = 4 * i.val + lane := by
      have ha : a = 0x09e0#32 + BitVec.ofNat 32 (4 * i.val) + BitVec.ofNat 32 lane := by
        dsimp only [lane]; wnf_omega
      conv => lhs; rw [ha]
      wnf_omega
    rw [List.getElem?_eq_getElem (by rw [hlenV]; exact hhit), Option.some_or,
      List.getElem?_eq_getElem (by rw [hlenUp]; omega), Option.some_or]
    congr 1; apply UInt8.toBitVec_inj.mp
    rw [words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; omega)]
    simp only [hoff, show (4 * i.val + lane) / 4 = i.val by omega,
      show (4 * i.val + lane) % 4 = lane by omega, List.getElem_ofFn, c2StackSet_same]
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with h | h | h | h <;>
      simp [lane, u32ToLEBytes, h]
  · rw [List.getElem?_eq_none (by rw [hlenV]; omega), Option.none_or]
    by_cases hst : (a - 0x09e0#32).toNat < 1568
    · rw [List.getElem?_eq_getElem (by rw [hlenSt]; exact hst),
        List.getElem?_eq_getElem (by rw [hlenUp]; exact hst)]
      have hne : (a - 0x09e0#32).toNat / 4 ≠ i.val := by
        intro heq; have hi := i.isLt
        have hlt : (a - (0x09e0#32 + BitVec.ofNat 32 (4 * i.val))).toNat < 4 := by
          have ha : a = 0x09e0#32 + BitVec.ofNat 32 (a - 0x09e0#32).toNat := by wnf_omega
          conv => lhs; rw [ha]
          wnf_omega
        exact hhit hlt
      congr 1; congr 1; apply UInt8.toBitVec_inj.mp
      rw [words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; exact hst),
        words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; exact hst)]
      simp only [List.getElem_ofFn]
      rw [c2StackSet_ne st (by intro h; exact hne (congrArg Fin.val h))]
    · rw [List.getElem?_eq_none (by rw [hlenSt]; omega),
        List.getElem?_eq_none (by rw [hlenUp]; omega)]

theorem storeInt_mkCore2Mem_stack16 (st : Fin 392 → BitVec 32) (h : Fin 784) (v : BitVec 16) :
    Mem.storeInt (mkCore2Mem st) (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) 2 v.toInt =
      mkCore2Mem (c2StackSet16 st h v) := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, ← u16ToLEBytes_eq_toBytes v]
  unfold mkCore2Mem
  apply Std.ExtHashMap.ext_getElem?; intro a
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hlenV : (u16ToLEBytes v).length = 2 := rfl
  have hlenSt : (words32ToBytes (List.ofFn st)).length = 1568 := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hlenUp : (words32ToBytes (List.ofFn (c2StackSet16 st h v))).length = 1568 := by
    rw [words32ToBytes_length, List.length_ofFn]
  rw [get?_At (u16ToLEBytes v) (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) a (by rw [hlenV]; decide),
    get?_At (words32ToBytes (List.ofFn st)) 0x09e0#32 a (by rw [hlenSt]; decide),
    get?_At (words32ToBytes (List.ofFn (c2StackSet16 st h v))) 0x09e0#32 a (by rw [hlenUp]; decide)]
  by_cases hhit : (a - (0x09e0#32 + BitVec.ofNat 32 (2 * h.val))).toNat < 2
  · let lane := (a - (0x09e0#32 + BitVec.ofNat 32 (2 * h.val))).toNat
    have hh := h.isLt; have hlane : lane < 2 := hhit
    have hoff : (a - 0x09e0#32).toNat = 2 * h.val + lane := by
      have ha : a = 0x09e0#32 + BitVec.ofNat 32 (2 * h.val) + BitVec.ofNat 32 lane := by
        dsimp only [lane]; wnf_omega
      conv => lhs; rw [ha]
      wnf_omega
    rw [List.getElem?_eq_getElem (by rw [hlenV]; exact hhit), Option.some_or,
      List.getElem?_eq_getElem (by rw [hlenUp]; omega), Option.some_or]
    congr 1; apply UInt8.toBitVec_inj.mp
    rw [words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; omega)]
    simp only [hoff, show (2 * h.val + lane) / 4 = h.val / 2 by omega, List.getElem_ofFn,
      c2StackSet16, c2StackSet_same]
    generalize st ⟨h.val / 2, by omega⟩ = old
    by_cases he : h.val % 2 = 0
    · have hm : (2 * h.val + lane) % 4 = lane := by omega
      simp only [he, hm, ↓reduceIte]
      rcases (by omega : lane = 0 ∨ lane = 1) with h0 | h0 <;>
        (simp only [lane, h0, u16ToLEBytes, List.getElem_cons_zero, List.getElem_cons_succ,
          UInt8.toBitVec_ofBitVec]; wnf_bv)
    · have hm : (2 * h.val + lane) % 4 = 2 + lane := by omega
      simp only [he, hm, ↓reduceIte]
      rcases (by omega : lane = 0 ∨ lane = 1) with h0 | h0 <;>
        (simp only [lane, h0, u16ToLEBytes, List.getElem_cons_zero, List.getElem_cons_succ,
          UInt8.toBitVec_ofBitVec]; wnf_bv)
  · rw [List.getElem?_eq_none (by rw [hlenV]; omega), Option.none_or]
    by_cases hst : (a - 0x09e0#32).toNat < 1568
    · rw [List.getElem?_eq_getElem (by rw [hlenSt]; exact hst),
        List.getElem?_eq_getElem (by rw [hlenUp]; exact hst)]
      congr 1; congr 1; apply UInt8.toBitVec_inj.mp
      rw [words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; exact hst),
        words32ToBytes_getElem_bv _ _ (by rw [List.length_ofFn]; exact hst)]
      simp only [List.getElem_ofFn, c2StackSet16]
      by_cases hsameW : (a - 0x09e0#32).toNat / 4 = h.val / 2
      · have hfinEq : (⟨(a - 0x09e0#32).toNat / 4, by omega⟩ : Fin 392) = ⟨h.val / 2, by omega⟩ :=
          Fin.ext hsameW
        rw [hfinEq, c2StackSet_same]
        have hdiffH : (a - 0x09e0#32).toNat / 2 ≠ h.val := by
          intro heq; have hh := h.isLt
          have hlt : (a - (0x09e0#32 + BitVec.ofNat 32 (2 * h.val))).toNat < 2 := by
            have ha : a = 0x09e0#32 + BitVec.ofNat 32 (a - 0x09e0#32).toNat := by wnf_omega
            conv => lhs; rw [ha]
            wnf_omega
          exact hhit hlt
        generalize st ⟨h.val / 2, by omega⟩ = old
        by_cases he : h.val % 2 = 0
        · simp only [he, ↓reduceIte]
          have hm : (a - 0x09e0#32).toNat % 4 = 2 ∨ (a - 0x09e0#32).toNat % 4 = 3 := by omega
          rcases hm with hm | hm <;> (rw [hm]; wnf_bv)
        · simp only [he, ↓reduceIte]
          have hm : (a - 0x09e0#32).toNat % 4 = 0 ∨ (a - 0x09e0#32).toNat % 4 = 1 := by omega
          rcases hm with hm | hm <;> (rw [hm]; wnf_bv)
      · rw [c2StackSet_ne st (by intro he; exact hsameW (congrArg Fin.val he))]
    · rw [List.getElem?_eq_none (by rw [hlenSt]; omega),
        List.getElem?_eq_none (by rw [hlenUp]; omega)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
