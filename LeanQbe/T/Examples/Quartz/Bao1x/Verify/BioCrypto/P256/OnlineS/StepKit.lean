/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Kraken `CTByteSem` Stepping & SRAM Framing Kit for `p256_1core_online_s` (`OnlineS.StepKit`)

Directly layers over `BioKrakenKit.SeqCore` and `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`)
with ZERO custom Mini-ISA or stepper:
1. Concrete image slices of `ImageDataP256.p256_1core_online_s` (`onlineSImemWords`,
   `onlineSSubrImg` covering `0x0008..0x0ce4` pure RV32IMC + `{x26, x27}` scratch,
   `onlineSRodataWords`), generic `bioCodeMatchesImage` for word-aligned slices, and
   `BioImagePureRv32eScratch` certificate.
2. Word-backed Kraken `Mem 32` model (`mkOnlineSMem`) covering `.rodata` (`0x0d90..0x0db0`, 8w)
   and the 304 B stack frame (`0x0ed0..0x1000`, 76w), with `Mem.loadInt`/`Mem.storeInt` rules
   and `SeqCore.bioMemAgrees` / `readBioWords` bridges.
3. CPS continuation judgment `CtReach` directly over `Eventually (byteStepCT Config.rv32imc
   CtProfile.bao1x img baseAddr)` with 1-step rules for RV32IMC+Zmmul ops and compositional
   macro-level lemmas (`WMAC0_R`, `WMAC_R`, `SACC_INIT`/`ADD`/`SUB`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `p256_1core_online_s` Image Data, IMEM Predicate & Pure Sub-Image Slices -/

/-- Exact 876-word 32-bit IMEM image of `p256_1core_online_s` (`.text` + 2B pad + `.rodata`). -/
def onlineSImemWords : List (BitVec 32) :=
  imemWordsOfImage p256_1core_online_s

/-- Exact 8-word `.rodata` constants (`const_N_lo4` at `0x0d90`, `const_muN_lo4` at `0x0da0`). -/
def onlineSRodataWords : List (BitVec 32) :=
  [ 0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32
  , 0xeedf9bfe#32, 0x012ffd85#32, 0xdf1a6c21#32, 0x43190552#32 ]

/-- Core 0 IMEM holds every 32-bit word of `p256_1core_online_s` at words `0..875`. -/
def OnlineSImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_1core_online_s

theorem onlineSRodataWords_eq : p256_1core_online_s.rodataWords = onlineSRodataWords := by decide

theorem onlineSTextWords_length :
    (packHalfwordsToWords32 p256_1core_online_s.textHalfwords).length = 868 := by
  have hcert := checkP256CryptoImage_sound p256_1core_online_s p256_1core_online_s_cert
  have htxt : p256_1core_online_s.textHalfwords.length * 2 = 3470 := hcert.2.2.2.1
  rw [packHalfwordsToWords32_length]
  omega

theorem onlineSImemWords_length : onlineSImemWords.length = 876 := by
  simp only [onlineSImemWords, imemWordsOfImage, List.length_append,
    onlineSTextWords_length, onlineSRodataWords_eq, onlineSRodataWords,
    List.length_cons, List.length_nil]

theorem onlineSRodata_in_imem (i : Nat) (hi : i < 8) :
    onlineSImemWords[868 + i]'(by rw [onlineSImemWords_length]; omega) =
      onlineSRodataWords[i]'(by simp [onlineSRodataWords]; omega) := by
  have hge : (packHalfwordsToWords32 p256_1core_online_s.textHalfwords).length ≤ 868 + i := by
    rw [onlineSTextWords_length]; omega
  simp only [onlineSImemWords, imemWordsOfImage]
  rw [List.getElem_append_right hge]
  simp only [onlineSTextWords_length, Nat.add_sub_cancel_left, onlineSRodataWords_eq]

/-- Word-aligned byte slice `[4*startWord, 4*(startWord+count))` of `p256_1core_online_s`. -/
def onlineSSliceImg (startWord count : Nat) : ByteArray :=
  ByteArray.mk (words32ToBytes ((onlineSImemWords.drop startWord).take count)).toArray

/-- Full pure RV32IMC + `{x26, x27}` scratch subroutine image (`0x0008..0x0ce4`, 823 words). -/
def onlineSSubrImg : ByteArray :=
  onlineSSliceImg 2 823

/-- Full compute-span RV32IMC + `{x26, x27}` image (`0x0008..0x0d54`, 851 words): covers all 5
subroutines (`p1_4x`, `p2_4x`, `mul_8x8_mac`, `csub_N_9`, `barrett_mod_n`) plus `main`'s 4 calls
between the two `mv _, x31` clock reads (`0x0d20..0x0d54`). -/
def onlineSComputeImg : ByteArray :=
  onlineSSliceImg 2 851

theorem onlineSSliceImg_size {startWord count : Nat} (hfit : startWord + count ≤ 876) :
    (onlineSSliceImg startWord count).size = 4 * count := by
  have hlen : ((onlineSImemWords.drop startWord).take count).length = count := by
    rw [List.length_take, List.length_drop, onlineSImemWords_length]
    omega
  simp only [onlineSSliceImg, ByteArray.size, List.size_toArray, words32ToBytes_length, hlen]

theorem onlineSSubrImg_size : onlineSSubrImg.size = 3292 :=
  onlineSSliceImg_size (by decide)

theorem onlineSComputeImg_size : onlineSComputeImg.size = 3404 :=
  onlineSSliceImg_size (by decide)

/-- Linear-time O(1)-per-word purity check: either a 32-bit pure RV32IMC+scratch instruction
at offset `0`, or two 16-bit compressed pure RV32IMC+scratch instructions at offsets `0` and `2`. -/
def checkWordPure32 (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo w with
    | some d => isPureRv32eScratchBioInstr d
    | none => false
  else
    let hi := w.extractLsb' 16 16
    (match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false) &&
    (match bioDecode hi (0#16 ++ hi) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false)

/-- Linear O(N) certificate: all 823 subroutine words (`0x0008..0x0ce4`) and all 13 `main`
compute-call words (`0x0d20..0x0d54`) are pure RV32IMC + `{x26, x27}` scratch instructions. -/
theorem onlineSCompute_words_pure :
    ((onlineSImemWords.drop 2).take 823).all checkWordPure32 = true ∧
    ((onlineSImemWords.drop 840).take 13).all checkWordPure32 = true := by
  constructor <;> decide +kernel

/-- Linear-time word-list decoder check: verifies that word `w` decodes at offset `0` (32-bit)
or as a pair of 16-bit compressed instructions matching `expected`. -/
inductive WordSpec where
  | w32 (ins : Instr)
  | w16 (lo hi : Instr)
  deriving DecidableEq

def checkWordSpec (w : BitVec 32) : WordSpec → Bool
  | .w32 ins =>
    let lo := w.extractLsb' 0 16
    (lo.extractLsb' 0 2 == 3#2) && decide (decode32 .RV32 w = some ins)
  | .w16 loIns hiIns =>
    let lo := w.extractLsb' 0 16
    let hi := w.extractLsb' 16 16
    !(lo.extractLsb' 0 2 == 3#2) &&
    !(hi.extractLsb' 0 2 == 3#2) &&
    decide (decode16 .RV32 lo = some loIns) &&
    decide (decode16 .RV32 hi = some hiIns)

/-- Linear O(N) table check matching a contiguous slice of `onlineSImemWords` against `specs`. -/
def checkWordSpecs (startWord : Nat) (specs : List WordSpec) : Bool :=
  (List.zipWith checkWordSpec (onlineSImemWords.drop startWord) specs).all id &&
  decide (startWord + specs.length ≤ onlineSImemWords.length)

private theorem localWord_eq_imem (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  apply congrArg (sh.imems.get cid).readWord
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

private theorem bioReadByte_local (cid : CoreId) (sh : BioSharedState)
    (idx lane : Nat) (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have hw : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
    rw [← localWord_eq_imem cid sh idx hidx]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte
  rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem words32ToBytes_getElem (ws : List (BitVec 32)) (off : Nat)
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

/-- Any word-aligned slice of `onlineSImemWords` satisfies `bioCodeMatchesImage` whenever
`OnlineSImemLoaded sh.imems`. -/
theorem onlineSSlice_codeMatches {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems)
    {startWord count : Nat} (hfit : startWord + count ≤ 876) :
    bioCodeMatchesImage 0 sh (onlineSSliceImg startWord count)
      (BitVec.ofNat 32 (4 * startWord)) := by
  have hsz := onlineSSliceImg_size hfit
  have hlen : ((onlineSImemWords.drop startWord).take count).length = count := by
    rw [List.length_take, List.length_drop, onlineSImemWords_length]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsz]; simp only [BitVec.toNat_ofNat]; omega
  · intro off hoff
    rw [hsz] at hoff
    left
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro off hoff
    have hoff' : off < 4 * count := hsz ▸ hoff
    have haddr : BitVec.ofNat 32 (4 * startWord) + BitVec.ofNat 32 off =
        BitVec.ofNat 32 (4 * (startWord + off / 4) + off % 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr, bioReadByte_local 0 sh (startWord + off / 4) (off % 4) (by omega) (by omega)]
    have hidx : startWord + off / 4 < (imemWordsOfImage p256_1core_online_s).length := by
      change startWord + off / 4 < onlineSImemWords.length
      rw [onlineSImemWords_length]; omega
    rw [him (startWord + off / 4) hidx]
    unfold byteAt
    rw [dite_eq_left hoff]
    change _ = ((words32ToBytes ((onlineSImemWords.drop startWord).take count))[off]'(by
      rw [words32ToBytes_length, hlen]; exact hoff')).toBitVec
    rw [words32ToBytes_getElem _ off (by rw [hlen]; exact hoff')]
    simp [List.getElem_take, List.getElem_drop, onlineSImemWords]

theorem onlineSSubr_codeMatches {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems) :
    bioCodeMatchesImage 0 sh onlineSSubrImg 0x0008#32 :=
  onlineSSlice_codeMatches him (by decide)

theorem onlineSCompute_codeMatches {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems) :
    bioCodeMatchesImage 0 sh onlineSComputeImg 0x0008#32 :=
  onlineSSlice_codeMatches him (by decide)

/-! ## 2. Word-Backed Kraken `Mem 32` Model (`.rodata` + 304 B Stack) -/

/-- Functional update of a 76-word stack map. -/
noncomputable def stackSet (st : Fin 76 → BitVec 32) (i : Fin 76) (v : BitVec 32) :
    Fin 76 → BitVec 32 :=
  fun j => if j = i then v else st j

@[simp] theorem stackSet_same (st : Fin 76 → BitVec 32) (i : Fin 76) (v : BitVec 32) :
    stackSet st i v i = v := by simp [stackSet]

@[simp] theorem stackSet_ne (st : Fin 76 → BitVec 32) {i j : Fin 76} (hne : j ≠ i) (v : BitVec 32) :
    stackSet st i v j = st j := by simp [stackSet, hne]

/-- Kraken `Mem 32` containing `.rodata` (`0x0d90..0x0db0`, 8 words) disjoint-unioned with
the 304-byte stack frame (`0x0ed0..0x1000`, 76 words). -/
noncomputable def mkOnlineSMem (st : Fin 76 → BitVec 32) : Mem 32 :=
  ((words32ToBytes onlineSRodataWords).At 0x0d90#32).union
    ((words32ToBytes (List.ofFn st)).At 0x0ed0#32)

/-- Extract `n` consecutive words starting at word offset `off` from stack state `st`. -/
noncomputable def stackSlice (st : Fin 76 → BitVec 32) (off n : Nat) (h : off + n ≤ 76) :
    List (BitVec 32) :=
  List.ofFn fun k : Fin n => st ⟨off + k.val, by omega⟩

@[grind =] theorem stackSlice_length (st : Fin 76 → BitVec 32) (off n : Nat) (h : off + n ≤ 76) :
    (stackSlice st off n h).length = n := by
  simp only [stackSlice, List.length_ofFn]

@[grind =] theorem stackSlice_getElem (st : Fin 76 → BitVec 32) (off n : Nat) (h : off + n ≤ 76)
    {i : Nat} (hi : i < n) :
    (stackSlice st off n h)[i]'(by rw [stackSlice_length]; exact hi) = st ⟨off + i, by omega⟩ := by
  simp only [stackSlice, List.getElem_ofFn]

theorem stackSlice_eq_of_eq {st₁ st₂ : Fin 76 → BitVec 32} {off n : Nat} (h : off + n ≤ 76)
    (heq : ∀ k (hk : k < n), st₁ ⟨off + k, by omega⟩ = st₂ ⟨off + k, by omega⟩) :
    stackSlice st₁ off n h = stackSlice st₂ off n h := by
  apply List.ext_getElem (by simp only [stackSlice_length])
  intro i hi _
  rw [stackSlice_length] at hi
  rw [stackSlice_getElem _ _ _ _ hi, stackSlice_getElem _ _ _ _ hi]
  exact heq i hi

private theorem rodata_stack_disjoint (st : Fin 76 → BitVec 32) :
    ((words32ToBytes onlineSRodataWords).At 0x0d90#32).inter
      ((words32ToBytes (List.ofFn st)).At 0x0ed0#32) = ∅ :=
  mem_words_disjoint onlineSRodataWords (List.ofFn st) 0x0d90#32 0x0ed0#32
    (by decide) (by rw [List.length_ofFn]; decide) (Or.inl (by decide))

theorem bioLocalSramDom_mkOnlineSMem (st : Fin 76 → BitVec 32) :
    BioLocalSramDom (mkOnlineSMem st) := by
  intro a ha
  unfold mkOnlineSMem at ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with hro | hst
  · exact bioLocalSramDom_words onlineSRodataWords 0x0d90#32 (by decide) a hro
  · exact bioLocalSramDom_words (List.ofFn st) 0x0ed0#32 (by rw [List.length_ofFn]; decide) a hst

theorem codeDisj_mkOnlineSMem (st : Fin 76 → BitVec 32) {baseAddr : BitVec 32} {sz : Nat}
    (hhi : baseAddr.toNat + sz ≤ 0x0d90) :
    ∀ a : BitVec 32, a ∈ mkOnlineSMem st →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + sz) := by
  intro a ha ⟨_, hlt⟩
  unfold mkOnlineSMem at ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      _root_.mem_At_iff, _root_.mem_At_iff, words32ToBytes_length, words32ToBytes_length,
      List.length_ofFn] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have h32 : i < 32 := by simpa [onlineSRodataWords] using hi
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt
    omega

theorem bioMemAgrees_mkOnlineSMem {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems)
    (st : Fin 76 → BitVec 32)
    (hst : readBioWords 0 sh 0x0ed0#32 76 = List.ofFn st) :
    bioMemAgrees 0 sh (mkOnlineSMem st) := by
  have hroWords : readBioWords 0 sh 0x0d90#32 8 = onlineSRodataWords := by
    rw [readBioWords_localRam_eq_readImemWords 0 sh 0x0d90#32 8 (by decide) (by decide)]
    apply List.ext_getElem (by rw [readImemWords_length]; decide)
    intro i hi _
    rw [readImemWords_length] at hi
    rw [readImemWords_getElem _ _ hi]
    have hidx : 868 + i < (imemWordsOfImage p256_1core_online_s).length := by
      change 868 + i < onlineSImemWords.length
      rw [onlineSImemWords_length]; omega
    exact (him (868 + i) hidx).trans (onlineSRodata_in_imem i hi)
  have hagRo : bioMemAgrees 0 sh ((words32ToBytes onlineSRodataWords).At 0x0d90#32) := by
    rw [← hroWords]
    exact bioMemAgrees_of_readBioWords 0 sh 0x0d90#32 8 (by decide) (by decide)
  have hagSt : bioMemAgrees 0 sh ((words32ToBytes (List.ofFn st)).At 0x0ed0#32) := by
    rw [← hst]
    exact bioMemAgrees_of_readBioWords 0 sh 0x0ed0#32 76 (by decide) (by decide)
  intro a b hg
  unfold mkOnlineSMem at hg
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hg
  cases h2 : ((words32ToBytes (List.ofFn st)).At 0x0ed0#32)[a]? with
  | some b2 =>
    rw [h2, Option.some_or] at hg
    cases hg
    exact hagSt a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])
  | none =>
    rw [h2, Option.none_or] at hg
    exact hagRo a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])

theorem readBioWords_of_bioMemAgrees_mkOnlineSMem {sh : BioSharedState}
    {st : Fin 76 → BitVec 32} (hag : bioMemAgrees 0 sh (mkOnlineSMem st)) :
    readBioWords 0 sh 0x0ed0#32 76 = List.ofFn st := by
  have hStMem : ∀ (i : Fin 76) (lane : Nat), lane < 4 →
      bioReadByte 0 sh (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val + lane)) =
        (st i).extractLsb' (8 * lane) 8 := fun i lane hlane => by
    have hlen : (words32ToBytes (List.ofFn st)).length = 304 := by
      rw [words32ToBytes_length, List.length_ofFn]
    have hgAt := get?_At_idx (words32ToBytes (List.ofFn st)) 0x0ed0#32 (4 * i.val + lane)
      (by omega) (by rw [hlen]; decide)
    have hg : (mkOnlineSMem st).get? (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val + lane)) =
        some ((words32ToBytes (List.ofFn st))[4 * i.val + lane]'(by rw [hlen]; omega)) := by
      unfold mkOnlineSMem
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
      rw [Std.ExtHashMap.get?_eq_getElem?] at hgAt
      rw [hgAt, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.some_or]
    have hrb := hag _ _ hg
    rw [hrb, words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; omega)]
    have hdiv : (4 * i.val + lane) / 4 = i.val := by omega
    have hmod : (4 * i.val + lane) % 4 = lane := by omega
    simp only [hdiv, hmod, List.getElem_ofFn]
  apply List.ext_getElem (by rw [readBioWords_length, List.length_ofFn])
  intro idx hidx _
  rw [readBioWords_length] at hidx
  rw [readBioWords_getElem 0 sh 0x0ed0#32 hidx, List.getElem_ofFn]
  let i : Fin 76 := ⟨idx, hidx⟩
  have hWordEq : ∀ lane : Nat, lane < 4 →
      bioReadWord32 0 sh (0x0ed0#32 + BitVec.ofNat 32 (4 * idx + lane)) =
        bioReadWord32 0 sh (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)) := fun lane hlane => by
    unfold bioReadWord32 routeAddr
    rw [show (0x0ed0#32 + BitVec.ofNat 32 (4 * idx + lane)) &&& ~~~3#32 =
      (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32 by wnf_omega]
  have hLaneEq : ∀ lane : Nat, lane < 4 →
      ((0x0ed0#32 + BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane :=
    fun lane hlane => by wnf_omega
  have hExt : ∀ lane : Nat, lane < 4 →
      (bioReadWord32 0 sh (0x0ed0#32 + BitVec.ofNat 32 (4 * idx))).extractLsb' (8 * lane) 8 =
        (st i).extractLsb' (8 * lane) 8 := fun lane hlane => by
    have hb := hStMem i lane hlane
    unfold bioReadByte at hb
    rw [hWordEq lane hlane, hLaneEq lane hlane] at hb
    have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> exact hb
  have hRecomb : ∀ w : BitVec 32,
      w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w :=
    fun w => by
      simpa [leBytesToU32] using leBytesToU32_u32ToLEBytes w
  rw [← hRecomb (bioReadWord32 0 sh (0x0ed0#32 + BitVec.ofNat 32 (4 * idx))), ← hRecomb (st i),
    hExt 3 (by omega), hExt 2 (by omega), hExt 1 (by omega), hExt 0 (by omega)]

private theorem u32ToLEBytes_eq_toBytes (v : BitVec 32) :
    u32ToLEBytes v = Int.toBytes 4 v.toInt := by
  have hlen : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
  apply List.ext_getElem (by simp [u32ToLEBytes, hlen])
  intro k hk _
  have hk4 : k < 4 := by simpa [u32ToLEBytes] using hk
  apply UInt8.toBitVec_inj.mp
  rw [LeanQbe.T.FC.Wnf.toBytes_getElem_toBitVec (n := 4) (w := 32) rfl v hk4]
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem ofInt_ofBytes_u32ToLEBytes (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (u32ToLEBytes v)) = v := by
  simp only [u32ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat]
  wnf_omega

private theorem loadInt_words_union_right {m1 : Mem 32} (ws : List (BitVec 32))
    (base : BitVec 32) (i : Nat) (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Mem.loadInt (m1.union ((words32ToBytes ws).At base)) (base + BitVec.ofNat 32 (4 * i)) 4 =
      some (Int.ofBytes (u32ToLEBytes ws[i])) := by
  have hget : ∀ k : Nat, k < 4 →
      (m1.union ((words32ToBytes ws).At base)).get?
        (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k) =
      some (UInt8.ofBitVec (ws[i].extractLsb' (8 * k) 8)) := fun k hk => by
    have hadd : base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k =
        base + BitVec.ofNat 32 (4 * i + k) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union]
    have hg := get?_At_idx (words32ToBytes ws) base (4 * i + k) (by omega)
      (by rw [words32ToBytes_length]; exact hfit)
    rw [Std.ExtHashMap.get?_eq_getElem?] at hg
    rw [hg, List.getElem?_eq_getElem (by rw [words32ToBytes_length]; omega), Option.some_or]
    congr 1
    apply UInt8.toBitVec_inj.mp
    rw [words32ToBytes_getElem ws (4 * i + k) (by omega)]
    have hdiv : (4 * i + k) / 4 = i := by omega
    have hmod : (4 * i + k) % 4 = k := by omega
    simp only [hdiv, hmod]
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, hget 0 (by omega), hget 1 (by omega),
    hget 2 (by omega), hget 3 (by omega), List.mapM_cons, List.mapM_nil, id_eq,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, u32ToLEBytes]

theorem loadInt_mkOnlineSMem_stack (st : Fin 76 → BitVec 32) (i : Fin 76) :
    Mem.loadInt (mkOnlineSMem st) (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (st i))) := by
  have hld := loadInt_words_union_right (m1 := (words32ToBytes onlineSRodataWords).At 0x0d90#32)
    (List.ofFn st) 0x0ed0#32 i.val (by rw [List.length_ofFn]; exact i.isLt)
    (by rw [List.length_ofFn]; decide)
  rw [List.getElem_ofFn] at hld
  exact hld

theorem loadInt_mkOnlineSMem_rodata (st : Fin 76 → BitVec 32) (i : Fin 8) :
    Mem.loadInt (mkOnlineSMem st) (0x0d90#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (onlineSRodataWords[i.val]'(by
        simp [onlineSRodataWords])))) := by
  have hcomm : mkOnlineSMem st =
      ((words32ToBytes (List.ofFn st)).At 0x0ed0#32).union
        ((words32ToBytes onlineSRodataWords).At 0x0d90#32) := by
    unfold mkOnlineSMem
    exact Std.ExtHashMap.union_comm_of_disjoint _ _ (rodata_stack_disjoint st)
  rw [hcomm]
  exact loadInt_words_union_right onlineSRodataWords 0x0d90#32 i.val
    (by simp [onlineSRodataWords]) (by decide)

theorem storeInt_mkOnlineSMem_stack (st : Fin 76 → BitVec 32) (i : Fin 76) (v : BitVec 32) :
    Mem.storeInt (mkOnlineSMem st) (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val)) 4 v.toInt =
      mkOnlineSMem (stackSet st i v) := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, ← u32ToLEBytes_eq_toBytes v]
  unfold mkOnlineSMem
  apply Std.ExtHashMap.ext_getElem?
  intro a
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hlenV : (u32ToLEBytes v).length = 4 := rfl
  have hlenSt : (words32ToBytes (List.ofFn st)).length = 304 := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hlenUp : (words32ToBytes (List.ofFn (stackSet st i v))).length = 304 := by
    rw [words32ToBytes_length, List.length_ofFn]
  rw [get?_At (u32ToLEBytes v) (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val)) a (by rw [hlenV]; decide)]
  rw [get?_At (words32ToBytes (List.ofFn st)) 0x0ed0#32 a (by rw [hlenSt]; decide)]
  rw [get?_At (words32ToBytes (List.ofFn (stackSet st i v))) 0x0ed0#32 a (by rw [hlenUp]; decide)]
  by_cases hhit : (a - (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val))).toNat < 4
  · let lane := (a - (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val))).toNat
    have hi := i.isLt
    have hlane : lane < 4 := hhit
    have hoff : (a - 0x0ed0#32).toNat = 4 * i.val + lane := by
      have ha : a = 0x0ed0#32 + BitVec.ofNat 32 (4 * i.val) + BitVec.ofNat 32 lane := by
        dsimp only [lane]; wnf_omega
      conv => lhs; rw [ha]
      wnf_omega
    rw [List.getElem?_eq_getElem (by rw [hlenV]; exact hhit), Option.some_or]
    rw [List.getElem?_eq_getElem (by rw [hlenUp]; omega), Option.some_or]
    congr 1
    apply UInt8.toBitVec_inj.mp
    rw [words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; omega)]
    have hdiv : (4 * i.val + lane) / 4 = i.val := by omega
    have hmod : (4 * i.val + lane) % 4 = lane := by omega
    simp only [hoff, hdiv, hmod, List.getElem_ofFn, stackSet_same]
    have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [lane, u32ToLEBytes, h]
  · rw [List.getElem?_eq_none (by rw [hlenV]; omega), Option.none_or]
    by_cases hst : (a - 0x0ed0#32).toNat < 304
    · rw [List.getElem?_eq_getElem (by rw [hlenSt]; exact hst),
          List.getElem?_eq_getElem (by rw [hlenUp]; exact hst)]
      have hne : (a - 0x0ed0#32).toNat / 4 ≠ i.val := by
        intro heq
        have hi := i.isLt
        have hlt : (a - (0x0ed0#32 + BitVec.ofNat 32 (4 * i.val))).toNat < 4 := by
          have ha : a = 0x0ed0#32 + BitVec.ofNat 32 (a - 0x0ed0#32).toNat := by wnf_omega
          conv => lhs; rw [ha]
          wnf_omega
        exact hhit hlt
      have hbEq :
          (words32ToBytes (List.ofFn st))[(a - 0x0ed0#32).toNat]'(by rw [hlenSt]; exact hst) =
          (words32ToBytes (List.ofFn (stackSet st i v)))[(a - 0x0ed0#32).toNat]'(by
            rw [hlenUp]; exact hst) := by
        apply UInt8.toBitVec_inj.mp
        rw [words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; exact hst),
            words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; exact hst)]
        simp only [List.getElem_ofFn]
        rw [stackSet_ne st (by intro h; exact hne (congrArg Fin.val h))]
      rw [hbEq]
    · rw [List.getElem?_eq_none (by rw [hlenSt]; omega),
          List.getElem?_eq_none (by rw [hlenUp]; omega)]

/-! ## 3. Kraken-Native `CtReach` CPS Judgment & 1-Step Rules (ZERO Custom ISA) -/

/-- Decidable certificate checking that every `(pc, sz, ins)` entry matches
`Kraken.RISCV.ByteSem.fetchDecode Config.rv32imc img baseAddr` verbatim. -/
def checkDecodedTable (img : ByteArray) (baseAddr : BitVec 32)
    (entries : List (Nat × Nat × Instr)) : Bool :=
  entries.all fun (pc, sz, ins) =>
    decide (fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) = some (sz, ins))

theorem fetchDecode_of_table {img : ByteArray} {baseAddr : BitVec 32}
    {entries : List (Nat × Nat × Instr)} {pc sz : Nat} {ins : Instr}
    (h : checkDecodedTable img baseAddr entries = true)
    (hm : (pc, sz, ins) ∈ entries) :
    fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) = some (sz, ins) :=
  of_decide_eq_true (List.all_eq_true.mp h (pc, sz, ins) hm)

theorem checkDecodedTable_append {img : ByteArray} {baseAddr : BitVec 32}
    {a b : List (Nat × Nat × Instr)}
    (h : checkDecodedTable img baseAddr (a ++ b) = true) :
    checkDecodedTable img baseAddr a = true ∧ checkDecodedTable img baseAddr b = true := by
  simpa [checkDecodedTable, List.all_append, Bool.and_eq_true] using h

/-- Exact 1-step `byteStepCT` reduction from `fetchDecode = some (sz, ins)`. -/
theorem byteStepCT_of_fetchDecode {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {sz : Nat} {ins : Instr}
    {Q : MachineStateCT cfg.bits → Prop}
    (hfd : fetchDecode cfg img baseAddr st.ms.pc = some (sz, ins))
    (hexec : execDecodedCT cfg prof st sz ins Q) :
    byteStepCT cfg prof img baseAddr st Q := by
  unfold byteStepCT byteStepDelta
  rw [hfd]
  unfold byteStep1 stepB
  unfold fetchDecode at hfd
  by_cases hin : pcInImage baseAddr img.size st.ms.pc
  · simp only [hin, ↓reduceIte] at hfd ⊢
    by_cases hal : st.ms.pc.toUInt64.toNat % cfg.ialign = 0
    · simp only [hal, ↓reduceIte] at hfd ⊢
      by_cases h2 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hfd ⊢
        by_cases h32 :
            ((readU16LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
              true
        · simp only [h32, ↓reduceIte] at hfd ⊢
          by_cases h4 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hfd ⊢
            split at hfd
            · cases hfd
            · rename_i ins' hd
              simp only [Option.some.injEq, Prod.mk.injEq] at hfd
              rcases hfd with ⟨rfl, rfl⟩
              simpa [hd, execDecodedCT] using hexec
          · simp only [h4, ↓reduceIte] at hfd
            cases hfd
        · rw [ite_eq_right h32] at hfd ⊢
          by_cases hC : cfg.hasC = true
          · rw [ite_eq_left hC] at hfd ⊢
            split at hfd
            · cases hfd
            · rename_i ins' hd
              simp only [Option.some.injEq, Prod.mk.injEq] at hfd
              rcases hfd with ⟨rfl, rfl⟩
              simpa [hd, execDecodedCT] using hexec
          · rw [ite_eq_right hC] at hfd
            cases hfd
      · simp only [h2, ↓reduceIte] at hfd
        cases hfd
    · simp only [hal, ↓reduceIte] at hfd
      cases hfd
  · simp only [hin, ↓reduceIte] at hfd
    cases hfd

/-- CPS multi-step reachability directly over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`). -/
noncomputable def CtReach (img : ByteArray) (baseAddr : BitVec 32)
    (s₁ s₂ : MachineState 32) (Δ : LeakTrace 32) : Prop :=
  ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q ⟨s₂, k ++ Δ⟩ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q ⟨s₁, k⟩

theorem CtReach.refl (img : ByteArray) (baseAddr : BitVec 32) (s : MachineState 32) :
    CtReach img baseAddr s s [] :=
  fun _ _ h => by simpa using h

theorem CtReach.trans {img : ByteArray} {baseAddr : BitVec 32}
    {s₁ s₂ s₃ : MachineState 32} {Δ₁ Δ₂ : LeakTrace 32}
    (h1 : CtReach img baseAddr s₁ s₂ Δ₁) (h2 : CtReach img baseAddr s₂ s₃ Δ₂) :
    CtReach img baseAddr s₁ s₃ (Δ₁ ++ Δ₂) :=
  fun k Q h => h1 k Q (h2 (k ++ Δ₁) Q (by simpa [List.append_assoc] using h))

theorem CtReach.to_eventually {img : ByteArray} {baseAddr : BitVec 32}
    {s₁ s₂ : MachineState 32} {Δ : LeakTrace 32}
    (h : CtReach img baseAddr s₁ s₂ Δ) (k₀ : LeakTrace 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st => st.ms = s₂ ∧ st.leak = k₀ ++ Δ) ⟨s₁, k₀⟩ :=
  h k₀ _ (.done _ ⟨rfl, rfl⟩)

/-- Helper to construct a 1-step `CtReach` from `fetchDecode` + `execDecodedCT`. -/
theorem ctReach_step {img : ByteArray} {baseAddr : BitVec 32}
    {s₁ s₂ : MachineState 32} {sz : Nat} {ins : Instr} {Δ : LeakTrace 32}
    (hfd : fetchDecode Config.rv32imc img baseAddr s₁.pc = some (sz, ins))
    (hexec : ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
      Q ⟨s₂, k ++ Δ⟩ → execDecodedCT Config.rv32imc CtProfile.bao1x ⟨s₁, k⟩ sz ins Q) :
    CtReach img baseAddr s₁ s₂ Δ :=
  fun k _ h =>
    .step _ _ (byteStepCT_of_fetchDecode hfd (hexec k _ h)) (fun _ hx => hx)

private theorem int64_ofNat_setWidth32 (pc : Nat) (_h : pc < 2 ^ 32) :
    (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc := by
  have h1 : (Int64.ofNat pc).toBitVec = BitVec.ofNat 64 pc := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem int64_ofNat_zeroExtend (pc : Nat) (h : pc < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 pc).zeroExtend 64) = Int64.ofNat pc := by
  apply Int64.toBitVec_inj.mp
  have h1 : (Int64.ofNat pc).toBitVec = BitVec.ofNat 64 pc := rfl
  rw [h1, Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem int64_ofNat_nextPc (pc sz : Nat) (h : pc + sz < 2 ^ 32) :
    Int64.ofBitVec
      ((((Int64.ofNat pc).toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (pc + sz) := by
  rw [int64_ofNat_setWidth32 pc (by omega), ← BitVec.ofNat_add]
  exact int64_ofNat_zeroExtend (pc + sz) h

private theorem effects_all_require_access {w : Nat}
    {ctor : Std.Rco (Kraken.AddressBound w) → (Unit → Effects w) → Effects w}
    {addr bytes : BitVec w} {ok : Unit → Effects w} {P : MachineState w → Prop}
    (hctor : ∀ sp c, (ctor sp c).All P ↔ (c ()).All P) :
    (Kraken.require_access ctor addr bytes ok).All P ↔ (ok ()).All P := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hctor _ _
  · rw [hctor, hctor]

/-- 1-step `CtReach` for silent register-to-register ALU/MUL operations (`ADD`, `SUB`, `SLTU`,
`XOR`, `AND`, `MUL`, `MULHU`). -/
theorem ct_step_alu3 {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg} {v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 r2, op = .ADD rd r1 r2 ∧ v = d.regs.get r1 + d.regs.get r2) ∨
      (∃ r1 r2, op = .SUB rd r1 r2 ∧ v = d.regs.get r1 - d.regs.get r2) ∨
      (∃ r1 r2, op = .SLTU rd r1 r2 ∧
        v = if (d.regs.get r1).ult (d.regs.get r2) then 1#32 else 0#32) ∨
      (∃ r1 r2, op = .XOR rd r1 r2 ∧ v = d.regs.get r1 ^^^ d.regs.get r2) ∨
      (∃ r1 r2, op = .AND rd r1 r2 ∧ v = d.regs.get r1 &&& d.regs.get r2) ∨
      (∃ r1 r2, op = .MUL rd r1 r2 ∧ v = d.regs.get r1 * d.regs.get r2) ∨
      (∃ r1 r2, op = .MULHU rd r1 r2 ∧ v = rvMulhu (d.regs.get r1) (d.regs.get r2))) :
    CtReach img baseAddr ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  rcases hval with ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, MachineData.setReg,
      Kraken.Effects.All, Config.rv32imc, CtProfile.bao1x, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    rw [hnx, hsw]
    exact hQ

/-- 1-step `CtReach` for silent immediate operations (`ADDI`, `LUI`, `XORI`, `SLLI`, `SRLI`,
`SRAI`). -/
theorem ct_step_imm {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg} {v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 imm, op = .ADDI rd r1 (.int64 imm) ∧
        v = d.regs.get r1 + imm.toBitVec.setWidth 32) ∨
      (∃ imm, op = .LUI rd (.int64 imm) ∧ v = imm.toBitVec.setWidth 32 <<< 12) ∨
      (∃ r1 imm, op = .XORI rd r1 (.int64 imm) ∧
        v = d.regs.get r1 ^^^ imm.toBitVec.setWidth 32) ∨
      (∃ r1 sh, op = .SLLI rd r1 sh ∧ sh < 32 ∧ v = d.regs.get r1 <<< sh) ∨
      (∃ r1 sh, op = .SRLI rd r1 sh ∧ sh < 32 ∧ v = (d.regs.get r1).ushiftRight sh) ∨
      (∃ r1 sh, op = .SRAI rd r1 sh ∧ sh < 32 ∧ v = (d.regs.get r1).sshiftRight sh)) :
    CtReach img baseAddr ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  rcases hval with ⟨r1, imm, rfl, rfl⟩ | ⟨imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ |
    ⟨r1, sh, rfl, hsh, rfl⟩ | ⟨r1, sh, rfl, hsh, rfl⟩ | ⟨r1, sh, rfl, hsh, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, ConstExpr.interp!,
      MachineData.setReg, Kraken.Effects.All, Config.rv32imc, CtProfile.bao1x,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    try simp only [decide_eq_true hsh, Kraken.Effects.All]
    try rw [BitVec.signExtend_eq]
    rw [hnx, hsw]
    exact hQ

/-- 1-step `CtReach` for aligned 32-bit stack load (`LW rd, off(base)`). -/
theorem ct_step_lw_stack {img : ByteArray} {baseAddr : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 76}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach img baseAddr
      ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (st idx), mkOnlineSMem st, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_require_access (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkOnlineSMem_stack st idx]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32ToLEBytes, BitVec.signExtend_eq, hnx, hsw]
  exact hQ

/-- 1-step `CtReach` for aligned 32-bit `.rodata` load (`LW rd, off(base)`). -/
theorem ct_step_lw_rodata {img : ByteArray} {baseAddr : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 8}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0d90#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach img baseAddr
      ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (onlineSRodataWords[idx.val]'(by simp [onlineSRodataWords])),
        mkOnlineSMem st, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x0d90#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0d90#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_require_access (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkOnlineSMem_rodata st idx]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32ToLEBytes, BitVec.signExtend_eq, hnx, hsw]
  exact hQ

/-- 1-step `CtReach` for aligned 32-bit stack store (`SW rs2, off(base)`). -/
theorem ct_step_sw_stack {img : ByteArray} {baseAddr : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 76}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach img baseAddr
      ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkOnlineSMem (stackSet st idx (regs.get rs2)), csrs⟩, Int64.ofNat (pc + sz)⟩
      [ .fetch (BitVec.ofNat 32 pc) sz
      , .store (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32 ] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_require_access (ctor := Kraken.Effects.require_write_access) (fun _ _ => Iff.rfl),
    loadInt_mkOnlineSMem_stack st idx,
    BitVec.setWidth_eq, storeInt_mkOnlineSMem_stack st idx (regs.get rs2), hnx, hsw]
  exact hQ

/-- 1-step `CtReach` for `JAL rd, imm`. -/
theorem ct_step_jal {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc sz tgt : Nat} {rd : Reg} {imm : Int64}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) :
    CtReach img baseAddr
      ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (pc + sz)) }, Int64.ofNat tgt⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jump] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, ConstExpr.evalBranchTarget, MachineData.setReg,
    Config.bits, Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]
  simp only [int64_ofNat_setWidth32 (pc + sz) hfit, htgt, hsw]
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
  simp only [hmod, ↓reduceIte, int64_ofNat_zeroExtend tgt htgtLt, Kraken.Effects.All]
  exact hQ

/-- 1-step `CtReach` for `JALR x0, rs1, 0` (`ret`). -/
theorem ct_step_ret {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc sz : Nat} {rs1 : Reg} {ra : BitVec 32}
    (hfit : pc + sz < 2 ^ 32) (hraEven : ra.toNat % 2 = 0)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩))
    (hra : d.regs.get rs1 = ra) :
    CtReach img baseAddr
      ⟨d, Int64.ofNat pc⟩
      ⟨d, Int64.ofBitVec (ra.zeroExtend 64)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jalr ra] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hraMask : (ra + 0#32) &&& ~~~1#32 = ra := by wnf_omega
  have hraSet : (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := by wnf_omega
  have hset0 : d.regs.set .x0 (BitVec.ofNat 32 (pc + sz)) = d.regs := by cases d; rfl
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
    Config.bits, Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]
  simp only [int64_ofNat_setWidth32 (pc + sz) hfit, hra,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, hraMask, hraSet, hraEven, ↓reduceIte,
    hset0, hsw, Kraken.Effects.All]
  exact hQ

/-- 1-step `CtReach` for `BNE r1, r2, imm` (both taken and not-taken). -/
theorem ct_step_bne {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc sz tgt : Nat} {r1 r2 : Reg} {imm : Int64} {taken : Bool}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (sz, ⟨.BNE r1 r2 (.int64 imm)⟩))
    (htaken : (d.regs.get r1 != d.regs.get r2) = taken)
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) :
    CtReach img baseAddr
      ⟨d, Int64.ofNat pc⟩
      ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget, Config.bits, Config.ialign,
    Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]
  simp only [hsw, htaken]
  cases taken
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hQ ⊢
    exact hQ
  · simp only [↓reduceIte, htgt] at hQ ⊢
    have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
    simp only [hmod, ↓reduceIte, int64_ofNat_zeroExtend tgt htgtLt, Kraken.Effects.All]
    exact hQ

/-! ## 4. `LimbGrind` Arithmetic & Compositional Macro-Level `CtReach` Rules -/

/-- Exact 64-bit unsigned product identity for `MUL` + `MULHU`. -/
theorem u32_mul_mulhu_spec (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have h1 : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have h2 : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    have ha := a.isLt
    have hb := b.isLt
    have hmul : a.toNat * b.toNat < 2 ^ 64 := by
      have hle : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hext : ((a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32).toNat =
        ((a.zeroExtend 64 * b.zeroExtend 64).toNat >>> 32) % 2 ^ 32 := rfl
    rw [hext, BitVec.toNat_mul]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hmul,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  exact Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 32)

private theorem ult_add_comm (x y : BitVec 32) :
    (x + y).ult y = (x + y).ult x := by
  have hx := x.isLt
  have hy := y.isLt
  have hadd := BitVec.toNat_add x y
  unfold BitVec.ult
  by_cases h : (x + y).toNat < y.toNat
  · have h2 : (x + y).toNat < x.toNat := by omega
    simp only [h, h2, decide_true]
  · have h2 : ¬ (x + y).toNat < x.toNat := by omega
    simp only [h, h2, decide_false]

/-- Exact `WMAC0_R` carry identity (`w' + 2^32 * c' = w + a * x`). -/
theorem wmac0_math_spec (w a x : BitVec 32) :
    let lo := a * x
    let hi := rvMulhu a x
    let w' := w + lo
    let cy : BitVec 32 := if w'.ult lo then 1#32 else 0#32
    let cout := hi + cy
    w'.toNat + 2 ^ 32 * cout.toNat = w.toNat + a.toNat * x.toNat := by
  dsimp only
  have hmul := u32_mul_mulhu_spec a x
  have ⟨hadd, hcy⟩ := u32_add_carry_spec w (a * x)
  have hhi_le : (rvMulhu a x).toNat ≤ 2 ^ 32 - 2 := by
    have ha := a.isLt
    have hx := x.isLt
    have hle : a.toNat * x.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [ult_add_comm]
  have hcout : (rvMulhu a x + if (w + a * x).ult w then 1#32 else 0#32).toNat =
      (rvMulhu a x).toNat + (if (w + a * x).ult w then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hcout]
  omega

/-- Exact `WMAC_R` carry identity (`w' + 2^32 * c' = w + a * x + cin`). -/
theorem wmac_math_spec (w a x cin : BitVec 32) :
    let lo := a * x
    let hi := rvMulhu a x
    let w1 := w + lo
    let c1 : BitVec 32 := if w1.ult lo then 1#32 else 0#32
    let w' := w1 + cin
    let c2 : BitVec 32 := if w'.ult cin then 1#32 else 0#32
    let cout := hi + c1 + c2
    w'.toNat + 2 ^ 32 * cout.toNat = w.toNat + a.toNat * x.toNat + cin.toNat := by
  dsimp only
  have hmul := u32_mul_mulhu_spec a x
  have ⟨ha1, hc1⟩ := u32_add_carry_spec w (a * x)
  have ⟨ha2, hc2⟩ := u32_add_carry_spec (w + a * x) cin
  rw [ult_add_comm w (a * x), ult_add_comm (w + a * x) cin]
  have hsum_max : (rvMulhu a x).toNat +
      (if (w + a * x).ult w then 1#32 else 0#32).toNat +
      (if (w + a * x + cin).ult (w + a * x) then 1#32 else 0#32).toNat < 2 ^ 32 := by
    have ha := a.isLt; have hx := x.isLt; have hw := w.isLt; have hci := cin.isLt
    have hle : a.toNat * x.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc_eq : (rvMulhu a x + (if (w + a * x).ult w then 1#32 else 0#32) +
      (if (w + a * x + cin).ult (w + a * x) then 1#32 else 0#32)).toNat =
      (rvMulhu a x).toNat + (if (w + a * x).ult w then 1#32 else 0#32).toNat +
      (if (w + a * x + cin).ult (w + a * x) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  rw [hc_eq]
  omega

/-- Exact 5-instruction `WMAC0_R ai, w_dst, c_out` decoded entries at `pc`. -/
def wmac0Entries (pc : Nat) (ai wDst cOut : Reg) : List (Nat × Nat × Instr) :=
  [ (pc,      4, ⟨.MUL .x13 ai .x27⟩)
  , (pc + 4,  4, ⟨.MULHU .x14 ai .x27⟩)
  , (pc + 8,  4, ⟨.ADD wDst wDst .x13⟩)
  , (pc + 12, 4, ⟨.SLTU .x15 wDst .x13⟩)
  , (pc + 16, 4, ⟨.ADD cOut .x14 .x15⟩) ]

/-- Exact 5-instruction `WMAC0_R` leak trace at `pc`. -/
noncomputable def wmac0Leak (pc : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 pc) 4, .fetch (BitVec.ofNat 32 (pc + 4)) 4
  , .fetch (BitVec.ofNat 32 (pc + 8)) 4, .fetch (BitVec.ofNat 32 (pc + 12)) 4
  , .fetch (BitVec.ofNat 32 (pc + 16)) 4 ]

/-- Compositional 5-step `CtReach` lemma for `WMAC0_R ai, wDst, cOut`. -/
theorem ct_wmac0_r {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Nat} {ai wDst cOut : Reg}
    (hfit : pc + 20 < 2 ^ 32)
    (hTab : checkDecodedTable img baseAddr (wmac0Entries pc ai wDst cOut) = true)
    (hNe : ai ≠ .x13 ∧ ai ≠ .x14 ∧ wDst ≠ .x0 ∧ wDst ≠ .x13 ∧ wDst ≠ .x14 ∧
      cOut ≠ .x0 ∧ cOut ≠ wDst ∧ wDst ≠ .x15) :
    let a := d.regs.get ai
    let x := d.regs.get .x27
    let w := d.regs.get wDst
    let lo := a * x
    let hi := rvMulhu a x
    let w' := w + lo
    let cy : BitVec 32 := if w'.ult lo then 1#32 else 0#32
    let cout := hi + cy
    let regs' := ((((d.regs.set .x13 lo).set .x14 hi).set wDst w').set .x15 cy).set cOut cout
    CtReach img baseAddr ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := regs' }, Int64.ofNat (pc + 20)⟩
      (wmac0Leak pc) ∧
    w'.toNat + 2 ^ 32 * cout.toNat = w.toNat + a.toNat * x.toNat := by
  rcases hNe with ⟨hai13, hai14, hw0, hw13, hw14, hc0, hcw, hw15⟩
  have h0 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (4, ⟨.MUL .x13 ai .x27⟩) := fetchDecode_of_table hTab (by simp [wmac0Entries])
  have h1 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 4)) =
      some (4, ⟨.MULHU .x14 ai .x27⟩) := fetchDecode_of_table hTab (by simp [wmac0Entries])
  have h2 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 8)) =
      some (4, ⟨.ADD wDst wDst .x13⟩) := fetchDecode_of_table hTab (by simp [wmac0Entries])
  have h3 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 12)) =
      some (4, ⟨.SLTU .x15 wDst .x13⟩) := fetchDecode_of_table hTab (by simp [wmac0Entries])
  have h4 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 16)) =
      some (4, ⟨.ADD cOut .x14 .x15⟩) := fetchDecode_of_table hTab (by simp [wmac0Entries])
  have s0 := ct_step_alu3 (d := d) (v := d.regs.get ai * d.regs.get .x27) (by omega) h0
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ai, .x27, rfl, rfl⟩))))))
  let r1 := d.regs.set .x13 (d.regs.get ai * d.regs.get .x27)
  have s1 := ct_step_alu3 (d := { d with regs := r1 })
    (v := rvMulhu (d.regs.get ai) (d.regs.get .x27)) (by omega) h1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ai, .x27, rfl, by
      simp [r1, RegFile.get_set_of_ne, hai13.symm]⟩))))))
  let r2 := r1.set .x14 (rvMulhu (d.regs.get ai) (d.regs.get .x27))
  have s2 := ct_step_alu3 (d := { d with regs := r2 })
    (v := d.regs.get wDst + d.regs.get ai * d.regs.get .x27) (by omega) h2
    (Or.inl ⟨wDst, .x13, rfl, by
      simp [r2, r1, RegFile.get_set_same, RegFile.get_set_of_ne, hw14.symm, hw13.symm]⟩)
  let r3 := r2.set wDst (d.regs.get wDst + d.regs.get ai * d.regs.get .x27)
  have s3 := ct_step_alu3 (d := { d with regs := r3 })
    (v := if (d.regs.get wDst + d.regs.get ai * d.regs.get .x27).ult
      (d.regs.get ai * d.regs.get .x27) then 1#32 else 0#32) (by omega) h3
    (Or.inr (Or.inr (Or.inl ⟨wDst, .x13, rfl, by
      simp [r3, r2, r1, RegFile.get_set_same, RegFile.get_set_of_ne, hw0, hw13]⟩)))
  let r4 := r3.set .x15 (if (d.regs.get wDst + d.regs.get ai * d.regs.get .x27).ult
      (d.regs.get ai * d.regs.get .x27) then 1#32 else 0#32)
  have s4 := ct_step_alu3 (d := { d with regs := r4 })
    (v := rvMulhu (d.regs.get ai) (d.regs.get .x27) +
      if (d.regs.get wDst + d.regs.get ai * d.regs.get .x27).ult
        (d.regs.get ai * d.regs.get .x27) then 1#32 else 0#32) (by omega) h4
    (Or.inl ⟨.x14, .x15, rfl, by
      simp [r4, r3, r2, RegFile.get_set_same, RegFile.get_set_of_ne, hw14]⟩)
  refine ⟨?_, wmac0_math_spec (d.regs.get wDst) (d.regs.get ai) (d.regs.get .x27)⟩
  simpa [wmac0Leak, r1, r2, r3, r4, Nat.add_assoc] using
    (((s0.trans s1).trans s2).trans s3).trans s4

/-- Exact 8-instruction `WMAC_R ai, w_dst, c_in, c_out` decoded entries at `pc`. -/
def wmacEntries (pc : Nat) (ai wDst cIn cOut : Reg) : List (Nat × Nat × Instr) :=
  [ (pc,      4, ⟨.MUL .x13 ai .x27⟩)
  , (pc + 4,  4, ⟨.MULHU .x14 ai .x27⟩)
  , (pc + 8,  4, ⟨.ADD wDst wDst .x13⟩)
  , (pc + 12, 4, ⟨.SLTU .x15 wDst .x13⟩)
  , (pc + 16, 4, ⟨.ADD wDst wDst cIn⟩)
  , (pc + 20, 4, ⟨.SLTU .x13 wDst cIn⟩)
  , (pc + 24, 4, ⟨.ADD cOut .x14 .x15⟩)
  , (pc + 28, 4, ⟨.ADD cOut cOut .x13⟩) ]

/-- Exact 8-instruction `WMAC_R` leak trace at `pc`. -/
noncomputable def wmacLeak (pc : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 pc) 4, .fetch (BitVec.ofNat 32 (pc + 4)) 4
  , .fetch (BitVec.ofNat 32 (pc + 8)) 4, .fetch (BitVec.ofNat 32 (pc + 12)) 4
  , .fetch (BitVec.ofNat 32 (pc + 16)) 4, .fetch (BitVec.ofNat 32 (pc + 20)) 4
  , .fetch (BitVec.ofNat 32 (pc + 24)) 4, .fetch (BitVec.ofNat 32 (pc + 28)) 4 ]

/-- Compositional 8-step `CtReach` lemma for `WMAC_R ai, wDst, cIn, cOut`. -/
theorem ct_wmac_r {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Nat} {ai wDst cIn cOut : Reg}
    (hfit : pc + 32 < 2 ^ 32)
    (hTab : checkDecodedTable img baseAddr (wmacEntries pc ai wDst cIn cOut) = true)
    (hNe : ai ≠ .x13 ∧ ai ≠ .x14 ∧ wDst ≠ .x0 ∧ wDst ≠ .x13 ∧ wDst ≠ .x14 ∧ wDst ≠ .x15 ∧
      cIn ≠ .x13 ∧ cIn ≠ .x14 ∧ cIn ≠ .x15 ∧ cIn ≠ wDst ∧
      cOut ≠ .x0 ∧ cOut ≠ .x13 ∧ cOut ≠ wDst) :
    let a := d.regs.get ai
    let x := d.regs.get .x27
    let w := d.regs.get wDst
    let ci := d.regs.get cIn
    let lo := a * x
    let hi := rvMulhu a x
    let w1 := w + lo
    let c1 : BitVec 32 := if w1.ult lo then 1#32 else 0#32
    let w' := w1 + ci
    let c2 : BitVec 32 := if w'.ult ci then 1#32 else 0#32
    let cout := hi + c1 + c2
    let regs' := (((((((d.regs.set .x13 lo).set .x14 hi).set wDst w1).set .x15 c1).set
      wDst w').set .x13 c2).set cOut (hi + c1)).set cOut cout
    CtReach img baseAddr ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := regs' }, Int64.ofNat (pc + 32)⟩
      (wmacLeak pc) ∧
    w'.toNat + 2 ^ 32 * cout.toNat = w.toNat + a.toNat * x.toNat + ci.toNat := by
  rcases hNe with ⟨hai13, hai14, hw0, hw13, hw14, hw15, hci13, hci14, hci15, hciw, hc0, hc13, hcw⟩
  have h0 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (4, ⟨.MUL .x13 ai .x27⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h1 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 4)) =
      some (4, ⟨.MULHU .x14 ai .x27⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h2 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 8)) =
      some (4, ⟨.ADD wDst wDst .x13⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h3 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 12)) =
      some (4, ⟨.SLTU .x15 wDst .x13⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h4 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 16)) =
      some (4, ⟨.ADD wDst wDst cIn⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h5 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 20)) =
      some (4, ⟨.SLTU .x13 wDst cIn⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h6 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 24)) =
      some (4, ⟨.ADD cOut .x14 .x15⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  have h7 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 28)) =
      some (4, ⟨.ADD cOut cOut .x13⟩) := fetchDecode_of_table hTab (by simp [wmacEntries])
  let a := d.regs.get ai
  let x := d.regs.get .x27
  let w := d.regs.get wDst
  let ci := d.regs.get cIn
  let lo := a * x
  let hi := rvMulhu a x
  let w1 := w + lo
  let c1 : BitVec 32 := if w1.ult lo then 1#32 else 0#32
  let w' := w1 + ci
  let c2 : BitVec 32 := if w'.ult ci then 1#32 else 0#32
  let r1 := d.regs.set .x13 lo
  let r2 := r1.set .x14 hi
  let r3 := r2.set wDst w1
  let r4 := r3.set .x15 c1
  let r5 := r4.set wDst w'
  let r6 := r5.set .x13 c2
  let r7 := r6.set cOut (hi + c1)
  have s0 := ct_step_alu3 (d := d) (v := lo) (by omega) h0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨ai, .x27, rfl, rfl⟩))))))
  have s1 := ct_step_alu3 (d := { d with regs := r1 }) (v := hi) (by omega) h1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ai, .x27, rfl, by
      simp [r1, a, x, hi, RegFile.get_set_of_ne, hai13.symm]⟩))))))
  have s2 := ct_step_alu3 (d := { d with regs := r2 }) (v := w1) (by omega) h2
    (Or.inl ⟨wDst, .x13, rfl, by
      simp [r2, r1, w, lo, w1, RegFile.get_set_same, RegFile.get_set_of_ne, hw14.symm,
        hw13.symm]⟩)
  have s3 := ct_step_alu3 (d := { d with regs := r3 }) (v := c1) (by omega) h3
    (Or.inr (Or.inr (Or.inl ⟨wDst, .x13, rfl, by
      simp [r3, r2, r1, lo, w1, c1, RegFile.get_set_same, RegFile.get_set_of_ne, hw0, hw13]⟩)))
  have s4 := ct_step_alu3 (d := { d with regs := r4 }) (v := w') (by omega) h4
    (Or.inl ⟨wDst, cIn, rfl, by
      simp [r4, r3, r2, r1, w1, ci, w', RegFile.get_set_same, RegFile.get_set_of_ne, hw15.symm,
        hw0, hci15.symm, hciw.symm, hci14.symm, hci13.symm]⟩)
  have s5 := ct_step_alu3 (d := { d with regs := r5 }) (v := c2) (by omega) h5
    (Or.inr (Or.inr (Or.inl ⟨wDst, cIn, rfl, by
      simp [r5, r4, r3, r2, r1, ci, w', c2, RegFile.get_set_same, RegFile.get_set_of_ne, hw0,
        hciw.symm, hci15.symm, hci14.symm, hci13.symm]⟩)))
  have s6 := ct_step_alu3 (d := { d with regs := r6 }) (v := hi + c1) (by omega) h6
    (Or.inl ⟨.x14, .x15, rfl, by
      simp [r6, r5, r4, r3, r2, hi, c1, RegFile.get_set_same, RegFile.get_set_of_ne, hw14,
        hw15]⟩)
  have s7 := ct_step_alu3 (d := { d with regs := r7 }) (v := hi + c1 + c2) (by omega) h7
    (Or.inl ⟨cOut, .x13, rfl, by
      simp [r7, r6, c2, RegFile.get_set_same, RegFile.get_set_of_ne, hc0, hc13]⟩)
  refine ⟨?_, wmac_math_spec w a x ci⟩
  simpa [wmacLeak, r1, r2, r3, r4, r5, r6, r7, a, x, w, ci, lo, hi, w1, c1, w', c2, Nat.add_assoc]
    using ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7

/-! ## 5. Signed 64-Bit Accumulator (`SACC_INIT`/`ADD`/`SUB`) Helpers -/

/-- Exact signed 64-bit integer represented by register pair `(s1 : s0)` (`s0` unsigned lo32,
`s1` signed hi32). -/
def saccVal (s0 s1 : BitVec 32) : Int :=
  (s0.toNat : Int) + 2 ^ 32 * s1.toInt

theorem sacc_init_spec (c : BitVec 32) :
    saccVal c (c.sshiftRight 31) = c.toInt := by
  unfold saccVal
  have hsr : (c.sshiftRight 31).toInt = if c.toInt < 0 then -1 else 0 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    have hlo : -(2 ^ 31 : Int) ≤ c.toInt := by wnf_omega
    have hhi : c.toInt < 2 ^ 31 := by wnf_omega
    split <;> omega
  have h2 : c.toInt = if c.toInt < 0 then (c.toNat : Int) - 2 ^ 32 else (c.toNat : Int) := by
    wnf_omega
  rw [hsr]
  split <;> omega

theorem sacc_add_spec (s0 s1 x : BitVec 32) (hhi : s1.toInt < 2 ^ 31 - 1) :
    let s0' := s0 + x
    let cy : BitVec 32 := if s0'.ult x then 1#32 else 0#32
    let s1' := s1 + cy
    saccVal s0' s1' = saccVal s0 s1 + (x.toNat : Int) ∧
    s1'.toInt = s1.toInt + (cy.toNat : Int) := by
  dsimp only [saccVal]
  have ⟨hadd, hcy⟩ := u32_add_carry_spec s0 x
  rw [ult_add_comm]
  have hs1' : (s1 + if (s0 + x).ult s0 then 1#32 else 0#32).toInt =
      s1.toInt + ((if (s0 + x).ult s0 then 1#32 else 0#32).toNat : Int) := by
    have hlo : -(2 ^ 31 : Int) ≤ s1.toInt := by wnf_omega
    by_cases h : (s0 + x).ult s0 = true
    · simp only [h, ↓reduceIte, BitVec.toNat_ofNat]
      wnf_omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.add_zero]
      omega
  rw [hs1']
  omega

theorem sacc_sub_spec (s0 s1 x : BitVec 32) (hlo : -(2 ^ 31 : Int) < s1.toInt) :
    let bor : BitVec 32 := if s0.ult x then 1#32 else 0#32
    let s0' := s0 - x
    let s1' := s1 - bor
    saccVal s0' s1' = saccVal s0 s1 - (x.toNat : Int) ∧
    s1'.toInt = s1.toInt - (bor.toNat : Int) := by
  dsimp only [saccVal]
  have ⟨hsub, hbor⟩ := u32_sub_borrow_spec s0 x
  have hs1' : (s1 - if s0.ult x then 1#32 else 0#32).toInt =
      s1.toInt - ((if s0.ult x then 1#32 else 0#32).toNat : Int) := by
    by_cases h : s0.ult x = true
    · simp only [h, ↓reduceIte, BitVec.toNat_ofNat]
      wnf_omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.sub_zero]
      omega
  rw [hs1']
  omega

/-- Exact 3-instruction `SACC_ADD reg` decoded entries at `pc`. -/
def saccAddEntries (pc : Nat) (reg : Reg) : List (Nat × Nat × Instr) :=
  [ (pc,     4, ⟨.ADD .x8 .x8 reg⟩)
  , (pc + 4, 4, ⟨.SLTU .x13 .x8 reg⟩)
  , (pc + 8, 4, ⟨.ADD .x9 .x9 .x13⟩) ]

/-- Exact 3-instruction `SACC_SUB reg` decoded entries at `pc`. -/
def saccSubEntries (pc : Nat) (reg : Reg) : List (Nat × Nat × Instr) :=
  [ (pc,     4, ⟨.SLTU .x13 .x8 reg⟩)
  , (pc + 4, 4, ⟨.SUB .x8 .x8 reg⟩)
  , (pc + 8, 4, ⟨.SUB .x9 .x9 .x13⟩) ]

/-- Exact 3-instruction fetch leak trace at `pc`. -/
noncomputable def fetch3Leak (pc : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 pc) 4, .fetch (BitVec.ofNat 32 (pc + 4)) 4
  , .fetch (BitVec.ofNat 32 (pc + 8)) 4 ]

theorem ct_sacc_add {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Nat} {reg : Reg}
    (hfit : pc + 12 < 2 ^ 32)
    (hTab : checkDecodedTable img baseAddr (saccAddEntries pc reg) = true)
    (hne : reg ≠ .x8) :
    let x := d.regs.get reg
    let s0' := d.regs.get .x8 + x
    let cy : BitVec 32 := if s0'.ult x then 1#32 else 0#32
    let s1' := d.regs.get .x9 + cy
    CtReach img baseAddr ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := ((d.regs.set .x8 s0').set .x13 cy).set .x9 s1' }, Int64.ofNat (pc + 12)⟩
      (fetch3Leak pc) := by
  have h0 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (4, ⟨.ADD .x8 .x8 reg⟩) := fetchDecode_of_table hTab (by simp [saccAddEntries])
  have h1 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 4)) =
      some (4, ⟨.SLTU .x13 .x8 reg⟩) := fetchDecode_of_table hTab (by simp [saccAddEntries])
  have h2 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 8)) =
      some (4, ⟨.ADD .x9 .x9 .x13⟩) := fetchDecode_of_table hTab (by simp [saccAddEntries])
  let x := d.regs.get reg
  let s0' := d.regs.get .x8 + x
  let cy : BitVec 32 := if s0'.ult x then 1#32 else 0#32
  let r1 := d.regs.set .x8 s0'
  let r2 := r1.set .x13 cy
  have s0 := ct_step_alu3 (d := d) (v := s0') (by omega) h0 (Or.inl ⟨.x8, reg, rfl, rfl⟩)
  have s1 := ct_step_alu3 (d := { d with regs := r1 }) (v := cy) (by omega) h1
    (Or.inr (Or.inr (Or.inl ⟨.x8, reg, rfl, by
      simp [r1, x, s0', cy, RegFile.get_set_same, RegFile.get_set_of_ne, hne.symm]⟩)))
  have s2 := ct_step_alu3 (d := { d with regs := r2 }) (v := d.regs.get .x9 + cy) (by omega) h2
    (Or.inl ⟨.x9, .x13, rfl, by
      simp [r2, r1, RegFile.get_set_same, RegFile.get_set_of_ne]⟩)
  simpa [fetch3Leak, r1, r2, x, s0', cy, Nat.add_assoc] using (s0.trans s1).trans s2

theorem ct_sacc_sub {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Nat} {reg : Reg}
    (hfit : pc + 12 < 2 ^ 32)
    (hTab : checkDecodedTable img baseAddr (saccSubEntries pc reg) = true)
    (hne : reg ≠ .x13) :
    let x := d.regs.get reg
    let bor : BitVec 32 := if (d.regs.get .x8).ult x then 1#32 else 0#32
    let s0' := d.regs.get .x8 - x
    let s1' := d.regs.get .x9 - bor
    CtReach img baseAddr ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := ((d.regs.set .x13 bor).set .x8 s0').set .x9 s1' }, Int64.ofNat (pc + 12)⟩
      (fetch3Leak pc) := by
  have h0 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pc) =
      some (4, ⟨.SLTU .x13 .x8 reg⟩) := fetchDecode_of_table hTab (by simp [saccSubEntries])
  have h1 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 4)) =
      some (4, ⟨.SUB .x8 .x8 reg⟩) := fetchDecode_of_table hTab (by simp [saccSubEntries])
  have h2 : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat (pc + 8)) =
      some (4, ⟨.SUB .x9 .x9 .x13⟩) := fetchDecode_of_table hTab (by simp [saccSubEntries])
  let x := d.regs.get reg
  let bor : BitVec 32 := if (d.regs.get .x8).ult x then 1#32 else 0#32
  let s0' := d.regs.get .x8 - x
  let r1 := d.regs.set .x13 bor
  let r2 := r1.set .x8 s0'
  have s0 := ct_step_alu3 (d := d) (v := bor) (by omega) h0
    (Or.inr (Or.inr (Or.inl ⟨.x8, reg, rfl, rfl⟩)))
  have s1 := ct_step_alu3 (d := { d with regs := r1 }) (v := s0') (by omega) h1
    (Or.inr (Or.inl ⟨.x8, reg, rfl, by
      simp [r1, x, s0', RegFile.get_set_of_ne, hne.symm]⟩))
  have s2 := ct_step_alu3 (d := { d with regs := r2 }) (v := d.regs.get .x9 - bor) (by omega) h2
    (Or.inr (Or.inl ⟨.x9, .x13, rfl, by
      simp [r2, r1, RegFile.get_set_same, RegFile.get_set_of_ne]⟩))
  simpa [fetch3Leak, r1, r2, x, bor, s0', Nat.add_assoc] using (s0.trans s1).trans s2

/-! ## 6. Linear-Time `checkWordSpecs` → `fetchDecode` & `bioDecode` Bridges -/

private theorem readU16LE_slice (startWord count i : Nat) (hfit : startWord + count ≤ 876)
    (hi : i < count) :
    let w := onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega)
    readU16LE (onlineSSliceImg startWord count) (4 * i) = w.extractLsb' 0 16 ∧
    readU16LE (onlineSSliceImg startWord count) (4 * i + 2) = w.extractLsb' 16 16 ∧
    readU32LE (onlineSSliceImg startWord count) (4 * i) = w := by
  have hsz := onlineSSliceImg_size hfit
  have hlen : ((onlineSImemWords.drop startWord).take count).length = count := by
    rw [List.length_take, List.length_drop, onlineSImemWords_length]; omega
  have hbyte : ∀ k : Nat, k < 4 →
      (byteAt (onlineSSliceImg startWord count) (4 * i + k)).toBitVec =
        (onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega)).extractLsb'
          (8 * k) 8 := fun k hk => by
    have hoff : 4 * i + k < (onlineSSliceImg startWord count).size := by rw [hsz]; omega
    unfold byteAt
    rw [dite_eq_left hoff]
    change ((words32ToBytes ((onlineSImemWords.drop startWord).take count))[4 * i + k]'(by
      rw [words32ToBytes_length, hlen]; omega)).toBitVec = _
    rw [words32ToBytes_getElem _ (4 * i + k) (by rw [hlen]; omega)]
    have hd : (4 * i + k) / 4 = i := by omega
    have hm : (4 * i + k) % 4 = k := by omega
    simp only [hd, hm, List.getElem_take, List.getElem_drop]
  refine ⟨?_, ?_, ?_⟩
  · unfold readU16LE
    rw [show 4 * i + 1 = 4 * i + 1 from rfl, hbyte 1 (by omega),
      show (4 * i : Nat) = 4 * i + 0 from (Nat.add_zero _).symm, hbyte 0 (by omega)]
    generalize onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega) = w
    wnf_bv
  · unfold readU16LE
    rw [show 4 * i + 2 + 1 = 4 * i + 3 from rfl, hbyte 3 (by omega), hbyte 2 (by omega)]
    generalize onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega) = w
    wnf_bv
  · unfold readU32LE
    rw [hbyte 3 (by omega), hbyte 2 (by omega), hbyte 1 (by omega),
      show (4 * i : Nat) = 4 * i + 0 from (Nat.add_zero _).symm, hbyte 0 (by omega)]
    generalize onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega) = w
    wnf_bv

theorem checkWordSpecs_get {startWord i : Nat} {specs : List WordSpec}
    (h : checkWordSpecs startWord specs = true) (hi : i < specs.length) :
    startWord + i < 876 ∧
    checkWordSpec
      (onlineSImemWords[startWord + i]'(by
        have hlen := onlineSImemWords_length
        unfold checkWordSpecs at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega))
      specs[i] = true := by
  unfold checkWordSpecs at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hlen := onlineSImemWords_length
  have hlt : startWord + i < 876 := by omega
  refine ⟨hlt, ?_⟩
  have hzLen : (List.zipWith checkWordSpec (onlineSImemWords.drop startWord) specs).length =
      specs.length := by
    rw [List.length_zipWith, List.length_drop]
    omega
  have hmem : (List.zipWith checkWordSpec (onlineSImemWords.drop startWord) specs)[i]'(by
      omega) ∈ List.zipWith checkWordSpec (onlineSImemWords.drop startWord) specs :=
    List.getElem_mem ..
  have htrue := List.all_eq_true.mp h.1 _ hmem
  simpa [List.getElem_zipWith, List.getElem_drop] using htrue

theorem fetchDecode_compute_of_w32 {startWord i : Nat} {specs : List WordSpec} {ins : Instr}
    (h : checkWordSpecs startWord specs = true) (hi : i < specs.length)
    (hsp : specs[i] = .w32 ins) (hlo : 2 ≤ startWord + i) (hhi : startWord + i < 853) :
    fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32
      (Int64.ofNat (4 * (startWord + i))) = some (4, ins) := by
  have ⟨_, hck⟩ := checkWordSpecs_get h hi
  rw [hsp] at hck
  unfold checkWordSpec at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  have hru : readU16LE onlineSComputeImg (4 * (startWord + i - 2)) =
        (onlineSImemWords[startWord + i]'(by
          rw [onlineSImemWords_length]; omega)).extractLsb' 0 16 ∧
      readU16LE onlineSComputeImg (4 * (startWord + i - 2) + 2) =
        (onlineSImemWords[startWord + i]'(by
          rw [onlineSImemWords_length]; omega)).extractLsb' 16 16 ∧
      readU32LE onlineSComputeImg (4 * (startWord + i - 2)) =
        onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega) := by
    have h0 := readU16LE_slice 2 851 (startWord + i - 2) (by decide) (by omega)
    have hidx : 2 + (startWord + i - 2) = startWord + i := by omega
    simpa only [hidx, onlineSComputeImg] using h0
  have hpcNat : (Int64.ofNat (4 * (startWord + i))).toUInt64.toNat = 4 * (startWord + i) := by
    have hlt : 4 * (startWord + i) < 2 ^ 64 := by omega
    change (BitVec.ofNat 64 (4 * (startWord + i))).toNat = _
    simp [Nat.mod_eq_of_lt hlt]
  have hsz := onlineSComputeImg_size
  have hin : pcInImage 0x0008#32 onlineSComputeImg.size (Int64.ofNat (4 * (startWord + i))) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hsz]; decide
    · rw [hpcNat]; simp only [BitVec.toNat_ofNat]; omega
    · rw [hpcNat, hsz]; simp only [BitVec.toNat_ofNat]; omega
  unfold fetchDecode
  rw [ite_eq_left hin]
  have hoff : (Int64.ofNat (4 * (startWord + i))).toUInt64.toNat - (0x0008#32).toNat =
      4 * (startWord + i - 2) := by
    rw [hpcNat]; simp only [BitVec.toNat_ofNat]; omega
  have hal : (Int64.ofNat (4 * (startWord + i))).toUInt64.toNat % Config.rv32imc.ialign = 0 := by
    rw [hpcNat]; change (4 * (startWord + i)) % 2 = 0; omega
  rw [ite_eq_left hal]
  dsimp only
  rw [hoff]
  have h2 : 4 * (startWord + i - 2) + 2 ≤ onlineSComputeImg.size := by rw [hsz]; omega
  have h4 : 4 * (startWord + i - 2) + 4 ≤ onlineSComputeImg.size := by rw [hsz]; omega
  rw [ite_eq_left h2, hru.1, ite_eq_left hck.1, ite_eq_left h4, hru.2.2]
  dsimp only [Config.rv32imc, Config.hasExt32]
  rw [hck.2]
  rfl

theorem fetchDecode_compute_of_w16 {startWord i : Nat} {specs : List WordSpec} {loIns hiIns : Instr}
    (h : checkWordSpecs startWord specs = true) (hi : i < specs.length)
    (hsp : specs[i] = .w16 loIns hiIns) (hlo : 2 ≤ startWord + i) (hhi : startWord + i < 853) :
    fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32
      (Int64.ofNat (4 * (startWord + i))) = some (2, loIns) ∧
    fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32
      (Int64.ofNat (4 * (startWord + i) + 2)) = some (2, hiIns) := by
  have ⟨_, hck⟩ := checkWordSpecs_get h hi
  rw [hsp] at hck
  unfold checkWordSpec at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hck
  have hru : readU16LE onlineSComputeImg (4 * (startWord + i - 2)) =
        (onlineSImemWords[startWord + i]'(by
          rw [onlineSImemWords_length]; omega)).extractLsb' 0 16 ∧
      readU16LE onlineSComputeImg (4 * (startWord + i - 2) + 2) =
        (onlineSImemWords[startWord + i]'(by
          rw [onlineSImemWords_length]; omega)).extractLsb' 16 16 ∧
      readU32LE onlineSComputeImg (4 * (startWord + i - 2)) =
        onlineSImemWords[startWord + i]'(by rw [onlineSImemWords_length]; omega) := by
    have h0 := readU16LE_slice 2 851 (startWord + i - 2) (by decide) (by omega)
    have hidx : 2 + (startWord + i - 2) = startWord + i := by omega
    simpa only [hidx, onlineSComputeImg] using h0
  have hsz := onlineSComputeImg_size
  have hMk : ∀ (lane : Nat) (hl : lane = 0 ∨ lane = 2) (ins : Instr),
      ((readU16LE onlineSComputeImg (4 * (startWord + i - 2) + lane)).extractLsb' 0 2 == 3#2) =
        false →
      decode16 .RV32 (readU16LE onlineSComputeImg (4 * (startWord + i - 2) + lane)) = some ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32
        (Int64.ofNat (4 * (startWord + i) + lane)) = some (2, ins) :=
    fun lane hl ins hnot hdec => by
    have hpcNat : (Int64.ofNat (4 * (startWord + i) + lane)).toUInt64.toNat =
        4 * (startWord + i) + lane := by
      have hlt : 4 * (startWord + i) + lane < 2 ^ 64 := by omega
      change (BitVec.ofNat 64 (4 * (startWord + i) + lane)).toNat = _
      simp [Nat.mod_eq_of_lt hlt]
    have hin : pcInImage 0x0008#32 onlineSComputeImg.size
        (Int64.ofNat (4 * (startWord + i) + lane)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hsz]; decide
      · rw [hpcNat]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hpcNat, hsz]; simp only [BitVec.toNat_ofNat]; omega
    have hal : (Int64.ofNat (4 * (startWord + i) + lane)).toUInt64.toNat %
        Config.rv32imc.ialign = 0 := by
      rw [hpcNat]; change (4 * (startWord + i) + lane) % 2 = 0; omega
    have hoff : (Int64.ofNat (4 * (startWord + i) + lane)).toUInt64.toNat - (0x0008#32).toNat =
        4 * (startWord + i - 2) + lane := by
      rw [hpcNat]; simp only [BitVec.toNat_ofNat]; omega
    unfold fetchDecode
    rw [ite_eq_left hin, ite_eq_left hal]
    dsimp only
    rw [hoff, ite_eq_left (by rw [hsz]; omega),
      ite_eq_right (by rw [hnot]; decide), ite_eq_left (rfl : Config.rv32imc.hasC = true), hdec]
  refine ⟨?_, hMk 2 (Or.inr rfl) hiIns (by rw [hru.2.1]; exact hck.1.1.2)
      (by rw [hru.2.1]; exact hck.2)⟩
  simpa using hMk 0 (Or.inl rfl) loIns (by rw [Nat.add_zero, hru.1]; exact hck.1.1.1)
    (by rw [Nat.add_zero, hru.1]; exact hck.1.2)

theorem checkDecodedTable_of_forall {img : ByteArray} {baseAddr : BitVec 32}
    {entries : List (Nat × Nat × Instr)}
    (h : ∀ e ∈ entries,
      fetchDecode Config.rv32imc img baseAddr (Int64.ofNat e.1) = some (e.2.1, e.2.2)) :
    checkDecodedTable img baseAddr entries = true := by
  unfold checkDecodedTable
  rw [List.all_eq_true]
  intro ⟨pc, sz, ins⟩ hm
  exact decide_eq_true (h (pc, sz, ins) hm)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
