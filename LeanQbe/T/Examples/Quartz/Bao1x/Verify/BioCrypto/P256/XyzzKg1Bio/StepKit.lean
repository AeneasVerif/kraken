/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsSingle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Kraken `CTByteSem` Stepping & SRAM Framing Kit for `p256_1core_xyzz_kg` (`XyzzKg1Bio.StepKit`)

Directly layers over `BioKrakenKit.SeqCore`, `BioKrakenKit.ByteCtStep`, and
`Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) on the exact linked `p256_1core_xyzz_kg`
binary (`0x000..0xefc`, 3,836 B):
1. Concrete image slices (`xyzzKgImemWords`, `xyzzKgTextImg`, `xyzzKgRodataWords`) and
   `XyzzKgImemLoaded` (`ImemMatchesImage (imems.get 0) p256_1core_xyzz_kg`).
2. Word-backed Kraken `Mem 32` model (`mkXyzzKgMem`) covering `.rodata` (`0x0adc..0x0efc`,
   264 words: `const_N`, `tbl_2x4_lo`, `tbl_2x4_hi`) and the 260 B stack frame
   (`0x0efc..0x1000`, 65 words, shared across Phase 1 `sp = 0xefc` and Phase 2 `sp = 0xf30`).
3. `CtReach` continuation judgment over `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
   xyzzKgTextImg 0#32)` with 1-step rules for all RV32IMC + Zmmul instructions used in the binary.
4. Decidable instruction-list verifier (`checkInstrs`) and pure/stack leak checker
   (`checkPcPure`, `checkLeakPureStack`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `p256_1core_xyzz_kg` Image Data & IMEM Predicate -/

/-- Exact 959-word 32-bit IMEM image of `p256_1core_xyzz_kg` (695w `.text` + 264w `.rodata`). -/
noncomputable def xyzzKgImemWords : List (BitVec 32) :=
  imemWordsOfImage p256_1core_xyzz_kg

/-- Exact 264-word `.rodata` image (`const_N` at `0xadc`, `tbl_2x4_lo` at `0xafc`,
`tbl_2x4_hi` at `0xcfc`). -/
noncomputable def xyzzKgRodataWords : List (BitVec 32) :=
  p256_1core_xyzz_kg.rodataWords

/-- Core 0 IMEM holds every 32-bit word of `p256_1core_xyzz_kg` at words `0..958`. -/
noncomputable def XyzzKgImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_1core_xyzz_kg

theorem xyzzKgTextWords_length :
    (packHalfwordsToWords32 p256_1core_xyzz_kg.textHalfwords).length = 695 := by
  have hcert := checkP256CryptoImage_sound p256_1core_xyzz_kg p256_1core_xyzz_kg_cert
  have htxt : p256_1core_xyzz_kg.textHalfwords.length * 2 = 2780 := hcert.2.2.2.1
  rw [packHalfwordsToWords32_length]
  omega

theorem xyzzKgRodataWords_length : xyzzKgRodataWords.length = 264 := by
  have hcert := checkP256CryptoImage_sound p256_1core_xyzz_kg p256_1core_xyzz_kg_cert
  have hro : p256_1core_xyzz_kg.rodataWords.length * 4 = 1056 := hcert.2.2.2.2.1
  dsimp only [xyzzKgRodataWords]
  omega

theorem xyzzKgImemWords_length : xyzzKgImemWords.length = 959 := by
  simp only [xyzzKgImemWords, imemWordsOfImage, List.length_append,
    xyzzKgTextWords_length, show p256_1core_xyzz_kg.rodataWords.length = 264 from
      xyzzKgRodataWords_length]

theorem xyzzKgRodata_in_imem (i : Nat) (hi : i < 264) :
    xyzzKgImemWords[695 + i]'(by rw [xyzzKgImemWords_length]; omega) =
      xyzzKgRodataWords[i]'(by rw [xyzzKgRodataWords_length]; exact hi) := by
  have hge : (packHalfwordsToWords32 p256_1core_xyzz_kg.textHalfwords).length ≤ 695 + i := by
    rw [xyzzKgTextWords_length]
    omega
  simp only [xyzzKgImemWords, imemWordsOfImage]
  rw [List.getElem_append_right hge]
  simp only [xyzzKgTextWords_length, Nat.add_sub_cancel_left, xyzzKgRodataWords]

/-- Exact 2,780-byte `.text` image of `p256_1core_xyzz_kg` mapped at `0x0000#32`. -/
noncomputable def xyzzKgTextImg : ByteArray :=
  ByteArray.mk (words32ToBytes (xyzzKgImemWords.take 695)).toArray

theorem xyzzKgTextImg_size : xyzzKgTextImg.size = 2780 := by
  have hlen : (xyzzKgImemWords.take 695).length = 695 := by
    rw [List.length_take, xyzzKgImemWords_length]
    decide
  simp only [xyzzKgTextImg, ByteArray.size, List.size_toArray, words32ToBytes_length, hlen]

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
      have ho' : off' < 4 * rest.length := by
        simp at hoff
        omega
      simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'

theorem xyzzKgText_codeMatches {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems) :
    bioCodeMatchesImage 0 sh xyzzKgTextImg 0#32 := by
  have hsz := xyzzKgTextImg_size
  have hlen : (xyzzKgImemWords.take 695).length = 695 := by
    rw [List.length_take, xyzzKgImemWords_length]
    decide
  refine ⟨by rw [hsz]; decide, fun off hoff => ?_, fun off hoff => ?_⟩
  · rw [hsz] at hoff
    left
    simp only [BitVec.zero_add, BitVec.toNat_ofNat]
    omega
  · have hoff' : off < 2780 := hsz ▸ hoff
    have haddr : 0#32 + BitVec.ofNat 32 off = BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]
      omega
    rw [haddr, bioReadByte_local 0 sh (off / 4) (off % 4) (by omega) (by omega)]
    have hidx : off / 4 < (imemWordsOfImage p256_1core_xyzz_kg).length := by
      change off / 4 < xyzzKgImemWords.length
      rw [xyzzKgImemWords_length]
      omega
    rw [him (off / 4) hidx]
    unfold byteAt
    rw [dite_eq_left hoff]
    change _ = ((words32ToBytes (xyzzKgImemWords.take 695))[off]'(by
      rw [words32ToBytes_length, hlen]; omega)).toBitVec
    rw [words32ToBytes_getElem _ off (by rw [hlen]; omega)]
    simp [List.getElem_take, xyzzKgImemWords]

/-! ## 2. Word-Backed Kraken `Mem 32` Model (`.rodata` + 260 B Stack) -/

/-- Functional update of the 65-word stack map (`0x0efc..0x1000`). -/
noncomputable def stackSet (st : Fin 65 → BitVec 32) (i : Fin 65) (v : BitVec 32) :
    Fin 65 → BitVec 32 :=
  fun j => if j = i then v else st j

@[simp] theorem stackSet_same (st : Fin 65 → BitVec 32) (i : Fin 65) (v : BitVec 32) :
    stackSet st i v i = v := by simp [stackSet]

@[simp] theorem stackSet_ne (st : Fin 65 → BitVec 32) {i j : Fin 65} (hne : j ≠ i) (v : BitVec 32) :
    stackSet st i v j = st j := by simp [stackSet, hne]

/-- Kraken `Mem 32` containing `.rodata` (`0x0adc..0x0efc`, 264 words) disjoint-unioned with
the 260-byte stack frame (`0x0efc..0x1000`, 65 words). -/
noncomputable def mkXyzzKgMem (st : Fin 65 → BitVec 32) : Mem 32 :=
  ((words32ToBytes xyzzKgRodataWords).At 0x0adc#32).union
    ((words32ToBytes (List.ofFn st)).At 0x0efc#32)

/-- Extract `n` consecutive words starting at word offset `off` from stack state `st`. -/
noncomputable def stackSlice (st : Fin 65 → BitVec 32) (off n : Nat) (h : off + n ≤ 65) :
    List (BitVec 32) :=
  List.ofFn fun k : Fin n => st ⟨off + k.val, by omega⟩

@[grind =] theorem stackSlice_length (st : Fin 65 → BitVec 32) (off n : Nat) (h : off + n ≤ 65) :
    (stackSlice st off n h).length = n := by
  simp only [stackSlice, List.length_ofFn]

@[grind =] theorem stackSlice_getElem (st : Fin 65 → BitVec 32) (off n : Nat) (h : off + n ≤ 65)
    {i : Nat} (hi : i < n) :
    (stackSlice st off n h)[i]'(by rw [stackSlice_length]; exact hi) = st ⟨off + i, by omega⟩ := by
  simp only [stackSlice, List.getElem_ofFn]

theorem stackSlice_eq_of_eq {st₁ st₂ : Fin 65 → BitVec 32} {off n : Nat} (h : off + n ≤ 65)
    (heq : ∀ k (hk : k < n), st₁ ⟨off + k, by omega⟩ = st₂ ⟨off + k, by omega⟩) :
    stackSlice st₁ off n h = stackSlice st₂ off n h := by
  apply List.ext_getElem (by simp only [stackSlice_length])
  intro i hi _
  rw [stackSlice_length] at hi
  rw [stackSlice_getElem _ _ _ _ hi, stackSlice_getElem _ _ _ _ hi]
  exact heq i hi

private theorem rodata_stack_disjoint (st : Fin 65 → BitVec 32) :
    ((words32ToBytes xyzzKgRodataWords).At 0x0adc#32).inter
      ((words32ToBytes (List.ofFn st)).At 0x0efc#32) = ∅ :=
  mem_words_disjoint xyzzKgRodataWords (List.ofFn st) 0x0adc#32 0x0efc#32
    (by rw [xyzzKgRodataWords_length]; decide)
    (by rw [List.length_ofFn]; decide)
    (Or.inl (by rw [xyzzKgRodataWords_length]; decide))

theorem bioLocalSramDom_mkXyzzKgMem (st : Fin 65 → BitVec 32) :
    BioLocalSramDom (mkXyzzKgMem st) := by
  intro a ha
  unfold mkXyzzKgMem at ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with hro | hst
  · exact bioLocalSramDom_words xyzzKgRodataWords 0x0adc#32
      (by rw [xyzzKgRodataWords_length]; decide) a hro
  · exact bioLocalSramDom_words (List.ofFn st) 0x0efc#32
      (by rw [List.length_ofFn]; decide) a hst

theorem codeDisj_mkXyzzKgMem (st : Fin 65 → BitVec 32) :
    ∀ a : BitVec 32, a ∈ mkXyzzKgMem st →
      ¬((0#32 : BitVec 32).toNat ≤ a.toNat ∧
        a.toNat < (0#32 : BitVec 32).toNat + xyzzKgTextImg.size) := by
  intro a ha ⟨_, hlt⟩
  rw [xyzzKgTextImg_size] at hlt
  unfold mkXyzzKgMem at ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      _root_.mem_At_iff, _root_.mem_At_iff, words32ToBytes_length, words32ToBytes_length,
      xyzzKgRodataWords_length, List.length_ofFn] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt
    omega

theorem bioMemAgrees_mkXyzzKgMem {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    (st : Fin 65 → BitVec 32)
    (hst : readBioWords 0 sh 0x0efc#32 65 = List.ofFn st) :
    bioMemAgrees 0 sh (mkXyzzKgMem st) := by
  have hroWords : readBioWords 0 sh 0x0adc#32 264 = xyzzKgRodataWords := by
    rw [readBioWords_localRam_eq_readImemWords 0 sh 0x0adc#32 264 (by decide) (by decide)]
    apply List.ext_getElem (by rw [readImemWords_length, xyzzKgRodataWords_length])
    intro i hi _
    rw [readImemWords_length] at hi
    rw [readImemWords_getElem _ _ hi]
    have hidx : 695 + i < (imemWordsOfImage p256_1core_xyzz_kg).length := by
      change 695 + i < xyzzKgImemWords.length
      rw [xyzzKgImemWords_length]
      omega
    exact (him (695 + i) hidx).trans (xyzzKgRodata_in_imem i hi)
  have hagRo : bioMemAgrees 0 sh ((words32ToBytes xyzzKgRodataWords).At 0x0adc#32) := by
    rw [← hroWords]
    exact bioMemAgrees_of_readBioWords 0 sh 0x0adc#32 264 (by decide) (by decide)
  have hagSt : bioMemAgrees 0 sh ((words32ToBytes (List.ofFn st)).At 0x0efc#32) := by
    rw [← hst]
    exact bioMemAgrees_of_readBioWords 0 sh 0x0efc#32 65 (by decide) (by decide)
  intro a b hg
  unfold mkXyzzKgMem at hg
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hg
  cases h2 : ((words32ToBytes (List.ofFn st)).At 0x0efc#32)[a]? with
  | some b2 =>
    rw [h2, Option.some_or] at hg
    cases hg
    exact hagSt a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])
  | none =>
    rw [h2, Option.none_or] at hg
    exact hagRo a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])

theorem readBioWords_of_bioMemAgrees_mkXyzzKgMem {sh : BioSharedState}
    {st : Fin 65 → BitVec 32} (hag : bioMemAgrees 0 sh (mkXyzzKgMem st)) :
    readBioWords 0 sh 0x0efc#32 65 = List.ofFn st := by
  have hStMem : ∀ (i : Fin 65) (lane : Nat), lane < 4 →
      bioReadByte 0 sh (0x0efc#32 + BitVec.ofNat 32 (4 * i.val + lane)) =
        (st i).extractLsb' (8 * lane) 8 := fun i lane hlane => by
    have hlen : (words32ToBytes (List.ofFn st)).length = 260 := by
      rw [words32ToBytes_length, List.length_ofFn]
    have hgAt := get?_At_idx (words32ToBytes (List.ofFn st)) 0x0efc#32 (4 * i.val + lane)
      (by omega) (by rw [hlen]; decide)
    have hg : (mkXyzzKgMem st).get? (0x0efc#32 + BitVec.ofNat 32 (4 * i.val + lane)) =
        some ((words32ToBytes (List.ofFn st))[4 * i.val + lane]'(by rw [hlen]; omega)) := by
      unfold mkXyzzKgMem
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
  rw [readBioWords_getElem 0 sh 0x0efc#32 hidx, List.getElem_ofFn]
  let i : Fin 65 := ⟨idx, hidx⟩
  have hWordEq : ∀ lane : Nat, lane < 4 →
      bioReadWord32 0 sh (0x0efc#32 + BitVec.ofNat 32 (4 * idx + lane)) =
        bioReadWord32 0 sh (0x0efc#32 + BitVec.ofNat 32 (4 * idx)) := fun lane hlane => by
    unfold bioReadWord32 routeAddr
    rw [show (0x0efc#32 + BitVec.ofNat 32 (4 * idx + lane)) &&& ~~~3#32 =
      (0x0efc#32 + BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32 by wnf_omega]
  have hLaneEq : ∀ lane : Nat, lane < 4 →
      ((0x0efc#32 + BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane :=
    fun lane hlane => by wnf_omega
  have hExt : ∀ lane : Nat, lane < 4 →
      (bioReadWord32 0 sh (0x0efc#32 + BitVec.ofNat 32 (4 * idx))).extractLsb' (8 * lane) 8 =
        (st i).extractLsb' (8 * lane) 8 := fun lane hlane => by
    have hb := hStMem i lane hlane
    unfold bioReadByte at hb
    rw [hWordEq lane hlane, hLaneEq lane hlane] at hb
    have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> exact hb
  have hRecomb : ∀ w : BitVec 32,
      w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w :=
    fun w => by simpa [leBytesToU32] using leBytesToU32_u32ToLEBytes w
  rw [← hRecomb (bioReadWord32 0 sh (0x0efc#32 + BitVec.ofNat 32 (4 * idx))), ← hRecomb (st i),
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

theorem loadInt_mkXyzzKgMem_stack (st : Fin 65 → BitVec 32) (i : Fin 65) :
    Mem.loadInt (mkXyzzKgMem st) (0x0efc#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (st i))) := by
  have hld := loadInt_words_union_right (m1 := (words32ToBytes xyzzKgRodataWords).At 0x0adc#32)
    (List.ofFn st) 0x0efc#32 i.val (by rw [List.length_ofFn]; exact i.isLt)
    (by rw [List.length_ofFn]; decide)
  rw [List.getElem_ofFn] at hld
  exact hld

theorem loadInt_mkXyzzKgMem_rodata (st : Fin 65 → BitVec 32) (i : Fin 264) :
    Mem.loadInt (mkXyzzKgMem st) (0x0adc#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (xyzzKgRodataWords[i.val]'(by
        rw [xyzzKgRodataWords_length]; exact i.isLt)))) := by
  have hcomm : mkXyzzKgMem st =
      ((words32ToBytes (List.ofFn st)).At 0x0efc#32).union
        ((words32ToBytes xyzzKgRodataWords).At 0x0adc#32) := by
    unfold mkXyzzKgMem
    exact Std.ExtHashMap.union_comm_of_disjoint _ _ (rodata_stack_disjoint st)
  rw [hcomm]
  exact loadInt_words_union_right xyzzKgRodataWords 0x0adc#32 i.val
    (by rw [xyzzKgRodataWords_length]; exact i.isLt) (by rw [xyzzKgRodataWords_length]; decide)

theorem storeInt_mkXyzzKgMem_stack (st : Fin 65 → BitVec 32) (i : Fin 65) (v : BitVec 32) :
    Mem.storeInt (mkXyzzKgMem st) (0x0efc#32 + BitVec.ofNat 32 (4 * i.val)) 4 v.toInt =
      mkXyzzKgMem (stackSet st i v) := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, ← u32ToLEBytes_eq_toBytes v]
  unfold mkXyzzKgMem
  apply Std.ExtHashMap.ext_getElem?
  intro a
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hlenV : (u32ToLEBytes v).length = 4 := rfl
  have hlenSt : (words32ToBytes (List.ofFn st)).length = 260 := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hlenUp : (words32ToBytes (List.ofFn (stackSet st i v))).length = 260 := by
    rw [words32ToBytes_length, List.length_ofFn]
  rw [get?_At (u32ToLEBytes v) (0x0efc#32 + BitVec.ofNat 32 (4 * i.val)) a (by rw [hlenV]; decide)]
  rw [get?_At (words32ToBytes (List.ofFn st)) 0x0efc#32 a (by rw [hlenSt]; decide)]
  rw [get?_At (words32ToBytes (List.ofFn (stackSet st i v))) 0x0efc#32 a (by rw [hlenUp]; decide)]
  by_cases hhit : (a - (0x0efc#32 + BitVec.ofNat 32 (4 * i.val))).toNat < 4
  · let lane := (a - (0x0efc#32 + BitVec.ofNat 32 (4 * i.val))).toNat
    have hi := i.isLt
    have hlane : lane < 4 := hhit
    have hoff : (a - 0x0efc#32).toNat = 4 * i.val + lane := by
      have ha : a = 0x0efc#32 + BitVec.ofNat 32 (4 * i.val) + BitVec.ofNat 32 lane := by
        dsimp only [lane]
        wnf_omega
      conv => lhs
      rw [ha]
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
    by_cases hst : (a - 0x0efc#32).toNat < 260
    · rw [List.getElem?_eq_getElem (by rw [hlenSt]; exact hst),
          List.getElem?_eq_getElem (by rw [hlenUp]; exact hst)]
      have hne : (a - 0x0efc#32).toNat / 4 ≠ i.val := by
        intro heq
        have hi := i.isLt
        have hlt : (a - (0x0efc#32 + BitVec.ofNat 32 (4 * i.val))).toNat < 4 := by
          have ha : a = 0x0efc#32 + BitVec.ofNat 32 (a - 0x0efc#32).toNat := by wnf_omega
          conv => lhs
          rw [ha]
          wnf_omega
        exact hhit hlt
      have hbEq :
          (words32ToBytes (List.ofFn st))[(a - 0x0efc#32).toNat]'(by rw [hlenSt]; exact hst) =
          (words32ToBytes (List.ofFn (stackSet st i v)))[(a - 0x0efc#32).toNat]'(by
            rw [hlenUp]; exact hst) := by
        apply UInt8.toBitVec_inj.mp
        rw [words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; exact hst),
            words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; exact hst)]
        simp only [List.getElem_ofFn]
        rw [stackSet_ne st (by intro h; exact hne (congrArg Fin.val h))]
      rw [hbEq]
    · rw [List.getElem?_eq_none (by rw [hlenSt]; omega),
          List.getElem?_eq_none (by rw [hlenUp]; omega)]

/-! ## 3. `CtReach` Continuation Judgment & 1-Step Rules (`byteStepCT` / `CtProfile.bao1x`) -/

/-- Exact CPS CT reachability judgment directly over `Kraken.RISCV.CT.byteStepCT Config.rv32imc
CtProfile.bao1x xyzzKgTextImg 0#32`. -/
noncomputable def CtReach (ms₀ ms₁ : MachineState 32) (L : LeakTrace 32) : Prop :=
  ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x xyzzKgTextImg 0#32) Q ⟨ms₁, k ++ L⟩ →
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x xyzzKgTextImg 0#32) Q ⟨ms₀, k⟩

theorem CtReach.refl (ms : MachineState 32) : CtReach ms ms [] :=
  fun _ _ hQ => by simpa using hQ

theorem CtReach.trans {ms₀ ms₁ ms₂ : MachineState 32} {L₁ L₂ : LeakTrace 32}
    (h₁ : CtReach ms₀ ms₁ L₁) (h₂ : CtReach ms₁ ms₂ L₂) :
    CtReach ms₀ ms₂ (L₁ ++ L₂) :=
  fun k Q hQ => h₁ k Q (h₂ (k ++ L₁) Q (by simpa [List.append_assoc] using hQ))

theorem CtReach.toEventually {ms₀ ms₁ : MachineState 32} {L : LeakTrace 32}
    (h : CtReach ms₀ ms₁ L) (k₀ : LeakTrace 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x xyzzKgTextImg 0#32)
      (fun st => st.ms = ms₁ ∧ st.leak = k₀ ++ L) ⟨ms₀, k₀⟩ :=
  h k₀ _ (.done _ ⟨rfl, rfl⟩)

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

private theorem ctReach_step {d₀ : MachineData 32} {pc sz : Nat} {ins : Instr}
    {ms₁ : MachineState 32} {L : LeakTrace 32}
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ins))
    (hexec : ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
      Q ⟨ms₁, k ++ L⟩ →
      execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d₀, Int64.ofNat pc⟩, k⟩ sz ins Q) :
    CtReach ⟨d₀, Int64.ofNat pc⟩ ms₁ L := fun k _ hQ =>
  byteStepCT_fetch_step hfd (hexec k _ hQ)

/-- 1-step `CtReach` for silent binary ALU/M-ext ops (`ADD`, `SUB`, `XOR`, `OR`, `AND`,
`SLTU`, `SLL`, `SRL`, `SRA`, `MUL`, `MULH`, `MULHSU`, `MULHU`) under `CtProfile.bao1x`. -/
theorem ct_step_alu {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg}
    {val : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 r2, op = .ADD rd r1 r2 ∧ val = d.regs.get r1 + d.regs.get r2) ∨
      (∃ r1 r2, op = .SUB rd r1 r2 ∧ val = d.regs.get r1 - d.regs.get r2) ∨
      (∃ r1 r2, op = .XOR rd r1 r2 ∧ val = d.regs.get r1 ^^^ d.regs.get r2) ∨
      (∃ r1 r2, op = .OR rd r1 r2 ∧ val = d.regs.get r1 ||| d.regs.get r2) ∨
      (∃ r1 r2, op = .AND rd r1 r2 ∧ val = d.regs.get r1 &&& d.regs.get r2) ∨
      (∃ r1 r2, op = .SLTU rd r1 r2 ∧
        val = if BitVec.ult (d.regs.get r1) (d.regs.get r2) then 1#32 else 0#32) ∨
      (∃ r1 r2, op = .SLL rd r1 r2 ∧ val = d.regs.get r1 <<< ((d.regs.get r2).toNat % 32)) ∨
      (∃ r1 r2, op = .SRL rd r1 r2 ∧
        val = (d.regs.get r1).ushiftRight ((d.regs.get r2).toNat % 32)) ∨
      (∃ r1 r2, op = .SRA rd r1 r2 ∧
        val = BitVec.sshiftRight (d.regs.get r1) ((d.regs.get r2).toNat % 32)) ∨
      (∃ r1 r2, op = .MUL rd r1 r2 ∧ val = d.regs.get r1 * d.regs.get r2) ∨
      (∃ r1 r2, op = .MULH rd r1 r2 ∧
        val = BitVec.extractLsb' 32 32
          ((d.regs.get r1).signExtend 64 * (d.regs.get r2).signExtend 64)) ∨
      (∃ r1 r2, op = .MULHSU rd r1 r2 ∧
        val = BitVec.extractLsb' 32 32
          ((d.regs.get r1).signExtend 64 * (d.regs.get r2).zeroExtend 64)) ∨
      (∃ r1 r2, op = .MULHU rd r1 r2 ∧
        val = BitVec.extractLsb' 32 32
          ((d.regs.get r1).zeroExtend 64 * (d.regs.get r2).zeroExtend 64))) :
    CtReach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd val }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  rcases hval with ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, MachineData.setReg,
      Kraken.Effects.All, Config.rv32imc, Config.bits, Xlen.bits, CtProfile.bao1x,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    try simp only [↓reduceIte]
    try rw [BitVec.signExtend_eq]
    rw [hnx, hsw]
    exact hQ

/-- 1-step `CtReach` for silent immediate/shift-imm ops (`ADDI`, `LUI`, `ANDI`, `ORI`, `XORI`,
`SLTIU`, `SLLI`, `SRLI`, `SRAI`). -/
theorem ct_step_imm {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg}
    {val : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 imm, op = .ADDI rd r1 (.int64 imm) ∧
        val = d.regs.get r1 + imm.toBitVec.setWidth 32) ∨
      (∃ imm, op = .LUI rd (.int64 imm) ∧ val = imm.toBitVec.setWidth 32 <<< 12) ∨
      (∃ r1 imm, op = .ANDI rd r1 (.int64 imm) ∧
        val = d.regs.get r1 &&& imm.toBitVec.setWidth 32) ∨
      (∃ r1 imm, op = .ORI rd r1 (.int64 imm) ∧
        val = d.regs.get r1 ||| imm.toBitVec.setWidth 32) ∨
      (∃ r1 imm, op = .XORI rd r1 (.int64 imm) ∧
        val = d.regs.get r1 ^^^ imm.toBitVec.setWidth 32) ∨
      (∃ r1 imm, op = .SLTIU rd r1 (.int64 imm) ∧
        val = if BitVec.ult (d.regs.get r1) (imm.toBitVec.setWidth 32) then 1#32 else 0#32) ∨
      (∃ r1 sh, op = .SLLI rd r1 sh ∧ sh < 32 ∧ val = d.regs.get r1 <<< sh) ∨
      (∃ r1 sh, op = .SRLI rd r1 sh ∧ sh < 32 ∧ val = (d.regs.get r1).ushiftRight sh) ∨
      (∃ r1 sh, op = .SRAI rd r1 sh ∧ sh < 32 ∧ val = BitVec.sshiftRight (d.regs.get r1) sh)) :
    CtReach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd val }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  rcases hval with ⟨r1, imm, rfl, rfl⟩ | ⟨imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ |
    ⟨r1, imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ |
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
theorem ct_step_lw_stack {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 65}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (st idx), mkXyzzKgMem st, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt
    unfold isAligned
    wnf_omega
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_require_access (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkXyzzKgMem_stack st idx]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32ToLEBytes, BitVec.signExtend_eq, hnx, hsw]
  exact hQ

/-- 1-step `CtReach` for aligned 32-bit `.rodata` load (`LW rd, off(base)`). -/
theorem ct_step_lw_rodata {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 264}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0adc#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (xyzzKgRodataWords[idx.val]'(by rw [xyzzKgRodataWords_length]; exact idx.isLt)),
        mkXyzzKgMem st, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x0adc#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0adc#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt
    unfold isAligned
    wnf_omega
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_require_access (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkXyzzKgMem_rodata st idx]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32ToLEBytes, BitVec.signExtend_eq, hnx, hsw]
  exact hQ

/-- 1-step `CtReach` for aligned 32-bit stack store (`SW rs2, off(base)`). -/
theorem ct_step_sw_stack {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 65}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkXyzzKgMem (stackSet st idx (regs.get rs2)), csrs⟩, Int64.ofNat (pc + sz)⟩
      [ .fetch (BitVec.ofNat 32 pc) sz
      , .store (0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)) .W32 ] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt
    unfold isAligned
    wnf_omega
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_require_access (ctor := Kraken.Effects.require_write_access) (fun _ _ => Iff.rfl),
    loadInt_mkXyzzKgMem_stack st idx,
    BitVec.setWidth_eq, storeInt_mkXyzzKgMem_stack st idx (regs.get rs2), hnx, hsw]
  exact hQ

/-- 1-step `CtReach` for `JAL rd, imm`. -/
theorem ct_step_jal {d : MachineData 32} {pc sz tgt : Nat} {rd : Reg} {imm : Int64}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) :
    CtReach ⟨d, Int64.ofNat pc⟩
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

/-- 1-step `CtReach` for `JALR x0, rs1, 0` (`ret` / `jr rs1`). -/
theorem ct_step_jr {d : MachineData 32} {pc sz : Nat} {rs1 : Reg} {ra : BitVec 32}
    (hfit : pc + sz < 2 ^ 32) (hraEven : ra.toNat % 2 = 0)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩))
    (hra : d.regs.get rs1 = ra) :
    CtReach ⟨d, Int64.ofNat pc⟩
      ⟨d, Int64.ofBitVec (ra.zeroExtend 64)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jalr ra] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hraMask : (ra + 0#32) &&& ~~~1#32 = ra := by wnf_omega
  have hraSet : (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := by wnf_omega
  have hset0 : d.regs.set .x0 (BitVec.ofNat 32 (pc + sz)) = d.regs := by
    cases d
    rfl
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

/-- 1-step `CtReach` for conditional branches (`BEQ`, `BNE`, `BLT`, `BGE`). -/
theorem ct_step_branch {d : MachineData 32} {pc sz tgt : Nat} {op : Operation} {taken : Bool}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hbr :
      (∃ r1 r2 imm, op = .BEQ r1 r2 (.int64 imm) ∧
        (d.regs.get r1 == d.regs.get r2) = taken ∧
        ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BNE r1 r2 (.int64 imm) ∧
        (d.regs.get r1 != d.regs.get r2) = taken ∧
        ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BLT r1 r2 (.int64 imm) ∧
        BitVec.slt (d.regs.get r1) (d.regs.get r2) = taken ∧
        ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BGE r1 r2 (.int64 imm) ∧
        (!BitVec.slt (d.regs.get r1) (d.regs.get r2)) = taken ∧
        ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt)) :
    CtReach ⟨d, Int64.ofNat pc⟩
      ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_setWidth32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
  rcases hbr with ⟨r1, r2, imm, rfl, htk, htgt⟩ | ⟨r1, r2, imm, rfl, htk, htgt⟩ |
    ⟨r1, r2, imm, rfl, htk, htgt⟩ | ⟨r1, r2, imm, rfl, htk, htgt⟩
  all_goals
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget, Config.bits,
      Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
    rw [hnx]
    simp only [hsw, htk]
    cases taken
    · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hQ ⊢
      exact hQ
    · simp only [↓reduceIte, htgt, hmod, int64_ofNat_zeroExtend tgt htgtLt,
        Kraken.Effects.All] at hQ ⊢
      exact hQ

/-! ## 4. Concrete Instruction-List Verification & Purity Checker -/

/-- Check a contiguous sequence of `(size, Instr)` starting at byte `pc` in `xyzzKgTextImg`. -/
noncomputable def checkInstrs (pc : Nat) : List (Nat × Instr) → Bool
  | [] => true
  | (sz, ins) :: rest =>
    decide (fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ins)) &&
      checkInstrs (pc + sz) rest

/-- Byte length of an instruction list. -/
noncomputable def instrsBytes : List (Nat × Instr) → Nat
  | [] => 0
  | (sz, _) :: rest => sz + instrsBytes rest

theorem checkInstrs_append (pc : Nat) (a b : List (Nat × Instr)) :
    checkInstrs pc (a ++ b) = (checkInstrs pc a && checkInstrs (pc + instrsBytes a) b) := by
  induction a generalizing pc with
  | nil => simp [checkInstrs, instrsBytes]
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [List.cons_append, checkInstrs, instrsBytes, ih, Bool.and_assoc, Nat.add_assoc]

theorem fetchDecode_of_checkInstrs_head {pc sz : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    (h : checkInstrs pc ((sz, ins) :: rest) = true) :
    fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ins) ∧
      checkInstrs (pc + sz) rest = true := by
  simpa [checkInstrs, Bool.and_eq_true, decide_eq_true_eq] using h

/-- Decidable table checking `(pc, sz, ins)` entries against `xyzzKgTextImg`. -/
noncomputable def checkDecodedTable (entries : List (Nat × Nat × Instr)) : Bool :=
  entries.all fun (pc, sz, ins) =>
    decide (fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ins))

theorem fetchDecode_of_table {entries : List (Nat × Nat × Instr)} {pc sz : Nat} {ins : Instr}
    (h : checkDecodedTable entries = true) (hm : (pc, sz, ins) ∈ entries) :
    fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ins) :=
  of_decide_eq_true (List.all_eq_true.mp h (pc, sz, ins) hm)

/-- Check whether the instruction at byte `pc` in `xyzzKgTextImg` is a pure RV32IMC +
`{x26, x27}` scratch instruction (`isPureRv32eScratchBioInstr`). -/
noncomputable def checkPcPure (pc : Nat) : Bool :=
  if pc % 2 != 0 || pc + 2 > xyzzKgTextImg.size then false
  else
    let lo := readU16LE xyzzKgTextImg pc
    let w32 :=
      if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
      else 0#16 ++ lo
    match bioDecode lo w32 with
    | some d => isPureRv32eScratchBioInstr d
    | none => false

/-- Check that every `.fetch` PC in a `LeakTrace 32` is pure RV32IMC + `{x26, x27}` scratch,
and every `.store` targets the 260 B stack (`0x0efc..0x1000`). -/
noncomputable def checkLeakPureStack : LeakTrace 32 → Bool
  | [] => true
  | .fetch pc _ :: rest => checkPcPure pc.toNat && checkLeakPureStack rest
  | .store a _ :: rest =>
    decide (0x0efc ≤ a.toNat ∧ a.toNat < 0x1000) && checkLeakPureStack rest
  | _ :: rest => checkLeakPureStack rest

theorem checkLeakPureStack_append (a b : LeakTrace 32) :
    checkLeakPureStack (a ++ b) = (checkLeakPureStack a && checkLeakPureStack b) := by
  induction a with
  | nil => simp [checkLeakPureStack]
  | cons e rest ih =>
    cases e <;> simp [checkLeakPureStack, ih, Bool.and_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
