/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Shared 4-Core Machine-Code & IO-Trace Foundation (`X25519_4Bio.Common`)

Zero-Kraken-TCB public foundation for all 4 linked Baochip-1x RV32IMC+Zmmul+BIO firmware images
`x25519_4core_c{0,1,2,3}`:
1. Parametric per-core image accessors (`imgOfCore`, `coreHwAt`, `coreDecodeAt`, `coreImemLoaded`)
   with O(chunks) kernel decoding and automatic bridging from BOTH `TargetImemsLoaded .x25519_4bio`
   and `Core4ImemsLoaded`.
2. Single-core IO-traced execution predicate (`BioIoOp`, `IoStepMatches`, `CoreIoExec`,
   `CoreEndState`) capturing exact deterministic PC traces, FIFO pushes/pops, 11-bit event ops,
   clock reads, and `NoQuantumAccess` / `NoGpioAccess` purely over `BioIsa.stepCore`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (regionToHwChunks chunksGetHw readWords readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   limbs32Val_append limbs32Val_lt_pow limbs9Signed p25519Words limbs32Val_p25519Words
   bv32_even_and_not1 mergeWordMask_all bv32_add_carry_eq bv32_add_carry_left_eq
   bv32_sub_borrow_eq)

@[expose] public section

/-! ## 1. Per-Core Linked Images, Fast Halfword Lookup & Stack Bounds -/

/-- Exact checked-in `BioCryptoImage` for core `cid` of `x25519_4bio`. -/
def imgOfCore (cid : CoreId) : BioCryptoImage :=
  match cid.val with
  | 0 => x25519_4core_c0
  | 1 => x25519_4core_c1
  | 2 => x25519_4core_c2
  | _ => x25519_4core_c3

/-- Exact `.text` byte size of core `cid` of `x25519_4bio`. -/
def coreTextBytes (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 3854
  | 1 => 3792
  | 2 => 3868
  | _ => 3902

/-- Exact `.text` halfword count of core `cid`. -/
def coreHwLen (cid : CoreId) : Nat := coreTextBytes cid / 2

/-- Minimum stack byte address (`0x1000 - peakStackBytes`) for core `cid`. -/
def coreStackBase (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 0x0F34
  | 1 => 0x0F14
  | 2 => 0x0F38
  | _ => 0x0F64

/-- Minimum stack word index (`coreStackBase cid / 4`) for core `cid`. -/
def coreStackWord (cid : CoreId) : Nat := coreStackBase cid / 4

/-- Number of 32-bit image words (`(coreHwLen cid + 1) / 2`) for core `cid`. -/
def coreImageWords (cid : CoreId) : Nat := (coreHwLen cid + 1) / 2

theorem coreImageWords_le_stackWord (cid : CoreId) :
    coreImageWords cid ≤ coreStackWord cid := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp [coreImageWords, coreHwLen, coreTextBytes, coreStackWord, coreStackBase]
    decide

theorem coreStackWord_lt_1024 (cid : CoreId) : coreStackWord cid < 1024 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp [coreStackWord, coreStackBase]
    decide

theorem coreTextBytes_lt_0x1000 (cid : CoreId) : coreTextBytes cid < 0x1000 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp [coreTextBytes]
    decide

theorem coreTextBytes_even (cid : CoreId) : coreTextBytes cid % 2 = 0 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp [coreTextBytes]
    decide

private theorem imgOfCore_textBytes (cid : CoreId) :
    (imgOfCore cid).textBytes = coreTextBytes cid := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem coreHwLen_exact (cid : CoreId) :
    (imgOfCore cid).textHalfwords.length = coreHwLen cid := by
  have hcert : checkBioCryptoImage (imgOfCore cid) = true := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact x25519_4core_c0_cert
    | 1, _ => exact x25519_4core_c1_cert
    | 2, _ => exact x25519_4core_c2_cert
    | 3, _ => exact x25519_4core_c3_cert
  have hlen := (checkBioCryptoImage_sound (imgOfCore cid) hcert).2.2.1
  rw [imgOfCore_textBytes cid] at hlen
  unfold coreHwLen
  omega

/-- Small halfword chunks of core `cid` (`≤ 64` halfwords each, never flattens `.text`). -/
def coreHwChunks (cid : CoreId) : List (List (BitVec 16)) :=
  ((imgOfCore cid).textRegions.map regionToHwChunks).flatten

private theorem regionToHwChunks_flatten' (r : BioTextRegion) :
    (regionToHwChunks r).flatten = r.toHalfwords := by
  cases r with
  | exec _ => rfl
  | haltTrap _ => simp [regionToHwChunks, BioTextRegion.toHalfwords]
  | inlinePool _ => simp [regionToHwChunks, BioTextRegion.toHalfwords]

private theorem coreHwChunks_flatten (cid : CoreId) :
    (coreHwChunks cid).flatten = (imgOfCore cid).textHalfwords := by
  unfold coreHwChunks BioCryptoImage.textHalfwords regionsToHalfwords
  induction (imgOfCore cid).textRegions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_append, regionToHwChunks_flatten', ih]

private theorem chunksGetHw_eq_flatten' :
    ∀ (cs : List (List (BitVec 16))) (idx : Nat) (h : idx < cs.flatten.length),
      chunksGetHw cs idx = cs.flatten[idx]'h
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: rest, idx, h => by
    simp only [chunksGetHw, List.flatten_cons]
    by_cases hlt : idx < c.length
    · simp only [hlt, ↓reduceIte, List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte]
      have hge : c.length ≤ idx := Nat.le_of_not_lt hlt
      have hrest : idx - c.length < rest.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at h
        omega
      rw [chunksGetHw_eq_flatten' rest (idx - c.length) hrest, List.getElem_append_right hge]

/-- Fast O(chunks + chunk_len) halfword lookup for core `cid`. -/
def coreHwAt (cid : CoreId) (idx : Nat) : BitVec 16 :=
  chunksGetHw (coreHwChunks cid) idx

/-- Fast `bioDecode` at even byte PC `pc` in core `cid`. -/
def coreDecodeAt (cid : CoreId) (pc : Nat) : Option DecodedBioInstr :=
  let idx := pc / 2
  let lo := coreHwAt cid idx
  let hi := coreHwAt cid (idx + 1)
  bioDecode lo (hi ++ lo)

theorem coreHwAt_eq (cid : CoreId) (idx : Nat) (hi : idx < coreHwLen cid) :
    coreHwAt cid idx =
      (imgOfCore cid).textHalfwords[idx]'(by rw [coreHwLen_exact]; exact hi) := by
  unfold coreHwAt
  have hlen : (coreHwChunks cid).flatten.length = coreHwLen cid := by
    rw [coreHwChunks_flatten, coreHwLen_exact]
  have h1 := chunksGetHw_eq_flatten' (coreHwChunks cid) idx (by omega)
  rw [h1]
  have hf := coreHwChunks_flatten cid
  grind

/-- Core `cid`'s private 4 KiB local RAM holds every halfword of `imgOfCore cid`.
Implied by BOTH `TargetImemsLoaded .x25519_4bio` and `Core4ImemsLoaded`. -/
def coreImemLoaded (cid : CoreId) (im : Imem) : Prop :=
  ∀ (idx : Nat), idx < coreHwLen cid →
    (if idx % 2 = 1 then (im.readWord (BitVec.ofNat 10 (idx / 2))).extractLsb' 16 16
     else (im.readWord (BitVec.ofNat 10 (idx / 2))).extractLsb' 0 16) = coreHwAt cid idx

private theorem packHalfwords_getElem :
    ∀ (hws : List (BitVec 16)) (i : Nat) (hi : i < (packHalfwordsToWords32 hws).length),
      (packHalfwordsToWords32 hws)[i]'hi =
        (if h1 : 2 * i + 1 < hws.length then hws[2 * i + 1]'h1 else 0#16) ++
          hws[2 * i]'(by
            rw [packHalfwordsToWords32_length] at hi
            omega)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | [lo], 0, _ => rfl
  | [lo], i + 1, hi => by
    simp [packHalfwordsToWords32] at hi
  | lo :: hi :: rest, 0, _ => rfl
  | lo :: hi :: rest, i + 1, hlt => by
    simp only [packHalfwordsToWords32, List.getElem_cons_succ]
    have hlt' : i < (packHalfwordsToWords32 rest).length := by
      simp [packHalfwordsToWords32] at hlt
      omega
    have h2i : 2 * i < rest.length := by
      rw [packHalfwordsToWords32_length] at hlt'
      omega
    rw [packHalfwords_getElem rest i hlt']
    have hLo : (lo :: hi :: rest)[2 * (i + 1)]'(by simp; omega) = rest[2 * i]'h2i := by
      have h : (lo :: hi :: rest)[2 * i + 2]'(by simp; omega) = rest[2 * i]'h2i := rfl
      simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using h
    by_cases h1 : 2 * i + 1 < rest.length
    · have hHi : (hi :: rest)[2 * (i + 1)]'(by simp; omega) = rest[2 * i + 1]'h1 := by
        have h : (hi :: rest)[2 * i + 2]'(by simp; omega) = rest[2 * i + 1]'h1 := rfl
        simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using h
      have h1' : 2 * (i + 1) + 1 < (lo :: hi :: rest).length := by
        simp
        omega
      simp only [h1, h1', ↓reduceDIte, hHi, hLo]
    · have h1' : ¬(2 * (i + 1) + 1 < (lo :: hi :: rest).length) := by
        simp
        omega
      simp only [h1, h1', ↓reduceDIte, hLo]

theorem coreImemLoaded_of_imemMatchesImage (cid : CoreId) {im : Imem}
    (h : ImemMatchesImage im (imgOfCore cid)) : coreImemLoaded cid im := by
  have hro : (imgOfCore cid).rodataWords = [] := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  intro idx hi
  have hlenW : (imemWordsOfImage (imgOfCore cid)).length = coreImageWords cid := by
    simp only [imemWordsOfImage, hro, List.append_nil, packHalfwordsToWords32_length,
      coreHwLen_exact, coreImageWords]
  have hwLt : idx / 2 < (imemWordsOfImage (imgOfCore cid)).length := by
    rw [hlenW]
    unfold coreImageWords
    omega
  have hword := h (idx / 2) hwLt
  simp only [imemWordsOfImage, hro, List.append_nil] at hword
  rw [hword, packHalfwords_getElem, coreHwAt_eq cid idx hi]
  by_cases hodd : idx % 2 = 1
  · have h1 : 2 * (idx / 2) + 1 < (imgOfCore cid).textHalfwords.length := by
      rw [coreHwLen_exact]
      omega
    simp only [hodd, h1, ↓reduceIte, ↓reduceDIte]
    have hidx : 2 * (idx / 2) + 1 = idx := by omega
    simp only [hidx]
    grind
  · simp only [hodd, ↓reduceIte]
    have hidx : 2 * (idx / 2) = idx := by omega
    simp only [hidx]
    grind

theorem coreImemLoaded_of_targetImemsLoaded (cid : CoreId) {imems : Vec4 Imem}
    (h : TargetImemsLoaded .x25519_4bio imems) : coreImemLoaded cid (imems.get cid) := by
  have hImg : BioCryptoTarget.x25519_4bio.coreImage cid = some (imgOfCore cid) := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  exact coreImemLoaded_of_imemMatchesImage cid (h cid (imgOfCore cid) hImg)

theorem imemMatchesImage_of_agreeOutside (cid : CoreId) {im0 im1 : Imem}
    (h : ImemMatchesImage im0 (imgOfCore cid))
    (hag : imemAgreeOutside im0 im1 (coreStackWord cid) 1024) :
    ImemMatchesImage im1 (imgOfCore cid) := by
  have hro : (imgOfCore cid).rodataWords = [] := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hlenW : (imemWordsOfImage (imgOfCore cid)).length = coreImageWords cid := by
    simp only [imemWordsOfImage, hro, List.append_nil, packHalfwordsToWords32_length,
      coreHwLen_exact, coreImageWords]
  have hle := coreImageWords_le_stackWord cid
  intro i hi
  have hlt : (BitVec.ofNat 10 i).toNat < coreStackWord cid := by
    simp only [BitVec.toNat_ofNat]
    have hstk := coreStackWord_lt_1024 cid
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hag _ (.inl hlt)]
  exact h i hi

theorem coreImemLoaded_of_agreeOutside (cid : CoreId) {im0 im1 : Imem}
    (h : coreImemLoaded cid im0)
    (hag : imemAgreeOutside im0 im1 (coreStackWord cid) 1024) :
    coreImemLoaded cid im1 := by
  have hle := coreImageWords_le_stackWord cid
  intro idx hi
  have hstk := coreStackWord_lt_1024 cid
  have hlt : (BitVec.ofNat 10 (idx / 2)).toNat < coreStackWord cid := by
    simp only [BitVec.toNat_ofNat]
    unfold coreImageWords at hle
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hag _ (.inl hlt)]
  exact h idx hi

/-! ## 2. Local RAM Read/Write & Fast Fetch Lemmas (Parametric in `cid`) -/

/-- 32-bit word-aligned local RAM stack address for core `cid`. -/
def isCoreStackAddr (cid : CoreId) (a : BitVec 32) : Prop :=
  coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0

/-- 32-bit word-aligned local RAM address (`addr < 0x1000`, `addr % 4 = 0`). -/
def isLocalWordAddr (a : BitVec 32) : Prop :=
  a.toNat < 0x1000 ∧ a.toNat % 4 = 0

theorem isCoreStackAddr_wordIdx_ge {cid : CoreId} {a : BitVec 32} (h : isCoreStackAddr cid a) :
    coreStackWord cid ≤ (a.extractLsb' 2 10).toNat := by
  rcases h with ⟨h1, h2, _⟩
  simp only [coreStackWord, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem bioReadWord32_of_local (cid : CoreId) {sh : BioSharedState} {a : BitVec 32}
    (h : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]

theorem bioWriteWord32_of_local (cid : CoreId) (sh : BioSharedState) {a : BitVec 32}
    (h : a.toNat < 0x1000) (v : BitVec 32) :
    bioWriteWord32 cid sh a v =
      { sh with
        imems := sh.imems.set cid ((sh.imems.get cid).writeWord (a.extractLsb' 2 10) v) } := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]
  simp only [WordMem.writeMasked, show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, mergeWordMask_all]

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
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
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
  by_cases hm : (pc / 2) % 2 = 1
  · simpa [hm] using hhw
  · simpa [hm] using hhw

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
    rfl
  · unfold coreDecodeAt bioDecode
    simp [beq_false_of_ne hcomp]

/-! ## 3. Single-Core IO-Traced Execution (`BioIoOp`, `CoreIoExec`, `CoreEndState`) -/

/-- Single-step observable I/O action of one BIO core under `BioIsa.stepCore`. -/
inductive BioIoOp where
  | pure
  | readClk
  | fifoPush (fid : FifoId) (val : BitVec 32)
  | fifoPushAny (fid : FifoId)
  | fifoPop (fid : FifoId) (val : BitVec 32)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Exact one-step `BioIsa.stepCore` behavior matching `op : BioIoOp`. -/
def IoStepMatches (cid : CoreId) (op : BioIoOp) (c : BioCoreState) (sh : BioSharedState)
    (M : BioCoreState → Imem → Prop) : Prop :=
  match op with
  | .pure =>
    ∀ env : BioCoreEnv, ∃ c' im',
      stepCore cid c sh env = (c', { sh with imems := sh.imems.set cid im' }, .stepped) ∧
      imemAgreeOutside (sh.imems.get cid) im' (coreStackWord cid) 1024 ∧
      M c' im'
  | .readClk =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', sh, .stepped) ∧ M c' (sh.imems.get cid)
  | .fifoPush fid val =>
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped) ∧
        M c' (sh.imems.get cid))
  | .fifoPushAny fid =>
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      ∀ env : BioCoreEnv, ∃ c' val,
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped) ∧
        M c' (sh.imems.get cid))
  | .fifoPop fid val =>
    ((sh.fifos.get fid).readable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ rest, (sh.fifos.get fid).entries = val :: rest →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) ∧
        M c' (sh.imems.get cid))
  | .evSet mask =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', { sh with eventBits := sh.eventBits ||| mask }, .stepped) ∧
      M c' (sh.imems.get cid)
  | .evClr mask =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', { sh with eventBits := sh.eventBits &&& ~~~mask }, .stepped) ∧
      M c' (sh.imems.get cid)
  | .evWait mask =>
    ((mask &&& sh.aggregatedEvents) = 0#32 →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env = (c', sh, .stepped) ∧ M c' (sh.imems.get cid))
  | .halt =>
    ∀ env : BioCoreEnv,
      stepCore cid c sh env = ({ c with trapped := true }, sh, .trapped) ∧
      M { c with trapped := true } (sh.imems.get cid)

/-- **Inductive Single-Core IO-Traced Execution (`CoreIoExec`):**
Core `cid` executes the exact sequence `tr : List (BitVec 32 × BioIoOp)` from any state
satisfying `P` to a state satisfying `Q`, with exact PCs, `NoQuantumAccess`, `NoGpioAccess`,
and exact `IoStepMatches` at every single step. Zero Kraken types. -/
inductive CoreIoExec (cid : CoreId) :
    List (BitVec 32 × BioIoOp) →
    (BioCoreState → Imem → Prop) →
    (BioCoreState → Imem → Prop) → Prop where
  | nil {P Q : BioCoreState → Imem → Prop} :
      (∀ c im, P c im → Q c im) →
      CoreIoExec cid [] P Q
  | step {pc : BitVec 32} {op : BioIoOp} {rest : List (BitVec 32 × BioIoOp)}
      {P M Q : BioCoreState → Imem → Prop} :
      (∀ c im sh, P c im → sh.imems.get cid = im →
        c.pc = pc ∧ c.trapped = false ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid op c sh M) →
      CoreIoExec cid rest M Q →
      CoreIoExec cid ((pc, op) :: rest) P Q

theorem CoreIoExec.trans {cid : CoreId} {tr1 tr2 : List (BitVec 32 × BioIoOp)}
    {P M Q : BioCoreState → Imem → Prop}
    (h1 : CoreIoExec cid tr1 P M) (h2 : CoreIoExec cid tr2 M Q) :
    CoreIoExec cid (tr1 ++ tr2) P Q := by
  induction h1 with
  | nil hPQ =>
    cases h2 with
    | nil hMQ => exact .nil fun c im hp => hMQ c im (hPQ c im hp)
    | step hs hrest => exact .step (fun c im sh hp him => hs c im sh (hPQ c im hp) him) hrest
  | step hs _ ih => exact .step hs (ih h2)

theorem CoreIoExec.conseq {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P P' Q Q' : BioCoreState → Imem → Prop}
    (hP : ∀ c im, P' c im → P c im)
    (h : CoreIoExec cid tr P Q)
    (hQ : ∀ c im, Q c im → Q' c im) :
    CoreIoExec cid tr P' Q' := by
  simpa using (CoreIoExec.nil hP).trans (h.trans (CoreIoExec.nil hQ))

theorem CoreIoExec.single {cid : CoreId} {pc : BitVec 32} {op : BioIoOp}
    {P Q : BioCoreState → Imem → Prop}
    (hs : ∀ c im sh, P c im → sh.imems.get cid = im →
      c.pc = pc ∧ c.trapped = false ∧
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
      IoStepMatches cid op c sh Q) :
    CoreIoExec cid [(pc, op)] P Q :=
  .step hs (.nil fun _ _ h => h)

/-- Terminal state predicate for core `cid`:
- Core `0`: halted (`c.trapped = true`),
- Cores `1, 2, 3`: parked in self-loop (`j .Lc{1,2,3}_done`, pure no-op `.stepped`). -/
def CoreEndState (cid : CoreId) (c : BioCoreState) (im : Imem) : Prop :=
  if cid = 0 then c.trapped = true
  else c.trapped = false ∧
    ∀ sh, sh.imems.get cid = im →
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .stepped)

/-- Extract the per-index invariant sequence `P_k` (`k ≤ tr.length`) from `CoreIoExec`. -/
theorem coreIoExec_to_indexed {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop} (h : CoreIoExec cid tr P Q) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      (∀ c im, P c im → InvAt 0 c im) ∧
      (∀ c im, InvAt tr.length c im → Q c im) ∧
      (∀ (k : Nat) (hk : k < tr.length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = (tr[k]'hk).1 ∧ c.trapped = false ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid (tr[k]'hk).2 c sh (InvAt (k + 1))) := by
  induction h with
  | @nil P0 Q0 hPQ =>
    exact ⟨fun _ => Q0, hPQ, fun _ _ hq => hq, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | @step pc op rest P0 M0 Q0 hs _ ih =>
    obtain ⟨InvRest, hM, hQ, hStep⟩ := ih
    refine ⟨fun k => match k with | 0 => P0 | k + 1 => InvRest k,
      fun _ _ hp => hp, hQ, fun k hk c im sh hi him => ?_⟩
    cases k with
    | zero =>
      obtain ⟨hpc, hnt, hnq, hng, hm⟩ := hs c im sh hi him
      refine ⟨hpc, hnt, hnq, hng, ?_⟩
      cases op with
      | pure =>
        intro env
        obtain ⟨c', im', hst, hag, hm'⟩ := hm env
        exact ⟨c', im', hst, hag, hM c' im' hm'⟩
      | readClk =>
        intro env
        obtain ⟨c', hst, hm'⟩ := hm env
        exact ⟨c', hst, hM c' _ hm'⟩
      | fifoPush fid val =>
        exact ⟨hm.1, fun hw env =>
          let ⟨c', hst, hm'⟩ := hm.2 hw env
          ⟨c', hst, hM c' _ hm'⟩⟩
      | fifoPushAny fid =>
        exact ⟨hm.1, fun hw env =>
          let ⟨c', val, hst, hm'⟩ := hm.2 hw env
          ⟨c', val, hst, hM c' _ hm'⟩⟩
      | fifoPop fid val =>
        exact ⟨hm.1, fun rest' he env =>
          let ⟨c', hst, hm'⟩ := hm.2 rest' he env
          ⟨c', hst, hM c' _ hm'⟩⟩
      | evSet mask =>
        intro env
        obtain ⟨c', hst, hm'⟩ := hm env
        exact ⟨c', hst, hM c' _ hm'⟩
      | evClr mask =>
        intro env
        obtain ⟨c', hst, hm'⟩ := hm env
        exact ⟨c', hst, hM c' _ hm'⟩
      | evWait mask =>
        exact ⟨hm.1, fun hnz env =>
          let ⟨c', hst, hm'⟩ := hm.2 hnz env
          ⟨c', hst, hM c' _ hm'⟩⟩
      | halt =>
        intro env
        obtain ⟨hst, hm'⟩ := hm env
        exact ⟨hst, hM _ _ hm'⟩
    | succ j =>
      exact hStep j (Nat.lt_of_succ_lt_succ hk) c im sh hi him

/-- Strengthen `coreIoExec_to_indexed` with `ImemMatchesImage im (imgOfCore cid)` at EVERY
intermediate step `k ≤ tr.length` (preserved automatically by `imemAgreeOutside` on `.pure`
steps and unchanged `imems` on all other `BioIoOp` steps!). -/
theorem coreIoExec_to_indexed_imem {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop} (h : CoreIoExec cid tr P Q) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      (∀ c im, P c im → ImemMatchesImage im (imgOfCore cid) → InvAt 0 c im) ∧
      (∀ k c im, k ≤ tr.length → InvAt k c im → ImemMatchesImage im (imgOfCore cid)) ∧
      (∀ c im, InvAt tr.length c im → Q c im) ∧
      (∀ (k : Nat) (hk : k < tr.length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = (tr[k]'hk).1 ∧ c.trapped = false ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid (tr[k]'hk).2 c sh (InvAt (k + 1))) := by
  obtain ⟨Inv0, hInit, hEnd, hStep⟩ := coreIoExec_to_indexed h
  refine ⟨fun k c im => Inv0 k c im ∧ ImemMatchesImage im (imgOfCore cid),
    fun c im hp him => ⟨hInit c im hp, him⟩,
    fun _ _ _ _ h => h.2,
    fun c im h => hEnd c im h.1,
    fun k hk c im sh ⟨h0, himM⟩ him => ?_⟩
  obtain ⟨hpc, hnt, hnq, hng, hio⟩ := hStep k hk c im sh h0 him
  refine ⟨hpc, hnt, hnq, hng, ?_⟩
  cases hop : (tr[k]'hk).2 with
  | pure =>
    rw [hop] at hio
    intro env
    obtain ⟨c', im', hst, hag, hm'⟩ := hio env
    exact ⟨c', im', hst, hag, hm', imemMatchesImage_of_agreeOutside cid (him ▸ himM) hag⟩
  | readClk =>
    rw [hop] at hio
    intro env
    obtain ⟨c', hst, hm'⟩ := hio env
    exact ⟨c', hst, hm', him ▸ himM⟩
  | fifoPush fid val =>
    rw [hop] at hio
    exact ⟨hio.1, fun hw env =>
      let ⟨c', hst, hm'⟩ := hio.2 hw env
      ⟨c', hst, hm', him ▸ himM⟩⟩
  | fifoPushAny fid =>
    rw [hop] at hio
    exact ⟨hio.1, fun hw env =>
      let ⟨c', val, hst, hm'⟩ := hio.2 hw env
      ⟨c', val, hst, hm', him ▸ himM⟩⟩
  | fifoPop fid val =>
    rw [hop] at hio
    exact ⟨hio.1, fun rest' he env =>
      let ⟨c', hst, hm'⟩ := hio.2 rest' he env
      ⟨c', hst, hm', him ▸ himM⟩⟩
  | evSet mask =>
    rw [hop] at hio
    intro env
    obtain ⟨c', hst, hm'⟩ := hio env
    exact ⟨c', hst, hm', him ▸ himM⟩
  | evClr mask =>
    rw [hop] at hio
    intro env
    obtain ⟨c', hst, hm'⟩ := hio env
    exact ⟨c', hst, hm', him ▸ himM⟩
  | evWait mask =>
    rw [hop] at hio
    exact ⟨hio.1, fun hnz env =>
      let ⟨c', hst, hm'⟩ := hio.2 hnz env
      ⟨c', hst, hm', him ▸ himM⟩⟩
  | halt =>
    rw [hop] at hio
    intro env
    obtain ⟨hst, hm'⟩ := hio env
    exact ⟨hst, hm', him ▸ himM⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
