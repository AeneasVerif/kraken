/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsVerify
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Shared Types, Binary Accessors, & Per-Core `CoreIoExec` (`P256.Verify4Bio.Common`)

Foundation for the 4-BIO NIST P-256 ECDSA Mega Verifier (`p256_verify_mega_c{0..3}`):
1. Static `BLEP-001` + SRAM fit certificates across all 4 patched binaries.
2. Chunked `O(1)` halfword/rodata accessors (`megaImg`, `megaHwAt`, `MegaImemLoaded`).
3. Per-core `BioIoOp` / `IoStepMatches` / `CoreIoExec` supporting direct FIFO-to-IMEM
   (`sw x16, off(sp)`) and IMEM-to-FIFO (`lw x16, off(a1)`) instructions, plus all-4-core
   trapped termination.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (regionToHwChunks chunksGetHw readWords readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   bv32_even_and_not1 mergeWordMask_all)

@[expose] public section

abbrev W32 := BitVec 32
macro "w32" : term => `(BitVec.ofNat 32)
abbrev L32 := List W32
abbrev CSt := BioCoreState
abbrev SSt := BioSharedState

/-! ## 1. All-4-Core Static `BLEP-001` & SRAM Certificates -/

/-- The 4 linked `p256_verify_4bio_mega` firmware images indexed by `CoreId`. -/
def megaImg (cid : CoreId) : BioCryptoImage :=
  match cid.val with
  | 0 => p256_verify_mega_c0
  | 1 => p256_verify_mega_c1
  | 2 => p256_verify_mega_c2
  | _ => p256_verify_mega_c3

/-- Exact `.text` byte length of each core's binary. -/
def megaTextBytes (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 3456
  | 1 => 2070
  | 2 => 2360
  | _ => 2666

def megaHwLen (cid : CoreId) : Nat := megaTextBytes cid / 2

def megaRodataWord (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 864
  | 1 => 518
  | 2 => 590
  | _ => 667

def megaRodataBase (cid : CoreId) : Nat := 4 * megaRodataWord cid

/-- Exact `.rodata` 32-bit word length of each core's binary. -/
def megaRodataLen (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 30
  | 1 => 171
  | 2 => 146
  | _ => 30

/-- Exact total image byte size (`text + pad + rodata`, 4-byte aligned). -/
def megaImageBytes (cid : CoreId) : Nat := 4 * (megaRodataWord cid + megaRodataLen cid)

/-- Exact peak stack byte bound for each core (`imageBytes + peakStack ≤ 4096`). -/
def megaPeakStack (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 384
  | 1 => 640
  | 2 => 416
  | _ => 384

/-- Exact `.hword 0x0000` halt trap PC of each core. -/
def megaHaltPc (cid : CoreId) : W32 :=
  match cid.val with
  | 0 => 0x0d7e#32
  | 1 => 0x07a0#32
  | 2 => 0x0936#32
  | _ => 0x0a68#32

/-- First stack word index (`megaImageBytes cid / 4`), strictly above `.text`/`.rodata`. -/
def megaStackWord (cid : CoreId) : Nat := megaRodataWord cid + megaRodataLen cid

theorem megaImg_cert (cid : CoreId) : checkP256CryptoImage (megaImg cid) = true := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact p256_verify_mega_c0_cert
  | 1, _ => exact p256_verify_mega_c1_cert
  | 2, _ => exact p256_verify_mega_c2_cert
  | 3, _ => exact p256_verify_mega_c3_cert

theorem megaImg_blep001_free (cid : CoreId) :
    checkBioHalfwords (megaImg cid).execHalfwords = true ∧
    checkBlep001RawHalfwords (megaImg cid).execHalfwords = true :=
  let hs := checkP256CryptoImage_sound (megaImg cid) (megaImg_cert cid)
  ⟨hs.1, hs.2.1⟩

theorem megaImg_sram_fit (cid : CoreId) :
    (megaImg cid).imageBytes + (megaImg cid).peakStackBytes ≤ 4096 ∧
    (megaImg cid).imageBytes = megaImageBytes cid ∧
    (megaImg cid).peakStackBytes = megaPeakStack cid ∧
    (megaImg cid).textBytes = megaTextBytes cid ∧
    (megaImg cid).rodataBase = megaRodataBase cid := by
  have hfit := (checkP256CryptoImage_sound (megaImg cid) (megaImg_cert cid)).2.2.2.2.2.1
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    exact ⟨hfit, rfl, rfl, rfl, rfl⟩

theorem megaTextBytes_lt_0x1000 (cid : CoreId) : megaTextBytes cid < 0x1000 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp [megaTextBytes]; decide

theorem megaTextBytes_even (cid : CoreId) : megaTextBytes cid % 2 = 0 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp [megaTextBytes]; decide

theorem megaImageBytes_le_4096 (cid : CoreId) : megaImageBytes cid ≤ 4096 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp [megaImageBytes, megaRodataWord, megaRodataLen, megaHwLen, megaTextBytes]; decide

theorem megaStackWord_le_1024 (cid : CoreId) : megaStackWord cid ≤ 1024 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp [megaStackWord, megaRodataWord, megaRodataLen, megaHwLen, megaTextBytes]; decide

/-! ## 2. Chunked `O(1)` Image Accessors & IMEM Loaded Predicate -/

def megaHwChunks (cid : CoreId) : List (List (BitVec 16)) :=
  ((megaImg cid).textRegions.map regionToHwChunks).flatten

def megaHwAt (cid : CoreId) (idx : Nat) : BitVec 16 :=
  chunksGetHw (megaHwChunks cid) idx

def megaDecodeAt (cid : CoreId) (pc : Nat) : Option DecodedBioInstr :=
  let hw0 := megaHwAt cid (pc / 2)
  let hw1 := megaHwAt cid (pc / 2 + 1)
  bioDecode hw0 (hw1 ++ hw0)

/-- Core `cid`'s private 4 KiB IMEM contains the exact linked `.text` halfwords and `.rodata`
words of `megaImg cid`. -/
def MegaImemLoaded (cid : CoreId) (im : Imem) : Prop :=
  (∀ k : Nat, k < megaHwLen cid →
    let w := im.readWord (BitVec.ofNat 10 (k / 2))
    (if k % 2 = 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16) = megaHwAt cid k) ∧
  (∀ i : Nat, i < megaRodataLen cid →
    im.readWord (BitVec.ofNat 10 (megaRodataWord cid + i)) =
      (megaImg cid).rodataWords.getD i 0#32)

/-- All 4 cores have their exact patched binaries loaded in private IMEMs. -/
def MegaImemsLoaded (imems : Vec4 Imem) : Prop :=
  ∀ cid : CoreId, MegaImemLoaded cid (imems.get cid)

/-- Local 4-byte-aligned address inside core `cid`'s 4 KiB private SRAM. -/
def isLocalWordAddr (a : W32) : Prop :=
  a.toNat < 0x1000 ∧ a.toNat % 4 = 0

/-- Local 2-byte-aligned address inside core `cid`'s 4 KiB private SRAM. -/
def isLocalHalfAddr (a : W32) : Prop :=
  a.toNat < 0x1000 ∧ a.toNat % 2 = 0

/-- Local 4-byte-aligned stack address strictly above core `cid`'s `.text`/`.rodata` image. -/
def isMegaStackWordAddr (cid : CoreId) (a : W32) : Prop :=
  megaImageBytes cid ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0

/-- Local 2-byte-aligned stack address strictly above core `cid`'s `.text`/`.rodata` image. -/
def isMegaStackHalfAddr (cid : CoreId) (a : W32) : Prop :=
  megaImageBytes cid ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 2 = 0

theorem isMegaStackWordAddr_local {cid : CoreId} {a : W32}
    (h : isMegaStackWordAddr cid a) : isLocalWordAddr a :=
  ⟨h.2.1, h.2.2⟩

theorem isMegaStackHalfAddr_local {cid : CoreId} {a : W32}
    (h : isMegaStackHalfAddr cid a) : isLocalHalfAddr a :=
  ⟨h.2.1, h.2.2⟩

theorem isMegaStackWordAddr_wordIdx_ge {cid : CoreId} {a : W32}
    (h : isMegaStackWordAddr cid a) : megaStackWord cid ≤ (a.extractLsb' 2 10).toNat := by
  rcases h with ⟨h1, h2, _⟩
  simp only [megaImageBytes, megaStackWord] at h1 ⊢
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem isMegaStackHalfAddr_wordIdx_ge {cid : CoreId} {a : W32}
    (h : isMegaStackHalfAddr cid a) : megaStackWord cid ≤ (a.extractLsb' 2 10).toNat := by
  rcases h with ⟨h1, h2, _⟩
  simp only [megaImageBytes, megaStackWord] at h1 ⊢
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem megaImemLoaded_of_agreeOutside (cid : CoreId) {im1 im2 : Imem}
    (hld : MegaImemLoaded cid im1)
    (hag : imemAgreeOutside im1 im2 (megaStackWord cid) 1024) :
    MegaImemLoaded cid im2 := by
  refine ⟨fun k hk => ?_, fun i hi => ?_⟩
  · have hlt : k / 2 < megaStackWord cid := by
      have h1 : megaHwLen cid ≤ 2 * megaRodataWord cid := by
        rcases cid with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          dsimp [megaHwLen, megaTextBytes, megaRodataWord]; decide
      unfold megaStackWord
      omega
    have hidx : (BitVec.ofNat 10 (k / 2)).toNat < megaStackWord cid := by
      have hs := megaStackWord_le_1024 cid
      simp only [BitVec.toNat_ofNat]
      omega
    rw [hag (BitVec.ofNat 10 (k / 2)) (Or.inl hidx)]
    exact hld.1 k hk
  · have hlt : megaRodataWord cid + i < megaStackWord cid := by
      unfold megaStackWord
      omega
    have hidx : (BitVec.ofNat 10 (megaRodataWord cid + i)).toNat < megaStackWord cid := by
      have hs := megaStackWord_le_1024 cid
      simp only [BitVec.toNat_ofNat]
      omega
    rw [hag (BitVec.ofNat 10 (megaRodataWord cid + i)) (Or.inl hidx)]
    exact hld.2 i hi

theorem bioReadWord32_of_local (cid : CoreId) {sh : SSt} {a : W32}
    (h : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]

theorem bioWriteWord32_of_local (cid : CoreId) (sh : SSt) {a : W32}
    (h : a.toNat < 0x1000) (v : W32) :
    bioWriteWord32 cid sh a v =
      { sh with
        imems := sh.imems.set cid ((sh.imems.get cid).writeWord (a.extractLsb' 2 10) v) } := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]
  simp only [WordMem.writeMasked, show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, mergeWordMask_all]

theorem bioFetchHalf_mega (cid : CoreId) {sh : SSt}
    (hload : MegaImemLoaded cid (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < megaTextBytes cid) :
    bioFetchHalf cid sh (w32 pc &&& ~~~1#32) = megaHwAt cid (pc / 2) := by
  have htb := megaTextBytes_lt_0x1000 cid
  have htbe := megaTextBytes_even cid
  have hmask := bv32_even_and_not1 heven (by omega)
  have hlt1000 : (w32 pc).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]
    omega
  have hidx : (w32 pc).extractLsb' 2 10 = BitVec.ofNat 10 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hb1 : (w32 pc).getLsbD 1 = decide ((pc / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    by_cases hm : (pc / 2) % 2 = 1 <;> simp [hm]
  rw [hmask]
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_local cid hlt1000, hidx, hb1]
  have hhw := hload.1 (pc / 2) (by unfold megaHwLen; omega)
  rw [show (pc / 2) / 2 = pc / 4 by omega] at hhw
  by_cases hm : (pc / 2) % 2 = 1 <;> simpa [hm] using hhw

theorem bioFetchWord32_mega (cid : CoreId) {sh : SSt}
    (hload : MegaImemLoaded cid (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc + 2 < megaTextBytes cid) :
    bioFetchWord32 cid sh (w32 pc &&& ~~~1#32) =
      megaHwAt cid (pc / 2 + 1) ++ megaHwAt cid (pc / 2) := by
  have htb := megaTextBytes_lt_0x1000 cid
  have hmask := bv32_even_and_not1 heven (by omega)
  have hadd2 : w32 pc + 2#32 = w32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hmask2 := bv32_even_and_not1 (pc := pc + 2) (by omega) (by omega)
  have h1 := bioFetchHalf_mega cid hload heven (by omega)
  have h2 := bioFetchHalf_mega cid hload (pc := pc + 2) (by omega) hlt
  rw [hmask] at h1 ⊢
  rw [hmask2] at h2
  rw [show (pc + 2) / 2 = pc / 2 + 1 by omega] at h2
  unfold bioFetchWord32
  rw [hadd2]
  exact (congrArg (· ++ _) h2).trans (congrArg (_ ++ ·) h1)

theorem bioDecode_mega (cid : CoreId) {sh : SSt}
    (hload : MegaImemLoaded cid (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < megaTextBytes cid)
    (h16 : pc + 2 < megaTextBytes cid ∨ (megaHwAt cid (pc / 2)).extractLsb' 0 2 ≠ 3#2) :
    bioDecode (bioFetchHalf cid sh (w32 pc &&& ~~~1#32))
              (bioFetchWord32 cid sh (w32 pc &&& ~~~1#32)) =
      megaDecodeAt cid pc := by
  rw [bioFetchHalf_mega cid hload heven hlt]
  rcases h16 with hlt2 | hcomp
  · rw [bioFetchWord32_mega cid hload heven hlt2]
    rfl
  · unfold megaDecodeAt bioDecode
    simp [beq_false_of_ne hcomp]

/-! ## 3. Single-Core IO-Traced Execution (`BioIoOp`, `IoStepMatches`, `CoreIoExec`) -/

inductive BioIoOp where
  | pure
  | readClk
  | fifoPush (fid : FifoId) (val : W32)
  | fifoPushAny (fid : FifoId)
  | fifoPop (fid : FifoId) (val : W32)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : W32)
  | halt
  deriving DecidableEq, Repr

def BioIoOp.isComm : BioIoOp → Bool
  | .pure | .readClk => false
  | _ => true

abbrev IoTr := List (W32 × BioIoOp)

/-- Projection of an `IoTr` onto its communication and halt operations. -/
def commProj : IoTr → List BioIoOp
  | [] => []
  | (_, op) :: rest => if op.isComm then op :: commProj rest else commProj rest

theorem commProj_append (a b : IoTr) : commProj (a ++ b) = commProj a ++ commProj b := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    cases h : hd.2.isComm <;> simp [commProj, h, ih]

/-- A core that latched a pending FIFO writeback (e.g., `lw x16, off(a1)` when FIFO `fid`
was full): stays unchanged while `fid` is full, and commits `val` to `fid` when writable. -/
def FifoPushLatched (cid : CoreId) (fid : FifoId) (val : W32)
    (c : CSt) (im : Imem) (M : CSt → Imem → Prop) : Prop :=
  c.trapped = false ∧
  (∀ sh, sh.imems.get cid = im →
    NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped) ∧
        M c' im))

/-- Step-level relation between `BioIsa.stepCore` and an abstract `BioIoOp`.
Notice `fifoPop` permits private IMEM updates (`sw x16, off(sp)`) and `fifoPush` permits
`pendingWb`-latched retry (`lw x16, off(a1)` when the target FIFO is full). -/
def IoStepMatches (cid : CoreId) (op : BioIoOp) (c : CSt) (sh : SSt)
    (M : CSt → Imem → Prop) : Prop :=
  match op with
  | .pure =>
    ∀ env : BioCoreEnv, ∃ c' im',
      stepCore cid c sh env = (c', { sh with imems := sh.imems.set cid im' }, .stepped) ∧
      M c' im'
  | .readClk =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', sh, .stepped) ∧ M c' (sh.imems.get cid)
  | .fifoPush fid val =>
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv,
        stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid)) ∨
        ∃ cwb, stepCore cid c sh env = (cwb, sh, .blockedWriteback (.fifoFull fid)) ∧
          cwb.pc = c.pc ∧ FifoPushLatched cid fid val cwb (sh.imems.get cid) M) ∧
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
      ∀ env : BioCoreEnv, ∃ c' im',
        stepCore cid c sh env =
          (c', { sh with
            imems := sh.imems.set cid im',
            fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) ∧
        M c' im')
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

inductive CoreIoExec (cid : CoreId) :
    IoTr → (CSt → Imem → Prop) → (CSt → Imem → Prop) → Prop where
  | nil {P Q : CSt → Imem → Prop} :
      (∀ c im, P c im → Q c im) →
      CoreIoExec cid [] P Q
  | step {pc : W32} {op : BioIoOp} {rest : IoTr} {P M Q : CSt → Imem → Prop} :
      (∀ c im sh, P c im → sh.imems.get cid = im →
        c.pc = pc ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
        c.pc.toNat < megaTextBytes cid ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid op c sh M) →
      CoreIoExec cid rest M Q →
      CoreIoExec cid ((pc, op) :: rest) P Q

theorem CoreIoExec.trans {cid : CoreId} {tr1 tr2 : IoTr} {P M Q : CSt → Imem → Prop}
    (h1 : CoreIoExec cid tr1 P M) (h2 : CoreIoExec cid tr2 M Q) :
    CoreIoExec cid (tr1 ++ tr2) P Q := by
  induction h1 with
  | nil hPQ =>
    cases h2 with
    | nil hMQ => exact .nil fun c im hp => hMQ c im (hPQ c im hp)
    | step hs hrest => exact .step (fun c im sh hp him => hs c im sh (hPQ c im hp) him) hrest
  | step hs _ ih => exact .step hs (ih h2)

theorem CoreIoExec.conseq {cid : CoreId} {tr : IoTr} {P P' Q Q' : CSt → Imem → Prop}
    (hP : ∀ c im, P' c im → P c im)
    (h : CoreIoExec cid tr P Q)
    (hQ : ∀ c im, Q c im → Q' c im) :
    CoreIoExec cid tr P' Q' := by
  simpa using (CoreIoExec.nil hP).trans (h.trans (CoreIoExec.nil hQ))

theorem CoreIoExec.single {cid : CoreId} {pc : W32} {op : BioIoOp} {P Q : CSt → Imem → Prop}
    (hs : ∀ c im sh, P c im → sh.imems.get cid = im →
      c.pc = pc ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
      c.pc.toNat < megaTextBytes cid ∧
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
      IoStepMatches cid op c sh Q) :
    CoreIoExec cid [(pc, op)] P Q :=
  .step hs (.nil fun _ _ h => h)

theorem coreIoExec_to_indexed {cid : CoreId} {tr : IoTr}
    {P Q : CSt → Imem → Prop} (h : CoreIoExec cid tr P Q) :
    ∃ InvAt : Nat → CSt → Imem → Prop,
      (∀ c im, P c im → InvAt 0 c im) ∧
      (∀ c im, InvAt tr.length c im → Q c im) ∧
      (∀ (k : Nat) (hk : k < tr.length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = (tr[k]'hk).1 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
        c.pc.toNat < megaTextBytes cid ∧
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
      obtain ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, hm⟩ := hs c im sh hi him
      refine ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, ?_⟩
      cases op with
      | pure =>
        intro env
        obtain ⟨c', im', hst, hm'⟩ := hm env
        exact ⟨c', im', hst, hM c' im' hm'⟩
      | readClk =>
        intro env
        obtain ⟨c', hst, hm'⟩ := hm env
        exact ⟨c', hst, hM c' _ hm'⟩
      | fifoPush fid val =>
        refine ⟨fun hnw env => ?_, fun hw env =>
          let ⟨c', hst, hm'⟩ := hm.2 hw env
          ⟨c', hst, hM c' _ hm'⟩⟩
        rcases hm.1 hnw env with hb | ⟨cwb, hwb, hpcwb, htrwb, hlat⟩
        · exact Or.inl hb
        · refine Or.inr ⟨cwb, hwb, hpcwb, htrwb, fun sh1 him1 => ?_⟩
          obtain ⟨hnq1, hng1, hbl1, hst1⟩ := hlat sh1 him1
          exact ⟨hnq1, hng1, hbl1, fun hw1 env1 =>
            let ⟨c'', hstep1, hm1⟩ := hst1 hw1 env1
            ⟨c'', hstep1, hM c'' _ hm1⟩⟩
      | fifoPushAny fid =>
        exact ⟨hm.1, fun hw env =>
          let ⟨c', val, hst, hm'⟩ := hm.2 hw env
          ⟨c', val, hst, hM c' _ hm'⟩⟩
      | fifoPop fid val =>
        exact ⟨hm.1, fun rest' he env =>
          let ⟨c', im', hst, hm'⟩ := hm.2 rest' he env
          ⟨c', im', hst, hM c' im' hm'⟩⟩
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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
