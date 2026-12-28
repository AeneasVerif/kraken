/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 4-Core P-256 ECDSA BIO Image, Alignment, Separation & Clean IO Helpers (`Ecdsa4Bio.BioIoAux`)

Thin, 100%-`BioKrakenKit v2` + `BioIsa.Clean` helper layer for `p256_ecdsa_4bio_zero_overlay`
(`p256_4core_c{0,1,2,3}`):
1. Core-indexed image table (`ecdsa4Img`, `ecdsa4ImemWords`, `ecdsa4Bytes`, `Ecdsa4ImemsOk`) and
   generic `bioCodeMatchesImage` / local-SRAM fetch lemmas for all 4 cores.
2. `--strict-std3`-clean 32-bit / 16-bit alignment lemmas (avoiding `ToExpr` splitters).
3. Pure `Kraken.SeparationMem` word-array predicates (`WordsAt`, `Words8At`) bridging
   `UInt32.At` cells directly to `Eq ((words32ToBytes ws).At base)` and `SeqCore.readBioWords`.
4. Clean `BioIsa.Clean` (`stepCore_eq_clean_of_wellFormed`) 1-step `CoreIoExec` rules for the
   compressed `c.mv` (`ADD rd x0 rs`), FIFO-ALU (`ADD rd rs1 fifo`), direct FIFO load (`LW fifo`),
   and direct FIFO store (`SW fifo`) idioms used in `p256_4core_c{0..3}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Core-Indexed Image Data & Generic `bioCodeMatchesImage` -/

/-- The 4 finalized zero-overlay `p256_ecdsa_4bio_zero_overlay` firmware images. -/
def ecdsa4Img : CoreId → BioCryptoImage
  | ⟨0, _⟩ => p256_4core_c0
  | ⟨1, _⟩ => p256_4core_c1
  | ⟨2, _⟩ => p256_4core_c2
  | ⟨3, _⟩ => p256_4core_c3

/-- Exact 32-bit IMEM word array of core `cid`'s firmware image (`.text` + pad + `.rodata`). -/
def ecdsa4ImemWords (cid : CoreId) : List (BitVec 32) :=
  imemWordsOfImage (ecdsa4Img cid)

/-- Exact full byte image (`[0, imageBytes)`) of core `cid`. -/
def ecdsa4Bytes (cid : CoreId) : ByteArray :=
  ByteArray.mk (words32ToBytes (ecdsa4ImemWords cid)).toArray

/-- Exact byte slice `[startOff, startOff + len)` of `bs`. -/
def sliceBytes (bs : ByteArray) (startOff len : Nat) : ByteArray :=
  bs.extract startOff (startOff + len)

/-- All 4 BIO cores have their exact checked-in `p256_4core_c{0..3}` images loaded in IMEM. -/
def Ecdsa4ImemsOk (imems : Vec4 Imem) : Prop :=
  ∀ cid : CoreId, ImemMatchesImage (imems.get cid) (ecdsa4Img cid)

theorem ecdsa4Img_cert (cid : CoreId) : checkP256CryptoImage (ecdsa4Img cid) = true := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact p256_4core_c0_cert
  | 1, _ => exact p256_4core_c1_cert
  | 2, _ => exact p256_4core_c2_cert
  | 3, _ => exact p256_4core_c3_cert

theorem ecdsa4ImemWords_length (cid : CoreId) :
    (ecdsa4ImemWords cid).length =
      match cid.val with | 0 => 947 | 1 => 943 | 2 => 940 | _ => 940 := by
  have hlen : ∀ (img : BioCryptoImage) (tb rb : Nat),
      checkP256CryptoImage img = true →
      img.textBytes = tb → img.rodataBytes = rb →
      (imemWordsOfImage img).length = (tb / 2 + 1) / 2 + ((rb + 3) / 4) :=
        fun img tb rb hc ht hr => by
    have hs := checkP256CryptoImage_sound img hc
    simp only [imemWordsOfImage, List.length_append, packHalfwordsToWords32_length]
    have h1 : img.textHalfwords.length = tb / 2 := by omega
    have h2 : img.rodataWords.length = (rb + 3) / 4 := by omega
    omega
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hlen p256_4core_c0 2630 1156 p256_4core_c0_cert rfl rfl
  | 1, _ => exact hlen p256_4core_c1 2566 1204 p256_4core_c1_cert rfl rfl
  | 2, _ => exact hlen p256_4core_c2 2558 1200 p256_4core_c2_cert rfl rfl
  | 3, _ => exact hlen p256_4core_c3 2634 1124 p256_4core_c3_cert rfl rfl

theorem ecdsa4Bytes_size (cid : CoreId) :
    (ecdsa4Bytes cid).size = 4 * (ecdsa4ImemWords cid).length := by
  simp [ecdsa4Bytes, ByteArray.size, words32ToBytes_length]

theorem ecdsa4Bytes_size_le_sram (cid : CoreId) : (ecdsa4Bytes cid).size ≤ 0x1000 := by
  rw [ecdsa4Bytes_size, ecdsa4ImemWords_length]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega

theorem ecdsa4_readWord_eq {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid))
    {idx : Nat} (hidx : idx < (ecdsa4ImemWords cid).length) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) = (ecdsa4ImemWords cid)[idx] := by
  have h1024 : idx < 1024 := by
    have := ecdsa4Bytes_size_le_sram cid
    rw [ecdsa4Bytes_size] at this
    omega
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  have haddr : (BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
    omega
  rw [haddr]
  exact him idx hidx

private theorem words32ToBytes_getElem (ws : List (BitVec 32)) (off : Nat)
    (ho : off < 4 * ws.length) :
    (words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact ho) =
      UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
  induction ws generalizing off with
  | nil => simp at ho
  | cons w rest ih =>
    simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
    match off with
    | 0 | 1 | 2 | 3 => rfl
    | off' + 4 =>
      have ho' : off' < 4 * rest.length := by simp at ho; omega
      simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'

private theorem bv32_and_not3_ofNat (n : Nat) :
    BitVec.ofNat 32 n &&& ~~~3#32 = BitVec.ofNat 32 (4 * (n / 4)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h2 : i < 2
  · have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · have hne : 4 * (n / 4) % 2 ≠ 1 := by omega
      simp [hne]
    · have hne : 4 * (n / 4) / 2 % 2 ≠ 1 := by omega
      simp [hne]
  · have h3 : 3 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
      have h4 : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega)
    rw [h3]
    simp only [Nat.zero_mod, Nat.zero_ne_one, decide_false, Bool.not_false, Bool.and_true]
    have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, show 2 + (i - 2) = i by omega]
    rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 4), Nat.div_div_eq_div_mul]

theorem ecdsa4_bioCodeMatchesImage {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid)) :
    bioCodeMatchesImage cid sh (ecdsa4Bytes cid) 0#32 := by
  have hsram := ecdsa4Bytes_size_le_sram cid
  refine ⟨by simp; omega, fun off hoff => Or.inl (by simp; omega), fun off hoff => ?_⟩
  have hoff' : off < 4 * (ecdsa4ImemWords cid).length := ecdsa4Bytes_size cid ▸ hoff
  have hoffSram : off < 0x1000 := by omega
  have hidx : off / 4 < (ecdsa4ImemWords cid).length := by omega
  have hword : bioReadWord32 cid sh (0#32 + BitVec.ofNat 32 off) =
      (ecdsa4ImemWords cid)[off / 4] := by
    rw [BitVec.zero_add, ← ecdsa4_readWord_eq him hidx]
    unfold bioReadWord32 routeAddr
    rw [bv32_and_not3_ofNat off, bv32_and_not3_ofNat (4 * (off / 4))]
    rw [show 4 * (off / 4) / 4 = off / 4 by omega]
  have hlane : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by
    rw [BitVec.zero_add]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  have hba : byteAt (ecdsa4Bytes cid) off =
      (words32ToBytes (ecdsa4ImemWords cid))[off]'(by rw [words32ToBytes_length]; exact hoff') := by
    unfold byteAt; rw [dite_eq_left hoff]; rfl
  rw [hba, words32ToBytes_getElem _ off hoff', UInt8.toBitVec_ofBitVec]
  unfold bioReadByte
  rw [hword, hlane]
  have hm4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hm4 with h | h | h | h <;> rw [h] <;> rfl

/-! ## 2. `--strict-std3`-Clean Alignment & `Kraken.SeparationMem` Word Arrays -/

theorem isAligned_w32_add {a : BitVec 32} (ha : isAligned .W32 a = true) (k : Nat)
    (hk : k % 4 = 0) : isAligned .W32 (a + BitVec.ofNat 32 k) = true := by
  rw [isAligned_iff_mod] at ha ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢
  omega

theorem isAligned_w16_add {a : BitVec 32} (ha : isAligned .W16 a = true) (k : Nat)
    (hk : k % 2 = 0) : isAligned .W16 (a + BitVec.ofNat 32 k) = true := by
  rw [isAligned_iff_mod] at ha ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢
  omega

theorem isAligned_w16_of_w32 {a : BitVec 32} (ha : isAligned .W32 a = true) :
    isAligned .W16 a = true := by
  rw [isAligned_iff_mod] at ha ⊢
  simp only [MemWidth.bytes] at ha ⊢
  omega

/-- Pure `Kraken.SeparationMem` predicate for a contiguous array of 32-bit words at `addr`. -/
noncomputable def WordsAt (addr : BitVec 32) : List (BitVec 32) → (Mem 32 → Prop)
  | [] => Eq (([] : List UInt8).At addr)
  | w :: rest => Eq ((UInt32.ofBitVec w).At addr) ⋆ WordsAt (addr + 4#32) rest

theorem u32ToLEBytes_eq_toBytes (w : BitVec 32) :
    u32ToLEBytes w = (UInt32.ofBitVec w).toBytes := by
  unfold UInt32.toBytes
  rw [UInt32.toBitVec_ofBitVec]
  have hlen : (u32ToLEBytes w).length = 4 := rfl
  have hrec := Int.toBytes_ofBytes_all (u32ToLEBytes w)
  rw [hlen] at hrec
  have hof : Int.ofBytes (u32ToLEBytes w) = (w.toNat : Int) := by
    simp only [u32ToLEBytes, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      UInt8.toNat_ofBitVec, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have hlt := w.isLt
    omega
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    have hlt := w.isLt
    unfold Int.take
    rw [BitVec.toInt_eq_toNat_bmod]
    have hb : (w.toNat : Int).bmod (2 ^ 32) % (2 : Int) ^ 32 = (w.toNat : Int) % (2 : Int) ^ 32 :=
      by
      rw [Int.bmod_def]; split <;> simp
    rw [hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
  have hmod : Int.toBytes 4 w.toInt = Int.toBytes 4 (w.toNat : Int) := by
    rw [← Int.toBytes_emod, show 8 * 4 = 32 from rfl, htake]
  rw [hmod, ← hof]
  exact hrec.symm

theorem wordsAt_eq_words32ToBytes (addr : BitVec 32) (ws : List (BitVec 32))
    (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt addr ws = Eq ((words32ToBytes ws).At addr) := by
  induction ws generalizing addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [WordsAt, words32ToBytes, List.length_cons] at hfit ⊢
    rw [ih (addr + 4#32) (by omega), u32ToLEBytes_eq_toBytes w]
    have hlen : (UInt32.ofBitVec w).toBytes.length = 4 := UInt32.toBytes_length _
    have happ := Mem.At_append_sep (UInt32.ofBitVec w).toBytes (words32ToBytes rest) addr
      (by rw [hlen, words32ToBytes_length]; omega)
    rw [hlen] at happ
    exact happ.symm

theorem wordsAt_append (addr : BitVec 32) (xs ys : List (BitVec 32))
    (hfit : 4 * (xs.length + ys.length) ≤ 2 ^ 32) :
    WordsAt addr (xs ++ ys) =
      WordsAt addr xs ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * xs.length)) ys := by
  rw [wordsAt_eq_words32ToBytes addr (xs ++ ys) (by simp; omega),
      wordsAt_eq_words32ToBytes addr xs (by omega),
      wordsAt_eq_words32ToBytes _ ys (by omega), words32ToBytes_append]
  have happ := Mem.At_append_sep (words32ToBytes xs) (words32ToBytes ys) addr
    (by simp [words32ToBytes_length]; omega)
  simpa [words32ToBytes_length] using happ

/-! ## 3. Clean `BioIsa.Clean` 1-Step `CoreIoExec` Rules (`c.mv`, FIFO-`ADD`, `LW`/`SW` FIFO) -/

private theorem nextPc_roundtrip (pc : BitVec 32) (sz : Nat) :
    (Int64.toBitVec (Int64.ofBitVec
      (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz &&& ~~~1#32).zeroExtend 64))).setWidth 32
      &&& ~~~1#32 = ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem bioDecode_with_gpio {cid : CoreId} {sh : BioSharedState} {pc : BitVec 32}
    {d : DecodedBioInstr}
    (hdec : bioDecode (bioFetchHalf cid sh pc) (bioFetchWord32 cid sh pc) = some d)
    (g : GpioState) :
    bioDecode (bioFetchHalf cid { sh with gpio := g } pc)
      (bioFetchWord32 cid { sh with gpio := g } pc) = some d := hdec

private theorem fifoMaskOfReg_lt16 {r : Reg} (hr : r.toNat < 16) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem reg_lt16_ne_x30 {r : Reg} (hr : r.toNat < 16) : (some r == some .x30) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem firstEmptyFifo_zero' (s : BioSharedState) : firstEmptyFifo s 0#4 = none := rfl

private theorem popMaskedFifos_zero' (s : BioSharedState) : popMaskedFifos s 0#4 = s := rfl

private theorem coreIoExec_of_clean_step {cid : CoreId} {c c₁ : BioCoreState}
    {sh sh₁ : BioSharedState} {d : DecodedBioInstr} {clk : BitVec 30} {ops : List BioIoOp}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hclean : ∀ g : GpioState,
      stepCoreCleanOp cid c { sh with gpio := g } { quantum := false, clkCount := clk }
        d.instr.op d.size = (c₁, { sh₁ with gpio := g }, .stepped))
    (hnoq : NoQuantumAccess cid c sh)
    (hcomm : SharedCommStateEq sh₁ (applyBioIoOps sh ops))
    (hgpio : sh₁.gpio = sh.gpio)
    (hoth : ∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh.imems.get other)
    (henvIrr : ∀ (e : BioCoreEnv) (g : GpioState),
      stepCoreCleanOp cid c { sh with gpio := g } e d.instr.op d.size =
        let r := stepCoreCleanOp cid c sh e d.instr.op d.size
        (r.1, { r.2.1 with gpio := g }, r.2.2)) :
    CoreIoExec cid c sh [clk] c₁ sh₁ ops [c.pc] := by
  have hst : stepCore cid c sh { quantum := false, clkCount := clk } = (c₁, sh₁, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf]
    have h0 := hclean sh.gpio
    have heq : ({ sh with gpio := sh.gpio } : BioSharedState) = sh := by cases sh; rfl
    have heq1 : ({ sh₁ with gpio := sh.gpio } : BioSharedState) = sh₁ := by
      rw [← hgpio]
    rwa [heq, heq1] at h0
  exact CoreIoExec.single (by rw [hst]; exact ⟨rfl, rfl⟩) hnt hnoq
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c _ env hnt hnp (bioDecode_with_gpio hdec g) hwf,
          stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf]
      exact henvIrr env g)
    hcomm hgpio hoth

private theorem noQuantum_of_clean {cid : CoreId} {c c₁ : BioCoreState}
    {sh sh₁ : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hstep : stepCoreCleanOp cid c sh { quantum := false, clkCount := 0#30 }
      d.instr.op d.size = (c₁, sh₁, .stepped)) :
    NoQuantumAccess cid c sh :=
  noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
    (by rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hstep]; intro h; cases h)
    (by rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hstep]; intro h; cases h)

/-- 1-step BIO IO rule for compressed `c.mv x(16+fid), rs` (`ADD (fifoReg fid) .x0 rs`,
`rs < 16`) when FIFO `fid` is writable. -/
theorem coreIoExec_cmv_pushFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstep : ∀ (s : BioSharedState) (e : BioCoreEnv),
      s.fifos.get fid = sh.fifos.get fid →
      stepCoreCleanOp cid c s e (.ADD (fifoReg fid) .x0 rs) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { s with fifos := s.fifos.set fid ((s.fifos.get fid).push (c.regs.get rs)) },
         .stepped) := by
    intro s e hfeq
    have hpc := nextPc_roundtrip c.pc d.size
    have hge : ¬(rs.toNat ≥ 16) := Nat.not_le.mpr hrs
    have hmask : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [fifoMaskOfReg_lt16 hrs]; rfl
    have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]; rw [reg_lt16_ne_x30 hrs]; rfl
    have hrb : checkArchReadBlock c s (.ADD (fifoReg fid) .x0 rs) = none := by
      unfold checkArchReadBlock; rw [hmask, firstEmptyFifo_zero', hev]; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADD (fifoReg fid) .x0 rs)) = s := by
      rw [hmask]; rfl
    have heval : archEvalRegs cid c s e (.ADD (fifoReg fid) .x0 rs) = c.regs.toRegFile := by
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hge]; rfl
    have hget0 : c.regs.toRegFile.get .x0 = 0#32 := rfl
    have hgetrs : c.regs.toRegFile.get rs = c.regs.get rs := BioRegs.toRegFile_get_lt16 _ hrs
    have hw' : (s.fifos.get fid).writable = true := hfeq ▸ hw
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      unfold stepCoreCleanOp
      rw [hrb, hpop, heval]
      dsimp only [fifoReg, opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
        MachineData.setReg, evalBioEffects]
      simp only [hget0, hgetrs, BitVec.zero_add, hpc,
        isFenceOp, checkWriteBlock, hw', applyDeviceWrite]
      rfl
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hstep { sh with gpio := g } _ rfl)
    (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hstep sh _ rfl))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hstep { sh with gpio := g } e rfl, hstep sh e rfl])

/-- Update `x1..x15`, `x26` (`gpioMask`), or `x27` (`eventMask`) and advance `pc`. -/
def setScratchRegPc (c : BioCoreState) (nextPc : BitVec 32) (rd : Reg) (v : BitVec 32) :
    BioCoreState :=
  match rd with
  | .x26 => { c with pc := nextPc, gpioMask := v }
  | .x27 => { c with pc := nextPc, eventMask := v }
  | _    => { c with pc := nextPc, regs := c.regs.set rd v }

/-- 1-step BIO IO rule for `ADD rd, rs1, x(16+fid)` (covers both `c.mv rd, x(16+fid)` when
`rs1 = .x0` and `add rd, rs1, FE_MUL_FIFO` inside `fe_mul`!), where `rs1 < 16` and
`rd ∈ {x1..x15, x26, x27}` (`isRv32eScratchReg rd = true ∧ rd ≠ .x0`). -/
theorem coreIoExec_add_popFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd rs1 : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd rs1 (fifoReg fid))
    (hrs1 : rs1.toNat < 16)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] (setScratchRegPc c nextPc rd (c.regs.get rs1 + v))
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hstep : ∀ (s : BioSharedState) (e : BioCoreEnv),
      s.fifos.get fid = sh.fifos.get fid →
      let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
      stepCoreCleanOp cid c s e (.ADD rd rs1 (fifoReg fid)) d.size =
        (setScratchRegPc c nextPc rd (c.regs.get rs1 + v),
         { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }, .stepped) := by
    intro s e hfeq
    have hpc := nextPc_roundtrip c.pc d.size
    have hge1 : ¬(rs1.toNat ≥ 16) := Nat.not_le.mpr hrs1
    have hfent : (s.fifos.get fid).entries = v :: rest := hfeq ▸ hent
    have hrdbl : (s.fifos.get fid).readable = true := by simp [BioFifo.readable, hfent]
    have hpk : (s.fifos.get fid).peek = v := by
      cases hf : s.fifos.get fid with
      | mk es lr => simp only [hf] at hfent; simp [BioFifo.peek, hfent]
    have hmask : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) = fifoMaskOfReg (fifoReg fid) := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [fifoMaskOfReg_lt16 hrs1, BitVec.zero_or]
    have hev : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]; rw [reg_lt16_ne_x30 hrs1]
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hrb : checkArchReadBlock c s (.ADD rd rs1 (fifoReg fid)) = none := by
      unfold checkArchReadBlock; rw [hmask, hev]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        unfold fifoReg fifoMaskOfReg firstEmptyFifo
        simp only [hrdbl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADD rd rs1 (fifoReg fid))) =
        { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } := by
      rw [hmask]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        cases s; unfold fifoReg fifoMaskOfReg popMaskedFifos; simp [Vec4.set, Vec4.get]
    have hgetrs1 : (archEvalRegs cid c s e (.ADD rd rs1 (fifoReg fid))).get rs1 =
        c.regs.get rs1 := by
      have hne : fifoReg fid ≠ rs1 := fun h => by
        rw [← h] at hrs1; rcases fid with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp only [fifoReg, Reg.toNat] at hrs1; omega
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hge1]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [fifoReg, Reg.toNat, ge_iff_le, show (16 : Nat) ≤ 16 by decide,
          show (16 : Nat) ≤ 17 by decide, show (16 : Nat) ≤ 18 by decide,
          show (16 : Nat) ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by simpa [fifoReg] using hne),
          BioRegs.toRegFile_get_lt16 _ hrs1]
    have hgetf : (archEvalRegs cid c s e (.ADD rd rs1 (fifoReg fid))).get (fifoReg fid) = v := by
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hge1]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [fifoReg, Reg.toNat, ge_iff_le, show (16 : Nat) ≤ 16 by decide,
          show (16 : Nat) ≤ 17 by decide, show (16 : Nat) ≤ 18 by decide,
          show (16 : Nat) ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hpk
    have hrdBeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : ∀ s', checkWriteBlock s' e rd = none := fun s' => by
      cases rd <;> first | exact absurd hrdSc (by decide) | rfl
    have hdw : ∀ (s' : BioSharedState) (w : BitVec 32),
        applyDeviceWrite c s' rd w =
          (match rd with
            | .x26 => { c with gpioMask := w }
            | .x27 => { c with eventMask := w }
            | _    => { c with regs := c.regs.set rd w }, s') := fun s' w => by
      cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrdSc (by decide) | rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
      MachineData.setReg, evalBioEffects]
    simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte,
      isFenceOp, hgetrs1, hgetf, Option.map_some, RegFile.get_set_same _ hrd0, hpc, hcw, hdw,
      setScratchRegPc]
    cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrdSc (by decide) | rfl
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hstep { sh with gpio := g } _ rfl)
    (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hstep sh _ rfl))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hstep { sh with gpio := g } e rfl, hstep sh e rfl])

/-- 1-step BIO IO rule for compressed `c.mv` device writes (`x27`/`x28`/`x29`) with `rs < 16`. -/
theorem coreIoExec_cmv_deviceWrite {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 rs)
    (hrs : rs.toNat < 16) (hrd : rd = .x27 ∨ rd = .x28 ∨ rd = .x29) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    let m24 := v.extractLsb' 0 24
    let (c', sh', ops) := match rd with
      | .x27 => ({ c with pc := nextPc, eventMask := v }, sh, ([] : List BioIoOp))
      | .x28 => ({ c with pc := nextPc }, { sh with eventBits := sh.eventBits ||| m24 },
        [.evSet m24])
      | _    => ({ c with pc := nextPc }, { sh with eventBits := sh.eventBits &&& ~~~m24 },
        [.evClr m24])
    CoreIoExec cid c sh [clk] c' sh' ops [c.pc] := by
  have hpc := nextPc_roundtrip c.pc d.size
  have hge : ¬(rs.toNat ≥ 16) := Nat.not_le.mpr hrs
  have hmask : archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [fifoMaskOfReg_lt16 hrs]; rfl
  have hev : archEventRd (.ADD rd .x0 rs) = false := by
    unfold archEventRd; dsimp only [opSrcRegs]; rw [reg_lt16_ne_x30 hrs]; rfl
  have hget0 : c.regs.toRegFile.get .x0 = 0#32 := rfl
  have hgetrs : c.regs.toRegFile.get rs = c.regs.get rs := BioRegs.toRegFile_get_lt16 _ hrs
  have hclean : ∀ (s : BioSharedState) (e : BioCoreEnv),
      stepCoreCleanOp cid c s e (.ADD rd .x0 rs) d.size =
        let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
        let m24 := (c.regs.get rs).extractLsb' 0 24
        match rd with
        | .x27 => ({ c with pc := nextPc, eventMask := c.regs.get rs }, s, .stepped)
        | .x28 => ({ c with pc := nextPc }, { s with eventBits := s.eventBits ||| m24 }, .stepped)
        | _    => ({ c with pc := nextPc }, { s with eventBits := s.eventBits &&& ~~~m24 },
          .stepped) := by
    intro s e
    have hrb : checkArchReadBlock c s (.ADD rd .x0 rs) = none := by
      unfold checkArchReadBlock; rw [hmask, firstEmptyFifo_zero', hev]; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADD rd .x0 rs)) = s := by rw [hmask]; rfl
    have heval : archEvalRegs cid c s e (.ADD rd .x0 rs) = c.regs.toRegFile := by
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hge]; rfl
    rcases hrd with rfl | rfl | rfl <;> (
      unfold stepCoreCleanOp; rw [hrb, hpop, heval]
      dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
        MachineData.setReg, evalBioEffects]
      simp only [hget0, hgetrs, BitVec.zero_add, hpc,
        checkWriteBlock, applyDeviceWrite]; rfl)
  rcases hrd with rfl | rfl | rfl
  · exact coreIoExec_of_clean_step hnt hnp hdec hwf
      (fun g => by rw [hop]; exact hclean { sh with gpio := g } _)
      (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hclean sh _))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
      (fun e g => by dsimp only; rw [hop, hclean { sh with gpio := g } e, hclean sh e])
  · exact coreIoExec_of_clean_step hnt hnp hdec hwf
      (fun g => by rw [hop]; exact hclean { sh with gpio := g } _)
      (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hclean sh _))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
      (fun e g => by dsimp only; rw [hop, hclean { sh with gpio := g } e, hclean sh e])
  · exact coreIoExec_of_clean_step hnt hnp hdec hwf
      (fun g => by rw [hop]; exact hclean { sh with gpio := g } _)
      (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hclean sh _))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
      (fun e g => by dsimp only; rw [hop, hclean { sh with gpio := g } e, hclean sh e])

/-- 1-step BIO IO rule for compressed `c.mv rd, x30` (`ADD rd .x0 .x30`, `rd ∈ x1..x15`) when
event is ready. -/
theorem coreIoExec_cmv_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hpc := nextPc_roundtrip c.pc d.size
  have hrdBeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : ∀ s e, checkWriteBlock s e rd = none := fun s e => by
    cases rd <;> first | exact absurd hrd16 (by decide) | rfl
  have hdw : ∀ s w, applyDeviceWrite c s rd w = ({ c with regs := c.regs.set rd w }, s) :=
    fun s w => by cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrd16 (by decide) | rfl
  have hclean : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCoreCleanOp cid c { sh with gpio := g } e (.ADD rd .x0 .x30) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd sh.aggregatedEvents }, { sh with gpio := g },
                    .stepped) := by
    intro g e
    have hrb : checkArchReadBlock c { sh with gpio := g } (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl, firstEmptyFifo_zero',
          show archEventRd (.ADD rd .x0 .x30) = true from rfl]
      rcases hready with h0 | hnz
      · rw [h0]; rfl
      · change (if true && (c.eventMask != 0#32) &&
            ((c.eventMask &&& sh.aggregatedEvents) == 0#32) then some BlockReason.event
          else none) = none
        rw [beq_false_of_ne hnz, Bool.and_false]; rfl
    have hget0 : (archEvalRegs cid c { sh with gpio := g } e (.ADD rd .x0 .x30)).get .x0 = 0#32 :=
      rfl
    have hget30 : (archEvalRegs cid c { sh with gpio := g } e (.ADD rd .x0 .x30)).get .x30 =
        sh.aggregatedEvents := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x30 ≥ 16), RegFile.get_set_same _ (by decide)]; rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl, popMaskedFifos_zero']
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
      MachineData.setReg, evalBioEffects]
    simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte,
      isFenceOp, hget0, hget30, BitVec.zero_add, Option.map_some, RegFile.get_set_same _ hrd0,
      hpc, hcw, hdw]
  have hsh : ∀ e, stepCoreCleanOp cid c sh e (.ADD rd .x0 .x30) d.size =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
    have h0 := hclean sh.gpio e
    have heq : ({ sh with gpio := sh.gpio } : BioSharedState) = sh := by cases sh; rfl
    rwa [heq] at h0
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hclean g _)
    (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hsh _))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hclean g e, hsh e])

/-- 1-step BIO IO rule for compressed `c.mv rd, x31` (`ADD rd .x0 .x31`, `rd ∈ x1..x15`). -/
theorem coreIoExec_cmv_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hpc := nextPc_roundtrip c.pc d.size
  have hrdBeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : ∀ s e, checkWriteBlock s e rd = none := fun s e => by
    cases rd <;> first | exact absurd hrd16 (by decide) | rfl
  have hdw : ∀ s w, applyDeviceWrite c s rd w = ({ c with regs := c.regs.set rd w }, s) :=
    fun s w => by cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrd16 (by decide) | rfl
  have hclean : ∀ (s : BioSharedState) (e : BioCoreEnv),
      stepCoreCleanOp cid c s e (.ADD rd .x0 .x31) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ e.clkCount) }, s,
                    .stepped) := by
    intro s e
    have hrb : checkArchReadBlock c s (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl, firstEmptyFifo_zero',
          show archEventRd (.ADD rd .x0 .x31) = false from rfl]; rfl
    have hget0 : (archEvalRegs cid c s e (.ADD rd .x0 .x31)).get .x0 = 0#32 := rfl
    have hget31 : (archEvalRegs cid c s e (.ADD rd .x0 .x31)).get .x31 =
        (BitVec.ofNat 2 cid.val) ++ e.clkCount := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16), RegFile.get_set_same _ (by decide)]; rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl, popMaskedFifos_zero']
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
      MachineData.setReg, evalBioEffects]
    simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte,
      isFenceOp, hget0, hget31, BitVec.zero_add, Option.map_some, RegFile.get_set_same _ hrd0,
      hpc, hcw, hdw]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hclean { sh with gpio := g } _)
    (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hclean sh _))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hclean { sh with gpio := g } e, hclean sh e])

/-- 1-step BIO IO rule for direct FIFO-to-local-SRAM store `sw x(16+fid), imm(base)` (`base < 16`,
aligned address in local 4 KiB SRAM `[0, 0x1000)`). -/
theorem coreIoExec_sw_popFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {base : Reg} {imm : Int64}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .SW (fifoReg fid) ⟨base, .int64 imm⟩)
    (hbase : base.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hal : isAligned .W32 (c.regs.get base + imm.toBitVec.setWidth 32) = true)
    (hloc : (c.regs.get base + imm.toBitVec.setWidth 32).toNat < 0x1000) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let addr := c.regs.get base + imm.toBitVec.setWidth 32
    let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let sh1 := bioWriteWord32 cid shPop addr v
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh1 [.fifoPop fid v] [c.pc] := by
  let addr := c.regs.get base + imm.toBitVec.setWidth 32
  have hroute : ∀ f : FilterConfig, routeAddr f addr =
      .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := fun f => by
    have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      have : addr.toNat < 0x1000 := hloc; wnf_omega
    unfold routeAddr; dsimp only; rw [htop]; rfl
  have hstep : ∀ (s : BioSharedState) (e : BioCoreEnv),
      s.fifos.get fid = sh.fifos.get fid →
      stepCoreCleanOp cid c s e (.SW (fifoReg fid) ⟨base, .int64 imm⟩) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         bioWriteWord32 cid { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } addr v,
         .stepped) := by
    intro s e hfeq
    have hpc := nextPc_roundtrip c.pc d.size
    have hgeB : ¬(base.toNat ≥ 16) := Nat.not_le.mpr hbase
    have hfent : (s.fifos.get fid).entries = v :: rest := hfeq ▸ hent
    have hrdbl : (s.fifos.get fid).readable = true := by simp [BioFifo.readable, hfent]
    have hpk : (s.fifos.get fid).peek = v := by
      cases hf : s.fifos.get fid with
      | mk es lr => simp only [hf] at hfent; simp [BioFifo.peek, hfent]
    have hmask : archFifoRdMask (.SW (fifoReg fid) ⟨base, .int64 imm⟩) =
        fifoMaskOfReg (fifoReg fid) := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [fifoMaskOfReg_lt16 hbase, BitVec.zero_or]
    have hev : archEventRd (.SW (fifoReg fid) ⟨base, .int64 imm⟩) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]; rw [reg_lt16_ne_x30 hbase]
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hrb : checkArchReadBlock c s (.SW (fifoReg fid) ⟨base, .int64 imm⟩) = none := by
      unfold checkArchReadBlock; rw [hmask, hev]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        unfold fifoReg fifoMaskOfReg firstEmptyFifo
        simp only [hrdbl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.SW (fifoReg fid) ⟨base, .int64 imm⟩)) =
        { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } := by
      rw [hmask]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        cases s; unfold fifoReg fifoMaskOfReg popMaskedFifos; simp [Vec4.set, Vec4.get]
    have hgetB : (archEvalRegs cid c s e (.SW (fifoReg fid) ⟨base, .int64 imm⟩)).get base =
        c.regs.get base := by
      have hne : fifoReg fid ≠ base := fun h => by
        rw [← h] at hbase; rcases fid with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp only [fifoReg, Reg.toNat] at hbase; omega
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hgeB]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [fifoReg, Reg.toNat, ge_iff_le, show (16 : Nat) ≤ 16 by decide,
          show (16 : Nat) ≤ 17 by decide, show (16 : Nat) ≤ 18 by decide,
          show (16 : Nat) ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by simpa [fifoReg] using hne),
          BioRegs.toRegFile_get_lt16 _ hbase]
    have hgetF : (archEvalRegs cid c s e (.SW (fifoReg fid) ⟨base, .int64 imm⟩)).get (fifoReg fid) =
        v := by
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hgeB]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [fifoReg, Reg.toNat, ge_iff_le, show (16 : Nat) ≤ 16 by decide,
          show (16 : Nat) ≤ 17 by decide, show (16 : Nat) ≤ 18 by decide,
          show (16 : Nat) ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hpk
    have hload0 : _root_.Mem.loadInt (∅ : Mem 32) addr 4 = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]; simp [List.range,
        List.range.loop]
    have hreq : ∀ (sh' : BioSharedState) (k : Unit → Kraken.RISCV.Effects 32),
        evalBioEffects cid sh' (Kraken.require_access .require_write_access addr 4#32 k) =
          evalBioEffects cid sh' (k ()) := fun sh' k => by
      unfold Kraken.require_access; dsimp only; split <;> rfl
    have hal' : isAligned .W32 addr = true := hal
    have hevalEff : evalBioEffects cid { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }
        (MachineData.store
          { regs := archEvalRegs cid c s e (.SW (fifoReg fid) ⟨base, .int64 imm⟩),
            dmem := ∅, csrs := {} } addr (mw := .W32) v
          (fun d' => .done ⟨d', Int64.ofBitVec
            ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩)) =
        some ({ data := { regs := archEvalRegs cid c s e (.SW (fifoReg fid) ⟨base, .int64 imm⟩),
                          dmem := ∅, csrs := {} },
                pc := Int64.ofBitVec
                  ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64) },
              bioWriteWord32 cid { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }
                addr v) := by
      unfold MachineData.store
      simp only [hal', Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes]
      rw [hreq, hload0]
      simp only [evalBioEffects, MemWidth.bits, BitVec.setWidth_eq]
      rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MemExpr.eval,
      ConstExpr.interp!, Config.bits, Xlen.bits]
    rw [hgetB, hgetF, BitVec.setWidth_eq, hevalEff]
    simp only [hpc]
  have hWrLocal : ∀ (s : BioSharedState) (w : BitVec 32),
      let s' := bioWriteWord32 cid s addr w
      SharedCommStateEq s' s ∧ s'.gpio = s.gpio ∧
      (∀ o : CoreId, o ≠ cid → s'.imems.get o = s.imems.get o) ∧
      (∀ g : GpioState, bioWriteWord32 cid { s with gpio := g } addr w = { s' with gpio := g }) :=
        by
    intro s w
    dsimp only
    unfold bioWriteWord32 bioWriteMasked
    rw [hroute s.filter]
    exact ⟨sharedCommStateEq_refl _, rfl, fun o ho => Vec4.get_set_of_ne _ ho.symm _,
      fun g => by rw [show ({ s with gpio := g } : BioSharedState).filter = s.filter from rfl,
        hroute s.filter]⟩
  let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hWr := hWrLocal shPop v
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun g => by
      rw [hop, hstep { sh with gpio := g } _ rfl]
      exact Prod.ext rfl (Prod.ext (hWr.2.2.2 g) rfl))
    (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hstep sh _ rfl))
    (by simpa [applyBioIoOps, applyBioIoOp, shPop] using hWr.1)
    hWr.2.1 hWr.2.2.1
    (fun e g => by
      dsimp only
      rw [hop, hstep { sh with gpio := g } e rfl, hstep sh e rfl, hWr.2.2.2 g])

/-- 1-step BIO IO rule for direct local-SRAM-to-FIFO load `lw x(16+fid), imm(base)` (`base < 16`,
aligned address, writable FIFO `fid`). -/
theorem coreIoExec_lw_pushFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {base : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .LW (fifoReg fid) ⟨base, .int64 imm⟩)
    (hbase : base.toNat < 16) (hw : (sh.fifos.get fid).writable = true)
    (hal : isAligned .W32 (c.regs.get base + imm.toBitVec.setWidth 32) = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let addr := c.regs.get base + imm.toBitVec.setWidth 32
    let v := bioReadWord32 cid sh addr
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  let addr := c.regs.get base + imm.toBitVec.setWidth 32
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      let s := { sh with gpio := g }
      let v := bioReadWord32 cid sh addr
      stepCoreCleanOp cid c s e (.LW (fifoReg fid) ⟨base, .int64 imm⟩) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { s with fifos := s.fifos.set fid ((s.fifos.get fid).push v) }, .stepped) := by
    intro g e
    let s := { sh with gpio := g }
    have hpc := nextPc_roundtrip c.pc d.size
    have hgeB : ¬(base.toNat ≥ 16) := Nat.not_le.mpr hbase
    have hmask : archFifoRdMask (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [fifoMaskOfReg_lt16 hbase]; rfl
    have hev : archEventRd (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]; rw [reg_lt16_ne_x30 hbase]; rfl
    have hrb : checkArchReadBlock c s (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = none := by
      unfold checkArchReadBlock; rw [hmask, firstEmptyFifo_zero', hev]; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.LW (fifoReg fid) ⟨base, .int64 imm⟩)) = s := by
      rw [hmask]; rfl
    have heval : archEvalRegs cid c s e (.LW (fifoReg fid) ⟨base, .int64 imm⟩) =
        c.regs.toRegFile := by
      unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hgeB]
    have hgetB : c.regs.toRegFile.get base = c.regs.get base := BioRegs.toRegFile_get_lt16 _ hbase
    have hload0 : _root_.Mem.loadInt (∅ : Mem 32) addr 4 = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]; simp [List.range,
        List.range.loop]
    have hreq : ∀ (k : Unit → Kraken.RISCV.Effects 32),
        evalBioEffects cid s (Kraken.require_access .require_read_access addr 4#32 k) =
          evalBioEffects cid s (k ()) := fun k => by
      unfold Kraken.require_access; dsimp only; split <;> rfl
    have hrdG : bioReadWord32 cid s addr = bioReadWord32 cid sh addr := rfl
    have hal' : isAligned .W32 addr = true := hal
    have hevalEff : evalBioEffects cid s
        (MachineData.load { regs := c.regs.toRegFile, dmem := ∅, csrs := {} } addr .W32
          (fun val s' => s'.setReg (fifoReg fid) (val.signExtend 32) fun d' =>
            .done ⟨d', Int64.ofBitVec
              ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩)) =
        some ({ data := { regs := c.regs.toRegFile.set (fifoReg fid) (bioReadWord32 cid sh addr),
                          dmem := ∅, csrs := {} },
                pc := Int64.ofBitVec
                  ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64) },
              s) := by
      unfold MachineData.load
      simp only [hal', Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes]
      rw [hreq, hload0]
      simp only [evalBioEffects, hrdG, MachineData.setReg, MemWidth.bits,
        BitVec.signExtend_eq, BitVec.setWidth_eq]
      rfl
    have hf0 : (fifoReg fid == .x0) = false := by
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hfne : fifoReg fid ≠ .x0 := by
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => intro h; cases h
    have hrf : (c.regs.toRegFile.set (fifoReg fid) (bioReadWord32 cid sh addr)).get (fifoReg fid) =
        bioReadWord32 cid sh addr := RegFile.get_set_same _ hfne _
    have hws : (s.fifos.get fid).writable = true := hw
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only
      change stepCoreCleanOp cid c s e (.LW (fifoReg ⟨_, _⟩) ⟨base, .int64 imm⟩) d.size = _
      unfold stepCoreCleanOp
      rw [hrb, hpop, heval]
      dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MemExpr.eval,
        ConstExpr.interp!, Config.bits, Xlen.bits]
      rw [hgetB, hevalEff, hf0]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, isFenceOp, hrf, hpc]
      simp only [fifoReg, checkWriteBlock, hws, applyDeviceWrite]
      rfl
  have hsh : ∀ e, stepCoreCleanOp cid c sh e (.LW (fifoReg fid) ⟨base, .int64 imm⟩) d.size =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (bioReadWord32 cid sh addr)) },
       .stepped) := fun e => by
    have h0 := hstep sh.gpio e
    have heq : ({ sh with gpio := sh.gpio } : BioSharedState) = sh := by cases sh; rfl
    have heq1 : ({ sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push
        (bioReadWord32 cid sh addr)), gpio := sh.gpio } : BioSharedState) =
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push
          (bioReadWord32 cid sh addr)) } := by cases sh; rfl
    simpa [heq, heq1] using h0
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hstep g _)
    (noQuantum_of_clean hnt hnp hdec hwf (by rw [hop]; exact hsh _))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hstep g e, hsh e])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
