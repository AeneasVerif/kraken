/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlKemOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemPlantardMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemNttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemParamMath
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Foundation for BaoWeb ML-KEM-768 3-Bio Prod Core 0 (`MlKem3Prod.Core0Common`)

Built directly on `BioKrakenKit v2` (`KrakenKit.ByteCtStep`, `KrakenKit.SeqCore`),
`Kraken.SeparationMem`, `Pqc.ImageDataMlKem`, `Pqc.StaticCertsMlKemOther`, and `Pqc.Math.*`
(zero custom `StepKit` or `WordMem`):
1. Exact image bytes, chunked `O(chunks)` halfword/byte slicing (`c0Subr`) with algebraic
   `SubImageAt`, `.rodata` words, memory-map constants, and `ImemMatchesImage` ↔
   `bioCodeMatchesImage` / `bioMemAgrees`.
2. Word/halfword separation-memory accessors (`words32_load32_sep`, `words32_store32_sep_cont`,
   `words32_load16_sep`, `words32_store16_sep_cont`) built on `ByteCtStep.u32_At_eq_u16_sep`
   without `isAligned_add_of_aligned` (`ToExpr`-free).
3. Pure `BioIsa` Core 0 invariants (`Core0RegInv`, `Core0ArchInv`).
4. Universal `x19` / `FIFO3` dynamic isolation (`stepCore_fifo3_isolated_of_noX19Op`,
   `c0_execStream_noX19_ok`).
5. RV32M Unsigned Plantard, `ZETAS_UP`, and basemul twiddle bridges to `MlKemPlantardMath` /
   `MlKemNttMath` / `BoringSsl.Ref.MlKem768`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Core 0 Memory Map, Chunked Image Access, & `ImemMatchesImage` Bridge -/

def c0TextWords : List (BitVec 32) :=
  packHalfwordsToWords32 k4_mlkem3_768_prod_c0.textHalfwords

def c0TextBytes : ByteArray :=
  ByteArray.mk (words32ToBytes c0TextWords).toArray

def c0RodataWords : List (BitVec 32) := k4_mlkem3_768_prod_c0.rodataWords
def c0RodataBase : BitVec 32 := 0xa04#32
def c0StackBase : BitVec 32 := 0xbc0#32
def c0PolyABase : BitVec 32 := 0xc00#32
def c0VecBufBase : BitVec 32 := 0xe00#32

def c0Q : BitVec 32 := 3329#32
def c0QInv : BitVec 32 := 0x6ba8f301#32
def c0ZOne : BitVec 32 := 0x0013afb8#32
def c0ZUnscale : BitVec 32 := 0x97f44fac#32
def c0ZScale1888 : BitVec 32 := 0x912fe8a0#32
def c0ZZ0Scale1888 : BitVec 32 := 0x94921c26#32
def c0QQ7 : BitVec 32 := 0x5b075b07#32
def c0Mask16 : BitVec 32 := 0x0000ffff#32
def c0CbdMask : BitVec 32 := 0x55555555#32

/-- Core 0 IMEM holds every word of `k4_mlkem3_768_prod_c0`. -/
abbrev C0ImemOk (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) k4_mlkem3_768_prod_c0

/-- Chunked halfword table of `k4_mlkem3_768_prod_c0` (`≤ 64` halfwords per chunk). -/
def c0HwChunks : List (List (BitVec 16)) :=
  (k4_mlkem3_768_prod_c0.textRegions.map fun
    | .exec cs => cs
    | .haltTrap n => [List.replicate n 0x0000#16]
    | .inlinePool ws => [(ws.map word32ToHalfwords).flatten]).flatten

/-- Fast O(chunks) halfword lookup in `k4_mlkem3_768_prod_c0` (depth `≤ 64`). -/
def c0ChunksGet : List (List (BitVec 16)) → Nat → BitVec 16
  | [], _ => 0#16
  | c :: rest, idx => if idx < c.length then c.getD idx 0#16 else c0ChunksGet rest (idx - c.length)

def c0HwAt (idx : Nat) : BitVec 16 := c0ChunksGet c0HwChunks idx

def c0ByteAt (off : Nat) : UInt8 :=
  let h := c0HwAt (off / 2)
  UInt8.ofBitVec (if off % 2 = 0 then h.extractLsb' 0 8 else h.extractLsb' 8 8)

/-- Fast small sub-image slice `[lo, hi)` built from `c0ByteAt` (never unfolds all 2564 B). -/
def c0Subr (lo hi : Nat) : ByteArray :=
  ByteArray.mk ((List.range (hi - lo)).map fun k => c0ByteAt (lo + k)).toArray

theorem c0TextHalfwords_length : k4_mlkem3_768_prod_c0.textHalfwords.length = 1282 := by
  have hs := checkPqcCryptoImage_sound k4_mlkem3_768_prod_c0 k4_mlkem3_768_prod_c0_cert
  have ht : k4_mlkem3_768_prod_c0.textBytes = 2564 := rfl
  have h2 := hs.2.2.2.2.1
  omega

theorem c0TextWords_length : c0TextWords.length = 641 := by
  rw [c0TextWords, packHalfwordsToWords32_length, c0TextHalfwords_length]

theorem c0TextBytes_size : c0TextBytes.size = 2564 := by
  simp only [c0TextBytes, ByteArray.size, List.size_toArray, words32ToBytes_length,
    c0TextWords_length]

theorem c0RodataWords_length : c0RodataWords.length = 84 := by
  have hs := checkPqcCryptoImage_sound k4_mlkem3_768_prod_c0 k4_mlkem3_768_prod_c0_cert
  have hr : k4_mlkem3_768_prod_c0.rodataBytes = 336 := rfl
  have h2 := hs.2.2.2.2.2.1
  change k4_mlkem3_768_prod_c0.rodataWords.length = 84
  omega

theorem c0ImemWords_length : (imemWordsOfImage k4_mlkem3_768_prod_c0).length = 725 := by
  unfold imemWordsOfImage
  rw [List.length_append, packHalfwordsToWords32_length, c0TextHalfwords_length]
  have hr : k4_mlkem3_768_prod_c0.rodataWords.length = 84 := c0RodataWords_length
  omega

private theorem c0HwChunks_flatten :
    c0HwChunks.flatten = k4_mlkem3_768_prod_c0.textHalfwords := by
  unfold c0HwChunks BioCryptoImage.textHalfwords regionsToHalfwords
  induction k4_mlkem3_768_prod_c0.textRegions with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [BioTextRegion.toHalfwords, ih]

private theorem c0ChunksGet_eq_flatten :
    ∀ (cs : List (List (BitVec 16))) (idx : Nat) (h : idx < cs.flatten.length),
      c0ChunksGet cs idx = cs.flatten[idx]'h
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: rest, idx, h => by
    simp only [c0ChunksGet, List.flatten_cons]
    by_cases hlt : idx < c.length
    · simp only [hlt, ↓reduceIte, List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte]
      have hge : c.length ≤ idx := Nat.le_of_not_lt hlt
      have hrest : idx - c.length < rest.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at h; omega
      rw [c0ChunksGet_eq_flatten rest (idx - c.length) hrest, List.getElem_append_right hge]

theorem c0HwAt_eq (idx : Nat) (hi : idx < 1282) :
    c0HwAt idx =
      k4_mlkem3_768_prod_c0.textHalfwords[idx]'(by rw [c0TextHalfwords_length]; exact hi) := by
  have hf := c0ChunksGet_eq_flatten c0HwChunks idx (by
    rw [c0HwChunks_flatten,
      c0TextHalfwords_length]; exact hi)
  simpa [c0HwAt, c0HwChunks_flatten] using hf

private theorem packHalfwordsToWords32_getElem (hs : List (BitVec 16)) (i : Nat)
    (h2 : 2 * i + 1 < hs.length) :
    (packHalfwordsToWords32 hs)[i]'(by rw [packHalfwordsToWords32_length]; omega) =
      hs[2 * i + 1] ++ hs[2 * i] := by
  match hs with
  | [] => simp at h2
  | [_] => simp at h2
  | a :: b :: rest =>
    cases i with
    | zero => rfl
    | succ k =>
      simpa [packHalfwordsToWords32, show 2 * (k + 1) = 2 * k + 2 by omega] using
        packHalfwordsToWords32_getElem rest k (by simp at h2; omega)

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

theorem byteAt_c0TextBytes (off : Nat) (ho : off < 2564) :
    byteAt c0TextBytes off = c0ByteAt off := by
  have hsz : off < c0TextBytes.size := by rw [c0TextBytes_size]; exact ho
  unfold byteAt
  rw [dite_eq_left hsz]
  change (words32ToBytes c0TextWords)[off]'(by
    rw [words32ToBytes_length,
      c0TextWords_length]; omega) = _
  rw [words32ToBytes_getElem c0TextWords off (by rw [c0TextWords_length]; omega)]
  have hp := packHalfwordsToWords32_getElem k4_mlkem3_768_prod_c0.textHalfwords (off / 4)
    (by rw [c0TextHalfwords_length]; omega)
  change UInt8.ofBitVec
    (((packHalfwordsToWords32 k4_mlkem3_768_prod_c0.textHalfwords)[off / 4]'(by
      rw [packHalfwordsToWords32_length, c0TextHalfwords_length]; omega)).extractLsb'
      (8 * (off % 4)) 8) = c0ByteAt off
  rw [hp]
  unfold c0ByteAt
  rw [c0HwAt_eq (off / 2) (by omega)]
  have hmod : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hd : off / 2 = 2 * (off / 4) := by omega
    have hm : off % 2 = 0 := by omega
    simp only [h, hm, ↓reduceIte, hd]
    congr 1; wnf_bv
  · have hd : off / 2 = 2 * (off / 4) := by omega
    have hm : off % 2 ≠ 0 := by omega
    simp only [h, hm, ↓reduceIte, hd]
    congr 1; wnf_bv
  · have hd : off / 2 = 2 * (off / 4) + 1 := by omega
    have hm : off % 2 = 0 := by omega
    simp only [h, hm, ↓reduceIte, hd]
    congr 1; wnf_bv
  · have hd : off / 2 = 2 * (off / 4) + 1 := by omega
    have hm : off % 2 ≠ 0 := by omega
    simp only [h, hm, ↓reduceIte, hd]
    congr 1; wnf_bv

theorem c0Subr_size (lo hi : Nat) : (c0Subr lo hi).size = hi - lo := by
  simp [c0Subr, ByteArray.size]

/-- Zero-`decide` algebraic `SubImageAt` theorem for ANY slice `[lo, hi)` of `c0TextBytes`. -/
theorem c0Subr_subImageAt (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 2564) :
    SubImageAt c0TextBytes (c0Subr lo hi) 0#32 (BitVec.ofNat 32 lo) := by
  have hlo : (BitVec.ofNat 32 lo).toNat = lo := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨by rw [c0TextBytes_size]; decide, by simp [hlo],
    by rw [c0Subr_size, c0TextBytes_size, hlo]; simp; omega, fun i hi' => ?_⟩
  rw [c0Subr_size] at hi'
  have hszSub : i < (c0Subr lo hi).size := by rw [c0Subr_size]; exact hi'
  simp only [hlo, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
  rw [byteAt_c0TextBytes (lo + i) (by omega)]
  unfold byteAt
  rw [dite_eq_left hszSub]
  change c0ByteAt (lo + i) = ((List.range (hi - lo)).map fun k => c0ByteAt (lo + k)).toArray[i]'(by
    simpa [c0Subr, ByteArray.size] using hszSub)
  simp

/-! ## 2. 16-Bit SWAR Packing & Core 0 Architectural Invariant (Zero Kraken Types) -/

/-- Pack 256 16-bit coefficients into 128 little-endian 32-bit SWAR words. -/
def u16PolyToWords : List Nat → List (BitVec 32)
  | [] => []
  | [lo] => [BitVec.ofNat 32 (lo % 65536)]
  | lo :: hi :: rest =>
    BitVec.ofNat 32 (packSwar16 (lo % 65536) (hi % 65536)) :: u16PolyToWords rest

/-- Unpack 128 32-bit SWAR words into 256 16-bit coefficients (`< 65536`). -/
def wordsToU16Poly : List (BitVec 32) → List Nat
  | [] => []
  | w :: rest => swarLo16 w.toNat :: swarHi16 w.toNat :: wordsToU16Poly rest

theorem u16PolyToWords_length : ∀ p : List Nat, (u16PolyToWords p).length = (p.length + 1) / 2
  | [] => rfl
  | [_] => by simp [u16PolyToWords]
  | _ :: _ :: rest => by
    simp only [u16PolyToWords, List.length_cons, u16PolyToWords_length rest]
    omega

theorem wordsToU16Poly_length : ∀ ws : List (BitVec 32), (wordsToU16Poly ws).length = 2 * ws.length
  | [] => rfl
  | _ :: rest => by
    simp only [wordsToU16Poly, List.length_cons, wordsToU16Poly_length rest]
    omega

theorem wordsToU16Poly_lt (ws : List (BitVec 32)) : ∀ x ∈ wordsToU16Poly ws, x < 65536 := by
  induction ws with
  | nil => intro _ h; cases h
  | cons w rest ih =>
    intro x hx
    simp only [wordsToU16Poly, List.mem_cons] at hx
    rcases hx with rfl | rfl | h
    · exact Nat.mod_lt _ (by decide)
    · have := w.isLt; unfold swarHi16; omega
    · exact ih x h

theorem wordsToU16Poly_u16PolyToWords :
    ∀ p : List Nat, p.length % 2 = 0 → (∀ x ∈ p, x < 65536) →
      wordsToU16Poly (u16PolyToWords p) = p
  | [], _, _ => rfl
  | [_], hlen, _ => by simp at hlen
  | a :: b :: rest, hlen, hlt => by
    have ha : a < 65536 := hlt a (.head _)
    have hb : b < 65536 := hlt b (.tail _ (.head _))
    have hpack : packSwar16 a b < 2 ^ 32 := by unfold packSwar16; omega
    have hunp := swar16_unpack_pack a b ha
    simp only [u16PolyToWords, wordsToU16Poly, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpack, hunp.1, hunp.2]
    exact congrArg (a :: b :: ·) (wordsToU16Poly_u16PolyToWords rest (by simp at hlen; omega)
      (fun x hx => hlt x (.tail _ (.tail _ hx))))

theorem u16PolyToWords_wordsToU16Poly :
    ∀ ws : List (BitVec 32), u16PolyToWords (wordsToU16Poly ws) = ws
  | [] => rfl
  | w :: rest => by
    have hlt := w.isLt
    have hlo : swarLo16 w.toNat < 65536 := Nat.mod_lt _ (by decide)
    have hhi : swarHi16 w.toNat < 65536 := by unfold swarHi16; omega
    have hrec : packSwar16 (swarLo16 w.toNat) (swarHi16 w.toNat) = w.toNat := by
      unfold packSwar16 swarLo16 swarHi16; omega
    simp only [wordsToU16Poly, u16PolyToWords, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi,
      hrec, BitVec.ofNat_toNat]
    exact congrArg (w :: ·) (u16PolyToWords_wordsToU16Poly rest)

theorem u16PolyToWords_getElem : ∀ (p : List Nat) (i : Nat) (h2 : 2 * i + 1 < p.length),
    (u16PolyToWords p)[i]'(by rw [u16PolyToWords_length]; omega) =
      BitVec.ofNat 32 (packSwar16 (p[2 * i] % 65536) (p[2 * i + 1] % 65536))
  | [], _, h2 => by simp at h2
  | [_], _, h2 => by simp at h2
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tl, k + 1, h2 => by
    simpa [u16PolyToWords, show 2 * (k + 1) = 2 * k + 2 by omega] using
      u16PolyToWords_getElem tl k (by simp at h2; omega)

/-- Persistent Core 0 register invariant at `.L_cmd_loop` (`sp`, `gp=Q`, `tp=QINV`, `s0=.L_consts`,
`s1=0xffff`). -/
def Core0RegInv (r : BioRegs) : Prop :=
  r.X2 = c0StackBase ∧ r.X3 = c0Q ∧ r.X4 = c0QInv ∧ r.X8 = c0RodataBase ∧ r.X9 = c0Mask16

/-- Zero-Kraken-TCB architectural state invariant for Core 0 at `.L_cmd_loop` (`pc = 0x020`). -/
def Core0ArchInv (c : BioCoreState) (sh : BioSharedState)
    (phase : Nat) (polyA vecBuf : List Nat) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧
  Core0RegInv c.regs ∧
  C0ImemOk sh.imems ∧
  (phase = 0 ∨ phase = 3) ∧
  bioReadWord32 0 sh c0StackBase = BitVec.ofNat 32 phase ∧
  polyA.length = 256 ∧ (∀ x ∈ polyA, x < 65536) ∧
  readBioWords 0 sh c0PolyABase 128 = u16PolyToWords polyA ∧
  vecBuf.length = 256 ∧ (∀ x ∈ vecBuf, x < 65536) ∧
  readBioWords 0 sh c0VecBufBase 128 = u16PolyToWords vecBuf

/-! ## 3. `ImemMatchesImage` ↔ `bioCodeMatchesImage` & `.rodata` Memory Agreement -/

private theorem bioReadByte_localRam_word (sh : BioSharedState) (idx lane : Nat)
    (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte 0 sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get 0).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have htop : ((BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
    wnf_omega
  have hw : bioReadWord32 0 sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get 0).readWord (BitVec.ofNat 10 idx) := by
    unfold bioReadWord32 routeAddr
    dsimp only
    rw [htop]
    apply congrArg (sh.imems.get 0).readWord
    have h1 : (BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
    omega
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte
  rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem c0_bioCodeMatchesImage_of_imem {sh : BioSharedState} (him : C0ImemOk sh.imems) :
    bioCodeMatchesImage 0 sh c0TextBytes 0#32 := by
  refine ⟨by rw [c0TextBytes_size]; decide, fun off hoff => Or.inl (by
    rw [c0TextBytes_size] at hoff
    simp only [BitVec.zero_add, BitVec.toNat_ofNat]
    omega), fun off hoff => ?_⟩
  rw [c0TextBytes_size] at hoff
  have hlane : off % 4 < 4 := Nat.mod_lt _ (by decide)
  have haddr : 0#32 + BitVec.ofNat 32 off = BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
    simp only [BitVec.zero_add]; congr 1; omega
  have hword := him (off / 4) (by rw [c0ImemWords_length]; omega)
  have hleft : (imemWordsOfImage k4_mlkem3_768_prod_c0)[off / 4]'(by
      rw [c0ImemWords_length]; omega) =
      c0TextWords[off / 4]'(by rw [c0TextWords_length]; omega) := by
    simp only [imemWordsOfImage]
    exact List.getElem_append_left (by rw [← c0TextWords.eq_def, c0TextWords_length]; omega)
  rw [haddr, bioReadByte_localRam_word sh (off / 4) (off % 4) (by omega) hlane, hword, hleft]
  have hsz : off < c0TextBytes.size := by rw [c0TextBytes_size]; exact hoff
  unfold byteAt
  rw [dite_eq_left hsz]
  change _ = ((words32ToBytes c0TextWords)[off]'(by
    rw [words32ToBytes_length, c0TextWords_length]; omega)).toBitVec
  rw [words32ToBytes_getElem c0TextWords off (by rw [c0TextWords_length]; omega)]

theorem c0_readBioWords_rodata_of_imem {sh : BioSharedState} (him : C0ImemOk sh.imems) :
    readBioWords 0 sh c0RodataBase 84 = c0RodataWords := by
  rw [readBioWords_localRam_eq_readImemWords 0 sh c0RodataBase 84 (by decide) (by decide)]
  apply List.ext_getElem (by rw [readImemWords_length, c0RodataWords_length])
  intro i hi _
  rw [readImemWords_length] at hi
  rw [readImemWords_getElem _ _ hi]
  have hbase : c0RodataBase.toNat / 4 = 641 := by decide
  rw [hbase]
  have hword := him (641 + i) (by rw [c0ImemWords_length]; omega)
  rw [hword]
  have hright : (imemWordsOfImage k4_mlkem3_768_prod_c0)[641 + i]'(by
      rw [c0ImemWords_length]; omega) =
      c0RodataWords[i]'(by rw [c0RodataWords_length]; omega) := by
    unfold imemWordsOfImage
    change (c0TextWords ++ c0RodataWords)[641 + i]'(by
      rw [List.length_append, c0TextWords_length, c0RodataWords_length]; omega) = _
    rw [List.getElem_append_right (by rw [c0TextWords_length]; omega)]
    simp [c0TextWords_length]
  exact hright

theorem c0_bioMemAgrees_rodata_of_imem {sh : BioSharedState} (him : C0ImemOk sh.imems) :
    bioMemAgrees 0 sh ((words32ToBytes c0RodataWords).At c0RodataBase) := by
  rw [← c0_readBioWords_rodata_of_imem him]
  exact bioMemAgrees_of_readBioWords 0 sh c0RodataBase 84 (by decide) (by decide)

/-- Restore `C0ImemOk` after any compute span whose `dmem` is disjoint from `.text` (`[0, 0xa04)`)
and whose post-state `dmem` still contains `c0RodataWords` at `c0RodataBase`. -/
theorem c0_imemOk_preserved {dmem₀ dmem₁ : Mem 32} {sh₀ sh₁ : BioSharedState} {R : Mem 32 → Prop}
    (him₀ : C0ImemOk sh₀.imems)
    (hdisj : ∀ a : BitVec 32, a ∈ dmem₀ → ¬ (a.toNat < 2564))
    (hoff : bioOffDmemPreserved 0 dmem₀ sh₀ sh₁)
    (hag₁ : bioMemAgrees 0 sh₁ dmem₁)
    (hro₁ : dmem₁ =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆ R) :
    C0ImemOk sh₁.imems := by
  have hroWords : readBioWords 0 sh₁ c0RodataBase 84 = c0RodataWords := by
    simpa [c0RodataWords_length] using
      bioMemAgrees_readBioWords_sep (by decide) (by decide) hag₁ hro₁
  rw [readBioWords_localRam_eq_readImemWords 0 sh₁ c0RodataBase 84 (by decide) (by decide)]
    at hroWords
  intro i hi
  rw [c0ImemWords_length] at hi
  by_cases hlt : i < 641
  · have hpres : (sh₁.imems.get 0).readWord (BitVec.ofNat 10 i) =
        (sh₀.imems.get 0).readWord (BitVec.ofNat 10 i) := by
      refine hoff.2.1 (BitVec.ofNat 10 i) fun k hk hm => hdisj _ hm ?_
      have : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
        wnf_omega
      omega
    rw [hpres]
    exact him₀ i (by rw [c0ImemWords_length]; omega)
  · have hidx : i - 641 < 84 := by omega
    have hget := congrArg (fun l => l[i - 641]?) hroWords
    rw [List.getElem?_eq_getElem (by rw [readImemWords_length]; exact hidx),
        List.getElem?_eq_getElem (by rw [c0RodataWords_length]; exact hidx),
        Option.some.injEq, readImemWords_getElem _ _ hidx] at hget
    have hbase : c0RodataBase.toNat / 4 = 641 := by decide
    rw [hbase, show 641 + (i - 641) = i by omega] at hget
    rw [hget]
    unfold imemWordsOfImage
    change _ = (c0TextWords ++ c0RodataWords)[i]'(by
      rw [List.length_append, c0TextWords_length, c0RodataWords_length]; omega)
    rw [List.getElem_append_right (by rw [c0TextWords_length]; omega)]
    simp [c0TextWords_length]

/-! ## 4. `ToExpr`-Free Alignment & Separation-Memory Word/Halfword Accessors -/

theorem isAligned_W32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  simp only [isAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem isAligned_W16_of_mod2 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  simp only [isAligned, Bool.not_eq_true', BitVec.getLsbD, Nat.testBit_zero,
    decide_eq_false_iff_not]
  omega

private theorem u32ToLEBytes_eq_toBytes (w : BitVec 32) :
    u32ToLEBytes w = (UInt32.ofBitVec w).toBytes := by
  simp only [UInt32.toBytes]
  have h4 := Int.toBytes_ofBytes_all (u32ToLEBytes w)
  have hof : Int.ofBytes (u32ToLEBytes w) = (w.toNat : Int) := by
    have h0 : w.toNat =
        (w.extractLsb' 0 8).toNat +
        256 * ((w.extractLsb' 8 8).toNat +
        256 * ((w.extractLsb' 16 8).toNat +
        256 * (w.extractLsb' 24 8).toNat)) := by
      have := w.isLt
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have h0I : (w.toNat : Int) =
        ((w.extractLsb' 0 8).toNat : Int) +
        256 * (((w.extractLsb' 8 8).toNat : Int) +
        256 * (((w.extractLsb' 16 8).toNat : Int) +
        256 * ((w.extractLsb' 24 8).toNat : Int))) := by omega
    dsimp only [u32ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat, UInt8.ofBitVec]
    omega
  have heq : (UInt32.ofBitVec w).toBitVec.toInt.take 32 = (w.toNat : Int) := by
    have hlt := w.isLt
    unfold Int.take
    rw [UInt32.toBitVec_ofBitVec, BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    split <;> omega
  rw [← Int.toBytes_emod, show 8 * 4 = 32 from rfl, heq, ← hof]
  exact h4.symm

/-- Split `Eq ((words32ToBytes ws).At base)` at word index `i < ws.length` into
`prefix ⋆ cell[i] ⋆ suffix`. -/
theorem words32_At_split (ws : List (BitVec 32)) (base : BitVec 32) {i : Nat}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes ws).At base) =
      Eq ((words32ToBytes (ws.take i)).At base) ⋆
      (Eq ((UInt32.ofBitVec ws[i]).At (base + BitVec.ofNat 32 (4 * i))) ⋆
       Eq ((words32ToBytes (ws.drop (i + 1))).At (base + BitVec.ofNat 32 (4 * (i + 1))))) := by
  have hdec : ws = ws.take i ++ ([ws[i]] ++ ws.drop (i + 1)) := by
    have h1 := (List.take_append_drop i ws).symm
    have h2 : ws.drop i = ws[i] :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    simpa only [List.singleton_append] using h1
  have hlen1 : (words32ToBytes (ws.take i)).length = 4 * i := by
    rw [words32ToBytes_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlen2 : (words32ToBytes ([ws[i]] ++ ws.drop (i + 1))).length =
      4 * (ws.length - i) := by
    rw [words32ToBytes_length, List.length_append, List.length_singleton, List.length_drop]
    omega
  have hcell : words32ToBytes [ws[i]] = (UInt32.ofBitVec ws[i]).toBytes := by
    simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]
  have haddr : base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4 =
      base + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
  have hbytes : words32ToBytes ws =
      words32ToBytes (ws.take i) ++ (words32ToBytes [ws[i]] ++ words32ToBytes (ws.drop (i + 1))) :=
        by
    conv => lhs; rw [hdec]
    rw [words32ToBytes_append, words32ToBytes_append]
  rw [hbytes, Mem.At_append_sep _ _ base (by
      rw [List.length_append, hlen1, words32ToBytes_length,
        words32ToBytes_length, List.length_singleton, List.length_drop]; omega),
    hlen1,
    Mem.At_append_sep _ _ (base + BitVec.ofNat 32 (4 * i)) (by
      rw [words32ToBytes_length, words32ToBytes_length,
        List.length_singleton, List.length_drop]; omega),
    hcell, UInt32.toBytes_length, haddr]
  rfl

/-- Re-join `prefix ⋆ cell'[i] ⋆ suffix` into `Eq ((words32ToBytes (ws.set i w')).At base)`. -/
theorem words32_At_set_eq (ws : List (BitVec 32)) (base : BitVec 32) {i : Nat}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) (w' : BitVec 32) :
    Eq ((words32ToBytes (ws.take i)).At base) ⋆
    (Eq ((UInt32.ofBitVec w').At (base + BitVec.ofNat 32 (4 * i))) ⋆
     Eq ((words32ToBytes (ws.drop (i + 1))).At (base + BitVec.ofNat 32 (4 * (i + 1))))) =
      Eq ((words32ToBytes (ws.set i w')).At base) := by
  have hlen : (ws.set i w').length = ws.length := List.length_set
  have hsp := words32_At_split (ws.set i w') base (i := i) (by omega) (by omega)
  have htake : (ws.set i w').take i = ws.take i := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [List.getElem_take, List.length_take, List.length_set] at hk ⊢
    rw [List.getElem_set_ne (by omega)]
  have hdrop : (ws.set i w').drop (i + 1) = ws.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [List.getElem_drop, List.length_drop, List.length_set] at hk ⊢
    rw [List.getElem_set_ne (by omega)]
  have hget : (ws.set i w')[i]'(by omega) = w' := List.getElem_set_self (by omega)
  rw [htake, hdrop, hget] at hsp
  exact hsp.symm

/-- 32-bit `LW` load directly from a word array region `Eq ((words32ToBytes ws).At base) ⋆ R`. -/
theorem words32_load32_sep {d : MachineData 32} {ws : List (BitVec 32)} {base addr : BitVec 32}
    {i : Nat} {R : Mem 32 → Prop} {ret : BitVec 32 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (haddr : addr = base + BitVec.ofNat 32 (4 * i))
    (hal : isAligned .W32 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At base) ⋆ R) :
    (MachineData.load d addr .W32 ret).All post = (ret ws[i] d).All post := by
  rw [words32_At_split ws base hi hfit] at hmem
  rw [haddr] at hal ⊢
  simpa [UInt32.toBitVec_ofBitVec] using
    load_all_u32_sep (v := UInt32.ofBitVec ws[i]) (by ecancel) hal

/-- 32-bit `SW` store directly into a word array region `Eq ((words32ToBytes ws).At base) ⋆ R`,
updating `ws` to `ws.set i v`. -/
theorem words32_store32_sep_cont {d : MachineData 32} {ws : List (BitVec 32)}
    {base addr v : BitVec 32} {i : Nat} {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (haddr : addr = base + BitVec.ofNat 32 (4 * i))
    (hal : isAligned .W32 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At base) ⋆ R)
    (hk : ∀ dm', (dm' =⋆ Eq ((words32ToBytes (ws.set i v)).At base) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W32) v ret).All post := by
  rw [words32_At_split ws base hi hfit] at hmem
  rw [haddr] at hal ⊢
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec ws[i]) (by ecancel) hal fun dm' hdm' => ?_
  apply hk dm'
  rw [← words32_At_set_eq ws base hi hfit v]
  ecancel

/-- 16-bit halfword extracted at halfword index `j < 2 * ws.length` from 32-bit word list `ws`. -/
def words32GetHalf (ws : List (BitVec 32)) (j : Nat) (hj : j < 2 * ws.length) : BitVec 16 :=
  let w := ws[j / 2]'(by omega)
  if j % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

/-- Update 16-bit halfword at index `j < 2 * ws.length` inside 32-bit word list `ws`. -/
def words32SetHalf (ws : List (BitVec 32)) (j : Nat) (v : BitVec 16) : List (BitVec 32) :=
  let w := ws.getD (j / 2) 0#32
  let w' := if j % 2 = 0 then w.extractLsb' 16 16 ++ v else v ++ w.extractLsb' 0 16
  ws.set (j / 2) w'

/-- 16-bit `LH`/`LHU` load directly from a 32-bit word array region via `u32_At_eq_u16_sep`. -/
theorem words32_load16_sep {d : MachineData 32} {ws : List (BitVec 32)} {base addr : BitVec 32}
    {j : Nat} {R : Mem 32 → Prop} {ret : BitVec 16 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hj : j < 2 * ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (haddr : addr = base + BitVec.ofNat 32 (2 * j))
    (hal : isAligned .W16 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At base) ⋆ R) :
    (MachineData.load d addr .W16 ret).All post =
      (ret (words32GetHalf ws j hj) d).All post := by
  have hi : j / 2 < ws.length := by omega
  rw [words32_At_split ws base hi hfit, u32_At_eq_u16_sep] at hmem
  unfold words32GetHalf
  dsimp only
  by_cases hev : j % 2 = 0
  · have ha : addr = base + BitVec.ofNat 32 (4 * (j / 2)) := by
      rw [haddr]; congr 2; omega
    rw [ite_eq_left hev]
    rw [ha] at hal ⊢
    simpa [UInt16.toBitVec_ofBitVec, UInt32.toBitVec_ofBitVec] using
      load_all_u16_sep (v := UInt16.ofBitVec ((ws[j / 2]'hi).extractLsb' 0 16)) (by ecancel) hal
  · have ha : addr = base + BitVec.ofNat 32 (4 * (j / 2)) + 2#32 := by
      rw [haddr, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [ite_eq_right hev]
    rw [ha] at hal ⊢
    simpa [UInt16.toBitVec_ofBitVec, UInt32.toBitVec_ofBitVec] using
      load_all_u16_sep (v := UInt16.ofBitVec ((ws[j / 2]'hi).extractLsb' 16 16)) (by ecancel) hal

private theorem extractLsb_append_lo16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 0 16 = lo := by wnf_bv

private theorem extractLsb_append_hi16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 16 16 = hi := by wnf_bv

/-- 16-bit `SH` store directly into a 32-bit word array region via `u32_At_eq_u16_sep`. -/
theorem words32_store16_sep_cont {d : MachineData 32} {ws : List (BitVec 32)}
    {base addr : BitVec 32} {v : BitVec 16} {j : Nat} {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hj : j < 2 * ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (haddr : addr = base + BitVec.ofNat 32 (2 * j))
    (hal : isAligned .W16 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At base) ⋆ R)
    (hk : ∀ dm', (dm' =⋆ Eq ((words32ToBytes (words32SetHalf ws j v)).At base) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W16) v ret).All post := by
  have hi : j / 2 < ws.length := by omega
  have hgd : ws.getD (j / 2) 0#32 = ws[j / 2]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [words32_At_split ws base hi hfit, u32_At_eq_u16_sep] at hmem
  by_cases hev : j % 2 = 0
  · have ha : addr = base + BitVec.ofNat 32 (4 * (j / 2)) := by
      rw [haddr]; congr 2; omega
    rw [ha] at hal ⊢
    refine store_all_u16_sep_cont (old := UInt16.ofBitVec ((ws[j / 2]'hi).extractLsb' 0 16))
      (by ecancel) hal fun dm' hdm' => ?_
    apply hk dm'
    unfold words32SetHalf
    dsimp only
    rw [hgd, ite_eq_left hev, ← words32_At_set_eq ws base hi hfit, u32_At_eq_u16_sep]
    simp only [extractLsb_append_lo16, extractLsb_append_hi16]
    ecancel
  · have ha : addr = base + BitVec.ofNat 32 (4 * (j / 2)) + 2#32 := by
      rw [haddr, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [ha] at hal ⊢
    refine store_all_u16_sep_cont (old := UInt16.ofBitVec ((ws[j / 2]'hi).extractLsb' 16 16))
      (by ecancel) hal fun dm' hdm' => ?_
    apply hk dm'
    unfold words32SetHalf
    dsimp only
    rw [hgd, ite_eq_right hev, ← words32_At_set_eq ws base hi hfit, u32_At_eq_u16_sep]
    simp only [extractLsb_append_lo16, extractLsb_append_hi16]
    ecancel

/-! ## 5. Universal `x19` / `FIFO3` Dynamic Isolation & `NoFifo3Ops` -/

/-- Pure IO-event predicate asserting `FIFO3` (`fid = 3`, Core 3 GHASH) is never pushed or
popped. -/
def NoFifo3Ops (ops : List BioIoOp) : Prop :=
  ∀ op ∈ ops, ∀ v : BitVec 32, op ≠ .fifoPush ⟨3, by decide⟩ v ∧ op ≠ .fifoPop ⟨3, by decide⟩ v

theorem noFifo3Ops_nil : NoFifo3Ops [] := fun _ h => nomatch h

theorem noFifo3Ops_append {a b : List BioIoOp} (ha : NoFifo3Ops a) (hb : NoFifo3Ops b) :
    NoFifo3Ops (a ++ b) := fun op h v =>
  (List.mem_append.mp h).elim (fun h1 => ha op h1 v) (fun h2 => hb op h2 v)

theorem applyBioIoOps_fifo3_eq {sh : BioSharedState} {ops : List BioIoOp}
    (h : NoFifo3Ops ops) :
    (applyBioIoOps sh ops).fifos.get ⟨3, by decide⟩ = sh.fifos.get ⟨3, by decide⟩ := by
  induction ops generalizing sh with
  | nil => rfl
  | cons op rest ih =>
    have h1 := h op (.head _)
    have hrest : NoFifo3Ops rest := fun o ho => h o (.tail _ ho)
    rw [applyBioIoOps_cons, ih hrest]
    cases op with
    | fifoPush fid v =>
      have hne : fid ≠ ⟨3, by decide⟩ := fun he => (h1 v).1 (by rw [he])
      simpa [applyBioIoOp] using Vec4.get_set_of_ne sh.fifos hne _
    | fifoPop fid v =>
      have hne : fid ≠ ⟨3, by decide⟩ := fun he => (h1 v).2 (by rw [he])
      simpa [applyBioIoOp] using Vec4.get_set_of_ne sh.fifos hne _
    | evSet _ | evClr _ | evWait _ _ | clkRead _ | halt => rfl

/-- Any `CoreIoExec` emitting `NoFifo3Ops` leaves `FIFO3` (`Core 3 GHASH`) untouched. -/
theorem CoreIoExec.fifo3_preserved {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs) (hno : NoFifo3Ops ops) :
    sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ := by
  rw [h.comm_eq.1, applyBioIoOps_fifo3_eq hno]

/-- Decidable check that a decoded RV32IM operation never references `x19` (`FIFO3`). -/
def noX19Op (op : Operation) : Bool :=
  decide ((opSrcRegs op).1 ≠ some .x19) &&
  decide ((opSrcRegs op).2 ≠ some .x19) &&
  decide (opArchRd op ≠ some .x19)

private theorem popMaskedFifos_get3_eq (sh : BioSharedState) (m : BitVec 4)
    (h3 : m.getLsbD 3 = false) :
    (popMaskedFifos sh m).fifos.get ⟨3, by decide⟩ = sh.fifos.get ⟨3, by decide⟩ := by
  unfold popMaskedFifos
  dsimp only
  rw [h3]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hstep : ∀ (fs : Vec4 BioFifo) (fid : FifoId), fid ≠ ⟨3, by decide⟩ →
      (if m.getLsbD fid.val then fs.set fid (fs.get fid).pop.2 else fs).get ⟨3, by decide⟩ =
        fs.get ⟨3, by decide⟩ := fun fs fid hne => by
    split
    · exact Vec4.get_set_of_ne fs hne _
    · rfl
  rw [hstep _ ⟨2, by decide⟩ (by decide), hstep _ ⟨1, by decide⟩ (by decide),
    hstep _ ⟨0, by decide⟩ (by decide)]

/-- Dynamic 1-step `FIFO3` isolation for any well-formed `noX19Op` instruction:
`stepCore` leaves `shared.fifos.get 3` identical and NEVER blocks on `FIFO3`. -/
theorem stepCore_fifo3_isolated_of_noX19Op {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hno : noX19Op d.instr.op = true) :
    let r := stepCore cid c sh env
    r.2.1.fifos.get ⟨3, by decide⟩ = sh.fifos.get ⟨3, by decide⟩ ∧
    r.2.2 ≠ .blocked (.fifoEmpty ⟨3, by decide⟩) ∧
    r.2.2 ≠ .blocked (.fifoFull ⟨3, by decide⟩) := by
  simp only [noX19Op, Bool.and_eq_true, decide_eq_true_eq] at hno
  obtain ⟨⟨hs1, hs2⟩, hrd⟩ := hno
  have hbit3 : (archFifoRdMask d.instr.op).getLsbD 3 = false := by
    have hreg : ∀ x : Reg, x ≠ .x19 → (fifoMaskOfReg x).getLsbD 3 = false := fun x hx => by
      cases x <;> first | rfl | exact absurd rfl hx
    unfold archFifoRdMask
    dsimp only
    rw [BitVec.getLsbD_or]
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · rfl
    · rename_i r2; rw [hreg r2 (fun h => hs2 (by rw [h2, h]))]; rfl
    · rename_i r1; rw [hreg r1 (fun h => hs1 (by rw [h1, h]))]; rfl
    · rename_i r1 r2
      rw [hreg r1 (fun h => hs1 (by rw [h1, h])), hreg r2 (fun h => hs2 (by rw [h2, h]))]; rfl
  have hpop3 := popMaskedFifos_get3_eq sh (archFifoRdMask d.instr.op) hbit3
  have hneEmpty : checkArchReadBlock c sh d.instr.op ≠ some (.fifoEmpty ⟨3, by decide⟩) := by
    unfold checkArchReadBlock
    cases hfe : firstEmptyFifo sh (archFifoRdMask d.instr.op) with
    | some fid =>
      intro heq
      have hf3 : fid = ⟨3, by decide⟩ := by cases heq; rfl
      subst hf3
      unfold firstEmptyFifo at hfe
      simp only [hbit3, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfe
      repeat (split at hfe <;> try cases hfe)
    | none =>
      dsimp only
      split <;> intro h <;> cases h
  have hEffFifo : ∀ s eff st' sh', evalBioEffects cid s eff = some (st', sh') →
      sh'.fifos = s.fifos := by
    intro s eff
    induction eff generalizing s with
    | done _ => intro _ _ h; cases h; rfl
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact fun _ _ h => ih () s _ _ h
    | nonmem_load _ _ _ _ ih => exact fun _ _ h => ih _ _ s _ _ h
    | nonmem_store _ _ _ _ ih =>
      intro _ _ h
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at h
      have hbm : ∀ s' a w strb, (bioWriteMasked cid s' a w strb).fifos = s'.fifos :=
        fun s' a _ _ => by cases hr : routeAddr s'.filter a <;> simp [bioWriteMasked, hr]
      split at h <;> try split at h
      all_goals exact (ih _ _ _ _ h).trans (hbm ..)
    | _ => intro _ _ h; cases h
  have hDpFifo : ∀ s er pc op sz rd? res,
      execBioDatapathOp cid s er pc op sz rd? = some res → res.2.2.fifos = s.fifos := by
    intro s er pc op sz rd? res hdp
    unfold execBioDatapathOp at hdp
    dsimp only at hdp
    cases heff : evalBioEffects cid s _ with
    | some p => rw [heff] at hdp; cases hdp; exact hEffFifo _ _ _ _ heff
    | none =>
      rw [heff] at hdp
      have hbm : ∀ s' a w strb, (bioWriteMasked cid s' a w strb).fifos = s'.fifos :=
        fun s' a _ _ => by cases hr : routeAddr s'.filter a <;> simp [bioWriteMasked, hr]
      cases op <;> simp [execMisalignedFallback, bioWriteHalf, bioWriteWord32] at hdp
      all_goals (rcases hdp with ⟨_, _, rfl⟩; simp [hbm])
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf]
  unfold stepCoreCleanOp
  cases hrb : checkArchReadBlock c sh d.instr.op with
  | some br =>
    have hbrNe : br ≠ .fifoEmpty ⟨3, by decide⟩ := fun h => hneEmpty (by rw [hrb, h])
    have hbrNotFull : br ≠ .fifoFull ⟨3, by decide⟩ := by
      unfold checkArchReadBlock at hrb
      cases hfe : firstEmptyFifo sh (archFifoRdMask d.instr.op) with
      | some fid => rw [hfe] at hrb; cases hrb; intro h; cases h
      | none => rw [hfe] at hrb; dsimp only at hrb; split at hrb <;> cases hrb; intro h; cases h
    exact ⟨rfl, fun h => hbrNe (by cases h; rfl), fun h => hbrNotFull (by cases h; rfl)⟩
  | none =>
    dsimp only
    cases hdp : execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => exact ⟨rfl, (fun h => by cases h), (fun h => by cases h)⟩
    | some res =>
      rcases res with ⟨nextPc, wbVal?, shM⟩
      have hshM : shM.fifos.get ⟨3, by decide⟩ = sh.fifos.get ⟨3, by decide⟩ := by
        rw [hDpFifo _ _ _ _ _ _ _ hdp, hpop3]
      cases hRd : opArchRd d.instr.op with
      | none => exact ⟨hshM, (fun h => by cases h), (fun h => by cases h)⟩
      | some rd =>
        have hrd19 : rd ≠ .x19 := fun h => hrd (by rw [hRd, h])
        cases wbVal? with
        | none => exact ⟨hshM, (fun h => by cases h), (fun h => by cases h)⟩
        | some wdata =>
          dsimp only
          have hcw : checkWriteBlock shM env rd ≠ some (.fifoFull ⟨3, by decide⟩) := by
            cases rd <;> first
              | exact absurd rfl hrd19
              | (dsimp only [checkWriteBlock]; (try split) <;> simp)
          have hcwE : checkWriteBlock shM env rd ≠ some (.fifoEmpty ⟨3, by decide⟩) := by
            cases rd <;> (dsimp only [checkWriteBlock]; (try split) <;> simp)
          have hdw : (applyDeviceWrite c shM rd wdata).2.fifos.get ⟨3, by decide⟩ =
              shM.fifos.get ⟨3, by decide⟩ := by
            cases rd <;> first
              | exact absurd rfl hrd19
              | rfl
              | (simp [applyDeviceWrite, Vec4.get_set_of_ne _ (by decide)])
          cases hcb : checkWriteBlock shM env rd with
          | none =>
            exact ⟨by rw [hdw, hshM], (fun h => by cases h), (fun h => by cases h)⟩
          | some br =>
            dsimp only
            split
            · exact ⟨hshM, (fun h => by cases h), (fun h => by cases h)⟩
            · exact ⟨rfl, (fun h => hcwE (by rw [hcb]; cases h; rfl)),
                (fun h => hcw (by rw [hcb]; cases h; rfl))⟩

/-- Check that every instruction in a single `≤ 64`-halfword executable chunk decodes to a
well-formed `noX19Op` BIO instruction. -/
def checkBioNoX19Chunk : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    if lo.toNat % 4 == 3 then false
    else match bioDecode lo (0#16 ++ lo) with
      | some d => bioWellFormedInstr d && noX19Op d.instr.op
      | none => false
  | lo :: hi :: rest =>
    if lo.toNat % 4 == 3 then
      match bioDecode lo (hi ++ lo) with
      | some d => bioWellFormedInstr d && noX19Op d.instr.op && checkBioNoX19Chunk rest
      | none => false
    else
      match bioDecode lo (0#16 ++ lo) with
      | some d => bioWellFormedInstr d && noX19Op d.instr.op && checkBioNoX19Chunk (hi :: rest)
      | none => false

theorem c0_all_exec_chunks_noX19Op :
    k4_mlkem3_768_prod_c0.execChunks.all checkBioNoX19Chunk = true := by decide

/-! ## 6. Plantard & Twiddle BitVec-to-Nat Bridges (`MlKemPlantardMath` / `MlKemNttMath`) -/

/-- Exact equivalence between RV32M `mul` + `mulhu` with `Q = 3329` and `plantardU mlkemQ`. -/
theorem rvMulhu_plantardU (a zu : BitVec 32) :
    rvMulhu (a * zu) c0Q = BitVec.ofNat 32 (plantardU mlkemQ a.toNat zu.toNat) := by
  apply BitVec.eq_of_toNat_eq
  unfold rvMulhu plantardU c0Q mlkemQ
  have hmod : a.toNat * zu.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hlt : ((a.toNat * zu.toNat) % 2 ^ 32 * 3329) / 2 ^ 32 < 2 ^ 32 := by omega
  have hprod : (a.toNat * zu.toNat % 2 ^ 32) * 3329 < 2 ^ 64 := by omega
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat * zu.toNat % 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 3329 < 2 ^ 64), Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hlt]

theorem c0Rodata_consts :
    c0RodataWords[0]'(by decide) = c0Q ∧
    c0RodataWords[1]'(by decide) = c0QInv ∧
    c0RodataWords[2]'(by decide) = c0ZOne ∧
    c0RodataWords[3]'(by decide) = c0ZUnscale ∧
    c0RodataWords[4]'(by decide) = c0ZScale1888 ∧
    c0RodataWords[6]'(by decide) = c0ZZ0Scale1888 ∧
    c0RodataWords[7]'(by decide) = c0QQ7 ∧
    c0RodataWords[8]'(by decide) = c0ZOne ∧
    c0RodataWords[9]'(by decide) = c0ZOne ∧
    c0RodataWords[10]'(by decide) = c0CbdMask := by
  decide

/-- Every halfword `ZETAS_UP[i]` (`i < 128`, at `.rodata` halfword offset `24 + i`, byte offset
`48 + 2*i`) equals `(Q - (nttRootQ Q ζ i * 2^32) % Q) % Q`. -/
theorem c0ZetasUp_exact (i : Fin 128) :
    words32GetHalf c0RodataWords (24 + i.val) (by rw [c0RodataWords_length]; omega) =
      BitVec.ofNat 16 ((mlkemQ - (nttRootQ mlkemQ mlkemZeta i.val * 2 ^ 32) % mlkemQ) % mlkemQ) :=
        by
  revert i
  decide +kernel

/-- Multiplying `ZETAS_UP[i]` by `QINV32_POS` yields
`makePlantardZu mlkemQ mlkemQInv32 (nttRootQ ...)`. -/
theorem c0ZetasUp_mul_qinv (i : Fin 128) :
    (words32GetHalf c0RodataWords (24 +
      i.val) (by rw [c0RodataWords_length]; omega)).zeroExtend 32 *
      c0QInv =
      BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (nttRootQ mlkemQ mlkemZeta i.val)) := by
  revert i
  decide +kernel

/-- `.L_bm_pair` twiddle computation for all 128 pairs:
`ZETAS_UP[64 + idx/2] * QINV` (even `idx`) and `- (ZETAS_UP[64 + idx/2] * QINV) + 1` (odd `idx`)
equals `makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx)`. -/
theorem c0Basemul_zu_exact (idx : Fin 128) :
    let raw :=
      (words32GetHalf c0RodataWords (88 + idx.val / 2)
        (by rw [c0RodataWords_length]; omega)).zeroExtend 32 * c0QInv
    (if idx.val % 2 = 0 then raw else 0#32 - raw + 1#32) =
      BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx.val)) := by
  revert idx
  decide +kernel

theorem c0ZOne_eq : c0ZOne.toNat = makePlantardZu mlkemQ mlkemQInv32 1 := by decide
theorem c0ZUnscale_eq : c0ZUnscale.toNat = makePlantardZu mlkemQ mlkemQInv32 1976 := by decide
theorem c0ZScale1888_eq :
    c0ZScale1888.toNat = makePlantardZu mlkemQ mlkemQInv32 1888 := by decide
theorem c0ZZ0Scale1888_eq :
    c0ZZ0Scale1888.toNat = makePlantardZu mlkemQ mlkemQInv32 1932 := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
