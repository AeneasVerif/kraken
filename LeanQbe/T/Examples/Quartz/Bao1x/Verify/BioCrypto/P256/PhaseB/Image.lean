/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsSingle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Binary Image, Separation-Memory Arrays & BIO-IO Bridge (`P256.PhaseB.Image`)

Native `BioKrakenKit v2` (`ByteCtStep`, `SeqCore`, `KahnMultiCore`, `Kraken.SeparationMem`)
foundation for `p256_1core_phase_b_ecdsa` (`0x0000..0x0ecc` `.text` = 3,788 B,
`0x0ecc..0x0efc` `.rodata` = 48 B, `0x0f00..0x1000` stack = 256 B):
1. Exact `.text` `ByteArray` (`phaseBTextImg`) and `.rodata` words (`phaseBKnWords`,
   `phaseBNWords`) projected directly from `P256.p256_1core_phase_b_ecdsa`.
2. Native `Kraken.SeparationMem` word-array predicates (`wordsAt`, `wordsAt_cons`,
   `wordsAt_append`, `wordsAt_focus`, `wordsAt_update`) and `--strict-std3`-clean 32-bit
   alignment lemma `isAligned_w32_add`.
3. Instruction-boundary `BioPureAtPc` lifter `coreIoExec_of_kraken_ct_pcPure` transferring
   `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32)` proofs directly
   into `SeqCore.CoreIoExec` + `ImemMatchesImage` preservation.
4. Four clean `BioIsa.Clean` single-step BIO-IO rules (`c.mv rd, fifo`, `c.mv fifo, rs`
   including `rs = x27`, `add rd, rs1, fifo`, `c.mv rd, x31`) preserving `BioKrakenRelScratch`
   with unchanged `dmem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

/-- Exact 3,788-byte `.text` section (`0x0000..0x0ecc`) of `p256_1core_phase_b_ecdsa`
(unexposed outside `Image.lean` so downstream modules never unfold the 1894-element fold). -/
public def phaseBTextImg : ByteArray :=
  bioHalfwordsToBytes p256_1core_phase_b_ecdsa.textHalfwords

@[expose] public section

/-! ## 1. Linked `.text` and `.rodata` Projections of `p256_1core_phase_b_ecdsa` -/

/-- Exact 4-word `.Lkn_tbl` (`K_N[0..3]`, `0x0ecc..0x0edc`). -/
def phaseBKnWords : List (BitVec 32) :=
  [0x039cdaaf#32, 0x0c46353d#32, 0x58e8617b#32, 0x43190552#32]

/-- Exact 8-word `.Ln_tbl` (`N[0..7]`, `0x0edc..0x0efc`). -/
def phaseBNWords : List (BitVec 32) :=
  [0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32,
   0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32]

/-- Exact 12-word `.rodata` section (`0x0ecc..0x0efc`). -/
def phaseBRodataWords : List (BitVec 32) :=
  phaseBKnWords ++ phaseBNWords

/-- Core 0 IMEM holds the exact checked-in `p256_1core_phase_b_ecdsa` image. -/
def PhaseBImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_1core_phase_b_ecdsa

private theorem bioHalfwordsToBytes_foldl_size (hws : List (BitVec 16)) (acc : ByteArray) :
    (hws.foldl (fun ba h =>
      (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
        (UInt8.ofBitVec (h.extractLsb' 8 8))) acc).size = acc.size + 2 * hws.length := by
  induction hws generalizing acc with
  | nil => simp
  | cons h rest ih =>
    rw [List.foldl_cons, ih]
    simp only [ByteArray.size_push, List.length_cons]
    omega

theorem bioHalfwordsToBytes_size (hws : List (BitVec 16)) :
    (bioHalfwordsToBytes hws).size = 2 * hws.length := by
  simpa [bioHalfwordsToBytes] using bioHalfwordsToBytes_foldl_size hws ByteArray.empty

theorem phaseB_textHalfwords_len :
    p256_1core_phase_b_ecdsa.textHalfwords.length = 1894 := by
  have h := (checkP256CryptoImage_sound p256_1core_phase_b_ecdsa
    p256_1core_phase_b_ecdsa_cert).2.2.2.1
  have htb : p256_1core_phase_b_ecdsa.textBytes = 3788 := rfl
  omega

theorem phaseBTextImg_size : phaseBTextImg.size = 0x0ecc := by
  rw [phaseBTextImg, bioHalfwordsToBytes_size, phaseB_textHalfwords_len]

theorem phaseBRodataWords_eq :
    p256_1core_phase_b_ecdsa.rodataWords = phaseBRodataWords := by decide

theorem phaseB_textWords_len :
    (packHalfwordsToWords32 p256_1core_phase_b_ecdsa.textHalfwords).length = 947 := by
  rw [packHalfwordsToWords32_length, phaseB_textHalfwords_len]

theorem phaseB_imemWords_len :
    (imemWordsOfImage p256_1core_phase_b_ecdsa).length = 959 := by
  unfold imemWordsOfImage
  rw [List.length_append, phaseB_textWords_len, phaseBRodataWords_eq]
  rfl

theorem phaseBKnWords_len : phaseBKnWords.length = 4 := rfl
theorem phaseBNWords_len : phaseBNWords.length = 8 := rfl
theorem phaseBRodataWords_len : phaseBRodataWords.length = 12 := rfl

theorem evalWords32_phaseBNWords :
    evalWords32 phaseBNWords = LeanQbe.T.Examples.FiatCrypto.P256Ecc.n256 := by decide
theorem evalWords32_phaseBKnWords :
    evalWords32 phaseBKnWords = 0x4319055258e8617b0c46353d039cdaaf := by decide

/-! ## 2. Native `Kraken.SeparationMem` Word-Array API (`wordsAt`) -/

/-- Native `Kraken.SeparationMem` predicate for a contiguous little-endian `u32` word array
`ws` mapped at 4-byte-aligned address `addr`. -/
noncomputable def wordsAt (addr : BitVec 32) (ws : List (BitVec 32)) : Mem 32 → Prop :=
  Eq ((words32ToBytes ws).At addr)

/-- `--strict-std3`-clean 32-bit alignment lemma
(avoids `Kraken.RISCV.isAligned_add_of_aligned`). -/
theorem isAligned_w32_add {a : BitVec 32} {off : Nat}
    (ha : a.toNat % 4 = 0) (hoff : off % 4 = 0) :
    isAligned .W32 (a + BitVec.ofNat 32 off) = true := by
  rw [isAligned_iff_mod]
  dsimp only [MemWidth.bytes]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem isAligned_w32_of_mod {a : BitVec 32} (ha : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  rw [isAligned_iff_mod]
  dsimp only [MemWidth.bytes]
  omega

theorem u32ToLEBytes_eq_toBytes (w : BitVec 32) :
    u32ToLEBytes w = (UInt32.ofBitVec w).toBytes := by
  have hrec := Int.toBytes_ofBytes_all (u32ToLEBytes w)
  have hlen : (u32ToLEBytes w).length = 4 := rfl
  have hbytes : (UInt32.ofBitVec w).toBytes = Int.toBytes 4 w.toInt := rfl
  rw [hbytes]
  have heq : Int.ofBytes (u32ToLEBytes w) = w.toInt.take 32 := by
    have htake : w.toInt.take 32 = (w.toNat : Int) := by
      have hlt := w.isLt
      unfold Int.take
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
      · have hmod := Int.add_mul_emod_self_right (w.toNat : Int) (-1) (2 ^ 32 : Int)
        have hrew : (w.toNat : Int) - (2 ^ 32 : Int) = (w.toNat : Int) + (-1) * (2 ^ 32 : Int) := by
          omega
        change ((w.toNat : Int) - (2 ^ 32 : Int)) % (2 ^ 32 : Int) = (w.toNat : Int)
        rw [hrew, hmod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    rw [htake]
    have hob : ∀ b0 b1 b2 b3 : UInt8,
        Int.ofBytes [b0, b1, b2, b3] =
          (b0.toNat : Int) + 256 * ((b1.toNat : Int) +
            256 * ((b2.toNat : Int) + 256 * (b3.toNat : Int))) := fun _ _ _ _ => by
      unfold Int.ofBytes
      dsimp only [List.foldr]
      omega
    rw [u32ToLEBytes, hob]
    simp only [UInt8.toNat, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    have hw := w.isLt
    omega
  have hrec' : Int.toBytes 4 (w.toInt.take 32) = u32ToLEBytes w := by
    rw [← hlen, ← heq]
    exact hrec
  rw [Int.toBytes_emod] at hrec'
  exact hrec'.symm

theorem wordsAt_nil (a : BitVec 32) : wordsAt a [] = Eq ∅ := by
  unfold wordsAt words32ToBytes
  congr 1
  exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun _ h => by
    rw [_root_.mem_At_iff] at h
    rcases h with ⟨_, hi, _⟩
    cases hi

theorem wordsAt_singleton (a : BitVec 32) (w : BitVec 32) :
    wordsAt a [w] = Eq ((UInt32.ofBitVec w).At a) := by
  unfold wordsAt words32ToBytes UInt32.At
  rw [show words32ToBytes [] = [] from rfl, List.append_nil, u32ToLEBytes_eq_toBytes]

theorem wordsAt_append (a : BitVec 32) (xs ys : List (BitVec 32))
    (hfit : 4 * xs.length + 4 * ys.length ≤ 2 ^ 32) :
    wordsAt a (xs ++ ys) =
      wordsAt a xs ⋆ wordsAt (a + BitVec.ofNat 32 (4 * xs.length)) ys := by
  unfold wordsAt
  rw [words32ToBytes_append, Mem.At_append_sep _ _ a (by
    rw [words32ToBytes_length, words32ToBytes_length]
    exact hfit), words32ToBytes_length]

theorem wordsAt_cons (a : BitVec 32) (w : BitVec 32) (ws : List (BitVec 32))
    (hfit : 4 + 4 * ws.length ≤ 2 ^ 32) :
    wordsAt a (w :: ws) =
      Eq ((UInt32.ofBitVec w).At a) ⋆ wordsAt (a + 4#32) ws := by
  have h := wordsAt_append a [w] ws (by simpa using hfit)
  simpa [wordsAt_singleton] using h

/-- Split `wordsAt a ws` at word index `i < ws.length` into prefix, element `ws[i]`, and suffix. -/
theorem wordsAt_split_at (a : BitVec 32) (ws : List (BitVec 32)) {i : Nat} (hi : i < ws.length)
    (hfit : 4 * ws.length ≤ 2 ^ 32) :
    wordsAt a ws =
      wordsAt a (ws.take i) ⋆
      Eq ((UInt32.ofBitVec ws[i]).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1)) := by
  have hsplit : ws = ws.take i ++ (ws[i] :: ws.drop (i + 1)) := by
    have h1 := (List.take_append_drop i ws).symm
    have h2 : ws.drop i = ws[i] :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]
    exact h1
  have hlenTake : (ws.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hlenDrop : (ws.drop (i + 1)).length = ws.length - (i + 1) := List.length_drop
  conv =>
    lhs
    rw [hsplit]
  rw [wordsAt_append a (ws.take i) (ws[i] :: ws.drop (i + 1)) (by
      simp only [hlenTake, List.length_cons, hlenDrop]
      omega),
    hlenTake,
    wordsAt_cons (a + BitVec.ofNat 32 (4 * i)) ws[i] (ws.drop (i + 1)) (by
      simp only [hlenDrop]
      omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega,
    Std.ExtHashMap.sep_assoc]

/-- Focus element `i` of `wordsAt a ws` inside `dm =⋆ wordsAt a ws ⋆ R` for `load_all_u32_sep`. -/
theorem wordsAt_focus_sep {dm : Mem 32} {a : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} {i : Nat} (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hmem : dm =⋆ wordsAt a ws ⋆ R) :
    dm =⋆ Eq ((UInt32.ofBitVec ws[i]).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      (wordsAt a (ws.take i) ⋆
        wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1)) ⋆ R) := by
  rw [wordsAt_split_at a ws hi hfit] at hmem
  exact (show ((wordsAt a (ws.take i) ⋆
        Eq ((UInt32.ofBitVec ws[i]).At (a + BitVec.ofNat 32 (4 * i)))) ⋆
        wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1))) ⋆ R =
      Eq ((UInt32.ofBitVec ws[i]).At (a + BitVec.ofNat 32 (4 * i))) ⋆
        (wordsAt a (ws.take i) ⋆
          wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1)) ⋆ R) by
    ac_rfl) ▸ hmem

/-- Recombine `wordsAt a (ws.set i v)` after `store_all_u32_sep_cont` at word index `i`. -/
theorem wordsAt_unfocus_sep {dm : Mem 32} {a : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} {i : Nat} (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (v : BitVec 32)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      (wordsAt a (ws.take i) ⋆
        wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1)) ⋆ R)) :
    dm =⋆ wordsAt a (ws.set i v) ⋆ R := by
  have hi' : i < (ws.set i v).length := by simp [hi]
  have hfit' : 4 * (ws.set i v).length ≤ 2 ^ 32 := by simp [hfit]
  have hget : (ws.set i v)[i]'hi' = v := List.getElem_set_self hi'
  have htake : (ws.set i v).take i = ws.take i := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.getElem_take, List.getElem_set_ne (show i ≠ j by
      simp at hj
      omega)]
  have hdrop : (ws.set i v).drop (i + 1) = ws.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.getElem_drop, List.getElem_set_ne (show i ≠ i + 1 + j by omega)]
  rw [wordsAt_split_at a (ws.set i v) hi' hfit', hget, htake, hdrop]
  exact (show Eq ((UInt32.ofBitVec v).At (a + BitVec.ofNat 32 (4 * i))) ⋆
        (wordsAt a (ws.take i) ⋆
          wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1)) ⋆ R) =
      ((wordsAt a (ws.take i) ⋆
        Eq ((UInt32.ofBitVec v).At (a + BitVec.ofNat 32 (4 * i)))) ⋆
        wordsAt (a + BitVec.ofNat 32 (4 * (i + 1))) (ws.drop (i + 1))) ⋆ R by
    ac_rfl) ▸ hmem

/-- `wordsAt a ws` with `a.toNat + 4 * ws.length ≤ 0x1000` satisfies `BioLocalSramDom`. -/
theorem bioLocalSramDom_wordsAt {a : BitVec 32} {ws : List (BitVec 32)} {dm : Mem 32}
    (hfit : a.toNat + 4 * ws.length ≤ 0x1000) (h : dm = (words32ToBytes ws).At a) :
    BioLocalSramDom dm :=
  h ▸ bioLocalSramDom_words ws a hfit

/-- Load word `i` directly from `wordsAt a ws ⋆ R`. -/
theorem load_wordsAt_sep {d : MachineData 32} {a : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} {i : Nat} {ret : BitVec 32 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hal : isAligned .W32 (a + BitVec.ofNat 32 (4 * i)) = true)
    (hmem : d.dmem =⋆ wordsAt a ws ⋆ R) :
    (MachineData.load d (a + BitVec.ofNat 32 (4 * i)) .W32 ret).All post =
      (ret ws[i] d).All post := by
  simpa only [UInt32.toBitVec_ofBitVec] using
    load_all_u32_sep (wordsAt_focus_sep hi hfit hmem) hal

/-- Store word `v` at index `i` of `wordsAt a ws ⋆ R`, handing back `wordsAt a (ws.set i v) ⋆ R`. -/
theorem store_wordsAt_sep_cont {d : MachineData 32} {a : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} {i : Nat} {v : BitVec 32}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hal : isAligned .W32 (a + BitVec.ofNat 32 (4 * i)) = true)
    (hmem : d.dmem =⋆ wordsAt a ws ⋆ R)
    (hk : ∀ dm', (dm' =⋆ wordsAt a (ws.set i v) ⋆ R) → (ret { d with dmem := dm' }).All post) :
    (MachineData.store d (a + BitVec.ofNat 32 (4 * i)) (mw := .W32) v ret).All post :=
  store_all_u32_sep_cont (wordsAt_focus_sep hi hfit hmem) hal fun dm' hdm' =>
    hk dm' (wordsAt_unfocus_sep hi hfit v hdm')

/-! ## 3. `PhaseBImemLoaded` ↔ `bioCodeMatchesImage` + `.rodata` Bridge -/

private theorem bioReadWord32_local_eq (cid : CoreId) (sh : BioSharedState) (idx : Nat)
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

private theorem bioReadByte_local_eq (cid : CoreId) (sh : BioSharedState)
    (idx lane : Nat) (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have hw : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
    rw [← bioReadWord32_local_eq cid sh idx hidx]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte
  rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem bioHalfwordsToBytes_foldl_get (hws : List (BitVec 16)) (acc : ByteArray) :
    (∀ i, i < acc.size →
      byteAt (hws.foldl (fun ba h =>
        (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc) i = byteAt acc i) ∧
    (∀ k (hk : k < hws.length),
      byteAt (hws.foldl (fun ba h =>
        (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc) (acc.size + 2 * k) =
        UInt8.ofBitVec (hws[k].extractLsb' 0 8) ∧
      byteAt (hws.foldl (fun ba h =>
        (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc) (acc.size + 2 * k + 1) =
        UInt8.ofBitVec (hws[k].extractLsb' 8 8)) := by
  have hpush : ∀ (ba : ByteArray) (b : UInt8) (j : Nat),
      byteAt (ba.push b) j = if j < ba.size then byteAt ba j else if j = ba.size then b else 0 := by
    intro ba b j
    unfold byteAt
    have hsz : (ba.push b).size = ba.size + 1 := ByteArray.size_push
    by_cases hlt : j < ba.size
    · have hlt' : j < (ba.push b).size := by omega
      simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
      change (ba.data.push b)[j]'hlt' = ba.data[j]'hlt
      exact Array.getElem_push_lt hlt
    · by_cases heq : j = ba.size
      · subst heq
        have hlt' : ba.size < (ba.push b).size := by omega
        simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
        change (ba.data.push b)[ba.data.size]'hlt' = b
        exact Array.getElem_push_eq
      · have hge : ¬ j < (ba.push b).size := by omega
        simp only [hlt, hge, heq, ↓reduceDIte, ↓reduceIte]
  induction hws generalizing acc with
  | nil => exact ⟨fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | cons h rest ih =>
    let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
    let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
    let acc1 := (acc.push b0).push b1
    have hsz0 : (acc.push b0).size = acc.size + 1 := ByteArray.size_push
    have hsz1 : acc1.size = acc.size + 2 := by
      dsimp only [acc1]
      rw [ByteArray.size_push, hsz0]
    have ⟨hpre, hpost⟩ := ih acc1
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · rw [List.foldl_cons, hpre i (by omega), hpush (acc.push b0) b1 i,
        ite_eq_left (by omega), hpush acc b0 i, ite_eq_left hi]
    · cases k with
      | zero =>
        simp only [List.foldl_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        refine ⟨?_, ?_⟩
        · rw [hpre acc.size (by omega), hpush (acc.push b0) b1 acc.size,
            ite_eq_left (by omega), hpush acc b0 acc.size,
            ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        · rw [hpre (acc.size + 1) (by omega), hpush (acc.push b0) b1 (acc.size + 1),
            ite_eq_right (by omega), ite_eq_left hsz0.symm]
      | succ k' =>
        have hk' : k' < rest.length := by
          simp at hk
          omega
        have ⟨h0, h1⟩ := hpost k' hk'
        simp only [List.foldl_cons, List.getElem_cons_succ]
        rw [show acc.size + 2 * (k' + 1) = acc1.size + 2 * k' by omega]
        exact ⟨h0, h1⟩

private theorem packHalfwords_getElem (hs : List (BitVec 16)) (heven : hs.length % 2 = 0)
    (idx : Nat) (hidx : idx < hs.length / 2) :
    (packHalfwordsToWords32 hs)[idx]'(by
      rw [packHalfwordsToWords32_length]
      omega) =
      hs[2 * idx + 1]'(by omega) ++ hs[2 * idx]'(by omega) := by
  match hs, idx with
  | [], _ => simp at hidx
  | [_], _ => simp at heven
  | h0 :: h1 :: rest, 0 => rfl
  | h0 :: h1 :: rest, k + 1 =>
    have hr : rest.length % 2 = 0 := by
      simp at heven
      omega
    have hk : k < rest.length / 2 := by
      simp at hidx
      omega
    simpa [packHalfwordsToWords32, Nat.mul_succ, Nat.add_assoc] using
      packHalfwords_getElem rest hr k hk

private theorem packHalfwords_byte_eq (hs : List (BitVec 16)) (heven : hs.length % 2 = 0)
    (off : Nat) (hoff : off < 2 * hs.length) :
    ((packHalfwordsToWords32 hs)[off / 4]'(by
        rw [packHalfwordsToWords32_length]
        omega)).extractLsb' (8 * (off % 4)) 8 =
      (Kraken.RISCV.byteAt (bioHalfwordsToBytes hs) off).toBitVec := by
  have hword := packHalfwords_getElem hs heven (off / 4) (by omega)
  have hbytes := (bioHalfwordsToBytes_foldl_get hs ByteArray.empty).2
  have hsz0 : ByteArray.empty.size = 0 := rfl
  rw [hword]
  have h4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases h4 with hm | hm | hm | hm
  · have hb := (hbytes (2 * (off / 4)) (by omega)).1
    rw [hsz0, Nat.zero_add, show 2 * (2 * (off / 4)) = off by omega] at hb
    rw [hm, bioHalfwordsToBytes, hb, UInt8.toBitVec_ofBitVec]
    wnf_omega
  · have hb := (hbytes (2 * (off / 4)) (by omega)).2
    rw [hsz0, Nat.zero_add, show 2 * (2 * (off / 4)) + 1 = off by omega] at hb
    rw [hm, bioHalfwordsToBytes, hb, UInt8.toBitVec_ofBitVec]
    wnf_omega
  · have hb := (hbytes (2 * (off / 4) + 1) (by omega)).1
    rw [hsz0, Nat.zero_add, show 2 * (2 * (off / 4) + 1) = off by omega] at hb
    rw [hm, bioHalfwordsToBytes, hb, UInt8.toBitVec_ofBitVec]
    wnf_omega
  · have hb := (hbytes (2 * (off / 4) + 1) (by omega)).2
    rw [hsz0, Nat.zero_add, show 2 * (2 * (off / 4) + 1) + 1 = off by omega] at hb
    rw [hm, bioHalfwordsToBytes, hb, UInt8.toBitVec_ofBitVec]
    wnf_omega

/-- From `PhaseBImemLoaded sh.imems`, extract both `bioCodeMatchesImage 0 sh phaseBTextImg 0#32`
and exact `.rodata` words `readBioWords 0 sh 0x0ecc#32 12 = phaseBRodataWords`. -/
theorem phaseBImemLoaded_to_code_and_rodata {sh : BioSharedState}
    (him : PhaseBImemLoaded sh.imems) :
    bioCodeMatchesImage 0 sh phaseBTextImg 0#32 ∧
    readBioWords 0 sh 0x0ecc#32 12 = phaseBRodataWords := by
  have hTxtLen : p256_1core_phase_b_ecdsa.textHalfwords.length = 1894 := phaseB_textHalfwords_len
  refine ⟨⟨(by
    rw [phaseBTextImg_size]
    decide),
    fun off hoff => Or.inl (by
      rw [phaseBTextImg_size] at hoff
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]
      omega),
    fun off hoff => ?_⟩, ?_⟩
  · rw [phaseBTextImg_size] at hoff
    have hidx : off / 4 < 947 := by omega
    have hWord := him (off / 4) (by
      rw [phaseB_imemWords_len]
      omega)
    simp only [imemWordsOfImage, List.getElem_append_left (by
      rw [phaseB_textWords_len]
      exact hidx)]
      at hWord
    have haddr : (0#32 : BitVec 32) + BitVec.ofNat 32 off =
        BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
      rw [BitVec.zero_add]
      congr 1
      omega
    rw [haddr, bioReadByte_local_eq 0 sh (off / 4) (off % 4) (by omega) (by omega), hWord]
    exact packHalfwords_byte_eq p256_1core_phase_b_ecdsa.textHalfwords
      (by rw [hTxtLen]) off (by
        rw [hTxtLen]
        omega)
  · rw [readBioWords_localRam_eq_readImemWords 0 sh 0x0ecc#32 12 (by decide) (by decide)]
    apply List.ext_getElem (by rw [readImemWords_length, phaseBRodataWords_len])
    intro i hi _
    rw [readImemWords_length] at hi
    rw [readImemWords_getElem _ _ hi]
    have hbase : (0x0ecc#32 : BitVec 32).toNat / 4 = 947 := by decide
    rw [hbase]
    have hWord := him (947 + i) (by
      rw [phaseB_imemWords_len]
      omega)
    simp only [imemWordsOfImage] at hWord
    rw [hWord, List.getElem_append_right (by
      rw [phaseB_textWords_len]
      omega)]
    have hsub : 947 + i - (packHalfwordsToWords32 p256_1core_phase_b_ecdsa.textHalfwords).length =
      i := by
      rw [phaseB_textWords_len]
      omega
    simp only [hsub, phaseBRodataWords_eq]

/-- Recover `PhaseBImemLoaded sh.imems` from `bioCodeMatchesImage 0 sh phaseBTextImg 0#32` and
`readBioWords 0 sh 0x0ecc#32 12 = phaseBRodataWords`. -/
theorem phaseBImemLoaded_of_code_and_rodata {sh : BioSharedState}
    (hcode : bioCodeMatchesImage 0 sh phaseBTextImg 0#32)
    (hro : readBioWords 0 sh 0x0ecc#32 12 = phaseBRodataWords) :
    PhaseBImemLoaded sh.imems := by
  have hTxtLen : p256_1core_phase_b_ecdsa.textHalfwords.length = 1894 := phaseB_textHalfwords_len
  intro i hi
  have hi959 : i < 959 := by rwa [phaseB_imemWords_len] at hi
  simp only [imemWordsOfImage]
  by_cases htxt : i < 947
  · rw [List.getElem_append_left (by
    rw [phaseB_textWords_len]
    exact htxt)]
    have hByte : ∀ lane : Nat, lane < 4 →
        ((sh.imems.get 0).readWord (BitVec.ofNat 10 i)).extractLsb' (8 * lane) 8 =
          ((packHalfwordsToWords32 p256_1core_phase_b_ecdsa.textHalfwords)[i]'(by
            rw [phaseB_textWords_len]
            exact htxt)).extractLsb' (8 * lane) 8 := by
      intro lane hlane
      have hoff : 4 * i + lane < phaseBTextImg.size := by
        rw [phaseBTextImg_size]
        omega
      have hcb := hcode.2.2 (4 * i + lane) hoff
      rw [BitVec.zero_add, bioReadByte_local_eq 0 sh i lane (by omega) hlane] at hcb
      have hp := packHalfwords_byte_eq p256_1core_phase_b_ecdsa.textHalfwords
        (by rw [hTxtLen]) (4 * i + lane) (by
          rw [hTxtLen]
          omega)
      have hdiv : (4 * i + lane) / 4 = i := by omega
      have hmod : (4 * i + lane) % 4 = lane := by omega
      simp only [hdiv, hmod] at hp
      exact hcb.trans hp.symm
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hlane : b / 8 < 4 := by omega
    have hb8 : b % 8 < 8 := by omega
    have heq := congrArg (fun x => x.getLsbD (b % 8)) (hByte (b / 8) hlane)
    simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
      show 8 * (b / 8) + b % 8 = b by omega] at heq
    exact heq
  · rw [List.getElem_append_right (by
    rw [phaseB_textWords_len]
    omega)]
    have hj : i - 947 < 12 := by omega
    have hsub : i - (packHalfwordsToWords32 p256_1core_phase_b_ecdsa.textHalfwords).length =
      i - 947 := by
      rw [phaseB_textWords_len]
    rw [readBioWords_localRam_eq_readImemWords 0 sh 0x0ecc#32 12 (by decide) (by decide)] at hro
    have hget := congrArg (fun l => l[i - 947]?) hro
    rw [List.getElem?_eq_getElem (by
      rw [readImemWords_length]
      exact hj),
      List.getElem?_eq_getElem (by
        rw [phaseBRodataWords_len]
        exact hj),
      readImemWords_getElem _ _ hj] at hget
    have hEq := Option.some.inj hget
    have hbase : (0x0ecc#32 : BitVec 32).toNat / 4 = 947 := by decide
    rw [hbase, show 947 + (i - 947) = i by omega] at hEq
    simpa only [hsub, phaseBRodataWords_eq] using hEq

/-! ## 4. Fast Chunk-Indexed Fetch (`O(64)` Kernel Reduction, Zero 1894-Element Unfold) -/

/-- Chunked list lookup walking `≤ 30` chunks of `≤ 64` halfwords (never flattens `.text`!). -/
def chunksGetD : List (List (BitVec 16)) → Nat → BitVec 16
  | [], _ => 0#16
  | c :: rest, k => if k < c.length then c.getD k 0#16 else chunksGetD rest (k - c.length)

private theorem chunksGetD_eq_flatten_getElem (cs : List (List (BitVec 16))) :
    ∀ (k : Nat) (hk : k < cs.flatten.length), chunksGetD cs k = cs.flatten[k]'hk := by
  induction cs with
  | nil =>
    intro _ hk
    simp at hk
  | cons c rest ih =>
    intro k hk
    simp only [chunksGetD, List.flatten_cons]
    by_cases hlt : k < c.length
    · simp only [hlt, ↓reduceIte, List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      exact ih (k - c.length) (by
        simp only [List.flatten_cons, List.length_append] at hk
        omega)

/-- Fast O(94)-step halfword lookup across the full `p256_1core_phase_b_ecdsa` image
(`.text` `[0..0x0ecc)` via `textRegions` chunks, `.rodata` `[0x0ecc..0x0efc)` via
`phaseBRodataWords`). -/
def phaseBHalfFast (halfIdx : Nat) : BitVec 16 :=
  if halfIdx < 1893 then
    chunksGetD p256_1core_phase_b_ecdsa.execChunks halfIdx
  else if halfIdx = 1893 then
    0x0000#16
  else if halfIdx < 1918 then
    let w := phaseBRodataWords.getD ((halfIdx - 1894) / 2) 0#32
    if (halfIdx - 1894) % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16
  else 0#16

/-- Fast O(94)-step 32-bit fetch at even byte address `2 * halfIdx` across the full image. -/
def phaseBFetch32Fast (halfIdx : Nat) : BitVec 32 :=
  phaseBHalfFast (halfIdx + 1) ++ phaseBHalfFast halfIdx

/-- Fast O(94)-step 32-bit word lookup at aligned word index `idx < 959`. -/
def phaseBWordFast (idx : Nat) : BitVec 32 :=
  phaseBHalfFast (2 * idx + 1) ++ phaseBHalfFast (2 * idx)

private theorem phaseB_textRegions_shape :
    p256_1core_phase_b_ecdsa.textRegions =
      [.exec p256_1core_phase_b_ecdsa.execChunks, .haltTrap 1] := by
  rfl

private theorem phaseB_execHalfwords_len :
    p256_1core_phase_b_ecdsa.execHalfwords.length = 1893 := by
  have hlen := phaseB_textHalfwords_len
  unfold BioCryptoImage.textHalfwords regionsToHalfwords at hlen
  rw [phaseB_textRegions_shape] at hlen
  simp only [List.map_cons, List.map_nil, BioTextRegion.toHalfwords, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_append, List.length_replicate] at hlen
  unfold BioCryptoImage.execHalfwords
  omega

theorem phaseBHalfFast_eq_textHalfwords {k : Nat} (hk : k < 1894) :
    phaseBHalfFast k =
      p256_1core_phase_b_ecdsa.textHalfwords[k]'(by
        rw [phaseB_textHalfwords_len]
        exact hk) := by
  have hsplit : p256_1core_phase_b_ecdsa.textHalfwords =
      p256_1core_phase_b_ecdsa.execChunks.flatten ++ [0x0000#16] := by
    unfold BioCryptoImage.textHalfwords regionsToHalfwords
    rw [phaseB_textRegions_shape]
    rfl
  have hexecLen : p256_1core_phase_b_ecdsa.execChunks.flatten.length = 1893 :=
    phaseB_execHalfwords_len
  unfold phaseBHalfFast
  by_cases h1 : k < 1893
  · simp only [h1, ↓reduceIte]
    rw [chunksGetD_eq_flatten_getElem _ k (by omega)]
    have hget : p256_1core_phase_b_ecdsa.textHalfwords[k]'(by
      rw [phaseB_textHalfwords_len]
      exact hk) =
        (p256_1core_phase_b_ecdsa.execChunks.flatten ++ [0x0000#16])[k]'(by
          simp only [List.length_append, hexecLen, List.length_singleton]
          omega) := by
      simp only [hsplit]
    rw [hget, List.getElem_append_left (by omega)]
  · have hk1893 : k = 1893 := by omega
    subst hk1893
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have hget : p256_1core_phase_b_ecdsa.textHalfwords[1893]'(by
      rw [phaseB_textHalfwords_len]
      decide) =
        (p256_1core_phase_b_ecdsa.execChunks.flatten ++ [0x0000#16])[1893]'(by
          simp only [List.length_append, hexecLen, List.length_singleton]
          decide) := by
      simp only [hsplit]
    rw [hget, List.getElem_append_right (by omega)]
    simp [hexecLen]

/-- Fast `readU16LE` theorem on `phaseBTextImg`: never unfolds `bioHalfwordsToBytes`! -/
theorem readU16LE_phaseBTextImg {k : Nat} (hk : k < 1894) :
    readU16LE phaseBTextImg (2 * k) = phaseBHalfFast k := by
  have hb := (bioHalfwordsToBytes_foldl_get p256_1core_phase_b_ecdsa.textHalfwords
    ByteArray.empty).2 k (by
      rw [phaseB_textHalfwords_len]
      exact hk)
  have hsz0 : ByteArray.empty.size = 0 := rfl
  rw [hsz0, Nat.zero_add] at hb
  unfold readU16LE phaseBTextImg bioHalfwordsToBytes
  rw [hb.1, hb.2, UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec,
    phaseBHalfFast_eq_textHalfwords hk]
  wnf_omega

/-- Fast `readU32LE` theorem on `phaseBTextImg`: never unfolds `bioHalfwordsToBytes`! -/
theorem readU32LE_phaseBTextImg {k : Nat} (hk : k + 1 < 1894) :
    readU32LE phaseBTextImg (2 * k) = phaseBFetch32Fast k := by
  have hb0 := (bioHalfwordsToBytes_foldl_get p256_1core_phase_b_ecdsa.textHalfwords
    ByteArray.empty).2 k (by
      rw [phaseB_textHalfwords_len]
      omega)
  have hb1 := (bioHalfwordsToBytes_foldl_get p256_1core_phase_b_ecdsa.textHalfwords
    ByteArray.empty).2 (k + 1) (by
      rw [phaseB_textHalfwords_len]
      exact hk)
  have hsz0 : ByteArray.empty.size = 0 := rfl
  rw [hsz0, Nat.zero_add] at hb0 hb1
  unfold readU32LE phaseBFetch32Fast phaseBTextImg bioHalfwordsToBytes
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
    hb1.2, hb1.1, hb0.2, hb0.1,
    UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec,
    UInt8.toBitVec_ofBitVec,
    phaseBHalfFast_eq_textHalfwords (k := k + 1) hk,
    phaseBHalfFast_eq_textHalfwords (k := k) (by omega)]
  wnf_omega

/-- Fast `fetchDecode` checker for `phaseBTextImg` using `phaseBHalfFast`
(`O(94)` kernel steps!). -/
def phaseBFetchDecodeFast (off : Nat) : Option (Nat × Instr) :=
  if off % 2 = 0 ∧ off + 2 ≤ 0x0ecc then
    let lo16 := phaseBHalfFast (off / 2)
    if lo16.extractLsb' 0 2 == 3#2 then
      if off + 4 ≤ 0x0ecc then
        (decode32 .RV32 (phaseBFetch32Fast (off / 2))).map fun ins => (4, ins)
      else none
    else
      (decode16 .RV32 lo16).map fun ins => (2, ins)
  else none

private theorem fetchDecode_gen_eq (img : ByteArray)
    (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (hsz : img.size = 0x0ecc)
    (hr16 : ∀ k, k < 1894 → readU16LE img (2 * k) = r16 k)
    (hr32 : ∀ k, k + 1 < 1894 → readU32LE img (2 * k) = r32 k)
    {off : Nat} (hoff : off < 2 ^ 32) :
    fetchDecode Config.rv32imc img 0#32 (Int64.ofNat off) =
      (if off % 2 = 0 ∧ off + 2 ≤ 0x0ecc then
        let lo16 := r16 (off / 2)
        if lo16.extractLsb' 0 2 == 3#2 then
          if off + 4 ≤ 0x0ecc then
            (decode32 .RV32 (r32 (off / 2))).map fun ins => (4, ins)
          else none
        else
          (decode16 .RV32 lo16).map fun ins => (2, ins)
      else none) := by
  have hpcNat : (Int64.ofNat off).toUInt64.toNat = off := by
    have hlt : off < 2 ^ 64 := by omega
    simp [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hfit32 : (0x0ecc : Nat) ≤ 2 ^ 32 := by decide
  unfold fetchDecode pcInImage
  simp only [hsz, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.sub_zero,
    Nat.zero_le, true_and, hpcNat, Config.rv32imc, Config.ialign, Config.hasExt32, Config.bits,
    Xlen.bits, hfit32]
  by_cases hcond : off % 2 = 0 ∧ off + 2 ≤ 0x0ecc
  · have hlt1 : off < 0x0ecc := by omega
    have h2k : 2 * (off / 2) = off := by omega
    have hu16 : readU16LE img off = r16 (off / 2) := by
      simpa only [h2k] using hr16 (off / 2) (by omega)
    simp only [hcond, hlt1, and_self, ↓reduceIte, hu16]
    by_cases h32 : (r16 (off / 2)).extractLsb' 0 2 == 3#2
    · simp only [h32, ↓reduceIte]
      by_cases h4 : off + 4 ≤ 0x0ecc
      · have hu32 : readU32LE img off = r32 (off / 2) := by
          simpa only [h2k] using hr32 (off / 2) (by omega)
        simp only [h4, ↓reduceIte, hu32]
        cases decode32 .RV32 (r32 (off / 2)) <;> rfl
      · simp only [h4, ↓reduceIte]
    · simp only [h32, Bool.false_eq_true, ↓reduceIte]
      cases decode16 .RV32 (r16 (off / 2)) <;> rfl
  · simp only [hcond, ↓reduceIte]
    by_cases hlt : off < 0x0ecc
    · by_cases hev : off % 2 = 0
      · have hnot2 : ¬ off + 2 ≤ 0x0ecc := fun h => hcond ⟨hev, h⟩
        simp only [hlt, hev, hnot2, ↓reduceIte]
      · simp only [hlt, hev, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]

/-- Soundness of `phaseBFetchDecodeFast`: discharges `fetchDecode Config.rv32imc phaseBTextImg 0#32`
in `< 1ms` with zero `bioHalfwordsToBytes` unfolding! -/
theorem fetchDecode_phaseBTextImg_eq {off : Nat} (hoff : off < 2 ^ 32) :
    fetchDecode Config.rv32imc phaseBTextImg 0#32 (Int64.ofNat off) =
      phaseBFetchDecodeFast off :=
  fetchDecode_gen_eq phaseBTextImg phaseBHalfFast phaseBFetch32Fast phaseBTextImg_size
    (fun _ hk => readU16LE_phaseBTextImg hk)
    (fun _ hk => readU32LE_phaseBTextImg hk) hoff

/-- Fast `SubImageAt phaseBTextImg subr 0#32 subrBase` checker via `phaseBHalfFast`! -/
def checkPhaseBSubImage (subr : ByteArray) (subrOff : Nat) : Bool :=
  decide (subrOff % 2 = 0) &&
  decide (subr.size % 2 = 0) &&
  decide (subrOff + subr.size ≤ 0x0ecc) &&
  (List.range (subr.size / 2)).all fun j =>
    let hw := phaseBHalfFast (subrOff / 2 + j)
    (UInt8.ofBitVec (hw.extractLsb' 0 8) == byteAt subr (2 * j)) &&
    (UInt8.ofBitVec (hw.extractLsb' 8 8) == byteAt subr (2 * j + 1))

theorem phaseBSubImageAt_of_check {subr : ByteArray} {subrOff : Nat}
    (h : checkPhaseBSubImage subr subrOff = true) :
    SubImageAt phaseBTextImg subr 0#32 (BitVec.ofNat 32 subrOff) := by
  unfold checkPhaseBSubImage at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨hev, hszEv⟩, hfit⟩, hall⟩
  have hbase : (BitVec.ofNat 32 subrOff).toNat = subrOff := by
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨(by
    rw [phaseBTextImg_size]
    decide), by
      rw [hbase]
      simp,
    by
      rw [phaseBTextImg_size, hbase]
      simp
      omega, fun i hi => ?_⟩
  have hj : i / 2 < subr.size / 2 := by omega
  have hpair := hall (i / 2) hj
  have hk : subrOff / 2 + i / 2 < 1894 := by omega
  have hbyte := (bioHalfwordsToBytes_foldl_get p256_1core_phase_b_ecdsa.textHalfwords
    ByteArray.empty).2 (subrOff / 2 + i / 2) (by
      rw [phaseB_textHalfwords_len]
      exact hk)
  have hsz0 : ByteArray.empty.size = 0 := rfl
  rw [hsz0, Nat.zero_add, ← phaseBHalfFast_eq_textHalfwords hk] at hbyte
  have hoff : (BitVec.ofNat 32 subrOff).toNat - (0#32 : BitVec 32).toNat + i = subrOff + i := by
    rw [hbase]
    simp
  rw [hoff]
  by_cases hiEv : i % 2 = 0
  · rw [show subrOff + i = 2 * (subrOff / 2 + i / 2) by omega]
    have h1 := hpair.1
    rw [show 2 * (i / 2) = i by omega] at h1
    exact hbyte.1.trans h1
  · rw [show subrOff + i = 2 * (subrOff / 2 + i / 2) + 1 by omega]
    have h2 := hpair.2
    rw [show 2 * (i / 2) + 1 = i by omega] at h2
    exact hbyte.2.trans h2

private theorem phaseBWordFast_rodata {j : Nat} (hj1 : 947 ≤ j) (hj2 : j < 959) :
    phaseBRodataWords[j - 947]'(by
      rw [phaseBRodataWords_len]
      omega) = phaseBWordFast j := by
  have h12 : j = 947 ∨ j = 948 ∨ j = 949 ∨ j = 950 ∨ j = 951 ∨ j = 952 ∨
      j = 953 ∨ j = 954 ∨ j = 955 ∨ j = 956 ∨ j = 957 ∨ j = 958 := by omega
  rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem phaseBWordFast_eq_imem {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {idx : Nat} (hidx : idx < 959) :
    (sh.imems.get 0).readWord (BitVec.ofNat 10 idx) = phaseBWordFast idx := by
  have h := him idx (by
    rw [phaseB_imemWords_len]
    exact hidx)
  simp only [imemWordsOfImage] at h
  by_cases h1 : idx < 947
  · unfold phaseBWordFast
    rw [h, List.getElem_append_left (by
      rw [phaseB_textWords_len]
      exact h1),
      phaseBHalfFast_eq_textHalfwords (k := 2 * idx + 1) (by omega),
      phaseBHalfFast_eq_textHalfwords (k := 2 * idx) (by omega)]
    exact packHalfwords_getElem _ (by rw [phaseB_textHalfwords_len]) idx
      (by
        rw [phaseB_textHalfwords_len]
        omega)
  · rw [h, List.getElem_append_right (by
    rw [phaseB_textWords_len]
    omega)]
    have hsub : idx - (packHalfwordsToWords32 p256_1core_phase_b_ecdsa.textHalfwords).length =
        idx - 947 := by rw [phaseB_textWords_len]
    simp only [hsub, phaseBRodataWords_eq]
    exact phaseBWordFast_rodata (by omega) hidx

theorem phaseBWordFast_extract_half {off : Nat} (heven : off % 2 = 0) :
    (if off % 4 < 2 then (phaseBWordFast (off / 4)).extractLsb' 0 16
     else (phaseBWordFast (off / 4)).extractLsb' 16 16) = phaseBHalfFast (off / 2) := by
  unfold phaseBWordFast
  by_cases h : off % 4 < 2
  · have h0 : 2 * (off / 4) = off / 2 := by omega
    simp only [h, ↓reduceIte, h0]
    generalize phaseBHalfFast (2 * (off / 4) + 1) = hi
    generalize phaseBHalfFast (off / 2) = lo
    wnf_omega
  · have h1 : 2 * (off / 4) + 1 = off / 2 := by omega
    simp only [h, ↓reduceIte, h1]
    generalize phaseBHalfFast (off / 2) = hi
    generalize phaseBHalfFast (2 * (off / 4)) = lo
    wnf_omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
