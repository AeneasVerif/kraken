/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01CombRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01SgMath
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Zero-Kraken Initial SRAM/IMEM Bridge for Core 0 & Core 1 (`Ecdsa4Bio.Core01InitMem`)

Constructs the initial `BioKrakenRelScratch` + `BioLocalSramDom` + exact `.rodata`/stack
separation predicates directly from pure `BioIsa.ImemMatchesImage` (so top-level Core 0 and
Core 1 driver theorems have **ZERO Kraken types** in their statements).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Pure SRAM Slice `[textEnd, 0x1000)` → `BioKrakenRelScratch` -/

/-- All 32-bit words of local SRAM `[textEnd, 0x1000)` read from core `cid`'s IMEM. -/
def initDataWords (cid : CoreId) (sh : BioSharedState) : List (BitVec 32) :=
  (List.range (1024 - c01TextWordCount cid)).map fun i =>
    (sh.imems.get cid).readWord (BitVec.ofNat 10 (c01TextWordCount cid + i))

/-- Stack/scratch SRAM words `[rodataEnd, 0x1000)` read from core `cid`'s IMEM. -/
def initStackWords (cid : CoreId) (sh : BioSharedState) : List (BitVec 32) :=
  let n0 := (ecdsa4ImemWords cid).length
  (List.range (1024 - n0)).map fun i =>
    (sh.imems.get cid).readWord (BitVec.ofNat 10 (n0 + i))

/-- `.rodata` words of core `cid` from the verified firmware image. -/
def c01RodataWords (cid : CoreId) : List (BitVec 32) :=
  (ecdsa4ImemWords cid).drop (c01TextWordCount cid)

/-- Initial Kraken data memory covering `[textEnd, 0x1000)` of core `cid`'s local SRAM. -/
noncomputable def initDmem (cid : CoreId) (sh : BioSharedState) : Mem 32 :=
  (words32ToBytes (initDataWords cid sh)).At (BitVec.ofNat 32 (4 * c01TextWordCount cid))

theorem initDataWords_length (cid : CoreId) (sh : BioSharedState) :
    (initDataWords cid sh).length = 1024 - c01TextWordCount cid := by
  simp [initDataWords]

theorem initStackWords_length (cid : CoreId) (sh : BioSharedState) :
    (initStackWords cid sh).length = 1024 - (ecdsa4ImemWords cid).length := by
  simp [initStackWords]

theorem initDataWords_eq_rodata_append_stack {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid)) :
    initDataWords cid sh = c01RodataWords cid ++ initStackWords cid sh := by
  have htw : c01TextWordCount cid ≤ (ecdsa4ImemWords cid).length := by
    rw [ecdsa4ImemWords_length, c01TextWordCount]
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega
  have hle : (ecdsa4ImemWords cid).length ≤ 1024 := by
    rw [ecdsa4ImemWords_length]
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega
  apply List.ext_getElem
  · simp [initDataWords, c01RodataWords, initStackWords]; omega
  · intro i hi1 hi2
    simp only [initDataWords, List.getElem_map, List.getElem_range]
    by_cases hlt : i < (c01RodataWords cid).length
    · rw [List.getElem_append_left hlt]
      simp only [c01RodataWords, List.getElem_drop]
      have hidx : c01TextWordCount cid + i < (imemWordsOfImage (ecdsa4Img cid)).length := by
        change c01TextWordCount cid + i < (ecdsa4ImemWords cid).length
        simp only [c01RodataWords, List.length_drop] at hlt; omega
      exact him (c01TextWordCount cid + i) hidx
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp only [initStackWords, List.getElem_map, List.getElem_range, c01RodataWords,
        List.length_drop] at hlt ⊢
      congr 2; omega

private theorem words32ToBytes_getElem' (ws : List (BitVec 32)) (off : Nat)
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

private theorem bioReadByte_local_word (cid : CoreId) (sh : BioSharedState) (a : BitVec 32)
    (ha : a.toNat < 0x1000) :
    bioReadByte cid sh a =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4))).extractLsb'
        (8 * (a.toNat % 4)) 8 := by
  unfold bioReadByte bioReadWord32 routeAddr
  dsimp only
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    simp only [beq_iff_eq]; wnf_omega
  rw [htop]
  have hwidx : (a &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 (a.toNat / 4) := by wnf_omega
  have hlane : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [hwidx, hlane]
  have hm4 : a.toNat % 4 = 0 ∨ a.toNat % 4 = 1 ∨ a.toNat % 4 = 2 ∨ a.toNat % 4 = 3 := by omega
  rcases hm4 with h | h | h | h <;> rw [h] <;> rfl

/-- Pure `BioIsa.ImemMatchesImage` → initial `BioKrakenRelScratch` + `BioLocalSramDom` +
`WordsAt` over `[textEnd, 0x1000)` (zero Kraken in caller's assumptions!). -/
theorem bioKrakenRelScratch_init {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    let ks₀ : MachineState 32 :=
      ⟨⟨c.toScratchRegFile, initDmem cid sh, {}⟩, Int64.ofBitVec 0#64⟩
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks₀ ∧
    BioLocalSramDom ks₀.data.dmem ∧
    WordsAt (BitVec.ofNat 32 (4 * c01TextWordCount cid)) (initDataWords cid sh) ks₀.data.dmem := by
  have htw : c01TextWordCount cid ≤ 1024 := by
    rw [c01TextWordCount]
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega
  let base := BitVec.ofNat 32 (4 * c01TextWordCount cid)
  let bs := words32ToBytes (initDataWords cid sh)
  have hbsLen : bs.length = 4 * (1024 - c01TextWordCount cid) := by
    simp [bs, words32ToBytes_length, initDataWords_length]
  have hbaseNat : base.toNat = 4 * c01TextWordCount cid := by
    simp only [base, BitVec.toNat_ofNat]; omega
  have hmemRange : ∀ a : BitVec 32, a ∈ bs.At base →
      4 * c01TextWordCount cid ≤ a.toNat ∧ a.toNat < 0x1000 := fun a ha => by
    have hsome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
    rw [get?_At bs base a (by rw [hbsLen]; omega)] at hsome
    have hlt : (a - base).toNat < bs.length := by
      cases Nat.lt_or_ge (a - base).toNat bs.length with
      | inl h => exact h
      | inr hge => rw [List.getElem?_eq_none hge] at hsome; cases hsome
    rw [hbsLen] at hlt
    have haLt := a.isLt
    have hsub : (a - base).toNat = (a.toNat + 2 ^ 32 - base.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_sub]; omega
    omega
  have hcode : bioCodeMatchesImage cid sh (c01TextBytes cid) 0#32 := by
    have hfull := ecdsa4_bioCodeMatchesImage him
    have hsub := c01TextBytes_subimage cid
    refine ⟨by rw [c01TextBytes_size]; simp; omega,
      fun off hoff => hfull.2.1 off (by have := hsub.2.2.1; simp at this; omega),
      fun off hoff => ?_⟩
    have hb := hsub.2.2.2 off hoff
    have hoff' : off < (ecdsa4Bytes cid).size := by
      have := hsub.2.2.1; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at this; omega
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    simp only [h0, Nat.sub_zero, Nat.zero_add] at hb
    rw [← hb]; exact hfull.2.2 off hoff'
  refine ⟨?_, fun a ha => (hmemRange a ha).2, ?_⟩
  · refine
      { notTrapped := hnt, noPending := hnp
        pcEq := by simp [hpc]
        pcEven := by simp [hpc]
        regsEq := fun r hr => c.toScratchRegFile_get_lt16 hr
        x26Eq := c.toScratchRegFile_get_x26
        x27Eq := c.toScratchRegFile_get_x27
        memDom := fun a ha => Or.inl (hmemRange a ha).2
        codeDisj := fun a ha hIn => by
          have ⟨hlo, _⟩ := hmemRange a ha
          have hsz : (c01TextBytes cid).size = 4 * c01TextWordCount cid := c01TextBytes_size cid
          have h2 := hIn.2; rw [hsz] at h2; simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
          omega
        memEq := fun a b hg => by
          have hg0 : (bs.At base).get? a = some b := hg
          have ha : a ∈ bs.At base :=
            Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
              rw [← Std.ExtHashMap.get?_eq_getElem?,
              hg0]; rfl)
          have ⟨hlo, hhi⟩ := hmemRange a ha
          have hg' : (bs.At base)[a]? = some b := by
            rw [← Std.ExtHashMap.get?_eq_getElem?]; exact hg0
          rw [get?_At bs base a (by rw [hbsLen]; omega)] at hg'
          have hsub : (a - base).toNat = a.toNat - 4 * c01TextWordCount cid := by
            have := a.isLt; rw [BitVec.toNat_sub, hbaseNat]; omega
          have hlt : (a - base).toNat < bs.length := by rw [hsub, hbsLen]; omega
          rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hg'
          subst hg'
          rw [words32ToBytes_getElem' (initDataWords cid sh) (a - base).toNat (by
            rw [← words32ToBytes_length]; exact hlt)]
          rw [bioReadByte_local_word cid sh a hhi, UInt8.toBitVec_ofBitVec]
          simp only [initDataWords, List.getElem_map, List.getElem_range]
          have hdiv : c01TextWordCount cid + (a - base).toNat / 4 = a.toNat / 4 := by
            rw [hsub]; omega
          have hmod : (a - base).toNat % 4 = a.toNat % 4 := by rw [hsub]; omega
          rw [hdiv, hmod]
        codeEq := hcode }
  · rw [wordsAt_eq_words32ToBytes base (initDataWords cid sh) (by rw [initDataWords_length]; omega)]
    rfl

/-! ## 2. Exact `.rodata` Table Definitions & `O(1)` Separation Splits (Core 0 & Core 1) -/

/-- Exact 8-entry comb table extracted from `ws` at word offset `w0`. -/
def combTblOfWords (ws : List (BitVec 32)) (w0 : Nat) :
    Fin 8 → List (BitVec 32) × List (BitVec 32) := fun i =>
  ((ws.drop (w0 + 16 * i.val)).take 8, (ws.drop (w0 + 16 * i.val + 8)).take 8)

/-- Core 0 `tbl_lo` (`0x0acc`, word 691) and `tbl_hi` (`0x0ccc`, word 819). -/
def c0TblLo : Fin 8 → List (BitVec 32) × List (BitVec 32) := combTblOfWords (ecdsa4ImemWords 0) 691
def c0TblHi : Fin 8 → List (BitVec 32) × List (BitVec 32) := combTblOfWords (ecdsa4ImemWords 0) 819

/-- Core 1 `tbl_lo` (`0x0abc`, word 687) and `tbl_hi` (`0x0cbc`, word 815). -/
def c1TblLo : Fin 8 → List (BitVec 32) × List (BitVec 32) := combTblOfWords (ecdsa4ImemWords 1) 687
def c1TblHi : Fin 8 → List (BitVec 32) × List (BitVec 32) := combTblOfWords (ecdsa4ImemWords 1) 815

/-- Core 1 `.rodata` 8-word SafeGCD & Montgomery constants. -/
def c1ConstE0SgPZzWords : List (BitVec 32) := ((ecdsa4ImemWords 1).drop 659).take 8
def c1ConstE0SgNWords : List (BitVec 32) := ((ecdsa4ImemWords 1).drop 667).take 8
def c1ConstR2NWords : List (BitVec 32) := ((ecdsa4ImemWords 1).drop 675).take 8

theorem combTblWf_c01 :
    CombTblWf c0TblLo ∧ CombTblWf c0TblHi ∧ CombTblWf c1TblLo ∧ CombTblWf c1TblHi := by
  have hwf : ∀ (ws : List (BitVec 32)) (w0 : Nat), w0 + 128 ≤ ws.length →
      CombTblWf (combTblOfWords ws w0) := fun ws w0 hle i => by
    have hi := i.isLt
    simp only [combTblOfWords, List.length_take, List.length_drop]
    omega
  refine ⟨hwf _ 691 (by rw [ecdsa4ImemWords_length]; simp),
    hwf _ 819 (by rw [ecdsa4ImemWords_length]; simp),
    hwf _ 687 (by rw [ecdsa4ImemWords_length]; simp),
    hwf _ 815 (by rw [ecdsa4ImemWords_length]; simp)⟩

theorem c1Consts_length :
    c1ConstE0SgPZzWords.length = 8 ∧ c1ConstE0SgNWords.length = 8 ∧
    c1ConstR2NWords.length = 8 := by
  have hl : (ecdsa4ImemWords 1).length = 943 := by rw [ecdsa4ImemWords_length]; rfl
  refine ⟨by simp [c1ConstE0SgPZzWords, hl], by simp [c1ConstE0SgNWords, hl],
    by simp [c1ConstR2NWords, hl]⟩

theorem c1ConstKN4_eq : ((ecdsa4ImemWords 1).drop 683).take 4 = constKN4Words := by
  decide +kernel

/-- Convert a list of 16-bit halfwords into little-endian bytes. -/
def halfs16ToBytes : List (BitVec 16) → List UInt8
  | [] => []
  | h :: rest => (UInt16.ofBitVec h).toBytes ++ halfs16ToBytes rest

theorem halfs16ToBytes_length (hs : List (BitVec 16)) :
    (halfs16ToBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    simp only [halfs16ToBytes, List.length_append, UInt16.toBytes_length, ih, List.length_cons]
    omega

theorem halfsAt_eq_halfs16ToBytes (addr : BitVec 32) (hs : List (BitVec 16))
    (hne : hs ≠ []) (hfit : 2 * hs.length ≤ 2 ^ 32) :
    HalfsAt addr hs = Eq ((halfs16ToBytes hs).At addr) := by
  induction hs generalizing addr with
  | nil => exact absurd rfl hne
  | cons h rest ih =>
    cases rest with
    | nil =>
      simp only [HalfsAt, halfs16ToBytes, List.append_nil, Std.ExtHashMap.sep_emp]
      rfl
    | cons h2 rest2 =>
      rw [HalfsAt, halfs16ToBytes,
        ih (addr + 2#32) (by simp) (by simp only [List.length_cons] at hfit ⊢; omega)]
      have hlen : (UInt16.ofBitVec h).toBytes.length = 2 := UInt16.toBytes_length _
      have happ := Mem.At_append_sep (UInt16.ofBitVec h).toBytes (halfs16ToBytes (h2 :: rest2)) addr
        (by rw [hlen, halfs16ToBytes_length]; simp only [List.length_cons] at hfit ⊢; omega)
      rw [hlen] at happ; exact happ.symm

private theorem halfs16ToBytes_append (xs ys : List (BitVec 16)) :
    halfs16ToBytes (xs ++ ys) = halfs16ToBytes xs ++ halfs16ToBytes ys := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append, halfs16ToBytes, ih, List.append_assoc]

private theorem halfsAt_append (addr : BitVec 32) (xs ys : List (BitVec 16))
    (hx : xs ≠ []) (hy : ys ≠ []) (hfit : 2 * (xs.length + ys.length) ≤ 2 ^ 32) :
    HalfsAt addr (xs ++ ys) =
      HalfsAt addr xs ⋆ HalfsAt (addr + BitVec.ofNat 32 (2 * xs.length)) ys := by
  rw [halfsAt_eq_halfs16ToBytes addr (xs ++ ys) (by
    simp [hx]) (by
    simp only [List.length_append]; omega),
      halfsAt_eq_halfs16ToBytes addr xs hx (by omega),
      halfsAt_eq_halfs16ToBytes _ ys hy (by omega), halfs16ToBytes_append]
  have happ := Mem.At_append_sep (halfs16ToBytes xs) (halfs16ToBytes ys) addr
    (by rw [halfs16ToBytes_length, halfs16ToBytes_length]; omega)
  rw [halfs16ToBytes_length] at happ
  exact happ

/-- Unfold `WordsAt tbl ws` (128 words) into `CombTblAt tbl (combTblOfWords full w0)`. -/
theorem wordsAt_128_eq_combTblAt (tbl : BitVec 32) (full : List (BitVec 32)) (w0 : Nat)
    (hle : w0 + 128 ≤ full.length) :
    WordsAt tbl ((full.drop w0).take 128) = CombTblAt tbl (combTblOfWords full w0) := by
  have h16 : ∀ (addr : BitVec 32) (k : Nat), k + 16 ≤ full.length →
      WordsAt addr ((full.drop k).take 16) =
        WordsAt addr ((full.drop k).take 8) ⋆
          WordsAt (addr + 32#32) ((full.drop (k + 8)).take 8) := by
    intro addr k hk
    have hsp : (full.drop k).take 16 = (full.drop k).take 8 ++ (full.drop (k + 8)).take 8 := by
      have := List.take_append_drop 8 ((full.drop k).take 16)
      rw [List.take_take, List.drop_take, List.drop_drop] at this; exact this.symm
    rw [hsp, wordsAt_append addr _ _ (by simp only [List.length_take, List.length_drop]; omega)]
    have hl : ((full.drop k).take 8).length = 8 := by
      simp only [List.length_take, List.length_drop]; omega
    rw [hl]
  have hstep : ∀ (addr : BitVec 32) (k n : Nat), n ≤ 8 → k + 16 * (n + 1) ≤ full.length →
      WordsAt addr ((full.drop k).take (16 * (n + 1))) =
        WordsAt addr ((full.drop k).take 16) ⋆
        WordsAt (addr + 64#32) ((full.drop (k + 16)).take (16 * n)) := by
    intro addr k n hn hkn
    have hsp : (full.drop k).take (16 * (n + 1)) =
        (full.drop k).take 16 ++ (full.drop (k + 16)).take (16 * n) := by
      have := List.take_append_drop 16 ((full.drop k).take (16 * (n + 1)))
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
        show 16 * (n + 1) - 16 = 16 * n by omega] at this
      exact this.symm
    rw [hsp, wordsAt_append addr _ _ (by simp only [List.length_take, List.length_drop]; omega)]
    have hl : ((full.drop k).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop]; omega
    rw [hl]
  have hadd : ∀ a b : Nat, tbl + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      tbl + BitVec.ofNat 32 (a + b) := fun a b => by
    rw [BitVec.add_assoc]; apply congrArg (tbl + ·)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  change WordsAt tbl ((full.drop w0).take (16 * 8)) = _
  rw [hstep tbl w0 7 (by omega) (by omega), hstep (tbl + 64#32) (w0 + 16) 6 (by omega) (by omega),
      hadd 64 64, hstep (tbl + 128#32) (w0 + 16 + 16) 5 (by omega) (by omega),
      hadd 128 64, hstep (tbl + 192#32) (w0 + 16 + 16 + 16) 4 (by omega) (by omega),
      hadd 192 64, hstep (tbl + 256#32) (w0 + 16 + 16 + 16 + 16) 3 (by omega) (by omega),
      hadd 256 64, hstep (tbl + 320#32) (w0 + 16 + 16 + 16 + 16 + 16) 2 (by omega) (by omega),
      hadd 320 64, hstep (tbl + 384#32) (w0 + 16 + 16 + 16 + 16 + 16 + 16) 1 (by omega) (by omega),
      hadd 384 64]
  have hlast : WordsAt (tbl + 448#32) ((full.drop (w0 + 16 + 16 + 16 + 16 + 16 + 16 +
    16)).take 16) =
      CombEntryAt (tbl + 448#32) (combTblOfWords full w0 7) := by
    rw [h16 _ _ (by omega)]; rfl
  rw [h16 tbl w0 (by omega), h16 (tbl + 64#32) _ (by omega), h16 (tbl + 128#32) _ (by omega),
      h16 (tbl + 192#32) _ (by omega), h16 (tbl + 256#32) _ (by omega),
      h16 (tbl + 320#32) _ (by omega), h16 (tbl + 384#32) _ (by omega), hlast]
  unfold CombTblAt CombEntryAt combTblOfWords
  simp only [BitVec.add_zero, Std.ExtHashMap.sep_assoc]
  rfl

/-- Exact Core 0 `.rodata` separation decomposition (`0x0a48..0x0ecc`). -/
theorem c0_rodata_sep :
    WordsAt 0x0a48#32 (c01RodataWords 0) =
      HalfsAt (bcDblAddr 0) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr 0) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a8a#32 (bcE8C0POps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a90#32 (bcE8C0QOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a96#32 (bcE8C0XOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a9e#32 [0#16] ⋆
      HalfsAt 0x0aa0#32 (bcXyzzAddOps ++ [0xFFFF#16]) ⋆
      CombTblAt (tblLoAddr 0) c0TblLo ⋆ CombTblAt (tblHiAddr 0) c0TblHi := by
  have hl0 : (ecdsa4ImemWords 0).length = 947 := by rw [ecdsa4ImemWords_length]; rfl
  have hsp : c01RodataWords 0 =
      ((ecdsa4ImemWords 0).drop 658).take 33 ++
      (((ecdsa4ImemWords 0).drop 691).take 128 ++
       ((ecdsa4ImemWords 0).drop 819).take 128) := by
    have h1 := (List.take_append_drop 33 ((ecdsa4ImemWords 0).drop 658)).symm
    have h2 := (List.take_append_drop 128 ((ecdsa4ImemWords 0).drop 691)).symm
    have h3 : ((ecdsa4ImemWords 0).drop 691).drop 128 =
        ((ecdsa4ImemWords 0).drop 819).take 128 := by
      rw [List.drop_drop, List.take_of_length_le (by simp only [List.length_drop, hl0]; omega)]
    calc c01RodataWords 0 = (ecdsa4ImemWords 0).drop 658 := rfl
      _ = ((ecdsa4ImemWords 0).drop 658).take 33 ++ ((ecdsa4ImemWords 0).drop 658).drop 33 := h1
      _ = ((ecdsa4ImemWords 0).drop 658).take 33 ++ (ecdsa4ImemWords 0).drop 691 := by
        rw [List.drop_drop]
      _ = ((ecdsa4ImemWords 0).drop 658).take 33 ++
          (((ecdsa4ImemWords 0).drop 691).take 128 ++ ((ecdsa4ImemWords 0).drop 691).drop 128) :=
            by rw [← h2]
      _ = _ := by rw [h3]
  have hl33 : (((ecdsa4ImemWords 0).drop 658).take 33).length = 33 := by
    simp only [List.length_take, List.length_drop, hl0]; omega
  have hl128a : (((ecdsa4ImemWords 0).drop 691).take 128).length = 128 := by
    simp only [List.length_take, List.length_drop, hl0]; omega
  have hl128b : (((ecdsa4ImemWords 0).drop 819).take 128).length = 128 := by
    simp only [List.length_take, List.length_drop, hl0]; omega
  rw [hsp, wordsAt_append 0x0a48#32 _ _ (by
    simp only [List.length_append, hl33, hl128a,
    hl128b]; omega),
      wordsAt_append _ _ _ (by simp only [hl128a, hl128b]; omega), hl33, hl128a]
  have ha1 : (0x0a48#32 : BitVec 32) + BitVec.ofNat 32 (4 * 33) = tblLoAddr 0 := by decide +kernel
  have ha2 : tblLoAddr 0 + BitVec.ofNat 32 (4 * 128) = tblHiAddr 0 := by decide +kernel
  rw [ha1, ha2, wordsAt_128_eq_combTblAt _ _ 691 (by rw [hl0]; omega),
      wordsAt_128_eq_combTblAt _ _ 819 (by rw [hl0]; omega)]
  have hbc : WordsAt 0x0a48#32 (((ecdsa4ImemWords 0).drop 658).take 33) =
      HalfsAt (bcDblAddr 0) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr 0) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a8a#32 (bcE8C0POps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a90#32 (bcE8C0QOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a96#32 (bcE8C0XOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a9e#32 [0#16] ⋆
      HalfsAt 0x0aa0#32 (bcXyzzAddOps ++ [0xFFFF#16]) := by
    let h0 := bcDblOps ++ [0xFFFF#16]
    let h1 := bcMmaddOps ++ [0xFFFF#16]
    let h2 := bcE8C0POps ++ [0xFFFF#16]
    let h3 := bcE8C0QOps ++ [0xFFFF#16]
    let h4 := bcE8C0XOps ++ [0xFFFF#16]
    let h5 : List (BitVec 16) := [0#16]
    let h6 := bcXyzzAddOps ++ [0xFFFF#16]
    let allH := h0 ++ (h1 ++ (h2 ++ (h3 ++ (h4 ++ (h5 ++ h6)))))
    have hbytes : words32ToBytes (((ecdsa4ImemWords 0).drop 658).take 33) =
        halfs16ToBytes allH := by decide +kernel
    rw [wordsAt_eq_words32ToBytes _ _ (by rw [hl33]; decide), hbytes,
        ← halfsAt_eq_halfs16ToBytes 0x0a48#32 allH (by decide) (by decide +kernel)]
    dsimp only [allH]
    rw [halfsAt_append 0x0a48#32 h0 _ (by decide) (by decide) (by decide)]
    have c1 : (0x0a48#32 : BitVec 32) + BitVec.ofNat 32 (2 * h0.length) = bcMmaddAddr 0 := by
      decide +kernel
    rw [c1, halfsAt_append (bcMmaddAddr 0) h1 _ (by decide) (by decide) (by decide)]
    have c2 : bcMmaddAddr 0 + BitVec.ofNat 32 (2 * h1.length) = 0x0a8a#32 := by decide +kernel
    rw [c2, halfsAt_append 0x0a8a#32 h2 _ (by decide) (by decide) (by decide)]
    have c3 : (0x0a8a#32 : BitVec 32) + BitVec.ofNat 32 (2 * h2.length) = 0x0a90#32 := by
      decide +kernel
    rw [c3, halfsAt_append 0x0a90#32 h3 _ (by decide) (by decide) (by decide)]
    have c4 : (0x0a90#32 : BitVec 32) + BitVec.ofNat 32 (2 * h3.length) = 0x0a96#32 := by
      decide +kernel
    rw [c4, halfsAt_append 0x0a96#32 h4 _ (by decide) (by decide) (by decide)]
    have c5 : (0x0a96#32 : BitVec 32) + BitVec.ofNat 32 (2 * h4.length) = 0x0a9e#32 := by
      decide +kernel
    rw [c5, halfsAt_append 0x0a9e#32 h5 _ (by decide) (by decide) (by decide)]
    have c6 : (0x0a9e#32 : BitVec 32) + BitVec.ofNat 32 (2 * h5.length) = 0x0aa0#32 := by
      decide +kernel
    rw [c6]; simp only [Std.ExtHashMap.sep_assoc]; rfl
  rw [hbc]; simp only [Std.ExtHashMap.sep_assoc]; rfl

/-- Exact Core 1 `.rodata` separation decomposition (`0x0a08..0x0ebc`). -/
theorem c1_rodata_sep :
    WordsAt 0x0a08#32 (c01RodataWords 1) =
      HalfsAt (bcDblAddr 1) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr 1) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a4a#32 [0#16] ⋆
      WordsAt 0x0a4c#32 c1ConstE0SgPZzWords ⋆
      WordsAt 0x0a6c#32 c1ConstE0SgNWords ⋆
      WordsAt 0x0a8c#32 c1ConstR2NWords ⋆
      WordsAt 0x0aac#32 constKN4Words ⋆
      CombTblAt (tblLoAddr 1) c1TblLo ⋆ CombTblAt (tblHiAddr 1) c1TblHi := by
  have hl : (ecdsa4ImemWords 1).length = 943 := by rw [ecdsa4ImemWords_length]; rfl
  have hsp : c01RodataWords 1 =
      ((ecdsa4ImemWords 1).drop 642).take 17 ++
      (c1ConstE0SgPZzWords ++ (c1ConstE0SgNWords ++ (c1ConstR2NWords ++
      (((ecdsa4ImemWords 1).drop 683).take 4 ++
      (((ecdsa4ImemWords 1).drop 687).take 128 ++
       ((ecdsa4ImemWords 1).drop 815).take 128))))) := by
    have hsplit : ∀ (k a b : Nat), k + a + b ≤ 943 →
        ((ecdsa4ImemWords 1).drop k).take (a + b) =
        ((ecdsa4ImemWords 1).drop k).take a ++ ((ecdsa4ImemWords 1).drop (k + a)).take b := by
      intro k a b _
      have := List.take_append_drop a (((ecdsa4ImemWords 1).drop k).take (a + b))
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
        Nat.add_sub_cancel_left] at this; exact this.symm
    have hfull : c01RodataWords 1 = ((ecdsa4ImemWords 1).drop 642).take 301 := by
      change (ecdsa4ImemWords 1).drop 642 = ((ecdsa4ImemWords 1).drop 642).take 301
      rw [List.take_of_length_le (by simp only [List.length_drop, hl]; omega)]
    rw [hfull, show (301 : Nat) = 17 + 284 from rfl, hsplit 642 17 284 (by omega),
        show (284 : Nat) = 8 + 276 from rfl, hsplit 659 8 276 (by omega),
        show (276 : Nat) = 8 + 268 from rfl, hsplit 667 8 268 (by omega),
        show (268 : Nat) = 8 + 260 from rfl, hsplit 675 8 260 (by omega),
        show (260 : Nat) = 4 + 256 from rfl, hsplit 683 4 256 (by omega),
        show (256 : Nat) = 128 + 128 from rfl, hsplit 687 128 128 (by omega)]
    rfl
  rw [hsp, c1ConstKN4_eq]
  have hl17 : (((ecdsa4ImemWords 1).drop 642).take 17).length = 17 := by
    simp only [List.length_take, List.length_drop, hl]; omega
  have hl128 : (((ecdsa4ImemWords 1).drop 687).take 128).length = 128 := by
    simp only [List.length_take, List.length_drop, hl]; omega
  have hl128b : (((ecdsa4ImemWords 1).drop 815).take 128).length = 128 := by
    simp only [List.length_take, List.length_drop, hl]; omega
  have hkn4l : constKN4Words.length = 4 := rfl
  have hc1 := c1Consts_length.1; have hc2 := c1Consts_length.2.1; have hc3 := c1Consts_length.2.2
  rw [wordsAt_append 0x0a08#32 _ _ (by
    simp only [List.length_append, hl17, hc1, hc2, hc3, hkn4l,
    hl128, hl128b]; omega),
      wordsAt_append _ _ _ (by
        simp only [List.length_append, hc1, hc2, hc3, hkn4l, hl128,
        hl128b]; omega),
      wordsAt_append _ _ _ (by
        simp only [List.length_append, hc2, hc3, hkn4l, hl128,
        hl128b]; omega),
      wordsAt_append _ _ _ (by simp only [List.length_append, hc3, hkn4l, hl128, hl128b]; omega),
      wordsAt_append _ _ _ (by simp only [List.length_append, hkn4l, hl128, hl128b]; omega),
      wordsAt_append _ _ _ (by simp only [hl128, hl128b]; omega)]
  rw [hl17, hc1, hc2, hc3, hkn4l, hl128]
  have ha1 : (0x0a08#32 : BitVec 32) + BitVec.ofNat 32 (4 * 17) = 0x0a4c#32 := by decide +kernel
  have ha2 : (0x0a4c#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0a6c#32 := by decide +kernel
  have ha3 : (0x0a6c#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0a8c#32 := by decide +kernel
  have ha4 : (0x0a8c#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0aac#32 := by decide +kernel
  have ha5 : (0x0aac#32 : BitVec 32) + BitVec.ofNat 32 (4 * 4) = tblLoAddr 1 := by decide +kernel
  have ha6 : tblLoAddr 1 + BitVec.ofNat 32 (4 * 128) = tblHiAddr 1 := by decide +kernel
  rw [ha1, ha2, ha3, ha4, ha5, ha6,
      wordsAt_128_eq_combTblAt _ _ 687 (by rw [hl]; omega),
      wordsAt_128_eq_combTblAt _ _ 815 (by rw [hl]; omega)]
  have hbc : WordsAt 0x0a08#32 (((ecdsa4ImemWords 1).drop 642).take 17) =
      HalfsAt (bcDblAddr 1) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr 1) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      HalfsAt 0x0a4a#32 [0#16] := by
    let h0 := bcDblOps ++ [0xFFFF#16]
    let h1 := bcMmaddOps ++ [0xFFFF#16]
    let allH := h0 ++ (h1 ++ [0#16])
    have hbytes : words32ToBytes (((ecdsa4ImemWords 1).drop 642).take 17) =
        halfs16ToBytes allH := by decide +kernel
    rw [wordsAt_eq_words32ToBytes _ _ (by rw [hl17]; decide), hbytes,
        ← halfsAt_eq_halfs16ToBytes 0x0a08#32 allH (by decide) (by decide +kernel)]
    dsimp only [allH]
    rw [halfsAt_append 0x0a08#32 h0 _ (by decide) (by decide) (by decide)]
    have c1 : (0x0a08#32 : BitVec 32) + BitVec.ofNat 32 (2 * h0.length) = bcMmaddAddr 1 := by
      decide +kernel
    rw [c1, halfsAt_append (bcMmaddAddr 1) h1 _ (by decide) (by decide) (by decide)]
    have c2 : bcMmaddAddr 1 + BitVec.ofNat 32 (2 * h1.length) = 0x0a4a#32 := by decide +kernel
    rw [c2]; simp only [Std.ExtHashMap.sep_assoc]; rfl
  rw [hbc]; simp only [Std.ExtHashMap.sep_assoc]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
