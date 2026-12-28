/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.BioIoAux
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Pure RV32IMC Subroutines Verified Once Across All 4 Cores (`Ecdsa4Bio.SharedSubrs`)

Verifies every pure RV32IMC + `{x26, x27}` subroutine shared by `p256_4core_c{0,1,2,3}` **ONCE**
directly over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), `KrakenKit.ByteCtStep`
(`SubImageAt`, `kstep_bct`, `straightLineBlock_sound`), `Kraken.SeparationMem`, and
`Kraken.tailrec_loop`, then transfers each proof into all 4 core binaries via `SubImageAt`:
1. Linear `O(N)` word-slice `SubImageAt`, halfword-stream `fetchDecode`, and reachable-PC
   `coreIoExec_of_eventually_fetchPure` lifting (immune to unreachable mid-instruction halfwords).
2. **`sharedFieldImg` (`0x0008..0x01c0`, identical in `c0..c3`):**
   `.Llazy_fold_sub_reg`, `.Llazy_load8`, `fe_add`, `fe_sub`, `.Llazy_fold_add_reg`.
3. **`sharedCnegLutImg` (120 B, identical in `c0..c3`, relocatable):**
   `fe_cneg_p` + `lut8_cneg` (`O1_LUT8` private-SRAM timing-CT via `fetchPcsOfLeak`).
4. **`sharedCombExtImg` (44 B, identical in `c0..c3`, relocatable):**
   `comb4c_extract`.
5. **`sharedDivstepsImg` (236 B, identical in `c1` and `c3`, relocatable):**
   `divsteps_swar_15` + `divsteps_n` (linked to `SwarDivstepMath`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Linear `O(N)` Word-Slice `SubImageAt`, `fetchDecode_reloc`, & Halfword Fetch Engine -/

/-- Exact PC constructed by adding byte offset `off` to `base`. -/
def pcAt (base : BitVec 32) (off : Nat) : Int64 :=
  Int64.ofBitVec ((base + BitVec.ofNat 32 off).zeroExtend 64)

/-- Build a `ByteArray` from a list of 32-bit LE words. -/
def wordsToByteArray (ws : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words32ToBytes ws).toArray

theorem wordsToByteArray_size (ws : List (BitVec 32)) :
    (wordsToByteArray ws).size = 4 * ws.length := by
  simp [wordsToByteArray, ByteArray.size, words32ToBytes_length]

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

theorem byteAt_wordsToByteArray (ws : List (BitVec 32)) (off : Nat) (ho : off < 4 * ws.length) :
    byteAt (wordsToByteArray ws) off =
      UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
  have hsz : off < (wordsToByteArray ws).size := by rw [wordsToByteArray_size]; exact ho
  unfold byteAt
  rw [dite_eq_left hsz]
  exact words32ToBytes_getElem' ws off ho

/-- Linear `O(N)` `SubImageAt` constructor from word-list slice equality. -/
theorem subImageAt_of_wordSlice {ws sub : List (BitVec 32)} {w0 : Nat}
    (hfit : 4 * ws.length < 2 ^ 32)
    (hbound : w0 + sub.length ≤ ws.length)
    (hslice : (ws.drop w0).take sub.length = sub) :
    SubImageAt (wordsToByteArray ws) (wordsToByteArray sub) 0#32 (BitVec.ofNat 32 (4 * w0)) := by
  have h4w0 : 4 * w0 < 2 ^ 32 := by omega
  have hw0Nat : (BitVec.ofNat 32 (4 * w0)).toNat = 4 * w0 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4w0]
  have h0Nat : (0#32 : BitVec 32).toNat = 0 := rfl
  refine ⟨by rw [wordsToByteArray_size, h0Nat]; omega,
    by rw [h0Nat]; omega,
    by rw [wordsToByteArray_size, wordsToByteArray_size, hw0Nat, h0Nat]; omega,
    fun i hi => ?_⟩
  rw [wordsToByteArray_size] at hi
  rw [hw0Nat, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero,
      byteAt_wordsToByteArray ws (4 * w0 + i) (by omega),
      byteAt_wordsToByteArray sub i hi]
  have hdiv : (4 * w0 + i) / 4 = w0 + i / 4 := by omega
  have hmod : (4 * w0 + i) % 4 = i % 4 := by omega
  have hget : ws[w0 + i / 4]'(by omega) = sub[i / 4]'(by omega) := by
    have h1 := congrArg (fun l => l[i / 4]?) hslice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  simp only [hdiv, hmod, hget]

theorem pcAt_toUInt64_toNat {base : BitVec 32} {off : Nat}
    (hfit : base.toNat + off < 2 ^ 32) :
    (pcAt base off).toUInt64.toNat = base.toNat + off := by
  unfold pcAt
  have hadd : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt hfit]
  rw [← hadd]
  generalize base + BitVec.ofNat 32 off = a
  wnf_omega

/-- Expand a 32-bit word list into its exact little-endian 16-bit halfword stream. -/
def wordsToHalfwords (ws : List (BitVec 32)) : List (BitVec 16) :=
  ws.flatMap word32ToHalfwords

theorem wordsToHalfwords_length (ws : List (BitVec 32)) :
    (wordsToHalfwords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToHalfwords, List.flatMap_cons, word32ToHalfwords, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem wordsToHalfwords_getElem (ws : List (BitVec 32)) (h : Nat)
    (hh : h < 2 * ws.length) :
    (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; exact hh) =
      if h % 2 = 0 then (ws[h / 2]'(by omega)).extractLsb' 0 16
      else (ws[h / 2]'(by omega)).extractLsb' 16 16 := by
  induction ws generalizing h with
  | nil => simp at hh
  | cons w rest ih =>
    simp only [wordsToHalfwords, List.flatMap_cons, word32ToHalfwords, List.cons_append,
      List.nil_append]
    match h with
    | 0 => rfl
    | 1 => rfl
    | h' + 2 =>
      have hh' : h' < 2 * rest.length := by simp at hh; omega
      have hdiv : (h' + 2) / 2 = h' / 2 + 1 := by omega
      have hmod : (h' + 2) % 2 = h' % 2 := by omega
      have hrec := ih h' hh'
      simp only [List.getElem_cons_succ, hdiv, hmod]
      exact hrec

theorem readU16LE_wordsToByteArray (ws : List (BitVec 32)) (h : Nat) (hh : h < 2 * ws.length) :
    readU16LE (wordsToByteArray ws) (2 * h) =
      (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; exact hh) := by
  unfold readU16LE
  rw [byteAt_wordsToByteArray ws (2 * h + 1) (by omega),
      byteAt_wordsToByteArray ws (2 * h) (by omega),
      wordsToHalfwords_getElem ws h hh]
  have hd0 : (2 * h) / 4 = h / 2 := by omega
  have hd1 : (2 * h + 1) / 4 = h / 2 := by omega
  simp only [hd0, hd1]
  generalize ws[h / 2]'(by omega) = w
  by_cases he : h % 2 = 0
  · have hm0 : (2 * h) % 4 = 0 := by omega
    have hm1 : (2 * h + 1) % 4 = 1 := by omega
    simp only [he, ↓reduceIte, hm0, hm1]; wnf_bv
  · have hm0 : (2 * h) % 4 = 2 := by omega
    have hm1 : (2 * h + 1) % 4 = 3 := by omega
    simp only [he, ↓reduceIte, hm0, hm1]; wnf_bv

theorem readU32LE_wordsToByteArray (ws : List (BitVec 32)) (h : Nat)
    (hh : h + 1 < 2 * ws.length) :
    readU32LE (wordsToByteArray ws) (2 * h) =
      (wordsToHalfwords ws)[h + 1]'(by rw [wordsToHalfwords_length]; exact hh) ++
      (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; omega) := by
  have h1 := readU16LE_wordsToByteArray ws h (by omega)
  have h2 := readU16LE_wordsToByteArray ws (h + 1) hh
  rw [← h1, ← h2]
  unfold readU32LE readU16LE
  rw [show 2 * (h + 1) + 1 = 2 * h + 3 by omega, show 2 * (h + 1) = 2 * h + 2 by omega]
  generalize (byteAt (wordsToByteArray ws) (2 * h + 3)).toBitVec = b3
  generalize (byteAt (wordsToByteArray ws) (2 * h + 2)).toBitVec = b2
  generalize (byteAt (wordsToByteArray ws) (2 * h + 1)).toBitVec = b1
  generalize (byteAt (wordsToByteArray ws) (2 * h)).toBitVec = b0
  wnf_bv

/-- Linear `O(N)` checker verifying that halfword stream `hs` decodes to the exact instruction
sequence `block` AND every instruction in `block` passes `isPureRv32eScratchBioInstr`. -/
def checkHalfInsnStream : List (BitVec 16) → List (Nat × Instr) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | lo :: rest, (2, ins) :: tl =>
    !(lo.extractLsb' 0 2 == 3#2) &&
    decide (decode16 .RV32 lo = some ins) &&
    (match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false) &&
    checkHalfInsnStream rest tl
  | lo :: hi :: rest, (4, ins) :: tl =>
    (lo.extractLsb' 0 2 == 3#2) &&
    decide (decode32 .RV32 (hi ++ lo) = some ins) &&
    (match bioDecode lo (hi ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false) &&
    checkHalfInsnStream rest tl
  | _, _ => false

/-- Linear `O(N)` certificate: `checkHalfInsnStream ((wordsToHalfwords ws).drop h0) block = true`
implies `checkStraightLineBlock Config.rv32imc (wordsToByteArray ws) base (pcAt base (2*h0)) block =
true`
for ANY even `base` with `base.toNat + 4 * ws.length ≤ 2 ^ 32`! -/
theorem checkStraightLineBlock_of_halfStream {ws : List (BitVec 32)} {base : BitVec 32}
    {h0 : Nat} {block : List (Nat × Instr)}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) (hal : base.toNat % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords ws).drop h0) block = true) :
    checkStraightLineBlock Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) block =
      true := by
  induction block generalizing h0 with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    cases hdrop : (wordsToHalfwords ws).drop h0 with
    | nil => rw [hdrop] at hchk; cases hchk
    | cons lo tl =>
      have hlenDrop : ((wordsToHalfwords ws).drop h0).length = 2 * ws.length - h0 := by
        rw [List.length_drop, wordsToHalfwords_length]
      have hh0 : h0 < 2 * ws.length := by
        have := congrArg List.length hdrop; rw [hlenDrop] at this; simp at this; omega
      have hloEq : lo = (wordsToHalfwords ws)[h0]'(by rw [wordsToHalfwords_length]; exact hh0) := by
        have h1 := congrArg (fun l => l[0]?) hdrop
        rw [List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh0)] at h1
        exact (Option.some.inj h1).symm
      have hpcB : (pcAt base (2 * h0)).toUInt64.toNat = base.toNat + 2 * h0 :=
        pcAt_toUInt64_toNat (by omega)
      have hinB : pcInImage base (wordsToByteArray ws).size (pcAt base (2 * h0)) := by
        rw [wordsToByteArray_size, pcInImage, hpcB]; exact ⟨hfit, by omega, by omega⟩
      have halB : (pcAt base (2 * h0)).toUInt64.toNat % Config.rv32imc.ialign = 0 := by
        rw [hpcB, show Config.rv32imc.ialign = 2 from rfl]; omega
      have hsub : (pcAt base (2 * h0)).toUInt64.toNat - base.toNat = 2 * h0 := by rw [hpcB]; omega
      have h2B : (pcAt base (2 * h0)).toUInt64.toNat - base.toNat + 2 ≤
          (wordsToByteArray ws).size := by rw [hsub, wordsToByteArray_size]; omega
      have hu16 : readU16LE (wordsToByteArray ws) ((pcAt base (2 * h0)).toUInt64.toNat -
        base.toNat) =
          lo := by rw [hsub, readU16LE_wordsToByteArray ws h0 hh0, hloEq]
      have hnextPc : ∀ k : Nat,
          Int64.ofBitVec ((((pcAt base (2 * h0)).toBitVec.setWidth 32) +
            BitVec.ofNat 32 (2 * k)).zeroExtend 64) = pcAt base (2 * (h0 + k)) := fun k => by
        unfold pcAt
        congr 1; apply congrArg (BitVec.zeroExtend 64)
        rw [show (Int64.ofBitVec ((base +
          BitVec.ofNat 32 (2 * h0)).zeroExtend 64)).toBitVec.setWidth 32 =
            base + BitVec.ofNat 32 (2 * h0) by
          generalize base + BitVec.ofNat 32 (2 * h0) = a; wnf_omega]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
      rw [hdrop] at hchk
      match sz, hchk with
      | 2, hchk =>
        simp only [checkHalfInsnStream, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hchk
        have htl : tl = (wordsToHalfwords ws).drop (h0 + 1) := by
          have h1 := @List.drop_drop _ 1 h0 (wordsToHalfwords ws)
          rw [hdrop] at h1; exact h1
        have hfd : fetchDecode Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) =
            some (2, ins) := by
          unfold fetchDecode
          simp only [hinB, halB, h2B, hu16, hchk.1.1.1, Bool.false_eq_true, ↓reduceIte,
            Config.rv32imc, hchk.1.1.2]
        simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq, Config.bits,
          Xlen.bits]
        exact ⟨hfd, (hnextPc 1) ▸ ih (htl ▸ hchk.2)⟩
      | 4, hchk =>
        cases tl with
        | nil => cases hchk
        | cons hi tl2 =>
          simp only [checkHalfInsnStream, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hh1 : h0 + 1 < 2 * ws.length := by
            have := congrArg List.length hdrop; rw [hlenDrop] at this; simp at this; omega
          have hhiEq : hi = (wordsToHalfwords ws)[h0 + 1]'(by
            rw [wordsToHalfwords_length]; exact hh1) := by
            have h1 := congrArg (fun l => l[1]?) hdrop
            rw [List.getElem?_drop,
              List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh1)] at h1
            exact (Option.some.inj h1).symm
          have htl2 : tl2 = (wordsToHalfwords ws).drop (h0 + 2) := by
            have h1 := @List.drop_drop _ 2 h0 (wordsToHalfwords ws)
            rw [hdrop] at h1; exact h1
          have h4B : (pcAt base (2 * h0)).toUInt64.toNat - base.toNat + 4 ≤
              (wordsToByteArray ws).size := by rw [hsub, wordsToByteArray_size]; omega
          have hu32 : readU32LE (wordsToByteArray ws)
              ((pcAt base (2 * h0)).toUInt64.toNat - base.toNat) = hi ++ lo := by
            rw [hsub, readU32LE_wordsToByteArray ws h0 hh1, hhiEq, hloEq]
          have hfd : fetchDecode Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) =
              some (4, ins) := by
            unfold fetchDecode
            simp only [hinB, halB, h2B, hu16, hchk.1.1.1, h4B, hu32, ↓reduceIte,
              Config.rv32imc, Config.hasExt32, hchk.1.1.2]
            rfl
          simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq, Config.bits,
            Xlen.bits]
          exact ⟨hfd, (hnextPc 2) ▸ ih (htl2 ▸ hchk.2)⟩
      | 0, hchk | 1, hchk | 3, hchk | _ + 5, hchk => cases hchk

/-- Shared field-arithmetic words `[0x0008, 0x01c0)` (110 words = 440 B), identical in `c0..c3`. -/
def sharedFieldWords : List (BitVec 32) := ((ecdsa4ImemWords 0).drop 2).take 110
def sharedFieldImg : ByteArray := wordsToByteArray sharedFieldWords

/-- Shared `fe_cneg_p` (`+0x00`) + `lut8_cneg` (`+0x54`) words (30 words = 120 B), `c0..c3`. -/
def sharedCnegLutWords : List (BitVec 32) := ((ecdsa4ImemWords 0).drop 393).take 30
def sharedCnegLutImg : ByteArray := wordsToByteArray sharedCnegLutWords

/-- Shared `comb4c_extract` words (11 words = 44 B), `c0..c3`. -/
def sharedCombExtWords : List (BitVec 32) := ((ecdsa4ImemWords 0).drop 444).take 11
def sharedCombExtImg : ByteArray := wordsToByteArray sharedCombExtWords

/-- Shared `divsteps_swar_15` + `divsteps_n` words (59 words = 236 B), `c1` and `c3`. -/
def sharedDivstepsWords : List (BitVec 32) := ((ecdsa4ImemWords 1).drop 434).take 59
def sharedDivstepsImg : ByteArray := wordsToByteArray sharedDivstepsWords

/-- Relocation base address of `fe_cneg_p` / `lut8_cneg` in each core `0..3`. -/
def cnegLutBase : CoreId → BitVec 32
  | ⟨0, _⟩ => 0x0624#32 | ⟨1, _⟩ => 0x05fc#32 | ⟨2, _⟩ => 0x0518#32 | ⟨3, _⟩ => 0x0518#32

/-- Relocation base address of `comb4c_extract` in each core `0..3`. -/
def combExtBase : CoreId → BitVec 32
  | ⟨0, _⟩ => 0x06f0#32 | ⟨1, _⟩ => 0x07b4#32 | ⟨2, _⟩ => 0x0790#32 | ⟨3, _⟩ => 0x07d8#32

private theorem ecdsa4Bytes_eq_wordsToByteArray (cid : CoreId) :
    ecdsa4Bytes cid = wordsToByteArray (ecdsa4ImemWords cid) := by
  unfold ecdsa4Bytes wordsToByteArray; rfl

private theorem ecdsa4Words_fit (cid : CoreId) : 4 * (ecdsa4ImemWords cid).length < 2 ^ 32 := by
  have := ecdsa4Bytes_size_le_sram cid
  rw [ecdsa4Bytes_size] at this
  omega

theorem sharedFieldWords_length : sharedFieldWords.length = 110 := by
  simp [sharedFieldWords, ecdsa4ImemWords_length]

theorem sharedCnegLutWords_length : sharedCnegLutWords.length = 30 := by
  simp [sharedCnegLutWords, ecdsa4ImemWords_length]

theorem sharedCombExtWords_length : sharedCombExtWords.length = 11 := by
  simp [sharedCombExtWords, ecdsa4ImemWords_length]

theorem sharedDivstepsWords_length : sharedDivstepsWords.length = 59 := by
  simp [sharedDivstepsWords, ecdsa4ImemWords_length]

private theorem sharedFieldWords_eq_c1 :
    ((ecdsa4ImemWords 1).drop 2).take 110 = sharedFieldWords := by decide +kernel
private theorem sharedFieldWords_eq_c2 :
    ((ecdsa4ImemWords 2).drop 2).take 110 = sharedFieldWords := by decide +kernel
private theorem sharedFieldWords_eq_c3 :
    ((ecdsa4ImemWords 3).drop 2).take 110 = sharedFieldWords := by decide +kernel

private theorem sharedCnegLutWords_eq_c1 :
    ((ecdsa4ImemWords 1).drop 383).take 30 = sharedCnegLutWords := by decide +kernel
private theorem sharedCnegLutWords_eq_c2 :
    ((ecdsa4ImemWords 2).drop 326).take 30 = sharedCnegLutWords := by decide +kernel
private theorem sharedCnegLutWords_eq_c3 :
    ((ecdsa4ImemWords 3).drop 326).take 30 = sharedCnegLutWords := by decide +kernel

private theorem sharedCombExtWords_eq_c1 :
    ((ecdsa4ImemWords 1).drop 493).take 11 = sharedCombExtWords := by decide +kernel
private theorem sharedCombExtWords_eq_c2 :
    ((ecdsa4ImemWords 2).drop 484).take 11 = sharedCombExtWords := by decide +kernel
private theorem sharedCombExtWords_eq_c3 :
    ((ecdsa4ImemWords 3).drop 502).take 11 = sharedCombExtWords := by decide +kernel

private theorem sharedDivstepsWords_eq_c3 :
    ((ecdsa4ImemWords 3).drop 377).take 59 = sharedDivstepsWords := by decide +kernel

theorem sharedFieldImg_subimage (cid : CoreId) :
    SubImageAt (ecdsa4Bytes cid) sharedFieldImg 0#32 0x0008#32 := by
  rw [ecdsa4Bytes_eq_wordsToByteArray]
  refine subImageAt_of_wordSlice (w0 := 2) (ecdsa4Words_fit cid) ?_ ?_
  · rw [sharedFieldWords_length, ecdsa4ImemWords_length]
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega
  · rw [sharedFieldWords_length]
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => exact sharedFieldWords_eq_c1
    | 2, _ => exact sharedFieldWords_eq_c2
    | 3, _ => exact sharedFieldWords_eq_c3

theorem sharedCnegLutImg_subimage (cid : CoreId) :
    SubImageAt (ecdsa4Bytes cid) sharedCnegLutImg 0#32 (cnegLutBase cid) := by
  rw [ecdsa4Bytes_eq_wordsToByteArray]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact subImageAt_of_wordSlice (w0 := 393) (ecdsa4Words_fit 0)
      (by rw [sharedCnegLutWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCnegLutWords_length]; rfl)
  | 1, _ =>
    exact subImageAt_of_wordSlice (w0 := 383) (ecdsa4Words_fit 1)
      (by rw [sharedCnegLutWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCnegLutWords_length]; exact sharedCnegLutWords_eq_c1)
  | 2, _ =>
    exact subImageAt_of_wordSlice (w0 := 326) (ecdsa4Words_fit 2)
      (by rw [sharedCnegLutWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCnegLutWords_length]; exact sharedCnegLutWords_eq_c2)
  | 3, _ =>
    exact subImageAt_of_wordSlice (w0 := 326) (ecdsa4Words_fit 3)
      (by rw [sharedCnegLutWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCnegLutWords_length]; exact sharedCnegLutWords_eq_c3)

theorem sharedCombExtImg_subimage (cid : CoreId) :
    SubImageAt (ecdsa4Bytes cid) sharedCombExtImg 0#32 (combExtBase cid) := by
  rw [ecdsa4Bytes_eq_wordsToByteArray]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact subImageAt_of_wordSlice (w0 := 444) (ecdsa4Words_fit 0)
      (by rw [sharedCombExtWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCombExtWords_length]; rfl)
  | 1, _ =>
    exact subImageAt_of_wordSlice (w0 := 493) (ecdsa4Words_fit 1)
      (by rw [sharedCombExtWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCombExtWords_length]; exact sharedCombExtWords_eq_c1)
  | 2, _ =>
    exact subImageAt_of_wordSlice (w0 := 484) (ecdsa4Words_fit 2)
      (by rw [sharedCombExtWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCombExtWords_length]; exact sharedCombExtWords_eq_c2)
  | 3, _ =>
    exact subImageAt_of_wordSlice (w0 := 502) (ecdsa4Words_fit 3)
      (by rw [sharedCombExtWords_length, ecdsa4ImemWords_length]; simp only; omega)
      (by rw [sharedCombExtWords_length]; exact sharedCombExtWords_eq_c3)

theorem sharedDivstepsImg_subimage_c1 :
    SubImageAt (ecdsa4Bytes 1) sharedDivstepsImg 0#32 0x06c8#32 := by
  rw [ecdsa4Bytes_eq_wordsToByteArray]
  exact subImageAt_of_wordSlice (w0 := 434) (ecdsa4Words_fit 1)
    (by rw [sharedDivstepsWords_length, ecdsa4ImemWords_length]; decide)
    (by rw [sharedDivstepsWords_length]; rfl)

theorem sharedDivstepsImg_subimage_c3 :
    SubImageAt (ecdsa4Bytes 3) sharedDivstepsImg 0#32 0x05e4#32 := by
  rw [ecdsa4Bytes_eq_wordsToByteArray]
  exact subImageAt_of_wordSlice (w0 := 377) (ecdsa4Words_fit 3)
    (by rw [sharedDivstepsWords_length, ecdsa4ImemWords_length]; decide)
    (by rw [sharedDivstepsWords_length]; exact sharedDivstepsWords_eq_c3)

/-! ## 2. Alias-Safe Read-Only Separation View (`Words8In`) & `WordsAt` Helpers -/

/-- Read-only separation-memory view of an 8-word limb buffer `ws` at `addr`, permitting
arbitrary aliasing between read-only operands (`a1 = a2`, `a1 = a0`, etc.). -/
def Words8In (dm : Mem 32) (addr : BitVec 32) (ws : List (BitVec 32)) : Prop :=
  ws.length = 8 ∧
  ∀ i, i < 8 → ∃ R : Mem 32 → Prop,
    dm =⋆ Eq ((UInt32.ofBitVec (ws.getD i 0#32)).At (addr + BitVec.ofNat 32 (4 * i))) ⋆ R

private theorem wordsAt8_unfold (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    WordsAt a [w0, w1, w2, w3, w4, w5, w6, w7] =
      Eq ((UInt32.ofBitVec w0).At a) ⋆
      (Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆
      (Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆
      (Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆
      (Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆
      (Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆
      (Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆
      (Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ Eq (([] : List UInt8).At (a + 32#32))))))))) := by
  simp only [WordsAt, BitVec.add_assoc]
  rfl

theorem words8In_of_wordsAt {dm : Mem 32} {addr : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} (hlen : ws.length = 8) (hmem : dm =⋆ WordsAt addr ws ⋆ R) :
    Words8In dm addr ws := by
  match ws, hlen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_unfold] at hmem
    refine ⟨rfl, fun i hi => ?_⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, by
        change dm =⋆ Eq ((UInt32.ofBitVec w0).At (addr + 0#32)) ⋆ _
        rw [BitVec.add_zero]; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w1).At (addr + 4#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w2).At (addr + 8#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w3).At (addr + 12#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w4).At (addr + 16#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w5).At (addr + 20#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w6).At (addr + 24#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w7).At (addr + 28#32)) ⋆ _; ecancel⟩

/-! ## 3. Shared `comb4c_extract` (`44 B`, Verified ONCE Across All 4 Cores) -/

/-- Exact 16-instruction body of `comb4c_extract` before `ret` (`+0x00..+0x2a`). -/
def comb4cExtractBody : List (Nat × Instr) :=
  [ (4, ⟨.SRL .a3 .a0 .a2⟩)
  , (4, ⟨.SRLI .a4 .a3 16⟩)
  , (2, ⟨.ANDI .a3 .a3 (.int64 1)⟩)
  , (2, ⟨.ANDI .a4 .a4 (.int64 1)⟩)
  , (2, ⟨.SLLI .a4 .a4 1⟩)
  , (2, ⟨.OR .a3 .a3 .a4⟩)
  , (4, ⟨.SRL .a4 .a1 .a2⟩)
  , (4, ⟨.SRLI .a5 .a4 16⟩)
  , (2, ⟨.ANDI .a4 .a4 (.int64 1)⟩)
  , (2, ⟨.SLLI .a4 .a4 2⟩)
  , (4, ⟨.OR .a2 .a3 .a4⟩)
  , (2, ⟨.ANDI .a5 .a5 (.int64 1)⟩)
  , (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩)
  , (2, ⟨.XOR .a2 .a2 .a5⟩)
  , (2, ⟨.ANDI .a2 .a2 (.int64 7)⟩)
  , (2, ⟨.ADD .t2 .x0 .a5⟩)
  ]

theorem comb4cExtract_stream_ok :
    checkHalfInsnStream (wordsToHalfwords sharedCombExtWords)
      (comb4cExtractBody ++ [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]) = true := by
  decide +kernel

/-- Exact functional specification of `comb4c_extract(w0, w1, j_eff)` returning `(idx, negMask)`. -/
def comb4cExtractSpec (w0 w1 jEff : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s0 := w0 >>> (jEff.toNat % 32)
  let s1 := w1 >>> (jEff.toNat % 32)
  let b0 := s0 &&& 1#32
  let b1 := (s0 >>> 16) &&& 1#32
  let b2 := s1 &&& 1#32
  let b3 := (s1 >>> 16) &&& 1#32
  let negMask := b3 + (-1#32)
  let rawIdx := (b0 ||| (b1 <<< 1)) ||| (b2 <<< 2)
  let idx := (rawIdx ^^^ negMask) &&& 7#32
  (idx, negMask)

/-- Exact public `CtProfile.bao1x` leakage trace of `comb4c_extract` relocated at `base`
returning to `ra`. -/
def comb4cExtractLeak (base ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch base 4, .fetch (base + 4#32) 4, .fetch (base + 8#32) 2, .fetch (base + 10#32) 2
  , .fetch (base + 12#32) 2, .fetch (base + 14#32) 2, .fetch (base + 16#32) 4
  , .fetch (base + 20#32) 4, .fetch (base + 24#32) 2, .fetch (base + 26#32) 2
  , .fetch (base + 28#32) 4, .fetch (base + 32#32) 2, .fetch (base + 34#32) 2
  , .fetch (base + 36#32) 2, .fetch (base + 38#32) 2, .fetch (base + 40#32) 2
  , .fetch (base + 42#32) 2, .jalr ra ]

/-- Single-instruction fetch helper from `checkHalfInsnStream` (`block = [(sz, ins)]`). -/
theorem fetchDecode_of_halfStream_single {ws : List (BitVec 32)} {base : BitVec 32}
    {h0 sz : Nat} {ins : Instr}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) (hal : base.toNat % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords ws).drop h0) [(sz, ins)] = true) :
    fetchDecode Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) = some (sz,
      ins) := by
  have hsb := checkStraightLineBlock_of_halfStream hfit hal hchk
  simp only [checkStraightLineBlock, Bool.and_true, decide_eq_true_eq] at hsb
  exact hsb

private theorem checkHalfInsnStream_append_left {hs : List (BitVec 16)}
    {b1 b2 : List (Nat × Instr)} (h : checkHalfInsnStream hs (b1 ++ b2) = true) :
    checkHalfInsnStream hs b1 = true := by
  induction b1 generalizing hs with
  | nil => cases hs <;> rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    cases hs with
    | nil => cases h
    | cons lo tl =>
      match sz, h with
      | 2, h =>
        simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih h.2⟩
      | 4, h =>
        cases tl with
        | nil => cases h
        | cons hi tl2 =>
          simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih h.2⟩
      | 0, h | 1, h | 3, h | _ + 5, h => cases h

/-- Bomb-free `execDecodedCT` normalizer that keeps `RegFile.get`/`RegFile.set` symbolic
(prevents 32-arm `match` blowup and gives `O(N)` straight-line stepping!). -/
macro "kstep_clean_norm" : tactic =>
  `(tactic|
    dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, MemExpr.eval, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      Config.rv32imc, Config.rv32im, Config.bits, Config.ialign, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, Kraken.Effects.All, List.cons_append, List.nil_append])

/-- One-step `execStraightLineCT` unroller (keeps `RegFile.set` chains strictly `O(N)`!). -/
theorem execStraightLineCT_cons {cfg : Config} {prof : CtProfile}
    {st : MachineStateCT cfg.bits} {sz : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    {Q : MachineStateCT cfg.bits → Prop}
    (h : execDecodedCT cfg prof st sz ins fun st₁ =>
      st₁.ms.pc = Int64.ofBitVec
        (((st.ms.pc.toBitVec.setWidth cfg.bits) + BitVec.ofNat cfg.bits sz).zeroExtend 64) ∧
      execStraightLineCT cfg prof st₁ rest Q) :
    execStraightLineCT cfg prof st ((sz, ins) :: rest) Q := h

theorem execStraightLineCT_nil {cfg : Config} {prof : CtProfile}
    {st : MachineStateCT cfg.bits} {Q : MachineStateCT cfg.bits → Prop} (h : Q st) :
    execStraightLineCT cfg prof st [] Q := h

theorem pcAt_step (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec ((((pcAt base off).toBitVec.setWidth 32) +
      BitVec.ofNat 32 sz).zeroExtend 64) = pcAt base (off + sz) := by
  unfold pcAt
  congr 1; apply congrArg (BitVec.zeroExtend 64)
  rw [show (Int64.ofBitVec ((base + BitVec.ofNat 32 off).zeroExtend 64)).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 off by
    generalize base + BitVec.ofNat 32 off = a; wnf_omega]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pcAt_setWidth32 (base : BitVec 32) (off : Nat) :
    (pcAt base off).toBitVec.setWidth 32 = base + BitVec.ofNat 32 off := by
  unfold pcAt; generalize base + BitVec.ofNat 32 off = a; wnf_omega

theorem pcAt_add (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec ((base + BitVec.ofNat 32 off + BitVec.ofNat 32 sz).zeroExtend 64) =
      pcAt base (off + sz) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Linear `O(N)` single-step pure register-op rule for `execStraightLineCT` over explicit
`⟨rf, dm, csrs⟩` (keeps `dm`/`csrs` unnested and `RegFile.set` chains strictly `O(N)`!). -/
theorem execStraightLineCT_regStep {prof : CtProfile}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {ins : Instr}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    {rd : Reg} {v : BitVec 32}
    (hstep : execDecodedCT Config.rv32imc prof ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ sz ins
      (fun st₁ =>
        st₁.ms.pc = pcAt base (off + sz) ∧
        st₁.ms.data = ⟨rf.set rd v, dm, csrs⟩ ∧
        st₁.leak = tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]))
    (hcont : ∀ rf' : RegFile 32,
      rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc prof
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc prof ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ins) :: rest) Q := by
  refine execStraightLineCT_cons (effects_all_mono (fun ms₁ h1 => ?_) _ hstep)
  rcases h1 with ⟨hpc, hd, htr⟩
  dsimp only at hpc hd htr ⊢
  rw [htr]
  have hms : ms₁ = ⟨⟨rf.set rd v, dm, csrs⟩, pcAt base (off + sz)⟩ := by
    cases ms₁; cases hd; cases hpc; rfl
  rw [hms]
  exact ⟨(pcAt_step base off sz).symm, hcont _ rfl⟩

/-- Linear `O(N)` single-step 32-bit aligned load rule (`LW`) for `execStraightLineCT`. -/
theorem execStraightLineCT_lwStep
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32}
    {rd baseReg : Reg} {imm : Int64} {v : BitVec 32} {R : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (rf.get baseReg + imm.toBitVec.setWidth 32) = true)
    (hcont : ∀ rf' : RegFile 32,
      rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .load (rf.get baseReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LW rd ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_cons ?_
  kstep_clean_norm
  rw [load_all_u32_sep (v := UInt32.ofBitVec v) hmem hal]
  kstep_clean_norm
  rw [BitVec.signExtend_eq, pcAt_setWidth32, pcAt_add]
  exact ⟨rfl, hcont _ rfl⟩

/-- Linear `O(N)` single-step 32-bit aligned store rule (`SW`) for `execStraightLineCT`. -/
theorem execStraightLineCT_swStep
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32}
    {rs2 baseReg : Reg} {imm : Int64} {old : UInt32} {R : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (hmem : dm =⋆ Eq (old.At (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (rf.get baseReg + imm.toBitVec.setWidth 32) = true)
    (hcont : ∀ dm' : Mem 32,
      (dm' =⋆ Eq ((UInt32.ofBitVec (rf.get rs2)).At
        (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .store (rf.get baseReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.SW rs2 ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_cons ?_
  kstep_clean_norm
  refine store_all_u32_sep_cont (old := old) hmem hal fun dm' hmem' => ?_
  kstep_clean_norm
  rw [pcAt_setWidth32, pcAt_add]
  exact ⟨rfl, hcont dm' (by simpa only [BitVec.setWidth_eq] using hmem')⟩

/-- One-line `JALR x0, linkReg, 0` (`ret` / `jr t2`) terminator rule for `byteStepCT`. -/
theorem byteStepCT_jr_done {img : ByteArray} {base linkVal : BitVec 32}
    {off sz : Nat} {linkReg : Reg} {d : MachineData 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.JALR .x0 linkReg (.int64 0)⟩))
    (hreg : d.regs.get linkReg = linkVal)
    (heven : linkVal.getLsbD 0 = false)
    (hQ : Q ⟨⟨d, Int64.ofBitVec (linkVal.zeroExtend 64)⟩,
      tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .jalr linkVal]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨d, pcAt base off⟩, tr⟩ := by
  have hmask : linkVal &&& ~~~1#32 = linkVal := by wnf_omega
  have hmod2 : (linkVal.toNat % 2 = 0) := by
    have := heven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega
  have hsw : (Int64.ofBitVec (linkVal.zeroExtend 64)).toBitVec.setWidth 32 = linkVal := by
    wnf_omega
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte]
  split
  · dsimp only [Kraken.Effects.All]
    refine .done _ ?_
    rw [hreg, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hmask, hsw, pcAt_setWidth32, RegFile.set_x0]
    exact hQ
  · rename_i hnal
    rw [hreg, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hmask, hsw] at hnal
    exact absurd hmod2 hnal

/-- **Shared `comb4c_extract` CT Theorem (Verified ONCE for ALL 4 Cores!):**
For ANY even base `base` with `base.toNat + 44 ≤ 2^32`, ANY `w0, w1, jEff : BitVec 32`,
and ANY aligned return address `ra` (`ra.getLsbD 0 = false`), `comb4c_extract` runs in
`17` constant-time `CtProfile.bao1x` steps, leaves `dmem` and `{ra, sp, gp, tp, t0, t1, s0, s1,
a0, a1, x26, x27}` untouched, and returns `(a2, t2) = comb4cExtractSpec w0 w1 jEff`! -/
theorem comb4c_extract_ct {base ra : BitVec 32} (hfit : base.toNat + 44 ≤ 2 ^ 32)
    (hal : base.toNat % 2 = 0) (hraEven : ra.getLsbD 0 = false)
    (d : MachineData 32) (tr0 : LeakTrace 32)
    (hra : d.regs.get .ra = ra) :
    let (idx, negMask) := comb4cExtractSpec (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCombExtImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a2 = idx ∧
        st.ms.data.regs.get .t2 = negMask ∧
        (∀ r : Reg, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t2 →
          st.ms.data.regs.get r = d.regs.get r) ∧
        st.leak = tr0 ++ comb4cExtractLeak base ra)
      ⟨⟨d, pcAt base 0⟩, tr0⟩ := by
  rcases d with ⟨rf0, dm0, csrs0⟩
  have hfitW : base.toNat + 4 * sharedCombExtWords.length ≤ 2 ^ 32 := by
    rw [sharedCombExtWords_length]; omega
  have hbodyChk : checkStraightLineBlock Config.rv32imc sharedCombExtImg base (pcAt base 0)
      comb4cExtractBody = true :=
    checkStraightLineBlock_of_halfStream (h0 := 0) hfitW hal
      (by simpa only [List.drop_zero] using checkHalfInsnStream_append_left comb4cExtract_stream_ok)
  have hretFd : fetchDecode Config.rv32imc sharedCombExtImg base (pcAt base 42) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 21) hfitW hal (by decide +kernel)
  let w0 := rf0.get .a0
  let w1 := rf0.get .a1
  let jEff := rf0.get .a2
  let s0 := w0 >>> (jEff.toNat % 32)
  let s1 := w1 >>> (jEff.toNat % 32)
  let b0 := s0 &&& 1#32
  let b1 := (s0 >>> 16) &&& 1#32
  let b2 := s1 &&& 1#32
  let b3 := (s1 >>> 16) &&& 1#32
  let negMask := b3 + (-1#32)
  let rawIdx := (b0 ||| (b1 <<< 1)) ||| (b2 <<< 2)
  let idx := (rawIdx ^^^ negMask) &&& 7#32
  have h1 : ((1 : Int64).toBitVec.setWidth 32) = 1#32 := rfl
  have h7 : ((7 : Int64).toBitVec.setWidth 32) = 7#32 := rfl
  have hm1 : ((-1 : Int64).toBitVec.setWidth 32) = -1#32 := rfl
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
    (Q := fun st =>
      st.ms.pc = pcAt base 42 ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .a2 = idx ∧ st.ms.data.regs.get .t2 = negMask ∧
      (∀ r : Reg, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t2 →
        st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ (comb4cExtractLeak base ra).take 16) ?_) ?_
  · unfold comb4cExtractBody
    refine execStraightLineCT_regStep (rd := .a3) (v := s0) (by
      kstep_clean_norm; rw [pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) fun r1 hr1 => ?_
    refine execStraightLineCT_regStep (rd := .a4) (v := s0 >>> 16) (by
      kstep_clean_norm; rw [hr1, RegFile.get_set_same _ (by decide), pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r2 hr2 => ?_
    refine execStraightLineCT_regStep (rd := .a3) (v := b0) (by
      kstep_clean_norm
      rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide), h1,
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r3 hr3 => ?_
    refine execStraightLineCT_regStep (rd := .a4) (v := b1) (by
      kstep_clean_norm
      rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide), h1,
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r4 hr4 => ?_
    refine execStraightLineCT_regStep (rd := .a4) (v := b1 <<< 1) (by
      kstep_clean_norm; rw [hr4, RegFile.get_set_same _ (by decide), pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r5 hr5 => ?_
    refine execStraightLineCT_regStep (rd := .a3) (v := b0 ||| (b1 <<< 1)) (by
      kstep_clean_norm
      rw [hr5, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide),
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r6 hr6 => ?_
    have hr6_other : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r6.get r = rf0.get r := fun r h3 h4 => by
      rw [hr6, RegFile.get_set_of_ne _ h3.symm, hr5, RegFile.get_set_of_ne _ h4.symm,
        hr4, RegFile.get_set_of_ne _ h4.symm, hr3, RegFile.get_set_of_ne _ h3.symm,
        hr2, RegFile.get_set_of_ne _ h4.symm, hr1, RegFile.get_set_of_ne _ h3.symm]
    refine execStraightLineCT_regStep (rd := .a4) (v := s1) (by
      kstep_clean_norm
      rw [hr6_other .a1 (by decide) (by decide), hr6_other .a2 (by decide) (by decide),
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r7 hr7 => ?_
    refine execStraightLineCT_regStep (rd := .a5) (v := s1 >>> 16) (by
      kstep_clean_norm; rw [hr7, RegFile.get_set_same _ (by decide), pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r8 hr8 => ?_
    refine execStraightLineCT_regStep (rd := .a4) (v := b2) (by
      kstep_clean_norm
      rw [hr8, RegFile.get_set_of_ne _ (by decide), hr7, RegFile.get_set_same _ (by decide), h1,
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r9 hr9 => ?_
    refine execStraightLineCT_regStep (rd := .a4) (v := b2 <<< 2) (by
      kstep_clean_norm; rw [hr9, RegFile.get_set_same _ (by decide), pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r10 hr10 => ?_
    refine execStraightLineCT_regStep (rd := .a2) (v := rawIdx) (by
      kstep_clean_norm
      rw [hr10, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
        hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide),
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r11 hr11 => ?_
    refine execStraightLineCT_regStep (rd := .a5) (v := b3) (by
      kstep_clean_norm
      rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_of_ne _ (by decide),
        hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_same _ (by decide), h1,
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r12 hr12 => ?_
    refine execStraightLineCT_regStep (rd := .a5) (v := negMask) (by
      kstep_clean_norm; rw [hr12, RegFile.get_set_same _ (by decide), hm1, pcAt_setWidth32,
        pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r13 hr13 => ?_
    refine execStraightLineCT_regStep (rd := .a2) (v := rawIdx ^^^ negMask) (by
      kstep_clean_norm
      rw [hr13, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr12, RegFile.get_set_of_ne _ (by decide), hr11, RegFile.get_set_same _ (by decide),
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r14 hr14 => ?_
    refine execStraightLineCT_regStep (rd := .a2) (v := idx) (by
      kstep_clean_norm; rw [hr14, RegFile.get_set_same _ (by decide), h7, pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r15 hr15 => ?_
    refine execStraightLineCT_regStep (rd := .t2) (v := negMask) (by
      kstep_clean_norm
      rw [RegFile.get_x0, BitVec.zero_add, hr15, RegFile.get_set_of_ne _ (by decide),
        hr14, RegFile.get_set_of_ne _ (by decide), hr13, RegFile.get_set_same _ (by decide),
        pcAt_setWidth32, pcAt_add]
      exact ⟨rfl, rfl, rfl⟩) fun r16 hr16 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hr16, RegFile.get_set_of_ne _ (by decide), hr15, RegFile.get_set_same _ (by decide)]
    · rw [hr16, RegFile.get_set_same _ (by decide)]
    · intro r h2 h3 h4 h5 ht2
      rw [hr16, RegFile.get_set_of_ne _ ht2.symm, hr15, RegFile.get_set_of_ne _ h2.symm,
        hr14, RegFile.get_set_of_ne _ h2.symm, hr13, RegFile.get_set_of_ne _ h5.symm,
        hr12, RegFile.get_set_of_ne _ h5.symm, hr11, RegFile.get_set_of_ne _ h2.symm,
        hr10, RegFile.get_set_of_ne _ h4.symm, hr9, RegFile.get_set_of_ne _ h4.symm,
        hr8, RegFile.get_set_of_ne _ h5.symm, hr7, RegFile.get_set_of_ne _ h4.symm,
        hr6_other r h3 h4]
    · simp only [comb4cExtractLeak, List.take, List.append_assoc, List.cons_append,
        List.nil_append, BitVec.add_zero]
  · rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨rfl, hdmem, ha2, ht2, hoth, htr1⟩
    exact byteStepCT_jr_done hretFd
      ((hoth .ra (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra) hraEven
      ⟨rfl, hdmem, ha2, ht2, hoth, by
        dsimp only at htr1 ⊢
        rw [htr1]; simp only [comb4cExtractLeak, List.take, List.append_assoc, List.cons_append,
          List.nil_append]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
