/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsVerify
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.VerifySpecMath
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Native `BioKrakenKit v2` Stepping, `SeparationMem` Word Arrays, & `.rodata` (`Verify1Bio.Common`)

Built 100% natively on `Kraken.RISCV.ByteSem`, `Kraken.SeparationMem`, `KrakenKit.ByteCtStep`,
`KrakenKit.SeqCore`, and `BioIsa.KrakenBridgeScratch`:
1. Exact linked `.text` image `verify1TextImg` (`2,970` B, `[0x0000, 0x0b9a)`) and `O(chunks)`
   kernel-fast chunked fetch/purity lookup (`chunkedHwAt`, `chunkedFetch`, `chunkedPure`).
2. `verifyStep` (pure `byteStep1 Config.rv32imc verify1TextImg 0#32` gated by `chunkedPure`)
   with 1-step `verifyStep_fetch` and reflective multi-step `verifyBlock_sound`.
3. Alias-safe `SeparationMem` word-array & halfword-array combinators (`WordsAt`, `HalfsAt`,
   `MemHasBytes`, `MemHasU32`, `MemHasU16`, `MemHasWords`, `MemHasHalfs`, `NonPartialOverlap`,
   `load_all_u32_of_has`, `load_all_u16_of_has`, `store_wordsAt_idx_cont`,
   `storeInt_preserves_hasBytes`) with zero `Kraken.RISCV.isAligned_add_of_aligned` usage.
4. Linked `.rodata` (`[0x0b9c, 0x0d24)`, `HasVerifyRodata`) projections and `evalWords32`
   certificates for all constants and micro-op programs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Linked `p256_verify_1core` Image & Kernel-Fast Chunked Decode -/

/-- Executable `.text` byte image of `p256_verify_1core` (`[0x0000, 0x0b9a)`, `2,970` bytes,
excluding only the 2-byte `0x0000` halt trap at `0x0b9a` and `.rodata` at `[0x0b9c, 0x0d24)`). -/
noncomputable def verify1TextImg : ByteArray :=
  bioHalfwordsToBytes p256_verify_1core.execHalfwords

/-- Executable `.text` 64-halfword chunks of `p256_verify_1core`. -/
abbrev verify1Chunks : List (List (BitVec 16)) := p256_verify_1core.execChunks

/-- Kernel-fast `O(24 + 64)` halfword lookup directly over chunked `.text`. -/
def chunkedHwAt : List (List (BitVec 16)) → Nat → BitVec 16
  | [], _ => 0#16
  | c :: rest, k =>
    if k < c.length then c.getD k 0#16 else chunkedHwAt rest (k - c.length)

/-- Kernel-fast chunked RV32IMC decode at halfword index `k` (PC `2 * k`). -/
def chunkedFetch (cs : List (List (BitVec 16))) (k : Nat) : Option (Nat × Instr) :=
  let lo := chunkedHwAt cs k
  if lo.extractLsb' 0 2 == 3#2 then
    (decode32 .RV32 (chunkedHwAt cs (k + 1) ++ lo)).map (4, ·)
  else
    (decode16 .RV32 lo).map (2, ·)

/-- Kernel-fast chunked pure RV32IMC + `{x26, x27}` scratch check at halfword index `k`. -/
def chunkedPure (cs : List (List (BitVec 16))) (k : Nat) : Bool :=
  let lo := chunkedHwAt cs k
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo (chunkedHwAt cs (k + 1) ++ lo) with
    | some d => isPureRv32eScratchBioInstr d
    | none => false
  else
    match bioDecode lo (0#16 ++ lo) with
    | some d => isPureRv32eScratchBioInstr d
    | none => false

theorem verify1_execHalfwords_len : p256_verify_1core.execHalfwords.length = 1485 := by
  rw [BioCryptoImage.execHalfwords, List.length_flatten]
  decide

private theorem byteArray_size_push (ba : ByteArray) (b : UInt8) :
    (ba.push b).size = ba.size + 1 :=
  ByteArray.size_push

private theorem byteAt_push (ba : ByteArray) (b : UInt8) (i : Nat) (hi : i < ba.size + 1) :
    byteAt (ba.push b) i = if i < ba.size then byteAt ba i else b := by
  have hsz : (ba.push b).size = ba.size + 1 := byteArray_size_push ba b
  unfold byteAt
  rw [dite_eq_left (hsz.symm ▸ hi)]
  have heq : (ba.push b)[i]'(hsz.symm ▸ hi) =
      (ba.data.push b)[i]'((Array.size_push ..).symm ▸ hi) := rfl
  rw [heq, Array.getElem_push]
  by_cases hlt : i < ba.size
  · have hlt' : i < ba.data.size := hlt
    rw [dite_eq_left hlt', ite_eq_left hlt, dite_eq_left hlt]
    rfl
  · have hlt' : ¬ i < ba.data.size := hlt
    rw [dite_eq_right hlt', ite_eq_right hlt]

private theorem foldl_push2_spec (hs : List (BitVec 16)) (acc : ByteArray) :
    let step (ba : ByteArray) (h : BitVec 16) : ByteArray :=
      (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push (UInt8.ofBitVec (h.extractLsb' 8 8))
    let res := hs.foldl step acc
    res.size = acc.size + 2 * hs.length ∧
    (∀ i, i < acc.size → byteAt res i = byteAt acc i) ∧
    (∀ k (hk : k < hs.length),
      byteAt res (acc.size + 2 * k) = UInt8.ofBitVec (hs[k].extractLsb' 0 8) ∧
      byteAt res (acc.size + 2 * k + 1) = UInt8.ofBitVec (hs[k].extractLsb' 8 8)) := by
  induction hs generalizing acc with
  | nil => exact ⟨by simp, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons h rest ih =>
    intro step
    let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
    let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
    let acc1 := (acc.push b0).push b1
    have hacc1Sz : acc1.size = acc.size + 2 := by
      dsimp only [acc1]
      rw [byteArray_size_push, byteArray_size_push]
    have hacc1Old : ∀ i, i < acc.size → byteAt acc1 i = byteAt acc i := fun i hi => by
      dsimp only [acc1]
      rw [byteAt_push _ _ i (by rw [byteArray_size_push]; omega),
        ite_eq_left (by rw [byteArray_size_push]; omega),
        byteAt_push _ _ i (by omega), ite_eq_left hi]
    have hacc1B0 : byteAt acc1 acc.size = b0 := by
      dsimp only [acc1]
      rw [byteAt_push _ _ acc.size (by rw [byteArray_size_push]; omega),
        ite_eq_left (by rw [byteArray_size_push]; omega),
        byteAt_push _ _ acc.size (by omega), ite_eq_right (Nat.lt_irrefl _)]
    have hacc1B1 : byteAt acc1 (acc.size + 1) = b1 := by
      dsimp only [acc1]
      rw [byteAt_push _ _ (acc.size + 1) (by rw [byteArray_size_push]; omega),
        ite_eq_right (by rw [byteArray_size_push]; omega)]
    obtain ⟨hsz, hold, hnew⟩ := ih acc1
    have hfold : List.foldl step acc (h :: rest) = List.foldl step acc1 rest := rfl
    refine ⟨?_, fun i hi => ?_, fun k hk => ?_⟩
    · rw [hfold, hsz, hacc1Sz, List.length_cons]
      omega
    · rw [hfold]
      exact (hold i (by omega)).trans (hacc1Old i hi)
    · rw [hfold]
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        exact ⟨(hold acc.size (by omega)).trans hacc1B0,
          (hold (acc.size + 1) (by omega)).trans hacc1B1⟩
      | succ j =>
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hk
        have ⟨h0, h1⟩ := hnew j hj
        have hidx0 : acc1.size + 2 * j = acc.size + 2 * (j + 1) := by omega
        have hidx1 : acc1.size + 2 * j + 1 = acc.size + 2 * (j + 1) + 1 := by omega
        rw [hidx0] at h0
        rw [hidx1] at h1
        exact ⟨h0, h1⟩

theorem verify1TextImg_size : verify1TextImg.size = 2970 := by
  have ⟨hsz, _, _⟩ := foldl_push2_spec p256_verify_1core.execHalfwords ByteArray.empty
  have hdef : verify1TextImg = p256_verify_1core.execHalfwords.foldl
      (fun ba h => (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
        (UInt8.ofBitVec (h.extractLsb' 8 8))) ByteArray.empty := rfl
  rw [hdef, hsz, verify1_execHalfwords_len]
  rfl

private theorem flatten_getElem_eq_chunkedHwAt :
    ∀ (cs : List (List (BitVec 16))) (k : Nat) (hk : k < cs.flatten.length),
      cs.flatten[k] = chunkedHwAt cs k
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | c :: rest, k, hk => by
    simp only [List.flatten_cons, List.length_append] at hk ⊢
    unfold chunkedHwAt
    by_cases hlt : k < c.length
    · simp only [hlt, ↓reduceIte, List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      exact flatten_getElem_eq_chunkedHwAt rest (k - c.length) (by omega)

theorem readU16LE_verify1TextImg {k : Nat} (hk : k < 1485) :
    readU16LE verify1TextImg (2 * k) = chunkedHwAt verify1Chunks k := by
  have ⟨_, _, hnew⟩ := foldl_push2_spec p256_verify_1core.execHalfwords ByteArray.empty
  have ⟨h0, h1⟩ := hnew k (verify1_execHalfwords_len.symm ▸ hk)
  have hEmptySz : ByteArray.empty.size = 0 := rfl
  rw [hEmptySz, Nat.zero_add] at h0 h1
  have hdef : verify1TextImg = p256_verify_1core.execHalfwords.foldl
      (fun ba h => (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
        (UInt8.ofBitVec (h.extractLsb' 8 8))) ByteArray.empty := rfl
  unfold readU16LE
  rw [hdef, h1, h0, UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec]
  rw [show p256_verify_1core.execHalfwords[k]'(verify1_execHalfwords_len.symm ▸ hk) =
      chunkedHwAt verify1Chunks k from
    flatten_getElem_eq_chunkedHwAt verify1Chunks k (verify1_execHalfwords_len.symm ▸ hk)]
  wnf_omega

theorem readU32LE_verify1TextImg {k : Nat} (hk : k + 1 < 1485) :
    readU32LE verify1TextImg (2 * k) =
      chunkedHwAt verify1Chunks (k + 1) ++ chunkedHwAt verify1Chunks k := by
  have hlo := readU16LE_verify1TextImg (k := k) (by omega)
  have hhi := readU16LE_verify1TextImg (k := k + 1) hk
  rw [← hhi, ← hlo]
  unfold readU32LE readU16LE
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  wnf_omega

private theorem pcInImage_generic {img : ByteArray} {pc : Nat}
    (hsz : img.size = 2970) (hlt : pc < 2970) :
    pcInImage 0#32 img.size (Int64.ofNat pc) := by
  have hto : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    omega
  refine ⟨by rw [hsz]; decide, ?_, ?_⟩ <;>
    simp only [hto, hsz, BitVec.toNat_ofNat] <;> omega

private theorem fetchDecode_generic {img : ByteArray} {pc : Nat} {lo hi : BitVec 16}
    (hsz : img.size = 2970) (heven : pc % 2 = 0) (hbound : pc + 4 ≤ 2970)
    (h16 : readU16LE img pc = lo) (h32 : readU32LE img pc = hi ++ lo) :
    fetchDecode Config.rv32imc img 0#32 (Int64.ofNat pc) =
      if lo.extractLsb' 0 2 == 3#2 then (decode32 .RV32 (hi ++ lo)).map (4, ·)
      else (decode16 .RV32 lo).map (2, ·) := by
  have hto : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    omega
  have hin : pcInImage (0#32 : BitVec Config.rv32imc.bits) img.size (Int64.ofNat pc) :=
    pcInImage_generic hsz (by omega : pc < 2970)
  have hial : Config.rv32imc.ialign = 2 := rfl
  have hext : Config.rv32imc.hasExt32 = false := rfl
  have h0nat : (0#32 : BitVec Config.rv32imc.bits).toNat = 0 := rfl
  unfold fetchDecode
  rw [ite_eq_left hin]
  dsimp only
  rw [hto, hial, heven, ite_eq_left rfl, h0nat, Nat.sub_zero, hsz,
    ite_eq_left (by omega : pc + 2 ≤ 2970), h16]
  by_cases h32b : (lo.extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32b, ite_eq_left h32b, ite_eq_left hbound, hext, h32]
    dsimp only
    cases decode32 .RV32 (hi ++ lo) <;> rfl
  · have hhasC : Config.rv32imc.hasC = true := rfl
    rw [ite_eq_right h32b, ite_eq_right h32b, ite_eq_left hhasC]
    cases decode16 .RV32 lo <;> rfl

theorem fetchDecode_verify1TextImg_eq {pc : Nat} (heven : pc % 2 = 0) (hbound : pc + 4 ≤ 2970) :
    fetchDecode Config.rv32imc verify1TextImg 0#32 (Int64.ofNat pc) =
      chunkedFetch verify1Chunks (pc / 2) := by
  have hpc2 : 2 * (pc / 2) = pc := by omega
  have h16 := readU16LE_verify1TextImg (k := pc / 2) (by omega)
  rw [hpc2] at h16
  have h32 := readU32LE_verify1TextImg (k := pc / 2) (by omega)
  rw [hpc2] at h32
  exact fetchDecode_generic verify1TextImg_size heven hbound h16 h32

/-! ## 2. Native `byteStep1` Single-Step & Reflective Straight-Line Block Stepping -/

/-- Native `Kraken.RISCV.ByteSem` step on `verify1TextImg` gated by per-PC `chunkedPure`
(100% pure RV32IMC + Zmmul + `{x26, x27}` scratch; never visits the 5 BIO IO PCs). -/
noncomputable def verifyStep (ms : MachineState 32) (Q : MachineState 32 → Prop) : Prop :=
  let off := ms.pc.toUInt64.toNat
  off % 2 = 0 ∧ off + 4 ≤ 2970 ∧
  chunkedPure verify1Chunks (off / 2) = true ∧
  byteStep1 Config.rv32imc verify1TextImg 0#32 ms Q

private theorem byteStep1_of_fetchDecode {img : ByteArray} {d : MachineData 32}
    {pc sz : Nat} {ins : Instr} {post : MachineState Config.rv32imc.bits → Prop}
    (hsz : img.size = 2970) (heven : pc % 2 = 0) (hbound : pc + 4 ≤ 2970)
    (hfd : fetchDecode Config.rv32imc img 0#32 (Int64.ofNat pc) = some (sz, ins))
    (hcont : (execDecoded Config.rv32imc ⟨d, Int64.ofNat pc⟩ sz ins .done).All post) :
    byteStep1 Config.rv32imc img 0#32 ⟨d, Int64.ofNat pc⟩ post := by
  have hto : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    omega
  have hin : pcInImage (0#32 : BitVec Config.rv32imc.bits) img.size (Int64.ofNat pc) :=
    pcInImage_generic hsz (by omega : pc < 2970)
  have hial : Config.rv32imc.ialign = 2 := rfl
  have hext : Config.rv32imc.hasExt32 = false := rfl
  have h0nat : (0#32 : BitVec Config.rv32imc.bits).toNat = 0 := rfl
  unfold fetchDecode at hfd
  rw [ite_eq_left hin] at hfd
  dsimp only at hfd
  rw [hto, hial, heven, ite_eq_left rfl, h0nat, Nat.sub_zero, hsz,
    ite_eq_left (by omega : pc + 2 ≤ 2970)] at hfd
  unfold byteStep1 stepB
  rw [ite_eq_left hin]
  dsimp only
  rw [hto, hial, heven, ite_eq_left rfl, h0nat, Nat.sub_zero, hsz,
    ite_eq_left (by omega : pc + 2 ≤ 2970)]
  by_cases h32 : ((readU16LE img pc).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32, ite_eq_left hbound, hext] at hfd ⊢
    dsimp only at hfd ⊢
    cases hd : decode32 .RV32 (readU32LE img pc) with
    | none => rw [hd] at hfd; cases hfd
    | some ins' => rw [hd] at hfd; cases hfd; exact hcont
  · have hhasC : Config.rv32imc.hasC = true := rfl
    rw [ite_eq_right h32, ite_eq_left hhasC] at hfd ⊢
    cases hd : decode16 .RV32 (readU16LE img pc) with
    | none => rw [hd] at hfd; cases hfd
    | some ins' => rw [hd] at hfd; cases hfd; exact hcont

/-- Single-step symbolic fetch/decode rule for `Eventually verifyStep` (both 16-bit and 32-bit
instructions via `chunkedFetch` + `chunkedPure`, discharged by `by decide` in < 1 ms). -/
theorem verifyStep_fetch {d : MachineData 32} {pc sz : Nat} {ins : Instr}
    {post : MachineState 32 → Prop}
    (heven : pc % 2 = 0) (hbound : pc + 4 ≤ 2970)
    (hpure : chunkedPure verify1Chunks (pc / 2) = true)
    (hfd : chunkedFetch verify1Chunks (pc / 2) = some (sz, ins))
    (hcont : (execDecoded Config.rv32imc ⟨d, Int64.ofNat pc⟩ sz ins .done).All
      (Eventually verifyStep post)) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  have hto : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    omega
  refine Eventually.step _ (Eventually verifyStep post) ?_ (fun _ h => h)
  change (Int64.ofNat pc).toUInt64.toNat % 2 = 0 ∧
    (Int64.ofNat pc).toUInt64.toNat + 4 ≤ 2970 ∧
    chunkedPure verify1Chunks ((Int64.ofNat pc).toUInt64.toNat / 2) = true ∧
    byteStep1 Config.rv32imc verify1TextImg 0#32 ⟨d, Int64.ofNat pc⟩ (Eventually verifyStep post)
  rw [hto]
  refine ⟨heven, hbound, hpure, ?_⟩
  have hfd' := (fetchDecode_verify1TextImg_eq heven hbound).trans hfd
  have hsz := verify1TextImg_size
  generalize verify1TextImg = img at hsz hfd' ⊢
  exact byteStep1_of_fetchDecode hsz heven hbound hfd' hcont

/-- Kernel-fast checker for a straight-line basic block of `(sz, ins)` pairs starting at `pc`. -/
def checkVerifyBlock (pc : Nat) : List (Nat × Instr) → Bool
  | [] => true
  | (sz, ins) :: rest =>
    decide (pc % 2 = 0 ∧ pc + 4 ≤ 2970) &&
    chunkedPure verify1Chunks (pc / 2) &&
    decide (chunkedFetch verify1Chunks (pc / 2) = some (sz, ins)) &&
    checkVerifyBlock (pc + sz) rest

/-- Symbolic straight-line continuation over `execDecoded Config.rv32imc`. -/
noncomputable def execVerifyBlock (ms : MachineState 32) :
    List (Nat × Instr) → (MachineState 32 → Prop) → Prop
  | [], Q => Q ms
  | (sz, ins) :: rest, Q =>
    let nextPc : Int64 :=
      Int64.ofBitVec (((ms.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    (execDecoded Config.rv32imc ms sz ins .done).All fun ms₁ =>
      ms₁.pc = nextPc ∧ execVerifyBlock ms₁ rest Q

private theorem effects_all_mono' {P Q : MachineState 32 → Prop} (h : ∀ s, P s → Q s) :
    ∀ e : Effects 32, e.All P → e.All Q := by
  intro e hp
  induction e with
  | done _ => exact h _ hp
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hp
  | undefined _ ih => exact fun v => ih v (hp v)
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hp.elim

/-- **Reflective Straight-Line Block Theorem (`verifyBlock_sound`):**
Checks all fetches and purity of a straight-line basic block ONCE via `by decide` and steps the
entire block over symbolic registers and separation memory in ONE theorem call. -/
theorem verifyBlock_sound {pc : Nat} {d : MachineData 32} {block : List (Nat × Instr)}
    {Q : MachineState 32 → Prop}
    (hchk : checkVerifyBlock pc block = true)
    (hexec : execVerifyBlock ⟨d, Int64.ofNat pc⟩ block Q) :
    Eventually verifyStep Q ⟨d, Int64.ofNat pc⟩ := by
  induction block generalizing pc d with
  | nil => exact .done _ hexec
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [checkVerifyBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨heven, hbound⟩, hpure⟩, hfd⟩, hrest⟩
    have hsz24 : sz = 2 ∨ sz = 4 := by
      unfold chunkedFetch at hfd
      dsimp only at hfd
      split at hfd
      · cases h : decode32 .RV32 _ with
        | none => rw [h] at hfd; cases hfd
        | some i' => rw [h] at hfd; simp only [Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hfd; exact Or.inr hfd.1.symm
      · cases h : decode16 .RV32 _ with
        | none => rw [h] at hfd; cases hfd
        | some i' => rw [h] at hfd; simp only [Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hfd; exact Or.inl hfd.1.symm
    have hnextPc : Int64.ofBitVec ((((Int64.ofNat pc).toBitVec.setWidth 32) +
        BitVec.ofNat 32 sz).zeroExtend 64) = Int64.ofNat (pc + sz) := by
      have hbv : (((Int64.ofNat pc).toBitVec.setWidth 32) +
          BitVec.ofNat 32 sz).zeroExtend 64 = (Int64.ofNat (pc + sz)).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        change (((BitVec.ofNat 64 pc).setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64).toNat =
          (BitVec.ofNat 64 (pc + sz)).toNat
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
        rcases hsz24 with rfl | rfl <;> omega
      rw [hbv]
      rfl
    refine verifyStep_fetch heven hbound hpure hfd ?_
    refine effects_all_mono' (fun ms₁ h => ?_) _ hexec
    rcases h with ⟨hpc1, hrestExec⟩
    rcases ms₁ with ⟨d₁, pc₁⟩
    dsimp only at hpc1 hrestExec
    rw [hnextPc] at hpc1
    subst hpc1
    exact ih hrest hrestExec

/-- Monotonicity of `Eventually verifyStep` (for chaining subroutine calls into callers). -/
theorem eventually_verifyStep_mono {P Q : MachineState 32 → Prop} {ms : MachineState 32}
    (h : Eventually verifyStep P ms) (hPQ : ∀ s, P s → Q s) :
    Eventually verifyStep Q ms := by
  induction h with
  | done s hp => exact .done s (hPQ s hp)
  | step s mid hs _ ih => exact .step s mid hs ih

/-- Bind/transitivity for `Eventually verifyStep`. -/
theorem eventually_verifyStep_bind {P Q : MachineState 32 → Prop} {ms : MachineState 32}
    (h1 : Eventually verifyStep P ms) (h2 : ∀ s, P s → Eventually verifyStep Q s) :
    Eventually verifyStep Q ms := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s mid hs _ ih => exact .step s mid hs ih

/-! ## 3. Alias-Safe `SeparationMem` Word-Array & Halfword-Array Combinators -/

/-- Alignment helper for `W32` (inline `isAligned_iff_mod`, ZERO `isAligned_add_of_aligned`). -/
theorem isAligned_w32_of_mod {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true :=
  (isAligned_iff_mod .W32 a).mpr h

/-- Alignment helper for `W16` (inline `isAligned_iff_mod`, ZERO `isAligned_add_of_aligned`). -/
theorem isAligned_w16_of_mod {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true :=
  (isAligned_iff_mod .W16 a).mpr h

/-- Little-endian 2-byte expansion of a 16-bit halfword. -/
def u16ToLEBytes (h : BitVec 16) : List UInt8 :=
  [UInt8.ofBitVec (h.extractLsb' 0 8), UInt8.ofBitVec (h.extractLsb' 8 8)]

/-- Little-endian byte expansion of a 16-bit halfword array. -/
def halfs16ToBytes : List (BitVec 16) → List UInt8
  | [] => []
  | h :: hs => u16ToLEBytes h ++ halfs16ToBytes hs

@[grind =] theorem halfs16ToBytes_length (hs : List (BitVec 16)) :
    (halfs16ToBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons _ rest ih => simp only [halfs16ToBytes, u16ToLEBytes, List.length_append,
      List.length_cons, List.length_nil, ih]; omega

theorem halfs16ToBytes_append (xs ys : List (BitVec 16)) :
    halfs16ToBytes (xs ++ ys) = halfs16ToBytes xs ++ halfs16ToBytes ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [halfs16ToBytes, ih, List.append_assoc]

theorem words32ToBytes_append (xs ys : List (BitVec 32)) :
    words32ToBytes (xs ++ ys) = words32ToBytes xs ++ words32ToBytes ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [words32ToBytes, ih, List.append_assoc]

private theorem int_take_toInt_eq {w : Nat} (v : BitVec w) :
    v.toInt.take w = (v.toNat : Int) := by
  have hlt := v.isLt
  unfold Int.take
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
  have hpow : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have hltI : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast hlt
  have hge0 : (0 : Int) ≤ (v.toNat : Int) := Int.natCast_nonneg _
  rw [hpow]
  split
  · rw [Int.emod_eq_of_lt hge0 hltI, Int.emod_eq_of_lt hge0 hltI]
  · rw [Int.emod_eq_of_lt hge0 hltI, Int.sub_emod_right, Int.emod_eq_of_lt hge0 hltI]

private theorem u32ToLEBytes_eq_toBytes (w : BitVec 32) :
    u32ToLEBytes w = (UInt32.ofBitVec w).toBytes := by
  have h1 : (UInt32.ofBitVec w).toBytes = Int.toBytes 4 w.toInt := by
    simp [UInt32.toBytes]
  have hof : Int.ofBytes (u32ToLEBytes w) = (w.toNat : Int) := by
    simp only [u32ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat]
    have hlt := w.isLt
    have hb0 : (w.extractLsb' 0 8).toNat = w.toNat % 256 := by simp [BitVec.extractLsb']
    have hb1 : (w.extractLsb' 8 8).toNat = (w.toNat / 256) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have hb2 : (w.extractLsb' 16 8).toNat = (w.toNat / 65536) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have hb3 : (w.extractLsb' 24 8).toNat = w.toNat / 16777216 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hb0, hb1, hb2, hb3]
    omega
  rw [h1, ← Int.toBytes_emod, show (8 * 4 : Nat) = 32 by decide, int_take_toInt_eq, ← hof]
  exact (Int.toBytes_ofBytes_all (u32ToLEBytes w)).symm

private theorem u16ToLEBytes_eq_toBytes (h : BitVec 16) :
    u16ToLEBytes h = (UInt16.ofBitVec h).toBytes := by
  have h1 : (UInt16.ofBitVec h).toBytes = Int.toBytes 2 h.toInt := by
    simp [UInt16.toBytes]
  have hof : Int.ofBytes (u16ToLEBytes h) = (h.toNat : Int) := by
    simp only [u16ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat]
    have hlt := h.isLt
    have hb0 : (h.extractLsb' 0 8).toNat = h.toNat % 256 := by simp [BitVec.extractLsb']
    have hb1 : (h.extractLsb' 8 8).toNat = h.toNat / 256 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hb0, hb1]
    omega
  rw [h1, ← Int.toBytes_emod, show (8 * 2 : Nat) = 16 by decide, int_take_toInt_eq, ← hof]
  exact (Int.toBytes_ofBytes_all (u16ToLEBytes h)).symm

/-- Separation-logic predicate for a contiguous little-endian 32-bit word array at `addr`. -/
noncomputable def WordsAt (addr : BitVec 32) (ws : List (BitVec 32)) : Mem 32 → Prop :=
  Eq ((words32ToBytes ws).At addr)

/-- Separation-logic predicate for a contiguous little-endian 16-bit halfword array at `addr`. -/
noncomputable def HalfsAt (addr : BitVec 32) (hs : List (BitVec 16)) : Mem 32 → Prop :=
  Eq ((halfs16ToBytes hs).At addr)

theorem WordsAt_singleton (addr w : BitVec 32) :
    WordsAt addr [w] = Eq ((UInt32.ofBitVec w).At addr) := by
  simp only [WordsAt, words32ToBytes, List.append_nil, UInt32.At, u32ToLEBytes_eq_toBytes]

theorem HalfsAt_singleton (addr : BitVec 32) (h : BitVec 16) :
    HalfsAt addr [h] = Eq ((UInt16.ofBitVec h).At addr) := by
  simp only [HalfsAt, halfs16ToBytes, List.append_nil, UInt16.At, u16ToLEBytes_eq_toBytes]

theorem WordsAt_append (addr : BitVec 32) (xs ys : List (BitVec 32))
    (hfit : 4 * xs.length + 4 * ys.length ≤ 2 ^ 32) :
    WordsAt addr (xs ++ ys) =
      WordsAt addr xs ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * xs.length)) ys := by
  unfold WordsAt
  rw [words32ToBytes_append,
    Mem.At_append_sep _ _ addr (by simp [words32ToBytes_length]; omega),
    words32ToBytes_length]

theorem HalfsAt_append (addr : BitVec 32) (xs ys : List (BitVec 16))
    (hfit : 2 * xs.length + 2 * ys.length ≤ 2 ^ 32) :
    HalfsAt addr (xs ++ ys) =
      HalfsAt addr xs ⋆ HalfsAt (addr + BitVec.ofNat 32 (2 * xs.length)) ys := by
  unfold HalfsAt
  rw [halfs16ToBytes_append,
    Mem.At_append_sep _ _ addr (by simp [halfs16ToBytes_length]; omega),
    halfs16ToBytes_length]

/-- Alias-safe read-only byte-slice ownership predicate (pointwise byte agreement). -/
def MemHasBytes (dm : Mem 32) (addr : BitVec 32) (bs : List UInt8) : Prop :=
  ∀ i (hi : i < bs.length), dm.get? (addr + BitVec.ofNat 32 i) = some bs[i]

/-- Alias-safe read-only 32-bit word presence predicate. -/
def MemHasU32 (dm : Mem 32) (addr w : BitVec 32) : Prop :=
  MemHasBytes dm addr (u32ToLEBytes w)

/-- Alias-safe read-only 16-bit halfword presence predicate. -/
def MemHasU16 (dm : Mem 32) (addr : BitVec 32) (h : BitVec 16) : Prop :=
  MemHasBytes dm addr (u16ToLEBytes h)

/-- Alias-safe read-only 32-bit word-array presence predicate. -/
def MemHasWords (dm : Mem 32) (addr : BitVec 32) (ws : List (BitVec 32)) : Prop :=
  MemHasBytes dm addr (words32ToBytes ws)

/-- Alias-safe read-only 16-bit halfword-array presence predicate. -/
def MemHasHalfs (dm : Mem 32) (addr : BitVec 32) (hs : List (BitVec 16)) : Prop :=
  MemHasBytes dm addr (halfs16ToBytes hs)

/-- Non-partial-overlap condition for `n`-word buffers at `a` and `b` (either equal or disjoint). -/
def NonPartialOverlap (a b : BitVec 32) (n : Nat) : Prop :=
  a = b ∨ a.toNat + 4 * n ≤ b.toNat ∨ b.toNat + 4 * n ≤ a.toNat

private theorem mapM_id_some_iff {α : Type} :
    ∀ (xs : List (Option α)) (ys : List α),
      xs.mapM id = some ys ↔
        ∃ hlen : xs.length = ys.length, ∀ i (hi : i < xs.length), xs[i] = some (ys[i]'(by omega))
  | [], ys => by
    cases ys <;> simp
  | x :: xs, ys => by
    constructor
    · intro h
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨a, rfl, rest, hrest, rfl⟩
      obtain ⟨hlen, hall⟩ := (mapM_id_some_iff xs rest).mp hrest
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ j => exact hall j (by simpa using hi)
    · rintro ⟨hlen, hall⟩
      cases ys with
      | nil => simp at hlen
      | cons a rest =>
        have h0 := hall 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        subst h0
        have hrest := (mapM_id_some_iff xs rest).mpr
          ⟨by simpa using hlen, fun j hj => hall (j + 1) (by simpa using hj)⟩
        simp [List.mapM_cons, hrest]

/-- Lift separation-logic byte ownership `dm =⋆ Eq (bs.At addr) ⋆ R` to `MemHasBytes`. -/
theorem memHasBytes_of_sep {dm : Mem 32} {addr : BitVec 32} {bs : List UInt8}
    {R : Mem 32 → Prop} (hsep : dm =⋆ Eq (bs.At addr) ⋆ R) (hfit : bs.length ≤ 2 ^ 32) :
    MemHasBytes dm addr bs := by
  have hld := Mem.loadBytes_sep bs addr bs.length R dm hsep rfl hfit
  rw [LeanQbe.T.mem_loadBytes_def] at hld
  obtain ⟨_, hall⟩ := (mapM_id_some_iff _ _).mp hld
  intro i hi
  have hg := hall i (by simpa using hi)
  simpa using hg

/-- Lift separation-logic word-array ownership `dm =⋆ WordsAt addr ws ⋆ R` to `MemHasWords`. -/
theorem memHasWords_of_sep {dm : Mem 32} {addr : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} (hsep : dm =⋆ WordsAt addr ws ⋆ R) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    MemHasWords dm addr ws :=
  memHasBytes_of_sep hsep (by rw [words32ToBytes_length]; exact hfit)

/-- `MemHasBytes` directly determines `Mem.loadBytes`. -/
theorem mem_loadBytes_of_hasBytes {dm : Mem 32} {addr : BitVec 32} {bs : List UInt8}
    (hhas : MemHasBytes dm addr bs) :
    Mem.loadBytes dm addr bs.length = some bs := by
  rw [LeanQbe.T.mem_loadBytes_def]
  refine (mapM_id_some_iff _ _).mpr ⟨by simp, fun i hi => ?_⟩
  have hi' : i < bs.length := by simpa using hi
  simpa using hhas i hi'

theorem memHasBytes_iff {dm : Mem 32} {addr : BitVec 32} {bs : List UInt8}
    (_hfit : bs.length ≤ 2 ^ 32) :
    MemHasBytes dm addr bs ↔
      ∀ i (hi : i < bs.length), dm.get? (addr + BitVec.ofNat 32 i) = some bs[i] := Iff.rfl

theorem memHasU32_iff_bytes {dm : Mem 32} {addr w : BitVec 32} :
    MemHasU32 dm addr w ↔ MemHasBytes dm addr (u32ToLEBytes w) := Iff.rfl

theorem memHasU16_iff_bytes {dm : Mem 32} {addr : BitVec 32} {h : BitVec 16} :
    MemHasU16 dm addr h ↔ MemHasBytes dm addr (u16ToLEBytes h) := Iff.rfl

theorem memHasWords_iff_bytes {dm : Mem 32} {addr : BitVec 32} {ws : List (BitVec 32)} :
    MemHasWords dm addr ws ↔ MemHasBytes dm addr (words32ToBytes ws) := Iff.rfl

theorem memHasHalfs_iff_bytes {dm : Mem 32} {addr : BitVec 32} {hs : List (BitVec 16)} :
    MemHasHalfs dm addr hs ↔ MemHasBytes dm addr (halfs16ToBytes hs) := Iff.rfl

/-- Alias-safe `LW` load rewrite directly from `MemHasU32`. -/
theorem load_all_u32_of_has {d : MachineData 32} {addr w : BitVec 32}
    {ret : BitVec 32 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hhas : MemHasU32 d.dmem addr w) (hal : isAligned .W32 addr = true) :
    (MachineData.load d addr .W32 ret).All post = (ret w d).All post := by
  have hld : Mem.loadInt d.dmem addr 4 = some (Int.ofBytes (u32ToLEBytes w)) := by
    rw [LeanQbe.T.mem_loadInt_def,
      show (4 : Nat) = (u32ToLEBytes w).length from rfl,
      mem_loadBytes_of_hasBytes hhas]
    rfl
  simp only [MachineData.load, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    MemWidth.bytes, MemWidth.bits, hld, Kraken.Effects.All_require_read_access]
  rw [u32ToLEBytes_eq_toBytes, bitvec32_ofInt_ofBytes_u32, UInt32.toBitVec_ofBitVec]

/-- Alias-safe `LH`/`LHU` load rewrite directly from `MemHasU16`. -/
theorem load_all_u16_of_has {d : MachineData 32} {addr : BitVec 32} {h : BitVec 16}
    {ret : BitVec 16 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hhas : MemHasU16 d.dmem addr h) (hal : isAligned .W16 addr = true) :
    (MachineData.load d addr .W16 ret).All post = (ret h d).All post := by
  have hld : Mem.loadInt d.dmem addr 2 = some (Int.ofBytes (u16ToLEBytes h)) := by
    rw [LeanQbe.T.mem_loadInt_def,
      show (2 : Nat) = (u16ToLEBytes h).length from rfl,
      mem_loadBytes_of_hasBytes hhas]
    rfl
  simp only [MachineData.load, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    MemWidth.bytes, MemWidth.bits, hld, Kraken.Effects.All_require_read_access]
  rw [u16ToLEBytes_eq_toBytes, bitvec16_ofInt_ofBytes_u16, UInt16.toBitVec_ofBitVec]

private theorem words32ToBytes_getElem (ws : List (BitVec 32)) {i j : Nat}
    (hi : i < ws.length) (hj : j < 4) :
    (words32ToBytes ws)[4 * i + j]'(by rw [words32ToBytes_length]; omega) =
      (u32ToLEBytes ws[i])[j]'(by simpa [u32ToLEBytes] using hj) := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [words32ToBytes, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa [u32ToLEBytes] using hj)]
    | succ k =>
      simp only [words32ToBytes, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [u32ToLEBytes]; omega)]
      have hk : k < rest.length := by simpa using hi
      have hsub : 4 * (k + 1) + j - (u32ToLEBytes w).length = 4 * k + j := by
        simp [u32ToLEBytes]; omega
      simpa [hsub] using ih hk

private theorem halfs16ToBytes_getElem (hs : List (BitVec 16)) {i j : Nat}
    (hi : i < hs.length) (hj : j < 2) :
    (halfs16ToBytes hs)[2 * i + j]'(by rw [halfs16ToBytes_length]; omega) =
      (u16ToLEBytes hs[i])[j]'(by simpa [u16ToLEBytes] using hj) := by
  induction hs generalizing i with
  | nil => cases hi
  | cons h rest ih =>
    cases i with
    | zero =>
      simp only [halfs16ToBytes, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa [u16ToLEBytes] using hj)]
    | succ k =>
      simp only [halfs16ToBytes, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [u16ToLEBytes]; omega)]
      have hk : k < rest.length := by simpa using hi
      have hsub : 2 * (k + 1) + j - (u16ToLEBytes h).length = 2 * k + j := by
        simp [u16ToLEBytes]; omega
      simpa [hsub] using ih hk

/-- Extract element `i` from `MemHasWords` as `MemHasU32`. -/
theorem memHasWords_idx {dm : Mem 32} {addr : BitVec 32} {ws : List (BitVec 32)}
    (hhas : MemHasWords dm addr ws) (_hfit : 4 * ws.length ≤ 2 ^ 32)
    {i : Nat} (hi : i < ws.length) :
    MemHasU32 dm (addr + BitVec.ofNat 32 (4 * i)) ws[i] := by
  intro j hj
  have hj4 : j < 4 := by simpa [u32ToLEBytes] using hj
  have haddr : addr + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 j =
      addr + BitVec.ofNat 32 (4 * i + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr, hhas (4 * i + j) (by rw [words32ToBytes_length]; omega),
    words32ToBytes_getElem ws hi hj4]

/-- Extract element `i` from `MemHasHalfs` as `MemHasU16`. -/
theorem memHasHalfs_idx {dm : Mem 32} {addr : BitVec 32} {hs : List (BitVec 16)}
    (hhas : MemHasHalfs dm addr hs) (_hfit : 2 * hs.length ≤ 2 ^ 32)
    {i : Nat} (hi : i < hs.length) :
    MemHasU16 dm (addr + BitVec.ofNat 32 (2 * i)) hs[i] := by
  intro j hj
  have hj2 : j < 2 := by simpa [u16ToLEBytes] using hj
  have haddr : addr + BitVec.ofNat 32 (2 * i) + BitVec.ofNat 32 j =
      addr + BitVec.ofNat 32 (2 * i + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr, hhas (2 * i + j) (by rw [halfs16ToBytes_length]; omega),
    halfs16ToBytes_getElem hs hi hj2]

/-- Slice a sub-array out of `MemHasWords`. -/
theorem memHasWords_slice {dm : Mem 32} {addr : BitVec 32} {ws : List (BitVec 32)}
    (hhas : MemHasWords dm addr ws) (_hfit : 4 * ws.length ≤ 2 ^ 32)
    {off len : Nat} (hbo : off + len ≤ ws.length) :
    MemHasWords dm (addr + BitVec.ofNat 32 (4 * off)) ((ws.drop off).take len) := by
  intro k hk
  have hk' : k < 4 * len := by
    rw [words32ToBytes_length, List.length_take_of_le (by rw [List.length_drop]; omega)] at hk
    exact hk
  have haddr : addr + BitVec.ofNat 32 (4 * off) + BitVec.ofNat 32 k =
      addr + BitVec.ofNat 32 (4 * off + k) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hsplit : 4 * off + k = 4 * (off + k / 4) + k % 4 := by omega
  have hsplit2 : k = 4 * (k / 4) + k % 4 := by omega
  rw [haddr, hhas (4 * off + k) (by rw [words32ToBytes_length]; omega)]
  have h1 := words32ToBytes_getElem ws (i := off + k / 4) (j := k % 4) (by omega) (by omega)
  have hk4 : k / 4 < ((ws.drop off).take len).length := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]; omega
  have h2 := words32ToBytes_getElem ((ws.drop off).take len) (i := k / 4) (j := k % 4)
    hk4 (by omega)
  have hidx1 : (words32ToBytes ws)[4 * off + k]'(by rw [words32ToBytes_length]; omega) =
      (u32ToLEBytes ws[off + k / 4])[k % 4]'(by simp [u32ToLEBytes]; omega) := by
    simpa only [← hsplit] using h1
  have hidx2 : (words32ToBytes ((ws.drop off).take len))[k]'hk =
      (u32ToLEBytes ((ws.drop off).take len)[k / 4])[k % 4]'(by simp [u32ToLEBytes]; omega) := by
    simpa only [← hsplit2] using h2
  have hweq : ((ws.drop off).take len)[k / 4] = ws[off + k / 4] := by
    simp only [List.getElem_take, List.getElem_drop]
  rw [hidx1, hidx2]
  simp only [hweq]

/-- A `storeInt` of `n` bytes at `a1` preserves `MemHasBytes` at any disjoint range `[a2, a2+m)`. -/
theorem storeInt_preserves_hasBytes {dm : Mem 32} {a1 a2 : BitVec 32} {n : Nat} {v : Int}
    {bs : List UInt8}
    (hhas : MemHasBytes dm a2 bs)
    (hfit1 : a1.toNat + n ≤ 2 ^ 32) (hfit2 : a2.toNat + bs.length ≤ 2 ^ 32)
    (hdisj : a1.toNat + n ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat) :
    MemHasBytes (Mem.storeInt dm a1 n v) a2 bs := by
  have hblen : bs.length ≤ 2 ^ 32 := by omega
  rw [memHasBytes_iff hblen] at hhas ⊢
  intro i hi
  have hne : ∀ k < n, a2 + BitVec.ofNat 32 i ≠ a1 + BitVec.ofNat 32 k := by
    intro k hk heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    omega
  have hst : (Mem.storeInt dm a1 n v).get? (a2 + BitVec.ofNat 32 i) =
      dm.get? (a2 + BitVec.ofNat 32 i) := by
    rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
    have hnot : a2 + BitVec.ofNat 32 i ∉ (Int.toBytes n v).At a1 := by
      intro hm
      rw [_root_.mem_At_iff, Int.toBytes_length] at hm
      rcases hm with ⟨k, hk, heq⟩
      exact hne k hk heq
    exact Std.ExtHashMap.getElem?_union_of_not_mem_right hnot
  rw [hst, hhas i hi]

/-- Store a 32-bit word into index `i` of `WordsAt base ws ⋆ R`, handing back BOTH the updated
separation predicate `WordsAt base (ws.set i v) ⋆ R` AND exact `dm' = Mem.storeInt dm ...`. -/
theorem store_wordsAt_idx_cont {d : MachineData 32} {base v : BitVec 32}
    {ws : List (BitVec 32)} {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ WordsAt base ws ⋆ R)
    (hfit : 4 * ws.length ≤ 2 ^ 32)
    {i : Nat} (hi : i < ws.length)
    (hal : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true)
    (hk : ∀ dm', dm' = Mem.storeInt d.dmem (base + BitVec.ofNat 32 (4 * i)) 4 v.toInt →
      (dm' =⋆ WordsAt base (ws.set i v) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d (base + BitVec.ofNat 32 (4 * i)) (mw := .W32) v ret).All post := by
  have hsp : ws = ws.take i ++ [ws[i]] ++ ws.drop (i + 1) := by
    have h1 := List.take_append_drop i ws
    have h2 : ws.drop i = ws[i] :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hspSet : ws.set i v = ws.take i ++ [v] ++ ws.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
    simp [List.append_assoc]
  have hlen1 : (ws.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hlenDrop : (ws.drop (i + 1)).length = ws.length - (i + 1) := List.length_drop
  have hsplit : ∀ w0 : BitVec 32,
      WordsAt base (ws.take i ++ [w0] ++ ws.drop (i + 1)) =
        WordsAt base (ws.take i) ⋆
        Eq ((UInt32.ofBitVec w0).At (base + BitVec.ofNat 32 (4 * i))) ⋆
        WordsAt (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) (ws.drop (i + 1)) := by
    intro w0
    have h1 := WordsAt_append base (ws.take i) ([w0] ++ ws.drop (i + 1)) (by
      simp only [List.length_append, List.length_singleton, hlen1, hlenDrop]; omega)
    have h2 := WordsAt_append (base + BitVec.ofNat 32 (4 * i)) [w0] (ws.drop (i + 1)) (by
      simp only [List.length_singleton, hlenDrop]; omega)
    rw [hlen1] at h1
    rw [List.length_singleton, Nat.mul_one, WordsAt_singleton] at h2
    rw [List.append_assoc, h1, h2]
    exact (Std.ExtHashMap.sep_assoc ..).symm
  have hmem' : d.dmem =⋆
      Eq ((UInt32.ofBitVec ws[i]).At (base + BitVec.ofNat 32 (4 * i))) ⋆
      (WordsAt base (ws.take i) ⋆
       WordsAt (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) (ws.drop (i + 1)) ⋆ R) := by
    rw [hsp, hsplit ws[i]] at hmem
    have hre : (WordsAt base (ws.take i) ⋆
        Eq ((UInt32.ofBitVec ws[i]).At (base + BitVec.ofNat 32 (4 * i))) ⋆
        WordsAt (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) (ws.drop (i + 1))) ⋆ R =
      Eq ((UInt32.ofBitVec ws[i]).At (base + BitVec.ofNat 32 (4 * i))) ⋆
        (WordsAt base (ws.take i) ⋆
          WordsAt (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) (ws.drop (i + 1)) ⋆ R) := by
      simp only [Std.ExtHashMap.sep_assoc]
      rw [Std.ExtHashMap.sep_comm_l]
    rwa [← hre]
  rw [store_sep32 d (base + BitVec.ofNat 32 (4 * i)) .W32 v ret
      (UInt32.ofBitVec ws[i]).toBytes _ hmem' (UInt32.toBytes_length _) hal,
    Kraken.Effects.All_require_write_access]
  change (ret { d with dmem := Mem.storeInt d.dmem (base + BitVec.ofNat 32 (4 * i)) 4 v.toInt }).All
    post
  refine hk _ rfl ?_
  have hst := storeInt_sep_u32 hmem' v
  rw [hspSet, hsplit v]
  have hre : (WordsAt base (ws.take i) ⋆
      Eq ((UInt32.ofBitVec v).At (base + BitVec.ofNat 32 (4 * i))) ⋆
      WordsAt (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) (ws.drop (i + 1))) ⋆ R =
    Eq ((UInt32.ofBitVec v).At (base + BitVec.ofNat 32 (4 * i))) ⋆
      (WordsAt base (ws.take i) ⋆
        WordsAt (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) (ws.drop (i + 1)) ⋆ R) := by
    simp only [Std.ExtHashMap.sep_assoc]
    rw [Std.ExtHashMap.sep_comm_l]
  rwa [hre]

/-! ## 4. Linked `.rodata` Layout (`[0x0b9c, 0x0d24)`) & Certificates -/

/-- Exact linked `.rodata` words of `p256_verify_1core` (`98` words = `392` bytes at `0x0b9c`). -/
abbrev verify1RodataWords : List (BitVec 32) := p256_verify_1core.rodataWords

theorem verify1RodataWords_len : verify1RodataWords.length = 98 := by
  unfold verify1RodataWords BioCryptoImage.rodataWords
  rw [List.length_flatten]
  decide

/-- Read-only ownership of the entire `.rodata` section `[0x0b9c, 0x0d24)`. -/
noncomputable def HasVerifyRodata (dm : Mem 32) : Prop :=
  MemHasWords dm 0x0b9c#32 verify1RodataWords

/-- `HasVerifyRodata` is preserved by any 4-byte store to stack `[0x0d24, 0x1000)`. -/
theorem storeInt_preserves_rodata {dm : Mem 32} {a : BitVec 32} {v : Int}
    (hro : HasVerifyRodata dm) (hlo : 0x0d24 ≤ a.toNat) (hhi : a.toNat + 4 ≤ 0x1000) :
    HasVerifyRodata (Mem.storeInt dm a 4 v) :=
  storeInt_preserves_hasBytes hro (by omega)
    (by rw [words32ToBytes_length, verify1RodataWords_len]; decide)
    (Or.inr (by rw [words32ToBytes_length, verify1RodataWords_len]; simp only [BitVec.toNat_ofNat]
                omega))

/-- Exact 8-word `.rodata` constants of `p256_verify_1core`. -/
def constPWords : List (BitVec 32) :=
  [ 0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x00000000#32
  , 0x00000000#32, 0x00000000#32, 0x00000001#32, 0xffffffff#32 ]

def constNWords : List (BitVec 32) :=
  [ 0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32
  , 0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32 ]

def constR2pWords : List (BitVec 32) :=
  [ 0x00000003#32, 0x00000000#32, 0xffffffff#32, 0xfffffffb#32
  , 0xfffffffe#32, 0xffffffff#32, 0xfffffffd#32, 0x00000004#32 ]

def constOnepWords : List (BitVec 32) :=
  [ 0x00000001#32, 0x00000000#32, 0x00000000#32, 0xffffffff#32
  , 0xffffffff#32, 0xffffffff#32, 0xfffffffe#32, 0x00000000#32 ]

def constBMontWords : List (BitVec 32) :=
  [ 0x29c4bddf#32, 0xd89cdf62#32, 0x78843090#32, 0xacf005cd#32
  , 0xf7212ed6#32, 0xe5a220ab#32, 0x04874834#32, 0xdc30061d#32 ]

def constR2nWords : List (BitVec 32) :=
  [ 0xbe79eea2#32, 0x83244c95#32, 0x49bd6fa6#32, 0x4699799c#32
  , 0x2b6bec59#32, 0x2845b239#32, 0xf3d95620#32, 0x66e12d94#32 ]

def tbl1cGxWords : List (BitVec 32) :=
  [ 0x18a9143c#32, 0x79e730d4#32, 0x5fedb601#32, 0x75ba95fc#32
  , 0x77622510#32, 0x79fb732b#32, 0xa53755c6#32, 0x18905f76#32 ]

def tbl1cGyWords : List (BitVec 32) :=
  [ 0xce95560a#32, 0xddf25357#32, 0xba19e45c#32, 0x8b4ab8e4#32
  , 0xdd21f325#32, 0xd2e88688#32, 0x25885d85#32, 0x8571ff18#32 ]

theorem evalWords32_constP : evalWords32 constPWords = p256 := by decide
theorem evalWords32_constN : evalWords32 constNWords = n256 := by decide
theorem evalWords32_constR2p : evalWords32 constR2pWords = (2 ^ 256 * 2 ^ 256) % p256 := by decide
theorem evalWords32_constOnep : evalWords32 constOnepWords = p256Delta := by decide
theorem evalWords32_constBMont : evalWords32 constBMontWords = toMont b256 := by decide
theorem evalWords32_constR2n : evalWords32 constR2nWords = (2 ^ 256 * 2 ^ 256) % n256 := by decide
theorem evalWords32_tbl1cGx : evalWords32 tbl1cGxWords = toMont Gx := by decide
theorem evalWords32_tbl1cGy : evalWords32 tbl1cGyWords = toMont Gy := by decide

private theorem hasVerifyRodata_wordSlice {dm : Mem 32} (h : HasVerifyRodata dm)
    (off len : Nat) (ws : List (BitVec 32))
    (hbo : off + len ≤ 98)
    (heq : (verify1RodataWords.drop off).take len = ws) :
    MemHasWords dm (0x0b9c#32 + BitVec.ofNat 32 (4 * off)) ws := by
  have h1 := memHasWords_slice h (by rw [verify1RodataWords_len]; decide)
    (off := off) (len := len) (by rw [verify1RodataWords_len]; exact hbo)
  rwa [heq] at h1

theorem hasVerifyRodata_constP {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0c24#32 constPWords :=
  hasVerifyRodata_wordSlice h 34 8 constPWords (by decide) (by decide)

theorem hasVerifyRodata_constN {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0c44#32 constNWords :=
  hasVerifyRodata_wordSlice h 42 8 constNWords (by decide) (by decide)

theorem hasVerifyRodata_constR2p {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0c64#32 constR2pWords :=
  hasVerifyRodata_wordSlice h 50 8 constR2pWords (by decide) (by decide)

theorem hasVerifyRodata_constOnep {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0c84#32 constOnepWords :=
  hasVerifyRodata_wordSlice h 58 8 constOnepWords (by decide) (by decide)

theorem hasVerifyRodata_constBMont {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0ca4#32 constBMontWords :=
  hasVerifyRodata_wordSlice h 66 8 constBMontWords (by decide) (by decide)

theorem hasVerifyRodata_constR2n {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0cc4#32 constR2nWords :=
  hasVerifyRodata_wordSlice h 74 8 constR2nWords (by decide) (by decide)

theorem hasVerifyRodata_tbl1cG {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasWords dm 0x0ce4#32 (tbl1cGxWords ++ tbl1cGyWords) :=
  hasVerifyRodata_wordSlice h 82 16 (tbl1cGxWords ++ tbl1cGyWords) (by decide) (by decide)

/-- Exact 16-bit halfword micro-op streams in `.rodata`. -/
def progQcheckHalfs : List (BitVec 16) :=
  [ 0x00aa#16, 0x4000#16, 0x0199#16, 0x0119#16, 0x1299#16
  , 0x1229#16, 0x2112#16, 0x1114#16, 0x4110#16, 0xffff#16 ]

def progDblHalfs : List (BitVec 16) :=
  [ 0x1511#16, 0x0622#16, 0x0555#16, 0x0221#16, 0x1222#16
  , 0x1706#16, 0x2606#16, 0x1866#16, 0x1686#16, 0x0855#16
  , 0x0776#16, 0x0550#16, 0x0077#16, 0x1655#16, 0x2006#16
  , 0x2550#16, 0x0557#16, 0x3880#16, 0x2158#16, 0xffff#16 ]

def progAddP1Halfs : List (BitVec 16) :=
  [ 0x0522#16, 0x0635#16, 0x2660#16, 0x4660#16, 0x0725#16
  , 0x0774#16, 0x2771#16, 0x4770#16, 0xffff#16 ]

def progAddP2Halfs : List (BitVec 16) :=
  [ 0x0262#16, 0x0566#16, 0x0856#16, 0x0305#16, 0x0077#16
  , 0x2008#16, 0x2003#16, 0x2003#16, 0x2630#16, 0x0667#16
  , 0x0881#16, 0x2168#16, 0xffff#16 ]

def progCmpxHalfs : List (BitVec 16) :=
  [ 0x0522#16, 0x06b4#16, 0x0765#16, 0x4770#16, 0xffff#16 ]

private theorem hasVerifyRodata_halfSlice {dm : Mem 32} (h : HasVerifyRodata dm)
    (byteOff : Nat) (hs : List (BitVec 16))
    (hbo : byteOff + 2 * hs.length ≤ 392)
    (heq : ((words32ToBytes verify1RodataWords).drop byteOff).take (2 * hs.length) =
      halfs16ToBytes hs) :
    MemHasHalfs dm (0x0b9c#32 + BitVec.ofNat 32 byteOff) hs := by
  have hbytes : MemHasBytes dm 0x0b9c#32 (words32ToBytes verify1RodataWords) := h
  have hlenW : (words32ToBytes verify1RodataWords).length = 392 := by
    rw [words32ToBytes_length, verify1RodataWords_len]
  rw [memHasBytes_iff (by rw [hlenW]; decide)] at hbytes
  rw [memHasHalfs_iff_bytes, memHasBytes_iff (by rw [halfs16ToBytes_length]; omega)]
  intro i hi
  have hi2 : i < 2 * hs.length := by rwa [halfs16ToBytes_length] at hi
  have hget := hbytes (byteOff + i) (by rw [hlenW]; omega)
  have haddr : 0x0b9c#32 + BitVec.ofNat 32 byteOff + BitVec.ofNat 32 i =
      0x0b9c#32 + BitVec.ofNat 32 (byteOff + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr, hget]
  congr 1
  have hidx : (halfs16ToBytes hs)[i]'hi =
      (((words32ToBytes verify1RodataWords).drop byteOff).take (2 * hs.length))[i]'(by
        rw [heq]; exact hi) := by
    simp [heq]
  rw [hidx, List.getElem_take, List.getElem_drop]

theorem hasVerifyRodata_progQcheck {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasHalfs dm 0x0b9c#32 progQcheckHalfs :=
  hasVerifyRodata_halfSlice h 0 progQcheckHalfs (by decide) (by decide)

theorem hasVerifyRodata_progDbl {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasHalfs dm 0x0bb0#32 progDblHalfs :=
  hasVerifyRodata_halfSlice h 20 progDblHalfs (by decide) (by decide)

theorem hasVerifyRodata_progAddP1 {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasHalfs dm 0x0bd8#32 progAddP1Halfs :=
  hasVerifyRodata_halfSlice h 60 progAddP1Halfs (by decide) (by decide)

theorem hasVerifyRodata_progAddP2 {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasHalfs dm 0x0bea#32 progAddP2Halfs :=
  hasVerifyRodata_halfSlice h 78 progAddP2Halfs (by decide) (by decide)

theorem hasVerifyRodata_progCmpx {dm : Mem 32} (h : HasVerifyRodata dm) :
    MemHasHalfs dm 0x0c04#32 progCmpxHalfs :=
  hasVerifyRodata_halfSlice h 104 progCmpxHalfs (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
