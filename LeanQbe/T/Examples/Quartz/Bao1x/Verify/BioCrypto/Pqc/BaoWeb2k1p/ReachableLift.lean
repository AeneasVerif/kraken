/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.RelocStep
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Sub-Image Relocation & Relocatable Control-Flow Rules (`Pqc.BaoWeb2k1p.ReachableLift`)

Connects the exact linked `baoweb_2k1p_768_c0` and `baoweb_2k1p_768_c1` binary images to their
shared relocatable sub-images via `ByteCtStep.SubImageAt`:
- `sharedCoreImg` (`1,768 B`: `.Lload_bi_masks .. end of keccak_f1600`):
  at `0x03f0#32` in `c0`, `0x0364#32` in `c1`
- `sharedAuxImg` (`360 B`: `.Lsamp_ntt_start .. .Lunpack_lanes`):
  at `0x0208#32` in `c0`, `0x017c#32` in `c1`
- `sharedHaltImg` (`40 B`: `.L_cmd_halt` secret seed + GPR scrub before `.word 0`):
  at `0x03c4#32` in `c0`, `0x0338#32` in `c1`

Also provides control-flow single-step relocatable rules (`stepReloc_jal`, `stepReloc_jalr0`,
`stepReloc_bge`, `stepReloc_bne`, `stepReloc_beq`, `stepReloc_bgeu`) for `byteStepCT`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Canonical `ByteArray` Images & Structural `SubImageAt` Theorems -/

def c0TextImg : ByteArray := wordsToByteArray c0TextWords
def c1TextImg : ByteArray := wordsToByteArray c1TextWords
def sharedCoreImg : ByteArray := wordsToByteArray sharedCoreWords
def sharedAuxImg : ByteArray := wordsToByteArray sharedAuxWords
def sharedHaltImg : ByteArray := wordsToByteArray sharedHaltWords

private theorem pushWordLE_data (ba : ByteArray) (w : BitVec 32) :
    (pushWordLE ba w).data =
      ba.data ++ #[UInt8.ofBitVec (w.extractLsb' 0 8), UInt8.ofBitVec (w.extractLsb' 8 8),
        UInt8.ofBitVec (w.extractLsb' 16 8), UInt8.ofBitVec (w.extractLsb' 24 8)] := by
  unfold pushWordLE ByteArray.push
  simp only [Array.push_eq_append, Array.append_assoc]
  rfl

private theorem foldl_pushWordLE_data (ws : List (BitVec 32)) (acc : ByteArray) :
    (ws.foldl pushWordLE acc).data = acc.data ++ (bioWordsToBytes ws).data := by
  induction ws generalizing acc with
  | nil =>
    have he : (bioWordsToBytes []).data = #[] := rfl
    rw [he]; simp
  | cons w rest ih =>
    unfold bioWordsToBytes
    simp only [List.foldl_cons]
    rw [ih (pushWordLE acc w), ih (pushWordLE ByteArray.empty w), pushWordLE_data, pushWordLE_data]
    have he : ByteArray.empty.data = #[] := rfl
    rw [he, Array.empty_append, Array.append_assoc]

private theorem bioWordsToBytes_append (a b : List (BitVec 32)) :
    (bioWordsToBytes (a ++ b)).data =
      (bioWordsToBytes a).data ++ (bioWordsToBytes b).data := by
  unfold bioWordsToBytes
  rw [List.foldl_append, foldl_pushWordLE_data]
  rfl

theorem bioWordsToBytes_size (ws : List (BitVec 32)) :
    (bioWordsToBytes ws).size = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : w :: rest = [w] ++ rest := rfl
    rw [hcons]
    change (bioWordsToBytes ([w] ++ rest)).data.size = 4 * ([w] ++ rest).length
    rw [bioWordsToBytes_append, Array.size_append]
    change (bioWordsToBytes [w]).size + (bioWordsToBytes rest).size = _
    rw [ih]
    have h1 : (bioWordsToBytes [w]).size = 4 := by
      change (pushWordLE ByteArray.empty w).data.size = 4
      rw [pushWordLE_data]; rfl
    rw [h1]; simp; omega

theorem wordsToByteArray_size (ws : List (BitVec 32)) :
    (wordsToByteArray ws).size = 4 * ws.length :=
  bioWordsToBytes_size ws

private theorem splitWords16_length_sum (ws : List (BitVec 32)) :
    ((splitWords16 ws).map List.length).sum = ws.length := by
  fun_induction splitWords16 ws with
  | case1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, ih]; omega
  | case2 => rfl
  | case3 rest _ _ => simp

theorem c0HeadWords_len : c0HeadWords.length = 130 := by
  rw [← splitWords16_length_sum]; decide

theorem c1HeadWords_len : c1HeadWords.length = 95 := by
  rw [← splitWords16_length_sum]; decide

theorem sharedAuxWords_len : sharedAuxWords.length = 90 := by
  rw [← splitWords16_length_sum]; decide

theorem c0FlushCycWords_len : c0FlushCycWords.length = 21 := by
  rw [← splitWords16_length_sum]; decide

theorem c1FlushCycWords_len : c1FlushCycWords.length = 21 := by
  rw [← splitWords16_length_sum]; decide

theorem sharedHaltWords_len : sharedHaltWords.length = 10 := by
  rw [← splitWords16_length_sum]; decide

theorem sharedCoreWords_len : sharedCoreWords.length = 442 := by
  rw [← splitWords16_length_sum]; decide

theorem sharedRodataWords_len : sharedRodataWords.length = 53 := by
  rw [← splitWords16_length_sum]; decide

private theorem byteAt_words_slice (pre mid post : List (BitVec 32)) (i : Nat)
    (hi : i < (wordsToByteArray mid).size) :
    byteAt (wordsToByteArray (pre ++ mid ++ post))
      (4 * pre.length + i) = byteAt (wordsToByteArray mid) i := by
  unfold wordsToByteArray at hi ⊢
  have hszPre : (bioWordsToBytes pre).size = 4 * pre.length := bioWordsToBytes_size pre
  have hszMid : (bioWordsToBytes mid).size = 4 * mid.length := bioWordsToBytes_size mid
  have hszAll : (bioWordsToBytes (pre ++ mid ++ post)).size =
      4 * pre.length + 4 * mid.length + 4 * post.length := by
    rw [bioWordsToBytes_size]; simp; omega
  have hltAll : 4 * pre.length + i < (bioWordsToBytes (pre ++ mid ++ post)).size := by omega
  unfold byteAt
  rw [dite_eq_left hltAll, dite_eq_left hi]
  change (bioWordsToBytes (pre ++ mid ++ post)).data[4 * pre.length + i]'hltAll =
    (bioWordsToBytes mid).data[i]'hi
  have hdata : (bioWordsToBytes (pre ++ mid ++ post)).data =
      (bioWordsToBytes pre).data ++ (bioWordsToBytes mid).data ++ (bioWordsToBytes post).data := by
    rw [bioWordsToBytes_append, bioWordsToBytes_append]
  simp only [hdata]
  have h1 : 4 * pre.length + i <
      ((bioWordsToBytes pre).data ++ (bioWordsToBytes mid).data).size := by
    simp only [Array.size_append]; change 4 * pre.length + i < (bioWordsToBytes pre).size +
      (bioWordsToBytes mid).size; omega
  rw [Array.getElem_append_left h1]
  have h2 : (bioWordsToBytes pre).data.size ≤ 4 * pre.length + i := by
    change (bioWordsToBytes pre).size ≤ _; omega
  rw [Array.getElem_append_right h2]
  have hidx : 4 * pre.length + i - (bioWordsToBytes pre).data.size = i := by
    change 4 * pre.length + i - (bioWordsToBytes pre).size = i; omega
  simp only [hidx]

/-- Structural O(1) `SubImageAt` theorem for any contiguous word slice `pre ++ mid ++ post`. -/
theorem subImageAt_words_slice (pre mid post : List (BitVec 32))
    (hfit : 4 * (pre.length + mid.length + post.length) ≤ 0x1000) :
    SubImageAt (wordsToByteArray (pre ++ mid ++ post)) (wordsToByteArray mid)
      0#32 (BitVec.ofNat 32 (4 * pre.length)) := by
  have hszMid : (wordsToByteArray mid).size = 4 * mid.length := bioWordsToBytes_size mid
  have hszAll : (wordsToByteArray (pre ++ mid ++ post)).size =
      4 * (pre.length + mid.length + post.length) := by
    unfold wordsToByteArray; rw [bioWordsToBytes_size]; simp; omega
  have hbase : (BitVec.ofNat 32 (4 * pre.length)).toNat = 4 * pre.length := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨by rw [hszAll]; simp; omega, by simp,
    by rw [hszMid, hszAll, hbase]; simp; omega, fun i hi => ?_⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, hbase]
  exact byteAt_words_slice pre mid post i hi

/-- Fast 16-stride `drop` so kernel `decide` slices anywhere inside `sharedCoreWords` in `≤ 28`
recursion steps. -/
def dropWords16 : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, xs => xs
  | k + 1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => dropWords16 k rest
  | _ + 1, _ => []

theorem dropWords16_eq_drop (k : Nat) (xs : List (BitVec 32)) :
    dropWords16 k xs = xs.drop (16 * k) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    match xs with
    | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
      a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest =>
      rw [dropWords16, ih, show 16 * (k + 1) = (16 * k) + 16 by omega]
      rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
      [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] |
      [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _] |
      [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _] |
      [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] |
      [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      simp only [dropWords16]
      rw [List.drop_eq_nil_of_le (by simp; try omega)]

/-- Structural `SubImageAt` for any `(start, len)` sub-slice of a 32-bit word list `ws`,
relocated at arbitrary `baseAddr` (`baseAddr + 4*ws.length ≤ 0x1000`). -/
theorem subImageAt_sliceWords (ws : List (BitVec 32)) (baseAddr : BitVec 32) (start len : Nat)
    (hfit : baseAddr.toNat + 4 * ws.length ≤ 0x1000) (hle : start + len ≤ ws.length) :
    SubImageAt (wordsToByteArray ws) (wordsToByteArray ((ws.drop start).take len))
      baseAddr (baseAddr + BitVec.ofNat 32 (4 * start)) := by
  have hdecomp : ws = ws.take start ++ (ws.drop start).take len ++ ws.drop (start + len) := by
    have h1 := (List.take_append_drop start ws).symm
    have h2 := (List.take_append_drop len (ws.drop start)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc, ← h2, ← h1]
  have hpreLen : (ws.take start).length = start := by simp; omega
  have hmidLen : ((ws.drop start).take len).length = len := by simp; omega
  have h0 := subImageAt_words_slice (ws.take start) ((ws.drop start).take len)
    (ws.drop (start + len)) (by simp; omega)
  rw [← hdecomp, hpreLen] at h0
  rcases h0 with ⟨_, _, _, hb⟩
  have hszAll : (wordsToByteArray ws).size = 4 * ws.length := wordsToByteArray_size ws
  have hszMid : (wordsToByteArray ((ws.drop start).take len)).size = 4 * len := by
    rw [wordsToByteArray_size, hmidLen]
  have hsubNat : (baseAddr + BitVec.ofNat 32 (4 * start)).toNat = baseAddr.toNat + 4 * start := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [hszAll]; omega, by omega, by rw [hszMid, hszAll, hsubNat]; omega, fun i hi => ?_⟩
  have hdelta : (baseAddr + BitVec.ofNat 32 (4 * start)).toNat - baseAddr.toNat =
      (BitVec.ofNat 32 (4 * start)).toNat - (0#32).toNat := by
    rw [hsubNat]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]; omega
  rw [hdelta]
  exact hb i hi

theorem c0_subImage_sharedCore : SubImageAt c0TextImg sharedCoreImg 0#32 0x03f0#32 := by
  have hlen : (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords ++ sharedHaltWords ++
    [0#32]).length =
      252 := by
    simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len, sharedHaltWords_len]
  have h := subImageAt_words_slice
    (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords ++ sharedHaltWords ++ [0#32])
    sharedCoreWords [] (by rw [hlen, sharedCoreWords_len]; decide)
  rw [hlen] at h
  simpa [c0TextImg, sharedCoreImg, c0TextWords] using h

theorem c1_subImage_sharedCore : SubImageAt c1TextImg sharedCoreImg 0#32 0x0364#32 := by
  have hlen : (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords ++ sharedHaltWords ++
    [0#32]).length =
      217 := by
    simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len, sharedHaltWords_len]
  have h := subImageAt_words_slice
    (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords ++ sharedHaltWords ++ [0#32])
    sharedCoreWords [] (by rw [hlen, sharedCoreWords_len]; decide)
  rw [hlen] at h
  simpa [c1TextImg, sharedCoreImg, c1TextWords] using h

theorem c0_subImage_sharedAux : SubImageAt c0TextImg sharedAuxImg 0#32 0x0208#32 := by
  have h := subImageAt_words_slice c0HeadWords sharedAuxWords
    (c0FlushCycWords ++ sharedHaltWords ++ [0#32] ++ sharedCoreWords)
    (by simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len, sharedHaltWords_len,
          sharedCoreWords_len])
  rw [c0HeadWords_len] at h
  simpa [c0TextImg, sharedAuxImg, c0TextWords, List.append_assoc] using h

theorem c1_subImage_sharedAux : SubImageAt c1TextImg sharedAuxImg 0#32 0x017c#32 := by
  have h := subImageAt_words_slice c1HeadWords sharedAuxWords
    (c1FlushCycWords ++ sharedHaltWords ++ [0#32] ++ sharedCoreWords)
    (by simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len, sharedHaltWords_len,
          sharedCoreWords_len])
  rw [c1HeadWords_len] at h
  simpa [c1TextImg, sharedAuxImg, c1TextWords, List.append_assoc] using h

theorem c0_subImage_sharedHalt : SubImageAt c0TextImg sharedHaltImg 0#32 0x03c4#32 := by
  have hlen : (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords).length = 241 := by
    simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len]
  have h := subImageAt_words_slice
    (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords) sharedHaltWords
    ([0#32] ++ sharedCoreWords)
    (by rw [hlen]; simp [sharedHaltWords_len, sharedCoreWords_len])
  rw [hlen] at h
  simpa [c0TextImg, sharedHaltImg, c0TextWords, List.append_assoc] using h

theorem c1_subImage_sharedHalt : SubImageAt c1TextImg sharedHaltImg 0#32 0x0338#32 := by
  have hlen : (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords).length = 206 := by
    simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len]
  have h := subImageAt_words_slice
    (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords) sharedHaltWords
    ([0#32] ++ sharedCoreWords)
    (by rw [hlen]; simp [sharedHaltWords_len, sharedCoreWords_len])
  rw [hlen] at h
  simpa [c1TextImg, sharedHaltImg, c1TextWords, List.append_assoc] using h

/-! ## 2. Relocatable Control-Flow 1-Step Rules (`JAL`, `JALR`, Conditional Branch) -/

private theorem pcOf32_add_int64_setWidth32 (a : BitVec 32) (imm : Int64) :
    ((pcOf32 a + imm).toBitVec.setWidth 32) = a + imm.toBitVec.setWidth 32 := by
  unfold pcOf32
  have hadd : (Int64.ofBitVec (a.zeroExtend 64) + imm).toBitVec =
      a.zeroExtend 64 + imm.toBitVec := rfl
  rw [hadd]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  rw [Nat.mod_eq_of_lt h1]
  have h2 : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h2, Nat.add_mod, Nat.mod_eq_of_lt a.isLt]

/-- Relocatable 1-step `JAL rd, rel` rule over `byteStepCT Config.rv32imc CtProfile.bao1x`. -/
theorem stepReloc_jal {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rd : Reg}
    {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgtEven : (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) },
        pcOf32 (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32)⟩,
       tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, MachineData.setReg, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  simp only [pcOf32_add_int64_setWidth32, ↓reduceIte, htgtEven, Kraken.Effects.All]
  have hlink : (Int64.ofBitVec ((subrBase + BitVec.ofNat 32 off +
      BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
      subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz := pcOf32_setWidth32 _
  rw [hlink]
  exact hcont

/-- Relocatable 1-step `JALR rd, rs1, 0` (e.g. `c.jr x1`, `c.jr x26`, `jalr x0, x1, 0`) rule. -/
theorem stepReloc_jalr0 {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rd rs1 : Reg}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.JALR rd rs1 (.int64 0)⟩))
    (htgtEven : (d.regs.get rs1 &&& ~~~1#32).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) },
        pcOf32 (d.regs.get rs1 &&& ~~~1#32)⟩,
       tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz,
         .jalr (d.regs.get rs1 &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, MachineData.setReg, ConstExpr.interp!,
    Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hsw : (Int64.ofBitVec ((d.regs.get rs1 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
      d.regs.get rs1 &&& ~~~1#32 := pcOf32_setWidth32 _
  have hlink : (Int64.ofBitVec ((subrBase + BitVec.ofNat 32 off +
      BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
      subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz := pcOf32_setWidth32 _
  simp only [hsw, hlink, ↓reduceIte, htgtEven, Kraken.Effects.All]
  exact hcont

/-- Relocatable 1-step `BGE rs1, rs2, rel` (e.g. `bgez a0, .Lk_round`) rule. -/
theorem stepReloc_bge {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.BGE rs1 rs2 (.int64 imm)⟩))
    (htgtEven : !(d.regs.get rs1).slt (d.regs.get rs2) = true →
      (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := !(d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc := if taken then subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, pcOf32 nextPc⟩,
         tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  dsimp only at hcont
  cases ht : !(d.regs.get rs1).slt (d.regs.get rs2)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [ht, ↓reduceIte, pcOf32_add_int64_setWidth32, htgtEven ht,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

/-- Relocatable 1-step `BNE rs1, rs2, rel` rule (loop back-edges in `.Lreset_state`, `.L_cmd_halt`,
`.Lunpack_lanes`, `.Lsave_seed_r`, `.Lsamp_ntt_*`). -/
theorem stepReloc_bne {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (htgtEven : (d.regs.get rs1 != d.regs.get rs2) = true →
      (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 != d.regs.get rs2
      let nextPc := if taken then subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, pcOf32 nextPc⟩,
         tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  dsimp only at hcont
  cases ht : (d.regs.get rs1 != d.regs.get rs2)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [ht, ↓reduceIte, pcOf32_add_int64_setWidth32, htgtEven ht,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

/-- Relocatable 1-step `BEQ rs1, rs2, rel` rule. -/
theorem stepReloc_beq {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (htgtEven : (d.regs.get rs1 == d.regs.get rs2) = true →
      (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 == d.regs.get rs2
      let nextPc := if taken then subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, pcOf32 nextPc⟩,
         tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  dsimp only at hcont
  cases ht : (d.regs.get rs1 == d.regs.get rs2)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [ht, ↓reduceIte, pcOf32_add_int64_setWidth32, htgtEven ht,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

/-- Relocatable 1-step `BGEU rs1, rs2, rel` rule (used in `.Lsamp_chk` and opcode bounds check). -/
theorem stepReloc_bgeu {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.BGEU rs1 rs2 (.int64 imm)⟩))
    (htgtEven : !(d.regs.get rs1).ult (d.regs.get rs2) = true →
      (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := !(d.regs.get rs1).ult (d.regs.get rs2)
      let nextPc := if taken then subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, pcOf32 nextPc⟩,
         tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  dsimp only at hcont
  cases ht : !(d.regs.get rs1).ult (d.regs.get rs2)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [ht, ↓reduceIte, pcOf32_add_int64_setWidth32, htgtEven ht,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

/-! ## 3. Reachable-PC `CTByteSem` → `SeqCore.CoreIoExec` Lifter -/

/-- Pointwise instruction purity at one concrete PC `pc` inside `(img, baseAddr)`:
avoids checking unreachable mid-instruction halfwords inside 32-bit instructions. -/
def BioPcPureRv32eScratch (img : ByteArray) (baseAddr pc : BitVec 32) : Prop :=
  pc.getLsbD 0 = false ∧
  pcInImage baseAddr img.size (pcOf32 pc) ∧
  let off := pc.toNat - baseAddr.toNat
  off + 2 ≤ img.size ∧
  let lo16 := readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    off + 4 ≤ img.size ∧
    match bioDecode lo16 (readU32LE img off) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False
  else
    match bioDecode lo16 (0#16 ++ lo16) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False

/-- Kernel-decidable single-offset purity check inside standalone `subr`. -/
def checkPureAtOff (subr : ByteArray) (off : Nat) : Bool :=
  decide (off % 2 = 0) &&
  decide (off + 2 ≤ subr.size) &&
  let lo16 := readU16LE subr off
  if lo16.extractLsb' 0 2 == 3#2 then
    decide (off + 4 ≤ subr.size) &&
    match bioDecode lo16 (readU32LE subr off) with
    | some d => isPureRv32eScratchBioInstr d
    | none   => false
  else
    match bioDecode lo16 (0#16 ++ lo16) with
    | some d => isPureRv32eScratchBioInstr d
    | none   => false

theorem bioPcPureRv32eScratch_of_subImageAt {img subr : ByteArray}
    {baseAddr subrBase : BitVec 32} {off : Nat}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hal : subrBase.toNat % 4 = 0)
    (hchk : checkPureAtOff subr off = true) :
    BioPcPureRv32eScratch img baseAddr (subrBase + BitVec.ofNat 32 off) := by
  rcases hsub with ⟨hf, hle, hhi, hbytes⟩
  unfold checkPureAtOff at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hev, h2⟩, hbody⟩
  have hpcNat : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpcEven : (subrBase + BitVec.ofNat 32 off).getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not, hpcNat]; omega
  have hin : pcInImage baseAddr img.size (pcOf32 (subrBase + BitVec.ofNat 32 off)) := by
    refine ⟨hf, ?_, ?_⟩ <;> (rw [pcOf32_toUInt64_toNat, hpcNat]; omega)
  have hoffEq : (subrBase + BitVec.ofNat 32 off).toNat - baseAddr.toNat =
      subrBase.toNat - baseAddr.toNat + off := by omega
  have h16 : readU16LE img ((subrBase + BitVec.ofNat 32 off).toNat - baseAddr.toNat) =
      readU16LE subr off := by
    rw [hoffEq]
    exact SubImageAt.readU16LE_eq ⟨hf, hle, hhi, hbytes⟩ h2
  refine ⟨hpcEven, hin, by omega, ?_⟩
  dsimp only
  rw [h16]
  by_cases h32 : ((readU16LE subr off).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hbody ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    have h32eq : readU32LE img ((subrBase + BitVec.ofNat 32 off).toNat - baseAddr.toNat) =
        readU32LE subr off := by
      rw [hoffEq]
      exact SubImageAt.readU32LE_eq ⟨hf, hle, hhi, hbytes⟩ hbody.1
    refine ⟨by omega, ?_⟩
    rw [h32eq]
    cases hd : bioDecode (readU16LE subr off) (readU32LE subr off) with
    | none => rw [hd] at hbody; cases hbody.2
    | some d => rw [hd] at hbody; exact hbody.2
  · rw [ite_eq_right h32] at hbody ⊢
    cases hd : bioDecode (readU16LE subr off) (0#16 ++ readU16LE subr off) with
    | none => rw [hd] at hbody; cases hbody
    | some d => rw [hd] at hbody; exact hbody

/-- Check every instruction boundary in `subr` starting at `off` for `n` steps is pure
  RV32E+scratch. -/
def checkPureAutoBlock (subr : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, off =>
    checkPureAtOff subr off &&
    match fetchAtOff subr off with
    | some (sz, _) => checkPureAutoBlock subr n (off + sz)
    | none => false

private theorem bioReadHalf_eq_bytes_even' (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a =
      bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]; have ha := a.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem bioFetch_eq_readU' {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    (core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf cid shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat)) ∧
    (core.pc.toNat - baseAddr.toNat + 4 ≤ img.size →
      bioFetchWord32 cid shared core.pc = readU32LE img (core.pc.toNat - baseAddr.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact pcOf32_toUInt64_toNat core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  have hbo := hrel.codeEq.1
  let off := core.pc.toNat - baseAddr.toNat
  have hRB : ∀ k, off + k < img.size →
      bioReadByte cid shared (core.pc + BitVec.ofNat 32 k) =
        (byteAt img (off + k)).toBitVec := fun k hk => by
    have ha : core.pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha]; exact hrel.codeEq.2.2 (off + k) hk
  refine ⟨fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte cid shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [bioReadHalf_eq_bytes_even' cid shared core.pc hrel.pcEven,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
  · have h0 : bioReadByte cid shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [bioReadHalf_eq_bytes_even' cid shared core.pc hrel.pcEven,
      bioReadHalf_eq_bytes_even' cid shared (core.pc + 2#32) he2,
      show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    wnf_omega

private theorem bioPcPure_implies_hbio {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hpure : BioPcPureRv32eScratch img baseAddr core.pc) :
    match bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False := by
  obtain ⟨h16, h32⟩ := bioFetch_eq_readU' hrel hin
  rcases hpure with ⟨_, _, h2, hbody⟩
  dsimp only at hbody
  rw [h16 h2]
  by_cases h3 : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h3] at hbody
    rw [h32 hbody.1]; exact hbody.2
  · rw [ite_eq_right h3] at hbody
    have hdecEq : bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
        (bioFetchWord32 cid shared core.pc) =
        bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) := by
      unfold bioDecode; simp [Bool.eq_false_iff.mpr h3]
    rw [hdecEq]; exact hbody

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
