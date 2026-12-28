/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Relocatable `ByteCtStep` Word-Array & Reachable-PC Lifter (`Pqc.BaoWeb2k1p.RelocStep`)

Internal proof-engineering kit built directly on `BioKrakenKit v2` (`ByteCtStep`, `SeqCore`,
`Kraken.RISCV.CTByteSem`, `Kraken.SeparationMem`):

1. **Parametric Relocatable Fetch (`fetchAtOff`, `fetchDecode_reloc`):**
   decodes concrete byte offsets in a standalone subimage `subr` once via `by decide`,
   independent of `subrBase` (`subrBase.toNat % 4 = 0 ∧ subrBase.toNat + subr.size ≤ 0x1000`).
2. **O(1) Word-Array Separation Memory (`words32Mem`, `load_words32_sep`, `store_words32_sep`):**
   resolves `LW` / `SW` / `SH` directly inside `Eq ((words32ToBytes ws).At base) ⋆ R` without
   splitting 244-word stack frames into per-word separation conjuncts.
3. **Reachable-PC `CTByteSem` → `SeqCore.CoreIoExec` Lifter:**
   lifts any `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)` proof whose
   visited PCs (`fetchPcsOfLeak L`) are certified pure `{x0..x15, x26, x27}` RV32IMC instructions,
   avoiding false rejections on unreachable mid-instruction halfwords.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Parametric Relocatable Fetch & Pure-PC Certificates -/

/-- Canonical 64-bit zero-extended PC for a 32-bit BIO address. -/
def pcOf32 (a : BitVec 32) : Int64 :=
  Int64.ofBitVec (a.zeroExtend 64)

/-- Base-independent instruction fetch at concrete offset `off` inside standalone `subr`. -/
def fetchAtOff (subr : ByteArray) (off : Nat) : Option (Nat × Instr) :=
  fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off)

/-- Convert a list of 32-bit little-endian words to a `ByteArray`. -/
def wordsToByteArray (ws : List (BitVec 32)) : ByteArray :=
  bioWordsToBytes ws

theorem pcOf32_toUInt64_toNat (a : BitVec 32) :
    (pcOf32 a).toUInt64.toNat = a.toNat := by
  unfold pcOf32; wnf_omega

theorem pcOf32_setWidth32 (a : BitVec 32) :
    (pcOf32 a).toBitVec.setWidth 32 = a := by
  unfold pcOf32; wnf_omega

theorem pcOf32_add_sz (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec
      ((((pcOf32 a).toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64) =
    pcOf32 (a + BitVec.ofNat 32 sz) := by
  rw [pcOf32_setWidth32]; rfl

theorem fetchDecode_reloc {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {ins : Instr}
    (hal : subrBase.toNat % 4 = 0) (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ins)) :
    fetchDecode Config.rv32imc subr subrBase (pcOf32 (subrBase + BitVec.ofNat 32 off)) =
      some (sz, ins) := by
  have hpcNat : (pcOf32 (subrBase + BitVec.ofNat 32 off)).toUInt64.toNat =
      subrBase.toNat + off := by
    rw [pcOf32_toUInt64_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h0Nat : (Int64.ofNat off).toUInt64.toNat = off := by
    have hlt : off < 2 ^ 64 := by omega
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h0In : pcInImage 0#32 subr.size (Int64.ofNat off) := by
    refine ⟨by simp; omega, by rw [h0Nat]; simp, by rw [h0Nat]; simp; omega⟩
  have hRelIn : pcInImage subrBase subr.size (pcOf32 (subrBase + BitVec.ofNat 32 off)) := by
    refine ⟨by omega, by rw [hpcNat]; omega, by rw [hpcNat]; omega⟩
  have hSubEq :
      (pcOf32 (subrBase + BitVec.ofNat 32 off)).toUInt64.toNat - subrBase.toNat =
      (Int64.ofNat off).toUInt64.toNat - (0#32).toNat := by
    rw [hpcNat, h0Nat]; simp
  have hModEq :
      (pcOf32 (subrBase + BitVec.ofNat 32 off)).toUInt64.toNat % 2 =
      (Int64.ofNat off).toUInt64.toNat % 2 := by
    rw [hpcNat, h0Nat]; omega
  unfold fetchAtOff fetchDecode at hdec
  unfold fetchDecode
  simp only [h0In, ↓reduceIte, Config.rv32imc, Config.ialign, hSubEq, hModEq] at hdec ⊢
  simp only [hRelIn, ↓reduceIte]
  exact hdec

/-- Relocatable 1-step `byteStepCT` rule for standalone `subr` at arbitrary aligned `subrBase`. -/
theorem byteStepCT_reloc_step {prof : CtProfile} {subr : ByteArray} {subrBase : BitVec 32}
    {off sz : Nat} {ins : Instr} {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 4 = 0) (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ins))
    (hcont : execDecodedCT Config.rv32imc prof
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ sz ins
      (Eventually (byteStepCT Config.rv32imc prof subr subrBase) post)) :
    Eventually (byteStepCT Config.rv32imc prof subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ :=
  byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) hcont

/-! ## 2. O(1) Word-Array Separation Memory (`words32Mem`, `load/store_words32_sep`) -/

/-- Little-endian byte expansion of a 32-bit word list via `UInt32.toBytes`. -/
def words32Bytes (ws : List (BitVec 32)) : List UInt8 :=
  (ws.map fun w => (UInt32.ofBitVec w).toBytes).flatten

theorem words32Bytes_length (ws : List (BitVec 32)) : (words32Bytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [words32Bytes, List.map_cons, List.flatten_cons, List.length_append,
      UInt32.toBytes_length, List.length_cons] at ih ⊢
    omega

/-- Little-endian 4-byte chunk representing a contiguous 32-bit word array at `base`. -/
def words32Mem (base : BitVec 32) (ws : List (BitVec 32)) : Mem 32 :=
  (words32Bytes ws).At base

theorem words32Mem_cons (base : BitVec 32) (w : BitVec 32) (ws : List (BitVec 32))
    (hfit : base.toNat + 4 * (ws.length + 1) ≤ 0x1000) :
    Eq (words32Mem base (w :: ws)) =
      Eq ((UInt32.ofBitVec w).At base) ⋆ Eq (words32Mem (base + 4#32) ws) := by
  unfold words32Mem words32Bytes
  simp only [List.map_cons, List.flatten_cons]
  have hlen : (UInt32.ofBitVec w).toBytes.length = 4 := UInt32.toBytes_length _
  have hsep := Mem.At_append_sep (UInt32.ofBitVec w).toBytes (words32Bytes ws) base (by
    rw [hlen, words32Bytes_length]; omega)
  rw [hlen] at hsep
  exact hsep

/-- Split `Eq (words32Mem base ws)` at index `i < ws.length` into the single word cell `ws[i]`
at `base + 4*i` plus an abstract frame `F`, reusable for both load and store! -/
theorem words32Mem_split (base : BitVec 32) (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length)
    (hfit : base.toNat + 4 * ws.length ≤ 0x1000) :
    ∃ F : Mem 32 → Prop,
      Eq (words32Mem base ws) =
        Eq ((UInt32.ofBitVec (ws[i]'hi)).At (base + BitVec.ofNat 32 (4 * i))) ⋆ F ∧
      ∀ v : BitVec 32,
        Eq ((UInt32.ofBitVec v).At (base + BitVec.ofNat 32 (4 * i))) ⋆ F =
          Eq (words32Mem base (ws.set i v)) := by
  induction ws generalizing base i with
  | nil => cases hi
  | cons w rest ih =>
    have hcons := words32Mem_cons base w rest (by simpa using hfit)
    cases i with
    | zero =>
      refine ⟨Eq (words32Mem (base + 4#32) rest), ?_, fun v => ?_⟩
      · simpa using hcons
      · have hc2 := words32Mem_cons base v rest (by simpa using hfit)
        simpa [List.set] using hc2.symm
    | succ k =>
      have hk : k < rest.length := by simpa using hi
      have hfit' : (base + 4#32).toNat + 4 * rest.length ≤ 0x1000 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hfit ⊢; simp at hfit; omega
      obtain ⟨F', hEq, hSet⟩ := ih (base + 4#32) k hk hfit'
      have hAddr : base + 4#32 + BitVec.ofNat 32 (4 * k) =
          base + BitVec.ofNat 32 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp at hfit; omega
      refine ⟨Eq ((UInt32.ofBitVec w).At base) ⋆ F', ?_, fun v => ?_⟩
      · simp only [List.getElem_cons_succ]
        rw [hcons, hEq, hAddr, Std.ExtHashMap.sep_comm_l]
      · have hc2 := words32Mem_cons base w (rest.set k v) (by simpa using hfit)
        rw [List.set, hc2, ← hSet v, hAddr, Std.ExtHashMap.sep_comm_l]

theorem load_all_words32_sep {d : MachineData 32} {base : BitVec 32} {ws : List (BitVec 32)}
    {i : Nat} (hi : i < ws.length) {R : Mem 32 → Prop}
    {ret : BitVec 32 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 4 * ws.length ≤ 0x1000)
    (hmem : d.dmem =⋆ Eq (words32Mem base ws) ⋆ R) :
    (MachineData.load d (base + BitVec.ofNat 32 (4 * i)) .W32 ret).All post =
      (ret (ws[i]'hi) d).All post := by
  obtain ⟨F, hSp, _⟩ := words32Mem_split base ws i hi hfit
  rw [hSp, Std.ExtHashMap.sep_assoc] at hmem
  have halA : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true := by
    unfold isAligned
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
    omega
  exact load_all_u32_sep hmem halA

theorem store_all_words32_sep_cont {d : MachineData 32} {base : BitVec 32} {ws : List (BitVec 32)}
    {i : Nat} (hi : i < ws.length) {v : BitVec 32} {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 4 * ws.length ≤ 0x1000)
    (hmem : d.dmem =⋆ Eq (words32Mem base ws) ⋆ R)
    (hk : ∀ dm', (dm' =⋆ Eq (words32Mem base (ws.set i v)) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d (base + BitVec.ofNat 32 (4 * i)) (mw := .W32) v ret).All post := by
  obtain ⟨F, hSp, hSet⟩ := words32Mem_split base ws i hi hfit
  rw [hSp, Std.ExtHashMap.sep_assoc] at hmem
  have halA : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true := by
    unfold isAligned
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
    omega
  refine store_all_u32_sep_cont hmem halA fun dm' hdm' => ?_
  rw [← Std.ExtHashMap.sep_assoc, hSet v] at hdm'
  exact hk dm' hdm'

/-- Update the low (`hiHalf = false`) or high (`hiHalf = true`) 16 bits of word `w`. -/
def setHalfInWord32 (w : BitVec 32) (hiHalf : Bool) (v : BitVec 16) : BitVec 32 :=
  if hiHalf then v ++ w.extractLsb' 0 16 else w.extractLsb' 16 16 ++ v

theorem store_all_u16_in_words32_sep_cont {d : MachineData 32} {base : BitVec 32}
    {ws : List (BitVec 32)} {h : Nat} (hh : h / 2 < ws.length) {v : BitVec 16} {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 4 * ws.length ≤ 0x1000)
    (hmem : d.dmem =⋆ Eq (words32Mem base ws) ⋆ R)
    (hk : ∀ dm',
      (dm' =⋆ Eq (words32Mem base (ws.set (h / 2)
        (setHalfInWord32 (ws[h / 2]'hh) (h % 2 == 1) v))) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d (base + BitVec.ofNat 32 (2 * h)) (mw := .W16) v ret).All post := by
  obtain ⟨F, hSp, hSet⟩ := words32Mem_split base ws (h / 2) hh hfit
  rw [hSp, Std.ExtHashMap.sep_assoc] at hmem
  have halA : isAligned .W16 (base + BitVec.ofNat 32 (2 * h)) = true := by
    unfold isAligned
    simp only [Bool.not_eq_true']
    have hmod : (base + BitVec.ofNat 32 (2 * h)).toNat % 2 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]; omega
  rw [u32_At_eq_u16_sep] at hmem
  by_cases hpar : h % 2 = 0
  · have hAddr : base + BitVec.ofNat 32 (4 * (h / 2)) = base + BitVec.ofNat 32 (2 * h) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [Std.ExtHashMap.sep_assoc, hAddr] at hmem
    refine store_all_u16_sep_cont hmem halA fun dm' hdm' => ?_
    have hJoin : Eq ((UInt16.ofBitVec v).At (base + BitVec.ofNat 32 (4 * (h / 2)))) ⋆
        Eq ((UInt16.ofBitVec ((ws[h / 2]'hh).extractLsb' 16 16)).At
          (base + BitVec.ofNat 32 (4 * (h / 2)) + 2#32)) =
        Eq ((UInt32.ofBitVec (setHalfInWord32 (ws[h / 2]'hh) (h % 2 == 1) v)).At
          (base + BitVec.ofNat 32 (4 * (h / 2)))) := by
      rw [u32_At_eq_u16_sep]
      have hne : (h % 2 == 1) = false := by simp [hpar]
      simp only [setHalfInWord32, hne, Bool.false_eq_true, ↓reduceIte]
      have hlo : ((ws[h / 2]'hh).extractLsb' 16 16 ++ v).extractLsb' 0 16 = v := by wnf_bv
      have hhi : ((ws[h / 2]'hh).extractLsb' 16 16 ++ v).extractLsb' 16 16 =
          (ws[h / 2]'hh).extractLsb' 16 16 := by wnf_bv
      rw [hlo, hhi]
    rw [← hAddr, ← Std.ExtHashMap.sep_assoc, hJoin, ← Std.ExtHashMap.sep_assoc, hSet] at hdm'
    exact hk dm' hdm'
  · have hAddr : base + BitVec.ofNat 32 (4 * (h / 2)) + 2#32 = base + BitVec.ofNat 32 (2 * h) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [Std.ExtHashMap.sep_comm (Eq ((UInt16.ofBitVec ((ws[h / 2]'hh).extractLsb' 0 16)).At _)),
      Std.ExtHashMap.sep_assoc, hAddr] at hmem
    refine store_all_u16_sep_cont hmem halA fun dm' hdm' => ?_
    have hJoin : Eq ((UInt16.ofBitVec v).At (base + BitVec.ofNat 32 (4 * (h / 2)) + 2#32)) ⋆
        Eq ((UInt16.ofBitVec ((ws[h / 2]'hh).extractLsb' 0 16)).At
          (base + BitVec.ofNat 32 (4 * (h / 2)))) =
        Eq ((UInt32.ofBitVec (setHalfInWord32 (ws[h / 2]'hh) (h % 2 == 1) v)).At
          (base + BitVec.ofNat 32 (4 * (h / 2)))) := by
      rw [Std.ExtHashMap.sep_comm, u32_At_eq_u16_sep]
      have h1 : (h % 2 == 1) = true := by simp only [beq_iff_eq]; omega
      simp only [setHalfInWord32, h1, ↓reduceIte]
      have hlo : (v ++ (ws[h / 2]'hh).extractLsb' 0 16).extractLsb' 0 16 =
          (ws[h / 2]'hh).extractLsb' 0 16 := by wnf_bv
      have hhi : (v ++ (ws[h / 2]'hh).extractLsb' 0 16).extractLsb' 16 16 = v := by wnf_bv
      rw [hlo, hhi]
    rw [← hAddr, ← Std.ExtHashMap.sep_assoc, hJoin, ← Std.ExtHashMap.sep_assoc, hSet] at hdm'
    exact hk dm' hdm'

/-! ## 3. Reflective Relocatable Straight-Line Block Executor (`FlatHint`, `execFlatBlock`) -/

/-- Memory-region hint for reflective straight-line execution over `(stk, ro)`. -/
inductive FlatHint where
  | none
  | stk (idx : Nat)
  | ro (idx : Nat)
  deriving DecidableEq, Repr

/-- Single straight-line instruction step on `(rf, stk)` against `(stkBase, roBase, ro)`. -/
noncomputable def stepFlatOp (stkBase roBase pc : BitVec 32) (sz : Nat) (op : Operation)
    (hint : FlatHint) (rf : RegFile 32) (stk ro : List (BitVec 32)) :
    Option (RegFile 32 × List (BitVec 32) × LeakTrace 32) :=
  let nextPc : Int64 := pcOf32 (pc + BitVec.ofNat 32 sz)
  let pcs : Std.Rco Int64 := ⟨pcOf32 pc, nextPc⟩
  letI : Kraken.Labels := ⟨fun _ => none⟩
  match op with
  | .ADD rd rs1 rs2 =>
    some (rf.set rd (rf.get rs1 + rf.get rs2), stk, [.fetch pc sz])
  | .SUB rd rs1 rs2 =>
    some (rf.set rd (rf.get rs1 - rf.get rs2), stk, [.fetch pc sz])
  | .XOR rd rs1 rs2 =>
    some (rf.set rd (rf.get rs1 ^^^ rf.get rs2), stk, [.fetch pc sz])
  | .OR rd rs1 rs2 =>
    some (rf.set rd (rf.get rs1 ||| rf.get rs2), stk, [.fetch pc sz])
  | .AND rd rs1 rs2 =>
    some (rf.set rd (rf.get rs1 &&& rf.get rs2), stk, [.fetch pc sz])
  | .SLL rd rs1 rs2 =>
    some (rf.set rd (rf.get rs1 <<< ((rf.get rs2).toNat % 32)), stk, [.fetch pc sz])
  | .ADDI rd rs1 imm =>
    some (rf.set rd (rf.get rs1 + (imm.interp! pcs).toBitVec.setWidth 32), stk, [.fetch pc sz])
  | .XORI rd rs1 imm =>
    some (rf.set rd (rf.get rs1 ^^^ (imm.interp! pcs).toBitVec.setWidth 32), stk, [.fetch pc sz])
  | .ORI rd rs1 imm =>
    some (rf.set rd (rf.get rs1 ||| (imm.interp! pcs).toBitVec.setWidth 32), stk, [.fetch pc sz])
  | .ANDI rd rs1 imm =>
    some (rf.set rd (rf.get rs1 &&& (imm.interp! pcs).toBitVec.setWidth 32), stk, [.fetch pc sz])
  | .SLLI rd rs1 sh =>
    if sh < 32 then some (rf.set rd (rf.get rs1 <<< sh), stk, [.fetch pc sz]) else none
  | .SRLI rd rs1 sh =>
    if sh < 32 then some (rf.set rd (rf.get rs1 >>> sh), stk, [.fetch pc sz]) else none
  | .LUI rd imm =>
    let raw32 : BitVec 32 := ((imm.interp! pcs).toBitVec.setWidth 32) <<< 12
    some (rf.set rd raw32, stk, [.fetch pc sz])
  | .AUIPC rd imm =>
    let raw32 : BitVec 32 := ((imm.interp! pcs).toBitVec.setWidth 32) <<< 12
    some (rf.set rd (pc + raw32), stk, [.fetch pc sz])
  | .LW rd src =>
    let addr := src.eval rf pcs
    match hint with
    | .stk i =>
      if hi : i < stk.length then
        if addr == stkBase + BitVec.ofNat 32 (4 * i) then
          some (rf.set rd (stk[i]'hi), stk, [.fetch pc sz, .load addr .W32])
        else none
      else none
    | .ro i =>
      if hi : i < ro.length then
        if addr == roBase + BitVec.ofNat 32 (4 * i) then
          some (rf.set rd (ro[i]'hi), stk, [.fetch pc sz, .load addr .W32])
        else none
      else none
    | .none => none
  | .SW rs2 dst =>
    let addr := dst.eval rf pcs
    match hint with
    | .stk i =>
      if i < stk.length then
        if addr == stkBase + BitVec.ofNat 32 (4 * i) then
          some (rf, stk.set i (rf.get rs2), [.fetch pc sz, .store addr .W32])
        else none
      else none
    | _ => none
  | _ => none

theorem stepFlatOp_sound {subr : ByteArray} {subrBase stkBase roBase : BitVec 32}
    {off sz : Nat} {ins : Instr} {hint : FlatHint}
    {rf rf' : RegFile 32} {stk stk' ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr Δ : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (halStk : stkBase.toNat % 4 = 0) (hfitStk : stkBase.toNat + 4 * stk.length ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hdec : fetchAtOff subr off = some (sz, ins))
    (hmem : dm =⋆ Eq (words32Mem stkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hstep : stepFlatOp stkBase roBase (subrBase + BitVec.ofNat 32 off) sz ins.op hint rf stk ro =
      some (rf', stk', Δ))
    (hcont : ∀ dm',
      (dm' =⋆ Eq (words32Mem stkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs },
          pcOf32 (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Xlen.bits]
  rw [pcOf32_setWidth32,
    show Int64.ofBitVec (BitVec.zeroExtend 64
      (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)) =
      pcOf32 (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) from rfl]
  cases hop : ins.op <;> rw [hop] at hstep
  case ADD | SUB | XOR | OR | AND | SLL | ADDI | XORI | ORI | ANDI | LUI | AUIPC =>
    simp only [stepFlatOp, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, MachineData.setReg]
    simpa [CtProfile.bao1x, Kraken.Effects.All, pcOf32_setWidth32] using hcont dm hmem
  case SLLI | SRLI =>
    unfold stepFlatOp at hstep
    dsimp only at hstep
    split at hstep
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass,
        MachineData.setReg]
      simpa [Kraken.Effects.All, hlt] using hcont dm hmem
    · cases hstep
  case LW rd src =>
    unfold stepFlatOp at hstep; dsimp only at hstep
    cases hint with
    | none => cases hstep
    | stk i =>
      dsimp only at hstep
      split at hstep
      · rename_i hi
        split at hstep
        · rename_i haddr
          simp only [beq_iff_eq] at haddr
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass,
            Kraken.Effects.All]
          rw [haddr]
          have hmem' : ({ regs := rf, dmem := dm, csrs := csrs } : MachineData 32).dmem =⋆
              Eq (words32Mem stkBase stk) ⋆ (Eq (words32Mem roBase ro) ⋆ R) := by
            simpa only [← Std.ExtHashMap.sep_assoc] using hmem
          rw [load_all_words32_sep hi halStk hfitStk hmem']
          simpa [MachineData.setReg, Kraken.Effects.All, haddr] using hcont dm hmem
        · cases hstep
      · cases hstep
    | ro i =>
      dsimp only at hstep
      split at hstep
      · rename_i hi
        split at hstep
        · rename_i haddr
          simp only [beq_iff_eq] at haddr
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass,
            Kraken.Effects.All]
          rw [haddr]
          have hmem' : ({ regs := rf, dmem := dm, csrs := csrs } : MachineData 32).dmem =⋆
              Eq (words32Mem roBase ro) ⋆ (Eq (words32Mem stkBase stk) ⋆ R) := by
            dsimp only
            rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm (Eq (words32Mem roBase ro))]
            exact hmem
          rw [load_all_words32_sep hi halRo hfitRo hmem']
          simpa [MachineData.setReg, Kraken.Effects.All, haddr] using hcont dm hmem
        · cases hstep
      · cases hstep
  case SW rs2 dst =>
    unfold stepFlatOp at hstep; dsimp only at hstep
    cases hint with
    | stk i =>
      dsimp only at hstep
      split at hstep
      · rename_i hi
        split at hstep
        · rename_i haddr
          simp only [beq_iff_eq] at haddr
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass,
            Kraken.Effects.All]
          rw [haddr]
          have hmem' : ({ regs := rf, dmem := dm, csrs := csrs } : MachineData 32).dmem =⋆
              Eq (words32Mem stkBase stk) ⋆ (Eq (words32Mem roBase ro) ⋆ R) := by
            simpa only [← Std.ExtHashMap.sep_assoc] using hmem
          refine store_all_words32_sep_cont hi halStk hfitStk hmem' fun dm' hdm' => ?_
          rw [← Std.ExtHashMap.sep_assoc] at hdm'
          simpa [Kraken.Effects.All, haddr] using hcont dm' hdm'
        · cases hstep
      · cases hstep
    | _ => cases hstep
  all_goals simp [stepFlatOp] at hstep

/-- Check a decoded block `(sz, ins, hint)` against `subr` starting at `off`. -/
def checkRelocFlatBlock (subr : ByteArray) (off : Nat) : List (Nat × Instr × FlatHint) → Bool
  | [] => true
  | (sz, ins, _) :: rest =>
    decide (off < subr.size) &&
    decide (fetchAtOff subr off = some (sz, ins)) &&
    checkRelocFlatBlock subr (off + sz) rest

/-- Run a straight-line flat block symbolically on `(rf, stk)`. -/
noncomputable def evalFlatBlock (subrBase stkBase roBase : BitVec 32) (off : Nat)
    (rf : RegFile 32) (stk ro : List (BitVec 32)) :
    List (Nat × Instr × FlatHint) → Option (Nat × RegFile 32 × List (BitVec 32) × LeakTrace 32)
  | [] => some (off, rf, stk, [])
  | (sz, ins, hint) :: rest =>
    match stepFlatOp stkBase roBase (subrBase + BitVec.ofNat 32 off) sz ins.op hint rf stk ro with
    | none => none
    | some (rf₁, stk₁, Δ₁) =>
      match evalFlatBlock subrBase stkBase roBase (off + sz) rf₁ stk₁ ro rest with
      | none => none
      | some (off', rf', stk', Δrest) => some (off', rf', stk', Δ₁ ++ Δrest)

/-- Standalone `stepFlatOp` length preservation helper. -/
theorem stepFlatOp_stk_length {stkBase roBase pc : BitVec 32} {sz : Nat} {op : Operation}
    {hint : FlatHint} {rf rf' : RegFile 32} {stk stk' ro : List (BitVec 32)} {Δ : LeakTrace 32}
    (hs : stepFlatOp stkBase roBase pc sz op hint rf stk ro = some (rf', stk', Δ)) :
    stk'.length = stk.length := by
  unfold stepFlatOp at hs
  cases op <;> dsimp only at hs
  all_goals try cases hs
  all_goals try rfl
  all_goals
    try
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨_, rfl, _⟩
      rfl
  case SLLI =>
    split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, rfl, _⟩; rfl
    · cases hs
  case SRLI =>
    split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, rfl, _⟩; rfl
    · cases hs
  case LW =>
    cases hint <;> dsimp only at hs <;> try cases hs
    all_goals
      split at hs
      · split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, rfl, _⟩; rfl
        · cases hs
      · cases hs
  case SW =>
    cases hint <;> dsimp only at hs <;> try cases hs
    split at hs
    · split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, rfl, _⟩
        exact List.length_set ..
      · cases hs
    · cases hs

/-- **Multi-Step Reflective Relocatable Block Soundness (`evalFlatBlock_sound`):**
steps ANY straight-line block of ALU + `LW`/`SW` instructions (e.g. an entire 50-instruction
Keccak row or bit-interleaving helper!) in ONE theorem call! -/
theorem evalFlatBlock_sound {subr : ByteArray} {subrBase stkBase roBase : BitVec 32}
    {off off' : Nat} {block : List (Nat × Instr × FlatHint)}
    {rf rf' : RegFile 32} {stk stk' ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr Δ : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (halStk : stkBase.toNat % 4 = 0) (hfitStk : stkBase.toNat + 4 * stk.length ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hchk : checkRelocFlatBlock subr off block = true)
    (hmem : dm =⋆ Eq (words32Mem stkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (heval : evalFlatBlock subrBase stkBase roBase off rf stk ro block = some (off', rf', stk', Δ))
    (hcont : ∀ dm',
      (dm' =⋆ Eq (words32Mem stkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs },
          pcOf32 (subrBase + BitVec.ofNat 32 off')⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  induction block generalizing off rf stk dm tr Δ with
  | nil =>
    simp only [evalFlatBlock, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl, rfl⟩
    simpa using hcont dm hmem
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins, hint⟩
    simp only [checkRelocFlatBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
    unfold evalFlatBlock at heval
    cases hs :
      stepFlatOp stkBase roBase (subrBase + BitVec.ofNat 32 off) sz ins.op hint rf stk ro with
    | none => rw [hs] at heval; cases heval
    | some r1 =>
      rcases r1 with ⟨rf₁, stk₁, Δ₁⟩
      rw [hs] at heval
      dsimp only at heval
      cases hr : evalFlatBlock subrBase stkBase roBase (off + sz) rf₁ stk₁ ro rest with
      | none => rw [hr] at heval; cases heval
      | some r2 =>
        rcases r2 with ⟨off₂, rf₂, stk₂, Δ₂⟩
        rw [hr] at heval
        dsimp only at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl, rfl⟩
        have hlen₁ := stepFlatOp_stk_length hs
        refine stepFlatOp_sound halSub hfitSub hchk.1.1 halStk hfitStk halRo hfitRo hchk.1.2
          hmem hs fun dm₁ hdm₁ => ?_
        have hadd : subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz =
            subrBase + BitVec.ofNat 32 (off + sz) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hadd]
        refine ih (hfitStk := hlen₁ ▸ hfitStk) hchk.2 hdm₁ hr fun dm' hdm' => ?_
        simpa [List.append_assoc] using hcont dm' hdm'

/-- Automatic symbolic execution of `n` straight-line instructions directly from `subr` starting
at `off`, driven by a pure hint oracle `hintAt (stepIdx : Nat) (op : Operation) : FlatHint`. -/
noncomputable def evalAutoBlock (subr : ByteArray) (subrBase stkBase roBase : BitVec 32)
    (hintAt : Nat → Operation → FlatHint) :
    Nat → Nat → Nat → RegFile 32 → List (BitVec 32) → List (BitVec 32) →
    Option (Nat × RegFile 32 × List (BitVec 32) × LeakTrace 32)
  | 0, _, off, rf, stk, _ => some (off, rf, stk, [])
  | n + 1, k, off, rf, stk, ro =>
    if off < subr.size then
      match fetchAtOff subr off with
      | none => none
      | some (sz, ins) =>
        match stepFlatOp stkBase roBase (subrBase + BitVec.ofNat 32 off) sz ins.op
            (hintAt k ins.op) rf stk ro with
        | none => none
        | some (rf₁, stk₁, Δ₁) =>
          match evalAutoBlock subr subrBase stkBase roBase hintAt n (k + 1) (off + sz)
              rf₁ stk₁ ro with
          | none => none
          | some (off', rf', stk', Δrest) => some (off', rf', stk', Δ₁ ++ Δrest)
    else none

/-- **Automatic Zero-AST-Boilerplate Multi-Step Block Soundness (`evalAutoBlock_sound`):**
decodes and steps `n` consecutive straight-line instructions directly from `subr` at arbitrary
aligned `subrBase` in ONE theorem call! -/
theorem evalAutoBlock_sound {subr : ByteArray} {subrBase stkBase roBase : BitVec 32}
    {hintAt : Nat → Operation → FlatHint} {n k off off' : Nat}
    {rf rf' : RegFile 32} {stk stk' ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr Δ : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (halStk : stkBase.toNat % 4 = 0) (hfitStk : stkBase.toNat + 4 * stk.length ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hmem : dm =⋆ Eq (words32Mem stkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (heval : evalAutoBlock subr subrBase stkBase roBase hintAt n k off rf stk ro =
      some (off', rf', stk', Δ))
    (hcont : ∀ dm',
      (dm' =⋆ Eq (words32Mem stkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs },
          pcOf32 (subrBase + BitVec.ofNat 32 off')⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  induction n generalizing k off rf stk dm tr Δ with
  | zero =>
    simp only [evalAutoBlock, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl, rfl⟩
    simpa using hcont dm hmem
  | succ m ih =>
    unfold evalAutoBlock at heval
    split at heval
    · rename_i hoff
      cases hf : fetchAtOff subr off with
      | none => rw [hf] at heval; cases heval
      | some p =>
        rcases p with ⟨sz, ins⟩
        rw [hf] at heval
        dsimp only at heval
        cases hs : stepFlatOp stkBase roBase (subrBase + BitVec.ofNat 32 off) sz ins.op
            (hintAt k ins.op) rf stk ro with
        | none => rw [hs] at heval; cases heval
        | some r1 =>
          rcases r1 with ⟨rf₁, stk₁, Δ₁⟩
          rw [hs] at heval
          dsimp only at heval
          cases hr : evalAutoBlock subr subrBase stkBase roBase hintAt m (k + 1) (off + sz)
              rf₁ stk₁ ro with
          | none => rw [hr] at heval; cases heval
          | some r2 =>
            rcases r2 with ⟨off₂, rf₂, stk₂, Δ₂⟩
            rw [hr] at heval
            dsimp only at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            have hlen₁ := stepFlatOp_stk_length hs
            refine stepFlatOp_sound halSub hfitSub hoff halStk hfitStk halRo hfitRo hf
              hmem hs fun dm₁ hdm₁ => ?_
            have hadd : subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz =
                subrBase + BitVec.ofNat 32 (off + sz) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [hadd]
            refine ih (hfitStk := hlen₁ ▸ hfitStk) hdm₁ hr fun dm' hdm' => ?_
            simpa [List.append_assoc] using hcont dm' hdm'
    · cases heval

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
