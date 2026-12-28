/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384DerSec1Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384StepKit
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Single-Instruction Byte/Word Load-Store & DER/SEC1 BitVec Helpers (`P384ByteStepKit`)

Lightweight reusable stepping lemmas for `LBU`, `LB`, `LW`, `SW` on arbitrary-length
`P384Region.byte` / `P384Region.word` slices, plus pure BitVec/List arithmetic facts shared across
`P384DerProof`, `P384Sec1Proof`, and `P384VerifyProof`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Single-Step `LBU` / `LB` / `LW` / `SW` Stepping Helpers -/

private theorem cr_get_set_same (cr : CryptoRegsV2) {r : Reg} (hr : r ≠ .x0) (v : RVal) :
    (cr.set r v).get r = v := by
  rw [CryptoRegsV2.get_set]
  simp [hr]

private theorem cr_get_set_ne (cr : CryptoRegsV2) {r r' : Reg} (h : r' ≠ r) (v : RVal) :
    (cr.set r v).get r' = cr.get r' := by
  rw [CryptoRegsV2.get_set]
  simp [Ne.symm h]

private theorem p384Step_load_reg {m : P384Mem} {rf0 rf1 : RegFile 32}
    {rd breg : Reg} {base v : BitVec 32}
    (hRd : rd ≠ .x0) (hBreg : breg ≠ .x0) (hBase : rf0.get breg = base)
    (hAg : p384RegsAgree m
      (((CryptoRegsV2.ofRegFile rf0).set breg (.ptr 0 base 0#32)).set rd (.val v)) rf1) :
    rf1.get rd = v ∧ ∀ r, r ≠ rd → rf1.get r = rf0.get r := by
  refine ⟨by
    have h := (hAg rd).1
    rwa [cr_get_set_same _ hRd] at h, fun r hr => ?_⟩
  have h := (hAg r).1
  rw [cr_get_set_ne _ hr] at h
  by_cases hb : r = breg
  · subst hb
    rw [cr_get_set_same _ hBreg] at h
    simpa [RVal.eval, hBase] using h
  · rw [cr_get_set_ne _ hb, p384Get_ofRegFile] at h
    exact h

theorem p384Step_lbu_byte {st0 : MachineState 32} {pc base : BitVec 32} {sz n : Nat}
    {rd breg : Reg} {imm : Int64} {bs : Nat → UInt8} {frame : Mem 32 → Prop}
    (hRd : rd ≠ .x0) (hBreg : breg ≠ .x0)
    (hDec : p384FetchDecode pc = some (sz, ⟨.LBU rd ⟨breg, .int64 imm⟩⟩))
    (hSafe : p384PcSafe pc)
    (hPc : st0.pc = p384Pc64 pc)
    (hBase : st0.data.regs.get breg = base)
    (hWrap : base.toNat + n ≤ 2 ^ 32)
    (hIdx : (imm.toBitVec.setWidth 32).toNat < n)
    (hMem : st0.data.dmem =⋆ (P384Region.byte base n bs).asSep ⋆ frame) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧
      st1.pc = p384Pc64 (pc + BitVec.ofNat 32 sz) ∧
      st1.data.regs.get rd =
        (bs (imm.toBitVec.setWidth 32).toNat).toBitVec.zeroExtend 32 ∧
      (∀ r, r ≠ rd → st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem =⋆ (P384Region.byte base n bs).asSep ⋆ frame := by
  let m0 : P384Mem := { P384Mem.empty with r0 := .byte base n bs }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set breg (.ptr 0 base 0#32)
  have hM0 : (⟨pc, cr0, m0⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      breg (.ptr 0 base 0#32) rfl (by
          rw [hBase]
          simp [RVal.eval]),
      p384Mem1_matches hWrap hMem⟩
  let v : BitVec 32 := (bs (imm.toBitVec.setWidth 32).toNat).toBitVec.zeroExtend 32
  have hGetB : cr0.get breg = .ptr 0 base 0#32 := cr_get_set_same _ hBreg _
  obtain ⟨st1, hS1, hM1⟩ := p384SymStep_sound hM0 (by
    rw [p384SymStep_at pc sz (.LBU rd ⟨breg, .int64 imm⟩) cr0 m0 hSafe hDec]
    simp only [p384SymOp, p384SymAlu, p384SymMem, hGetB, m0, P384Mem.get,
      BitVec.zero_add, show Nat.blt (imm.toBitVec.setWidth 32).toNat n = true from
        decide_eq_true hIdx, ↓reduceIte, v]
    : p384SymStep ⟨pc, cr0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, cr0.set rd (.val v), m0⟩)
  obtain ⟨h1, h2⟩ := p384Step_load_reg hRd hBreg hBase hM1.2.1
  exact ⟨st1, hS1, hM1.1, h1, h2, p384Mem1_unmatch hM1.2.2⟩

theorem p384Step_lb_byte {st0 : MachineState 32} {pc base : BitVec 32} {sz n : Nat}
    {rd breg : Reg} {imm : Int64} {bs : Nat → UInt8} {frame : Mem 32 → Prop}
    (hRd : rd ≠ .x0) (hBreg : breg ≠ .x0)
    (hDec : p384FetchDecode pc = some (sz, ⟨.LB rd ⟨breg, .int64 imm⟩⟩))
    (hSafe : p384PcSafe pc)
    (hPc : st0.pc = p384Pc64 pc)
    (hBase : st0.data.regs.get breg = base)
    (hWrap : base.toNat + n ≤ 2 ^ 32)
    (hIdx : (imm.toBitVec.setWidth 32).toNat < n)
    (hMem : st0.data.dmem =⋆ (P384Region.byte base n bs).asSep ⋆ frame) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧
      st1.pc = p384Pc64 (pc + BitVec.ofNat 32 sz) ∧
      st1.data.regs.get rd =
        (bs (imm.toBitVec.setWidth 32).toNat).toBitVec.signExtend 32 ∧
      (∀ r, r ≠ rd → st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem =⋆ (P384Region.byte base n bs).asSep ⋆ frame := by
  let m0 : P384Mem := { P384Mem.empty with r0 := .byte base n bs }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set breg (.ptr 0 base 0#32)
  have hM0 : (⟨pc, cr0, m0⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      breg (.ptr 0 base 0#32) rfl (by
          rw [hBase]
          simp [RVal.eval]),
      p384Mem1_matches hWrap hMem⟩
  let v : BitVec 32 := (bs (imm.toBitVec.setWidth 32).toNat).toBitVec.signExtend 32
  have hGetB : cr0.get breg = .ptr 0 base 0#32 := cr_get_set_same _ hBreg _
  obtain ⟨st1, hS1, hM1⟩ := p384SymStep_sound hM0 (by
    rw [p384SymStep_at pc sz (.LB rd ⟨breg, .int64 imm⟩) cr0 m0 hSafe hDec]
    simp only [p384SymOp, p384SymAlu, p384SymMem, hGetB, m0, P384Mem.get,
      BitVec.zero_add, show Nat.blt (imm.toBitVec.setWidth 32).toNat n = true from
        decide_eq_true hIdx, ↓reduceIte, v]
    : p384SymStep ⟨pc, cr0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, cr0.set rd (.val v), m0⟩)
  obtain ⟨h1, h2⟩ := p384Step_load_reg hRd hBreg hBase hM1.2.1
  exact ⟨st1, hS1, hM1.1, h1, h2, p384Mem1_unmatch hM1.2.2⟩

theorem p384Step_lw_word {st0 : MachineState 32} {pc base : BitVec 32} {sz n k : Nat}
    {rd breg : Reg} {imm : Int64} {ws : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hRd : rd ≠ .x0) (hBreg : breg ≠ .x0)
    (hDec : p384FetchDecode pc = some (sz, ⟨.LW rd ⟨breg, .int64 imm⟩⟩))
    (hSafe : p384PcSafe pc)
    (hPc : st0.pc = p384Pc64 pc)
    (hBase : st0.data.regs.get breg = base)
    (hAl : base.toNat % 4 = 0) (hWrap : base.toNat + 4 * n ≤ 2 ^ 32)
    (hOff : (imm.toBitVec.setWidth 32).toNat = 4 * k) (hk : k < n)
    (hMem : st0.data.dmem =⋆ (P384Region.word base n ws).asSep ⋆ frame) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧
      st1.pc = p384Pc64 (pc + BitVec.ofNat 32 sz) ∧
      st1.data.regs.get rd = ws k ∧
      (∀ r, r ≠ rd → st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem =⋆ (P384Region.word base n ws).asSep ⋆ frame := by
  let m0 : P384Mem := { P384Mem.empty with r0 := .word base n ws }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set breg (.ptr 0 base 0#32)
  have hM0 : (⟨pc, cr0, m0⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      breg (.ptr 0 base 0#32) rfl (by
          rw [hBase]
          simp [RVal.eval]),
      p384Mem1_matches ⟨hAl, hWrap⟩ hMem⟩
  have hGetB : cr0.get breg = .ptr 0 base 0#32 := cr_get_set_same _ hBreg _
  obtain ⟨st1, hS1, hM1⟩ := p384SymStep_sound hM0 (by
    rw [p384SymStep_at pc sz (.LW rd ⟨breg, .int64 imm⟩) cr0 m0 hSafe hDec]
    simp only [p384SymOp, p384SymAlu, p384SymMem, hGetB, m0, P384Mem.get,
      BitVec.zero_add, show ((imm.toBitVec.setWidth 32).toNat % 4 == 0) = true by
        rw [hOff, show 4 * k % 4 = 0 by omega]
        rfl,
      show ((imm.toBitVec.setWidth 32).toNat + 4).ble (4 * n) = true by
        rw [hOff]
        exact Nat.ble_eq.mpr (by omega),
      Bool.and_self, ↓reduceIte, show (imm.toBitVec.setWidth 32).toNat / 4 = k by
        rw [hOff]
        omega]
    : p384SymStep ⟨pc, cr0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, cr0.set rd (.val (ws k)), m0⟩)
  obtain ⟨h1, h2⟩ := p384Step_load_reg hRd hBreg hBase hM1.2.1
  exact ⟨st1, hS1, hM1.1, h1, h2, p384Mem1_unmatch hM1.2.2⟩

theorem p384Step_sw_word {st0 : MachineState 32} {pc base v : BitVec 32} {sz n k : Nat}
    {rs2 breg : Reg} {imm : Int64} {ws : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hBreg : breg ≠ .x0)
    (hDec : p384FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩))
    (hSafe : p384PcSafe pc)
    (hPc : st0.pc = p384Pc64 pc)
    (hBase : st0.data.regs.get breg = base)
    (hVal : st0.data.regs.get rs2 = v)
    (hAl : base.toNat % 4 = 0) (hWrap : base.toNat + 4 * n ≤ 2 ^ 32)
    (hOff : (imm.toBitVec.setWidth 32).toNat = 4 * k) (hk : k < n)
    (hMem : st0.data.dmem =⋆ (P384Region.word base n ws).asSep ⋆ frame) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧
      st1.pc = p384Pc64 (pc + BitVec.ofNat 32 sz) ∧
      (∀ r, st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem =⋆
        (P384Region.word base n (fun j => if j == k then v else ws j)).asSep ⋆ frame := by
  let m0 : P384Mem := { P384Mem.empty with r0 := .word base n ws }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set breg (.ptr 0 base 0#32)
  have hM0 : (⟨pc, cr0, m0⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      breg (.ptr 0 base 0#32) rfl (by
          rw [hBase]
          simp [RVal.eval]),
      p384Mem1_matches ⟨hAl, hWrap⟩ hMem⟩
  have hGetB : cr0.get breg = .ptr 0 base 0#32 := cr_get_set_same _ hBreg _
  have hRs2Eval : (cr0.get rs2).eval = v := by
    by_cases hb : rs2 = breg
    · subst hb
      rw [hGetB]
      simpa [RVal.eval, ← hBase] using hVal
    · rw [cr_get_set_ne _ hb, p384Get_ofRegFile]
      exact hVal
  let r' : P384Region := .word base n (fun j => if j == k then v else ws j)
  obtain ⟨st1, hS1, hM1⟩ := p384SymStep_sound hM0 (by
    rw [p384SymStep_at pc sz (.SW rs2 ⟨breg, .int64 imm⟩) cr0 m0 hSafe hDec]
    simp only [p384SymOp, p384SymAlu, p384SymMem, hGetB, m0, P384Mem.get, BitVec.zero_add,
      show ((imm.toBitVec.setWidth 32).toNat % 4 == 0) = true by
        rw [hOff, show 4 * k % 4 = 0 by omega]
        rfl,
      show ((imm.toBitVec.setWidth 32).toNat + 4).ble (4 * n) = true by
        rw [hOff]
        exact Nat.ble_eq.mpr (by omega),
      Bool.and_self, ↓reduceIte,
      show (imm.toBitVec.setWidth 32).toNat / 4 = k by
        rw [hOff]
        omega, hRs2Eval, r']
    : p384SymStep ⟨pc, cr0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, cr0, m0.set 0 r'⟩)
  refine ⟨st1, hS1, hM1.1, fun r => ?_, p384Mem1_unmatch hM1.2.2⟩
  have h := (hM1.2.1 r).1
  by_cases hb : r = breg
  · subst hb
    rw [hGetB] at h
    simpa [RVal.eval, hBase] using h
  · rw [cr_get_set_ne _ hb, p384Get_ofRegFile] at h
    exact h

/-! ## 2. Pure BitVec & Big-Endian Byte-Padding Helpers for DER & SEC1 -/

private theorem u8_forall_fin (P : UInt8 → Prop) (h : ∀ k : Fin 256, P (UInt8.ofNat k.val))
    (b : UInt8) : P b := by
  have hk := h ⟨b.toNat, b.toBitVec.isLt⟩
  rwa [show UInt8.ofNat b.toNat = b from
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp))] at hk

theorem u8_zeroExtend_toNat (b : UInt8) :
    (b.toBitVec.zeroExtend 32).toNat = b.toNat := by
  change (b.toBitVec.setWidth 32).toNat = b.toBitVec.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))]

theorem u8_and128_eq_zero_iff (b : UInt8) : (b &&& 0x80) = 0 ↔ b.toNat < 128 :=
  decide_eq_decide.mp (u8_forall_fin
    (fun x => decide ((x &&& 0x80) = 0) = decide (x.toNat < 128)) (by decide +kernel) b)

theorem u8_signExtend_slt_zero (b : UInt8) :
    (b.toBitVec.signExtend 32).slt 0#32 = decide ((b &&& 0x80) ≠ 0) :=
  u8_forall_fin (fun x => (x.toBitVec.signExtend 32).slt 0#32 = decide ((x &&& 0x80) ≠ 0))
    (by decide +kernel) b

theorem u8_signExtend_eq_zero (b : UInt8) :
    ((b.toBitVec.signExtend 32) == 0#32) = decide (b = 0) :=
  u8_forall_fin (fun x => ((x.toBitVec.signExtend 32) == 0#32) = decide (x = 0))
    (by decide +kernel) b

theorem u8_signExtend_eq_zeroExtend {b : UInt8} (h : (b &&& 0x80) = 0) :
    b.toBitVec.signExtend 32 = b.toBitVec.zeroExtend 32 :=
  u8_forall_fin (fun x => (x &&& 0x80) = 0 → x.toBitVec.signExtend 32 = x.toBitVec.zeroExtend 32)
    (by decide +kernel) b h

theorem u8_der_len_check (b : UInt8) :
    (((-50 : Int64).toBitVec.setWidth 32).ult
      (b.toBitVec.zeroExtend 32 + (-50 : Int64).toBitVec.setWidth 32)) =
      decide (1 ≤ b.toNat ∧ b.toNat ≤ 49) :=
  u8_forall_fin (fun x =>
    (((-50 : Int64).toBitVec.setWidth 32).ult
      (x.toBitVec.zeroExtend 32 + (-50 : Int64).toBitVec.setWidth 32)) =
      decide (1 ≤ x.toNat ∧ x.toNat ≤ 49)) (by decide +kernel) b

theorem beBytesVal_replicate_zero (k : Nat) (xs : List UInt8) :
    beBytesVal (List.replicate k 0 ++ xs) = beBytesVal xs := by
  unfold beBytesVal
  rw [List.foldl_append, show (List.replicate k (0 : UInt8)).foldl
    (fun acc b => acc * 256 + b.toNat) 0 = 0 by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]]

theorem list_range_map_add {α : Type} (k m : Nat) (f : Nat → α) :
    (List.range (k + m)).map f =
      (List.range k).map f ++ (List.range m).map (fun i => f (k + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem beBytesVal_pad48 {valLen : Nat} (hLe : valLen ≤ 48)
    {buf valBs : Nat → UInt8}
    (hZero : ∀ i, i < 48 - valLen → buf i = 0)
    (hVal : ∀ i, i < valLen → buf (48 - valLen + i) = valBs i) :
    beBytesVal ((List.range 48).map buf) = beBytesVal ((List.range valLen).map valBs) := by
  rw [show 48 = (48 - valLen) + valLen by omega, list_range_map_add,
    show (List.range (48 - valLen)).map buf = List.replicate (48 - valLen) 0 from
      List.ext_getElem (by simp) (fun i hi _ => by
        simp [hZero i (by simpa using hi)]),
    show (List.range valLen).map (fun i => buf (48 - valLen + i)) =
        (List.range valLen).map valBs from
      List.ext_getElem (by simp) (fun i hi _ => by
        simp [hVal i (by simpa using hi)]),
    beBytesVal_replicate_zero]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
