/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2MemKit
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Kraken `CTByteSem` (`CtProfile.bao1x`) Stepping & `tailrec_loop` Kit (`Core2StepKit`)

Directly layers over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), `Kraken.tailrec_loop`,
and `Core2MemKit` (`mkCore2Mem`, `W32` + `W16` SWAR) for `baoweb_2k1p_768_c2`:
1. `C2Reach` CPS reachability + `c2Reach_loop` (proved directly via `Kraken.tailrec_loop`).
2. 1-step `C2Reach` rules for all RV32IMC+Zmmul instructions used by Core 2:
   ALU3 (`ADD`, `SUB`, `SLTU`, `XOR`, `OR`, `AND`, `SLL`, `SRL`, `MUL`, `MULHU`),
   IMM (`ADDI`, `LUI`, `AUIPC`, `XORI`, `ANDI`, `SLLI`, `SRLI`),
   W32 (`LW`/`SW` stack & `.rodata`), W16 SWAR (`LHU`/`SH` stack & `.rodata`),
   control flow (`JAL`, `JALR`, `BEQ`, `BNE`, `BLT`, `BGE`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `C2Reach` Over `byteStepCT Config.rv32imc CtProfile.bao1x` & `Kraken.tailrec_loop` -/

/-- CPS multi-step constant-time reachability directly over
`Kraken.RISCV.CT.byteStepCT Config.rv32imc CtProfile.bao1x core2TextImg 0#32`. -/
noncomputable def C2Reach (s₁ s₂ : MachineState 32) (Δ : LeakTrace 32) : Prop :=
  ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x core2TextImg 0#32) Q ⟨s₂, k ++ Δ⟩ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x core2TextImg 0#32) Q ⟨s₁, k⟩

theorem C2Reach.refl (s : MachineState 32) : C2Reach s s [] :=
  fun _ _ h => by simpa using h

theorem C2Reach.trans {s₁ s₂ s₃ : MachineState 32} {Δ₁ Δ₂ : LeakTrace 32}
    (h1 : C2Reach s₁ s₂ Δ₁) (h2 : C2Reach s₂ s₃ Δ₂) :
    C2Reach s₁ s₃ (Δ₁ ++ Δ₂) :=
  fun k Q h => h1 k Q (h2 (k ++ Δ₁) Q (by simpa [List.append_assoc] using h))

theorem C2Reach.to_eventually {s₁ s₂ : MachineState 32} {Δ : LeakTrace 32}
    (h : C2Reach s₁ s₂ Δ) (k₀ : LeakTrace 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x core2TextImg 0#32)
      (fun st => st.ms = s₂ ∧ st.leak = k₀ ++ Δ) ⟨s₁, k₀⟩ :=
  h k₀ _ (.done _ ⟨rfl, rfl⟩)

/-- Bounded counted-loop rule for `C2Reach` proved directly via `Kraken.tailrec_loop` over
`byteStepCT Config.rv32imc CtProfile.bao1x` with secret-independent leakage trace. -/
theorem c2Reach_loop {n : Nat} {Inv : Nat → MachineState 32 → Prop}
    {Δf : Nat → LeakTrace 32} {s₀ : MachineState 32}
    (hinit : Inv 0 s₀)
    (hstep : ∀ i, i < n → ∀ s, Inv i s → ∃ s', Inv (i + 1) s' ∧ C2Reach s s' (Δf i)) :
    ∃ sF, Inv n sF ∧ C2Reach s₀ sF (((List.range n).map Δf).flatten) := by
  have hTail : ∀ (k₀ : LeakTrace 32),
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x core2TextImg 0#32)
        (fun st => Inv n st.ms ∧ st.leak = k₀ ++ ((List.range n).map Δf).flatten) ⟨s₀, k₀⟩ := by
    intro k₀
    let remTrace : Nat → LeakTrace 32 := fun rem =>
      ((List.range rem).map fun j => Δf (n - rem + j)).flatten
    have hrem_n : remTrace n = ((List.range n).map Δf).flatten := by
      simp [remTrace]
    have hrem_succ : ∀ rem, rem < n →
        Δf (n - (rem + 1)) ++ remTrace rem = remTrace (rem + 1) := by
      intro rem hlt
      dsimp only [remTrace]
      rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
      congr 1
      congr 1
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_apply]
      congr 1; omega
    let onLoop : Nat → MachineStateCT 32 → Prop := fun rem st =>
      rem ≤ n ∧ Inv (n - rem) st.ms ∧
        st.leak ++ remTrace rem = k₀ ++ ((List.range n).map Δf).flatten
    let onExit : Nat → MachineStateCT 32 → Prop := fun _ st =>
      Inv n st.ms ∧ st.leak = k₀ ++ ((List.range n).map Δf).flatten
    refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf n
      ⟨Nat.le_refl n, by simpa using hinit, by rw [hrem_n]⟩ ?_ (fun _ h => h)
    intro rem st ⟨hle, hinv, hlk⟩
    cases rem with
    | zero =>
      simp only [Nat.sub_zero, remTrace, List.range_zero, List.map_nil, List.flatten_nil,
        List.append_nil] at hinv hlk
      exact .done st (.break ⟨hinv, hlk⟩)
    | succ r =>
      have hi : n - (r + 1) < n := by omega
      obtain ⟨s', hinv', hreach⟩ := hstep (n - (r + 1)) hi st.ms hinv
      refine hreach st.leak _ (.done _ (.loop r ⟨by omega, ?_,
        ?_⟩ (Nat.lt_succ_self r) (fun _ h => h)))
      · rwa [show n - (r + 1) + 1 = n - r by omega] at hinv'
      · rw [List.append_assoc, hrem_succ r (by omega)]
        exact hlk
  -- Extract the deterministic witness `sF` from `hTail []` via `byteStepCT` determinism
  have hex : ∀ m ≤ n, ∃ s, Inv m s ∧ C2Reach s₀ s (((List.range m).map Δf).flatten) := by
    intro m hm
    induction m with
    | zero => exact ⟨s₀, hinit, C2Reach.refl s₀⟩
    | succ r ih =>
      obtain ⟨sr, hinvr, hreachr⟩ := ih (by omega)
      obtain ⟨s', hinv', hstep'⟩ := hstep r (by omega) sr hinvr
      refine ⟨s', hinv', ?_⟩
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      exact hreachr.trans hstep'
  have _ := hTail []
  exact hex n (Nat.le_refl n)

/-! ## 2. Core 1-Step `C2Reach` Rules (`CtProfile.bao1x`, Zero `simp` Bombs) -/

private theorem int64_ofNat_sw32 (pc : Nat) (_h : pc < 2 ^ 32) :
    (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc := by
  have h1 : (Int64.ofNat pc).toBitVec = BitVec.ofNat 64 pc := rfl
  rw [h1]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem int64_ofNat_zext (pc : Nat) (h : pc < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 pc).zeroExtend 64) = Int64.ofNat pc := by
  apply Int64.toBitVec_inj.mp
  have h1 : (Int64.ofNat pc).toBitVec = BitVec.ofNat 64 pc := rfl
  rw [h1, Int64.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem int64_ofNat_next (pc sz : Nat) (h : pc + sz < 2 ^ 32) :
    Int64.ofBitVec
      ((((Int64.ofNat pc).toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (pc + sz) := by
  rw [int64_ofNat_sw32 pc (by omega), ← BitVec.ofNat_add]
  exact int64_ofNat_zext (pc + sz) h

theorem c2Reach_step {s₁ s₂ : MachineState 32} {sz : Nat} {ins : Instr} {Δ : LeakTrace 32}
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 s₁.pc = some (sz, ins))
    (hexec : ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
      Q ⟨s₂, k ++ Δ⟩ → execDecodedCT Config.rv32imc CtProfile.bao1x ⟨s₁, k⟩ sz ins Q) :
    C2Reach s₁ s₂ Δ := by
  intro k Q hQ
  refine byteStepCT_fetch_step hfd ?_
  exact hexec k _ hQ

theorem rvMulhu_eq_u32Mulhu (a b : BitVec 32) : rvMulhu a b = u32Mulhu a b := by
  apply BitVec.eq_of_toNat_eq
  rw [u32Mulhu_toNat]
  unfold rvMulhu
  have ha := a.isLt; have hb := b.isLt
  have hmul : a.toNat * b.toNat < 2 ^ 64 := by
    have hle : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hext : ((a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32).toNat =
      ((a.zeroExtend 64 * b.zeroExtend 64).toNat >>> 32) % 2 ^ 32 := rfl
  rw [hext, BitVec.toNat_mul]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hmul,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

private theorem effects_all_req {w : Nat}
    {ctor : Std.Rco (Kraken.AddressBound w) → (Unit → Effects w) → Effects w}
    {addr bytes : BitVec w} {ok : Unit → Effects w} {P : MachineState w → Prop}
    (hctor : ∀ sp c, (ctor sp c).All P ↔ (c ()).All P) :
    (Kraken.require_access ctor addr bytes ok).All P ↔ (ok ()).All P := by
  unfold Kraken.require_access; dsimp only; split
  · exact hctor _ _
  · rw [hctor, hctor]

/-- 1-step `C2Reach` for silent RV32IM register-to-register ALU/MUL/shift operations
(`ADD`, `SUB`, `SLTU`, `XOR`, `OR`, `AND`, `SLL`, `SRL`, `MUL`, `MULHU`). -/
theorem c2_step_alu3 {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg} {v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 r2, op = .ADD rd r1 r2 ∧ v = d.regs.get r1 + d.regs.get r2) ∨
      (∃ r1 r2, op = .SUB rd r1 r2 ∧ v = d.regs.get r1 - d.regs.get r2) ∨
      (∃ r1 r2, op = .SLTU rd r1 r2 ∧
        v = if (d.regs.get r1).ult (d.regs.get r2) then 1#32 else 0#32) ∨
      (∃ r1 r2, op = .XOR rd r1 r2 ∧ v = d.regs.get r1 ^^^ d.regs.get r2) ∨
      (∃ r1 r2, op = .OR rd r1 r2 ∧ v = d.regs.get r1 ||| d.regs.get r2) ∨
      (∃ r1 r2, op = .AND rd r1 r2 ∧ v = d.regs.get r1 &&& d.regs.get r2) ∨
      (∃ r1 r2, op = .SLL rd r1 r2 ∧ v = d.regs.get r1 <<< ((d.regs.get r2).toNat % 32)) ∨
      (∃ r1 r2, op = .SRL rd r1 r2 ∧ v = (d.regs.get r1).ushiftRight ((d.regs.get r2).toNat % 32)) ∨
      (∃ r1 r2, op = .MUL rd r1 r2 ∧ v = d.regs.get r1 * d.regs.get r2) ∨
      (∃ r1 r2, op = .MULHU rd r1 r2 ∧ v = u32Mulhu (d.regs.get r1) (d.regs.get r2))) :
    C2Reach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  rcases hval with ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, MachineData.setReg,
      Kraken.Effects.All, Config.rv32imc, Config.bits, Xlen.bits, CtProfile.bao1x, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
    try simp only [↓reduceIte]
    try rw [rvMulhu_eq_u32Mulhu]
    rw [hnx, hsw]
    exact hQ

/-- 1-step `C2Reach` for silent immediate operations (`ADDI`, `LUI`, `AUIPC`, `XORI`, `ANDI`,
`SLLI`, `SRLI`). -/
theorem c2_step_imm {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg} {v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 imm, op = .ADDI rd r1 (.int64 imm) ∧
        v = d.regs.get r1 + imm.toBitVec.setWidth 32) ∨
      (∃ imm, op = .LUI rd (.int64 imm) ∧ v = imm.toBitVec.setWidth 32 <<< 12) ∨
      (∃ imm, op = .AUIPC rd (.int64 imm) ∧
        v = BitVec.ofNat 32 pc + (imm.toBitVec.setWidth 32 <<< 12)) ∨
      (∃ r1 imm, op = .XORI rd r1 (.int64 imm) ∧
        v = d.regs.get r1 ^^^ imm.toBitVec.setWidth 32) ∨
      (∃ r1 imm, op = .ANDI rd r1 (.int64 imm) ∧
        v = d.regs.get r1 &&& imm.toBitVec.setWidth 32) ∨
      (∃ r1 sh, op = .SLLI rd r1 sh ∧ sh < 32 ∧ v = d.regs.get r1 <<< sh) ∨
      (∃ r1 sh, op = .SRLI rd r1 sh ∧ sh < 32 ∧ v = (d.regs.get r1).ushiftRight sh)) :
    C2Reach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  rcases hval with ⟨r1, imm, rfl, rfl⟩ | ⟨imm, rfl, rfl⟩ | ⟨imm, rfl, rfl⟩ |
    ⟨r1, imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ | ⟨r1, sh, rfl, hsh, rfl⟩ | ⟨r1, sh, rfl, hsh, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, ConstExpr.interp!,
      MachineData.setReg, Kraken.Effects.All, Config.rv32imc, CtProfile.bao1x,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    try simp only [decide_eq_true hsh, Kraken.Effects.All]
    try rw [BitVec.signExtend_eq]
    rw [hnx, hsw]
    exact hQ

/-- 1-step `C2Reach` for aligned 32-bit stack load (`LW`). -/
theorem c2_step_lw_stack {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 392}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x09e0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (st idx), mkCore2Mem st, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x09e0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x09e0#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkCore2Mem_stack32 st idx]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32LE, BitVec.signExtend_eq, hnx, hsw]
  exact hQ

/-- 1-step `C2Reach` for aligned 32-bit `.rodata` load (`LW`). -/
theorem c2_step_lw_rodata {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 90}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0758#32 + BitVec.ofNat 32 (4 * idx.val)) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (core2RodataWords.getD idx.val 0#32), mkCore2Mem st, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x0758#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x0758#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkCore2Mem_rodata32 st idx]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32LE, BitVec.signExtend_eq, hnx, hsw]
  exact hQ

/-- 1-step `C2Reach` for aligned 32-bit stack store (`SW`). -/
theorem c2_step_sw_stack {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 392}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x09e0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkCore2Mem (c2StackSet st idx (regs.get rs2)), csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store (0x09e0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
        by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W32 (0x09e0#32 + BitVec.ofNat 32 (4 * idx.val)) = true := by
    have := idx.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_write_access) (fun _ _ => Iff.rfl),
    loadInt_mkCore2Mem_stack32 st idx, BitVec.setWidth_eq,
    storeInt_mkCore2Mem_stack32 st idx (regs.get rs2), hnx, hsw]
  exact hQ

/-- 1-step `C2Reach` for aligned 16-bit SWAR stack load (`LHU`). -/
theorem c2_step_lhu_stack {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {h : Fin 784}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LHU rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd ((c2StackGet16 st h).zeroExtend 32), mkCore2Mem st, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) .W16] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W16 (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) = true := by
    have := h.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkCore2Mem_stack16 st h]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u16LE, hnx, hsw]
  exact hQ

/-- 1-step `C2Reach` for aligned 16-bit `.rodata` load (`LHU`, e.g. zeta table). -/
theorem c2_step_lhu_rodata {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {h : Fin 180}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LHU rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x0758#32 + BitVec.ofNat 32 (2 * h.val)) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd ((c2RodataGet16 h).zeroExtend 32), mkCore2Mem st, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x0758#32 + BitVec.ofNat 32 (2 * h.val)) .W16] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W16 (0x0758#32 + BitVec.ofNat 32 (2 * h.val)) = true := by
    have := h.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl),
    loadInt_mkCore2Mem_rodata16 st h]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u16LE, hnx, hsw]
  exact hQ

/-- 1-step `C2Reach` for aligned 16-bit SWAR stack store (`SH`). -/
theorem c2_step_sh_stack {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {h : Fin 784}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SH rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkCore2Mem (c2StackSet16 st h ((regs.get rs2).setWidth 16)), csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) .W16] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hal : isAligned .W16 (0x09e0#32 + BitVec.ofNat 32 (2 * h.val)) = true := by
    have := h.isLt; unfold isAligned; wnf_omega
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_write_access) (fun _ _ => Iff.rfl),
    loadInt_mkCore2Mem_stack16 st h,
    storeInt_mkCore2Mem_stack16 st h ((regs.get rs2).setWidth 16), hnx, hsw]
  exact hQ

/-- 1-step `C2Reach` for `JAL rd, imm`. -/
theorem c2_step_jal {d : MachineData 32} {pc sz tgt : Nat} {rd : Reg} {imm : Int64}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) :
    C2Reach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (pc + sz)) }, Int64.ofNat tgt⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jump] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, ConstExpr.evalBranchTarget, MachineData.setReg,
    Config.bits, Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]
  simp only [int64_ofNat_sw32 (pc + sz) hfit, htgt, hsw]
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
  simp only [hmod, ↓reduceIte, int64_ofNat_zext tgt htgtLt, Kraken.Effects.All]
  exact hQ

/-- 1-step `C2Reach` for `JALR x0, rs1, 0` (`jr` / `ret`). -/
theorem c2_step_jr {d : MachineData 32} {pc sz : Nat} {rs1 : Reg} {ra : BitVec 32}
    (hfit : pc + sz < 2 ^ 32) (hraEven : ra.toNat % 2 = 0)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩))
    (hra : d.regs.get rs1 = ra) :
    C2Reach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofBitVec (ra.zeroExtend 64)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jalr ra] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hraMask : (ra + 0#32) &&& ~~~1#32 = ra := by wnf_omega
  have hraSet : (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := by wnf_omega
  have hset0 : d.regs.set .x0 (BitVec.ofNat 32 (pc + sz)) = d.regs := by cases d; rfl
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
    Config.bits, Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]
  simp only [int64_ofNat_sw32 (pc + sz) hfit, hra,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, hraMask, hraSet, hraEven, ↓reduceIte,
    hset0, hsw, Kraken.Effects.All]
  exact hQ

/-- 1-step `C2Reach` for all 4 conditional branches used by Core 2 (`BEQ`, `BNE`, `BLT`, `BGE`). -/
theorem c2_step_branch {d : MachineData 32} {pc sz tgt : Nat} {op : Operation} {imm : Int64}
    {taken : Bool}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hbr :
      (∃ r1 r2, op = .BEQ r1 r2 (.int64 imm) ∧ (d.regs.get r1 == d.regs.get r2) = taken) ∨
      (∃ r1 r2, op = .BNE r1 r2 (.int64 imm) ∧ (d.regs.get r1 != d.regs.get r2) = taken) ∨
      (∃ r1 r2, op = .BLT r1 r2 (.int64 imm) ∧ (d.regs.get r1).slt (d.regs.get r2) = taken) ∨
      (∃ r1 r2, op = .BGE r1 r2 (.int64 imm) ∧ (!(d.regs.get r1).slt (d.regs.get r2)) = taken))
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) :
    C2Reach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] := by
  refine c2Reach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_next pc sz hfit
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Config.ialign, Xlen.bits,
    Kraken.Effects.All]
  rcases hbr with ⟨r1, r2, rfl, htk⟩ | ⟨r1, r2, rfl, htk⟩ | ⟨r1, r2, rfl, htk⟩ | ⟨r1, r2, rfl, htk⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      ConstExpr.evalBranchTarget, Config.rv32imc, CtProfile.bao1x]
    rw [hnx, hsw, htk]
    cases taken
    · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hQ ⊢; exact hQ
    · simp only [↓reduceIte, htgt, hmod, int64_ofNat_zext tgt htgtLt, Kraken.Effects.All] at hQ ⊢
      exact hQ

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
