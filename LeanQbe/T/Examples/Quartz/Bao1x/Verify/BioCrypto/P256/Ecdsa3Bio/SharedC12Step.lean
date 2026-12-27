/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.SharedC12Base
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 1 / Core 2 `CtReach` & `CoreIoExec` Stepping Rules (`SharedC12Step`)

`CtReach` (`CtProfile.bao1x`), `Kraken.tailrec_loop`, pure 1-step & straight-line ALU list rules,
fast halfword-stream `fetchDecode`, and `BioIsa.stepCore` → `SeqCore.CoreIoExec` BIO FIFO/event
stepping lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 4. `CtReach` (`CtProfile.bao1x`), `tailrec_loop`, Pure 1-Step Rules & `CoreIoExec` Lift -/

/-- CPS constant-time reachability judgment directly over `byteStepCT Config.rv32imc
CtProfile.bao1x img baseAddr` (shifts arbitrary initial leakage trace `k₀`). -/
def CtReach (img : ByteArray) (baseAddr : BitVec 32)
    (ms₀ ms₁ : MachineState 32) (L : LeakTrace 32) : Prop :=
  ∀ k₀ : LeakTrace 32,
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st => st.ms = ms₁ ∧ st.leak = k₀ ++ L) ⟨ms₀, k₀⟩

theorem CtReach.refl {img : ByteArray} {baseAddr : BitVec 32} (ms : MachineState 32) :
    CtReach img baseAddr ms ms [] :=
  fun k₀ => .done _ ⟨rfl, by simp⟩

theorem CtReach.trans {img : ByteArray} {baseAddr : BitVec 32}
    {ms₀ ms₁ ms₂ : MachineState 32} {L₁ L₂ : LeakTrace 32}
    (h₁ : CtReach img baseAddr ms₀ ms₁ L₁) (h₂ : CtReach img baseAddr ms₁ ms₂ L₂) :
    CtReach img baseAddr ms₀ ms₂ (L₁ ++ L₂) :=
  fun k₀ =>
    eventually_trans _ _ _ _ (h₁ k₀) fun st ⟨hms, hlk⟩ => by
      rcases st with ⟨ms, lk⟩
      dsimp only at hms hlk
      subst hms hlk
      simpa [List.append_assoc] using h₂ (k₀ ++ L₁)

/-- Relocate a `CtReach` proof from standalone `subr` into any enclosing `img` via
`ByteCtStep.eventually_byteStepCT_subimage`. -/
theorem CtReach.of_subimage {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ms₀ ms₁ : MachineState 32} {L : LeakTrace 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (h : CtReach subr subrBase ms₀ ms₁ L) :
    CtReach img baseAddr ms₀ ms₁ L :=
  fun k₀ => eventually_byteStepCT_subimage hsub (h k₀)

/-- Counted `Kraken.tailrec_loop` combinator for `CtReach` (`n` iterations of a loop body
updating `(ms, leak)` deterministically). -/
theorem CtReach.loop_nat {img : ByteArray} {baseAddr : BitVec 32}
    (inv : Nat → MachineState 32 → Prop)
    (bodyLeak : Nat → LeakTrace 32)
    (exitMs : MachineState 32 → Prop)
    {n : Nat} {ms₀ : MachineState 32}
    (hInit : inv n ms₀)
    (hStep : ∀ k ms, inv (k + 1) ms →
      ∃ ms', CtReach img baseAddr ms ms' (bodyLeak k) ∧ inv k ms')
    (hDone : ∀ ms, inv 0 ms → exitMs ms) :
    ∃ ms₁ L,
      CtReach img baseAddr ms₀ ms₁ L ∧
      exitMs ms₁ ∧
      L = (List.range n).reverse.flatMap bodyLeak := by
  induction n generalizing ms₀ with
  | zero => exact ⟨ms₀, [], CtReach.refl ms₀, hDone ms₀ hInit, rfl⟩
  | succ k ih =>
    obtain ⟨ms₁, h1, hinv1⟩ := hStep k ms₀ hInit
    obtain ⟨ms₂, Lrest, h2, hex, hL⟩ := ih hinv1
    refine ⟨ms₂, bodyLeak k ++ Lrest, fun k₀ => ?_, hex, ?_⟩
    · exact tailrec_loop
        (Ghost := Nat)
        (onLoop := fun g st =>
          (g = 1 ∧ st = ⟨ms₀, k₀⟩) ∨ (g = 0 ∧ st = ⟨ms₁, k₀ ++ bodyLeak k⟩))
        (onExit := fun _ st => st.ms = ms₂ ∧ st.leak = k₀ ++ (bodyLeak k ++ Lrest))
        (lt := (· < ·)) Nat.lt_wfRel.wf 1 (Or.inl ⟨rfl, rfl⟩)
        (fun g st hg => by
          rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact eventually_trans _ _ _ _ (h1 k₀) fun s ⟨hms, hlk⟩ => by
              rcases s with ⟨m, l⟩
              dsimp only at hms hlk
              subst hms hlk
              exact .done _ (.loop 0 (Or.inr ⟨rfl, rfl⟩) Nat.zero_lt_one fun _ h => h)
          · exact eventually_trans _ _ _ _ (h2 (k₀ ++ bodyLeak k)) fun s ⟨hms, hlk⟩ => by
              rcases s with ⟨m, l⟩
              dsimp only at hms hlk
              subst hms hlk
              exact .done _ (.break ⟨rfl, by rw [List.append_assoc]⟩))
        (fun _ h => h)
    · rw [hL, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons]

/-- Lift a `CtReach` proof on `subr` (`BioImagePureRv32eScratch`) directly into `SeqCore.CoreIoExec`
on enclosing `img` via `ByteCtStep.coreIoExec_of_eventually_subimage`. -/
theorem coreIoExec_of_ctReach_subimage
    {cid : CoreId} {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ ks₁ : MachineState 32} {L : LeakTrace 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hpure : BioImagePureRv32eScratch subr subrBase)
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hct : CtReach subr subrBase ks₀ ks₁ L) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks₁ ∧
      (∀ a : BitVec 32, a ∈ ks₁.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st => st.ms.pc = ks₁.pc ∧ (st.ms = ks₁) ∧ st.leak = [] ++ L) ⟨ks₀, []⟩ :=
    eventually_trans _ _ _ _ (hct []) fun st ⟨hms, hlk⟩ =>
      .done st ⟨hms ▸ rfl, hms, hlk⟩
  obtain ⟨core', shared', ks', hExec, hrel', _, hEq, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_subimage (P := (· = ks₁)) (k₀ := []) (L := L)
      hsub hpure hrel₀ hlocal₀ hev
  subst hEq
  exact ⟨core', shared', hExec, hrel', hdom', hoff'⟩

/-- Generic 1-step `CtReach` rule for any `fetchDecode` instruction whose `execDecodedCT`
discharges cleanly to `(ms₁, L)`. -/
theorem CtReach.step_fetch {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {ins : Instr}
    {ms₁ : MachineState 32} {L : LeakTrace 32}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc = some (sz, ins))
    (hcont : ∀ k₀, execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, pc⟩, k₀⟩ sz ins
      (fun st => st.ms = ms₁ ∧ st.leak = k₀ ++ L)) :
    CtReach img baseAddr ⟨d, pc⟩ ms₁ L :=
  fun k₀ =>
    byteStepCT_fetch_step hfd
      (Kraken.RISCV.CT.effects_all_mono (fun _ h => .done _ h) _ (hcont k₀))

/-- Pure ALU register-update evaluator directly over `Kraken.RISCV.Operation` (no Mini-ISA). -/
noncomputable def evalAluOp (op : Operation) (regs : RegFile 32) : Option (RegFile 32) :=
  match op with
  | .LUI rd (.int64 imm) => some (regs.set rd ((imm.toBitVec.setWidth 32) <<< 12))
  | .ADDI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 + imm.toBitVec.setWidth 32))
  | .SLTIU rd rs1 (.int64 imm) =>
    some (regs.set rd (if (regs.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32))
  | .XORI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 ^^^ imm.toBitVec.setWidth 32))
  | .ORI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 ||| imm.toBitVec.setWidth 32))
  | .ANDI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 &&& imm.toBitVec.setWidth 32))
  | .SLLI rd rs1 sh => if sh < 32 then some (regs.set rd (regs.get rs1 <<< sh)) else none
  | .SRLI rd rs1 sh => if sh < 32 then some (regs.set rd ((regs.get rs1).ushiftRight sh)) else none
  | .SRAI rd rs1 sh => if sh < 32 then some (regs.set rd ((regs.get rs1).sshiftRight sh)) else none
  | .ADD rd rs1 rs2 => some (regs.set rd (regs.get rs1 + regs.get rs2))
  | .SUB rd rs1 rs2 => some (regs.set rd (regs.get rs1 - regs.get rs2))
  | .SLL rd rs1 rs2 => some (regs.set rd (regs.get rs1 <<< ((regs.get rs2).toNat % 32)))
  | .SLTU rd rs1 rs2 =>
    some (regs.set rd (if (regs.get rs1).ult (regs.get rs2) then 1#32 else 0#32))
  | .XOR rd rs1 rs2 => some (regs.set rd (regs.get rs1 ^^^ regs.get rs2))
  | .SRL rd rs1 rs2 =>
    some (regs.set rd ((regs.get rs1).ushiftRight ((regs.get rs2).toNat % 32)))
  | .SRA rd rs1 rs2 =>
    some (regs.set rd ((regs.get rs1).sshiftRight ((regs.get rs2).toNat % 32)))
  | .OR rd rs1 rs2 => some (regs.set rd (regs.get rs1 ||| regs.get rs2))
  | .AND rd rs1 rs2 => some (regs.set rd (regs.get rs1 &&& regs.get rs2))
  | .MUL rd rs1 rs2 => some (regs.set rd (regs.get rs1 * regs.get rs2))
  | .MULH rd rs1 rs2 => some (regs.set rd (rvMulh (regs.get rs1) (regs.get rs2)))
  | .MULHSU rd rs1 rs2 => some (regs.set rd (rvMulhsu (regs.get rs1) (regs.get rs2)))
  | .MULHU rd rs1 rs2 => some (regs.set rd (rvMulhu (regs.get rs1) (regs.get rs2)))
  | _ => none

private theorem bv32_setWidth_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 64).setWidth 32 = v := by wnf_omega

private theorem bv32_signExtend_self (v : BitVec 32) :
    v.signExtend 32 = v := by wnf_omega

/-- Unified 1-step `CtReach` rule for ANY pure RV32IM ALU instruction (`evalAluOp`). -/
theorem CtReach.step_alu {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {op : Operation} {regs' : RegFile 32}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc = some (sz, ⟨op⟩))
    (heval : evalAluOp op d.regs = some regs') :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    CtReach img baseAddr ⟨d, pc⟩ ⟨{ d with regs := regs' }, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz] := by
  refine CtReach.step_fetch hfd fun k₀ => ?_
  cases op with
  | LUI rd imm | ADDI rd _ imm | SLTIU rd _ imm | XORI rd _ imm | ORI rd _ imm | ANDI rd _ imm =>
    cases imm with
    | int64 v =>
      simp only [evalAluOp, Option.some.injEq] at heval
      subst heval
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        Operation.leakEvents, Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
        Config.rv32imc, Config.bits, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
      try rw [bv32_signExtend_self]
      exact ⟨rfl, rfl⟩
    | _ => simp [evalAluOp] at heval
  | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
    simp only [evalAluOp] at heval
    by_cases hsh : sh < 32
    · simp only [hsh, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        Operation.leakEvents, Operation.ctClass, MachineData.setReg, Config.rv32imc,
        Config.bits, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
      simp only [hsh, decide_true, Kraken.Effects.All]
      exact ⟨trivial, trivial⟩
    · simp only [hsh, ↓reduceIte] at heval
      cases heval
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLTU rd rs1 rs2 | XOR rd rs1 rs2
  | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2 =>
    simp only [evalAluOp, Option.some.injEq] at heval
    subst heval
    dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      Operation.leakEvents, Operation.ctClass, MachineData.setReg, Config.rv32imc,
      Config.bits, Config.hasM, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
    exact ⟨rfl, rfl⟩
  | _ => simp [evalAluOp] at heval

/-- Unified 1-step `CtReach` rule for `LW` from a separation-memory word array `ws` at `a`. -/
theorem CtReach.step_lw_words {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    {ws : List (BitVec 32)} {a : BitVec 32} {i : Nat} {R : Mem 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc =
      some (sz, ⟨.LW rd { base := rs1, offset := .int64 imm }⟩))
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At a) ⋆ R)
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (ha : a.toNat % 4 = 0)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = a + BitVec.ofNat 32 (4 * i)) :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    CtReach img baseAddr ⟨d, pc⟩
      ⟨{ d with regs := d.regs.set rd (ws[i]'hi) }, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .load (a + BitVec.ofNat 32 (4 * i)) .W32] := by
  refine CtReach.step_fetch hfd fun k₀ => ?_
  have hmem' : d.dmem =⋆ Eq ((UInt32.ofBitVec (ws[i]'hi)).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      ((Eq ((words32ToBytes (ws.take i)).At a) ⋆
        Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1))))) ⋆ R) := by
    rw [words32_At_split hi hfit] at hmem
    ecancel
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, MachineData.setReg, CtProfile.bao1x,
    Kraken.Effects.All]
  rw [haddr, load_all_u32_sep hmem' (isAligned_W32_add_mul4 ha i)]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  rw [bv32_signExtend_self]
  exact ⟨rfl, rfl⟩

/-- Unified 1-step `CtReach` rule for `SW` updating word `i` of a separation-memory array `ws`. -/
theorem CtReach.step_sw_words {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {rs2 rs1 : Reg} {imm : Int64}
    {ws : List (BitVec 32)} {a : BitVec 32} {i : Nat} {R : Mem 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc =
      some (sz, ⟨.SW rs2 { base := rs1, offset := .int64 imm }⟩))
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At a) ⋆ R)
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (ha : a.toNat % 4 = 0)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = a + BitVec.ofNat 32 (4 * i)) :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    let v := d.regs.get rs2
    ∃ dm',
      (dm' =⋆ Eq ((words32ToBytes (ws.set i v)).At a) ⋆ R) ∧
      CtReach img baseAddr ⟨d, pc⟩ ⟨{ d with dmem := dm' }, nextPc⟩
        [.fetch (pc.toBitVec.setWidth 32) sz, .store (a + BitVec.ofNat 32 (4 * i)) .W32] := by
  have hmem' : d.dmem =⋆ Eq ((UInt32.ofBitVec (ws[i]'hi)).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      ((Eq ((words32ToBytes (ws.take i)).At a) ⋆
        Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1))))) ⋆ R) := by
    rw [words32_At_split hi hfit] at hmem
    ecancel
  refine ⟨Mem.storeInt d.dmem (a + BitVec.ofNat 32 (4 * i)) 4 (d.regs.get rs2).toInt, ?_,
    CtReach.step_fetch hfd fun k₀ => ?_⟩
  · have hst := storeInt_sep_u32 hmem' (d.regs.get rs2)
    have hst' : Mem.storeInt d.dmem (a + BitVec.ofNat 32 (4 * i)) 4 (d.regs.get rs2).toInt =⋆
        (Eq ((UInt32.ofBitVec (d.regs.get rs2)).At (a + BitVec.ofNat 32 (4 * i))) ⋆
         (Eq ((words32ToBytes (ws.take i)).At a) ⋆
          Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1)))))) ⋆ R := by
      ecancel
    rwa [words32_At_set hi hfit] at hst'
  · dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      Operation.leakEvents, Operation.ctClass, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
      Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, CtProfile.bao1x, Kraken.Effects.All]
    rw [haddr, store_sep32 d (a + BitVec.ofNat 32 (4 * i)) .W32 _ _ _ _ hmem'
      (UInt32.toBytes_length _) (isAligned_W32_add_mul4 ha i),
      Kraken.Effects.All_require_write_access]
    dsimp only [Kraken.Effects.All, MemWidth.bytes]
    rw [BitVec.setWidth_eq]
    exact ⟨rfl, rfl⟩

/-- 1-step `CtReach` rule for `JAL` (`j` / `jal` / `c.j` / `c.jal`). -/
theorem CtReach.step_jal {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {rd : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc32 : BitVec 32 := (pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz
    let tgt : Int64 := Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
    CtReach img baseAddr ⟨d, pc⟩ ⟨{ d with regs := d.regs.set rd nextPc32 }, tgt⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .jump] := by
  refine CtReach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    MachineData.setReg, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [hal, ↓reduceIte, Int64.toBitVec_ofBitVec, bv32_setWidth_zeroExtend,
    Kraken.Effects.All]
  exact ⟨trivial, trivial⟩

/-- 1-step `CtReach` rule for `JALR` (`ret` / `jr` / `jalr`). -/
theorem CtReach.step_jalr {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc = some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩)) :
    let nextPc32 : BitVec 32 := (pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz
    let tgt32 : BitVec 32 := (d.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32
    CtReach img baseAddr ⟨d, pc⟩
      ⟨{ d with regs := d.regs.set rd nextPc32 }, Int64.ofBitVec (tgt32.zeroExtend 64)⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .jalr tgt32] := by
  refine CtReach.step_fetch hfd fun k₀ => ?_
  have hal : ((d.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by
    wnf_omega
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
    Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
  simp only [Int64.toBitVec_ofBitVec, bv32_setWidth_zeroExtend, hal, ↓reduceIte,
    Kraken.Effects.All]
  exact ⟨trivial, trivial⟩

/-- 1-step `CtReach` rule for `BNE` (`bnez` / `bne`). -/
theorem CtReach.step_bne {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc img baseAddr pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let taken : Bool := d.regs.get rs1 != d.regs.get rs2
    let nextPc : Int64 :=
      if taken then Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    CtReach img baseAddr ⟨d, pc⟩ ⟨d, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .branch taken] := by
  refine CtReach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  cases h : (d.regs.get rs1 != d.regs.get rs2)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩
  · simp only [↓reduceIte, hal, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩

/-! ## 5. Fast Halfword-Stream `fetchDecode`, `aluList` Chaining & Extended `CoreIoExec` IO Rules -/

private theorem int64_ofNat_toUInt64_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (Int64.ofNat n).toUInt64.toNat = n := by
  change ((BitVec.ofNat 64 n).toNat) = n
  simp only [BitVec.toNat_ofNat]
  omega

/-- Fast O(1) `fetchDecode` from `wordsToByteArray ws` at even offset `2 * k`. -/
theorem fetchDecode_of_words_16 {ws : List (BitVec 32)} {baseAddr : BitVec 32} {k : Nat}
    {ins : Instr}
    (hfit : baseAddr.toNat + 4 * ws.length ≤ 2 ^ 32)
    (hal : baseAddr.toNat % 2 = 0)
    (hk : k < 2 * ws.length)
    (hlo : let hw := (wordsToHalfwords ws)[k]'((wordsToHalfwords_length ws).symm ▸ hk)
      (hw.extractLsb' 0 2 == 3#2) = false ∧ decode16 .RV32 hw = some ins) :
    fetchDecode Config.rv32imc (wordsToByteArray ws) baseAddr
      (Int64.ofNat (baseAddr.toNat + 2 * k)) = some (2, ins) := by
  have hpcNat : (Int64.ofNat (baseAddr.toNat + 2 * k)).toUInt64.toNat = baseAddr.toNat + 2 * k :=
    int64_ofNat_toUInt64_toNat (by omega)
  have hin : pcInImage baseAddr (wordsToByteArray ws).size
      (Int64.ofNat (baseAddr.toNat + 2 * k)) :=
    ⟨(wordsToByteArray_size ws).symm ▸ hfit,
     by
       rw [hpcNat]
       omega,
     by
       rw [wordsToByteArray_size, hpcNat]
       omega⟩
  dsimp only at hlo
  unfold fetchDecode
  rw [ite_eq_left hin, hpcNat]
  simp only [Config.rv32imc, Config.ialign, show (baseAddr.toNat + 2 * k) % 2 = 0 by omega,
    show baseAddr.toNat + 2 * k - baseAddr.toNat = 2 * k by omega,
    wordsToByteArray_size, show 2 * k + 2 ≤ 4 * ws.length by omega,
    readU16LE_wordsToByteArray ws k hk, hlo.1, Bool.false_eq_true, ↓reduceIte, hlo.2]

theorem fetchDecode_of_words_32 {ws : List (BitVec 32)} {baseAddr : BitVec 32} {k : Nat}
    {ins : Instr}
    (hfit : baseAddr.toNat + 4 * ws.length ≤ 2 ^ 32)
    (hal : baseAddr.toNat % 2 = 0)
    (hk : k + 1 < 2 * ws.length)
    (h32 : let lo :=
        (wordsToHalfwords ws)[k]'((wordsToHalfwords_length ws).symm ▸ Nat.lt_of_succ_lt hk)
      let hi := (wordsToHalfwords ws)[k + 1]'((wordsToHalfwords_length ws).symm ▸ hk)
      (lo.extractLsb' 0 2 == 3#2) = true ∧ decode32 .RV32 (hi ++ lo) = some ins) :
    fetchDecode Config.rv32imc (wordsToByteArray ws) baseAddr
      (Int64.ofNat (baseAddr.toNat + 2 * k)) = some (4, ins) := by
  have hpcNat : (Int64.ofNat (baseAddr.toNat + 2 * k)).toUInt64.toNat = baseAddr.toNat + 2 * k :=
    int64_ofNat_toUInt64_toNat (by omega)
  have hin : pcInImage baseAddr (wordsToByteArray ws).size
      (Int64.ofNat (baseAddr.toNat + 2 * k)) :=
    ⟨(wordsToByteArray_size ws).symm ▸ hfit,
     by
       rw [hpcNat]
       omega,
     by
       rw [wordsToByteArray_size, hpcNat]
       omega⟩
  dsimp only at h32
  unfold fetchDecode
  rw [ite_eq_left hin, hpcNat]
  simp only [Config.rv32imc, Config.ialign, Config.hasExt32,
    show (baseAddr.toNat + 2 * k) % 2 = 0 by omega,
    show baseAddr.toNat + 2 * k - baseAddr.toNat = 2 * k by omega,
    wordsToByteArray_size, show 2 * k + 2 ≤ 4 * ws.length by omega,
    show 2 * k + 4 ≤ 4 * ws.length by omega,
    readU16LE_wordsToByteArray ws k (by omega), readU32LE_wordsToByteArray ws k hk,
    h32.1, ↓reduceIte, h32.2]
  rfl

/-- Evaluate a straight-line list of `(sz, op)` pure ALU instructions on `RegFile 32`. -/
noncomputable def evalAluList : List (Nat × Operation) → RegFile 32 → Option (RegFile 32)
  | [], regs => some regs
  | (_, op) :: rest, regs =>
    match evalAluOp op regs with
    | some regs' => evalAluList rest regs'
    | none => none

/-- Exact fetch leakage trace emitted by a straight-line `(sz, op)` list starting at `pc`. -/
noncomputable def aluListLeak (pc : Int64) : List (Nat × Operation) → LeakTrace 32
  | [] => []
  | (sz, _) :: rest =>
    let nextPc :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    .fetch (pc.toBitVec.setWidth 32) sz :: aluListLeak nextPc rest

/-- Final PC after stepping through `(sz, op)` list starting at `pc`. -/
noncomputable def aluListEndPc (pc : Int64) : List (Nat × Operation) → Int64
  | [] => pc
  | (sz, _) :: rest =>
    let nextPc :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    aluListEndPc nextPc rest

/-- Chain `CtReach.step_alu` across a straight-line ALU block in one theorem call. -/
theorem CtReach.step_aluList {img : ByteArray} {baseAddr : BitVec 32}
    {d : MachineData 32} {pc : Int64} {ops : List (Nat × Operation)} {regs' : RegFile 32}
    (hfd : checkStraightLineBlock Config.rv32imc img baseAddr pc
      (ops.map fun p => (p.1, ⟨p.2⟩)) = true)
    (heval : evalAluList ops d.regs = some regs') :
    CtReach img baseAddr ⟨d, pc⟩ ⟨{ d with regs := regs' }, aluListEndPc pc ops⟩
      (aluListLeak pc ops) := by
  induction ops generalizing d pc with
  | nil =>
    simp only [evalAluList, Option.some.injEq] at heval
    subst heval
    exact CtReach.refl ⟨d, pc⟩
  | cons hd rest ih =>
    rcases hd with ⟨sz, op⟩
    simp only [List.map_cons, checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq] at hfd
    simp only [evalAluList] at heval
    cases h1 : evalAluOp op d.regs with
    | none =>
      rw [h1] at heval
      cases heval
    | some r1 =>
      rw [h1] at heval
      exact (CtReach.step_alu hfd.1 h1).trans (ih hfd.2 heval)

/-- Generic 1-step `CoreIoExec` constructor directly from `BioIsa.Clean.stepCoreCleanOp`
for ANY well-formed non-quantum, non-GPIO BIO instruction. -/
theorem coreIoExec_of_clean_step {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {d : DecodedBioInstr} {clk : BitVec 30} {ops : List BioIoOp}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hclean : ∀ env : BioCoreEnv,
      stepCoreCleanOp cid c₀ sh₀ env d.instr.op d.size = (c₁, sh₁, .stepped))
    (hnoGpio : BioCoreGpioIrrel cid c₀ sh₀)
    (hcomm : SharedCommStateEq sh₁ (applyBioIoOps sh₀ ops))
    (hgpio : sh₁.gpio = sh₀.gpio)
    (hoth : ∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh₀.imems.get other) :
    CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc] := by
  have hstep : ∀ env : BioCoreEnv, stepCore cid c₀ sh₀ env = (c₁, sh₁, .stepped) := fun env => by
    rw [stepCore_eq_clean_of_wellFormed cid c₀ sh₀ env hnt hnp hdec hwf, hclean env]
  exact CoreIoExec.single (by
      rw [hstep]
      exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c₀ sh₀ clk
      (by
        rw [hstep]
        intro h
        cases h)
      (by
        rw [hstep]
        intro h
        cases h))
    hnoGpio hcomm hgpio hoth

/-- Read a core-scratch register (`x0..x15`, `x26`, `x27`) from `BioCoreState`. -/
noncomputable def readCoreScratchReg (c : BioCoreState) (r : Reg) : BitVec 32 :=
  match r with
  | .x26 => c.gpioMask
  | .x27 => c.eventMask
  | _ => c.regs.get r

/-- Clean `stepCoreCleanOp` rule for `c.mv rd, rs` (`rs ∈ x0..x15 ∪ {x26, x27}`). -/
theorem stepCoreCleanOp_cmv_deviceWrite (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd rs : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock sh env rd = none)
    (hrs : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (c1, sh1) := applyDeviceWrite c sh rd (readCoreScratchReg c rs)
    stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) sz =
      ({ c1 with pc := nextPc }, sh1, .stepped) := by
  have ham : archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    cases rs <;> first | exact absurd hrs (by decide) | rfl
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 rs) = none := by
    unfold checkArchReadBlock
    rw [ham]
    have hev : archEventRd (.ADD rd .x0 rs) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      cases rs <;> first | exact absurd hrs (by decide) | rfl
    rw [hev]
    rfl
  have hrd : opArchRd (.ADD rd .x0 rs) = some rd := by
    unfold opArchRd bioDestReg
    dsimp only
    cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
  have hval : (archEvalRegs cid c sh env (.ADD rd .x0 rs)).get rs = readCoreScratchReg c rs := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    cases rs with
    | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16),
        ite_eq_right (Nat.not_le.mpr (by decide))]
      exact BioRegs.toRegFile_get_lt16 _ (by decide)
    | x26 =>
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16),
        ite_eq_left (by decide : Reg.toNat .x26 ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    | x27 =>
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16),
        ite_eq_left (by decide : Reg.toNat .x27 ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    | _ => exact absurd hrs (by decide)
  have hx0 : (archEvalRegs cid c sh env (.ADD rd .x0 rs)).get .x0 = 0#32 := rfl
  have hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh env (.ADD rd .x0 rs))
      (c.pc &&& ~~~1#32) (.ADD rd .x0 rs) sz (some rd) =
      some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
        some (readCoreScratchReg c rs), sh) := by
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map, isFenceOp,
      Config.rv32imc, Config.bits, Xlen.bits]
    rw [hx0, hval, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      show (Int64.ofBitVec ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&&
        ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 by wnf_omega]
    rfl
  have hpop : popMaskedFifos sh 0#4 = sh := rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, ham, hpop, hrd, hdp]
  dsimp only
  rw [hnb]

/-- 1-step `CoreIoExec`: compressed `c.mv x28, rs` (`evSet`). -/
theorem coreIoExec_cmv_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x28 .x0 rs) (hrs : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (readCoreScratchReg c rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] :=
  coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env =>
      hop ▸ stepCoreCleanOp_cmv_deviceWrite cid c sh env .x28 rs d.size (by decide) rfl hrs)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf, hop,
        stepCoreCleanOp_cmv_deviceWrite cid c sh env .x28 rs d.size (by decide) rfl hrs,
        stepCoreCleanOp_cmv_deviceWrite cid c { sh with gpio := g } env .x28 rs d.size
          (by decide) rfl hrs])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step `CoreIoExec`: compressed `c.mv x29, rs` (`evClr`). -/
theorem coreIoExec_cmv_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x29 .x0 rs) (hrs : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (readCoreScratchReg c rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits &&& ~~~m24 } [.evClr m24] [c.pc] :=
  coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env =>
      hop ▸ stepCoreCleanOp_cmv_deviceWrite cid c sh env .x29 rs d.size (by decide) rfl hrs)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf, hop,
        stepCoreCleanOp_cmv_deviceWrite cid c sh env .x29 rs d.size (by decide) rfl hrs,
        stepCoreCleanOp_cmv_deviceWrite cid c { sh with gpio := g } env .x29 rs d.size
          (by decide) rfl hrs])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step `CoreIoExec`: compressed `c.mv x27, rs` (`setEvMask`). -/
theorem coreIoExec_cmv_setEvMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x27 .x0 rs) (hrs : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := readCoreScratchReg c rs }
      sh [] [c.pc] :=
  coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env =>
      hop ▸ stepCoreCleanOp_cmv_deviceWrite cid c sh env .x27 rs d.size (by decide) rfl hrs)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf, hop,
        stepCoreCleanOp_cmv_deviceWrite cid c sh env .x27 rs d.size (by decide) rfl hrs,
        stepCoreCleanOp_cmv_deviceWrite cid c { sh with gpio := g } env .x27 rs d.size
          (by decide) rfl hrs])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step `CoreIoExec`: compressed `c.mv x(16+fid), rs` (`fifoPush`, incl. `x26`/`x27`). -/
theorem coreIoExec_cmv_pushFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : isRv32eScratchReg rs = true) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := readCoreScratchReg c rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hnb : ∀ (s : BioSharedState) (env : BioCoreEnv),
      s.fifos = sh.fifos → checkWriteBlock s env (fifoReg fid) = none := by
    intro s env hfe
    rcases fid with ⟨n, hn⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      simp only [fifoReg, checkWriteBlock, hfe, hw] <;> rfl
  have hdw : ∀ (s : BioSharedState) (v : BitVec 32),
      applyDeviceWrite c s (fifoReg fid) v =
        (c, { s with fifos := s.fifos.set fid ((s.fifos.get fid).push v) }) := by
    intro s v
    rcases fid with ⟨n, hn⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hne0 : fifoReg fid ≠ .x0 := by
    rcases fid with ⟨n, hn⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      intro h <;> cases h
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => by
      have hst := stepCoreCleanOp_cmv_deviceWrite cid c sh env (fifoReg fid) rs d.size hne0
        (hnb sh env rfl) hrs
      dsimp only at hst
      rw [hdw] at hst
      exact hop ▸ hst)
    (fun env g => by
      have hst1 := stepCoreCleanOp_cmv_deviceWrite cid c sh env (fifoReg fid) rs d.size hne0
        (hnb sh env rfl) hrs
      have hst2 := stepCoreCleanOp_cmv_deviceWrite cid c { sh with gpio := g } env (fifoReg fid)
        rs d.size hne0 (hnb { sh with gpio := g } env rfl) hrs
      dsimp only at hst1 hst2 ⊢
      rw [hdw] at hst1 hst2
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hst1, hst2])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step `CoreIoExec`: compressed `c.mv rd, x30` (`evWait`, `rd ∈ x1..x15`) when ready. -/
theorem coreIoExec_cmv_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      s.aggregatedEvents = sh.aggregatedEvents →
      stepCoreCleanOp cid c s env (.ADD rd .x0 .x30) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd s.aggregatedEvents }, s, .stepped) := by
    intro s env hagg
    have hrb : checkArchReadBlock c s (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo s 0#4 = none from rfl,
        show archEventRd (.ADD rd .x0 .x30) = true from rfl, hagg]
      dsimp only
      rcases hready with h0 | hnz
      · rw [h0]
        rfl
      · rw [beq_false_of_ne hnz, Bool.and_false]
        rfl
    have hrd : opArchRd (.ADD rd .x0 .x30) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hval : (archEvalRegs cid c s env (.ADD rd .x0 .x30)).get .x30 = s.aggregatedEvents := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16),
        ite_eq_left (by decide : Reg.toNat .x30 ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.ADD rd .x0 .x30))
        (c.pc &&& ~~~1#32) (.ADD rd .x0 .x30) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some s.aggregatedEvents, s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map, isFenceOp,
        Config.rv32imc, Config.bits, Xlen.bits]
      rw [show (archEvalRegs cid c s env (.ADD rd .x0 .x30)).get .x0 = 0#32 from rfl,
        hval, BitVec.zero_add, RegFile.get_set_same _ hrd0,
        show (Int64.ofBitVec ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&&
          ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
          ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 by wnf_omega]
      rfl
    have hcw : checkWriteBlock s env rd = none := by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hdw : applyDeviceWrite c s rd s.aggregatedEvents =
        ({ c with regs := c.regs.set rd s.aggregatedEvents }, s) := by
      cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
    dsimp only
    rw [hcw]
    dsimp only
    rw [hdw]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ hClean sh env rfl)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env rfl, hClean { sh with gpio := g } env rfl]
      rfl)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Blocking lemma for compressed `c.mv rd, x30` (`ADD rd x0 x30`) when event not yet set. -/
theorem stepCore_cmv_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show archEventRd (.ADD rd .x0 .x30) = true from rfl,
      bne_iff_ne.mpr hm, beq_iff_eq.mpr he]
    rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb]

/-- Write a core-scratch register (`x0..x15`, `x26`, `x27`) in `BioCoreState`. -/
noncomputable def writeCoreScratchReg (c : BioCoreState) (r : Reg) (v : BitVec 32) : BioCoreState :=
  match r with
  | .x26 => { c with gpioMask := v }
  | .x27 => { c with eventMask := v }
  | _ => { c with regs := c.regs.set r v }

/-- 1-step `CoreIoExec`: `add rd, rs1, x(16+fid)` (covers both `c.mv rd, FIFO` with `rs1 = x0`
AND `fe_mul`'s `add a4, a3, FIFO`, with `rd ∈ x1..x15 ∪ {x26, x27}`). -/
theorem coreIoExec_add_popFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd rs1 : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd rs1 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hrs1Sc : isRv32eScratchReg rs1 = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let c' := { writeCoreScratchReg c rd (readCoreScratchReg c rs1 + v) with pc := nextPc }
    CoreIoExec cid c sh [clk] c'
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv), s.fifos = sh.fifos →
      stepCoreCleanOp cid c s env (.ADD rd rs1 (fifoReg fid)) d.size =
        ({ writeCoreScratchReg c rd (readCoreScratchReg c rs1 + v) with
            pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }, .stepped) := by
    intro s env hfe
    have hms1 : fifoMaskOfReg rs1 = 0#4 := by
      cases rs1 <;> first | exact absurd hrs1Sc (by decide) | rfl
    have hne30_1 : (some rs1 == some .x30) = false := by
      cases rs1 <;> first | exact absurd hrs1Sc (by decide) | rfl
    have hne30_2 : (some (fifoReg fid) == some .x30) = false := by
      rcases fid with ⟨n, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> rfl
    have hneF : rs1 ≠ fifoReg fid := by
      intro h
      subst h
      rcases fid with ⟨n, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        simp only [fifoReg] at hrs1Sc <;> exact absurd hrs1Sc (by decide)
    have hrb : checkArchReadBlock c s (.ADD rd rs1 (fifoReg fid)) = none := by
      have hev : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
        unfold archEventRd
        dsimp only [opSrcRegs]
        rw [hne30_1, hne30_2]
        rfl
      have hfe0 : firstEmptyFifo s (archFifoRdMask (.ADD rd rs1 (fifoReg fid))) = none := by
        unfold archFifoRdMask
        dsimp only [opSrcRegs]
        rw [hms1]
        rcases fid with ⟨n, hn⟩
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
          simp only [fifoReg, fifoMaskOfReg, firstEmptyFifo, hfe, BioFifo.readable, hent] <;> rfl
      unfold checkArchReadBlock
      rw [hfe0, hev]
      rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADD rd rs1 (fifoReg fid))) =
        { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hms1]
      rcases fid with ⟨n, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        simp only [fifoReg, fifoMaskOfReg, popMaskedFifos] <;> rfl
    have hgeF : (fifoReg fid).toNat ≥ 16 := by
      rcases fid with ⟨n, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        simp only [fifoReg] <;> decide
    have hne0F : fifoReg fid ≠ .x0 := by
      rcases fid with ⟨n, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        intro h <;> cases h
    have hgetF : (archEvalRegs cid c s env (.ADD rd rs1 (fifoReg fid))).get (fifoReg fid) = v := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left hgeF, RegFile.get_set_same _ hne0F]
      rcases fid with ⟨n, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        simp only [fifoReg, readBioReg, hfe] <;>
        cases hf : sh.fifos.get _ with
        | mk es lr =>
          simp only [hf] at hent
          simp [BioFifo.peek, hent]
    have hget1 : (archEvalRegs cid c s env (.ADD rd rs1 (fifoReg fid))).get rs1 =
        readCoreScratchReg c rs1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left hgeF, RegFile.get_set_of_ne _ hneF.symm]
      cases rs1 with
      | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
        rw [ite_eq_right (Nat.not_le.mpr (by decide))]
        exact BioRegs.toRegFile_get_lt16 _ (by decide)
      | x26 =>
        rw [ite_eq_left (by decide : Reg.toNat .x26 ≥ 16), RegFile.get_set_same _ (by decide)]
        rfl
      | x27 =>
        rw [ite_eq_left (by decide : Reg.toNat .x27 ≥ 16), RegFile.get_set_same _ (by decide)]
        rfl
      | _ => exact absurd hrs1Sc (by decide)
    have hrd : opArchRd (.ADD rd rs1 (fifoReg fid)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hdp : execBioDatapathOp cid { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }
        (archEvalRegs cid c s env (.ADD rd rs1 (fifoReg fid)))
        (c.pc &&& ~~~1#32) (.ADD rd rs1 (fifoReg fid)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some (readCoreScratchReg c rs1 + v),
          { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map, isFenceOp,
        Config.rv32imc, Config.bits, Xlen.bits]
      rw [hget1, hgetF, RegFile.get_set_same _ hrd0,
        show (Int64.ofBitVec ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&&
          ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
          ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 by wnf_omega]
      rfl
    have hcw : checkWriteBlock { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } env rd =
        none := by
      cases rd <;> first | exact absurd hrdSc (by decide) | rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hpop, hrd, hdp]
    dsimp only
    rw [hcw]
    dsimp only
    cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrdSc (by decide) | rfl
  exact coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ hClean sh env rfl)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env rfl, hClean { sh with gpio := g } env rfl])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
