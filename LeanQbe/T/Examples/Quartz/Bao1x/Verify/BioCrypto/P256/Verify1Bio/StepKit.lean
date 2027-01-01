/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.Common
import LeanQbe.T.OpsLemmas

/-!
# Fast Reflective Stepping & Stack-Frame Kit (`Verify1Bio.StepKit`)

Compact, zero-`simp`-bomb stepping lemmas over `Eventually verifyStep` (`Common.lean`):
1. `checkOp` + single-step rules for `LW`, `LHU`, `SW` (`WordsAt`), `JAL`, `JALR`, `BEQ`, `BNE`,
   `BGE`, `BGEU`, `LA` (`AUIPC + ADDI`).
2. `stepAluOp` + reflective N-step `verifyStep_aluN` for arbitrary straight-line pure-ALU runs
   (`ADD`, `ADDI`, `SUB`, `SLTU`, `SLTIU`, `SLT`, `MUL`, `MULHU`, `ANDI`, `XORI`, `OR`, `XOR`,
   `SRLI`, `SLLI`, `SRL`, `LUI`, `AUIPC`) with zero manual `Instr` literals.
3. Stack-frame slicing/rejoining (`wordsAt_slice_sep`, `wordsAt_rejoin_sep`) and 32-bit
   carry/borrow/multiply lemmas (`u32_sub_borrow_full_spec`, `u32_mul_mulhu_spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Pure PC Arithmetic & `checkOp` -/

/-- Decidable check that `pc` is an in-image pure RV32IMC instruction decoding to `(sz, ⟨op⟩)`. -/
def checkOp (pc sz : Nat) (op : Operation) : Bool :=
  decide (pc % 2 = 0 ∧ pc + 4 ≤ 2970) &&
  chunkedPure verify1Chunks (pc / 2) &&
  decide (chunkedFetch verify1Chunks (pc / 2) = some (sz, ⟨op⟩))

private theorem nextPc_ofNat {pc sz : Nat} (h : pc + sz < 2 ^ 32) :
    Int64.ofBitVec ((((Int64.ofNat pc).toBitVec.setWidth 32) +
      BitVec.ofNat 32 sz).zeroExtend 64) = Int64.ofNat (pc + sz) := by
  have hbv : (((Int64.ofNat pc).toBitVec.setWidth 32) +
      BitVec.ofNat 32 sz).zeroExtend 64 = (Int64.ofNat (pc + sz)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change (((BitVec.ofNat 64 pc).setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64).toNat =
      (BitVec.ofNat 64 (pc + sz)).toNat
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hbv]
  rfl

private theorem checkOp_extract {pc sz : Nat} {op : Operation}
    (h : checkOp pc sz op = true) :
    pc % 2 = 0 ∧ pc + 4 ≤ 2970 ∧
    chunkedPure verify1Chunks (pc / 2) = true ∧
    chunkedFetch verify1Chunks (pc / 2) = some (sz, ⟨op⟩) ∧
    (sz = 2 ∨ sz = 4) := by
  unfold checkOp at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨heven, hbound⟩, hpure⟩, hfd⟩
  have hsz24 : sz = 2 ∨ sz = 4 := by
    unfold chunkedFetch at hfd
    dsimp only at hfd
    split at hfd
    · cases hd : decode32 .RV32 _ with
      | none => rw [hd] at hfd; cases hfd
      | some _ =>
        rw [hd] at hfd
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfd
        exact Or.inr hfd.1.symm
    · cases hd : decode16 .RV32 _ with
      | none => rw [hd] at hfd; cases hfd
      | some _ =>
        rw [hd] at hfd
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfd
        exact Or.inl hfd.1.symm
  exact ⟨heven, hbound, hpure, hfd, hsz24⟩

private theorem execDecoded_pc_next {d : MachineData 32} {pc sz : Nat} {op : Operation}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz op = true)
    (hcont : (@Operation.interp ⟨fun _ => none⟩ Config.rv32imc op
      (Int64.ofNat pc ... Int64.ofNat (pc + sz)) d
      (fun d' => .done ⟨d', Int64.ofNat (pc + sz)⟩)
      (fun tgt d' =>
        let tgtWord : BitVec 32 := tgt.toBitVec.setWidth 32
        if tgtWord.toNat % 2 = 0 then
          .done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
        else .gp_unaligned tgtWord 2)).All (Eventually verifyStep post)) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  obtain ⟨heven, hbound, hpure, hfd, hsz24⟩ := checkOp_extract hchk
  have hlt : pc + sz < 2 ^ 32 := by rcases hsz24 with rfl | rfl <;> omega
  have hnp := nextPc_ofNat hlt
  refine verifyStep_fetch heven hbound hpure hfd ?_
  unfold execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign]
  rw [hnp]
  exact hcont

/-! ## 2. Reflective Pure-ALU Stepper (`stepAluOp`, `verifyStep_alu`, `verifyStep_aluN`) -/

/-- Pure register-only evaluator for all 17 RV32IM ALU operations used in `p256_verify_1core`. -/
def stepAluOp (pc : Nat) (rf : RegFile 32) : Operation → Option (RegFile 32)
  | .LUI rd (.int64 imm) =>
    some (rf.set rd (((imm.toBitVec.setWidth 32) <<< 12).signExtend 32))
  | .AUIPC rd (.int64 imm) =>
    let pcW : BitVec 32 := BitVec.ofNat 32 pc
    some (rf.set rd (pcW + (((imm.toBitVec.setWidth 32) <<< 12).signExtend 32)))
  | .ADDI rd rs1 (.int64 imm) =>
    some (rf.set rd (rf.get rs1 + imm.toBitVec.setWidth 32))
  | .SLTIU rd rs1 (.int64 imm) =>
    some (rf.set rd (if (rf.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32))
  | .XORI rd rs1 (.int64 imm) =>
    some (rf.set rd (rf.get rs1 ^^^ imm.toBitVec.setWidth 32))
  | .ANDI rd rs1 (.int64 imm) =>
    some (rf.set rd (rf.get rs1 &&& imm.toBitVec.setWidth 32))
  | .SLLI rd rs1 shamt =>
    if shamt < 32 then some (rf.set rd (rf.get rs1 <<< shamt)) else none
  | .SRLI rd rs1 shamt =>
    if shamt < 32 then some (rf.set rd ((rf.get rs1).ushiftRight shamt)) else none
  | .ADD rd rs1 rs2 => some (rf.set rd (rf.get rs1 + rf.get rs2))
  | .SUB rd rs1 rs2 => some (rf.set rd (rf.get rs1 - rf.get rs2))
  | .SLT rd rs1 rs2 =>
    some (rf.set rd (if (rf.get rs1).slt (rf.get rs2) then 1#32 else 0#32))
  | .SLTU rd rs1 rs2 =>
    some (rf.set rd (if (rf.get rs1).ult (rf.get rs2) then 1#32 else 0#32))
  | .XOR rd rs1 rs2 => some (rf.set rd (rf.get rs1 ^^^ rf.get rs2))
  | .SRL rd rs1 rs2 =>
    some (rf.set rd ((rf.get rs1).ushiftRight ((rf.get rs2).toNat % 32)))
  | .OR rd rs1 rs2 => some (rf.set rd (rf.get rs1 ||| rf.get rs2))
  | .MUL rd rs1 rs2 => some (rf.set rd (rf.get rs1 * rf.get rs2))
  | .MULHU rd rs1 rs2 => some (rf.set rd (rvMulhu (rf.get rs1) (rf.get rs2)))
  | _ => none

/-- Decidable check that `op` is handled by `stepAluOp` (independent of register values). -/
def isPureAluOp : Operation → Bool
  | .LUI _ (.int64 _) | .AUIPC _ (.int64 _) | .ADDI _ _ (.int64 _)
  | .SLTIU _ _ (.int64 _) | .XORI _ _ (.int64 _) | .ANDI _ _ (.int64 _)
  | .ADD _ _ _ | .SUB _ _ _ | .SLT _ _ _ | .SLTU _ _ _ | .XOR _ _ _
  | .SRL _ _ _ | .OR _ _ _ | .MUL _ _ _ | .MULHU _ _ _ => true
  | .SLLI _ _ shamt | .SRLI _ _ shamt => decide (shamt < 32)
  | _ => false

/-- Total register-only update for ops passing `isPureAluOp`. -/
def execAluOp (pc : Nat) (rf : RegFile 32) (op : Operation) : RegFile 32 :=
  (stepAluOp pc rf op).getD rf

private theorem stepAluOp_of_isPure {pc : Nat} {rf : RegFile 32} {op : Operation}
    (h : isPureAluOp op = true) :
    stepAluOp pc rf op = some (execAluOp pc rf op) := by
  cases op with
  | LUI rd imm | AUIPC rd imm =>
    cases imm <;> simp_all [isPureAluOp, stepAluOp, execAluOp]
  | ADDI rd rs1 imm | SLTIU rd rs1 imm | XORI rd rs1 imm | ANDI rd rs1 imm =>
    cases imm <;> simp_all [isPureAluOp, stepAluOp, execAluOp]
  | SLLI rd rs1 shamt | SRLI rd rs1 shamt =>
    simp only [isPureAluOp, decide_eq_true_eq] at h
    simp [stepAluOp, execAluOp, h]
  | ADD _ _ _ | SUB _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | OR _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    rfl
  | _ => cases h

private theorem verifyStep_alu_of_step {d : MachineData 32} {pc sz : Nat} {op : Operation}
    {rf' : RegFile 32} {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz op = true)
    (hstep : stepAluOp pc d.regs op = some rf')
    (hcont : Eventually verifyStep post ⟨{ d with regs := rf' }, Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  have hpcW : (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 pc).setWidth 32).toNat = (BitVec.ofNat 32 pc).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt := (checkOp_extract hchk).2.1
    omega
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 v =>
      simp only [stepAluOp, Option.some.injEq] at hstep
      subst hstep
      exact hcont
    | _ => cases hstep
  | AUIPC rd imm =>
    cases imm with
    | int64 v =>
      simp only [stepAluOp, Option.some.injEq] at hstep
      subst hstep
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg,
        Config.rv32imc, Config.bits, Kraken.Effects.All]
      rw [hpcW]
      exact hcont
    | _ => cases hstep
  | ADDI rd rs1 imm | SLTIU rd rs1 imm | XORI rd rs1 imm | ANDI rd rs1 imm =>
    cases imm with
    | int64 v =>
      simp only [stepAluOp, Option.some.injEq] at hstep
      subst hstep
      exact hcont
    | _ => cases hstep
  | SLLI rd rs1 shamt =>
    simp only [stepAluOp] at hstep
    split at hstep
    · rename_i hlt
      simp only [Option.some.injEq] at hstep
      subst hstep
      dsimp only [Operation.interp, Config.rv32imc, Config.bits]
      rw [decide_eq_true hlt]
      exact hcont
    · cases hstep
  | SRLI rd rs1 shamt =>
    simp only [stepAluOp] at hstep
    split at hstep
    · rename_i hlt
      simp only [Option.some.injEq] at hstep
      subst hstep
      dsimp only [Operation.interp, Config.rv32imc, Config.bits]
      rw [decide_eq_true hlt]
      exact hcont
    · cases hstep
  | ADD _ _ _ | SUB _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | OR _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    simp only [stepAluOp, Option.some.injEq] at hstep
    subst hstep
    exact hcont
  | _ => cases hstep

/-- Single-step pure ALU rule for `Eventually verifyStep`. -/
theorem verifyStep_alu {d : MachineData 32} {pc sz : Nat} {op : Operation}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz op = true)
    (hpure : isPureAluOp op = true)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := execAluOp pc d.regs op }, Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ :=
  verifyStep_alu_of_step hchk (stepAluOp_of_isPure hpure) hcont

/-- Check that `n` consecutive instructions starting at `pc` are pure ALU ops, returning
`some (endPc, [(pc₀, op₀), ...])`. -/
def extractAluRun (pc : Nat) : Nat → Option (Nat × List (Nat × Operation))
  | 0 => some (pc, [])
  | n + 1 =>
    if pc % 2 = 0 ∧ pc + 4 ≤ 2970 ∧ chunkedPure verify1Chunks (pc / 2) = true then
      match chunkedFetch verify1Chunks (pc / 2) with
      | some (sz, ⟨op⟩) =>
        if isPureAluOp op then
          match extractAluRun (pc + sz) n with
          | some (pcEnd, rest) => some (pcEnd, (pc, op) :: rest)
          | none => none
        else none
      | none => none
    else none

/-- Fold a list of `(pc, op)` pairs over a symbolic `RegFile 32`. -/
def applyAluRun (rf : RegFile 32) : List (Nat × Operation) → RegFile 32
  | [] => rf
  | (pc, op) :: rest => applyAluRun (execAluOp pc rf op) rest

/-- **Reflective N-Step Pure-ALU Block Rule (`verifyStep_aluRun`):**
Discharges `extractAluRun pc n = some (pcEnd, ops)` ONCE by `decide` and steps all `n` ALU
instructions over symbolic registers in a single theorem call. -/
theorem verifyStep_aluRun {d : MachineData 32} {pc n pcEnd : Nat}
    {ops : List (Nat × Operation)} {post : MachineState 32 → Prop}
    (hext : extractAluRun pc n = some (pcEnd, ops))
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := applyAluRun d.regs ops }, Int64.ofNat pcEnd⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  induction n generalizing pc d ops with
  | zero =>
    simp only [extractAluRun, Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl⟩
    exact hcont
  | succ m ih =>
    unfold extractAluRun at hext
    split at hext
    · rename_i hcond
      cases hfd : chunkedFetch verify1Chunks (pc / 2) with
      | none => rw [hfd] at hext; cases hext
      | some pair =>
        rcases pair with ⟨sz, ⟨op⟩⟩
        simp only [hfd] at hext
        cases hp : isPureAluOp op with
        | false => simp only [hp, Bool.false_eq_true, ↓reduceIte] at hext; cases hext
        | true =>
          simp only [hp, ↓reduceIte] at hext
          cases hrest : extractAluRun (pc + sz) m with
          | none => simp only [hrest] at hext; cases hext
          | some pr =>
            rcases pr with ⟨endPc', rest⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hext
            rcases hext with ⟨rfl, rfl⟩
            have hchk : checkOp pc sz op = true := by
              unfold checkOp
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩, hfd⟩
            exact verifyStep_alu hchk hp (ih hrest hcont)
    · cases hext

/-- Check whether `n` consecutive instructions starting at `pc` are pure ALU ops. -/
def checkAluN (pc n : Nat) : Bool := (extractAluRun pc n).isSome

/-- End PC after `n` pure ALU instructions starting at `pc`. -/
def aluEndPc (pc n : Nat) : Nat := ((extractAluRun pc n).map Prod.fst).getD pc

/-- Symbolic register state after `n` pure ALU instructions starting at `pc`. -/
def evalAluN (pc n : Nat) (rf : RegFile 32) : RegFile 32 :=
  applyAluRun rf (((extractAluRun pc n).map Prod.snd).getD [])

/-- **Zero-Literal N-Step Pure-ALU Rule (`verifyStep_aluN`):**
Pass ONLY `(pc := ...)` and `(n := ...)` and `(by decide)` — no `Operation` literals needed! -/
theorem verifyStep_aluN {d : MachineData 32} {pc n : Nat} {post : MachineState 32 → Prop}
    (hchk : checkAluN pc n = true)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := evalAluN pc n d.regs }, Int64.ofNat (aluEndPc pc n)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  unfold checkAluN at hchk
  cases h : extractAluRun pc n with
  | none => rw [h] at hchk; cases hchk
  | some pr =>
    rcases pr with ⟨pcEnd, ops⟩
    have hend : aluEndPc pc n = pcEnd := by simp [aluEndPc, h]
    have heval : evalAluN pc n d.regs = applyAluRun d.regs ops := by simp [evalAluN, h]
    rw [hend, heval] at hcont
    exact verifyStep_aluRun h hcont

/-- 2-instruction `la rd, sym` (`AUIPC rd, hi; ADDI rd, rd, lo`) step rule. -/
theorem verifyStep_la {d : MachineData 32} {pc : Nat} {rd : Reg} {addr : BitVec 32}
    {hi lo : Int64} {post : MachineState 32 → Prop}
    (h1 : checkOp pc 4 (.AUIPC rd (.int64 hi)) = true)
    (h2 : checkOp (pc + 4) 4 (.ADDI rd rd (.int64 lo)) = true)
    (hrd : rd ≠ .x0)
    (haddr : BitVec.ofNat 32 pc + (((hi.toBitVec.setWidth 32) <<< 12).signExtend 32) +
      lo.toBitVec.setWidth 32 = addr)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := d.regs.set rd addr }, Int64.ofNat (pc + 8)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine verifyStep_alu h1 rfl ?_
  refine verifyStep_alu h2 rfl ?_
  have hrf : execAluOp (pc + 4) (execAluOp pc d.regs (.AUIPC rd (.int64 hi)))
      (.ADDI rd rd (.int64 lo)) = d.regs.set rd addr := by
    simp only [execAluOp, stepAluOp, Option.getD_some, RegFile.get_set_same _ hrd, haddr]
    ext r
    by_cases hr : r = rd
    · subst hr; simp [RegFile.get_set_same _ hrd]
    · simp
  rw [hrf, show pc + 4 + 4 = pc + 8 by omega]
  exact hcont

/-! ## 3. Single-Step Rules for Loads, Stores, Jumps, & Branches -/

/-- Alias-safe `LW` step directly from `MemHasU32`. -/
theorem verifyStep_lw {d : MachineData 32} {pc sz : Nat} {rd rs1 : Reg} {off : Int64}
    {v : BitVec 32} {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.LW rd ⟨rs1, .int64 off⟩) = true)
    (hhas : MemHasU32 d.dmem (d.regs.get rs1 + off.toBitVec.setWidth 32) v)
    (hal : isAligned .W32 (d.regs.get rs1 + off.toBitVec.setWidth 32) = true)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.rv32imc, Config.bits]
  rw [load_all_u32_of_has hhas hal]
  dsimp only [MachineData.setReg, Xlen.bits, Kraken.Effects.All]
  rw [BitVec.signExtend_eq]
  exact hcont

/-- Alias-safe `LHU` step directly from `MemHasU16`. -/
theorem verifyStep_lhu {d : MachineData 32} {pc sz : Nat} {rd rs1 : Reg} {off : Int64}
    {v : BitVec 16} {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.LHU rd ⟨rs1, .int64 off⟩) = true)
    (hhas : MemHasU16 d.dmem (d.regs.get rs1 + off.toBitVec.setWidth 32) v)
    (hal : isAligned .W16 (d.regs.get rs1 + off.toBitVec.setWidth 32) = true)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := d.regs.set rd (v.zeroExtend 32) }, Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.rv32imc, Config.bits]
  rw [load_all_u16_of_has hhas hal]
  exact hcont

/-- `SW` step into index `i` of `WordsAt base ws ⋆ R`, handing back BOTH `dm' = Mem.storeInt ...`
and updated separation ownership `dm' =⋆ WordsAt base (ws.set i val) ⋆ R`. -/
theorem verifyStep_sw_wordsAt {d : MachineData 32} {pc sz : Nat} {rs2 rs1 : Reg} {off : Int64}
    {base : BitVec 32} {ws : List (BitVec 32)} {R : Mem 32 → Prop} {i : Nat}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.SW rs2 ⟨rs1, .int64 off⟩) = true)
    (hmem : d.dmem =⋆ WordsAt base ws ⋆ R)
    (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hi : i < ws.length)
    (haddr : d.regs.get rs1 + off.toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * i))
    (hal : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true)
    (hcont : ∀ dm',
      dm' = Mem.storeInt d.dmem (base + BitVec.ofNat 32 (4 * i)) 4 (d.regs.get rs2).toInt →
      (dm' =⋆ WordsAt base (ws.set i (d.regs.get rs2)) ⋆ R) →
      Eventually verifyStep post ⟨{ d with dmem := dm' }, Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.rv32imc, Config.bits]
  rw [haddr, show (d.regs.get rs2).setWidth 32 = d.regs.get rs2 from BitVec.setWidth_eq _]
  exact store_wordsAt_idx_cont hmem hfit hi hal hcont

private theorem jmp_target_done {d' : MachineData 32} {tgt : Nat} {raw : Int64}
    {post : MachineState 32 → Prop}
    (htgt : raw.toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (heven : tgt % 2 = 0) (hlt : tgt < 2 ^ 32)
    (hcont : Eventually verifyStep post ⟨d', Int64.ofNat tgt⟩) :
    (let tgtWord : BitVec 32 := raw.toBitVec.setWidth 32
     if tgtWord.toNat % 2 = 0 then
       (Kraken.Effects.done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩ : Effects 32)
     else .gp_unaligned tgtWord 2).All (Eventually verifyStep post) := by
  dsimp only
  rw [htgt]
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact heven
  rw [ite_eq_left hmod]
  have hpc : Int64.ofBitVec ((BitVec.ofNat 32 tgt).zeroExtend 64) = Int64.ofNat tgt := by
    have hbv : (BitVec.ofNat 32 tgt).zeroExtend 64 = (Int64.ofNat tgt).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 32 tgt).zeroExtend 64).toNat = (BitVec.ofNat 64 tgt).toNat
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [hbv]; rfl
  rw [hpc]
  exact hcont

/-- `JAL rd, off` step (handles both `jal ra, fn` and `j target` with `rd = x0`). -/
theorem verifyStep_jal {d : MachineData 32} {pc sz tgt : Nat} {rd : Reg} {off : Int64}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.JAL rd (.int64 off)) = true)
    (htgt : (Int64.ofNat pc + off).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (heven : tgt % 2 = 0) (hlt : tgt < 2 ^ 32)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (pc + sz)) }, Int64.ofNat tgt⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  have hsz24 := (checkOp_extract hchk).2.2.2.2
  have hbd := (checkOp_extract hchk).2.1
  have hlink : (Int64.ofNat (pc + sz)).toBitVec.setWidth 32 = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 (pc + sz)).setWidth 32).toNat = (BitVec.ofNat 32 (pc + sz)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rcases hsz24 with rfl | rfl <;> omega
  dsimp only [Operation.interp, MachineData.setReg, Config.rv32imc, Config.bits,
    ConstExpr.evalBranchTarget, ConstExpr.interp!]
  rw [hlink]
  exact jmp_target_done htgt heven hlt hcont

/-- `JALR rd, rs1, 0` step (handles `ret` = `jalr x0, ra, 0` and `jr x26` / `jr a3`). -/
theorem verifyStep_jalr0 {d : MachineData 32} {pc sz : Nat} {rd rs1 : Reg}
    {retPc : Nat} {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.JALR rd rs1 (.int64 0)) = true)
    (hr : d.regs.get rs1 = BitVec.ofNat 32 retPc)
    (heven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hcont : Eventually verifyStep post
      ⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (pc + sz)) }, Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  have hsz24 := (checkOp_extract hchk).2.2.2.2
  have hbd := (checkOp_extract hchk).2.1
  have hlink : (Int64.ofNat (pc + sz)).toBitVec.setWidth 32 = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 (pc + sz)).setWidth 32).toNat = (BitVec.ofNat 32 (pc + sz)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rcases hsz24 with rfl | rfl <;> omega
  have htgt : (Int64.ofBitVec (((d.regs.get rs1 + (0 : Int64).toBitVec.setWidth 32) &&&
      ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 = BitVec.ofNat 32 retPc := by
    rw [hr]
    apply BitVec.eq_of_toNat_eq
    change ((((BitVec.ofNat 32 retPc + 0#32) &&& ~~~1#32).zeroExtend 64).setWidth 32).toNat =
      (BitVec.ofNat 32 retPc).toNat
    rw [BitVec.add_zero]
    have hand : (BitVec.ofNat 32 retPc &&& ~~~1#32).toNat = retPc := by
      rw [BitVec.toNat_and]
      have hmask : (~~~1#32).toNat = 2 ^ 32 - 2 := by decide
      rw [hmask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hretLt]
      have h0 : Nat.testBit retPc 0 = false := by
        rw [Nat.testBit_zero, decide_eq_false_iff_not]; omega
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi0 : i = 0
      · subst hi0; simp [h0]
      · by_cases hi32 : i < 32
        · have hm : Nat.testBit (2 ^ 32 - 2) i = true := by
            have h1 : 2 ^ 32 - 2 = (2 ^ 31 - 1) * 2 := by decide
            rw [h1, show i = (i - 1) + 1 by omega, Nat.testBit_succ,
              show (2 ^ 31 - 1) * 2 / 2 = 2 ^ 31 - 1 by decide,
              Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by omega)
          simp [hm]
        · have hlt : retPc < 2 ^ i :=
            Nat.lt_of_lt_of_le hretLt (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit_lt_two_pow hlt]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hand, BitVec.toNat_ofNat]
    omega
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg,
    Config.rv32imc, Config.bits, Config.hasC]
  rw [hlink]
  exact jmp_target_done htgt heven hretLt hcont

/-- `BEQ rs1, rs2, off` step. -/
theorem verifyStep_beq {d : MachineData 32} {pc sz tgt : Nat} {rs1 rs2 : Reg} {off : Int64}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.BEQ rs1 rs2 (.int64 off)) = true)
    (htgt : (Int64.ofNat pc + off).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (heven : tgt % 2 = 0) (hlt : tgt < 2 ^ 32)
    (hcont : Eventually verifyStep post
      ⟨d, if d.regs.get rs1 = d.regs.get rs2 then Int64.ofNat tgt else Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!]
  by_cases h : d.regs.get rs1 = d.regs.get rs2
  · simp only [h, beq_self_eq_true, ↓reduceIte] at hcont ⊢
    exact jmp_target_done htgt heven hlt hcont
  · simp only [h, beq_iff_eq, ↓reduceIte] at hcont ⊢
    exact hcont

/-- `BNE rs1, rs2, off` step. -/
theorem verifyStep_bne {d : MachineData 32} {pc sz tgt : Nat} {rs1 rs2 : Reg} {off : Int64}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.BNE rs1 rs2 (.int64 off)) = true)
    (htgt : (Int64.ofNat pc + off).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (heven : tgt % 2 = 0) (hlt : tgt < 2 ^ 32)
    (hcont : Eventually verifyStep post
      ⟨d, if d.regs.get rs1 ≠ d.regs.get rs2 then Int64.ofNat tgt else Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!]
  by_cases h : d.regs.get rs1 = d.regs.get rs2
  · simp only [h, bne_self_eq_false, ne_eq, not_true_eq_false, ↓reduceIte] at hcont ⊢
    exact hcont
  · simp only [ne_eq, h, not_false_eq_true, bne_iff_ne, ↓reduceIte] at hcont ⊢
    exact jmp_target_done htgt heven hlt hcont

/-- `BGE rs1, rs2, off` step (signed `≥`). -/
theorem verifyStep_bge {d : MachineData 32} {pc sz tgt : Nat} {rs1 rs2 : Reg} {off : Int64}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.BGE rs1 rs2 (.int64 off)) = true)
    (htgt : (Int64.ofNat pc + off).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (heven : tgt % 2 = 0) (hlt : tgt < 2 ^ 32)
    (hcont : Eventually verifyStep post
      ⟨d, if !(d.regs.get rs1).slt (d.regs.get rs2)
          then Int64.ofNat tgt else Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!]
  cases h : (d.regs.get rs1).slt (d.regs.get rs2)
  · simp only [h, Bool.not_false, ↓reduceIte] at hcont ⊢
    exact jmp_target_done htgt heven hlt hcont
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont

/-- `BGEU rs1, rs2, off` step (unsigned `≥`). -/
theorem verifyStep_bgeu {d : MachineData 32} {pc sz tgt : Nat} {rs1 rs2 : Reg} {off : Int64}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.BGEU rs1 rs2 (.int64 off)) = true)
    (htgt : (Int64.ofNat pc + off).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (heven : tgt % 2 = 0) (hlt : tgt < 2 ^ 32)
    (hcont : Eventually verifyStep post
      ⟨d, if !(d.regs.get rs1).ult (d.regs.get rs2)
          then Int64.ofNat tgt else Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine execDecoded_pc_next hchk ?_
  dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!]
  cases h : (d.regs.get rs1).ult (d.regs.get rs2)
  · simp only [h, Bool.not_false, ↓reduceIte] at hcont ⊢
    exact jmp_target_done htgt heven hlt hcont
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont

/-! ## 4. Stack-Frame Slicing & Alias-Safe Preservation Lemmas -/

/-- Slice a contiguous sub-buffer `(off, len)` out of `WordsAt base ws` as a separating conjunct. -/
theorem wordsAt_slice_sep {base : BitVec 32} {ws : List (BitVec 32)}
    {off len : Nat} (hbo : off + len ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt base ws =
      WordsAt (base + BitVec.ofNat 32 (4 * off)) ((ws.drop off).take len) ⋆
      (WordsAt base (ws.take off) ⋆
       WordsAt (base + BitVec.ofNat 32 (4 * (off + len))) (ws.drop (off + len))) := by
  have hlen1 : (ws.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((ws.drop off).take len).length = len :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hlen3 : (ws.drop (off + len)).length = ws.length - (off + len) := List.length_drop
  have hsp : ws = ws.take off ++ ((ws.drop off).take len ++ ws.drop (off + len)) := by
    have h1 := (List.take_append_drop off ws).symm
    have h2 := (List.take_append_drop len (ws.drop off)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1
    exact h1
  have hadd : base + BitVec.ofNat 32 (4 * off) + BitVec.ofNat 32 (4 * len) =
      base + BitVec.ofNat 32 (4 * (off + len)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * off + 4 * len = 4 * (off + len) by omega]
  have hstep1 : WordsAt base ws =
      WordsAt base (ws.take off ++ ((ws.drop off).take len ++ ws.drop (off + len))) :=
    congrArg (WordsAt base) hsp
  rw [hstep1,
    WordsAt_append base _ _ (by simp only [List.length_append, hlen1, hlen2, hlen3]; omega),
    hlen1,
    WordsAt_append (base + BitVec.ofNat 32 (4 * off)) _ _
      (by simp only [hlen2, hlen3]; omega),
    hlen2, hadd, Std.ExtHashMap.sep_comm_l]

/-- Replace a contiguous sub-buffer `(off, len)` inside a word list `ws`. -/
def replaceSlice (ws : List (BitVec 32)) (off len : Nat) (sub : List (BitVec 32)) :
    List (BitVec 32) :=
  ws.take off ++ sub ++ ws.drop (off + len)

theorem replaceSlice_length {ws sub : List (BitVec 32)} {off len : Nat}
    (hbo : off + len ≤ ws.length) (hsub : sub.length = len) :
    (replaceSlice ws off len sub).length = ws.length := by
  simp only [replaceSlice, List.length_append, List.length_take_of_le (by omega : off ≤ ws.length),
    List.length_drop, hsub]
  omega

/-- Rejoin an updated sub-buffer back into `WordsAt base (replaceSlice ws off len sub)`. -/
theorem wordsAt_rejoin_sep {base : BitVec 32} {ws sub : List (BitVec 32)}
    {off len : Nat} (hbo : off + len ≤ ws.length) (hsub : sub.length = len)
    (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt (base + BitVec.ofNat 32 (4 * off)) sub ⋆
      (WordsAt base (ws.take off) ⋆
       WordsAt (base + BitVec.ofNat 32 (4 * (off + len))) (ws.drop (off + len))) =
    WordsAt base (replaceSlice ws off len sub) := by
  have hlen1 : (ws.take off).length = off := List.length_take_of_le (by omega)
  have hlen3 : (ws.drop (off + len)).length = ws.length - (off + len) := List.length_drop
  have hadd : base + BitVec.ofNat 32 (4 * off) + BitVec.ofNat 32 (4 * len) =
      base + BitVec.ofNat 32 (4 * (off + len)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * off + 4 * len = 4 * (off + len) by omega]
  unfold replaceSlice
  rw [List.append_assoc,
    WordsAt_append base _ _ (by simp only [List.length_append, hlen1, hsub, hlen3]; omega),
    hlen1,
    WordsAt_append (base + BitVec.ofNat 32 (4 * off)) _ _ (by simp only [hsub, hlen3]; omega),
    hsub, hadd, Std.ExtHashMap.sep_comm_l]

/-- Disjoint 4-byte store preserves `MemHasWords`. -/
theorem storeInt_preserves_hasWords {dm : Mem 32} {a1 a2 : BitVec 32} {v : Int}
    {ws : List (BitVec 32)} (hhas : MemHasWords dm a2 ws)
    (hfit1 : a1.toNat + 4 ≤ 2 ^ 32) (hfit2 : a2.toNat + 4 * ws.length ≤ 2 ^ 32)
    (hdisj : a1.toNat + 4 ≤ a2.toNat ∨ a2.toNat + 4 * ws.length ≤ a1.toNat) :
    MemHasWords (Mem.storeInt dm a1 4 v) a2 ws :=
  storeInt_preserves_hasBytes hhas hfit1 (by rw [words32ToBytes_length]; exact hfit2)
    (by rw [words32ToBytes_length]; exact hdisj)

/-- Disjoint 4-byte store preserves `MemHasHalfs`. -/
theorem storeInt_preserves_hasHalfs {dm : Mem 32} {a1 a2 : BitVec 32} {v : Int}
    {hs : List (BitVec 16)} (hhas : MemHasHalfs dm a2 hs)
    (hfit1 : a1.toNat + 4 ≤ 2 ^ 32) (hfit2 : a2.toNat + 2 * hs.length ≤ 2 ^ 32)
    (hdisj : a1.toNat + 4 ≤ a2.toNat ∨ a2.toNat + 2 * hs.length ≤ a1.toNat) :
    MemHasHalfs (Mem.storeInt dm a1 4 v) a2 hs :=
  storeInt_preserves_hasBytes hhas hfit1 (by rw [halfs16ToBytes_length]; exact hfit2)
    (by rw [halfs16ToBytes_length]; exact hdisj)

/-- Storing at `a0 + 4 * k` preserves `MemHasU32` at `a1 + 4 *
  j` whenever `NonPartialOverlap a0 a1 n`
and `k < j < n`. -/
theorem storeInt_preserves_nonPartial_gt {dm : Mem 32} {a0 a1 : BitVec 32} {n k j : Nat}
    {v : Int} {w : BitVec 32}
    (hhas : MemHasU32 dm (a1 + BitVec.ofNat 32 (4 * j)) w)
    (hfit0 : a0.toNat + 4 * n ≤ 2 ^ 32) (hfit1 : a1.toNat + 4 * n ≤ 2 ^ 32)
    (hnp : NonPartialOverlap a0 a1 n) (hk : k < j) (hj : j < n) :
    MemHasU32 (Mem.storeInt dm (a0 + BitVec.ofNat 32 (4 * k)) 4 v)
      (a1 + BitVec.ofNat 32 (4 * j)) w := by
  have ha0 : (a0 + BitVec.ofNat 32 (4 * k)).toNat = a0.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha1 : (a1 + BitVec.ofNat 32 (4 * j)).toNat = a1.toNat + 4 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdisj : (a0 + BitVec.ofNat 32 (4 * k)).toNat + 4 ≤ (a1 + BitVec.ofNat 32 (4 * j)).toNat ∨
      (a1 + BitVec.ofNat 32 (4 * j)).toNat + 4 ≤ (a0 + BitVec.ofNat 32 (4 * k)).toNat := by
    rw [ha0, ha1]
    rcases hnp with rfl | h1 | h2 <;> omega
  have hlen : (u32ToLEBytes w).length = 4 := rfl
  exact storeInt_preserves_hasBytes hhas (by rw [ha0]; omega)
    (by rw [hlen, ha1]; omega) (by rw [hlen]; exact hdisj)

/-! ## 5. 32-Bit Carry/Borrow/Multiply & `evalWords32` Lemmas -/

/-- Exact 3-operand 32-bit subtraction with incoming borrow `bin ∈ {0, 1}` (matching `sub8`). -/
theorem u32_sub_borrow_full_spec (a b bin : BitVec 32) (hbin : bin.toNat ≤ 1) :
    let b1 : BitVec 32 := if a.ult bin then 1#32 else 0#32
    let t := a - bin
    let b2 : BitVec 32 := if t.ult b then 1#32 else 0#32
    let d := t - b
    let bout := b1 + b2
    bout.toNat ≤ 1 ∧ d.toNat + b.toNat + bin.toNat = a.toNat + bout.toNat * 2 ^ 32 := by
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hult1 : a.ult bin = decide (a.toNat < bin.toNat) := BitVec.ult_eq_decide
  have hsub1 : (a - bin).toNat =
      if a.toNat < bin.toNat then a.toNat + 2 ^ 32 - bin.toNat else a.toNat - bin.toNat := by
    rw [BitVec.toNat_sub]
    split <;> omega
  have hult2 : (a - bin).ult b = decide ((a - bin).toNat < b.toNat) := BitVec.ult_eq_decide
  have hsub2 : ((a - bin) - b).toNat =
      if (a - bin).toNat < b.toNat then (a - bin).toNat + 2 ^ 32 - b.toNat
      else (a - bin).toNat - b.toNat := by
    rw [BitVec.toNat_sub]
    split <;> omega
  rw [hult1, hult2]
  by_cases h1 : a.toNat < bin.toNat
  · have ha0 : a.toNat = 0 := by omega
    have hbin1 : bin.toNat = 1 := by omega
    have ht : (a - bin).toNat = 2 ^ 32 - 1 := by rw [hsub1, ite_eq_left h1]; omega
    have hnot2 : ¬ (a - bin).toNat < b.toNat := by omega
    simp only [h1, hnot2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsub2, ite_eq_right hnot2, ht]
    refine ⟨by decide, ?_⟩
    rw [show (1#32 + 0#32).toNat = 1 by decide]
    omega
  · by_cases h2 : (a - bin).toNat < b.toNat
    · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      rw [hsub2, ite_eq_left h2, hsub1, ite_eq_right h1]
      refine ⟨by decide, ?_⟩
      rw [show (0#32 + 1#32).toNat = 1 by decide]
      omega
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hsub2, ite_eq_right h2, hsub1, ite_eq_right h1]
      rw [hsub1, ite_eq_right h1] at h2
      refine ⟨by decide, ?_⟩
      rw [show (0#32 + 0#32).toNat = 0 by decide]
      omega

/-- Exact 32×32 → 64-bit unsigned multiply (`MUL` + `MULHU`). -/
theorem u32_mul_mulhu_spec (a b : BitVec 32) :
    (a * b).toNat + (rvMulhu a b).toNat * 2 ^ 32 = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have hhi : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_mul,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ (32 + 32)),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ (32 + 32))]
    have hprod : a.toNat * b.toNat < 2 ^ (32 + 32) := by
      calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
        _ = 2 ^ (32 + 32) := by decide
    rw [Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt (by omega)]
  rw [hlo, hhi, Nat.mul_comm _ (2 ^ 32), Nat.add_comm, Nat.div_add_mod]

theorem evalWords32_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    evalWords32 (w :: ws) = w.toNat + 2 ^ 32 * evalWords32 ws := by
  simp [evalWords32, evalRadix]

/-- Exact 1-limb step of `evalWords32 (ws.take (k + 1))`. -/
theorem evalWords32_take_succ {ws : List (BitVec 32)} {k : Nat} (hk : k < ws.length) :
    evalWords32 (ws.take (k + 1)) = evalWords32 (ws.take k) + ws[k].toNat * 2 ^ (32 * k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    evalWords32_append, List.length_take_of_le (Nat.le_of_lt hk), evalWords32_cons,
    show evalWords32 [] = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.mul_comm]

/-- `evalWords32 (List.replicate n 0#32) = 0`. -/
theorem evalWords32_replicate_zero (n : Nat) : evalWords32 (List.replicate n 0#32) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, evalWords32_cons, ih]; rfl

/-- Injectivity of `evalWords32` on fixed-length word lists. -/
theorem evalWords32_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → evalWords32 xs = evalWords32 ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [evalWords32_cons, evalWords32_cons] at heq
    have hx := x.isLt
    have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    subst hxy
    exact congrArg (x :: ·) (evalWords32_inj hlen (by omega))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
