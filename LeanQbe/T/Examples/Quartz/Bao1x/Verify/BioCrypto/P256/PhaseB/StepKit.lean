/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.IoSteps
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure CT Stepping Kit for `p256_1core_phase_b_ecdsa` (`P256.PhaseB.StepKit`)

Compact, bomb-free stepping layer over `Bridge.byteStepCTRo` (`CtProfile.bao1x`):
1. `byteStepCTPure`: bundles `checkPureAndPrecondAtPc` with `byteStepCTRo`, lifting any
   `Eventually byteStepCTPure` derivation directly into `PhaseBExec` via
   `phaseBExec_of_kraken_ct_pure`.
2. Reflective pure-ALU block engine (`stepAluOp`, `evalAluBlock`, `aluBlockPure_sound`) that
   steps arbitrary straight-line RV32IM+C+Zmmul ALU blocks in ONE theorem call.
3. Single-step `LW`, `SW`, `BEQ`/`BNE`/`BLT`/`BGE`, `JAL`, `JALR` lemmas over `wordsAt` +
`RodataInv`.
4. `rvMulh`/`rvMulhsu`/`rvMulhu` exact arithmetic bridges to `Math.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `byteStepCTPure` & Automatic `PhaseBExec` Lifting -/

/-- Single-step `byteStepCTRo` that also certifies `checkPureAndPrecondAtPc` at the current PC. -/
def byteStepCTPure (st : MachineStateCT 32) (Q : MachineStateCT 32 → Prop) : Prop :=
  checkPureAndPrecondAtPc (st.ms.pc.toBitVec.setWidth 32) = true ∧
  byteStepCTRo st Q

theorem eventually_bind {α : Type} {R : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h1 : Eventually R P s) (h2 : ∀ s', P s' → Eventually R Q s') :
    Eventually R Q s := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s mid hstep _ ih => exact .step s mid hstep ih

theorem eventually_mono {α : Type} {R : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h1 : Eventually R P s) (himp : ∀ s', P s' → Q s') :
    Eventually R Q s :=
  eventually_bind h1 (fun s' hp => .done s' (himp s' hp))

theorem eventually_byteStepCTRo_of_pure {st : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (h : Eventually byteStepCTPure Q st) :
    Eventually byteStepCTRo Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid hstep.2 ih

private theorem eventually_byteStepCTRo_exists_final' {st : MachineStateCT 32}
    {Q : MachineStateCT 32 → Prop} (h : Eventually byteStepCTRo Q st) :
    ∃ st' tail, Q st' ∧ st'.leak = st.leak ++ tail := by
  induction h with
  | done s hq => exact ⟨s, [], hq, (List.append_nil _).symm⟩
  | step s mid hstep _ ih =>
    have h1 := (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x
      phaseBTextImg 0#32 s _).mp hstep
    obtain ⟨ms', _, hmid⟩ := byteStepRel_exists h1
    obtain ⟨sf, tl, hqf, hlk⟩ := ih ⟨ms', s.leak ++
      byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 s.ms⟩ hmid.2
    exact ⟨sf, byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 s.ms ++ tl,
      hqf, by rw [hlk, List.append_assoc]⟩

private theorem eventually_byteStepCTPure_pcs_pure {st : MachineStateCT 32}
    {Q : MachineStateCT 32 → Prop} {target : LeakTrace 32}
    (h : Eventually byteStepCTPure Q st)
    (hQ : ∀ st', Q st' → st'.leak = target) :
    ∀ Lrem, st.leak ++ Lrem = target →
      ∀ pc ∈ fetchPcsOfLeak Lrem, checkPureAndPrecondAtPc pc = true := by
  induction h with
  | done s hq =>
    intro Lrem hEq pc hpc
    have hnil : Lrem = [] := List.append_cancel_left (hEq.trans ((hQ s hq).symm.trans
      (List.append_nil _).symm))
    subst hnil
    cases hpc
  | step s mid hstep hcont ih =>
    intro Lrem hEq pc hpc
    have hstep1 := (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x
      phaseBTextImg 0#32 s _).mp hstep.2
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 s.ms
    by_cases hin : pcInImage 0#32 phaseBTextImg.size s.ms.pc
    · obtain ⟨msW, hr1, hmidW⟩ := byteStepRel_exists hstep1
      have hΔpc : fetchPcsOfLeak Δ = [s.ms.pc.toBitVec.setWidth 32] :=
        fetchPcsOfLeak_byteStepDelta_inImage hin hr1
      obtain ⟨stF, tail, hqF, hlkF⟩ :=
        eventually_byteStepCTRo_exists_final' (eventually_byteStepCTRo_of_pure (hcont ⟨msW,
          s.leak ++ Δ⟩ hmidW.2))
      have hEqL : Lrem = Δ ++ tail := List.append_cancel_left (hEq.trans
        ((hQ stF hqF).symm.trans (by simpa [List.append_assoc] using hlkF)))
      rw [hEqL, fetchPcsOfLeak_append, hΔpc] at hpc
      rcases List.mem_append.mp hpc with h1 | h2
      · have hpcEq : pc = s.ms.pc.toBitVec.setWidth 32 := by simpa using h1
        exact hpcEq ▸ hstep.1
      · exact ih ⟨msW, s.leak ++ Δ⟩ hmidW.2 tail
          (by simpa [List.append_assoc, hEqL] using hEq) pc h2
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 s.ms = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : RodataInv s.ms.data.dmem ∧ mid ⟨s.ms, s.leak⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨s.ms, s.leak⟩ hmid.2 Lrem hEq pc hpc

/-- Master lifter from `Eventually byteStepCTPure` directly to `PhaseBExec` (discharges
`checkPureAndPrecondAtPc` automatically for every executed PC!). -/
theorem phaseBExec_of_kraken_ct_pure
    {ra : Int64} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 phaseBTextImg 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hro₀ : RodataInv ks₀.data.dmem)
    (hev : Eventually byteStepCTPure
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        PhaseBExec core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' shared' ks' ∧
      RodataInv ks'.data.dmem ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem shared₀ shared' :=
  phaseBExec_of_kraken_ct_ro hrel₀ hlocal₀ hro₀
    (eventually_byteStepCTPure_pcs_pure hev (fun _ h => h.2.2) L rfl)
    (eventually_byteStepCTRo_of_pure hev)

theorem rodataInv_of_sep {dm : Mem 32} {R : Mem 32 → Prop}
    (h : dm =⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) : RodataInv dm :=
  ⟨R, h⟩

/-- O(1) separation-predicate cast via `ac_rfl` (never unfolds `wordsAt` or `.rodata`!). -/
theorem sep_cast {P Q : Mem 32 → Prop} {dm : Mem 32} (h : P = Q) (hp : dm =⋆ P) : dm =⋆ Q :=
  h ▸ hp

theorem int64_ofNat_setWidth32 {off : Nat} (hlt : off < 2 ^ 32) :
    (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off := by
  have h64 : off < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  have h1 : (Int64.ofNat off).toBitVec.toNat = off := by
    change (BitVec.ofNat 64 off).toNat = off
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt hlt]

theorem int64_ofNat_step {off sz : Nat} (hlt : off + sz < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 off + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (off + sz) := by
  have h1 : Int64.ofNat (off + sz) = Int64.ofBitVec (BitVec.ofNat 64 (off + sz)) := rfl
  rw [h1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem int64_ofBitVec_zeroExtend_ofNat {n : Nat} (hlt : n < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 n).zeroExtend 64) = Int64.ofNat n := by
  have h1 : Int64.ofNat n = Int64.ofBitVec (BitVec.ofNat 64 n) := rfl
  rw [h1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## 2. Reflective Pure-ALU Block Engine (`aluBlockPure_sound`) -/

/-- Pure register-file update for a single straight-line RV32IM+C+Zmmul ALU instruction. -/
noncomputable def stepAluOp (off : Nat) (op : Operation) (rf : RegFile 32) : RegFile 32 :=
  match op with
  | .LUI rd (.int64 imm) => rf.set rd (imm.toBitVec.setWidth 32 <<< 12)
  | .AUIPC rd (.int64 imm) =>
    rf.set rd (BitVec.ofNat 32 off + (imm.toBitVec.setWidth 32 <<< 12))
  | .ADDI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 + imm.toBitVec.setWidth 32)
  | .SLTIU rd rs1 (.int64 imm) =>
    rf.set rd (if (rf.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32)
  | .XORI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 ^^^ imm.toBitVec.setWidth 32)
  | .ORI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 ||| imm.toBitVec.setWidth 32)
  | .ANDI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 &&& imm.toBitVec.setWidth 32)
  | .SLLI rd rs1 sh => rf.set rd (rf.get rs1 <<< sh)
  | .SRLI rd rs1 sh => rf.set rd ((rf.get rs1).ushiftRight sh)
  | .SRAI rd rs1 sh => rf.set rd ((rf.get rs1).sshiftRight sh)
  | .ADD rd rs1 rs2 => rf.set rd (rf.get rs1 + rf.get rs2)
  | .SUB rd rs1 rs2 => rf.set rd (rf.get rs1 - rf.get rs2)
  | .SLTU rd rs1 rs2 =>
    rf.set rd (if (rf.get rs1).ult (rf.get rs2) then 1#32 else 0#32)
  | .XOR rd rs1 rs2 => rf.set rd (rf.get rs1 ^^^ rf.get rs2)
  | .OR rd rs1 rs2 => rf.set rd (rf.get rs1 ||| rf.get rs2)
  | .AND rd rs1 rs2 => rf.set rd (rf.get rs1 &&& rf.get rs2)
  | .MUL rd rs1 rs2 => rf.set rd (rf.get rs1 * rf.get rs2)
  | .MULH rd rs1 rs2 => rf.set rd (rvMulh (rf.get rs1) (rf.get rs2))
  | .MULHSU rd rs1 rs2 => rf.set rd (rvMulhsu (rf.get rs1) (rf.get rs2))
  | .MULHU rd rs1 rs2 => rf.set rd (rvMulhu (rf.get rs1) (rf.get rs2))
  | _ => rf

noncomputable def isAluOpOk : Operation → Bool
  | .LUI _ (.int64 _) | .AUIPC _ (.int64 _)
  | .ADDI _ _ (.int64 _) | .SLTIU _ _ (.int64 _)
  | .XORI _ _ (.int64 _) | .ORI _ _ (.int64 _) | .ANDI _ _ (.int64 _)
  | .ADD _ _ _ | .SUB _ _ _ | .SLTU _ _ _ | .XOR _ _ _ | .OR _ _ _ | .AND _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _ => true
  | .SLLI _ _ sh | .SRLI _ _ sh | .SRAI _ _ sh => decide (sh < 32)
  | _ => false

noncomputable def blockBytes : List (Nat × Instr) → Nat
  | [] => 0
  | (sz, _) :: rest => sz + blockBytes rest

noncomputable def aluBlockLeak (off : Nat) : List (Nat × Instr) → LeakTrace 32
  | [] => []
  | (sz, _) :: rest => .fetch (BitVec.ofNat 32 off) sz :: aluBlockLeak (off + sz) rest

noncomputable def evalAluBlock (off : Nat) : List (Nat × Instr) → RegFile 32 → RegFile 32
  | [], rf => rf
  | (sz, ins) :: rest, rf =>
    evalAluBlock (off + sz) rest (stepAluOp off ins.op rf)

/-- Fast O(94)-per-instruction checker certifying fetch/decode, ALU-only op, AND
`checkPureAndPrecondAtPc` across an entire straight-line ALU block. -/
noncomputable def checkPhaseBAluBlock (off : Nat) : List (Nat × Instr) → Bool
  | [] => true
  | (sz, ins) :: rest =>
    decide (off + sz < 2 ^ 32) &&
    decide (phaseBFetchDecodeFast off = some (sz, ins)) &&
    checkPureAndPrecondAtPc (BitVec.ofNat 32 off) &&
    isAluOpOk ins.op &&
    checkPhaseBAluBlock (off + sz) rest

private theorem stepAluOp_sound {d : MachineData 32} {tr : LeakTrace 32} {off sz : Nat}
    {ins : Instr} {Q : MachineStateCT 32 → Prop}
    (hlt : off + sz < 2 ^ 32)
    (hro : RodataInv d.dmem)
    (hfd : phaseBFetchDecodeFast off = some (sz, ins))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (hok : isAluOpOk ins.op = true)
    (hcont : Q ⟨⟨{ d with regs := stepAluOp off ins.op d.regs },
      Int64.ofNat (off + sz)⟩,
      tr ++ [.fetch (BitVec.ofNat 32 off) sz]⟩) :
    byteStepCTPure ⟨⟨d, Int64.ofNat off⟩, tr⟩ Q := by
  have hpc32 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth32 (by omega)
  have hnext := int64_ofNat_step hlt
  refine ⟨by simpa only [hpc32] using hpure,
    byteStepCTRo_fetch ((fetchDecode_phaseBTextImg_eq (by omega)).trans hfd) ?_⟩
  rcases ins with ⟨op⟩
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hBase : ∀ (rf' : RegFile 32),
      Operation.ctClass op = .baseAlu →
      stepAluOp off op d.regs = rf' →
      (∀ (p : Std.Rco Int64) (next : MachineData 32 → Effects 32)
         (jmp : Int64 → MachineData 32 → Effects 32),
        p.lower = Int64.ofNat off →
        Operation.interp Config.rv32imc op p d next jmp = next { d with regs := rf' }) →
      execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, Int64.ofNat off⟩, tr⟩ sz ⟨op⟩
        (fun st' => RodataInv st'.ms.data.dmem ∧ Q st') := by
    intro rf' hcls hrf hinterp
    unfold execDecodedCT execDecoded Instr.interp
    dsimp only [Config.rv32imc, Config.bits, Xlen.bits]
    rw [hinterp ⟨Int64.ofNat off, _⟩ _ _ rfl]
    dsimp only [Kraken.Effects.All, Operation.leakEvents]
    rw [hcls, hpc32, hnext]
    exact ⟨hro, hrf ▸ hcont⟩
  cases op with
  | LUI rd ce =>
    cases ce with
    | int64 imm =>
      exact hBase (d.regs.set rd (imm.toBitVec.setWidth 32 <<< 12)) rfl rfl fun _ _ _ _ => by
        dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.rv32imc,
          Config.bits, Xlen.bits]
        rw [BitVec.signExtend_eq]
    | _ => simp [isAluOpOk] at hok
  | AUIPC rd ce =>
    cases ce with
    | int64 imm =>
      exact hBase (d.regs.set rd (BitVec.ofNat 32 off + (imm.toBitVec.setWidth 32 <<< 12)))
        rfl rfl fun p _ _ hp => by
          dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.rv32imc,
            Config.bits, Xlen.bits]
          rw [hp, hpc32, BitVec.signExtend_eq]
    | _ => simp [isAluOpOk] at hok
  | ADDI rd rs1 ce =>
    cases ce with
    | int64 imm => exact hBase _ rfl rfl fun _ _ _ _ => rfl
    | _ => simp [isAluOpOk] at hok
  | SLTIU rd rs1 ce =>
    cases ce with
    | int64 imm => exact hBase _ rfl rfl fun _ _ _ _ => rfl
    | _ => simp [isAluOpOk] at hok
  | XORI rd rs1 ce =>
    cases ce with
    | int64 imm => exact hBase _ rfl rfl fun _ _ _ _ => rfl
    | _ => simp [isAluOpOk] at hok
  | ORI rd rs1 ce =>
    cases ce with
    | int64 imm => exact hBase _ rfl rfl fun _ _ _ _ => rfl
    | _ => simp [isAluOpOk] at hok
  | ANDI rd rs1 ce =>
    cases ce with
    | int64 imm => exact hBase _ rfl rfl fun _ _ _ _ => rfl
    | _ => simp [isAluOpOk] at hok
  | SLLI rd rs1 sh =>
    have hsh : sh < 32 := of_decide_eq_true hok
    exact hBase (d.regs.set rd (d.regs.get rs1 <<< sh)) rfl rfl fun _ _ _ _ => by
      dsimp only [Operation.interp, MachineData.setReg, Config.rv32imc, Config.bits, Xlen.bits]
      rw [decide_eq_true hsh]
  | SRLI rd rs1 sh =>
    have hsh : sh < 32 := of_decide_eq_true hok
    exact hBase (d.regs.set rd ((d.regs.get rs1).ushiftRight sh)) rfl rfl fun _ _ _ _ => by
      dsimp only [Operation.interp, MachineData.setReg, Config.rv32imc, Config.bits, Xlen.bits]
      rw [decide_eq_true hsh]
  | SRAI rd rs1 sh =>
    have hsh : sh < 32 := of_decide_eq_true hok
    exact hBase (d.regs.set rd ((d.regs.get rs1).sshiftRight sh)) rfl rfl fun _ _ _ _ => by
      dsimp only [Operation.interp, MachineData.setReg, Config.rv32imc, Config.bits, Xlen.bits]
      rw [decide_eq_true hsh]
  | ADD rd rs1 rs2 => exact hBase _ rfl rfl fun _ _ _ _ => rfl
  | SUB rd rs1 rs2 => exact hBase _ rfl rfl fun _ _ _ _ => rfl
  | SLTU rd rs1 rs2 => exact hBase _ rfl rfl fun _ _ _ _ => rfl
  | XOR rd rs1 rs2 => exact hBase _ rfl rfl fun _ _ _ _ => rfl
  | OR rd rs1 rs2 => exact hBase _ rfl rfl fun _ _ _ _ => rfl
  | AND rd rs1 rs2 => exact hBase _ rfl rfl fun _ _ _ _ => rfl
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2 =>
    unfold execDecodedCT execDecoded Instr.interp
    dsimp only [Operation.interp, MachineData.setReg, Kraken.Effects.All, Operation.leakEvents,
      Operation.ctClass, CtProfile.bao1x, Config.rv32imc, Config.bits, Xlen.bits, List.append_nil]
    rw [hpc32, hnext]
    exact ⟨hro, hcont⟩
  | _ => simp [isAluOpOk] at hok

/-- O(1) bomb-free register lookup through `RegFile.set` (NEVER unfolds the 31-field struct!). -/
theorem rf_get_set (rf : RegFile 32) (r1 r2 : Reg) (v : BitVec 32) :
    (rf.set r1 v).get r2 = if r2 = r1 ∧ r1 ≠ .x0 then v else rf.get r2 := by
  by_cases h1 : r1 = .x0
  · subst h1
    simp [RegFile.set]
  · by_cases h2 : r2 = r1
    · subst h2
      simp [h1, RegFile.get_set_same _ h1]
    · simp [h1, h2, RegFile.get_set_of_ne _ (Ne.symm h2)]

theorem rf_get_x0 (rf : RegFile 32) : rf.get .x0 = 0#32 := rfl

/-- Bomb-free register-evaluation tactic over `evalAluBlock` + `RegFile.set` (O(n) linear time!). -/
macro "rf_norm" : tactic =>
  `(tactic|
    simp only [evalAluBlock, stepAluOp, rf_get_set, rf_get_x0, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_and, and_true, false_and, and_false, ↓reduceIte])

macro "rf_norm" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    simp only [$ids,*, evalAluBlock, stepAluOp, rf_get_set, rf_get_x0, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_and, and_true, false_and, and_false, ↓reduceIte])

theorem evalAluBlock_append (off : Nat) (b1 b2 : List (Nat × Instr)) (rf : RegFile 32) :
    evalAluBlock off (b1 ++ b2) rf =
      evalAluBlock (off + blockBytes b1) b2 (evalAluBlock off b1 rf) := by
  induction b1 generalizing off rf with
  | nil => simp [evalAluBlock, blockBytes]
  | cons hd tl ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [List.cons_append, evalAluBlock, blockBytes, ih, Nat.add_assoc]

/-- One-call reflective stepping theorem for any straight-line RV32IM+C+Zmmul ALU block! -/
theorem aluBlockPure_sound {d : MachineData 32} {tr : LeakTrace 32} {off : Nat}
    {block : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (hro : RodataInv d.dmem)
    (hchk : checkPhaseBAluBlock off block = true)
    (hcont : Eventually byteStepCTPure Q
      ⟨⟨{ d with regs := evalAluBlock off block d.regs },
        Int64.ofNat (off + blockBytes block)⟩,
        tr ++ aluBlockLeak off block⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  induction block generalizing off d tr with
  | nil => simpa [evalAluBlock, blockBytes, aluBlockLeak] using hcont
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [checkPhaseBAluBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hlt, hfd⟩, hpure⟩, hok⟩, hrest⟩
    refine .step _ _ (stepAluOp_sound hlt hro hfd hpure hok (Q := Eventually byteStepCTPure Q) ?_)
      (fun _ h => h)
    refine ih hro hrest ?_
    simpa only [evalAluBlock, blockBytes, aluBlockLeak, Nat.add_assoc, List.append_assoc,
      List.cons_append, List.nil_append] using hcont

/-! ## 3. Single-Step `LW`, `SW`, Branch, `JAL`, `JALR` Lemmas -/

/-- Single-step `LW rd, imm(rs1)` loading element `i` from `wordsAt base ws ⋆ R`. -/
theorem pure_step_lw {d : MachineData 32} {tr : LeakTrace 32} {off sz : Nat}
    {rd rs1 : Reg} {imm : Int64} {base : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} {i : Nat} {Q : MachineStateCT 32 → Prop}
    (hlt : off + sz < 2 ^ 32) (hro : RodataInv d.dmem)
    (hfd : phaseBFetchDecodeFast off = some (sz, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * i))
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hal : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true)
    (hmem : d.dmem =⋆ wordsAt base ws ⋆ R)
    (hcont : Eventually byteStepCTPure Q
      ⟨⟨{ d with regs := d.regs.set rd ws[i] }, Int64.ofNat (off + sz)⟩,
        tr ++ [.fetch (BitVec.ofNat 32 off) sz,
               .load (base + BitVec.ofNat 32 (4 * i)) .W32]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  have hpc32 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth32 (by omega)
  have hnext := int64_ofNat_step hlt
  refine .step _ _ ⟨by simpa only [hpc32] using hpure,
    byteStepCTRo_fetch ((fetchDecode_phaseBTextImg_eq (by omega)).trans hfd) ?_⟩ (fun _ h => h)
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp,
    MachineData.setReg, MemExpr.eval, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass,
    Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, List.cons_append, List.nil_append]
  rw [hpc32, hnext, haddr, load_wordsAt_sep hi hfit hal hmem]
  dsimp only [Kraken.Effects.All]
  exact ⟨hro, by simpa only [BitVec.signExtend_eq, List.append_assoc, List.cons_append,
    List.nil_append] using hcont⟩

/-- Single-step `SW rs2, imm(rs1)` storing `d.regs.get rs2` into element `i` of
`wordsAt base ws ⋆ R`. -/
theorem pure_step_sw {d : MachineData 32} {tr : LeakTrace 32} {off sz : Nat}
    {rs2 rs1 : Reg} {imm : Int64} {base : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} {i : Nat} {Q : MachineStateCT 32 → Prop}
    (hlt : off + sz < 2 ^ 32)
    (hfd : phaseBFetchDecodeFast off = some (sz, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * i))
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hal : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true)
    (hmem : d.dmem =⋆ wordsAt base ws ⋆ R)
    (hcont : ∀ dm', (dm' =⋆ wordsAt base (ws.set i (d.regs.get rs2)) ⋆ R) →
      RodataInv dm' ∧
      Eventually byteStepCTPure Q
        ⟨⟨{ d with dmem := dm' }, Int64.ofNat (off + sz)⟩,
          tr ++ [.fetch (BitVec.ofNat 32 off) sz,
                 .store (base + BitVec.ofNat 32 (4 * i)) .W32]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  have hpc32 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth32 (by omega)
  have hnext := int64_ofNat_step hlt
  refine .step _ _ ⟨by simpa only [hpc32] using hpure,
    byteStepCTRo_fetch ((fetchDecode_phaseBTextImg_eq (by omega)).trans hfd) ?_⟩ (fun _ h => h)
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp,
    MemExpr.eval, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass,
    Config.rv32imc, Config.bits, Xlen.bits, List.cons_append, List.nil_append]
  rw [hpc32, hnext, haddr]
  refine store_wordsAt_sep_cont hi hfit hal hmem fun dm' hdm' => ?_
  dsimp only [Kraken.Effects.All]
  have ⟨hro', hc⟩ := hcont dm' hdm'
  exact ⟨hro', by simpa only [BitVec.setWidth_eq, List.append_assoc, List.cons_append,
    List.nil_append] using hc⟩

/-- Single-step `JAL rd, imm` jumping to `tgt = off + imm` (`tgt % 2 = 0`). -/
theorem pure_step_jal {d : MachineData 32} {tr : LeakTrace 32} {off sz tgt : Nat}
    {rd : Reg} {imm : Int64} {Q : MachineStateCT 32 → Prop}
    (hlt : off + sz < 2 ^ 32) (hro : RodataInv d.dmem)
    (hfd : phaseBFetchDecodeFast off = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (htgt : ((Int64.ofNat off + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt)
    (htgtLt : tgt < 2 ^ 32) (htgtEv : tgt % 2 = 0)
    (hcont : Eventually byteStepCTPure Q
      ⟨⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (off + sz)) }, Int64.ofNat tgt⟩,
        tr ++ [.fetch (BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  have hpc32 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth32 (by omega)
  have hnext := int64_ofNat_step hlt
  have hlink : (Int64.ofNat (off + sz)).toBitVec.setWidth 32 = BitVec.ofNat 32 (off + sz) :=
    int64_ofNat_setWidth32 hlt
  have htgt64 := int64_ofBitVec_zeroExtend_ofNat htgtLt
  have hmod2 : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htgtLt]
    exact htgtEv
  refine .step _ _ ⟨by simpa only [hpc32] using hpure,
    byteStepCTRo_fetch ((fetchDecode_phaseBTextImg_eq (by omega)).trans hfd) ?_⟩ (fun _ h => h)
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp,
    MachineData.setReg, ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass,
    Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  simp only [hpc32, hnext, hlink, htgt, hmod2, ↓reduceIte, Kraken.Effects.All, htgt64]
  exact ⟨hro, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcont⟩

/-- Single-step `JALR .x0, rs1, 0` (`ret`, `jr t2`, `jr x26`) jumping to `tgt = d.regs.get rs1`. -/
theorem pure_step_jr {d : MachineData 32} {tr : LeakTrace 32} {off sz : Nat}
    {rs1 : Reg} {tgt : BitVec 32} {Q : MachineStateCT 32 → Prop}
    (hlt : off + sz < 2 ^ 32) (hro : RodataInv d.dmem)
    (hfd : phaseBFetchDecodeFast off = some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (htgt : d.regs.get rs1 = tgt) (hev : tgt.toNat % 2 = 0)
    (hcont : Eventually byteStepCTPure Q
      ⟨⟨d, Int64.ofBitVec (tgt.zeroExtend 64)⟩,
        tr ++ [.fetch (BitVec.ofNat 32 off) sz, .jalr tgt]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  have hpc32 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth32 (by omega)
  have hzero : ((0 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
  have hal : (tgt + 0#32) &&& ~~~1#32 = tgt := by
    rw [BitVec.add_zero]
    wnf_omega
  have hsw : (Int64.ofBitVec (tgt.zeroExtend 64)).toBitVec.setWidth 32 = tgt := by wnf_omega
  have hset0 : ∀ v, d.regs.set .x0 v = d.regs := fun _ => rfl
  refine .step _ _ ⟨by simpa only [hpc32] using hpure,
    byteStepCTRo_fetch ((fetchDecode_phaseBTextImg_eq (by omega)).trans hfd) ?_⟩ (fun _ h => h)
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp,
    MachineData.setReg, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass,
    Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  simp only [hpc32, htgt, hzero, hal, hsw, hev, hset0, ↓reduceIte, Kraken.Effects.All]
  exact ⟨hro, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcont⟩

/-- Single-step conditional branch (`BEQ`/`BNE`/`BLT`/`BGE`) with explicit `taken : Bool`. -/
theorem pure_step_branch {d : MachineData 32} {tr : LeakTrace 32} {off sz tgt : Nat}
    {op : Operation} {imm : Int64} {taken : Bool} {Q : MachineStateCT 32 → Prop}
    (hlt : off + sz < 2 ^ 32) (hro : RodataInv d.dmem)
    (hfd : phaseBFetchDecodeFast off = some (sz, ⟨op⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (hop : ∃ r1 r2,
      (op = .BEQ r1 r2 (.int64 imm) ∧ taken = (d.regs.get r1 == d.regs.get r2)) ∨
      (op = .BNE r1 r2 (.int64 imm) ∧ taken = (d.regs.get r1 != d.regs.get r2)) ∨
      (op = .BLT r1 r2 (.int64 imm) ∧ taken = (d.regs.get r1).slt (d.regs.get r2)) ∨
      (op = .BGE r1 r2 (.int64 imm) ∧ taken = !(d.regs.get r1).slt (d.regs.get r2)))
    (htgt : taken = true →
      ((Int64.ofNat off + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt ∧
      tgt < 2 ^ 32 ∧ tgt % 2 = 0)
    (hcont : Eventually byteStepCTPure Q
      ⟨⟨d, Int64.ofNat (if taken then tgt else off + sz)⟩,
        tr ++ [.fetch (BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  have hpc32 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth32 (by omega)
  have hnext := int64_ofNat_step hlt
  refine .step _ _ ⟨by simpa only [hpc32] using hpure,
    byteStepCTRo_fetch ((fetchDecode_phaseBTextImg_eq (by omega)).trans hfd) ?_⟩ (fun _ h => h)
  rcases hop with ⟨r1, r2, ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩ <;>
  · dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp,
      ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, List.cons_append, List.nil_append]
    rw [hpc32, hnext, ← ht]
    cases htk : taken
    · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      exact ⟨hro, by simpa only [htk, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append] using hcont⟩
    · have ⟨ht1, ht2, ht3⟩ := htgt htk
      have htgt64 := int64_ofBitVec_zeroExtend_ofNat ht2
      have hmod2 : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht2]
        exact ht3
      simp only [↓reduceIte, ht1, hmod2, Kraken.Effects.All, htgt64]
      exact ⟨hro, by simpa only [htk, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append] using hcont⟩

/-! ## 4. `rvMulh` / `rvMulhsu` / `rvMulhu` Exact Bridges to `Math.lean` -/

theorem rvMulhu_eq_extract (a b : BitVec 32) :
    rvMulhu a b = (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32 := by
  unfold rvMulhu
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : a.toNat ≤ 2 ^ 32 - 1)
      (by omega : b.toNat ≤ 2 ^ 32 - 1)) (by decide)
  have h64 : (a.zeroExtend 64 * b.zeroExtend 64).toNat = a.toNat * b.toNat := by
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hprod]
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, h64]

theorem rvMulhsu_eq_extract (s u : BitVec 32) :
    rvMulhsu s u = (s.signExtend 64 * u.zeroExtend 64).extractLsb' 32 32 := by
  unfold rvMulhsu
  have hm := bv32_mul_mulhsu_exact s u
  have hs0 := s.le_toInt
  have hs1 := s.toInt_lt
  have hu := u.isLt
  have hlo := (s * u).isLt
  have hdiv : ((s.signExtend 64 * u.zeroExtend 64).extractLsb' 32 32).toInt =
      (s.toInt * (u.toNat : Int)) / (2 ^ 32 : Int) := by omega
  apply BitVec.eq_of_toInt_eq
  rw [hdiv]

theorem rvMulh_eq_extract (s t : BitVec 32) :
    rvMulh s t = (s.signExtend 64 * t.signExtend 64).extractLsb' 32 32 := by
  unfold rvMulh
  have hm := bv32_mul_mulh_exact s t
  have hs0 := s.le_toInt
  have hs1 := s.toInt_lt
  have ht0 := t.le_toInt
  have ht1 := t.toInt_lt
  have hlo := (s * t).isLt
  have hdiv : ((s.signExtend 64 * t.signExtend 64).extractLsb' 32 32).toInt =
      (s.toInt * t.toInt) / (2 ^ 32 : Int) := by omega
  apply BitVec.eq_of_toInt_eq
  rw [hdiv]

/-- Alternate carry-order 2-term unsigned-limb MAC (matching `sg_update_fg_pair`: adds `cin` first,
then `v * y`). -/
theorem signed_mac2_u_alt_exact (u v x y cin : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcin : cin.toInt.natAbs ≤ 2 ^ 30) :
    let p1 := u * x
    let h1 := rvMulhsu u x
    let lo1 := p1 + cin
    let c1 : BitVec 32 := if lo1.ult cin then 1#32 else 0#32
    let acc1 := cin.sshiftRight 31 + h1 + c1
    let p2 := v * y
    let h2 := rvMulhsu v y
    let lo2 := lo1 + p2
    let c2 : BitVec 32 := if lo2.ult p2 then 1#32 else 0#32
    let cout := acc1 + h2 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) + cin.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract]
  have hm := signed_mac2_u_step_exact u v x y cin huv hcin
  dsimp only at hm
  have hlo : u * x + cin + v * y = u * x + v * y + cin := by ac_rfl
  have hc :
      (cin.sshiftRight 31 + (u.signExtend 64 * x.zeroExtend 64).extractLsb' 32 32 +
        (if (u * x + cin).ult cin then 1#32 else 0#32) +
        (v.signExtend 64 * y.zeroExtend 64).extractLsb' 32 32 +
        (if (u * x + cin + v * y).ult (v * y) then 1#32 else 0#32)) =
      (cin.sshiftRight 31 +
        ((u.signExtend 64 * x.zeroExtend 64).extractLsb' 32 32 +
         (v.signExtend 64 * y.zeroExtend 64).extractLsb' 32 32) +
        (if (u * x + v * y).ult (v * y) then 1#32 else 0#32) +
        (if (u * x + v * y + cin).ult cin then 1#32 else 0#32)) := by
    have hcar :
        ((if (u * x + cin).ult cin then 1#32 else 0#32) +
         (if (u * x + cin + v * y).ult (v * y) then 1#32 else 0#32)) =
        ((if (u * x + v * y).ult (v * y) then 1#32 else 0#32) +
         (if (u * x + v * y + cin).ult cin then 1#32 else 0#32)) := by
      have ha1 := u32_add_carry_spec cin (u * x)
      have ha2 := u32_add_carry_spec (v * y) (u * x + cin)
      have hb1 := u32_add_carry_spec (v * y) (u * x)
      have hb2 := u32_add_carry_spec cin (u * x + v * y)
      rw [BitVec.add_comm cin (u * x)] at ha1
      rw [BitVec.add_comm (v * y) (u * x + cin)] at ha2
      rw [BitVec.add_comm (v * y) (u * x)] at hb1
      rw [BitVec.add_comm cin (u * x + v * y)] at hb2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add]
      have hloN : (u * x + cin + v * y).toNat = (u * x + v * y + cin).toNat :=
        congrArg BitVec.toNat hlo
      have hsum : (if (u * x + cin).ult cin then 1#32 else 0#32).toNat +
          (if (u * x + cin + v * y).ult (v * y) then 1#32 else 0#32).toNat =
          (if (u * x + v * y).ult (v * y) then 1#32 else 0#32).toNat +
          (if (u * x + v * y + cin).ult cin then 1#32 else 0#32).toNat := by omega
      rw [hsum]
    have hrew : ∀ a b c d e : BitVec 32, a + b + c + d + e = a + (b + d) + (c + e) := by
      intros
      ac_rfl
    have hrew2 : ∀ a b c d : BitVec 32, a + b + c + d = a + b + (c + d) := by
      intros
      ac_rfl
    rw [hrew, hrew2, hcar]
  rw [hc, hlo]
  exact hm

/-- Alternate carry-order 2-term signed-top-limb MAC (matching `sg_update_fg_pair`). -/
theorem signed_mac2_s_alt_exact (u v x y cin : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcin : cin.toInt.natAbs ≤ 2 ^ 30) :
    let p1 := u * x
    let h1 := rvMulh u x
    let lo1 := p1 + cin
    let c1 : BitVec 32 := if lo1.ult cin then 1#32 else 0#32
    let acc1 := cin.sshiftRight 31 + h1 + c1
    let p2 := v * y
    let h2 := rvMulh v y
    let lo2 := lo1 + p2
    let c2 : BitVec 32 := if lo2.ult p2 then 1#32 else 0#32
    let cout := acc1 + h2 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      u.toInt * x.toInt + v.toInt * y.toInt + cin.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 29 + 1 := by
  dsimp only
  rw [rvMulh_eq_extract, rvMulh_eq_extract]
  have hm := signed_mac2_s_step_exact u v x y cin huv hcin
  dsimp only at hm
  have hlo : u * x + cin + v * y = u * x + v * y + cin := by ac_rfl
  have hc :
      (cin.sshiftRight 31 + (u.signExtend 64 * x.signExtend 64).extractLsb' 32 32 +
        (if (u * x + cin).ult cin then 1#32 else 0#32) +
        (v.signExtend 64 * y.signExtend 64).extractLsb' 32 32 +
        (if (u * x + cin + v * y).ult (v * y) then 1#32 else 0#32)) =
      (cin.sshiftRight 31 +
        ((u.signExtend 64 * x.signExtend 64).extractLsb' 32 32 +
         (v.signExtend 64 * y.signExtend 64).extractLsb' 32 32) +
        (if (u * x + v * y).ult (v * y) then 1#32 else 0#32) +
        (if (u * x + v * y + cin).ult cin then 1#32 else 0#32)) := by
    have hcar :
        ((if (u * x + cin).ult cin then 1#32 else 0#32) +
         (if (u * x + cin + v * y).ult (v * y) then 1#32 else 0#32)) =
        ((if (u * x + v * y).ult (v * y) then 1#32 else 0#32) +
         (if (u * x + v * y + cin).ult cin then 1#32 else 0#32)) := by
      have ha1 := u32_add_carry_spec cin (u * x)
      have ha2 := u32_add_carry_spec (v * y) (u * x + cin)
      have hb1 := u32_add_carry_spec (v * y) (u * x)
      have hb2 := u32_add_carry_spec cin (u * x + v * y)
      rw [BitVec.add_comm cin (u * x)] at ha1
      rw [BitVec.add_comm (v * y) (u * x + cin)] at ha2
      rw [BitVec.add_comm (v * y) (u * x)] at hb1
      rw [BitVec.add_comm cin (u * x + v * y)] at hb2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add]
      have hloN : (u * x + cin + v * y).toNat = (u * x + v * y + cin).toNat :=
        congrArg BitVec.toNat hlo
      have hsum : (if (u * x + cin).ult cin then 1#32 else 0#32).toNat +
          (if (u * x + cin + v * y).ult (v * y) then 1#32 else 0#32).toNat =
          (if (u * x + v * y).ult (v * y) then 1#32 else 0#32).toNat +
          (if (u * x + v * y + cin).ult cin then 1#32 else 0#32).toNat := by omega
      rw [hsum]
    have hrew : ∀ a b c d e : BitVec 32, a + b + c + d + e = a + (b + d) + (c + e) := by
      intros
      ac_rfl
    have hrew2 : ∀ a b c d : BitVec 32, a + b + c + d = a + b + (c + d) := by
      intros
      ac_rfl
    rw [hrew, hrew2, hcar]
  rw [hc, hlo]
  exact hm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
