/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Image
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Instruction-Boundary CT Bridge, `PhaseBExec` & BIO-IO Rules (`P256.PhaseB.Bridge`)

Connects `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) proofs directly on the full `.text` image
`phaseBTextImg` (`0x0000..0x0ecc`) into `SeqCore.CoreIoExec` + intermediate `PhaseBImemLoaded` +
`CoreRefines.StepPrecondStream` (`PhaseBExec`), alongside the 4 clean `BioIsa.Clean` BIO-IO
single-step rules used by `p256_1core_phase_b_ecdsa`:
- `phaseB_cmv_fifoPop` (`c.mv rd, x16..x19`)
- `phaseB_cmv_fifoPush` (`c.mv x16..x19, rs`, supporting both `rs < 16` and `rs = x27`)
- `phaseB_add_fifoPop` (`add rd, rs1, x16`)
- `phaseB_cmv_clkRead` (`c.mv rd, x31`)
- `phaseB_halt_trap` (`0x0000` at `0x0eca`)

Every IO rule preserves `BioKrakenRelScratch 0 phaseBTextImg 0#32` with UNCHANGED `dmem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `PhaseBExec` (`CoreIoExec` + `PhaseBImemLoaded` + `StepPrecondStream`) -/

/-- Strong sequential execution judgment for Core 0 running `p256_1core_phase_b_ecdsa`:
bundles `CoreIoExec` with intermediate `PhaseBImemLoaded` preservation at every step `0..n`
and `CoreRefines.StepPrecondStream` at every pre-step state `0..n-1` (for the 1,202-FF
`qPicoRv32` lift). Zero Kraken types in its definition. -/
structure PhaseBExec (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) : Prop where
  io : CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs
  imem_all : ∀ k, k ≤ clks.length →
    PhaseBImemLoaded (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems
  precond_all : ∀ k, k < clks.length → ∀ env : BioCoreEnv,
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    StepPrecondStream 0 ck shk env
  extMem_all : ∀ k, k ≤ clks.length →
    (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.extMem = sh₀.extMem
  status_all : ∀ (k : Nat) (hk : k < clks.length),
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    (stepCore 0 ck shk { clkCount := clks[k] }).2.2 =
      if (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take (k + 1)))).1.trapped
      then .trapped else .stepped

theorem PhaseBExec.refl (c : BioCoreState) (sh : BioSharedState)
    (him : PhaseBImemLoaded sh.imems) : PhaseBExec c sh [] c sh [] [] := by
  refine ⟨CoreIoExec.refl 0 c sh, ?_, (fun _ hk => nomatch hk), ?_, (fun _ hk => nomatch hk)⟩
  · intro k hk
    cases k with
    | zero => exact him
    | succ _ => simp at hk
  · intro k hk
    cases k with
    | zero => rfl
    | succ _ => simp at hk

theorem PhaseBExec.trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clks₁ clks₂ : List (BitVec 30)} {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : PhaseBExec c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁)
    (h₂ : PhaseBExec c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂) :
    PhaseBExec c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun a b => by
    simp [nonQuantumEnvs]
  have hExt1 : sh₁.extMem = sh₀.extMem := by
    have h := h₁.extMem_all clks₁.length (Nat.le_refl _)
    rw [List.take_length, h₁.io.run_eq] at h
    exact h
  refine ⟨h₁.io.trans h₂.io, fun k hk => ?_, fun k hk env => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hle : k ≤ clks₁.length
    · rw [List.take_append_of_le_length hle]
      exact h₁.imem_all k hle
    · rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact h₂.imem_all (k - clks₁.length) (by
        simp at hk
        omega)
  · by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h₁.precond_all k hlt env
    · rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact h₂.precond_all (k - clks₁.length) (by
        simp at hk
        omega) env
  · by_cases hle : k ≤ clks₁.length
    · rw [List.take_append_of_le_length hle]
      exact h₁.extMem_all k hle
    · rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact (h₂.extMem_all (k - clks₁.length) (by
        simp at hk
        omega)).trans hExt1
  · by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
        List.take_append_of_le_length (by omega : k + 1 ≤ clks₁.length),
        List.getElem_append_left hlt]
      exact h₁.status_all k hlt
    · have hle1 : clks₁.length ≤ k := by omega
      have hle2 : clks₁.length ≤ k + 1 := by omega
      have hk2 : k - clks₁.length < clks₂.length := by
        simp at hk
        omega
      have hsub : k + 1 - clks₁.length = (k - clks₁.length) + 1 := by omega
      rw [List.take_append, List.take_of_length_le hle1,
        List.take_append, List.take_of_length_le hle2, hsub,
        List.getElem_append_right hle1, hEnvApp, hEnvApp,
        bioCoreSteps_append, bioCoreSteps_append, h₁.io.run_eq]
      exact h₂.status_all (k - clks₁.length) hk2

theorem PhaseBExec.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clk : BitVec 30} {ops : List BioIoOp}
    (hio : CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc])
    (him0 : PhaseBImemLoaded sh₀.imems)
    (him1 : PhaseBImemLoaded sh₁.imems)
    (hpre : ∀ env : BioCoreEnv, StepPrecondStream 0 c₀ sh₀ env)
    (hst : (stepCore 0 c₀ sh₀ { clkCount := clk }).2.2 =
      if c₁.trapped then .trapped else .stepped) :
    PhaseBExec c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc] :=
  ⟨hio,
   fun k hk => by
     cases k with
     | zero => exact him0
     | succ m =>
       have hm : m = 0 := by
         simp at hk
         omega
       subst hm
       have hrun := hio.run_eq
       simpa [List.take] using (congrArg Prod.snd hrun).symm ▸ him1,
   fun k hk env => by
     have hk0 : k = 0 := by
       simp at hk
       omega
     subst hk0
     exact hpre env,
   fun k hk => by
     cases k with
     | zero => rfl
     | succ m =>
       have hm : m = 0 := by
         simp at hk
         omega
       subst hm
       have hrun := hio.run_eq
       have hext : sh₁.extMem = sh₀.extMem := by
         have hc := hio.comm_eq.2.2.2.1
         have hApply : ∀ ops' (s : BioSharedState), (applyBioIoOps s ops').extMem = s.extMem := by
           intro ops'
           induction ops' with
           | nil =>
             intro _
             rfl
           | cons op rest ih =>
             intro s
             rw [applyBioIoOps_cons, ih]
             cases op <;> rfl
         exact hc.trans (hApply ops sh₀)
       simpa [List.take] using (congrArg Prod.snd hrun).symm ▸ hext,
   fun k hk => by
     have hk0 : k = 0 := by
       simp at hk
       omega
     subst hk0
     have hrun := hio.run_eq
     have hc1 : (stepCore 0 c₀ sh₀ { clkCount := clk }).1 = c₁ := by
       simpa [nonQuantumEnvs, bioCoreSteps] using congrArg Prod.fst hrun
     simp only [List.take, nonQuantumEnvs, List.map_nil, List.map_cons, bioCoreSteps,
       List.getElem_cons_zero]
     rw [hc1]
     exact hst⟩

/-! ## 2. Static `PhaseB` Fetch, Purity & `StepPrecondStream` Certificates -/

/-- Exact `picoLatchedWord` value at even byte address `off < 0x0efc`
(`O(94)` via `phaseBHalfFast`). -/
def phaseBLatchedAt (off : Nat) : BitVec 32 :=
  let lo := phaseBHalfFast (off / 2)
  if off % 4 ≥ 2 && lo.extractLsb' 0 2 != 3#2 then 0#16 ++ lo else phaseBFetch32Fast (off / 2)

/-- Decidable check of `NoQuantaRdWord` on a concrete 32-bit word. -/
noncomputable def checkNoQuantaWord (m : BitVec 32) : Bool :=
  let dec := picoDecodeAll m
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

theorem noQuantaRdWord_of_check {m : BitVec 32} (h : checkNoQuantaWord m = true) :
    NoQuantaRdWord m := by
  unfold checkNoQuantaWord at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h

/-- Decidable check that `phaseBTextImg` at even `pc` decodes to a pure RV32E+C+Zmmul+`{x26,x27}`
BIO instruction AND satisfies static `NoQuantaRdAt` on `pc + sz` and any branch target! -/
noncomputable def checkPureAndPrecondAtPc (pc : BitVec 32) : Bool :=
  let off := pc.toNat
  (off % 2 == 0) && (off + 2 ≤ 0x0ecc) &&
  let lo := phaseBHalfFast (off / 2)
  let w32 := phaseBFetch32Fast (off / 2)
  match bioDecode lo w32 with
  | none => false
  | some d =>
    isPureRv32eScratchBioInstr d &&
    checkNoQuantaWord (phaseBLatchedAt (off + d.size)) &&
    (match d.instr.op with
     | .SW rs2 ⟨rs1, _⟩ | .SH rs2 ⟨rs1, _⟩ | .SB rs2 ⟨rs1, _⟩ =>
       decide (off + d.size + 4 < 0x0ecc) && (bioFifoRdMask d == 0#4) &&
       decide (d.raddr1 = rs1) && decide (d.raddr2 = rs2)
     | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
     | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
       let tgt := ((pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
       let nxt := off + d.size
       decide (tgt + 2 < 0x0efc) &&
       checkNoQuantaWord (phaseBLatchedAt tgt) &&
       (if tgt % 4 ≥ 2 then
         checkNoQuantaWord (0#16 ++ (phaseBWordFast (nxt / 4)).extractLsb' 16 16)
        else true)
     | _ => true)

/-- Read-only `.rodata` invariant on `Kraken.Mem 32` (`wordsAt 0x0ecc#32 phaseBRodataWords`). -/
def RodataInv (dm : Mem 32) : Prop :=
  ∃ R : Mem 32 → Prop, dm =⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R

/-- Single-step `CTByteSem` (`CtProfile.bao1x`) on `phaseBTextImg` maintaining `RodataInv`. -/
def byteStepCTRo (st : MachineStateCT 32) (Q : MachineStateCT 32 → Prop) : Prop :=
  byteStepCT Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 st
    (fun st' => RodataInv st'.ms.data.dmem ∧ Q st')

theorem eventually_byteStepCT_of_ro {st : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (h : Eventually byteStepCTRo Q st) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32) Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s midP hstep _ ih =>
    exact .step s (fun st' => RodataInv st'.ms.data.dmem ∧ midP st') hstep
      (fun st' ⟨_, hm⟩ => ih st' hm)

private theorem byteStepCT_fetch_gen {img : ByteArray} {d : MachineData 32} {pc : Int64}
    {tr : LeakTrace 32} {sz : Nat} {ins : Instr} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img 0#32 pc = some (sz, ins))
    (hcont : execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, pc⟩, tr⟩ sz ins Q) :
    byteStepCT Config.rv32imc CtProfile.bao1x img 0#32 ⟨⟨d, pc⟩, tr⟩ Q := by
  unfold byteStepCT byteStepDelta
  rw [hfd]
  unfold byteStep1 stepB
  unfold fetchDecode at hfd
  by_cases hin : pcInImage 0#32 img.size pc
  · simp only [hin, ↓reduceIte] at hfd ⊢
    by_cases hal : pc.toUInt64.toNat % Config.rv32imc.ialign = 0
    · simp only [hal, ↓reduceIte] at hfd ⊢
      by_cases h2 : pc.toUInt64.toNat - (0#32 : BitVec 32).toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hfd ⊢
        by_cases h32 : ((readU16LE img (pc.toUInt64.toNat -
          (0#32 : BitVec 32).toNat)).extractLsb' 0 2 == 3#2) = true
        · simp only [h32, ↓reduceIte] at hfd ⊢
          by_cases h4 : pc.toUInt64.toNat - (0#32 : BitVec 32).toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte, Config.rv32imc, Config.hasExt32] at hfd ⊢
            cases hdec : decode32 .RV32
                (readU32LE img (pc.toUInt64.toNat - (0#32 : BitVec 32).toNat)) with
            | none =>
              rw [hdec] at hfd
              cases hfd
            | some ins' =>
              rw [hdec] at hfd
              cases hfd
              exact hcont
          · simp only [h4, ↓reduceIte] at hfd
            cases hfd
        · simp only [h32, Bool.false_eq_true, ↓reduceIte, Config.rv32imc] at hfd ⊢
          cases hdec : decode16 .RV32
              (readU16LE img (pc.toUInt64.toNat - (0#32 : BitVec 32).toNat)) with
          | none =>
            rw [hdec] at hfd
            cases hfd
          | some ins' =>
            rw [hdec] at hfd
            cases hfd
            exact hcont
      · simp only [h2, ↓reduceIte] at hfd
        cases hfd
    · simp only [hal, ↓reduceIte] at hfd
      cases hfd
  · simp only [hin, ↓reduceIte] at hfd
    cases hfd

/-- Single-step fetch rule for `byteStepCTRo`. -/
theorem byteStepCTRo_fetch {d : MachineData 32} {pc : Int64} {tr : LeakTrace 32}
    {sz : Nat} {ins : Instr} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc phaseBTextImg 0#32 pc = some (sz, ins))
    (hcont : execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, pc⟩, tr⟩ sz ins
      (fun st' => RodataInv st'.ms.data.dmem ∧ Q st')) :
    byteStepCTRo ⟨⟨d, pc⟩, tr⟩ Q :=
  byteStepCT_fetch_gen hfd hcont

/-- Helper to lift a single `byteStepCT` step whose continuation preserves `RodataInv` into
`Eventually byteStepCTRo`. -/
theorem byteStepCTRo_fetch_step {d : MachineData 32} {pc : Int64} {tr : LeakTrace 32}
    {sz : Nat} {ins : Instr} {post : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc phaseBTextImg 0#32 pc = some (sz, ins))
    (hcont : execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, pc⟩, tr⟩ sz ins
      (fun st' => RodataInv st'.ms.data.dmem ∧ Eventually byteStepCTRo post st')) :
    Eventually byteStepCTRo post ⟨⟨d, pc⟩, tr⟩ :=
  Eventually.step _ _ (byteStepCTRo_fetch hfd hcont) (fun _ h => h)

/-- Single-step `byteStepCTRo` macro for register/load/branch instructions (automatically threads
`hro : RodataInv dm`). -/
macro "kstep_ro " ins:term:max " with " hro:term:max : tactic =>
  `(tactic|
    (first
      | refine byteStepCTRo_fetch_step (sz := 4) (ins := $ins) (by decide) ?_
      | refine byteStepCTRo_fetch_step (sz := 2) (ins := $ins) (by decide) ?_
     kstep_bct_norm
     refine ⟨$hro, ?_⟩))

/-- Check that a decoded straight-line block contains zero store instructions (`SB`/`SH`/`SW`). -/
def isNoStoreBlock : List (Nat × Instr) → Bool
  | [] => true
  | (_, ⟨.SB _ _⟩) :: _ | (_, ⟨.SH _ _⟩) :: _ | (_, ⟨.SW _ _⟩) :: _ => false
  | _ :: rest => isNoStoreBlock rest

/-- Reflective straight-line block theorem for `Eventually byteStepCTRo` over store-free blocks
(preserves `dmem` and `RodataInv` across the entire block in ONE theorem call!). -/
theorem straightLineBlockRo_sound {st : MachineStateCT 32} {block : List (Nat × Instr)}
    {Q : MachineStateCT 32 → Prop}
    (hro : RodataInv st.ms.data.dmem)
    (hchk : checkStraightLineBlock Config.rv32imc phaseBTextImg 0#32 st.ms.pc block = true)
    (hexec : execStraightLineCT Config.rv32imc CtProfile.bao1x st block
      (fun st' => st'.ms.data.dmem = st.ms.data.dmem ∧ Q st'))
    (hns : ∀ (sz : Nat) (ins : Instr) (s : MachineStateCT 32) (P : MachineStateCT 32 → Prop),
      (sz, ins) ∈ block →
      execDecodedCT Config.rv32imc CtProfile.bao1x s sz ins P →
      execDecodedCT Config.rv32imc CtProfile.bao1x s sz ins
        (fun s' => s'.ms.data.dmem = s.ms.data.dmem ∧ P s')) :
    Eventually byteStepCTRo Q st := by
  induction block generalizing st with
  | nil => exact .done st hexec.2
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    rcases st with ⟨⟨d, pc⟩, tr⟩
    simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
    dsimp only [execStraightLineCT] at hexec
    have hex' := hns sz ins ⟨⟨d, pc⟩, tr⟩ _ (List.mem_cons_self ..) hexec
    refine byteStepCTRo_fetch_step hchk.1 ?_
    refine effects_all_mono (fun ms' ⟨hdm, hpc, hrest⟩ => ?_) _ hex'
    have hro' : RodataInv ms'.data.dmem := hdm.symm ▸ hro
    refine ⟨hro', ih hro' (hpc ▸ hchk.2) ?_ (fun sz' ins' s P hm =>
      hns sz' ins' s P (List.mem_cons_of_mem _ hm))⟩
    rw [hdm]
    exact hrest

/-- Prove the `hns` side condition automatically for any store-free block
(`isNoStoreBlock = true`). -/
theorem noStore_execDecodedCT_preserves_dmem {sz : Nat} {ins : Instr} {s : MachineStateCT 32}
    {P : MachineStateCT 32 → Prop}
    (hns : isNoStoreBlock [(sz, ins)] = true)
    (h : execDecodedCT Config.rv32imc CtProfile.bao1x s sz ins P) :
    execDecodedCT Config.rv32imc CtProfile.bao1x s sz ins
      (fun s' => s'.ms.data.dmem = s.ms.data.dmem ∧ P s') := by
  have hReqAll : ∀ {ctor : Std.Rco (Fin (2 ^ 32 + 1)) → (Unit → Effects 32) → Effects 32}
      {a n : BitVec 32} {k : Unit → Effects 32} {post : MachineState 32 → Prop},
      (∀ sp c, (ctor sp c).All post = (c ()).All post) →
      (Kraken.require_access ctor a n k).All post = (k ()).All post := by
    intro ctor a n k post hc
    unfold Kraken.require_access
    dsimp only
    split
    · exact hc _ _
    · rw [hc, hc]
  have hLoad : ∀ {mw : MemWidth} {addr : BitVec 32} {ret : mw.type → MachineData 32 → Effects 32}
      {post : MachineState 32 → Prop},
      (∀ v, (ret v s.ms.data).All post →
        (ret v s.ms.data).All (fun ms' => ms'.data.dmem = s.ms.data.dmem ∧ post ms')) →
      (MachineData.load s.ms.data addr mw ret).All post →
      (MachineData.load s.ms.data addr mw ret).All
        (fun ms' => ms'.data.dmem = s.ms.data.dmem ∧ post ms') := by
    intro mw addr ret post hret hld
    unfold MachineData.load at hld ⊢
    by_cases hal : (!isAligned mw addr) = true
    · simp only [hal, ↓reduceIte] at hld ⊢
      exact hld.elim
    · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hld ⊢
      rw [hReqAll (ctor := Kraken.Effects.require_read_access) (fun _ _ => rfl)] at hld ⊢
      cases hmem : Mem.loadInt s.ms.data.dmem addr mw.bytes with
      | none =>
        rw [hmem] at hld
        exact hld.elim
      | some v =>
        rw [hmem] at hld
        exact hret _ hld
  have hIte : ∀ {c : Prop} [Decidable c] {e1 e2 : Effects 32}
      {P1 P2 : MachineState 32 → Prop},
      (e1.All P1 → e1.All P2) → (e2.All P1 → e2.All P2) →
      (if c then e1 else e2).All P1 → (if c then e1 else e2).All P2 := by
    intro c _ e1 e2 P1 P2 h1 h2 hite
    by_cases hc : c
    · rw [ite_eq_left hc] at hite ⊢
      exact h1 hite
    · rw [ite_eq_right hc] at hite ⊢
      exact h2 hite
  have hJump : ∀ {tgt : Int64} {d' : MachineData 32} {P1 : MachineState 32 → Prop},
      d'.dmem = s.ms.data.dmem →
      (let tgtWord := tgt.toBitVec.setWidth 32
       if tgtWord.toNat % 2 = 0 then
         Kraken.Effects.done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
       else Kraken.Effects.gp_unaligned tgtWord 2).All P1 →
      (let tgtWord := tgt.toBitVec.setWidth 32
       if tgtWord.toNat % 2 = 0 then
         Kraken.Effects.done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
       else Kraken.Effects.gp_unaligned tgtWord 2).All
        (fun ms' => ms'.data.dmem = s.ms.data.dmem ∧ P1 ms') := by
    intro tgt d' P1 hdm
    exact hIte (fun hm => ⟨hdm, hm⟩) (fun hm => hm.elim)
  rcases ins with ⟨op⟩
  unfold execDecodedCT execDecoded Instr.interp Operation.interp at h ⊢
  dsimp only [Kraken.Effects.All, Config.rv32imc, Config.ialign, Config.bits, Xlen.bits] at h ⊢
  cases op with
  | SB _ _ | SH _ _ | SW _ _ => simp [isNoStoreBlock] at hns
  | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
    dsimp only at h ⊢
    exact hLoad (fun _ hm => ⟨rfl, hm⟩) h
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    exact hIte (hJump rfl) (fun hm => ⟨rfl, hm⟩) h
  | JAL _ _ | JALR _ _ _ =>
    exact hJump rfl h
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    dsimp only [MachineData.setReg] at h ⊢
    cases hsh : decide (shamt < 32)
    · simp only [hsh, Kraken.Effects.All] at h
    · simp only [hsh, Kraken.Effects.All] at h ⊢
      exact ⟨trivial, h⟩
  | LUI _ _ | AUIPC _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ =>
    dsimp only [Kraken.Effects.All, MachineData.setReg] at h ⊢
    exact ⟨rfl, h⟩
  | _ =>
    dsimp only [Kraken.Effects.All] at h ⊢
    try exact ⟨rfl, h⟩
    try exact h.elim

/-- One-call store-free straight-line `byteStepCTRo` theorem! -/
theorem straightLineNoStoreRo_sound {st : MachineStateCT 32} {block : List (Nat × Instr)}
    {Q : MachineStateCT 32 → Prop}
    (hro : RodataInv st.ms.data.dmem)
    (hchk : checkStraightLineBlock Config.rv32imc phaseBTextImg 0#32 st.ms.pc block = true)
    (hns : isNoStoreBlock block = true)
    (hexec : execStraightLineCT Config.rv32imc CtProfile.bao1x st block
      (fun st' => st'.ms.data.dmem = st.ms.data.dmem ∧ Q st')) :
    Eventually byteStepCTRo Q st := by
  refine straightLineBlockRo_sound hro hchk hexec fun sz ins s P hm hex => ?_
  have h1 : isNoStoreBlock [(sz, ins)] = true := by
    clear hro hchk hexec hex s P
    induction block with
    | nil => cases hm
    | cons hd rest ih =>
      rcases hd with ⟨sz', ⟨op'⟩⟩
      cases op' with
      | SB _ _ | SH _ _ | SW _ _ => simp [isNoStoreBlock] at hns
      | _ =>
        rcases List.mem_cons.mp hm with hEq | hIn
        · cases hEq
          rfl
        · exact ih hns hIn
  exact noStore_execDecodedCT_preserves_dmem h1 hex

/-- Fast O(94)-per-instruction checker for `checkStraightLineBlock` on `phaseBTextImg`! -/
def checkPhaseBBlock (off : Nat) : List (Nat × Instr) → Bool
  | [] => true
  | (sz, ins) :: rest =>
    decide (off < 2 ^ 32) &&
    decide (phaseBFetchDecodeFast off = some (sz, ins)) &&
    checkPhaseBBlock (off + sz) rest

/-- Soundness of `checkPhaseBBlock`: lifts `by decide` directly to `checkStraightLineBlock` on
`phaseBTextImg` without ever unfolding `phaseBTextImg`! -/
theorem checkStraightLineBlock_phaseB_of_fast {off : Nat} {block : List (Nat × Instr)}
    (h : checkPhaseBBlock off block = true) :
    checkStraightLineBlock Config.rv32imc phaseBTextImg 0#32 (Int64.ofNat off) block = true := by
  induction block generalizing off with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [checkPhaseBBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hlt, hfd⟩, hrest⟩
    have hfd' : fetchDecode Config.rv32imc phaseBTextImg 0#32 (Int64.ofNat off) =
        some (sz, ins) := (fetchDecode_phaseBTextImg_eq hlt).trans hfd
    have hsz : sz = 2 ∨ sz = 4 := by
      unfold phaseBFetchDecodeFast at hfd
      dsimp only at hfd
      split at hfd
      · split at hfd
        · split at hfd
          · cases h32 : decode32 .RV32 (phaseBFetch32Fast (off / 2)) <;>
              (rw [h32] at hfd
               cases hfd)
            exact Or.inr rfl
          · cases hfd
        · cases h16 : decode16 .RV32 (phaseBHalfFast (off / 2)) <;>
            (rw [h16] at hfd
             cases hfd)
          exact Or.inl rfl
      · cases hfd
    have hltNext : off + sz < 2 ^ 32 := by
      unfold phaseBFetchDecodeFast at hfd
      split at hfd
      · rename_i hc
        omega
      · cases hfd
    have hnextEq : Int64.ofBitVec ((((Int64.ofNat off).toBitVec.setWidth 32) +
        BitVec.ofNat 32 sz).zeroExtend 64) = Int64.ofNat (off + sz) := by
      unfold Int64.ofNat
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      change ((off % 2 ^ 64 % 2 ^ 32 + sz % 2 ^ 32) % 2 ^ 32) % 2 ^ 64 = (off + sz) % 2 ^ 64
      have hszLt : sz < 2 ^ 32 := by rcases hsz with rfl | rfl <;> decide
      omega
    simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq, Config.rv32imc,
      Config.bits, Xlen.bits]
    exact ⟨hfd', hnextEq ▸ ih hrest⟩

/-- Fast single-step `byteStepCTRo` macro using `fetchDecode_phaseBTextImg_eq` (`< 1ms`). -/
macro "kstep_ro_fast " ins:term:max " with " hro:term:max : tactic =>
  `(tactic|
    (first
      | refine byteStepCTRo_fetch_step (sz := 4) (ins := $ins)
          ((fetchDecode_phaseBTextImg_eq (by decide)).trans (by decide)) ?_
      | refine byteStepCTRo_fetch_step (sz := 2) (ins := $ins)
          ((fetchDecode_phaseBTextImg_eq (by decide)).trans (by decide)) ?_
     kstep_bct_norm
     refine ⟨$hro, ?_⟩))

/-! ## 3. Lifting `Eventually byteStepCTRo` Directly into `PhaseBExec` -/

private theorem bioReadWord32_phaseB_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (hoff : off < 0x0efc) :
    bioReadWord32 0 sh (BitVec.ofNat 32 off) = phaseBWordFast (off / 4) := by
  have hidx : off / 4 < 959 := by omega
  have htop : ((BitVec.ofNat 32 off &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop, ← phaseBWordFast_eq_imem him hidx]
  apply congrArg (sh.imems.get 0).readWord
  have h1 : ((BitVec.ofNat 32 off) &&& ~~~3#32).toNat = 4 * (off / 4) := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

private theorem bioFetchHalf_phaseB_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (heven : off % 2 = 0) (hoff : off < 0x0efc) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 off) = phaseBHalfFast (off / 2) := by
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_phaseB_eq him hoff]
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = decide (off % 4 ≥ 2) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
    by_cases h : off % 4 ≥ 2 <;> simp [h] <;> omega
  rw [hb1, ← phaseBWordFast_extract_half heven]
  by_cases h : off % 4 < 2
  · have h2 : ¬ off % 4 ≥ 2 := by omega
    simp [h, h2]
  · have h2 : off % 4 ≥ 2 := by omega
    simp [h, h2]

private theorem bioFetchWord32_phaseB_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (heven : off % 2 = 0) (hoff : off + 2 < 0x0efc) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 off) = phaseBFetch32Fast (off / 2) := by
  unfold bioFetchWord32 phaseBFetch32Fast
  have hdiv : (off + 2) / 2 = off / 2 + 1 := by omega
  rw [show BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) by
      apply BitVec.eq_of_toNat_eq
      simp,
    show bioReadHalf 0 sh (BitVec.ofNat 32 (off + 2)) =
      bioFetchHalf 0 sh (BitVec.ofNat 32 (off + 2)) from rfl,
    show bioReadHalf 0 sh (BitVec.ofNat 32 off) =
      bioFetchHalf 0 sh (BitVec.ofNat 32 off) from rfl,
    bioFetchHalf_phaseB_eq him (by omega) hoff,
    bioFetchHalf_phaseB_eq him heven (by omega), hdiv]

private theorem picoLatchedWord_phaseB_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (heven : off % 2 = 0) (hoff : off + 2 < 0x0efc) :
    picoLatchedWord 0 sh (BitVec.ofNat 32 off) = phaseBLatchedAt off := by
  unfold picoLatchedWord phaseBLatchedAt
  dsimp only
  rw [bioFetchHalf_phaseB_eq him heven (by omega), bioFetchWord32_phaseB_eq him heven hoff]
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = decide (off % 4 ≥ 2) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
    by_cases h : off % 4 ≥ 2 <;> simp [h] <;> omega
  rw [hb1]
  by_cases h : off % 4 ≥ 2 <;> simp [h]

private theorem bioWriteMasked_local_preserves_low {sh : BioSharedState} {addr wdata : BitVec 32}
    {strb : BitVec 4} {lo : BitVec 32}
    (haddr : 0x0ecc ≤ addr.toNat ∧ addr.toNat < 0x1000) (hlo : lo.toNat < 0x0ecc) :
    bioReadWord32 0 (bioWriteMasked 0 sh addr wdata strb) lo = bioReadWord32 0 sh lo := by
  have hrA : routeAddr sh.filter addr = .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := by
    unfold routeAddr
    have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    dsimp only
    rw [htop]
    rfl
  have hrL : routeAddr sh.filter lo = .localRam ((lo &&& ~~~3#32).extractLsb' 2 10) := by
    unfold routeAddr
    have htop : ((lo &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    dsimp only
    rw [htop]
    rfl
  have hne : ((addr &&& ~~~3#32).extractLsb' 2 10) ≠ ((lo &&& ~~~3#32).extractLsb' 2 10) := by
    intro h
    have hn := congrArg BitVec.toNat h
    have h1 : ((addr &&& ~~~3#32).extractLsb' 2 10).toNat = addr.toNat / 4 := by wnf_omega
    have h2 : ((lo &&& ~~~3#32).extractLsb' 2 10).toNat = lo.toNat / 4 := by wnf_omega
    omega
  unfold bioReadWord32 bioWriteMasked
  rw [hrA]
  dsimp only
  rw [hrL]
  dsimp only
  rw [Vec4.get_set_same]
  unfold WordMem.writeMasked
  split
  · rfl
  · exact WordMem.readWord_writeWord_ne _ hne _

private theorem phaseBImemLoaded_of_rel_ro {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hro : RodataInv ks.data.dmem) : PhaseBImemLoaded sh.imems := by
  rcases hro with ⟨R, hsep⟩
  have hroWords : readBioWords 0 sh 0x0ecc#32 12 = phaseBRodataWords := by
    simpa [phaseBRodataWords_len] using
      bioMemAgrees_readBioWords_sep (cid := 0) (sh := sh) (dmem := ks.data.dmem)
        (ws := phaseBRodataWords) (baseAddr := 0x0ecc#32) (R := R)
        (by decide) (by decide) hrel.memEq hsep
  exact phaseBImemLoaded_of_code_and_rodata hrel.codeEq hroWords

private theorem bioCoreGpioIrrel_of_pure {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel 0 c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop := ((Bool.and_eq_true _ _).mp hpure).2
  have hNotGpio : ∀ r : Reg, isRv32eScratchReg r = true →
      r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := fun r hr => by
    cases r <;> first | exact absurd hr (by decide) | exact ⟨by decide, by decide, by decide, by
      decide, by decide⟩
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  have hdec' : bioDecode (bioFetchHalf 0 sh' (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh' (c.pc &&& ~~~1#32)) = some d := hdec
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 0 c sh' env hnt hnp hdec' hwf]
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  have hRdReg : ∀ r : Reg, r ≠ .x21 → readBioReg 0 c sh' env r = readBioReg 0 c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs 0 c sh' env d.instr.op = archEvalRegs 0 c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2
      rw [h2] at hop
      simp only [h1, h2, hRdReg r2 (hNotGpio r2 hop.2).1]
    · rename_i r1
      rw [h1] at hop
      simp only [h1, h2, hRdReg r1 (hNotGpio r1 hop.1.2).1]
    · rename_i r1 r2
      rw [h1, h2] at hop
      simp only [h1, h2, hRdReg r1 (hNotGpio r1 hop.1.2).1, hRdReg r2 (hNotGpio r2 hop.2).1]
  have hWr : ∀ s a w strb,
      bioWriteMasked 0 { s with gpio := g } a w strb =
        { bioWriteMasked 0 s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects 0 { s with gpio := g } eff =
      (evalBioEffects 0 s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hDp : ∀ s er pc op sz rd?,
      execBioDatapathOp 0 { s with gpio := g } er pc op sz rd? =
        (execBioDatapathOp 0 s er pc op sz rd?).map fun p =>
          (p.1, p.2.1, { p.2.2 with gpio := g }) := fun s er pc op sz rd? => by
    simp only [execBioDatapathOp, hEff]
    cases evalBioEffects 0 s _ <;> try rfl
    cases op <;> simp [execMisalignedFallback, bioReadHalf, bioReadWord32, bioWriteHalf,
      bioWriteWord32, hWr]
  have hDw : ∀ s rd w, (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
      applyDeviceWrite c { s with gpio := g } rd w =
        ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ rd _ h => by cases rd <;> first | rfl | grind
  have hCw : ∀ s rd, checkWriteBlock { s with gpio := g } env rd = checkWriteBlock s env rd :=
    fun _ rd => by cases rd <;> rfl
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c sh' d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c sh' d.instr.op = checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos sh' (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 0 c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hRdOpt : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata
      simp only [Option.map]
      rw [hRdOpt] at hop
      rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata (hNotGpio rd hop.1.1)]
      | some _ =>
        dsimp only
        split <;> rfl

private def EffectsLocalStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
      EffectsLocalStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v dm, EffectsLocalStores (ret v dm)
  | .nonmem_store _ addr _ ret => addr.toNat < 0x1000 ∧ ∀ dm, EffectsLocalStores (ret dm)
  | _ => True

private theorem evalBioEffects_extMem_of_local {sh sh' : BioSharedState}
    {ms' : MachineState 32} {eff : Kraken.RISCV.Effects 32}
    (hloc : EffectsLocalStores eff)
    (hev : evalBioEffects 0 sh eff = some (ms', sh')) :
    sh'.extMem = sh.extMem := by
  have hWrExt : ∀ (s : BioSharedState) (a w : BitVec 32) (strb : BitVec 4),
      a.toNat < 0x1000 → (bioWriteMasked 0 s a w strb).extMem = s.extMem := by
    intro s a w strb ha
    unfold bioWriteMasked routeAddr
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    dsimp only
    rw [htop]
    rfl
  induction eff generalizing sh with
  | done st =>
    simp only [evalBioEffects, Option.some.injEq, Prod.mk.injEq] at hev
    exact congrArg BioSharedState.extMem hev.2.symm
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hloc hev
  | nonmem_load _ _ _ _ ih => exact ih _ _ (hloc _ _) hev
  | nonmem_store _ addr val _ ih =>
    rcases hloc with ⟨ha, hret⟩
    simp only [evalBioEffects] at hev
    split at hev
    · exact (ih _ (hret _) hev).trans (hWrExt _ _ _ _ ha)
    · split at hev
      · unfold bioWriteHalf at hev
        split at hev <;> exact (ih _ (hret _) hev).trans (hWrExt _ _ _ _ ha)
      · exact (ih _ (hret _) hev).trans (hWrExt _ _ _ _ ha)
  | _ => simp [evalBioEffects] at hev

private theorem phaseB_step_precond_of_checked
    {core : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    (him : PhaseBImemLoaded sh.imems)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hchk : checkPureAndPrecondAtPc core.pc = true)
    (hdec : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d)
    (hStoreAddr : ∀ (rs2 : Reg) (dst : MemExpr) (env : BioCoreEnv),
      (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
      letI : Kraken.Labels := ⟨fun _ => none⟩
      let pStep : Std.Rco Int64 :=
        ⟨Int64.ofBitVec (core.pc.zeroExtend 64),
          Int64.ofBitVec ((core.pc + BitVec.ofNat 32 d.size).zeroExtend 64)⟩
      let a := dst.eval (archEvalRegs 0 core sh env d.instr.op) pStep
      0x0ecc ≤ a.toNat ∧ a.toNat < 0x1000) :
    ∀ env : BioCoreEnv, StepPrecondStream 0 core sh env := by
  unfold checkPureAndPrecondAtPc at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hev, h2⟩, hdecChk⟩
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by wnf_omega
  have hpcEq : core.pc = BitVec.ofNat 32 core.pc.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have hfh : bioFetchHalf 0 sh core.pc = phaseBHalfFast (core.pc.toNat / 2) := by
    conv =>
      lhs
      rw [hpcEq]
    exact bioFetchHalf_phaseB_eq him hev (by omega)
  have hfw : bioFetchWord32 0 sh core.pc = phaseBFetch32Fast (core.pc.toNat / 2) := by
    conv =>
      lhs
      rw [hpcEq]
    exact bioFetchWord32_phaseB_eq him hev (by omega)
  have hd : bioDecode (phaseBHalfFast (core.pc.toNat / 2))
      (phaseBFetch32Fast (core.pc.toNat / 2)) = some d := by
    rw [← hfh, ← hfw]
    exact hdec
  rw [hd] at hdecChk
  simp only [Bool.and_eq_true] at hdecChk
  rcases hdecChk with ⟨⟨hpure, hnqNext⟩, hOpChk⟩
  have href := bioWellFormedInstr_implies_refinable (isPureRv32eScratchBioInstr_implies_wellFormed
    hpure)
  have hsz : d.size = 2 ∨ d.size = 4 := (bioDecode_spec hdec).2.2.1
  intro env
  unfold StepPrecondStream StepPrecond
  dsimp only
  rw [hnt, hnp, hpcAl, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hNextEq : core.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (core.pc.toNat + d.size) := by
    apply BitVec.eq_of_toNat_eq
    simp
  have hNqNext : NoQuantaRdAt 0 sh (core.pc + BitVec.ofNat 32 d.size) := by
    unfold NoQuantaRdAt
    rw [hNextEq, picoLatchedWord_phaseB_eq him (by omega) (by omega)]
    exact noQuantaRdWord_of_check hnqNext
  refine ⟨⟨href, hNqNext, ?_⟩, ?_⟩
  · intro k rs1 rs2 imm64 hstOp
    have hPureStore : d.instr.op = .SB rs2 ⟨rs1, imm64⟩ ∨
        d.instr.op = .SH rs2 ⟨rs1, imm64⟩ ∨ d.instr.op = .SW rs2 ⟨rs1, imm64⟩ := by
      cases k <;> simp [PicoStoreKind.toOp] at hstOp <;> simp [hstOp]
    have hA := hStoreAddr rs2 ⟨rs1, imm64⟩ env hPureStore
    have hA' : 0x0ecc ≤ ((archEvalRegs 0 core sh env d.instr.op).get rs1 +
          imm64.toBitVec.setWidth 32).toNat ∧
        ((archEvalRegs 0 core sh env d.instr.op).get rs1 +
          imm64.toBitVec.setWidth 32).toNat < 0x1000 := by
      simpa [MemExpr.eval, ConstExpr.interp!] using hA
    have hStChk : core.pc.toNat + d.size + 4 < 0x0ecc ∧
        bioFifoRdMask d = 0#4 ∧ d.raddr1 = rs1 ∧ d.raddr2 = rs2 := by
      rcases hPureStore with h | h | h <;>
        (rw [h] at hOpChk
         simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOpChk
         exact ⟨hOpChk.1.1.1, hOpChk.1.1.2, hOpChk.1.2, hOpChk.2⟩)
    have hEvalEq : (buildKrakenEvalRegs 0 core sh env d).get rs1 =
        (archEvalRegs 0 core sh env d.instr.op).get rs1 := by
      have hsrc : opSrcRegs d.instr.op = (some rs1, some rs2) := by
        rcases hPureStore with h | h | h <;> simp [h, opSrcRegs]
      unfold buildKrakenEvalRegs archEvalRegs
      rw [hsrc, hStChk.2.2.1, hStChk.2.2.2]
    have hLow4 : core.pc.toNat + d.size + 4 < 0x0ecc := hStChk.1
    have hSh1 : popMaskedFifos sh (bioFifoRdMask d) = sh := by
      rw [hStChk.2.1]
      cases sh
      rfl
    rw [hSh1, hEvalEq]
    have hNextLt0 : (core.pc + BitVec.ofNat 32 d.size).toNat < 0x0ecc := by
      rw [hNextEq, BitVec.toNat_ofNat]
      omega
    have hNextLt2 : (core.pc + BitVec.ofNat 32 d.size + 2#32).toNat < 0x0ecc := by
      rw [hNextEq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hNextLt4 : (core.pc + BitVec.ofNat 32 d.size + 4#32).toNat < 0x0ecc := by
      rw [hNextEq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    cases k with
    | sb =>
      exact ⟨bioWriteMasked_local_preserves_low hA' hNextLt0,
        bioWriteMasked_local_preserves_low hA' hNextLt2,
        bioWriteMasked_local_preserves_low hA' hNextLt4⟩
    | sh =>
      unfold bioWriteHalf
      split <;>
        exact ⟨bioWriteMasked_local_preserves_low hA' hNextLt0,
          bioWriteMasked_local_preserves_low hA' hNextLt2,
          bioWriteMasked_local_preserves_low hA' hNextLt4⟩
    | sw =>
      exact ⟨bioWriteMasked_local_preserves_low hA' hNextLt0,
        bioWriteMasked_local_preserves_low hA' hNextLt2,
        bioWriteMasked_local_preserves_low hA' hNextLt4⟩
  · intro k rs1 rs2 imm64 hbrOp _
    have hBr : d.instr.op = .BEQ rs1 rs2 (.int64 imm64) ∨
        d.instr.op = .BNE rs1 rs2 (.int64 imm64) ∨
        d.instr.op = .BLT rs1 rs2 (.int64 imm64) ∨
        d.instr.op = .BGE rs1 rs2 (.int64 imm64) ∨
        d.instr.op = .BLTU rs1 rs2 (.int64 imm64) ∨
        d.instr.op = .BGEU rs1 rs2 (.int64 imm64) := by
      cases k <;> simp [PicoBranchKind.toOp] at hbrOp <;> simp [hbrOp]
    have hBrChk :
        let tgt := ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat
        let nxt := core.pc.toNat + d.size
        tgt + 2 < 0x0efc ∧
        checkNoQuantaWord (phaseBLatchedAt tgt) = true ∧
        (if tgt % 4 ≥ 2 then
          checkNoQuantaWord (0#16 ++ (phaseBWordFast (nxt / 4)).extractLsb' 16 16) = true
         else True) := by
      rcases hBr with h | h | h | h | h | h <;>
        (rw [h] at hOpChk
         simp only [Bool.and_eq_true, decide_eq_true_eq] at hOpChk
         refine ⟨hOpChk.1.1, hOpChk.1.2, ?_⟩
         split
         · rename_i hc
           simpa only [hc, ↓reduceIte] using hOpChk.2
         · trivial)
    let tgtPc := (core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32
    have htEv : tgtPc.toNat % 2 = 0 := by
      dsimp [tgtPc]
      wnf_omega
    have htEq : tgtPc = BitVec.ofNat 32 tgtPc.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    refine ⟨?_, fun hb1 => ?_⟩
    · unfold NoQuantaRdAt
      change NoQuantaRdWord (picoLatchedWord 0 sh tgtPc)
      rw [htEq, picoLatchedWord_phaseB_eq him htEv hBrChk.1]
      exact noQuantaRdWord_of_check hBrChk.2.1
    · have hge2 : ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 4 ≥ 2 := by
        change tgtPc.getLsbD 1 = true at hb1
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb1
        dsimp only [tgtPc] at hb1
        omega
      have hbr2 := hBrChk.2.2
      simp only [hge2, ↓reduceIte] at hbr2
      rw [hNextEq, bioReadWord32_phaseB_eq him (by omega)]
      exact noQuantaRdWord_of_check hbr2

private theorem phaseB_step_extMem_and_precond
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hlocal : BioLocalSramDom ks.data.dmem)
    (hro : RodataInv ks.data.dmem)
    (hchk : checkPureAndPrecondAtPc core.pc = true)
    (hin : pcInImage 0#32 phaseBTextImg.size ks.pc)
    (hstep : byteStep1 Config.rv32imc phaseBTextImg 0#32 ks Q) :
    (match bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) with
     | some d => isPureRv32eScratchBioInstr d = true | none => False) ∧
    (stepCore 0 core sh {}).2.1.extMem = sh.extMem ∧
    (∀ env : BioCoreEnv, StepPrecondStream 0 core sh env) := by
  have him := phaseBImemLoaded_of_rel_ro hrel hro
  have hchk0 := hchk
  unfold checkPureAndPrecondAtPc at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hev, h2⟩, hdecChk⟩
  have hpcNat : core.pc = BitVec.ofNat 32 core.pc.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by
    have := hrel.pcEven
    wnf_omega
  have hfh : bioFetchHalf 0 sh core.pc = phaseBHalfFast (core.pc.toNat / 2) := by
    conv =>
      lhs
      rw [hpcNat]
    exact bioFetchHalf_phaseB_eq him hev (by omega)
  have hfw : bioFetchWord32 0 sh core.pc = phaseBFetch32Fast (core.pc.toNat / 2) := by
    conv =>
      lhs
      rw [hpcNat]
    exact bioFetchWord32_phaseB_eq him hev (by omega)
  cases hd : bioDecode (phaseBHalfFast (core.pc.toNat / 2))
      (phaseBFetch32Fast (core.pc.toNat / 2)) with
  | none =>
    rw [hd] at hdecChk
    cases hdecChk
  | some d =>
    rw [hd] at hdecChk
    simp only [Bool.and_eq_true] at hdecChk
    rcases hdecChk with ⟨⟨hpure, _⟩, _⟩
    have hdec : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d := by
      rw [hfh, hfw, hd]
    have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
    have hsz : d.size = 2 ∨ d.size = 4 := (bioDecode_spec hdec).2.2.1
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    letI : Kraken.Labels := ⟨fun _ => none⟩
    let pStep : Std.Rco Int64 :=
      ⟨Int64.ofBitVec (core.pc.zeroExtend 64),
        Int64.ofBitVec ((core.pc + BitVec.ofNat 32 d.size).zeroExtend 64)⟩
    have hStoreAddr : ∀ (rs2 : Reg) (dst : MemExpr) (env : BioCoreEnv),
        (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
        let a := dst.eval (archEvalRegs 0 core sh env d.instr.op) pStep
        0x0ecc ≤ a.toNat ∧ a.toNat < 0x1000 := by
      intro rs2 dst env hst
      obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
      obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
      have hpcU : ks.pc.toUInt64.toNat = core.pc.toNat := by
        rw [hrel.pcEq]
        wnf_omega
      have hmatch : d.instr = ins ∧ d.size = sz := by
        have hksPc : ks.pc = Int64.ofNat core.pc.toNat := by
          rw [hrel.pcEq]
          unfold Int64.ofNat
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (Nat.lt_trans core.pc.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
        rw [hksPc, fetchDecode_phaseBTextImg_eq core.pc.isLt] at hfd
        unfold phaseBFetchDecodeFast at hfd
        simp only [hev, h2, and_self, ↓reduceIte] at hfd
        by_cases h32 : ((phaseBHalfFast (core.pc.toNat / 2)).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hfd
          by_cases h4' : core.pc.toNat + 4 ≤ 0x0ecc
          · rw [ite_eq_left h4'] at hfd
            unfold bioDecode at hd
            rw [ite_eq_left h32] at hd
            cases h32d : decode32 .RV32 (phaseBFetch32Fast (core.pc.toNat / 2)) with
            | none =>
              rw [h32d] at hfd
              cases hfd
            | some i0 =>
              rw [h32d] at hfd hd
              cases hfd
              simp only at hd
              split at hd
              · cases hd
              · cases hd
                exact ⟨rfl, rfl⟩
          · rw [ite_eq_right h4'] at hfd
            cases hfd
        · rw [ite_eq_right h32] at hfd
          unfold bioDecode at hd
          rw [ite_eq_right h32] at hd
          cases h16d : decode16 .RV32 (phaseBHalfFast (core.pc.toNat / 2)) with
          | none =>
            rw [h16d] at hfd
            cases hfd
          | some i0 =>
            rw [h16d] at hfd hd
            cases hfd
            simp only at hd
            split at hd
            · cases hd
            · cases hd
              exact ⟨rfl, rfl⟩
      have hbaseSc : isRv32eScratchReg dst.base = true := by
        have hop := ((Bool.and_eq_true _ _).mp hpure).2
        rcases hst with h | h | h <;>
          (rw [h] at hop
           unfold opUsesOnlyRv32eScratchRegs at hop
           simp only [opSrcRegs, Bool.and_eq_true] at hop
           exact hop.1.2)
      have hReadSc : ∀ r : Reg, isRv32eScratchReg r = true →
          readBioReg 0 core sh env r = ks.data.regs.get r := fun r hr => by
        by_cases h16 : r.toNat < 16
        · have hrg : readBioReg 0 core sh env r = core.regs.get r := by
            cases r <;> first | rfl | exact absurd h16 (by decide)
          rw [hrg]
          exact (hrel.regsEq r h16).symm
        · cases r with
          | x26 => exact hrel.x26Eq.symm
          | x27 => exact hrel.x27Eq.symm
          | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
      have hbaseEq : (archEvalRegs 0 core sh env d.instr.op).get dst.base =
          ks.data.regs.get dst.base := by
        have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
          rcases hst with h | h | h <;> simp [h, opSrcRegs]
        unfold archEvalRegs
        rw [hsrc]
        dsimp only
        by_cases heq : rs2 = dst.base
        · subst heq
          by_cases h16 : dst.base.toNat ≥ 16
          · have hne0 : dst.base ≠ .x0 := fun h => by
              rw [h] at h16
              exact absurd h16 (by decide)
            rw [ite_eq_left h16, ite_eq_left h16, RegFile.get_set_same _ hne0,
              hReadSc dst.base hbaseSc]
          · rw [ite_eq_right h16, ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega),
              (hrel.regsEq dst.base (by omega)).symm]
        · by_cases h16_2 : rs2.toNat ≥ 16
          · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq]
            by_cases h16_1 : dst.base.toNat ≥ 16
            · have hne0 : dst.base ≠ .x0 := fun h => by
                rw [h] at h16_1
                exact absurd h16_1 (by decide)
              rw [ite_eq_left h16_1, RegFile.get_set_same _ hne0, hReadSc dst.base hbaseSc]
            · rw [ite_eq_right h16_1, BioRegs.toRegFile_get_lt16 _ (by omega),
                (hrel.regsEq dst.base (by omega)).symm]
          · rw [ite_eq_right h16_2]
            by_cases h16_1 : dst.base.toNat ≥ 16
            · have hne0 : dst.base ≠ .x0 := fun h => by
                rw [h] at h16_1
                exact absurd h16_1 (by decide)
              rw [ite_eq_left h16_1, RegFile.get_set_same _ hne0, hReadSc dst.base hbaseSc]
            · rw [ite_eq_right h16_1, BioRegs.toRegFile_get_lt16 _ (by omega),
                (hrel.regsEq dst.base (by omega)).symm]
      have hpcSetW : ks.pc.toBitVec.setWidth 32 = core.pc := by
        rw [hrel.pcEq]
        wnf_omega
      have hpEq : (⟨ks.pc, Int64.ofBitVec
          ((ks.pc.toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64)⟩ : Std.Rco Int64) =
          pStep := by
        dsimp only [pStep]
        rw [hpcSetW, hrel.pcEq, ← hmatch.2]
      have hmemAddr : dst.eval ks.data.regs pStep ∈ ks.data.dmem := by
        have hexec' : effectsReach ks' (execDecoded Config.rv32imc ks sz d.instr .done) :=
          hmatch.1 ▸ hexec
        unfold execDecoded Instr.interp at hexec'
        dsimp only [Config.bits, Xlen.bits] at hexec'
        rw [hpEq] at hexec'
        have hreq : ∀ {ctor a n k},
            (∀ sp c, effectsReach ks' (ctor sp c) → effectsReach ks' (c ())) →
            effectsReach ks' (Kraken.require_access ctor a n k) → effectsReach ks' (k ()) := by
          intro ctor a n k hctor h
          unfold Kraken.require_access at h
          dsimp only at h
          split at h
          · exact hctor _ _ h
          · exact hctor _ _ (hctor _ _ h)
        have hloadMem : ∀ {dm : Mem 32} {a : BitVec 32} {n : Nat} {v : Int}, 0 < n →
            Mem.loadInt dm a n = some v → a ∈ dm := by
          intro dm a n v hn hl
          rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at hl
          rcases hl with ⟨bs, hbs, _⟩
          cases n with
          | zero => omega
          | succ m =>
            rw [List.range_succ_eq_map, List.map_cons, List.mapM_cons, id_eq,
              Option.bind_eq_bind] at hbs
            cases h0 : dm.get? (a + BitVec.ofNat 32 0) with
            | none =>
              rw [h0] at hbs
              cases hbs
            | some _ =>
              rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0
              exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
                rw [h0]
                rfl)
        rcases hst with h | h | h <;>
          (rw [h] at hexec'
           unfold effectsReach Operation.interp MachineData.store at hexec'
           dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec'
           split at hexec'
           · cases hexec'
           · have hex'' := hreq (ctor := Kraken.Effects.require_write_access) (fun _ _ h =>
             h) hexec'
             cases hld : Mem.loadInt ks.data.dmem _ _ with
             | none =>
               rw [hld] at hex''
               cases hex''
             | some _ => exact hloadMem (by decide) hld)
      have hdisj := hrel.codeDisj _ hmemAddr
      have hloc := hlocal _ hmemAddr
      rw [phaseBTextImg_size, BitVec.toNat_ofNat] at hdisj
      dsimp only [MemExpr.eval] at hmemAddr hdisj hloc ⊢
      rw [hbaseEq]
      omega
    have hext : (stepCore 0 core sh {}).2.1.extMem = sh.extMem := by
      rw [stepCore_eq_clean_of_wellFormed 0 core sh {} hrel.notTrapped hrel.noPending
        (by rwa [hpcAl]) hwf]
      unfold stepCoreCleanOp
      cases hrb : checkArchReadBlock core sh d.instr.op with
      | some _ => rfl
      | none =>
        dsimp only
        have hPop : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem := rfl
        have hWrExt : ∀ (s : BioSharedState) (a w : BitVec 32) (strb : BitVec 4),
            a.toNat < 0x1000 → (bioWriteMasked 0 s a w strb).extMem = s.extMem := by
          intro s a w strb ha
          unfold bioWriteMasked routeAddr
          have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
          dsimp only
          rw [htop]
          rfl
        have hDev : ∀ c' s' rd w, (applyDeviceWrite c' s' rd w).2.extMem = s'.extMem :=
          fun _ _ rd _ => by cases rd <;> rfl
        have hReqLocal : ∀ {ctor a n k}, EffectsLocalStores (k ()) →
            (∀ sp c, EffectsLocalStores (ctor sp c) = EffectsLocalStores (c ())) →
            EffectsLocalStores (Kraken.require_access ctor a n k) := by
          intro ctor a n k hk hc
          unfold Kraken.require_access
          dsimp only
          split <;> simp [hc, hk]
        have hNextAl : (core.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
            core.pc + BitVec.ofNat 32 d.size := by
          have := hrel.pcEven
          rcases hsz with hs | hs <;>
            (rw [hs]
             wnf_omega)
        have hDpExt : ∀ nextPc wbVal? shM,
            execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
              (archEvalRegs 0 core sh {} d.instr.op) (core.pc &&& ~~~1#32)
              d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
            shM.extMem = sh.extMem := by
          intro nextPc wbVal? shM hdp
          unfold execBioDatapathOp at hdp
          rw [hpcAl, hNextAl] at hdp
          dsimp only at hdp
          let s0 : Kraken.RISCV.MachineData 32 :=
            { regs := archEvalRegs 0 core sh {} d.instr.op, dmem := ∅, csrs := {} }
          let eff := Operation.interp Config.rv32imc d.instr.op pStep s0
            (fun d' => .done ⟨d', Int64.ofBitVec ((core.pc + BitVec.ofNat 32 d.size).zeroExtend
              64)⟩)
            (fun tgt d' =>
              let tgt32 : BitVec 32 := (tgt.toBitVec.setWidth 32) &&& ~~~1#32
              .done ⟨d', Int64.ofBitVec (tgt32.zeroExtend 64)⟩)
          have hStoreEff : ∀ (mw : MemWidth) (addr : BitVec 32) (v : mw.type)
              (ret : MachineData 32 → Kraken.RISCV.Effects 32),
              addr.toNat < 0x1000 → (∀ dm, EffectsLocalStores (ret dm)) →
              EffectsLocalStores (MachineData.store s0 addr v ret) := by
            intro mw addr v ret ha hret
            unfold MachineData.store
            split
            · trivial
            · refine hReqLocal ?_ (fun _ _ => rfl)
              cases Mem.loadInt s0.dmem addr mw.bytes with
              | some _ => exact hret _
              | none => exact ⟨ha, fun _ => hret _⟩
          have hLoadEff : ∀ (mw : MemWidth) (addr : BitVec 32)
              (ret : mw.type → MachineData 32 → Kraken.RISCV.Effects 32),
              (∀ v dm, EffectsLocalStores (ret v dm)) →
              EffectsLocalStores (MachineData.load s0 addr mw ret) := by
            intro mw addr ret hret
            unfold MachineData.load
            split
            · trivial
            · refine hReqLocal ?_ (fun _ _ => rfl)
              cases Mem.loadInt s0.dmem addr mw.bytes with
              | some _ => exact hret _ _
              | none => exact fun _ _ => hret _ _
          cases heff : evalBioEffects 0 (popMaskedFifos sh (archFifoRdMask d.instr.op)) eff with
          | some res =>
            change (match evalBioEffects 0 (popMaskedFifos sh (archFifoRdMask d.instr.op)) eff with
              | some (st', sh') => some (st'.pc.toBitVec.setWidth 32 &&& ~~~1#32,
                  (opArchRd d.instr.op).map (fun r =>
                    if isFenceOp d.instr.op = true then 0#32 else st'.data.regs.get r), sh')
              | none => execMisalignedFallback 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
                  (archEvalRegs 0 core sh {} d.instr.op) pStep
                  (core.pc + BitVec.ofNat 32 d.size) d.instr.op) =
              some (nextPc, wbVal?, shM) at hdp
            rw [heff] at hdp
            simp only [Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            have hEffLoc : EffectsLocalStores eff := by
              dsimp only [eff]
              cases hop : d.instr.op with
              | SB rs2 dst =>
                dsimp only [Operation.interp, Config.bits, Xlen.bits]
                exact hStoreEff .W8 _ _ _ (hStoreAddr rs2 dst {} (Or.inl hop)).2 (fun _ => trivial)
              | SH rs2 dst =>
                dsimp only [Operation.interp, Config.bits, Xlen.bits]
                exact hStoreEff .W16 _ _ _ (hStoreAddr rs2 dst {} (Or.inr (Or.inl hop))).2 (fun _ =>
                trivial)
              | SW rs2 dst =>
                dsimp only [Operation.interp, Config.bits, Xlen.bits]
                exact hStoreEff .W32 _ _ _ (hStoreAddr rs2 dst {} (Or.inr (Or.inr hop))).2 (fun _ =>
                trivial)
              | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
                dsimp only [Operation.interp, Config.bits, Xlen.bits]
                exact hLoadEff _ _ _ (fun _ _ => trivial)
              | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
              | JAL _ _ | JALR _ _ _ =>
                dsimp only [Operation.interp, Config.bits, Xlen.bits]
                try split
                all_goals trivial
              | _ =>
                dsimp only [Operation.interp, Config.bits, Xlen.bits]
                try trivial
                try (split <;> trivial)
            exact (evalBioEffects_extMem_of_local hEffLoc heff).trans hPop
          | none =>
            change (match evalBioEffects 0 (popMaskedFifos sh (archFifoRdMask d.instr.op)) eff with
              | some (st', sh') => some (st'.pc.toBitVec.setWidth 32 &&& ~~~1#32,
                  (opArchRd d.instr.op).map (fun r =>
                    if isFenceOp d.instr.op = true then 0#32 else st'.data.regs.get r), sh')
              | none => execMisalignedFallback 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
                  (archEvalRegs 0 core sh {} d.instr.op) pStep
                  (core.pc + BitVec.ofNat 32 d.size) d.instr.op) =
              some (nextPc, wbVal?, shM) at hdp
            rw [heff] at hdp
            cases hop : d.instr.op with
            | SH rs2 dst =>
              have hA := hop ▸ hStoreAddr rs2 dst {} (Or.inr (Or.inl hop))
              rw [hop] at hdp
              simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
              rcases hdp with ⟨_, _, rfl⟩
              unfold bioWriteHalf
              split <;> exact (hWrExt _ _ _ _ (by simpa [MemExpr.eval] using hA.2)).trans hPop
            | SW rs2 dst =>
              have hA := hop ▸ hStoreAddr rs2 dst {} (Or.inr (Or.inr hop))
              rw [hop] at hdp
              simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
              rcases hdp with ⟨_, _, rfl⟩
              exact (hWrExt _ _ _ _ (by simpa [MemExpr.eval] using hA.2)).trans hPop
            | LH _ _ | LHU _ _ | LW _ _ =>
              rw [hop] at hdp
              simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
              rcases hdp with ⟨_, _, rfl⟩
              exact hPop
            | _ =>
              rw [hop] at hdp
              simp [execMisalignedFallback] at hdp
        cases hdp : execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
            (archEvalRegs 0 core sh {} d.instr.op) (core.pc &&& ~~~1#32)
            d.instr.op d.size (opArchRd d.instr.op) with
        | none => rfl
        | some res =>
          rcases res with ⟨nextPc, wbVal?, shM⟩
          have hMeq := hDpExt nextPc wbVal? shM hdp
          cases opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
          dsimp only
          cases checkWriteBlock shM {} _ with
          | none =>
            dsimp only
            rw [hDev, hMeq]
          | some _ =>
            dsimp only
            split <;> first | exact hMeq | rfl
    exact ⟨(by
      rw [hdec]
      exact hpure), hext,
      phaseB_step_precond_of_checked him hrel.notTrapped hrel.noPending hchk0 hdec hStoreAddr⟩

private theorem eventually_byteStepCTRo_exists_final {st : MachineStateCT 32}
    {Q : MachineStateCT 32 → Prop} (h : Eventually byteStepCTRo Q st) :
    ∃ st' tail, Q st' ∧ st'.leak = st.leak ++ tail := by
  induction h with
  | done s hq => exact ⟨s, [], hq, (List.append_nil _).symm⟩
  | step s midP hstep _ ih =>
    dsimp only [byteStepCTRo] at hstep
    have h1 := (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x
      phaseBTextImg 0#32 s _).mp hstep
    obtain ⟨ms', _, hmid⟩ := byteStepRel_exists h1
    obtain ⟨st', tail, hq, hlk⟩ := ih ⟨ms', s.leak ++
      byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 s.ms⟩ hmid.2
    exact ⟨st', byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 s.ms ++ tail,
      hq, by rw [hlk, List.append_assoc]⟩

/-- **Master Instruction-Boundary `CTByteSem` (`CtProfile.bao1x`) → `PhaseBExec` Lifter:**
Lifts ANY `Eventually byteStepCTRo` derivation on the full `p256_1core_phase_b_ecdsa` `.text`
image (`phaseBTextImg`) whose fetched PCs pass `checkPureAndPrecondAtPc` directly into
`PhaseBExec` (bundling `CoreIoExec`, intermediate `PhaseBImemLoaded`, and `StepPrecondStream`),
preserving `BioKrakenRelScratch`, `RodataInv`, `BioLocalSramDom`, and `bioOffDmemPreserved`! -/
theorem phaseBExec_of_kraken_ct_ro
    {ra : Int64} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 phaseBTextImg 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hro₀ : RodataInv ks₀.data.dmem)
    (hPcsPure : ∀ pc ∈ fetchPcsOfLeak L, checkPureAndPrecondAtPc pc = true)
    (hev : Eventually byteStepCTRo
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        PhaseBExec core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' shared' ks' ∧
      RodataInv ks'.data.dmem ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem shared₀ shared' := by
  have haux : ∀ {st₀ : MachineStateCT 32} {Q : MachineStateCT 32 → Prop} {target : LeakTrace 32},
      Eventually byteStepCTRo Q st₀ →
      (∀ st', Q st' → st'.leak = target) →
      ∀ {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
        {tr Lrem : LeakTrace 32},
      st₀ = ⟨ks, tr⟩ →
      tr ++ Lrem = target →
      (∀ pc ∈ fetchPcsOfLeak Lrem, checkPureAndPrecondAtPc pc = true) →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 c sh ks →
      BioLocalSramDom ks.data.dmem →
      RodataInv ks.data.dmem →
      ∃ (L' : LeakTrace 32) (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
        (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L').length →
          PhaseBExec c sh clks c' sh' [] (fetchPcsOfLeak L')) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 c' sh' ks' ∧
        RodataInv ks'.data.dmem ∧
        Q ⟨ks', tr ++ L'⟩ ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
        bioOffDmemPreserved 0 ks.data.dmem sh sh' := by
    intro st₀ Q target hEv hQtarget
    induction hEv with
    | done st hq =>
      intro c sh ks tr Lrem hst _ _ hrel _ hro
      cases hst
      exact ⟨[], c, sh, ks,
        (fun clks hlen => by
          cases clks with
          | nil => exact PhaseBExec.refl c sh (phaseBImemLoaded_of_rel_ro hrel hro)
          | cons _ _ => cases hlen),
        hrel, hro, (by simpa using hq), fun _ => Iff.rfl,
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    | step st midP hstep hcont ih =>
      intro c sh ks tr Lrem hst htrL hPure hrel hloc hro
      cases hst
      dsimp only [byteStepCTRo] at hstep
      have hstep1 : byteStep1 Config.rv32imc phaseBTextImg 0#32 ks
          (fun ms' => RodataInv ms'.data.dmem ∧
            midP ⟨ms', tr ++ byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 ks⟩) :=
        (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x
          phaseBTextImg 0#32 ⟨ks, tr⟩ _).mp hstep
      by_cases hin : pcInImage 0#32 phaseBTextImg.size ks.pc
      · obtain ⟨msW, hr1, hmidW⟩ := byteStepRel_exists hstep1
        let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 ks
        have hΔpc : fetchPcsOfLeak Δ = [c.pc] := by
          rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel.pcEq]
          have : (Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec.setWidth 32 = c.pc := by wnf_omega
          rw [this]
        obtain ⟨stF, tail, hqF, hlkF⟩ :=
          eventually_byteStepCTRo_exists_final (hcont ⟨msW, tr ++ Δ⟩ hmidW.2)
        have hEqL : Lrem = Δ ++ tail := List.append_cancel_left (htrL.trans
          ((hQtarget stF hqF).symm.trans (by simpa [List.append_assoc] using hlkF)))
        have hstepPure : checkPureAndPrecondAtPc c.pc = true := by
          rw [hEqL, fetchPcsOfLeak_append, hΔpc] at hPure
          exact hPure c.pc (by simp)
        have hTailPure : ∀ pc ∈ fetchPcsOfLeak tail, checkPureAndPrecondAtPc pc = true := by
          intro pc hpc
          rw [hEqL, fetchPcsOfLeak_append] at hPure
          exact hPure pc (List.mem_append_right _ hpc)
        obtain ⟨hbio, hext, hpre⟩ :=
          phaseB_step_extMem_and_precond hrel hloc hro hstepPure hin hstep1
        have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel hin hstep1 hbio
        rcases hstRes : stepCore 0 c sh {} with ⟨c1, sh1, st1⟩
        dsimp only at hsim hext
        rw [hstRes] at hsim hext
        rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff,
          ks1, hdom1, hrel1, ⟨hro1, hmid1⟩⟩
        have hpcAl : c.pc &&& ~~~1#32 = c.pc := by
          have := hrel.pcEven
          wnf_omega
        have ⟨hirr, hnog⟩ : (∀ env, stepCore 0 c sh env = (c1, sh1, .stepped)) ∧
            BioCoreGpioIrrel 0 c sh := by
          cases hdec : bioDecode (bioFetchHalf 0 sh c.pc) (bioFetchWord32 0 sh c.pc) with
          | none =>
            rw [hdec] at hbio
            exact hbio.elim
          | some d =>
            rw [hdec] at hbio
            refine ⟨fun env => ?_,
              bioCoreGpioIrrel_of_pure hrel.notTrapped hrel.noPending (by rwa [hpcAl]) hbio⟩
            rw [← hstRes]
            exact stepCore_env_irrelevant_of_pureRv32eScratch 0 c sh env {}
              hrel.notTrapped hrel.noPending (by rwa [hpcAl]) hbio
        have hnoq : NoQuantumAccess 0 c sh :=
          noQuantumAccess_of_stepCore_nonQuantum 0 c sh 0#30
            (by
              rw [hirr]
              intro h
              cases h) (by
                rw [hirr]
                intro h
                cases h)
        have hloc1 : BioLocalSramDom ks1.data.dmem := fun a ha => hloc a ((hdom1 a).mp ha)
        obtain ⟨L', c', sh', ks', hEx, hrel', hro', hQ', hdom', hoff'⟩ :=
          ih ⟨ks1, tr ++ Δ⟩ hmid1 rfl (by simpa [List.append_assoc, hEqL] using htrL)
            hTailPure hrel1 hloc1 hro1
        refine ⟨Δ ++ L', c', sh', ks', fun clks hcl => ?_, hrel', hro',
          (by simpa [List.append_assoc] using hQ'),
          fun a => (hdom' a).trans (hdom1 a),
          ⟨fun a hna hf => (hoff'.1 a (fun h => hna ((hdom1 a).mp h)) (hflt ▸ hf)).trans
             (hoff.1 a hna hf),
           fun w hw => (hoff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.1 w hw),
           fun w hw => (hoff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans
             (hoff.2.2 w hw)⟩⟩
        rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
        cases clks with
        | nil => simp at hcl
        | cons clk rest =>
          have hIo1 : CoreIoExec 0 c sh [clk] c1 sh1 [] [c.pc] :=
            CoreIoExec.single (by
              rw [hirr]
              exact ⟨rfl, rfl⟩) hrel.notTrapped hnoq hnog
              ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp him
          have hPh1 : PhaseBExec c sh [clk] c1 sh1 [] [c.pc] :=
            PhaseBExec.single hIo1 (phaseBImemLoaded_of_rel_ro hrel hro)
              (phaseBImemLoaded_of_rel_ro hrel1 hro1) hpre
              (by
                rw [hirr, hrel1.notTrapped]
                rfl)
          simpa using hPh1.trans (hEx rest (by
            simp at hcl
            exact hcl))
      · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x phaseBTextImg 0#32 ks = [] := by
          unfold byteStepDelta fetchDecode
          simp [hin]
        have hmid : RodataInv ks.data.dmem ∧ midP ⟨ks, tr⟩ := by
          unfold byteStep1 stepB at hstep1
          simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
          exact hstep1
        exact ih ⟨ks, tr⟩ hmid.2 rfl htrL hPure hrel hloc hro
  obtain ⟨L', c', sh', ks', hEx, hrel', hro', ⟨hpc', hP', hLk⟩, hdom', hoff'⟩ :=
    haux hev (fun _ h => h.2.2) rfl rfl hPcsPure hrel₀ hlocal₀ hro₀
  have hLeq : L' = L := List.append_cancel_left hLk
  subst hLeq
  exact ⟨c', sh', ks', hEx, hrel', hro', hpc', hP', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
