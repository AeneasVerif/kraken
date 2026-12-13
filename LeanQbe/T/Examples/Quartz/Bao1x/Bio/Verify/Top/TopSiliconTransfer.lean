/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopDatasheetLift
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# L2/L6 Silicon Transfer Bridge for `11,849`-FF `qBioBdma`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer`)

Zero CEC / AIG / SAT / ARiSCA / QBE / solver imports (`<= std3`, zero `sorry`/`native_decide`/
`bv_decide`/`axiom`/`unsafe`).

Parameterized over any `BioSiliconStepEquiv` definitionally matching
`ZeroGapGeneric.QSeqSiliconStepEquiv qBioBdmaSiliconWrap pinPred projOut siliconStep rmap invBit`:
1. `bioSiliconStepEquiv_trace`: multi-cycle trace equivalence preserving `StatesRelated` across
   all `11,849` flip-flops and bit-identical `projOut` across all connected primary outputs.
2. `stepBioSiliconClosedLoop` / `runBioSiliconClosedLoop` / `bioSiliconClosedLoop_trace`:
   closed-loop bisimulation coupling `(siliconStep ⊗ BioRams4)` with `(qBioBdma ⊗ BioRams4)`
   across all four `1024 × 32` `bioram1kx32` instruction memories.
3. `bioSilicon_transfer_hyperproperty`: universal `I`-indexed `n`-trace property and hyperproperty
   transfer from `(qBioBdma ⊗ BioRams4)` to `(siliconStep ⊗ BioRams4)`.
4. `siliconStep_inherits_top_props` (6-clause legacy compatibility bundle) and
   `siliconStep_inherits_all_top_props` (`BioSiliconAllTopProps` named 11-field bundle): transfer
   every `TopDatasheetLift` and `TopImemLoadLift` theorem onto `siliconStep` with zero extra proof
   (including Clause #1's whitelist/gutter disjunctions, `qBioBdma_top_page_always_gutter`,
   `qBioBdma_sfr_config_bit6_bit7_quirk`, `stepBioBdmaClosedLoop_enSync_preserved`,
   `stepBioBdmaClosedLoop_imem_enabled_noninterference`,
   `stepBioBdmaClosedLoop_imem_disabled_program_load_and_readback`, `qBioBdma_sfr_cfginfo`,
   `qBioBdma_alias_page_eq`, `qBioBdma_irq_silicon_spec`, `qBioBdma_irq_silicon_bug_witness`, and
   `qBioBdma_disabled_cores_cannot_op_fifo`).
5. `bioSiliconStepEquiv_self_nonvacuous`: reflexive satisfiability witness instantiating
   `BioSiliconStepEquiv` with bit-packed `qBioBdmaSiliconWrap` and exercising all 11 fields of
   `siliconStep_inherits_all_top_props` under active clocks (`BioClockTicks.allActive`) plus
   `bioSilicon_transfer_hyperproperty` (checks definition satisfiability only; independent gate-
   level netlist equivalence lives in `BioZeroGapCore` / `BioLiveWholeBlock`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity

public section

/-! ## 1. `BioSiliconStepEquiv` & Multi-Cycle Trace Equivalence (`<= std3`) -/

/-- **BIO Silicon Single-Step Equivalence (`BioSiliconStepEquiv`):**
Definitionally matches `ZeroGapGeneric.QSeqSiliconStepEquiv qBioBdmaSiliconWrap pinPred projOut
siliconStep rmap invBit` with zero CEC/AIG/solver imports: for every `RMap`-related pair `(q, a)`
across all `11,849` flip-flops and every input `wInp` satisfying `pinPred`, stepping
`qBioBdmaSiliconWrap` and `siliconStep` yields `RMap`-related next states and identical projected
primary outputs `projOut qOut = aOut`. -/
@[expose] def BioSiliconStepEquiv {nConnPo : Nat}
    (pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop)
    (projOut : BioBdmaOut.qtype.interp → BitVec nConnPo)
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo)
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool := fun _ => false) : Prop :=
  ∀ (q : BioBdmaState.qtype.interp) (a : BitVec BioBdmaState.qtype.size)
    (wInp : BioBdmaSiliconWrapIn.qtype.interp),
    pinPred wInp → StatesRelated rmap invBit q a →
    let (q', qOut) := qBioBdmaSiliconWrap.stepFn q wInp
    let (a', aOut) := siliconStep a wInp
    StatesRelated rmap invBit q' a' ∧ projOut qOut = aOut

/-- Unpack an `11,849`-FF silicon flop vector `a` back to structured `BioBdmaState.qtype.interp`
via any bijective register map `hBij : BijectiveRMap BioBdmaState.qtype.size rmap`. -/
abbrev unpackBioSiliconState
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (invBit : Fin BioBdmaState.qtype.size → Bool := fun _ => false)
    (a : BitVec BioBdmaState.qtype.size) : BioBdmaState.qtype.interp :=
  BioBdmaState.qtype.unpack (unapplyRMap hBij invBit a)

/-- State of `siliconStep` after `t` cycles from `a0 : BitVec BioBdmaState.qtype.size`. -/
@[expose] def bioSiliconStateAt {nConnPo : Nat}
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo)
    (a0 : BitVec BioBdmaState.qtype.size)
    (inputs : Nat → BioBdmaSiliconWrapIn.qtype.interp) : Nat → BitVec BioBdmaState.qtype.size
  | 0     => a0
  | t + 1 => (siliconStep (bioSiliconStateAt siliconStep a0 inputs t) (inputs t)).1

/-- Connected primary output of `siliconStep` at cycle `t`. -/
@[expose] def bioSiliconOutAt {nConnPo : Nat}
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo)
    (a0 : BitVec BioBdmaState.qtype.size)
    (inputs : Nat → BioBdmaSiliconWrapIn.qtype.interp) (t : Nat) : BitVec nConnPo :=
  (siliconStep (bioSiliconStateAt siliconStep a0 inputs t) (inputs t)).2

/-- Exact inversion lemma: whenever `StatesRelated rmap invBit q a`,
`unpackBioSiliconState hBij invBit a = q`. -/
theorem unpackBioSiliconState_of_statesRelated
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (invBit : Fin BioBdmaState.qtype.size → Bool)
    {q : BioBdmaState.qtype.interp} {a : BitVec BioBdmaState.qtype.size}
    (hRel : StatesRelated rmap invBit q a) :
    unpackBioSiliconState hBij invBit a = q := by
  dsimp only [unpackBioSiliconState]
  rw [hRel, unapplyRMap_applyRMap hBij invBit, QType.unpack_pack]

/-- Construct the unique Quartz state `q0` `StatesRelated` to any silicon power-on flop vector `a0`
(uses `bioBdmaState_hasNoPadding` — zero padding bits across all `11,849` FFs). -/
theorem exists_related_bioQuartzInit
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (invBit : Fin BioBdmaState.qtype.size → Bool)
    (a0 : BitVec BioBdmaState.qtype.size) :
    StatesRelated rmap invBit (unpackBioSiliconState hBij invBit a0) a0 := by
  dsimp only [StatesRelated, unpackBioSiliconState]
  rw [QType.pack_unpack_of_valid (QType.packedValid_of_hasNoPadding bioBdmaState_noPadding _),
    applyRMap_unapplyRMap hBij invBit]

/-- **Multi-Cycle Trace Equivalence under `BioSiliconStepEquiv` (`bioSiliconStepEquiv_trace`,
`<= std3`):** Preserves `StatesRelated` across all `11,849` flip-flops for every `t ≤ k` and
agrees on `projOut` at every `t < k`. -/
theorem bioSiliconStepEquiv_trace {nConnPo : Nat}
    {pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {projOut : BioBdmaOut.qtype.interp → BitVec nConnPo}
    {siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hStep : BioSiliconStepEquiv pinPred projOut siliconStep rmap invBit)
    {q0 : BioBdmaState.qtype.interp} {a0 : BitVec BioBdmaState.qtype.size}
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → BioBdmaSiliconWrapIn.qtype.interp) (k : Nat)
    (hPins : ∀ t < k, pinPred (inputs t)) :
    (∀ t ≤ k,
      StatesRelated rmap invBit
        (qBioBdmaSiliconWrap.stateAt q0 inputs t)
        (bioSiliconStateAt siliconStep a0 inputs t)) ∧
    (∀ t < k,
      projOut (qBioBdmaSiliconWrap.outAt q0 inputs t) =
        bioSiliconOutAt siliconStep a0 inputs t) := by
  have hSt : ∀ t ≤ k,
      StatesRelated rmap invBit
        (qBioBdmaSiliconWrap.stateAt q0 inputs t)
        (bioSiliconStateAt siliconStep a0 inputs t) := by
    intro t
    induction t with
    | zero => intro _; exact hInit
    | succ n ih =>
      intro hle
      exact (hStep _ _ (inputs n) (hPins n (by omega)) (ih (by omega))).1
  refine ⟨hSt, fun t ht => ?_⟩
  exact (hStep _ _ (inputs t) (hPins t ht) (hSt t (Nat.le_of_lt ht))).2

/-! ## 2. Closed-Loop `(siliconStep ⊗ BioRams4)` Bisimulation & Hyperproperty Transfer -/

/-- Closed-loop silicon wrapper input with `test_se = 0#1` feeding `rams` into `inp`. -/
@[expose] def feedBioRams4Wrap (rams : BioRams4) (inp : BioBdmaClosedLoopIn) :
    BioBdmaSiliconWrapIn.qtype.interp :=
  (0#1, feedBioRams4 rams inp, ())

/-- Closed-loop single-cycle stepper coupling `siliconStep` (`11,849` FF) with all four
behavioral `bioram1kx32` macros (`BioRams4`) via any `imemCmdOfPo` output decoder. -/
@[expose] def stepBioSiliconClosedLoop {nConnPo : Nat}
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo)
    (imemCmdOfPo : BitVec nConnPo → (QType.array Bioram1kx32Cmd.qtype 4).interp)
    (st : BitVec BioBdmaState.qtype.size × BioRams4) (inp : BioBdmaClosedLoopIn) :
    (BitVec BioBdmaState.qtype.size × BioRams4) × BitVec nConnPo :=
  let (aNext, aOut) := siliconStep st.1 (feedBioRams4Wrap st.2 inp)
  let ramsNext := stepBioRams4 qget(inp.ticks.tick_aclk) inp.cmatpg inp.cmbist st.2
    (imemCmdOfPo aOut)
  ((aNext, ramsNext), aOut)

/-- Multi-cycle closed-loop state trace of `(siliconStep ⊗ BioRams4)`. -/
@[expose] def runBioSiliconClosedLoop {nConnPo : Nat}
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo)
    (imemCmdOfPo : BitVec nConnPo → (QType.array Bioram1kx32Cmd.qtype 4).interp)
    (s0 : BitVec BioBdmaState.qtype.size × BioRams4) (inputs : Nat → BioBdmaClosedLoopIn) :
    Nat → BitVec BioBdmaState.qtype.size × BioRams4
  | 0 => s0
  | k + 1 =>
    (stepBioSiliconClosedLoop siliconStep imemCmdOfPo
      (runBioSiliconClosedLoop siliconStep imemCmdOfPo s0 inputs k) (inputs k)).1

/-- Closed-loop output of `(siliconStep ⊗ BioRams4)` at cycle `t`. -/
@[expose] def outBioSiliconClosedLoop {nConnPo : Nat}
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo)
    (imemCmdOfPo : BitVec nConnPo → (QType.array Bioram1kx32Cmd.qtype 4).interp)
    (s0 : BitVec BioBdmaState.qtype.size × BioRams4) (inputs : Nat → BioBdmaClosedLoopIn)
    (t : Nat) : BitVec nConnPo :=
  (stepBioSiliconClosedLoop siliconStep imemCmdOfPo
    (runBioSiliconClosedLoop siliconStep imemCmdOfPo s0 inputs t) (inputs t)).2

/-- **Closed-Loop `(siliconStep ⊗ BioRams4)` Bisimulation
(`bioSiliconClosedLoop_trace`, `<= std3`):**
Whenever `imem_cmd` factors through `projOut` (`imemCmdOfPo (projOut out) = qget(out.imem_cmd)`),
running `(siliconStep ⊗ BioRams4)` for `k` cycles maintains bit-exact `StatesRelated` on all
`11,849` flip-flops, identical `BioRams4` states across all 4 `bioram1kx32` macros, and identical
`projOut` outputs at every cycle. Note that `hPins` quantifies `∀ r : BioRams4` because silicon
wrapper pin predicates (`test_se = 0#1`, `cmatpg = 0#1`, `cmbist = 0#1`) inspect only external
wrapper/DFT pins and are completely independent of `bioram1kx32` readback data `r`. -/
theorem bioSiliconClosedLoop_trace {nConnPo : Nat}
    {pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {projOut : BioBdmaOut.qtype.interp → BitVec nConnPo}
    {siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hStep : BioSiliconStepEquiv pinPred projOut siliconStep rmap invBit)
    (imemCmdOfPo : BitVec nConnPo → (QType.array Bioram1kx32Cmd.qtype 4).interp)
    (hImemFactor : ∀ out : BioBdmaOut.qtype.interp,
      imemCmdOfPo (projOut out) = qget(out.imem_cmd))
    {q0 : BioBdmaState.qtype.interp} {a0 : BitVec BioBdmaState.qtype.size}
    (hInit : StatesRelated rmap invBit q0 a0)
    (rams0 : BioRams4) (inputs : Nat → BioBdmaClosedLoopIn) (k : Nat)
    (hPins : ∀ (t : Nat) (r : BioRams4), t < k → pinPred (feedBioRams4Wrap r (inputs t))) :
    let qRun := runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs
    let aRun := runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0, rams0) inputs
    (∀ t ≤ k,
      StatesRelated rmap invBit (qRun t).chip (aRun t).1 ∧ (qRun t).rams = (aRun t).2) ∧
    (∀ t < k,
      projOut (stepBioBdmaClosedLoop (qRun t) (inputs t)).2 =
        outBioSiliconClosedLoop siliconStep imemCmdOfPo (a0, rams0) inputs t) := by
  have hSt : ∀ t ≤ k,
      StatesRelated rmap invBit
        (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs t).chip
        (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0, rams0) inputs t).1 ∧
      (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs t).rams =
        (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0, rams0) inputs t).2 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hInit, rfl⟩
    | succ n ih =>
      intro hle
      obtain ⟨hRelN, hRamsN⟩ := ih (by omega)
      have hPinN := hPins n (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs n).rams
        (by omega)
      have hEq := hStep _ _ _ hPinN hRelN
      dsimp only [runBioBdmaClosedLoop, runBioBdmaClosedLoopOf, stepBioBdmaClosedLoop,
        stepBioBdmaClosedLoopOf, runBioSiliconClosedLoop, stepBioSiliconClosedLoop]
      rw [← hRamsN]
      have hW := qBioBdmaSiliconWrap_test_se_zero
        (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs n).chip
        (feedBioRams4 (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs n).rams
          (inputs n))
      dsimp only [feedBioRams4Wrap] at hEq ⊢
      rw [hW] at hEq
      refine ⟨hEq.1, ?_⟩
      rw [← hEq.2, hImemFactor]; rfl
  refine ⟨hSt, fun t ht => ?_⟩
  obtain ⟨hRelT, hRamsT⟩ := hSt t (Nat.le_of_lt ht)
  have hPinT := hPins t (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs t).rams ht
  have hEq := hStep _ _ _ hPinT hRelT
  dsimp only [outBioSiliconClosedLoop, stepBioSiliconClosedLoop, stepBioBdmaClosedLoop,
    stepBioBdmaClosedLoopOf]
  rw [← hRamsT]
  have hW := qBioBdmaSiliconWrap_test_se_zero
    (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs t).chip
    (feedBioRams4 (runBioBdmaClosedLoop { chip := q0, rams := rams0 } inputs t).rams (inputs t))
  dsimp only [feedBioRams4Wrap] at hEq ⊢
  rw [hW] at hEq
  exact hEq.2

/-- **Universal Quartz → Silicon `I`-Indexed `n`-Trace Property & Hyperproperty Transfer
(`bioSilicon_transfer_hyperproperty`, `<= std3`):**
For ANY index type `I` (`Unit` for 1-trace safety/liveness; `Bool` for 2-trace non-interference),
ANY property `P` proved over `k`-cycle closed-loop `(qBioBdma ⊗ BioRams4)` traces transfers
automatically to `(siliconStep ⊗ BioRams4)` (with RAM-independent wrapper pin predicate `pinPred`
quantified over `∀ r : BioRams4`, matching DFT/BIST tie constraints like `test_se = 0#1`). -/
theorem bioSilicon_transfer_hyperproperty {nConnPo : Nat}
    {pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {projOut : BioBdmaOut.qtype.interp → BitVec nConnPo}
    {siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec nConnPo}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (hStep : BioSiliconStepEquiv pinPred projOut siliconStep rmap invBit)
    (imemCmdOfPo : BitVec nConnPo → (QType.array Bioram1kx32Cmd.qtype 4).interp)
    (hImemFactor : ∀ out : BioBdmaOut.qtype.interp,
      imemCmdOfPo (projOut out) = qget(out.imem_cmd))
    {I : Type} {k : Nat}
    (P : (I → Fin k → BioBdmaState.qtype.interp × BioRams4 × BitVec nConnPo) →
         (I → BioBdmaState.qtype.interp × BioRams4) → Prop)
    (hQuartz :
      ∀ (q0 : I → BioBdmaState.qtype.interp) (rams0 : I → BioRams4)
        (inputs : I → Nat → BioBdmaClosedLoopIn),
      (∀ i t r, t < k → pinPred (feedBioRams4Wrap r (inputs i t))) →
      P (fun i t =>
          let st := runBioBdmaClosedLoop { chip := q0 i, rams := rams0 i } (inputs i) t.val
          (st.chip, st.rams, projOut (stepBioBdmaClosedLoop st (inputs i t.val)).2))
        (fun i =>
          let st := runBioBdmaClosedLoop { chip := q0 i, rams := rams0 i } (inputs i) k
          (st.chip, st.rams))) :
    ∀ (a0 : I → BitVec BioBdmaState.qtype.size) (rams0 : I → BioRams4)
      (inputs : I → Nat → BioBdmaClosedLoopIn),
      (∀ i t r, t < k → pinPred (feedBioRams4Wrap r (inputs i t))) →
      P (fun i t =>
          let st :=
            runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0 i, rams0 i) (inputs i) t.val
          (unpackBioSiliconState hBij invBit st.1, st.2,
           outBioSiliconClosedLoop siliconStep imemCmdOfPo (a0 i, rams0 i) (inputs i) t.val))
        (fun i =>
          let st := runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0 i, rams0 i) (inputs i) k
          (unpackBioSiliconState hBij invBit st.1, st.2)) := by
  intro a0 rams0 inputs hPins
  let q0 : I → BioBdmaState.qtype.interp := fun i => unpackBioSiliconState hBij invBit (a0 i)
  have hP := hQuartz q0 rams0 inputs hPins
  have hBisim : ∀ i : I, _ := fun i =>
    bioSiliconClosedLoop_trace hStep imemCmdOfPo hImemFactor
      (exists_related_bioQuartzInit hBij invBit (a0 i)) (rams0 i) (inputs i) k (hPins i)
  have hStepEq :
      (fun i (t : Fin k) =>
        let st := runBioBdmaClosedLoop { chip := q0 i, rams := rams0 i } (inputs i) t.val
        (st.chip, st.rams, projOut (stepBioBdmaClosedLoop st (inputs i t.val)).2)) =
      (fun i (t : Fin k) =>
        let st :=
          runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0 i, rams0 i) (inputs i) t.val
        (unpackBioSiliconState hBij invBit st.1, st.2,
         outBioSiliconClosedLoop siliconStep imemCmdOfPo (a0 i, rams0 i) (inputs i) t.val)) := by
    funext i t
    obtain ⟨hStI, hOutI⟩ := hBisim i
    obtain ⟨hRelT, hRamsT⟩ := hStI t.val (Nat.le_of_lt t.isLt)
    exact Prod.ext (unpackBioSiliconState_of_statesRelated hBij invBit hRelT).symm
      (Prod.ext hRamsT (hOutI t.val t.isLt))
  have hFinalEq :
      (fun i =>
        let st := runBioBdmaClosedLoop { chip := q0 i, rams := rams0 i } (inputs i) k
        (st.chip, st.rams)) =
      (fun i =>
        let st := runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0 i, rams0 i) (inputs i) k
        (unpackBioSiliconState hBij invBit st.1, st.2)) := by
    funext i
    obtain ⟨hRelK, hRamsK⟩ := (hBisim i).1 k (Nat.le_refl k)
    exact Prod.ext (unpackBioSiliconState_of_statesRelated hBij invBit hRelK).symm hRamsK
  rw [hStepEq, hFinalEq] at hP
  exact hP

/-! ## 3. Master Silicon Transfer Corollary (`siliconStep_inherits_top_props`, `<= std3`) -/

/-- Projection of `sharedAclkGlue.hostSync.a_restart` from `BioBdmaState`. -/
abbrev bioStateARestart (s : BioBdmaState.qtype.interp) : BitVec 4 :=
  qget(s.sharedAclkGlue.hostSync.a_restart)

/-- **Master Silicon Transfer Corollary (`siliconStep_inherits_top_props`, `<= std3`):**
Parameterized over ANY `BioSiliconStepEquiv` matching `ZeroGapGeneric.chip_zero_gap_live`
(at canonical full-output `projOut := BioBdmaOut.qtype.pack`, with
`unpackOut := BioBdmaOut.qtype.unpack`), proves that ALL key top-level datasheet & security
theorems from `TopDatasheetLift`:
1. **BDMA Protected-Region Exclusion** (`qBioBdma_bdma_protected_exclusion`) on `axim` &
   `bridge_cut`,
2. **Closed-Loop Enabled-Core IMEM Non-Interference**
   (`stepBioBdmaClosedLoop_imem_enabled_noninterference`) across all 4 `bioram1kx32` RAMs,
3. **`sfr_cfginfo` Readback** (`qBioBdma_sfr_cfginfo`, `0x10000408`),
4. **Alias-Page Readback Equivalence** (`qBioBdma_alias_page_eq`),
5. **Silicon IRQ Semantics** (`qBioBdma_irq_silicon_spec`), and
6. **Disabled-Core FIFO Isolation** (`qBioBdma_disabled_cores_cannot_op_fifo`)
transfer directly to the gate-level `siliconStep` with zero additional proof. -/
theorem siliconStep_inherits_top_props
    {pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (hStep : BioSiliconStepEquiv pinPred BioBdmaOut.qtype.pack siliconStep rmap invBit) :
    let unpackSt := unpackBioSiliconState hBij invBit
    let unpackOut := BioBdmaOut.qtype.unpack
    let imemCmdOfPo : BitVec BioBdmaOut.qtype.size →
        (QType.array Bioram1kx32Cmd.qtype 4).interp :=
      fun po => bioOutImemCmd (unpackOut po)
    -- 1. Multi-cycle BDMA protected-region exclusion directly on `siliconStep`
    (∀ (a0 : BitVec BioBdmaState.qtype.size) (tr : Nat → BioBdmaIn.qtype.interp)
        (Protected : BitVec 32 → Prop) (t : Nat),
      (∀ i ≤ t, pinPred (0#1, tr i, ())) →
      let st := unpackSt (bioSiliconStateAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
      let ms := bioStateMainSfr st
      let out := unpackOut (bioSiliconOutAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
      let axim := bioOutAximAxil out
      let br := bioOutBridgeCutRec out
      ms.coreFifo.config.extractLsb' 7 1 = 0#1 →
      (∀ a, InAnyRange a (memFilterCfgOfState ms) → ¬ Protected a) →
      ¬ Protected ms.dmaFilter.memGutter →
      (∀ a, (a &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) →
        ¬ Protected a) →
      ¬ Protected axim.aw.addr ∧ ¬ Protected axim.ar.addr ∧
      ¬ Protected br.awaddr ∧ ¬ Protected br.araddr) ∧
    -- 2. Multi-cycle closed-loop enabled-core IMEM non-interference directly on `siliconStep`
    (∀ (j : Fin 4) (a1 a2 : BitVec BioBdmaState.qtype.size) (rams : BioRams4)
        (tr1 tr2 : Nat → BioBdmaClosedLoopIn) (k : Nat),
      (∀ t r, t < k → pinPred (feedBioRams4Wrap r (tr1 t))) →
      (∀ t r, t < k → pinPred (feedBioRams4Wrap r (tr2 t))) →
      BioBdmaChipEqExceptHostImemApb j (unpackSt a1) (unpackSt a2) →
      (∀ t < k, BioBdmaClosedLoopInEqExceptImemApb j (tr1 t) (tr2 t)) →
      (∀ t < k,
        (bioStatePerCoreGlue
          (unpackSt (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t).1) j).en_sync
          = 1#1) →
      (∀ t ≤ k,
        (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t).2 =
          (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a2, rams) tr2 t).2) ∧
      (∀ t < k,
        BioBdmaOutEqExceptImemPrdata
          (unpackOut (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t))
          (unpackOut (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a2, rams) tr2 t)))) ∧
    -- 3. `sfr_cfginfo` (`0x10000408`) readback directly on `siliconStep`
    (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      pinPred (0#1, inp, ()) →
      qget(inp.func.apbs.psel) = 1#1 → qget(inp.func.apbs.paddr) = 0x004#12 →
      qget(inp.func.apbs.penable) = 1#1 → qget(inp.func.apbs.pwrite) = 0#1 →
      bioOutApbx (unpackOut (siliconStep a (0#1, inp, ())).2) = (0x10000408#32, 1#1, 0#1, ())) ∧
    -- 4. Alias-page readback equivalence directly on `siliconStep`
    (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp)
        (p : Fin 4) (addr : BitVec 12),
      pinPred (0#1, inp, ()) →
      (addr = BitVec.ofNat 12 addrFlevel ∨
       addr = BitVec.ofNat 12 (addrAliasRxf p.1) ∨
       addr = BitVec.ofNat 12 addrEventStatus) →
      ApbSlaveIn.ofQ qget(inp.func.apbs) = apbReadAccessRec addr →
      ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) p.val) =
        apbReadAccessRec addr →
      let out := unpackOut (siliconStep a (0#1, inp, ())).2
      bioOutApbxFifo out p = ApbSlaveOut.ofQ (bioOutApbx out)) ∧
    -- 5. Silicon IRQ semantics directly on `siliconStep`
    (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      pinPred (0#1, inp, ()) →
      let res := siliconStep a (0#1, inp, ())
      let st := unpackSt a
      let ms := bioStateMainSfr st
      let ev := bioStateAggEvents st
      let irq0 := bioStateIrqGlue st
      let next := bioStateIrqGlue (unpackSt res.1)
      let a0 := (ms.qdivIoIrq.irqmask.getD 0#32 0 &&& ev) != 0#32
      let a1 := (ms.qdivIoIrq.irqmask.getD 0#32 1 &&& ev) != 0#32
      let a2 := (ms.qdivIoIrq.irqmask.getD 0#32 2 &&& ev) != 0#32
      let a3 := (ms.qdivIoIrq.irqmask.getD 0#32 3 &&& ev) != 0#32
      let prev0 := irq0.irq_agg_q.getLsbD 0
      let ed := ms.qdivIoIrq.irqEdge
      bioOutIrq (unpackOut res.2) = irq0.irq ∧
      (qget(inp.ticks.tick_pclk) = 1#1 → qget(inp.func.reset_n) = 1#1 →
        next.irq_agg_q = BitVec.ofBool a0 ∧
        next.irq.getLsbD 0 = (if ed.getLsbD 0 then a0 && !prev0 else a0) ∧
        next.irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) ∧
        next.irq.getLsbD 2 = (if ed.getLsbD 2 then a2 && !prev0 else a2) ∧
        next.irq.getLsbD 3 = (if ed.getLsbD 3 then a3 && !prev0 else a3)) ∧
      (qget(inp.func.reset_n) = 0#1 → next.irq = 0#4)) ∧
    -- 6. Disabled-core FIFO isolation directly on `siliconStep`
    (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp) (k : Fin 4),
      pinPred (0#1, inp, ()) →
      (∀ j : Fin 4, (bioStatePerCoreGlue (unpackSt a) j).en_sync = 0#1) →
      BioHostFifoCdcQuiescent (bioStateCdcL2pBank (unpackSt a)) →
      qget(inp.func.reset_n) = 1#1 →
      bioStateARestart (unpackSt a) = 0#4 →
      RegFifoInv (bioStateFifo (unpackSt a) k) →
      let next := unpackSt (siliconStep a (0#1, inp, ())).1
      RegFifoInv (bioStateFifo next k) ∧
      absQueue (bioStateFifo next k) = absQueue (bioStateFifo (unpackSt a) k)) := by
  have hImemFac : ∀ out : BioBdmaOut.qtype.interp,
      bioOutImemCmd (BioBdmaOut.qtype.unpack (BioBdmaOut.qtype.pack out)) =
        qget(out.imem_cmd) := by
    intro out; rw [QType.unpack_pack]
  have hOneStep : ∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      pinPred (0#1, inp, ()) →
      unpackBioSiliconState hBij invBit (siliconStep a (0#1, inp, ())).1 =
        (qBioBdma.stepFn (unpackBioSiliconState hBij invBit a) inp).1 ∧
      BioBdmaOut.qtype.unpack (siliconStep a (0#1, inp, ())).2 =
        (qBioBdma.stepFn (unpackBioSiliconState hBij invBit a) inp).2 := by
    intro a inp hPin
    have hEq := hStep _ a (0#1, inp, ()) hPin (exists_related_bioQuartzInit hBij invBit a)
    dsimp only at hEq
    rw [qBioBdmaSiliconWrap_test_se_zero] at hEq
    refine ⟨unpackBioSiliconState_of_statesRelated hBij invBit hEq.1, ?_⟩
    rw [← hEq.2, QType.unpack_pack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. BDMA protected-region exclusion
    intro a0 tr Protected t hPins
    let q0 := unpackBioSiliconState hBij invBit a0
    have hTr := bioSiliconStepEquiv_trace hStep (exists_related_bioQuartzInit hBij invBit a0)
      (fun i => (0#1, tr i, ())) (t + 1) (fun i hi => hPins i (by omega))
    have hStEq : unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 (fun i => (0#1, tr i, ())) t) =
        qBioBdma.stateAt q0 tr t := by
      have hRel := hTr.1 t (by omega)
      have hWrap := qBioBdmaSiliconWrap_trace_test_se_zero q0 (fun i => (0#1, tr i, ()))
        (fun _ => rfl)
      rw [unpackBioSiliconState_of_statesRelated hBij invBit hRel]
      exact hWrap.1 t
    have hOutEq : BioBdmaOut.qtype.unpack
        (bioSiliconOutAt siliconStep a0 (fun i => (0#1, tr i, ())) t) =
        qBioBdma.outAt q0 tr t := by
      have hO := hTr.2 t (by omega)
      have hWrap := qBioBdmaSiliconWrap_trace_test_se_zero q0 (fun i => (0#1, tr i, ()))
        (fun _ => rfl)
      rw [← hO, QType.unpack_pack]
      exact hWrap.2 t
    dsimp only
    rw [hStEq, hOutEq]
    intro hEn hDisj hMemG hPeriG
    have hEx := qBioBdma_bdma_protected_exclusion q0 tr Protected t hEn hDisj hMemG hPeriG
    exact ⟨hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2⟩
  · -- 2. Closed-loop enabled-core IMEM non-interference
    intro j a1 a2 rams tr1 tr2 k hPins1 hPins2 hStEq hInEq hEn
    let q1 := unpackBioSiliconState hBij invBit a1
    let q2 := unpackBioSiliconState hBij invBit a2
    let imemDec : BitVec BioBdmaOut.qtype.size → (QType.array Bioram1kx32Cmd.qtype 4).interp :=
      fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
    have hB1 := bioSiliconClosedLoop_trace hStep imemDec hImemFac
      (exists_related_bioQuartzInit hBij invBit a1) rams tr1 k hPins1
    have hB2 := bioSiliconClosedLoop_trace hStep imemDec hImemFac
      (exists_related_bioQuartzInit hBij invBit a2) rams tr2 k hPins2
    have hEnQ : ∀ t < k,
        (bioStatePerCoreGlue
          (runBioBdmaClosedLoop { chip := q1, rams := rams } tr1 t).chip j).en_sync = 1#1 := by
      intro t ht
      have hEqT := unpackBioSiliconState_of_statesRelated hBij invBit (hB1.1 t (Nat.le_of_lt ht)).1
      rw [← hEqT]
      exact hEn t ht
    have hNI := stepBioBdmaClosedLoop_imem_enabled_noninterference j
      { chip := q1, rams := rams } { chip := q2, rams := rams } tr1 tr2 k
      ⟨hStEq, rfl⟩ hInEq hEnQ
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [← (hB1.1 t ht).2, ← (hB2.1 t ht).2]; exact hNI.2.1 t ht
    · rw [← hB1.2 t ht, ← hB2.2 t ht, QType.unpack_pack, QType.unpack_pack]
      exact hNI.2.2 t ht
  · -- 3. `sfr_cfginfo` readback
    intro a inp hPin hPsel hPaddr hPenable hPwrite
    rw [(hOneStep a inp hPin).2]
    exact stepBioBdma_sfr_cfginfo_readback _ inp hPsel hPaddr hPenable hPwrite
  · -- 4. Alias-page readback equivalence
    intro a inp p addr hPin hAddr hMain hPage
    dsimp only
    rw [(hOneStep a inp hPin).2]
    exact qBioBdma_alias_page_eq _ inp p addr hAddr hMain hPage
  · -- 5. Silicon IRQ semantics
    intro a inp hPin
    dsimp only
    rw [(hOneStep a inp hPin).1, (hOneStep a inp hPin).2]
    exact qBioBdma_irq_silicon_spec _ inp
  · -- 6. Disabled-core FIFO isolation
    intro a inp k hPin hDis hCdc hRstN hARst hInv
    dsimp only
    rw [(hOneStep a inp hPin).1]
    exact qBioBdma_disabled_cores_cannot_op_fifo _ inp k hDis hCdc hRstN hARst hInv

/-- Pack a structured `BioBdmaState.qtype.interp` into the `11,849`-FF silicon flop representation
under register map `rmap` and polarity mask `invBit`. -/
abbrev packBioSiliconState
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool := fun _ => false)
    (q : BioBdmaState.qtype.interp) : BitVec BioBdmaState.qtype.size :=
  applyRMap rmap invBit (BioBdmaState.qtype.pack q)

/-- Complete 11-property transfer bundle carrying every lifted `TopDatasheetLift` and
`TopImemLoadLift` theorem onto a gate-level `siliconStep` (`<= std3`). -/
structure BioSiliconAllTopProps
    (pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop)
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size)
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (invBit : Fin BioBdmaState.qtype.size → Bool) : Prop where
  /-- 1. Full BDMA protected-region exclusion + whitelist/gutter disjunctions on `siliconStep`. -/
  bdmaProtected :
    ∀ (a0 : BitVec BioBdmaState.qtype.size) (tr : Nat → BioBdmaIn.qtype.interp)
      (Protected : BitVec 32 → Prop) (t : Nat),
      (∀ i ≤ t, pinPred (0#1, tr i, ())) →
      let st := unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
      let ms := bioStateMainSfr st
      let out := BioBdmaOut.qtype.unpack
        (bioSiliconOutAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
      let axim := bioOutAximAxil out
      let br := bioOutBridgeCutRec out
      ms.coreFifo.config.extractLsb' 7 1 = 0#1 →
      (∀ a, InAnyRange a (memFilterCfgOfState ms) → ¬ Protected a) →
      ¬ Protected ms.dmaFilter.memGutter →
      (∀ a, (a &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) →
        ¬ Protected a) →
      (InAnyRange axim.aw.addr (memFilterCfgOfState ms) ∨
        axim.aw.addr = ms.dmaFilter.memGutter) ∧
      (InAnyRange axim.ar.addr (memFilterCfgOfState ms) ∨
        axim.ar.addr = ms.dmaFilter.memGutter) ∧
      (InAnyRange br.awaddr (periFilterCfgOfState ms) ∨
        ((br.awaddr &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) ∧
         pageOf br.awaddr = pageOf ms.dmaFilter.periGutter ∧
         (br.wstrb = 0xf#4 → br.awaddr = ms.dmaFilter.periGutter))) ∧
      (InAnyRange br.araddr (periFilterCfgOfState ms) ∨ br.araddr = ms.dmaFilter.periGutter) ∧
      ¬ Protected axim.aw.addr ∧ ¬ Protected axim.ar.addr ∧
      ¬ Protected br.awaddr ∧ ¬ Protected br.araddr
  /-- 2. Top page `0xFFFFF` unconditionally redirected to gutter on `siliconStep`. -/
  topPageGutter :
    ∀ (a0 : BitVec BioBdmaState.qtype.size) (tr : Nat → BioBdmaIn.qtype.interp) (t : Nat),
      (∀ i ≤ t, pinPred (0#1, tr i, ())) →
      let st := unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
      let ms := bioStateMainSfr st
      let out := BioBdmaOut.qtype.unpack
        (bioSiliconOutAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
      let axim := bioOutAximAxil out
      let br := bioOutBridgeCutRec out
      ms.coreFifo.config.extractLsb' 7 1 = 0#1 →
      (pageOf (cdcOut (bioStateMemCdc st)).m.aw.addr = 0xFFFFF#20 →
        axim.aw.addr = ms.dmaFilter.memGutter) ∧
      (pageOf (cdcOut (bioStateMemCdc st)).m.ar.addr = 0xFFFFF#20 →
        axim.ar.addr = ms.dmaFilter.memGutter) ∧
      (pageOf (cdcOut (bioStatePeriCdc st)).m.aw.addr = 0xFFFFF#20 →
        (br.awaddr &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) ∧
        pageOf br.awaddr = pageOf ms.dmaFilter.periGutter ∧
        (br.wstrb = 0xf#4 → br.awaddr = ms.dmaFilter.periGutter)) ∧
      (pageOf (cdcOut (bioStatePeriCdc st)).m.ar.addr = 0xFFFFF#20 →
        br.araddr = ms.dmaFilter.periGutter)
  /-- 3. `bio_bdma.sv:1478` `sfr_config[6]` vs `sfr_config[7]` wiring quirk on `siliconStep`. -/
  sfrConfigQuirk :
    ∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      pinPred (0#1, inp, ()) →
      let st := unpackBioSiliconState hBij invBit a
      let cfg' := qget(st.sfrBank.main.coreFifo.config) ^^^ 0x040#10
      let st' : BioBdmaState.qtype.interp := qupd(st with sfrBank :=
        qupd(qget(st.sfrBank) with main :=
          qupd(qget(st.sfrBank.main) with coreFifo :=
            qupd(qget(st.sfrBank.main.coreFifo) with config := cfg'))))
      let a' := packBioSiliconState rmap invBit st'
      let o1 := BioBdmaOut.qtype.unpack (siliconStep a (0#1, inp, ())).2
      let o2 := BioBdmaOut.qtype.unpack (siliconStep a' (0#1, inp, ())).2
      (bioOutBridgeCut o2 = bioOutBridgeCut o1 ∧
       bioOutAxim o2 = bioOutAxim o1 ∧
       bioOutAhbm o2 = bioOutAhbm o1 ∧
       bioOutGpioPo o2 = bioOutGpioPo o1 ∧
       bioOutGpioOe o2 = bioOutGpioOe o1 ∧
       bioOutIrq o2 = bioOutIrq o1 ∧
       bioOutImemCmd o2 = bioOutImemCmd o1) ∧
      ((bioStateMainSfr st).coreFifo.config.extractLsb' 7 1 = 1#1 →
        let mRaw := (cdcOut (bioStateMemCdc st)).m
        let pRaw := (cdcOut (bioStatePeriCdc st)).m
        bioOutAximAxil o1 = mRaw ∧
        (bioOutBridgeCutRec o1).araddr = pRaw.ar.addr ∧
        (bioOutBridgeCutRec o1).wstrb = pRaw.w.strb ∧
        (bioOutBridgeCutRec o1).awaddr =
          (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
            { peri_cdc_axil_aw_addr := pRaw.aw.addr
            , peri_cdc_axil_w_strb  := pRaw.w.strb
            , ahbm_hready           := qget(inp.func.ahbm.hready) }))).axi_aw_bodge)
  /-- 4. Closed-loop `en_sync[j] = 1#1` preservation on `stepBioSiliconClosedLoop`. -/
  imemEnSyncPreserved :
    ∀ (a : BitVec BioBdmaState.qtype.size) (rams : BioRams4) (inp : BioBdmaClosedLoopIn)
      (j : Fin 4),
      pinPred (feedBioRams4Wrap rams inp) →
      (bioStatePerCoreGlue (unpackBioSiliconState hBij invBit a) j).en_sync = 1#1 →
      inp.reset_n = 1#1 →
      (qget(inp.ticks.tick_aclk) = 0#1 ∨
        ((bioStateMainSfr (unpackBioSiliconState hBij invBit a)).coreFifo.ctrl.regularBits
          |>.extractLsb' j.val 1) = 1#1) →
      let imemCmdOfPo := fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
      (bioStatePerCoreGlue
        (unpackBioSiliconState hBij invBit
          (stepBioSiliconClosedLoop siliconStep imemCmdOfPo (a, rams) inp).1.1) j).en_sync = 1#1
  /-- 5. Multi-cycle closed-loop enabled-core IMEM host-APB integrity on `siliconStep`. -/
  imemEnabledNoninterference :
    ∀ (j : Fin 4) (a1 a2 : BitVec BioBdmaState.qtype.size) (rams : BioRams4)
      (tr1 tr2 : Nat → BioBdmaClosedLoopIn) (k : Nat),
      (∀ t r, t < k → pinPred (feedBioRams4Wrap r (tr1 t))) →
      (∀ t r, t < k → pinPred (feedBioRams4Wrap r (tr2 t))) →
      BioBdmaChipEqExceptHostImemApb j
        (unpackBioSiliconState hBij invBit a1) (unpackBioSiliconState hBij invBit a2) →
      (∀ t < k, BioBdmaClosedLoopInEqExceptImemApb j (tr1 t) (tr2 t)) →
      let imemCmdOfPo := fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
      (∀ t < k,
        (bioStatePerCoreGlue
          (unpackBioSiliconState hBij invBit
            (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t).1) j).en_sync =
          1#1) →
      (∀ t ≤ k,
        (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t).2 =
          (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a2, rams) tr2 t).2) ∧
      (∀ t < k,
        BioBdmaOutEqExceptImemPrdata
          (BioBdmaOut.qtype.unpack
            (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t))
          (BioBdmaOut.qtype.unpack
            (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a2, rams) tr2 t)))
  /-- 6. Closed-loop disabled-core IMEM program load & readback on `siliconStep`. -/
  imemDisabledProgramLoad :
    ∀ (j : Fin 4) (a0 : BitVec BioBdmaState.qtype.size) (rams0 : BioRams4)
      (tr : Nat → BioBdmaClosedLoopIn) (paddr : BitVec 12) (w : BitVec 32),
      (∀ t r, t < 10 → pinPred (feedBioRams4Wrap r (tr t))) →
      let q0 := unpackBioSiliconState hBij invBit a0
      let imemCmdOfPo := fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
      let runAt := runBioSiliconClosedLoop siliconStep imemCmdOfPo (a0, rams0) tr
      (bioStatePerCoreGlue q0 j).en_sync = 0#1 →
      (bioStateMainSfr q0).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 →
      HostImemApbQuiescent (bioStatePerCoreGlue q0 j) →
      (∀ t < 9,
        bioClosedInTickAclk (tr t) = 1#1 ∧ (tr t).cmatpg = 0#1 ∧ (tr t).cmbist = 0#1 ∧
        (tr t).reset_n = 1#1 ∧ bioClosedInApbsPsel (tr t) = 0#1) →
      bioClosedInApbImem (tr 0) j = apbWriteAccessRec paddr w →
      bioClosedInApbImem (tr 1) j = apbWriteAccessRec paddr w →
      (bioClosedInApbImem (tr 2) j).psel = 0#1 →
      (bioClosedInApbImem (tr 3) j).psel = 0#1 →
      bioClosedInApbImem (tr 4) j = apbReadAccessRec paddr →
      bioClosedInApbImem (tr 5) j = apbReadAccessRec paddr →
      bioClosedInApbImem (tr 6) j = apbReadAccessRec paddr →
      (∀ k : Fin 4, k.val < j.val → (bioClosedInApbImem (tr 6) k).psel = 0#1) →
      (∀ t ≤ 9, (bioStatePerCoreGlue (unpackBioSiliconState hBij invBit (runAt t).1) j).en_sync =
        0#1) ∧
      (∀ t < 9,
        (bioStatePerCoreGlue
          (unpackBioSiliconState hBij invBit (runAt (t + 1)).1) j).core_clk_count = 0#30 ∧
        ((bioStateHostARestart (unpackBioSiliconState hBij invBit (runAt t).1)).extractLsb'
            j.val 1 = 0#1 →
          bioStateCore (unpackBioSiliconState hBij invBit (runAt (t + 1)).1) j =
            bioStateCore (unpackBioSiliconState hBij invBit (runAt t).1) j)) ∧
      ((runAt 4).2 j).mem (paddr.extractLsb' 2 10) = w ∧
      (∀ a', a' ≠ paddr.extractLsb' 2 10 → ((runAt 4).2 j).mem a' = (rams0 j).mem a') ∧
      (bioStatePerCoreGlue (unpackBioSiliconState hBij invBit (runAt 4).1) j).host_mem_wr_stb =
        0#1 ∧
      ((runAt 7).2 j).q = w ∧
      (bioStatePerCoreGlue
        (unpackBioSiliconState hBij invBit (runAt 8).1) j).host_mem_rdata_capture = w ∧
      bioOutApbxImem
        (BioBdmaOut.qtype.unpack
          (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a0, rams0) tr 9)) j =
        { prdata := w, pready := 1#1, pslverr := 0#1 }
  /-- 7. `sfr_cfginfo` (`0x10000408`) readback on `siliconStep`. -/
  sfrCfginfo :
    ∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      pinPred (0#1, inp, ()) →
      qget(inp.func.apbs.psel) = 1#1 → qget(inp.func.apbs.paddr) = 0x004#12 →
      qget(inp.func.apbs.penable) = 1#1 → qget(inp.func.apbs.pwrite) = 0#1 →
      bioOutApbx (BioBdmaOut.qtype.unpack (siliconStep a (0#1, inp, ())).2) =
        (0x10000408#32, 1#1, 0#1, ())
  /-- 8. Alias-page readback equivalence on `siliconStep`. -/
  aliasPageEq :
    ∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp)
      (p : Fin 4) (addr : BitVec 12),
      pinPred (0#1, inp, ()) →
      (addr = BitVec.ofNat 12 addrFlevel ∨
       addr = BitVec.ofNat 12 (addrAliasRxf p.1) ∨
       addr = BitVec.ofNat 12 addrEventStatus) →
      ApbSlaveIn.ofQ qget(inp.func.apbs) = apbReadAccessRec addr →
      ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) p.val) =
        apbReadAccessRec addr →
      let out := BioBdmaOut.qtype.unpack (siliconStep a (0#1, inp, ())).2
      bioOutApbxFifo out p = ApbSlaveOut.ofQ (bioOutApbx out)
  /-- 9. Silicon IRQ semantics on `siliconStep`. -/
  irqSiliconSpec :
    ∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      pinPred (0#1, inp, ()) →
      let res := siliconStep a (0#1, inp, ())
      let st := unpackBioSiliconState hBij invBit a
      let ms := bioStateMainSfr st
      let ev := bioStateAggEvents st
      let irq0 := bioStateIrqGlue st
      let next := bioStateIrqGlue (unpackBioSiliconState hBij invBit res.1)
      let a0 := (ms.qdivIoIrq.irqmask.getD 0#32 0 &&& ev) != 0#32
      let a1 := (ms.qdivIoIrq.irqmask.getD 0#32 1 &&& ev) != 0#32
      let a2 := (ms.qdivIoIrq.irqmask.getD 0#32 2 &&& ev) != 0#32
      let a3 := (ms.qdivIoIrq.irqmask.getD 0#32 3 &&& ev) != 0#32
      let prev0 := irq0.irq_agg_q.getLsbD 0
      let ed := ms.qdivIoIrq.irqEdge
      bioOutIrq (BioBdmaOut.qtype.unpack res.2) = irq0.irq ∧
      (qget(inp.ticks.tick_pclk) = 1#1 → qget(inp.func.reset_n) = 1#1 →
        next.irq_agg_q = BitVec.ofBool a0 ∧
        next.irq.getLsbD 0 = (if ed.getLsbD 0 then a0 && !prev0 else a0) ∧
        next.irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) ∧
        next.irq.getLsbD 2 = (if ed.getLsbD 2 then a2 && !prev0 else a2) ∧
        next.irq.getLsbD 3 = (if ed.getLsbD 3 then a3 && !prev0 else a3)) ∧
      (qget(inp.func.reset_n) = 0#1 → next.irq = 0#4)
  /-- 10. 18-cycle clocked from-reset `bio_bdma.sv:1067` IRQ bug witness on `siliconStep`. -/
  irqSiliconBugWitness :
    ∀ (a0 : BitVec BioBdmaState.qtype.size),
      (∀ j : Fin 4, CoreNoEventWr (bioStateCore (unpackBioSiliconState hBij invBit a0) j)) →
      (∀ t ≤ 18, pinPred (0#1, irqBugTraceA t, ()) ∧ pinPred (0#1, irqBugTraceB t, ())) →
      let trA := fun t => (0#1, irqBugTraceA t, ())
      let trB := fun t => (0#1, irqBugTraceB t, ())
      bioStateAggEvents (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trA 12)) = 0x1#32 ∧
      (bioStateIrqGlue (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trA 13))).irq_agg_q = 1#1 ∧
      (bioStateIrqGlue (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trA 13))).irq.getLsbD 1 = false ∧
      bioStateAggEvents (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trA 17)) = 0x3#32 ∧
      (bioOutIrq (BioBdmaOut.qtype.unpack
        (bioSiliconOutAt siliconStep a0 trA 18))).getLsbD 1 = false ∧
      bioStateAggEvents (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trB 12)) = 0x0#32 ∧
      (bioStateIrqGlue (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trB 13))).irq_agg_q = 0#1 ∧
      bioStateAggEvents (unpackBioSiliconState hBij invBit
        (bioSiliconStateAt siliconStep a0 trB 17)) = 0x3#32 ∧
      (bioOutIrq (BioBdmaOut.qtype.unpack
        (bioSiliconOutAt siliconStep a0 trB 18))).getLsbD 1 = true
  /-- 11. Single-step all-cores-disabled FIFO hold on `siliconStep`. -/
  disabledCoresFifoHold :
    ∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp) (k : Fin 4),
      pinPred (0#1, inp, ()) →
      (∀ j : Fin 4, (bioStatePerCoreGlue (unpackBioSiliconState hBij invBit a) j).en_sync = 0#1) →
      BioHostFifoCdcQuiescent (bioStateCdcL2pBank (unpackBioSiliconState hBij invBit a)) →
      qget(inp.func.reset_n) = 1#1 →
      bioStateARestart (unpackBioSiliconState hBij invBit a) = 0#4 →
      RegFifoInv (bioStateFifo (unpackBioSiliconState hBij invBit a) k) →
      let st := unpackBioSiliconState hBij invBit a
      let next := unpackBioSiliconState hBij invBit (siliconStep a (0#1, inp, ())).1
      RegFifoInv (bioStateFifo next k) ∧
      absQueue (bioStateFifo next k) = absQueue (bioStateFifo st k)

/-- **Complete 11-Property Master Silicon Transfer Theorem (`siliconStep_inherits_all_top_props`,
`<= std3`):** Transfers EVERY theorem in `TopDatasheetLift` and `TopImemLoadLift` onto any
CEC-verified `siliconStep` satisfying `BioSiliconStepEquiv` with zero drop-off (preserving
`siliconStep_inherits_top_props` unchanged for backwards compatibility). -/
theorem siliconStep_inherits_all_top_props
    {pinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (hStep : BioSiliconStepEquiv pinPred BioBdmaOut.qtype.pack siliconStep rmap invBit) :
    BioSiliconAllTopProps pinPred siliconStep hBij invBit := by
  have hBase := siliconStep_inherits_top_props hBij hStep
  have hImemFac : ∀ out : BioBdmaOut.qtype.interp,
      bioOutImemCmd (BioBdmaOut.qtype.unpack (BioBdmaOut.qtype.pack out)) =
        qget(out.imem_cmd) := fun out => by rw [QType.unpack_pack]
  have hTraceEq : ∀ (a0 : BitVec BioBdmaState.qtype.size) (tr : Nat → BioBdmaIn.qtype.interp)
      (k : Nat), (∀ i < k, pinPred (0#1, tr i, ())) →
      let q0 := unpackBioSiliconState hBij invBit a0
      (∀ t ≤ k, unpackBioSiliconState hBij invBit
          (bioSiliconStateAt siliconStep a0 (fun i => (0#1, tr i, ())) t) =
          qBioBdma.stateAt q0 tr t) ∧
      (∀ t < k, BioBdmaOut.qtype.unpack
          (bioSiliconOutAt siliconStep a0 (fun i => (0#1, tr i, ())) t) =
          qBioBdma.outAt q0 tr t) := by
    intro a0 tr k hPins
    let q0 := unpackBioSiliconState hBij invBit a0
    have hTr := bioSiliconStepEquiv_trace hStep (exists_related_bioQuartzInit hBij invBit a0)
      (fun i => (0#1, tr i, ())) k hPins
    have hWrap := qBioBdmaSiliconWrap_trace_test_se_zero q0 (fun i => (0#1, tr i, ()))
      (fun _ => rfl)
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [unpackBioSiliconState_of_statesRelated hBij invBit (hTr.1 t ht)]
      exact hWrap.1 t
    · rw [← hTr.2 t ht, QType.unpack_pack]; exact hWrap.2 t
  refine
    { bdmaProtected := ?_
    , topPageGutter := ?_
    , sfrConfigQuirk := ?_
    , imemEnSyncPreserved := ?_
    , imemEnabledNoninterference := hBase.2.1
    , imemDisabledProgramLoad := ?_
    , sfrCfginfo := hBase.2.2.1
    , aliasPageEq := hBase.2.2.2.1
    , irqSiliconSpec := hBase.2.2.2.2.1
    , irqSiliconBugWitness := ?_
    , disabledCoresFifoHold := hBase.2.2.2.2.2 }
  · -- 1. Full BDMA protected-region exclusion + whitelist/gutter disjunctions
    intro a0 tr Protected t hPins
    have hEq := hTraceEq a0 tr (t + 1) (fun i hi => hPins i (by omega))
    dsimp only at hEq ⊢
    rw [hEq.1 t (by omega), hEq.2 t (by omega)]
    exact qBioBdma_bdma_protected_exclusion (unpackBioSiliconState hBij invBit a0) tr Protected t
  · -- 2. Top page `0xFFFFF` always gutter
    intro a0 tr t hPins
    have hEq := hTraceEq a0 tr (t + 1) (fun i hi => hPins i (by omega))
    dsimp only at hEq ⊢
    rw [hEq.1 t (by omega), hEq.2 t (by omega)]
    exact qBioBdma_top_page_always_gutter (unpackBioSiliconState hBij invBit a0) tr t
  · -- 3. `sfr_config[6]` vs `sfr_config[7]` wiring quirk
    intro a inp hPin
    let st := unpackBioSiliconState hBij invBit a
    let cfg' := qget(st.sfrBank.main.coreFifo.config) ^^^ 0x040#10
    let st' : BioBdmaState.qtype.interp := qupd(st with sfrBank :=
      qupd(qget(st.sfrBank) with main :=
        qupd(qget(st.sfrBank.main) with coreFifo :=
          qupd(qget(st.sfrBank.main.coreFifo) with config := cfg'))))
    have hEq1 := hStep st a (0#1, inp, ()) hPin (exists_related_bioQuartzInit hBij invBit a)
    have hEq2 := hStep st' (packBioSiliconState rmap invBit st') (0#1, inp, ()) hPin rfl
    dsimp only at hEq1 hEq2 ⊢
    rw [qBioBdmaSiliconWrap_test_se_zero] at hEq1 hEq2
    rw [← hEq1.2, ← hEq2.2, QType.unpack_pack, QType.unpack_pack]
    exact qBioBdma_sfr_config_bit6_bit7_quirk st inp
  · -- 4. Closed-loop `en_sync` preservation
    intro a rams inp j hPin hEn hRstN hKeep
    have hEq := hStep _ a (feedBioRams4Wrap rams inp) hPin
      (exists_related_bioQuartzInit hBij invBit a)
    dsimp only [feedBioRams4Wrap, stepBioSiliconClosedLoop] at hEq ⊢
    rw [qBioBdmaSiliconWrap_test_se_zero] at hEq
    rw [unpackBioSiliconState_of_statesRelated hBij invBit hEq.1]
    exact stepBioBdmaClosedLoop_enSync_preserved
      { chip := unpackBioSiliconState hBij invBit a, rams := rams } inp j hEn hRstN hKeep
  · -- 6. Closed-loop disabled-core IMEM program load & readback
    intro j a0 rams0 tr paddr w hPins
    let q0 := unpackBioSiliconState hBij invBit a0
    let imemDec := fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
    have hB := bioSiliconClosedLoop_trace hStep imemDec hImemFac
      (exists_related_bioQuartzInit hBij invBit a0) rams0 tr 10 hPins
    have hStEq : ∀ t ≤ 10,
        unpackBioSiliconState hBij invBit
          (runBioSiliconClosedLoop siliconStep imemDec (a0, rams0) tr t).1 =
        (runBioBdmaClosedLoop { chip := q0, rams := rams0 } tr t).chip ∧
        (runBioSiliconClosedLoop siliconStep imemDec (a0, rams0) tr t).2 =
        (runBioBdmaClosedLoop { chip := q0, rams := rams0 } tr t).rams := fun t ht =>
      ⟨unpackBioSiliconState_of_statesRelated hBij invBit (hB.1 t ht).1, (hB.1 t ht).2.symm⟩
    have hOut9 : BioBdmaOut.qtype.unpack
        (outBioSiliconClosedLoop siliconStep imemDec (a0, rams0) tr 9) =
        (stepBioBdmaClosedLoop (runBioBdmaClosedLoop { chip := q0, rams := rams0 } tr 9)
          (tr 9)).2 := by
      rw [← hB.2 9 (by decide), QType.unpack_pack]
    dsimp only
    intro hDis0 hCtrl0 hQui0 hFunc hWr0 hWr1 hIdl2 hIdl3 hRd4 hRd5 hRd6 hNoHiRd
    have hL := stepBioBdmaClosedLoop_imem_disabled_load_readback j
      { chip := q0, rams := rams0 } tr paddr w hDis0 hCtrl0 hQui0 hFunc hWr0 hWr1 hIdl2 hIdl3
      hRd4 hRd5 hRd6 hNoHiRd
    refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hStEq t (by omega)).1]; exact hL.1 t ht
    · rw [(hStEq (t + 1) (by omega)).1, (hStEq t (by omega)).1]; exact hL.2.1 t ht
    · rw [(hStEq 4 (by decide)).2]; exact hL.2.2.1
    · rw [(hStEq 4 (by decide)).2]; exact hL.2.2.2.1
    · rw [(hStEq 4 (by decide)).1]; exact hL.2.2.2.2.1
    · rw [(hStEq 7 (by decide)).2]; exact hL.2.2.2.2.2.1
    · rw [(hStEq 8 (by decide)).1]; exact hL.2.2.2.2.2.2.1
    · rw [hOut9]; exact hL.2.2.2.2.2.2.2
  · -- 10. 18-cycle clocked from-reset silicon IRQ bug witness
    intro a0 hCores0 hPins
    have hEqA := hTraceEq a0 irqBugTraceA 19 (fun i hi => (hPins i (by omega)).1)
    have hEqB := hTraceEq a0 irqBugTraceB 19 (fun i hi => (hPins i (by omega)).2)
    dsimp only at hEqA hEqB ⊢
    rw [hEqA.1 12 (by decide), hEqA.1 13 (by decide), hEqA.1 17 (by decide), hEqA.2 18 (by decide),
        hEqB.1 12 (by decide), hEqB.1 13 (by decide), hEqB.1 17 (by decide), hEqB.2 18 (by decide)]
    exact qBioBdma_irq_silicon_bug_witness (unpackBioSiliconState hBij invBit a0) hCores0

/-! ## 4. Reflexive Active-Clock Satisfiability Witness (`<= std3`) -/

private theorem applyRMap_id_false (v : BitVec BioBdmaState.qtype.size) :
    applyRMap (fun i => i) (fun _ => false) v = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [applyRMap, getLsbD_bvOfFn _ _ hi, Bool.bne_false]

private theorem bioSiliconStepEquiv_self_witness :
    BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack
      (fun a wInp =>
        let r := qBioBdmaSiliconWrap.stepFn (BioBdmaState.qtype.unpack a) wInp
        (BioBdmaState.qtype.pack r.1, BioBdmaOut.qtype.pack r.2))
      (fun i => i) (fun _ => false) := by
  intro q a wInp _ hRel
  have hEq : BioBdmaState.qtype.unpack a = q := by
    rw [hRel, applyRMap_id_false, QType.unpack_pack]
  dsimp only
  rw [hEq]
  exact ⟨(applyRMap_id_false _).symm, rfl⟩

private theorem default_bioBdma_imemLoad_init_tr :
    let s := QType.default BioBdmaState.qtype
    (bioStatePerCoreGlue s 0).en_sync = 0#1 ∧
    (bioStateMainSfr s).coreFifo.ctrl.regularBits.extractLsb' 0 1 = 0#1 ∧
    HostImemApbQuiescent (bioStatePerCoreGlue s 0) := by
  have hPc0 : bioStatePerCoreGlue (QType.default BioBdmaState.qtype) 0 =
      PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) := rfl
  have hMs : bioStateMainSfr (QType.default BioBdmaState.qtype) =
      MainSfrState.ofQ (QType.default MainSfrState.qtype) := rfl
  dsimp only
  rw [hPc0, hMs]
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem bioSiliconStepEquiv_self_nonvacuous_core
    (selfStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
      BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size)
    (hSelf : BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack selfStep
      (fun i => i) (fun _ => false))
    (sEn sDis sDef : BioBdmaState.qtype.interp)
    (aDef aEn aDis : BitVec BioBdmaState.qtype.size)
    (hsEn : sEn = mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24)
    (hsDis : sDis = mkTopWitnessChip 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24)
    (hsDef : sDef = QType.default BioBdmaState.qtype)
    (haDef : aDef = BioBdmaState.qtype.pack sDef)
    (haEn : aEn = BioBdmaState.qtype.pack sEn)
    (haDis : aDis = BioBdmaState.qtype.pack sDis) :
    let imemDec : BitVec BioBdmaOut.qtype.size → (QType.array Bioram1kx32Cmd.qtype 4).interp :=
      fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
    let Protected : BitVec 32 → Prop := fun a => pageOf a = 0x60020#20
    let ramsInit : BioRams4 := fun _ => { mem := fun _ => 0x11223344#32, q := 0#32 }
    let iIdle := mkTopWitnessClosedIn BioClockTicks.allActive apbIdleRec apbIdleRec apbIdleRec
    let iFlev := mkTopWitnessClosedIn BioClockTicks.allActive
      (apbReadAccessRec (BitVec.ofNat 12 addrFlevel))
      apbIdleRec (apbReadAccessRec (BitVec.ofNat 12 addrFlevel))
    BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack selfStep
      (fun i => i) (fun _ => false) ∧
    (let out := BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aEn (fun _ => (0#1, feedBioRams4 BioRams4.zero iIdle, ())) 0)
     (InAnyRange (bioOutAximAxil out).aw.addr (memFilterCfgOfState (bioStateMainSfr sEn)) ∨
        (bioOutAximAxil out).aw.addr = (bioStateMainSfr sEn).dmaFilter.memGutter) ∧
     ¬ Protected (bioOutAximAxil out).aw.addr ∧
     ¬ Protected (bioOutAximAxil out).ar.addr ∧
     ¬ Protected (bioOutBridgeCutRec out).awaddr ∧
     ¬ Protected (bioOutBridgeCutRec out).araddr) ∧
    (let out := BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aEn (fun _ => (0#1, feedBioRams4 BioRams4.zero iIdle, ())) 0)
     pageOf (cdcOut (bioStateMemCdc sEn)).m.aw.addr = 0xFFFFF#20 →
       (bioOutAximAxil out).aw.addr = (bioStateMainSfr sEn).dmaFilter.memGutter) ∧
    (let cfg' := qget(sEn.sfrBank.main.coreFifo.config) ^^^ 0x040#10
     let sEn' : BioBdmaState.qtype.interp := qupd(sEn with sfrBank :=
       qupd(qget(sEn.sfrBank) with main :=
         qupd(qget(sEn.sfrBank.main) with coreFifo :=
           qupd(qget(sEn.sfrBank.main.coreFifo) with config := cfg'))))
     let o1 := BioBdmaOut.qtype.unpack
       (selfStep aEn (0#1, feedBioRams4 BioRams4.zero iIdle, ())).2
     let o2 := BioBdmaOut.qtype.unpack
       (selfStep (BioBdmaState.qtype.pack sEn') (0#1, feedBioRams4 BioRams4.zero iIdle, ())).2
     bioOutBridgeCut o2 = bioOutBridgeCut o1 ∧ bioOutAxim o2 = bioOutAxim o1) ∧
    ((bioStatePerCoreGlue
       (BioBdmaState.qtype.unpack
         (stepBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) iIdle).1.1) 0).en_sync =
       1#1) ∧
    ((∀ t ≤ 4,
        (runBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) imemLoadWitnessTr t).2 =
          (runBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) (fun _ => iIdle) t).2) ∧
     (∀ t < 4,
        BioBdmaOutEqExceptImemPrdata
          (BioBdmaOut.qtype.unpack
            (outBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) imemLoadWitnessTr t))
          (BioBdmaOut.qtype.unpack
            (outBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) (fun _ => iIdle) t)))) ∧
    ((((runBioSiliconClosedLoop selfStep imemDec (aDef, ramsInit) imemLoadWitnessTr 4).2 0).mem
        42#10 = 0xDEADBEEF#32) ∧
     (((runBioSiliconClosedLoop selfStep imemDec (aDef, ramsInit) imemLoadWitnessTr 4).2 0).mem
        41#10 = 0x11223344#32) ∧
     bioOutApbxImem
       (BioBdmaOut.qtype.unpack
         (outBioSiliconClosedLoop selfStep imemDec (aDef, ramsInit) imemLoadWitnessTr 9)) 0 =
       { prdata := 0xDEADBEEF#32, pready := 1#1, pslverr := 0#1 }) ∧
    (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      qget(inp.func.apbs.psel) = 1#1 → qget(inp.func.apbs.paddr) = 0x004#12 →
      qget(inp.func.apbs.penable) = 1#1 → qget(inp.func.apbs.pwrite) = 0#1 →
      bioOutApbx (BioBdmaOut.qtype.unpack (selfStep a (0#1, inp, ())).2) =
        (0x10000408#32, 1#1, 0#1, ())) ∧
    (let out := BioBdmaOut.qtype.unpack
       (selfStep aEn (0#1, feedBioRams4 BioRams4.zero iFlev, ())).2
     bioOutApbxFifo out 0 = ApbSlaveOut.ofQ (bioOutApbx out)) ∧
    (bioOutIrq (BioBdmaOut.qtype.unpack
       (selfStep aEn (0#1, feedBioRams4 BioRams4.zero iIdle, ())).2) =
       (bioStateIrqGlue sEn).irq) ∧
    ((bioOutIrq (BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aDef (fun t => (0#1, irqBugTraceA t, ())) 18))).getLsbD 1 =
       false ∧
     (bioOutIrq (BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aDef (fun t => (0#1, irqBugTraceB t, ())) 18))).getLsbD 1 =
       true) ∧
    ((let next := BioBdmaState.qtype.unpack
        (selfStep aDis (0#1, feedBioRams4 BioRams4.zero iIdle, ())).1
      RegFifoInv (bioStateFifo next 0) ∧
      absQueue (bioStateFifo next 0) = absQueue (bioStateFifo sDis 0)) ∧
     bioOutIrq (BioBdmaOut.qtype.unpack
       (outBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) (fun _ => iIdle) 0)) =
       (bioStateIrqGlue sEn).irq) := by
  intro imemDec Protected ramsInit iIdle iFlev
  have hBij := BijectiveRMap.id BioBdmaState.qtype.size
  have hUnpackPack : ∀ s : BioBdmaState.qtype.interp,
      unpackBioSiliconState hBij (fun _ => false) (BioBdmaState.qtype.pack s) = s := fun s =>
    unpackBioSiliconState_of_statesRelated hBij (fun _ => false) (applyRMap_id_false _).symm
  have hUnpackSelf : ∀ v : BitVec BioBdmaState.qtype.size,
      unpackBioSiliconState hBij (fun _ => false) v = BioBdmaState.qtype.unpack v := by
    intro v
    dsimp only [unpackBioSiliconState]
    have hUn : unapplyRMap hBij (fun _ => false) v = v := by
      have h1 := unapplyRMap_applyRMap hBij (fun _ => false) v
      rw [applyRMap_id_false] at h1; exact h1
    rw [hUn]
  have hAll := siliconStep_inherits_all_top_props hBij hSelf
  have hEnF := hsEn ▸ mkTopWitnessChip_fields 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
  have hDisF := hsDis ▸ mkTopWitnessChip_fields 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24
  have hUnpEn : unpackBioSiliconState hBij (fun _ => false) aEn = sEn := by
    rw [haEn]; exact hUnpackPack sEn
  have hUnpDis : unpackBioSiliconState hBij (fun _ => false) aDis = sDis := by
    rw [haDis]; exact hUnpackPack sDis
  have hUnpDef : unpackBioSiliconState hBij (fun _ => false) aDef = sDef := by
    rw [haDef]; exact hUnpackPack sDef
  refine ⟨hSelf, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a inp hp ha he hw => hAll.sfrCfginfo a inp rfl hp ha he hw, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · -- 1. BDMA protected-region exclusion + whitelist/gutter disjunction
    have hP1 := hAll.bdmaProtected aEn
      (fun _ => feedBioRams4 BioRams4.zero iIdle) Protected 0 (fun _ _ => rfl)
    dsimp only [bioSiliconStateAt] at hP1
    rw [hUnpEn] at hP1
    have hRes := hP1 (by rw [hEnF.2.2.2.2.1]; rfl)
      (fun a ⟨k, hk⟩ hTop => by
        dsimp only [InRange, memFilterCfgOfState] at hk
        rw [hEnF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hEnF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTop] at hk
        rcases k with ⟨nk, hnk⟩
        match nk, hnk with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [cfgBase, cfgLength, satBoundNat] at hk)
      (by rw [hEnF.2.2.2.2.2.2.2.2.2.1]; decide)
      (fun a hw hTop => by
        rw [hEnF.2.2.2.2.2.2.2.2.2.2.1] at hw
        have hp : pageOf (a &&& 0xfffffffc#32) = pageOf a := by
          have hMask : ∀ i : Fin 20, (0xfffffffc#32 : BitVec 32).getLsbD (12 + i.val) = true := by
            decide
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [pageOf, hi, hMask ⟨i, hi⟩]
        have hp' := congrArg pageOf hw
        rw [hp, hTop] at hp'
        exact absurd hp' (by decide))
    exact ⟨hRes.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1, hRes.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2⟩
  · -- 2. Top-page `0xFFFFF` gutter redirect
    have hP2 := hAll.topPageGutter aEn
      (fun _ => feedBioRams4 BioRams4.zero iIdle) 0 (fun _ _ => rfl)
    dsimp only [bioSiliconStateAt] at hP2
    rw [hUnpEn] at hP2
    exact (hP2 (by rw [hEnF.2.2.2.2.1]; rfl)).1
  · -- 3. `sfr_config[6]` invisibility
    have hP3 := hAll.sfrConfigQuirk aEn (feedBioRams4 BioRams4.zero iIdle) rfl
    dsimp only [packBioSiliconState] at hP3
    rw [hUnpEn, applyRMap_id_false] at hP3
    exact ⟨hP3.1.1, hP3.1.2.1⟩
  · -- 4. Active-clock closed-loop `en_sync[0] = 1#1` preservation
    have hP4 := hAll.imemEnSyncPreserved aEn BioRams4.zero iIdle 0 rfl
      (by rw [hUnpEn]; exact hEnF.1) rfl (Or.inr (by rw [hUnpEn, hEnF.2.2.2.2.2.1]; rfl))
    dsimp only at hP4
    rw [hUnpackSelf] at hP4
    exact hP4
  · -- 5. 4-cycle active-clock enabled-core IMEM host-APB integrity
    let fEn : BioBdmaFullState := { chip := sEn, rams := BioRams4.zero }
    have hEnStep : ∀ t : Nat,
        unpackBioSiliconState hBij (fun _ => false)
          (runBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) imemLoadWitnessTr t).1 =
        (runBioBdmaClosedLoop fEn imemLoadWitnessTr t).chip := by
      intro t
      have hTr := bioSiliconClosedLoop_trace hSelf imemDec
        (fun out => by dsimp only [imemDec]; rw [QType.unpack_pack])
        (exists_related_bioQuartzInit hBij (fun _ => false) aEn)
        BioRams4.zero imemLoadWitnessTr t (fun _ _ _ => rfl)
      have hEq := unpackBioSiliconState_of_statesRelated hBij (fun _ => false)
        (hTr.1 t (Nat.le_refl t)).1
      rw [hUnpEn] at hEq; exact hEq
    have hCtrl0 : (bioStateMainSfr fEn.chip).coreFifo.ctrl.regularBits.extractLsb' 0 1 = 1#1 := by
      rw [hEnF.2.2.2.2.2.1]; rfl
    have hEnAll : ∀ t < 4,
        let c := (runBioBdmaClosedLoop fEn imemLoadWitnessTr t).chip
        (bioStatePerCoreGlue c 0).en_sync = 1#1 ∧
        (bioStateMainSfr c).coreFifo.ctrl.regularBits.extractLsb' 0 1 = 1#1 := by
      intro t ht
      induction t with
      | zero => exact ⟨hEnF.1, hCtrl0⟩
      | succ m ih =>
        have ⟨hEm, hCm⟩ := ih (by omega)
        have ⟨hRstM, hPsM⟩ := imemLoadWitnessTr_idle_main m
        have hCtrlN := stepBioBdmaClosedLoop_sfrCtrl_preserved
          (runBioBdmaClosedLoop fEn imemLoadWitnessTr m) (imemLoadWitnessTr m) hRstM (Or.inr hPsM)
        refine ⟨stepBioBdmaClosedLoop_enSync_preserved
            (runBioBdmaClosedLoop fEn imemLoadWitnessTr m) (imemLoadWitnessTr m) 0 hEm hRstM
            (Or.inr hCm), ?_⟩
        change (bioStateMainSfr
          (stepBioBdmaClosedLoop (runBioBdmaClosedLoop fEn imemLoadWitnessTr m)
            (imemLoadWitnessTr m)).1.chip).coreFifo.ctrl.regularBits.extractLsb' 0 1 = 1#1
        rw [hCtrlN]; exact hCm
    exact hAll.imemEnabledNoninterference 0 aEn aEn BioRams4.zero imemLoadWitnessTr (fun _ => iIdle)
      4 (fun _ _ _ => rfl) (fun _ _ _ => rfl) (bioBdmaChipEqExceptHostImemApb_refl 0 _)
      (fun t _ => imemLoadWitnessTr_eq_except_imem0 t)
      (fun t ht => by rw [hEnStep t]; exact (hEnAll t ht).1)
  · -- 6. Active-clock contrast: 9-cycle disabled-core IMEM program load & readback
    have hFunc : ∀ t < 9,
        bioClosedInTickAclk (imemLoadWitnessTr t) = 1#1 ∧
        (imemLoadWitnessTr t).cmatpg = 0#1 ∧
        (imemLoadWitnessTr t).cmbist = 0#1 ∧
        (imemLoadWitnessTr t).reset_n = 1#1 ∧
        bioClosedInApbsPsel (imemLoadWitnessTr t) = 0#1 := by
      intro t ht
      match t, ht with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hIdlPsel : (bioClosedInApbImem (mkImemLoadWitnessIn apbIdleRec) 0).psel = 0#1 :=
      congrArg ApbSlaveIn.psel (ApbSlaveIn.ofQ_toQ apbIdleRec)
    have hDefInit := hsDef ▸ default_bioBdma_imemLoad_init_tr
    have hP6 := hAll.imemDisabledProgramLoad 0 aDef ramsInit imemLoadWitnessTr 0x0a8#12
      0xDEADBEEF#32 (fun _ _ _ => rfl)
      (by rw [hUnpDef]; exact hDefInit.1) (by rw [hUnpDef]; exact hDefInit.2.1)
      (by rw [hUnpDef]; exact hDefInit.2.2)
      hFunc (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _) hIdlPsel hIdlPsel
      (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _)
      (fun k hk => absurd hk (Nat.not_lt_zero k.val))
    have hAddr : (0x0a8#12 : BitVec 12).extractLsb' 2 10 = 42#10 := by decide
    rw [hAddr] at hP6
    exact ⟨hP6.2.2.1, hP6.2.2.2.1 41#10 (by decide), hP6.2.2.2.2.2.2.2⟩
  · -- 8. Alias-page 0 `FLEVEL` readback equivalence
    exact hAll.aliasPageEq aEn (feedBioRams4 BioRams4.zero iFlev)
      0 (BitVec.ofNat 12 addrFlevel) rfl (Or.inl rfl)
      (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _)
  · -- 9. Silicon IRQ Moore output
    have h9 := (hAll.irqSiliconSpec aEn (feedBioRams4 BioRams4.zero iIdle) rfl).1
    rw [hUnpEn] at h9; exact h9
  · -- 10. 18-cycle clocked from-reset IRQ bug witness on `selfStep`
    have h10 := hAll.irqSiliconBugWitness aDef
      (fun j => by rw [hUnpDef, hsDef]; exact default_bioBdma_coreNoEventWr j)
      (fun _ _ => ⟨rfl, rfl⟩)
    exact ⟨h10.2.2.2.2.1, h10.2.2.2.2.2.2.2.2⟩
  · -- 11a. Single-step all-cores-disabled FIFO 0 hold
    have h11 := hAll.disabledCoresFifoHold aDis (feedBioRams4 BioRams4.zero iIdle) 0 rfl
    rw [hUnpDis, hUnpackSelf] at h11
    have hAllDis : ∀ j : Fin 4, (bioStatePerCoreGlue sDis j).en_sync = 0#1 := fun j => by
      rcases j with ⟨nj, hnj⟩; match nj, hnj with
      | 0, _ => exact hDisF.1 | 1, _ => exact hDisF.2.1
      | 2, _ => exact hDisF.2.2.1 | 3, _ => exact hDisF.2.2.2.1
    have hCdcQ : BioHostFifoCdcQuiescent (bioStateCdcL2pBank sDis) := by
      rw [hDisF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact cdcL2pBank_default_quiescent
    have hInv0 : RegFifoInv (bioStateFifo sDis 0) := by
      rw [hDisF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨by decide, by decide⟩
    exact h11 hAllDis hCdcQ rfl hDisF.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hInv0
  · -- 11b. `bioSilicon_transfer_hyperproperty` instantiation (`I := Unit, k := 1`, Moore IRQ)
    have hHyp := bioSilicon_transfer_hyperproperty hBij hSelf imemDec
      (fun out => by dsimp only [imemDec]; rw [QType.unpack_pack]) (I := Unit) (k := 1)
      (fun tr _ =>
        bioOutIrq (BioBdmaOut.qtype.unpack (tr () ⟨0, by decide⟩).2.2) =
          (bioStateIrqGlue (tr () ⟨0, by decide⟩).1).irq)
      (fun q0 rams0 inputs _ => by
        dsimp only [runBioBdmaClosedLoop, runBioBdmaClosedLoopOf, stepBioBdmaClosedLoop,
          stepBioBdmaClosedLoopOf]
        rw [QType.unpack_pack]
        exact (qBioBdma_irq_silicon_spec (q0 ()) (feedBioRams4 (rams0 ()) (inputs () 0))).1)
      (fun _ => aEn) (fun _ => BioRams4.zero) (fun _ _ => iIdle)
      (fun _ _ _ _ => rfl)
    dsimp only [runBioSiliconClosedLoop] at hHyp
    rw [hUnpEn] at hHyp
    exact hHyp

/-- **Reflexive Satisfiability Witness for `BioSiliconStepEquiv`,
`siliconStep_inherits_all_top_props`, & `bioSilicon_transfer_hyperproperty` (`<= std3`):**
Instantiates `BioSiliconStepEquiv` reflexively with bit-packed `qBioBdmaSiliconWrap` under
`BijectiveRMap.id` (checking joint satisfiability of the definitions and hypotheses, not an
independent netlist proof — live netlist equivalence lives in `BioZeroGapCore` /
`BioLiveWholeBlock`) and exercises ALL 11 transferred properties under active clocks
(`BioClockTicks.allActive`) plus `bioSilicon_transfer_hyperproperty`:
1. Full BDMA protected-region exclusion + whitelist/gutter disjunctions (`bdmaProtected`).
2. Top-page `0xFFFFF` gutter redirect (`topPageGutter`).
3. `sfr_config[6]` invisibility & `sfr_config[7]` dual-filter bypass (`sfrConfigQuirk`).
4. Active-clock closed-loop `en_sync` preservation (`imemEnSyncPreserved`).
5. 4-cycle active-clock closed-loop enabled-core IMEM host-APB integrity under
   `imemLoadWitnessTr` vs idle (`imemEnabledNoninterference`).
6. Active-clock contrast: 9-cycle closed-loop disabled-core IMEM program load & readback under
   the same `imemLoadWitnessTr` (`imemDisabledProgramLoad`).
7. `sfr_cfginfo` (`0x10000408`) readback (`sfrCfginfo`).
8. Alias-page 0 `FLEVEL` readback equivalence (`aliasPageEq`).
9. Silicon IRQ Moore output (`irqSiliconSpec`).
10. 18-cycle clocked from-reset `bio_bdma.sv:1067` IRQ bug witness (`irqSiliconBugWitness`).
11. Single-step all-cores-disabled FIFO 0 hold (`disabledCoresFifoHold`) +
    `bioSilicon_transfer_hyperproperty`. -/
theorem bioSiliconStepEquiv_self_nonvacuous :
    let selfStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
        BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size :=
      fun a wInp =>
        let r := qBioBdmaSiliconWrap.stepFn (BioBdmaState.qtype.unpack a) wInp
        (BioBdmaState.qtype.pack r.1, BioBdmaOut.qtype.pack r.2)
    let imemDec : BitVec BioBdmaOut.qtype.size → (QType.array Bioram1kx32Cmd.qtype 4).interp :=
      fun po => bioOutImemCmd (BioBdmaOut.qtype.unpack po)
    let Protected : BitVec 32 → Prop := fun a => pageOf a = 0x60020#20
    let sEn := mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
    let sDis := mkTopWitnessChip 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24
    let aDef := BioBdmaState.qtype.pack (QType.default BioBdmaState.qtype)
    let aEn := BioBdmaState.qtype.pack sEn
    let aDis := BioBdmaState.qtype.pack sDis
    let ramsInit : BioRams4 := fun _ => { mem := fun _ => 0x11223344#32, q := 0#32 }
    let iIdle := mkTopWitnessClosedIn BioClockTicks.allActive apbIdleRec apbIdleRec apbIdleRec
    let iFlev := mkTopWitnessClosedIn BioClockTicks.allActive
      (apbReadAccessRec (BitVec.ofNat 12 addrFlevel))
      apbIdleRec (apbReadAccessRec (BitVec.ofNat 12 addrFlevel))
    -- 0. Reflexive `BioSiliconStepEquiv` satisfaction
    BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack selfStep
      (fun i => i) (fun _ => false) ∧
    -- 1. BDMA protected-region exclusion + whitelist/gutter disjunctions
    (let out := BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aEn (fun _ => (0#1, feedBioRams4 BioRams4.zero iIdle, ())) 0)
     (InAnyRange (bioOutAximAxil out).aw.addr (memFilterCfgOfState (bioStateMainSfr sEn)) ∨
        (bioOutAximAxil out).aw.addr = (bioStateMainSfr sEn).dmaFilter.memGutter) ∧
     ¬ Protected (bioOutAximAxil out).aw.addr ∧
     ¬ Protected (bioOutAximAxil out).ar.addr ∧
     ¬ Protected (bioOutBridgeCutRec out).awaddr ∧
     ¬ Protected (bioOutBridgeCutRec out).araddr) ∧
    -- 2. Top-page `0xFFFFF` gutter redirect on `selfStep`
    (let out := BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aEn (fun _ => (0#1, feedBioRams4 BioRams4.zero iIdle, ())) 0)
     pageOf (cdcOut (bioStateMemCdc sEn)).m.aw.addr = 0xFFFFF#20 →
       (bioOutAximAxil out).aw.addr = (bioStateMainSfr sEn).dmaFilter.memGutter) ∧
    -- 3. `sfr_config[6]` invisibility on `selfStep`
    (let cfg' := qget(sEn.sfrBank.main.coreFifo.config) ^^^ 0x040#10
     let sEn' : BioBdmaState.qtype.interp := qupd(sEn with sfrBank :=
       qupd(qget(sEn.sfrBank) with main :=
         qupd(qget(sEn.sfrBank.main) with coreFifo :=
           qupd(qget(sEn.sfrBank.main.coreFifo) with config := cfg'))))
     let o1 := BioBdmaOut.qtype.unpack
       (selfStep aEn (0#1, feedBioRams4 BioRams4.zero iIdle, ())).2
     let o2 := BioBdmaOut.qtype.unpack
       (selfStep (BioBdmaState.qtype.pack sEn') (0#1, feedBioRams4 BioRams4.zero iIdle, ())).2
     bioOutBridgeCut o2 = bioOutBridgeCut o1 ∧ bioOutAxim o2 = bioOutAxim o1) ∧
    -- 4. Active-clock closed-loop `en_sync[0] = 1#1` preservation on `selfStep`
    ((bioStatePerCoreGlue
       (BioBdmaState.qtype.unpack
         (stepBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) iIdle).1.1) 0).en_sync =
       1#1) ∧
    -- 5. 4-cycle active-clock (`allActive`) enabled-core IMEM host-APB integrity on `selfStep`
    ((∀ t ≤ 4,
        (runBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) imemLoadWitnessTr t).2 =
          (runBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) (fun _ => iIdle) t).2) ∧
     (∀ t < 4,
        BioBdmaOutEqExceptImemPrdata
          (BioBdmaOut.qtype.unpack
            (outBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) imemLoadWitnessTr t))
          (BioBdmaOut.qtype.unpack
            (outBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) (fun _ => iIdle) t)))) ∧
    -- 6. Active-clock contrast: 9-cycle disabled-core IMEM load & readback on `selfStep`
    ((((runBioSiliconClosedLoop selfStep imemDec (aDef, ramsInit) imemLoadWitnessTr 4).2 0).mem
        42#10 = 0xDEADBEEF#32) ∧
     (((runBioSiliconClosedLoop selfStep imemDec (aDef, ramsInit) imemLoadWitnessTr 4).2 0).mem
        41#10 = 0x11223344#32) ∧
     bioOutApbxImem
       (BioBdmaOut.qtype.unpack
         (outBioSiliconClosedLoop selfStep imemDec (aDef, ramsInit) imemLoadWitnessTr 9)) 0 =
       { prdata := 0xDEADBEEF#32, pready := 1#1, pslverr := 0#1 }) ∧
    -- 7. Universal `sfr_cfginfo` (`0x10000408`) readback on `selfStep`
    (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
      qget(inp.func.apbs.psel) = 1#1 → qget(inp.func.apbs.paddr) = 0x004#12 →
      qget(inp.func.apbs.penable) = 1#1 → qget(inp.func.apbs.pwrite) = 0#1 →
      bioOutApbx (BioBdmaOut.qtype.unpack (selfStep a (0#1, inp, ())).2) =
        (0x10000408#32, 1#1, 0#1, ())) ∧
    -- 8. Alias-page 0 `FLEVEL` readback equivalence on `selfStep`
    (let out := BioBdmaOut.qtype.unpack
       (selfStep aEn (0#1, feedBioRams4 BioRams4.zero iFlev, ())).2
     bioOutApbxFifo out 0 = ApbSlaveOut.ofQ (bioOutApbx out)) ∧
    -- 9. Silicon IRQ Moore output on `selfStep`
    (bioOutIrq (BioBdmaOut.qtype.unpack
       (selfStep aEn (0#1, feedBioRams4 BioRams4.zero iIdle, ())).2) =
       (bioStateIrqGlue sEn).irq) ∧
    -- 10. 18-cycle clocked from-reset `bio_bdma.sv:1067` IRQ bug witness on `selfStep`
    ((bioOutIrq (BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aDef (fun t => (0#1, irqBugTraceA t, ())) 18))).getLsbD 1 =
       false ∧
     (bioOutIrq (BioBdmaOut.qtype.unpack
       (bioSiliconOutAt selfStep aDef (fun t => (0#1, irqBugTraceB t, ())) 18))).getLsbD 1 =
       true) ∧
    -- 11. Single-step all-cores-disabled FIFO 0 hold + `bioSilicon_transfer_hyperproperty`
    ((let next := BioBdmaState.qtype.unpack
        (selfStep aDis (0#1, feedBioRams4 BioRams4.zero iIdle, ())).1
      RegFifoInv (bioStateFifo next 0) ∧
      absQueue (bioStateFifo next 0) = absQueue (bioStateFifo sDis 0)) ∧
     bioOutIrq (BioBdmaOut.qtype.unpack
       (outBioSiliconClosedLoop selfStep imemDec (aEn, BioRams4.zero) (fun _ => iIdle) 0)) =
       (bioStateIrqGlue sEn).irq) := by
  intro selfStep imemDec Protected sEn sDis aDef aEn aDis ramsInit iIdle iFlev
  exact bioSiliconStepEquiv_self_nonvacuous_core selfStep bioSiliconStepEquiv_self_witness
    sEn sDis (QType.default BioBdmaState.qtype) aDef aEn aDis rfl rfl rfl rfl rfl rfl

/-! ## 5. Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.bioSiliconStepEquiv_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioSiliconStepEquiv_trace

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.bioSiliconClosedLoop_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioSiliconClosedLoop_trace

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.bioSilicon_transfer_hyperproperty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioSilicon_transfer_hyperproperty

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.siliconStep_inherits_top_props'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconStep_inherits_top_props

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.siliconStep_inherits_all_top_props'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconStep_inherits_all_top_props

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.bioSiliconStepEquiv_self_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioSiliconStepEquiv_self_nonvacuous

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
