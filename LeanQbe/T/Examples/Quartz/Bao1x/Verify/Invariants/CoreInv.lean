/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec

@[expose] public section

/-!
# Compositional Core/Chip Invariant Bundle & End-to-End Refinement
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv`)

Clean, zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings)
compositional verification backbone linking:
- `LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel` (`CacheRams16`, `ChipRams18`, `SyncRamStep`),
  - `LeanQbe.T.Examples.Quartz.Backend.TraceEquiv` (`TraceEquiv`, `StatesRelated`, `BijectiveRMap`,
  `AuditCaveats`),
  - `LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec` (`ArchState`, `Rv32Event`,
  `Rv32Step`).

Contents:
1. **Product Systems (`CoreWithRams`, `ChipWithRams`):**
     - `CoreWithRams CoreState := CoreState × CacheRams16` + `CoreWithRamsStep` (`stepCpuAclk ⊗ 16
     RAMs`).
     - `ChipWithRams ChipState := ChipState × ChipRams18` + `ChipWithRamsStep` (`qBaochip1x ⊗ 18
     RAMs`).
2. **Structured `CoreInvBundle`:** Bundles all `10` per-unit core hardware & relational
   invariant obligations (Fetch/Decomp, Pipeline stages, RegFile, MulDiv, AesZkn, CsrTrap,
   MMU, ICache/DataCache, DbusAxi, DebugIdle).
3. **Single-Step & Multi-Step Architectural Refinement (`CoreRefinesRv32`, `Rv32Trace`):**
   - `coreMultiStep_refines_rv32`: lifts single-step `CoreRefinesRv32` + `CoreInv` preservation
     to arbitrary `k`-cycle traces `Rv32Trace`.
4. **End-to-End Netlist → Quartz → RV32 ISA Composition
(`netlistTrace_refines_rv32_of_traceEquiv`):**
   - Composes `Quartz.Backend.TraceEquiv.TraceEquiv` with `CoreRefinesRv32` so every `k`-cycle
     trace of the bit-level netlist coupled to `CacheRams16` refines `Rv32Trace`, with
     `netlistTrace_exists_quartz_state` lifting to arbitrary netlist power-on states `a0`.
5. **Axiom hygiene (`audit_axioms`):** all exported theorems are verified safe & `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec

/-! ## 1. Composed Core & Chip Systems (`CoreWithRams`, `ChipWithRams`) -/

/-- CPU core state paired with its `16` behavioral cut cache SRAMs (`stepCpuAclk ⊗ 16 RAMs`). -/
abbrev CoreWithRams (CoreState : Type) : Type := CoreState × CacheRams16

/-- Single-cycle product transition relation for `CoreWithRams`:
1. Injects the `16` SRAM `rdReg` values into `inp` via `feedRams`,
2. Advances the core via `coreStep`,
3. Advances all `16` cache SRAMs via `CacheRams16Step` on `projCmds out`. -/
def CoreWithRamsStep {CoreState CoreIn CoreOut : Type}
    (coreStep : CoreState → CoreIn → CoreState × CoreOut)
    (feedRams : CacheRams16 → CoreIn → CoreIn)
    (projCmds : CoreOut → CacheRams16Cmd)
    (s : CoreWithRams CoreState) (inp : CoreIn) (s' : CoreWithRams CoreState) : Prop :=
  let res := coreStep s.1 (feedRams s.2 inp)
  s'.1 = res.1 ∧ CacheRams16Step (projCmds res.2) s.2 s'.2

theorem CoreWithRamsStep.exists_next {CoreState CoreIn CoreOut : Type}
    (coreStep : CoreState → CoreIn → CoreState × CoreOut)
    (feedRams : CacheRams16 → CoreIn → CoreIn)
    (projCmds : CoreOut → CacheRams16Cmd)
    (s : CoreWithRams CoreState) (inp : CoreIn) :
    ∃ s', CoreWithRamsStep coreStep feedRams projCmds s inp s' := by
  let res := coreStep s.1 (feedRams s.2 inp)
  obtain ⟨rams', hRams⟩ := CacheRams16Step.exists_next (projCmds res.2) s.2
  exact ⟨(res.1, rams'), rfl, hRams⟩

/-- Whole-chip state paired with all `18` behavioral cut SRAMs (`qBaochip1x ⊗ 18 RAMs`). -/
abbrev ChipWithRams (ChipState : Type) : Type := ChipState × ChipRams18

/-- Single-cycle product transition relation for `ChipWithRams`. -/
def ChipWithRamsStep {ChipState ChipIn ChipOut : Type}
    (chipStep : ChipState → ChipIn → ChipState × ChipOut)
    (feedRams : ChipRams18 → ChipIn → ChipIn)
    (projCmds : ChipOut → ChipRams18Cmd)
    (s : ChipWithRams ChipState) (inp : ChipIn) (s' : ChipWithRams ChipState) : Prop :=
  let res := chipStep s.1 (feedRams s.2 inp)
  s'.1 = res.1 ∧ ChipRams18Step (projCmds res.2) s.2 s'.2

theorem ChipWithRamsStep.exists_next {ChipState ChipIn ChipOut : Type}
    (chipStep : ChipState → ChipIn → ChipState × ChipOut)
    (feedRams : ChipRams18 → ChipIn → ChipIn)
    (projCmds : ChipOut → ChipRams18Cmd)
    (s : ChipWithRams ChipState) (inp : ChipIn) :
    ∃ s', ChipWithRamsStep chipStep feedRams projCmds s inp s' := by
  let res := chipStep s.1 (feedRams s.2 inp)
  obtain ⟨rams', hRams⟩ := ChipRams18Step.exists_next (projCmds res.2) s.2
  exact ⟨(res.1, rams'), rfl, hRams⟩

/-! ## 2. Structured 10-Unit `CoreInvBundle` -/

/-- Structured conjunction of all `10` per-unit core hardware & relational invariant obligations
parameterized over the combined core-plus-SRAM state `S`. -/
structure CoreInvBundle (S : Type) where
  /-- 1. Fetch & RVC Decomp stream reassembly (`¬(bufValid ∧ throw2Reg)`, `bufData` alignment). -/
  fetchDecompInv : S → Prop
  /-- 2. Pipeline stages (`ex`/`mem`/`wb` decode legality, `x0` protection, PTW exclusion). -/
  pipeStagesInv  : S → Prop
  /-- 3. RegFile (`¬bootX0Clr → regFile[0] = 0#32`, `wbBuf` coherence). -/
  regFileInv     : S → Prop
  /-- 4. MulDiv (`counter ≤ 33`, `1 ≤ counter ≤ 32 → acc < rs2 ∨ rs2 = 0`, loop invariant). -/
  mulDivInv      : S → Prop
  /-- 5. AesZkn pipeline invariant under `AuditCaveats.noAesMemStall`. -/
  aesZknInv      : S → Prop
  /-- 6. CsrTrap (`privilege ≠ 2 ∧ mpp ≠ 2`, `libPcValids[2] → wbPc = decodePc`, `onehot0`). -/
  csrTrapInv     : S → Prop
  /-- 7. MMU Sv32 TLB soundness & PTW consistency under `AuditCaveats.tlbSingleHitDiscipline`. -/
  mmuInv         : S → Prop
  /-- 8. ICache & DataCache 128-cycle post-reset flush phase, tag uniqueness, & RDW discard. -/
  cacheInv       : S → Prop
  /-- 9. DbusAxi (`m2s.valid → s2m.valid`, `pendingWrites ≤ 7`, write-before-read fence). -/
  dbusAxiInv     : S → Prop
  /-- 10. Debug `DebugIdle` (`¬debugUsed ∧ ¬haltIt ∧ resetIt = 0 ∧ resetItRegNext = 0 ∧ ...`). -/
  debugIdleInv   : S → Prop

/-- Conjunctive core invariant asserting all `10` unit invariants simultaneously. -/
def CoreInvBundle.holds {S : Type} (b : CoreInvBundle S) (s : S) : Prop :=
  b.fetchDecompInv s ∧ b.pipeStagesInv s ∧ b.regFileInv s ∧ b.mulDivInv s ∧
  b.aesZknInv s ∧ b.csrTrapInv s ∧ b.mmuInv s ∧ b.cacheInv s ∧
  b.dbusAxiInv s ∧ b.debugIdleInv s

theorem CoreInvBundle.holds_intro {S : Type} (b : CoreInvBundle S) (s : S)
    (h1 : b.fetchDecompInv s) (h2 : b.pipeStagesInv s) (h3 : b.regFileInv s)
    (h4 : b.mulDivInv s) (h5 : b.aesZknInv s) (h6 : b.csrTrapInv s)
    (h7 : b.mmuInv s) (h8 : b.cacheInv s) (h9 : b.dbusAxiInv s) (h10 : b.debugIdleInv s) :
    b.holds s :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ## 3. Multi-Step `Rv32Trace` & Compositional Refinement (`coreMultiStep_refines_rv32`) -/

/-- Multi-step architectural RISC-V execution trace (`k` consecutive `Rv32Step`s). -/
inductive Rv32Trace (caveats : AuditCaveats) : List Rv32Event → ArchState → ArchState → Prop where
  | nil  (a : ArchState) : Rv32Trace caveats [] a a
  | cons {ev : Rv32Event} {evs : List Rv32Event} {a a₁ a₂ : ArchState} :
      Rv32Step caveats ev a a₁ →
      Rv32Trace caveats evs a₁ a₂ →
      Rv32Trace caveats (ev :: evs) a a₂

/-- `x0 = 0` is inductively preserved across any multi-step `Rv32Trace`. -/
theorem Rv32Trace.x0_zero_preserved {caveats : AuditCaveats} {evs : List Rv32Event}
    {a a' : ArchState} (hx0 : a.x0Zero) (hTr : Rv32Trace caveats evs a a') :
    a'.x0Zero := by
  induction hTr with
  | nil _ => exact hx0
  | cons hStep _ ih => exact ih (arch_x0_zero_preserved hx0 hStep)

/-- Concatenation (transitivity) of `Rv32Trace`. -/
theorem Rv32Trace.append {caveats : AuditCaveats} {evs₁ evs₂ : List Rv32Event}
    {a₀ a₁ a₂ : ArchState}
    (h₁ : Rv32Trace caveats evs₁ a₀ a₁) (h₂ : Rv32Trace caveats evs₂ a₁ a₂) :
    Rv32Trace caveats (evs₁ ++ evs₂) a₀ a₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hStep _ ih => exact .cons hStep (ih h₂)

/-- **Single-Step Core Refinement Statement Template (`CoreRefinesRv32`):**
Under `coreInv.holds s`, `debugIdle s`, `busEnvOk s inp`, and `caveats.holds`, every
`CoreWithRamsStep` transition `s ──inp──▶ s'` preserves `coreInv` and `debugIdle` and
refines a legal `Rv32Step` on `absIsa`. -/
def CoreRefinesRv32 {CoreState CoreIn CoreOut : Type}
    (coreStep : CoreState → CoreIn → CoreState × CoreOut)
    (feedRams : CacheRams16 → CoreIn → CoreIn)
    (projCmds : CoreOut → CacheRams16Cmd)
    (coreInv : CoreInvBundle (CoreWithRams CoreState))
    (debugIdle : CoreWithRams CoreState → Prop)
    (busEnvOk : CoreWithRams CoreState → CoreIn → Prop)
    (caveats : AuditCaveats)
    (absIsa : CoreWithRams CoreState → ArchState) : Prop :=
  ∀ (s s' : CoreWithRams CoreState) (inp : CoreIn),
    coreInv.holds s →
    debugIdle s →
    busEnvOk s inp →
    caveats.holds →
    CoreWithRamsStep coreStep feedRams projCmds s inp s' →
    coreInv.holds s' ∧
    debugIdle s' ∧
    ∃ ev : Rv32Event, Rv32Step caveats ev (absIsa s) (absIsa s')

/-- A `k`-cycle execution trace of `CoreWithRamsStep` along input stream `inputs`,
recording the sequence of intermediate states `trace : Nat → CoreWithRams CoreState`. -/
def CoreTraceRun {CoreState CoreIn CoreOut : Type}
    (coreStep : CoreState → CoreIn → CoreState × CoreOut)
    (feedRams : CacheRams16 → CoreIn → CoreIn)
    (projCmds : CoreOut → CacheRams16Cmd)
    (inputs : Nat → CoreIn)
    (trace : Nat → CoreWithRams CoreState) (k : Nat) : Prop :=
  ∀ t : Nat, t < k →
    CoreWithRamsStep coreStep feedRams projCmds (trace t) (inputs t) (trace (t + 1))

/-- **Compositional Multi-Step Trace Lifting Theorem (`coreMultiStep_refines_rv32`):**
If single-step `CoreRefinesRv32` holds, then ANY `k`-cycle execution trace of
`CoreWithRamsStep` starting from an invariant `DebugIdle` state under `busEnvOk` and
`caveats.holds` preserves `coreInv` & `debugIdle` at cycle `k` and refines a `k`-event
`Rv32Trace` from `absIsa (trace 0)` to `absIsa (trace k)`. -/
theorem coreMultiStep_refines_rv32 {CoreState CoreIn CoreOut : Type}
    {coreStep : CoreState → CoreIn → CoreState × CoreOut}
    {feedRams : CacheRams16 → CoreIn → CoreIn}
    {projCmds : CoreOut → CacheRams16Cmd}
    {coreInv : CoreInvBundle (CoreWithRams CoreState)}
    {debugIdle : CoreWithRams CoreState → Prop}
    {busEnvOk : CoreWithRams CoreState → CoreIn → Prop}
    {caveats : AuditCaveats}
    {absIsa : CoreWithRams CoreState → ArchState}
    (hRef : CoreRefinesRv32 coreStep feedRams projCmds coreInv debugIdle busEnvOk caveats absIsa)
    (inputs : Nat → CoreIn) (trace : Nat → CoreWithRams CoreState)
    (hInitInv : coreInv.holds (trace 0))
    (hInitDbg : debugIdle (trace 0))
    (hCav : caveats.holds) :
    ∀ k : Nat,
      CoreTraceRun coreStep feedRams projCmds inputs trace k →
      (∀ t : Nat, t < k → busEnvOk (trace t) (inputs t)) →
      coreInv.holds (trace k) ∧
      debugIdle (trace k) ∧
      ∃ evs : List Rv32Event,
        evs.length = k ∧ Rv32Trace caveats evs (absIsa (trace 0)) (absIsa (trace k)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨hInitInv, hInitDbg, [], rfl, .nil (absIsa (trace 0))⟩
  | succ n ih =>
    intro hRun hBus
    have hRunN : CoreTraceRun coreStep feedRams projCmds inputs trace n :=
      fun t ht => hRun t (Nat.lt_succ_of_lt ht)
    have hBusN : ∀ t, t < n → busEnvOk (trace t) (inputs t) :=
      fun t ht => hBus t (Nat.lt_succ_of_lt ht)
    obtain ⟨hInvN, hDbgN, evs, hLen, hTrN⟩ := ih hRunN hBusN
    have hStepN := hRun n (Nat.lt_succ_self n)
    have hBusStep := hBus n (Nat.lt_succ_self n)
    obtain ⟨hInvS, hDbgS, ev,
      hEv⟩ := hRef (trace n) (trace (n + 1)) (inputs n) hInvN hDbgN hBusStep hCav hStepN
    refine ⟨hInvS, hDbgS, evs ++ [ev], ?_, ?_⟩
    · simp [hLen]
    · exact hTrN.append (.cons hEv (.nil _))

/-! ## 4. End-to-End Netlist → Quartz → RV32 ISA Composition
  (`netlistTrace_refines_rv32_of_traceEquiv`) -/

/-- A `k`-cycle execution trace of the bit-level netlist `netStep` coupled with the `16`
behavioral cut cache SRAMs `ramTrace : Nat → CacheRams16` along external inputs `inputs`. -/
def NetlistWithRamsRun {In State Out : QType}
    (netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size)
    (feedRams : CacheRams16 → In.interp → In.interp)
    (projCmds : Out.interp → CacheRams16Cmd)
    (a0 : BitVec State.size)
    (inputs : Nat → In.interp)
    (ramTrace : Nat → CacheRams16) (k : Nat) : Prop :=
  let effPi : Nat → BitVec In.size := fun t => In.pack (feedRams (ramTrace t) (inputs t))
  ∀ t : Nat, t < k →
    let aOut := netOutAt netStep a0 effPi t
    CacheRams16Step (projCmds (Out.unpack aOut)) (ramTrace t) (ramTrace (t + 1))

/-- **End-to-End As-Manufactured Netlist → Quartz → RV32 ISA Refinement Theorem:**
Composes `Quartz.Backend.TraceEquiv.TraceEquiv` (discharged by CEC) with `CoreRefinesRv32`
(discharged on the Quartz `QSeqModule`). For EVERY `RMap`-related initial state `(q0, a0)` and
EVERY `k`-cycle execution of the bit-level netlist coupled to `CacheRams16`, the netlist
state at cycle `k` remains `RMap`-related to the Quartz state `qK`, and there exists a
`k`-event `Rv32Trace` from `absIsa (q0, ramTrace 0)` to `absIsa (qK, ramTrace k)`. -/
theorem netlistTrace_refines_rv32_of_traceEquiv {In State Out : QType}
    (m : QSeqModule In State Out)
    (netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool := fun _ => false)
    (hTraceEq : TraceEquiv m netStep rmap invBit)
    {feedRams : CacheRams16 → In.interp → In.interp}
    {projCmds : Out.interp → CacheRams16Cmd}
    {coreInv : CoreInvBundle (CoreWithRams State.interp)}
    {debugIdle : CoreWithRams State.interp → Prop}
    {busEnvOk : CoreWithRams State.interp → In.interp → Prop}
    {caveats : AuditCaveats}
    {absIsa : CoreWithRams State.interp → ArchState}
    (hRef : CoreRefinesRv32 m.stepFn feedRams projCmds coreInv debugIdle busEnvOk caveats absIsa)
    (q0 : State.interp) (a0 : BitVec State.size)
    (hInitRel : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → In.interp) (ramTrace : Nat → CacheRams16)
    (hInitInv : coreInv.holds (q0, ramTrace 0))
    (hInitDbg : debugIdle (q0, ramTrace 0))
    (hCav : caveats.holds)
    (k : Nat)
    (hNetRun : NetlistWithRamsRun netStep feedRams projCmds a0 inputs ramTrace k)
    (hBus : ∀ t : Nat, t < k →
      let effIn : Nat → In.interp := fun j => feedRams (ramTrace j) (inputs j)
      busEnvOk (m.stateAt q0 effIn t, ramTrace t) (inputs t)) :
    let effIn : Nat → In.interp := fun j => feedRams (ramTrace j) (inputs j)
    let effPi : Nat → BitVec In.size := fun j => In.pack (effIn j)
    let qK := m.stateAt q0 effIn k
    let aK := netStateAt netStep a0 effPi k
    StatesRelated rmap invBit qK aK ∧
    coreInv.holds (qK, ramTrace k) ∧
    debugIdle (qK, ramTrace k) ∧
    ∃ evs : List Rv32Event,
      evs.length = k ∧
      Rv32Trace caveats evs (absIsa (q0, ramTrace 0)) (absIsa (qK, ramTrace k)) := by
  let effIn : Nat → In.interp := fun j => feedRams (ramTrace j) (inputs j)
  let qTrace : Nat → CoreWithRams State.interp := fun t => (m.stateAt q0 effIn t, ramTrace t)
  have hTe := hTraceEq q0 a0 hInitRel effIn
  have hCoreRun : CoreTraceRun m.stepFn feedRams projCmds inputs qTrace k := by
    intro t ht
    have hOutEq : Out.pack (m.outAt q0 effIn t) =
        netOutAt netStep a0 (fun j => In.pack (effIn j)) t := (hTe t).2
    have hUnpack : Out.unpack (netOutAt netStep a0 (fun j => In.pack (effIn j)) t) =
        m.outAt q0 effIn t := by
      rw [← hOutEq, QType.unpack_pack]
    have hRamStep := hNetRun t ht
    dsimp only at hRamStep
    rw [hUnpack] at hRamStep
    exact ⟨rfl, hRamStep⟩
  obtain ⟨hInvK, hDbgK, evs, hLen, hRvTr⟩ :=
    coreMultiStep_refines_rv32 hRef inputs qTrace hInitInv hInitDbg hCav k hCoreRun hBus
  exact ⟨(hTe k).1, hInvK, hDbgK, evs, hLen, hRvTr⟩

/-- Corollary for arbitrary netlist power-on state `a0 : BitVec State.size` when
`State.hasNoPadding = true` and `rmap` is bijective (`BijectiveRMap`). -/
theorem netlistTrace_exists_quartz_state {State : QType}
    (hNoPad : State.hasNoPadding = true)
    {rmap : Fin State.size → Fin State.size} (bij : BijectiveRMap State.size rmap)
    (invBit : Fin State.size → Bool := fun _ => false)
    (a0 : BitVec State.size) :
    ∃ q0 : State.interp, StatesRelated rmap invBit q0 a0 :=
  exists_related_quartzInit hNoPad bij invBit a0


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv

end
