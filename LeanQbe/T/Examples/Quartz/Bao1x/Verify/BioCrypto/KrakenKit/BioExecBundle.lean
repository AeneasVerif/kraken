/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace

/-!
# Universal Multi-Step BIO Execution Bundle (`KrakenKit.BioExecBundle`)

Single universal pure-`BioIsa` multi-step execution judgment parameterized by ANY core `cid` and
ANY firmware image `img : BioCryptoImage`, unifying:
- `CoreIoExec` (`bioCoreSteps`, PC trace `pcs`, per-step safety, shared-state framing),
- exact `bioCoreObsTrace` side-channel observation trace `obs : List BioObsStep`,
- `ImemMatchesImage` preservation at every prefix `k ≤ clks.length`,
- `StepPrecondStream` at every prefix `k < clks.length`, and
- `ExactCycleStepPrecond ∧ ImgMatchesStep` at every step for `qPicoRv32` RTL cycle soundness.

Provides standard composition combinators (`nil`, `single`, `cons`, `append`, `repeat`, `congr`,
`to_coreIoExec`, `toExactCycleTrace`, `to_rtl_lift`, `to_stream_lift`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

private theorem bioCoreObsTrace_append_aux (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (es₁ es₂ : List BioCoreEnv) :
    bioCoreObsTrace cid c sh (es₁ ++ es₂) =
      bioCoreObsTrace cid c sh es₁ ++
      bioCoreObsTrace cid (bioCoreSteps cid c sh es₁).1 (bioCoreSteps cid c sh es₁).2 es₂ := by
  induction es₁ generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreObsTrace, bioCoreSteps]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact congrArg _ (ih c' sh')

private theorem nonQuantumEnvs_append (a b : List (BitVec 30)) :
    nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := by
  simp [nonQuantumEnvs]

/-- **Universal Multi-Step BIO Execution Judgment (`BioExecBundle`):**
Certifies that core `cid` executing image `img` from `(c₀, sh₀)` under non-quantum clock samples
`clks` reaches `(c₁, sh₁)`, emitting IO events `ops`, retired PC trace `pcs`, and observation trace
`obs`, while preserving `ImemMatchesImage`, `StepPrecondStream`, even PCs, and
`ExactCycleStepPrecond ∧ ImgMatchesStep` at every step. Zero Kraken types in its definition. -/
structure BioExecBundle (cid : CoreId) (img : BioCryptoImage)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) (obs : List BioObsStep) : Prop where
  io : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs
  obs_eq : bioCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) = obs
  imem_at : ∀ k ≤ clks.length,
    ImemMatchesImage ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems.get cid) img
  pre_at : ∀ k < clks.length, ∀ env,
    let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
    StepPrecondStream cid ck shk env
  pcs_even : ∀ pc ∈ pcs, pc &&& ~~~1#32 = pc
  exact_at : ∀ (k : Nat) (hk : k < clks.length),
    let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
    let env : BioCoreEnv := { quantum := false, clkCount := clks[k] }
    ExactCycleStepPrecond cid ck shk env ∧
    ImgMatchesStep cid img shk (ck.pc &&& ~~~1#32) (stepCore cid ck shk env).1.pc

/-- Zero-step identity bundle. -/
theorem BioExecBundle.nil {cid : CoreId} {img : BioCryptoImage}
    {c : BioCoreState} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) img) :
    BioExecBundle cid img c sh [] c sh [] [] [] where
  io := CoreIoExec.refl cid c sh
  obs_eq := rfl
  imem_at := fun k hk => by
    cases Nat.eq_zero_of_le_zero hk
    exact him
  pre_at := fun _ hk => (Nat.not_lt_zero _ hk).elim
  pcs_even := fun _ h => (List.not_mem_nil h).elim
  exact_at := fun _ hk => (Nat.not_lt_zero _ hk).elim

/-- Single-step bundle constructor. -/
theorem BioExecBundle.single {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clk : BitVec 30} {ops : List BioIoOp} {ma : Option (Bool × BitVec 32 × Nat)}
    (hio : CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc])
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (him1 : ImemMatchesImage (sh₁.imems.get cid) img)
    (hpre : ∀ e : BioCoreEnv, StepPrecondStream cid c₀ sh₀ e)
    (heven : c₀.pc &&& ~~~1#32 = c₀.pc)
    (hma : bioCoreMemAccess cid c₀ sh₀ = ma)
    (hst : (stepCore cid c₀ sh₀ { quantum := false, clkCount := clk }).2.2 = .stepped)
    (hex : ExactCycleStepPrecond cid c₀ sh₀ { quantum := false, clkCount := clk })
    (himg : ImgMatchesStep cid img sh₀ c₀.pc c₁.pc) :
    BioExecBundle cid img c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc]
      [{ pc := c₀.pc, memAccess := ma, status := some .stepped }] where
  io := hio
  obs_eq := by
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreObsTrace, hma]
    rcases h : stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', s⟩
    rw [h] at hst
    subst hst
    rfl
  imem_at := fun k hk => by
    cases k with
    | zero => exact him0
    | succ m =>
      have hm : m = 0 := by
        simp at hk
        omega
      subst hm
      simpa [List.take_length, hio.run_eq] using him1
  pre_at := fun k hk e => by
    have hk0 : k = 0 := by
      simp at hk
      omega
    subst hk0
    exact hpre e
  pcs_even := fun pc hmem => by
    have heq := List.mem_singleton.mp hmem
    subst heq
    exact heven
  exact_at := fun k hk => by
    have hk0 : k = 0 := by
      simp at hk
      omega
    subst hk0
    have hst1 : (stepCore cid c₀ sh₀ { quantum := false, clkCount := clk }).1 = c₁ := by
      have hr := hio.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
      rcases h : stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', s⟩
      rw [h] at hr
      exact (Prod.mk.inj hr).1
    change ExactCycleStepPrecond cid c₀ sh₀ { quantum := false, clkCount := clk } ∧
      ImgMatchesStep cid img sh₀ (c₀.pc &&& ~~~1#32)
        (stepCore cid c₀ sh₀ { quantum := false, clkCount := clk }).1.pc
    rw [heven, hst1]
    exact ⟨hex, himg⟩

/-- Sequential composition of two `BioExecBundle` spans. -/
theorem BioExecBundle.append {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clks₁ clks₂ : List (BitVec 30)} {ops₁ ops₂ : List BioIoOp}
    {pcs₁ pcs₂ : List (BitVec 32)} {obs₁ obs₂ : List BioObsStep}
    (h₁ : BioExecBundle cid img c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁ obs₁)
    (h₂ : BioExecBundle cid img c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂ obs₂) :
    BioExecBundle cid img c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂
      (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) (obs₁ ++ obs₂) where
  io := h₁.io.trans h₂.io
  obs_eq := by
    rw [nonQuantumEnvs_append, bioCoreObsTrace_append_aux, h₁.io.run_eq, h₁.obs_eq, h₂.obs_eq]
  imem_at := fun k hk => by
    by_cases hle : k ≤ clks₁.length
    · rw [List.take_append_of_le_length hle]
      exact h₁.imem_at k hle
    · have hgt : clks₁.length ≤ k := by omega
      rw [List.take_append, List.take_of_length_le hgt, nonQuantumEnvs_append,
        bioCoreSteps_append, h₁.io.run_eq]
      rw [List.length_append] at hk
      exact h₂.imem_at (k - clks₁.length) (by omega)
  pre_at := fun k hk env => by
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (by omega)]
      exact h₁.pre_at k hlt env
    · have hge : clks₁.length ≤ k := by omega
      rw [List.take_append, List.take_of_length_le hge, nonQuantumEnvs_append,
        bioCoreSteps_append, h₁.io.run_eq]
      rw [List.length_append] at hk
      exact h₂.pre_at (k - clks₁.length) (by omega) env
  pcs_even := fun pc hmem =>
    (List.mem_append.mp hmem).elim (h₁.pcs_even pc) (h₂.pcs_even pc)
  exact_at := fun k hk => by
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
      exact h₁.exact_at k hlt
    · have hge : clks₁.length ≤ k := by omega
      rw [List.take_append, List.take_of_length_le hge, List.getElem_append_right hge,
        nonQuantumEnvs_append, bioCoreSteps_append, h₁.io.run_eq]
      rw [List.length_append] at hk
      exact h₂.exact_at (k - clks₁.length) (by omega)

/-- Prepend a single-step `BioExecBundle` onto a multi-step `BioExecBundle`. -/
theorem BioExecBundle.cons {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clk : BitVec 30} {clks : List (BitVec 30)}
    {ops₁ ops₂ : List BioIoOp} {pc₀ : BitVec 32} {pcs : List (BitVec 32)}
    {ob₀ : BioObsStep} {obs : List BioObsStep}
    (h₁ : BioExecBundle cid img c₀ sh₀ [clk] c₁ sh₁ ops₁ [pc₀] [ob₀])
    (h₂ : BioExecBundle cid img c₁ sh₁ clks c₂ sh₂ ops₂ pcs obs) :
    BioExecBundle cid img c₀ sh₀ (clk :: clks) c₂ sh₂
      (ops₁ ++ ops₂) (pc₀ :: pcs) (ob₀ :: obs) :=
  h₁.append h₂

/-- Congruence combinator rewriting initial/final states and trace components along equalities. -/
theorem BioExecBundle.congr {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₀' c₁ c₁' : BioCoreState} {sh₀ sh₀' sh₁ sh₁' : BioSharedState}
    {clks clks' : List (BitVec 30)} {ops ops' : List BioIoOp}
    {pcs pcs' : List (BitVec 32)} {obs obs' : List BioObsStep}
    (h : BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs)
    (hc0 : c₀ = c₀') (hsh0 : sh₀ = sh₀') (hclks : clks = clks')
    (hc1 : c₁ = c₁') (hsh1 : sh₁ = sh₁') (hops : ops = ops')
    (hpcs : pcs = pcs') (hobs : obs = obs') :
    BioExecBundle cid img c₀' sh₀' clks' c₁' sh₁' ops' pcs' obs' := by
  subst hc0 hsh0 hclks hc1 hsh1 hops hpcs hobs
  exact h

/-- Bounded `n`-iteration loop combinator for `BioExecBundle`: composes `n` sequential bodies
preserving an indexed invariant `Inv i c sh` and concatenating per-iteration clocks, IO ops,
PCs, and observations. -/
theorem BioExecBundle.repeat {cid : CoreId} {img : BioCryptoImage}
    (Inv : Nat → BioCoreState → BioSharedState → Prop)
    (clkAt : Nat → List (BitVec 30))
    (opAt : Nat → List BioIoOp)
    (pcAt : Nat → List (BitVec 32))
    (obsAt : Nat → List BioObsStep)
    (n : Nat) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hInv0 : Inv 0 c₀ sh₀)
    (hBody : ∀ i < n, ∀ c sh,
      ImemMatchesImage (sh.imems.get cid) img → Inv i c sh →
      ∃ c' sh',
        BioExecBundle cid img c sh (clkAt i) c' sh' (opAt i) (pcAt i) (obsAt i) ∧
        Inv (i + 1) c' sh') :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀
        ((List.range n).flatMap clkAt) c₁ sh₁
        ((List.range n).flatMap opAt)
        ((List.range n).flatMap pcAt)
        ((List.range n).flatMap obsAt) ∧
      Inv n c₁ sh₁ := by
  induction n with
  | zero =>
    exact ⟨c₀, sh₀, BioExecBundle.nil him0, hInv0⟩
  | succ m ih =>
    obtain ⟨cm, shm, hbM, hInvM⟩ := ih (fun i hi => hBody i (Nat.lt_succ_of_lt hi))
    have himM : ImemMatchesImage (shm.imems.get cid) img := by
      have h := hbM.imem_at _ (Nat.le_refl _)
      rwa [List.take_length, hbM.io.run_eq] at h
    obtain ⟨c₁, sh₁, hbStep, hInv1⟩ := hBody m (Nat.lt_succ_self m) cm shm himM hInvM
    refine ⟨c₁, sh₁, ?_, hInv1⟩
    have hR : ∀ {α : Type} (f : Nat → List α),
        (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := fun f => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [hR clkAt, hR opAt, hR pcAt, hR obsAt]
    exact hbM.append hbStep

/-- Project any `BioExecBundle` to `CoreIoExec`. -/
theorem BioExecBundle.to_coreIoExec {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {ops : List BioIoOp}
    {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (h : BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs) :
    CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs :=
  h.io

/-- Convert any constant-clock `BioExecBundle` directly into `ExactCycleTrace`. -/
theorem BioExecBundle.toExactCycleTrace {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {pcs : List (BitVec 32)} {ops : List BioIoOp} {obs : List BioObsStep}
    (clk0 : BitVec 30)
    (h : BioExecBundle cid img c₀ sh₀ (List.replicate pcs.length clk0) c₁ sh₁ ops pcs obs) :
    ExactCycleTrace cid img { quantum := false, clkCount := clk0 } pcs c₀ sh₀ c₁ sh₁ := by
  let env0 : BioCoreEnv := { quantum := false, clkCount := clk0 }
  suffices ∀ (k : Nat) (_hk : k ≤ pcs.length),
      let p := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))
      ExactCycleTrace cid img env0 (pcs.drop k) p.1 p.2 c₁ sh₁ by
    simpa [List.take_zero, List.drop_zero, nonQuantumEnvs, bioCoreSteps] using
      this 0 (Nat.zero_le _)
  intro k hk
  induction hd : pcs.length - k generalizing k with
  | zero =>
    have hkeq : k = pcs.length := by omega
    subst hkeq
    rw [List.drop_of_length_le (Nat.le_refl _)]
    have htk : (List.replicate pcs.length clk0).take pcs.length = List.replicate pcs.length clk0 :=
      List.take_of_length_le (by simp)
    dsimp only
    rw [htk, h.io.run_eq]
    exact .nil c₁ sh₁
  | succ m ih =>
    have hlt : k < pcs.length := by omega
    have hlen : (List.replicate pcs.length clk0).length = pcs.length := List.length_replicate
    have hpcK := h.io.pcs_at k (by omega)
    have hexK := h.exact_at k (by omega)
    have hclkK : (List.replicate pcs.length clk0)[k]'(by omega) = clk0 := List.getElem_replicate _
    have hstepNext :
        bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take (k + 1))) =
          let p := bioCoreSteps cid c₀ sh₀
            (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))
          let r := stepCore cid p.1 p.2 env0
          (r.1, r.2.1) := by
      have htk1 : (List.replicate pcs.length clk0).take (k + 1) =
          (List.replicate pcs.length clk0).take k ++ [clk0] := by
        rw [List.take_succ_eq_append_getElem (by omega), hclkK]
      rw [htk1]
      have hE : nonQuantumEnvs ((List.replicate pcs.length clk0).take k ++ [clk0]) =
          nonQuantumEnvs ((List.replicate pcs.length clk0).take k) ++ [env0] := by
        simp [nonQuantumEnvs, env0]
      rw [hE, bioCoreSteps_append]
      rfl
    have hrest := ih (k + 1) (by omega) (by omega)
    dsimp only at hexK hpcK hrest ⊢
    rw [hclkK] at hexK
    rw [hstepNext] at hrest
    dsimp only at hrest
    rcases hst : stepCore cid
        (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))).1
        (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))).2
        env0 with ⟨cNext, shNext, stNext⟩
    rw [hst] at hexK hrest
    dsimp only at hexK hrest
    have hpcEven : (bioCoreSteps cid c₀ sh₀
        (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))).1.pc &&& ~~~1#32 = pcs[k] := by
      rw [hpcK]
      exact h.pcs_even _ (List.getElem_mem hlt)
    rw [List.drop_eq_getElem_cons hlt]
    have hnext : match pcs.drop (k + 1) with | [] => True | pc2 :: _ => cNext.pc = pc2 := by
      by_cases hk1 : k + 1 < pcs.length
      · rw [List.drop_eq_getElem_cons hk1]
        have hpcK1 := h.io.pcs_at (k + 1) (by omega)
        rw [hstepNext] at hpcK1
        dsimp only at hpcK1
        rw [hst] at hpcK1
        exact hpcK1
      · rw [List.drop_of_length_le (by omega)]
        trivial
    exact .cons hpcEven hexK.1 hst (hpcEven ▸ hexK.2) hnext hrest

/-- **Direct `qPicoRv32` Exact-Cycle RTL Lift (`BioExecBundle.to_rtl_lift`):**
Lifts any constant-clock `BioExecBundle` directly onto fabricated `1,202`-FF `qPicoRv32.stepFn`
(`runPicoCore`) in **exact** `picoTraceCyclesImg img pcs c₁.pc` clock cycles. -/
theorem BioExecBundle.to_rtl_lift {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {pcs : List (BitVec 32)} {ops : List BioIoOp} {obs : List BioObsStep}
    (clk0 : BitVec 30) {q₀ : PicoRv32State}
    (hrdy₀ : ReadyBoundary cid q₀ c₀ sh₀)
    (h : BioExecBundle cid img c₀ sh₀ (List.replicate pcs.length clk0) c₁ sh₁ ops pcs obs) :
    ∃ q' : PicoRv32State,
      runPicoCore cid q₀ sh₀ { quantum := false, clkCount := clk0 }
        (picoTraceCyclesImg img pcs c₁.pc) = (q', sh₁) ∧
      ReadyBoundary cid q' c₁ sh₁ :=
  qPicoRv32_exact_cycles_trace cid img { quantum := false, clkCount := clk0 }
    (h.toExactCycleTrace clk0) hrdy₀

/-- **Arbitrary-Wait-State `qPicoRv32` Stream RTL Lift (`BioExecBundle.to_stream_lift`):**
Lifts any clock-insensitive `BioExecBundle` family onto `runPicoCoreStream` under arbitrary live
bus wait-state streams `readys` and non-quantum environments `envs`. -/
theorem BioExecBundle.to_stream_lift {cid : CoreId} {img : BioCryptoImage}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {n : Nat} {ops : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (hAll : ∀ clks : List (BitVec 30), clks.length = n →
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hnoQ : ∀ t, (envs t).quantum = false)
    (hlive : BusLive readys)
    {q₀ : PicoRv32State} (hrel₀ : CoreBoundaryRel cid q₀ c₀ sh₀) :
    ∃ (K : Nat) (q' : PicoRv32State),
      K ≥ n ∧
      runPicoCoreStream cid q₀ sh₀ envs readys t0 K = (q', sh₁) ∧
      CoreBoundaryRel cid q' c₁ sh₁ := by
  have hAux : ∀ (m : Nat) (hm : m ≤ n),
      ∃ (K : Nat) (clks : List (BitVec 30)) (q' : PicoRv32State),
        K ≥ m ∧ clks.length = m ∧
        let (cm, shm) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks)
        runPicoCoreStream cid q₀ sh₀ envs readys t0 K = (q', shm) ∧
        CoreBoundaryRel cid q' cm shm := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨0, [], q₀, Nat.le_refl 0, rfl, rfl, hrel₀⟩
    | succ k ih =>
      obtain ⟨K1, clks1, q1, hK1, hLen1, hRun1, hRel1⟩ := ih (Nat.le_of_succ_le hm)
      let padClks : List (BitVec 30) := clks1 ++ List.replicate (n - k) 0#30
      have hPadLen : padClks.length = n := by
        simp [padClks, hLen1]
        omega
      have hB := hAll padClks hPadLen
      have hPre : ∀ t, StepPrecondStream cid
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks1)).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks1)).2 (envs t) := fun t => by
        have hp := hB.pre_at k (hPadLen ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm) (envs t)
        have htk : padClks.take k = clks1 := by
          simp [padClks, hLen1]
        rwa [htk] at hp
      obtain ⟨k2, tRd, tWb, q2, hk2, _, _, _, hRun2, hRel2⟩ :=
        qPicoRv32_refines_stepCore_stream cid q1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks1)).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks1)).2
          envs readys (t0 + K1) hlive hRel1 hPre
      let clkK : BitVec 30 := (envs tRd).clkCount
      have hEnvEq :
          ({ clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } : BioCoreEnv) =
          { quantum := false, clkCount := clkK } := by
        simp [clkK, hnoQ tWb]
      refine ⟨K1 + k2, clks1 ++ [clkK], q2, by omega, by simp [hLen1], ?_⟩
      have hSteps : bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks1 ++ [clkK])) =
          let p := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks1)
          let r := stepCore cid p.1 p.2 { quantum := false, clkCount := clkK }
          (r.1, r.2.1) := by
        rw [nonQuantumEnvs_append, bioCoreSteps_append]
        rfl
      rw [hSteps]
      dsimp only at hRun1 hRun2 hRel2 ⊢
      rw [hEnvEq] at hRun2 hRel2
      rw [runPicoCoreStream_add, hRun1]
      exact ⟨hRun2, hRel2⟩
  obtain ⟨K, clks, q', hK, hLen, hRun, hRel⟩ := hAux n (Nat.le_refl n)
  have hEq := (hAll clks hLen).io.run_eq
  rw [hEq] at hRun hRel
  exact ⟨K, q', hK, hRun, hRel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
