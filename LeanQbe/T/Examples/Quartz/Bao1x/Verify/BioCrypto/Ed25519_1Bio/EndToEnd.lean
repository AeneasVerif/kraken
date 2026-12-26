/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Finish
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarS
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# End-to-End 1-BIO Ed25519 Verification (`Ed25519_1Bio.EndToEnd`)

Top-level ZERO-Kraken-semantics verification headlines for BOTH shipped Baochip-1x 1-BIO
Ed25519 firmware binaries:
1. **`ed25519_1core.bin`** (3,864 B, 2×4 signed comb + 590-step SafeGCD + affine point encode):
   - `ed25519_1core_bioCoreExec`: exact `BioIsa.stepCore` multi-step execution from `pc = 0`
     to `c.unimp` at `0x708`, matching `Ed25519.edScalarmultBaseSpec` (parameterized solely
     by `SafeGcd590Assumptions`), preserving `.text`/`.rodata` (`BioImageLoaded`) and frame.
   - `ed25519_1core_uniform_pc_ct`: timing-only CT (secret-independent PC trace `core1FullPcs`
     and uniform step count across all valid secret scalars).
   - `ed25519_1core_bioSystemSteps`: `BioSystemSteps` lift on core 0 using ONLY `.coreStep 0 clk`
     (ZERO `.host _` events).
   - `ed25519_1core_qPicoRv32`: fabricated Quartz 1,202-FF `qPicoRv32` lift via
     `qPicoRv32_of_bioCoreExec_family` (`CoreRefines.qPicoRv32_refines_bioCoreSteps_stream`).
2. **`ed25519_4core_scalar_s.bin`** (3,812 B, Barrett-508 `(r + h * a) mod L`, proved in
   `ScalarS.lean`):
   - `ed25519_4core_scalar_s_bioSystemSteps_core0`: `BioSystemSteps` lift on core 0 using ONLY
     `.coreStep 0 clk` (ZERO `.host _` events).
3. **Concurrency Safety & Fair Termination (`Safely` + `LiveRank`)**:
   - `ed25519_1core_core0_safely`, `ed25519_1core_core0_fair_terminates`
   - `ed25519_4core_scalar_s_core0_safely`, `ed25519_4core_scalar_s_core0_fair_terminates`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes SafeGcd590Assumptions)

@[expose] public section

/-! ## 1. Pure Length & Slice Helpers (Zero Unfolding of `core1BodyPcs`) -/

private theorem core1_pretrap_len_local :
    core1PreTrapPcs.length = 5 + core1BodyPcs.length + (1 + core1EncodePostClkPcs.length) := by
  have hPre : ((core1StartPcs ++ [0x000004ec#32]) ++ core1BodyPcs) ++
      ([0x000006f8#32] ++ core1EncodePostClkPcs) = core1PreTrapPcs :=
    (List.append_assoc ((core1StartPcs ++ [0x000004ec#32]) ++ core1BodyPcs)
      [0x000006f8#32] core1EncodePostClkPcs).symm
  rw [← hPre, List.length_append, List.length_append, List.length_append, List.length_append]
  have h1 : core1StartPcs.length = 4 := rfl
  have h2 : ([0x000004ec#32] : List (BitVec 32)).length = 1 := rfl
  have h3 : ([0x000006f8#32] : List (BitVec 32)).length = 1 := rfl
  rw [h1, h2, h3, show (4 : Nat) + 1 = 5 from rfl]

private theorem core1_full_len_eq :
    core1FullPcs.length = core1PreTrapPcs.length + 1 := by
  have h1 : ([0x00000708#32] : List (BitVec 32)).length = 1 := rfl
  have h2 : core1FullPcs = core1PreTrapPcs ++ [0x00000708#32] := rfl
  rw [h2, List.length_append, h1]

/-! ## 2. Top-Level ZERO-Kraken Headlines for `ed25519_1core.bin` -/

/-- **Headline 1 (`ed25519_1core_bioCoreExec`, ZERO Kraken types):**
For ANY core `cid`, ANY 8-word scalar `r` satisfying `ValidCombScalar (limbs32Val r)` (covering
all Ed25519 nonces `< edL` and all clamped scalars `< 2^255`), and ANY environment stream `envs`
of length `core1FullPcs.length`, executing the exact linked bytes of `ed25519_1core.bin` on
`BioIsa.stepCore`:
- executes along the secret-independent PC trace `core1FullPcs` with zero pre-halt traps,
- consumes `r` from FIFO0 and drains FIFO1,
- pushes the 8 little-endian words of `Ed25519.edScalarmultBaseSpec (words32ToBytes r)` to FIFO2,
- pushes 1 word (the 30-bit hardware cycle delta) to FIFO3,
- halts cleanly in `.trapped = true` at `pc = 0x708`,
- preserves `.text`/`.rodata` (`BioImageLoaded`) and all other cores/memory (`BioSharedFrame`). -/
theorem ed25519_1core_bioCoreExec
    (cid : CoreId) (hSG : SafeGcd590Assumptions)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (envs : List BioCoreEnv)
    (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (hLen : envs.length = core1FullPcs.length)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none)
    (hPc : c₀.pc = 0#32)
    (hLoad : BioImageLoaded cid sh₀ ed25519_1core)
    (hF0 : sh₀.fifos.e0.entries = r) (hF1 : sh₀.fifos.e1.entries = [])
    (hF2 : sh₀.fifos.e2.entries = []) (hF3 : sh₀.fifos.e3.entries = []) :
    ∃ c' sh',
      BioCoreExec cid core1FullPcs c₀ sh₀ c' sh' envs ∧
      c'.trapped = true ∧
      c'.pc = 0x00000708#32 ∧
      sh'.fifos.e0.entries = [] ∧
      sh'.fifos.e1.entries = [] ∧
      sh'.fifos.e2.entries.length = 8 ∧
      words32ToBytes sh'.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      sh'.fifos.e3.entries.length = 1 ∧
      sh'.fifos.e3.entries = [(0#2 : BitVec 2) ++
        ((envs.getD (5 + core1BodyPcs.length) {}).clkCount - (envs.getD 4 {}).clkCount)] ∧
      BioImageLoaded cid sh' ed25519_1core ∧
      BioSharedFrame cid sh₀ sh' := by
  obtain ⟨nPre, hnPre⟩ : ∃ n : Nat, n = core1PreTrapPcs.length := ⟨_, rfl⟩
  obtain ⟨nBody, hnBody⟩ : ∃ n : Nat, n = core1BodyPcs.length := ⟨_, rfl⟩
  obtain ⟨nPost, hnPost⟩ : ∃ n : Nat, n = core1EncodePostClkPcs.length := ⟨_, rfl⟩
  have hPreEq : nPre = 5 + nBody + (1 + nPost) := by
    rw [hnPre, hnBody, hnPost]
    exact core1_pretrap_len_local
  have hFullLen : core1FullPcs.length = nPre + 1 := by
    rw [hnPre]
    exact core1_full_len_eq
  obtain ⟨ePre, hePre⟩ : ∃ xs, xs = envs.take nPre := ⟨_, rfl⟩
  obtain ⟨eTail, heTail⟩ : ∃ xs, xs = envs.drop nPre := ⟨_, rfl⟩
  have hSp : envs = ePre ++ eTail := by
    rw [hePre, heTail]
    exact (List.take_append_drop nPre envs).symm
  have htL : ePre.length = core1PreTrapPcs.length := by
    rw [hePre, List.length_take, ← hnPre]
    omega
  have hdL : eTail.length = 1 := by
    rw [heTail, List.length_drop]
    omega
  rcases hd : eTail with _ | ⟨eTrap, _ | _⟩
  · simp only [hd, List.length_nil] at hdL
    omega
  · -- Construct initial `FastState` coupled to `(c₀, sh₀)`
    let fs₀ : FastState :=
      { pc := 0#32, regs := c₀.regs, x26 := c₀.gpioMask, x27 := c₀.eventMask,
        mem := fun a => (sh₀.imems.get cid).readWord a,
        f0 := sh₀.fifos.e0, f1 := sh₀.fifos.e1, f2 := sh₀.fifos.e2, f3 := sh₀.fifos.e3 }
    have hRel₀ : FastRel cid c₀ sh₀ fs₀ :=
      ⟨hNotTrapped, hNoPending, show (0#32 : BitVec 32).getLsbD 0 = false by decide,
        hPc, rfl, rfl, rfl, fun _ => rfl, by
          rcases h : sh₀.fifos with ⟨_, _, _, _⟩
          simp only [fs₀, h]⟩
    have hIm₀ : Core1ImemOk fs₀ := by
      intro w hw
      have hlt : w < ed25519_1core.imageBytes / 4 := by
        have hdiv : ed25519_1core.imageBytes / 4 = 966 := by decide
        omega
      exact (hLoad w hlt).trans (core1Tree_get w (by omega)).symm
    have ⟨fs₁, hExec₁, hPc₁, hF0₁, hF1₁, hF2L₁, hF2B₁, hF3₁, _⟩ :=
      core1_full_exec_spec cid hSG fs₀ ePre r hrL hValid htL hIm₀ rfl hF0 hF1 hF2 hF3
    have ⟨c', sh', hFullExec, hTr, hPc', hRel', hLoad', hFr'⟩ :=
      hExec₁.finishTrap eTrap hPc₁ c₀ sh₀ hRel₀ hLoad
    have hClk4 : ePre.getD 4 {} = envs.getD 4 {} := by
      rw [hePre]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : 4 < nPre)]
    have hClkEnd : ePre.getD (5 + core1BodyPcs.length) {} =
        envs.getD (5 + core1BodyPcs.length) {} := by
      rw [hePre, ← hnBody]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : 5 + nBody < nPre)]
    have hF3' : sh'.fifos.e3.entries = [(0#2 : BitVec 2) ++
        ((envs.getD (5 + core1BodyPcs.length) {}).clkCount - (envs.getD 4 {}).clkCount)] := by
      rw [hRel'.fifosEq, hF3₁, hClk4, hClkEnd]
    refine ⟨c', sh', ?_, hTr, hPc', ?_, ?_, ?_, ?_, ?_, hF3', hLoad', hFr'⟩
    · rw [hSp, hd]
      exact hFullExec
    · rw [hRel'.fifosEq]
      exact hF0₁
    · rw [hRel'.fifosEq]
      exact hF1₁
    · rw [hRel'.fifosEq]
      exact hF2L₁
    · rw [hRel'.fifosEq]
      exact hF2B₁
    · rw [hF3']
      rfl
  · simp only [hd, List.length_cons] at hdL
    omega

/-- **Headline 2 (`ed25519_1core_uniform_pc_ct`, ZERO Kraken types):**
Timing-only constant-time execution: for ANY two secret scalars `r₁, r₂` satisfying
`ValidCombScalar`, `ed25519_1core.bin` executes the **exact same secret-independent PC trace**
`core1FullPcs` (and identical step count `core1FullPcs.length`). -/
theorem ed25519_1core_uniform_pc_ct
    (cid : CoreId) (hSG : SafeGcd590Assumptions)
    (c₁ c₂ : BioCoreState) (sh₁ sh₂ : BioSharedState) (envs : List BioCoreEnv)
    (r₁ r₂ : List (BitVec 32))
    (hr₁ : r₁.length = 8) (hr₂ : r₂.length = 8)
    (hv₁ : ValidCombScalar (limbs32Val r₁)) (hv₂ : ValidCombScalar (limbs32Val r₂))
    (hLen : envs.length = core1FullPcs.length)
    (hnt₁ : c₁.trapped = false) (hnp₁ : c₁.pendingWb = none) (hpc₁ : c₁.pc = 0#32)
    (hnt₂ : c₂.trapped = false) (hnp₂ : c₂.pendingWb = none) (hpc₂ : c₂.pc = 0#32)
    (hL₁ : BioImageLoaded cid sh₁ ed25519_1core)
    (hL₂ : BioImageLoaded cid sh₂ ed25519_1core)
    (hf10 : sh₁.fifos.e0.entries = r₁) (hf11 : sh₁.fifos.e1.entries = [])
    (hf12 : sh₁.fifos.e2.entries = []) (hf13 : sh₁.fifos.e3.entries = [])
    (hf20 : sh₂.fifos.e0.entries = r₂) (hf21 : sh₂.fifos.e1.entries = [])
    (hf22 : sh₂.fifos.e2.entries = []) (hf23 : sh₂.fifos.e3.entries = []) :
    ∃ c₁' sh₁' c₂' sh₂',
      BioCoreExec cid core1FullPcs c₁ sh₁ c₁' sh₁' envs ∧
      BioCoreExec cid core1FullPcs c₂ sh₂ c₂' sh₂' envs ∧
      c₁'.trapped = true ∧ c₂'.trapped = true := by
  have ⟨c₁', sh₁', he₁, ht₁, _⟩ :=
    ed25519_1core_bioCoreExec cid hSG c₁ sh₁ envs r₁ hr₁ hv₁ hLen
      hnt₁ hnp₁ hpc₁ hL₁ hf10 hf11 hf12 hf13
  have ⟨c₂', sh₂', he₂, ht₂, _⟩ :=
    ed25519_1core_bioCoreExec cid hSG c₂ sh₂ envs r₂ hr₂ hv₂ hLen
      hnt₂ hnp₂ hpc₂ hL₂ hf20 hf21 hf22 hf23
  exact ⟨c₁', sh₁', c₂', sh₂', he₁, he₂, ht₁, ht₂⟩

/-- **Headline 3 (`ed25519_1core_bioSystemSteps`, ZERO Kraken types):**
`BioSystemSteps` lift of `ed25519_1core.bin` on BIO core 0 using **ONLY `.coreStep 0 clk`**
events (ZERO `.host _` events). -/
theorem ed25519_1core_bioSystemSteps
    (hSG : SafeGcd590Assumptions) (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (hLen : clks.length = core1FullPcs.length)
    (hEn : sys₀.coreEnabled.get ⟨0, by decide⟩ = true)
    (hNotTrapped : (sys₀.cores.get ⟨0, by decide⟩).trapped = false)
    (hNoPending : (sys₀.cores.get ⟨0, by decide⟩).pendingWb = none)
    (hPc : (sys₀.cores.get ⟨0, by decide⟩).pc = 0#32)
    (hLoad : BioImageLoaded ⟨0, by decide⟩ sys₀.shared ed25519_1core)
    (hF0 : sys₀.shared.fifos.e0.entries = r) (hF1 : sys₀.shared.fifos.e1.entries = [])
    (hF2 : sys₀.shared.fifos.e2.entries = []) (hF3 : sys₀.shared.fifos.e3.entries = []) :
    ∃ c' sh',
      BioSystemSteps (clks.map fun clk => .coreStep ⟨0, by decide⟩ clk) sys₀
        { sys₀ with cores := sys₀.cores.set ⟨0, by decide⟩ c', shared := sh' } ∧
      c'.trapped = true ∧
      c'.pc = 0x00000708#32 ∧
      sh'.fifos.e2.entries.length = 8 ∧
      words32ToBytes sh'.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      sh'.fifos.e3.entries.length = 1 ∧
      sh'.fifos.e3.entries = [(0#2 : BitVec 2) ++
        (clks.getD (5 + core1BodyPcs.length) 0#30 - clks.getD 4 0#30)] ∧
      BioImageLoaded ⟨0, by decide⟩ sh' ed25519_1core ∧
      BioSharedFrame ⟨0, by decide⟩ sys₀.shared sh' := by
  let cid0 : CoreId := ⟨0, by decide⟩
  let envs : List BioCoreEnv := clks.map fun clk => { quantum := false, clkCount := clk }
  have hEnvsLen : envs.length = core1FullPcs.length := by
    simp only [envs, List.length_map, hLen]
  have ⟨c', sh', hExec, hTr, hPc', _, _, hF2L, hBytes, hF3L, hF3', hLoad', hFr'⟩ :=
    ed25519_1core_bioCoreExec cid0 hSG (sys₀.cores.get cid0) sys₀.shared envs r
      hrL hValid hEnvsLen hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hSys := hExec.to_bioSystemSteps sys₀ hEn rfl rfl (by
    intro e he
    simp only [envs, List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩
    rfl)
  have hMapEq : envs.map (fun e => BioEvent.coreStep cid0 e.clkCount) =
      clks.map fun clk => BioEvent.coreStep cid0 clk := by
    simp only [envs, List.map_map]
    rfl
  obtain ⟨nPre, hnPre⟩ : ∃ n : Nat, n = core1PreTrapPcs.length := ⟨_, rfl⟩
  obtain ⟨nBody, hnBody⟩ : ∃ n : Nat, n = core1BodyPcs.length := ⟨_, rfl⟩
  obtain ⟨nPost, hnPost⟩ : ∃ n : Nat, n = core1EncodePostClkPcs.length := ⟨_, rfl⟩
  have hPreEq : nPre = 5 + nBody + (1 + nPost) := by
    rw [hnPre, hnBody, hnPost]
    exact core1_pretrap_len_local
  have hFullLen : core1FullPcs.length = nPre + 1 := by
    rw [hnPre]
    exact core1_full_len_eq
  have hClkAt : ∀ k : Nat, k < clks.length → (envs.getD k {}).clkCount = clks.getD k 0#30 := by
    intro k hk
    simp only [envs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  rw [hMapEq] at hSys
  rw [hClkAt (5 + core1BodyPcs.length) (by
        rw [hLen, hFullLen, ← hnBody]
        omega),
    hClkAt 4 (by
        rw [hLen, hFullLen]
        omega)] at hF3'
  exact ⟨c', sh', hSys, hTr, hPc', hF2L, hBytes, hF3L, hF3', hLoad', hFr'⟩

/-- **Headline 4 (`ed25519_1core_qPicoRv32`, ZERO Kraken types):**
Direct fabricated Quartz 1,202-FF `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift of
`ed25519_1core.bin` for arbitrary streaming `envs : Nat → BioCoreEnv` and live `readys`. -/
theorem ed25519_1core_qPicoRv32
    (cid : CoreId) (hSG : SafeGcd590Assumptions)
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (hLive : BusLive readys) (hRel : CoreBoundaryRel cid q₀ c₀ sh₀)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none)
    (hPc : c₀.pc = 0#32)
    (hLoad : BioImageLoaded cid sh₀ ed25519_1core)
    (hF0 : sh₀.fifos.e0.entries = r) (hF1 : sh₀.fifos.e1.entries = [])
    (hF2 : sh₀.fifos.e2.entries = []) (hF3 : sh₀.fifos.e3.entries = []) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ core1FullPcs.length ∧
      stepEnvs.length = core1FullPcs.length ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x00000708#32 ∧
      sh'.fifos.e2.entries.length = 8 ∧
      words32ToBytes sh'.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      sh'.fifos.e3.entries.length = 1 ∧
      sh'.fifos.e3.entries = [(0#2 : BitVec 2) ++
        ((stepEnvs.getD (5 + core1BodyPcs.length) {}).clkCount - (stepEnvs.getD 4 {}).clkCount)] ∧
      BioImageLoaded cid sh' ed25519_1core ∧
      BioSharedFrame cid sh₀ sh' := by
  have hFam : ∀ es : List BioCoreEnv, es.length = core1FullPcs.length →
      BioCoreExec cid core1FullPcs c₀ sh₀ (bioCoreSteps cid c₀ sh₀ es).1
        (bioCoreSteps cid c₀ sh₀ es).2 es ∧
      (bioCoreSteps cid c₀ sh₀ es).1.trapped = true := by
    intro es hes
    have ⟨c', sh', hEx, hTr, _⟩ :=
      ed25519_1core_bioCoreExec cid hSG c₀ sh₀ es r hrL hValid hes
        hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
    have hEq := hEx.to_bioCoreSteps_fn
    rw [hEq]
    exact ⟨hEx, hTr⟩
  have ⟨K, stepEnvs, q', hK, hSLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_of_bioCoreExec_family (cid := cid) (N := core1FullPcs.length) (pcs := core1FullPcs)
      (core₀ := c₀) (shared₀ := sh₀)
      (fCore := fun es => (bioCoreSteps cid c₀ sh₀ es).1)
      (fShared := fun es => (bioCoreSteps cid c₀ sh₀ es).2)
      hFam q₀ envs readys t₀ hLive hRel
  have ⟨c', sh', hEx, hTr, hPc', _, _, hF2L, hBytes, hF3L, hF3', hLoad', hFr'⟩ :=
    ed25519_1core_bioCoreExec cid hSG c₀ sh₀ stepEnvs r hrL hValid hSLen
      hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hStepEq := hEx.to_bioCoreSteps_fn
  rw [hStepEq] at hRun hRel'
  exact ⟨K, stepEnvs, q', c', sh', hK, hSLen, hAlign, hRun, hRel', hTr, hPc',
    hF2L, hBytes, hF3L, hF3', hLoad', hFr'⟩

/-! ## 3. Core-0 `BioSystemSteps` Wrapper for `ed25519_4core_scalar_s.bin` -/

/-- **Headline 5 (`ed25519_4core_scalar_s_bioSystemSteps_core0`, ZERO Kraken types):**
`BioSystemSteps` lift of `ed25519_4core_scalar_s.bin` on BIO core 0 using **ONLY
`.coreStep 0 clk`** events (ZERO `.host _` events). -/
theorem ed25519_4core_scalar_s_bioSystemSteps_core0
    (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hLen : clks.length = 1518)
    (hEn : sys₀.coreEnabled.get ⟨0, by decide⟩ = true)
    (hNotTrapped : (sys₀.cores.get ⟨0, by decide⟩).trapped = false)
    (hNoPending : (sys₀.cores.get ⟨0, by decide⟩).pendingWb = none)
    (hPc : (sys₀.cores.get ⟨0, by decide⟩).pc = 0#32)
    (hLoad : BioImageLoaded ⟨0, by decide⟩ sys₀.shared ed25519_4core_scalar_s)
    (hF0 : sys₀.shared.fifos.e0.entries = r ++ rTail)
    (hF1 : sys₀.shared.fifos.e1.entries = h ++ hTail)
    (hF2 : sys₀.shared.fifos.e2.entries = a)
    (hF3 : sys₀.shared.fifos.e3.entries.length ≤ 8) :
    ∃ c' sh',
      BioSystemSteps (clks.map fun clk => .coreStep ⟨0, by decide⟩ clk) sys₀
        { sys₀ with cores := sys₀.cores.set ⟨0, by decide⟩ c', shared := sh' } ∧
      c'.trapped = true ∧
      c'.pc = 0x00000ea0#32 ∧
      words32ToBytes sh'.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r) ∧
      sh'.fifos.e3.entries = sys₀.shared.fifos.e3.entries ++
        [(0#2 : BitVec 2) ++ (clks.getD 1503 0#30 - clks.getD 51 0#30)] ∧
      BioImageLoaded ⟨0, by decide⟩ sh' ed25519_4core_scalar_s ∧
      BioSharedFrame ⟨0, by decide⟩ sys₀.shared sh' :=
  ed25519_4core_scalar_s_bioSystemSteps ⟨0, by decide⟩ sys₀ clks r h a rTail hTail
    hrL hhL haL hBound hLen hEn hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3

/-! ## 4. `Safely` & `LiveRank` Fair Termination on Core-0 `BioSystem` -/

/-- Single core-0 step transition on a remaining clock schedule and `BioSystem` state
(ONLY `.coreStep 0 clk`, ZERO `.host _` events). -/
def bioCore0Step (s s' : List (BitVec 30) × BioSystem) : Prop :=
  ∃ clk rest, s.1 = clk :: rest ∧ s' = (rest, (stepSystem s.2 (.coreStep ⟨0, by decide⟩ clk)).1)

/-- Generic `Safely` theorem for any core-0 `BioSystemSteps` execution trace. -/
theorem bioSystemSteps_core0_safely (clks : List (BitVec 30)) (sys₀ sysFinal : BioSystem)
    (hSteps : BioSystemSteps (clks.map fun clk => .coreStep ⟨0, by decide⟩ clk) sys₀ sysFinal)
    (post : BioSystem → Prop) (hPost : post sysFinal) :
    Safely (fun s R => s.1 ≠ [] ∧ ∀ s', bioCore0Step s s' → R s')
      (fun s => s.1 = [] ∧ post s.2) (clks, sys₀) := by
  refine ⟨fun s => BioSystemSteps (s.1.map fun clk => .coreStep ⟨0, by decide⟩ clk) s.2 sysFinal,
    hSteps, fun s hInv => ?_⟩
  rcases s with ⟨rem, sys⟩
  cases rem with
  | nil =>
    cases hInv
    exact Or.inl ⟨rfl, hPost⟩
  | cons clk rest =>
    cases hInv with
    | cons hEq hRest =>
      refine Or.inr ⟨fun s' => s' = (rest, (stepSystem sys (.coreStep ⟨0, by decide⟩ clk)).1),
        ⟨by simp, fun s' hs' => ?_⟩, fun s' hs' => ?_⟩
      · rcases hs' with ⟨clk', rest', hCons, rfl⟩
        cases hCons
        rfl
      · rw [hs', hEq]
        exact hRest

/-- Generic `LiveRank` (`LeadsTo` + `WeakFairOn`) fair-termination theorem for any core-0
`BioSystemSteps` execution trace under arbitrary stuttering schedules. -/
theorem bioSystemSteps_core0_fair_terminates (clks : List (BitVec 30)) (sys₀ sysFinal : BioSystem)
    (hSteps : BioSystemSteps (clks.map fun clk => .coreStep ⟨0, by decide⟩ clk) sys₀ sysFinal)
    (post : BioSystem → Prop) (hPost : post sysFinal)
    (t : Nat → List (BitVec 30) × BioSystem)
    (hInit : t 0 = (clks, sys₀))
    (hStep : ∀ i, t (i + 1) = t i ∨ bioCore0Step (t i) (t (i + 1)))
    (hFair : Kraken.WeakFairOn (fun i => 0 < (t i).1.length)
      (fun i => (t (i + 1)).1.length < (t i).1.length)) :
    Kraken.LeadsTo (fun _ => True) (fun i => (t i).1 = [] ∧ post (t i).2) := by
  have hInv : ∀ i, BioSystemSteps ((t i).1.map fun clk => .coreStep ⟨0, by decide⟩ clk)
      (t i).2 sysFinal := by
    intro i
    induction i with
    | zero =>
      rw [hInit]
      exact hSteps
    | succ k ih =>
      rcases hStep k with hEq | ⟨clk, rest, hHead, hNext⟩
      · rw [hEq]
        exact ih
      · rw [hHead] at ih
        cases ih with
        | cons hSys hRest =>
          rw [hNext]
          simpa only [hSys] using hRest
  have hMono : ∀ i, (t (i + 1)).1.length ≤ (t i).1.length := by
    intro i
    rcases hStep i with hEq | ⟨clk, rest, hHead, hNext⟩
    · rw [hEq]
      exact Nat.le_refl _
    · rw [hNext, hHead]
      simp only [List.length_cons]
      omega
  refine (Kraken.leadsTo_rank_zero_of_wf1 (fun i => (t i).1.length) hMono hFair).mono
    (fun _ => id) fun i hZero => ?_
  have hNil : (t i).1 = [] := List.eq_nil_of_length_eq_zero hZero
  have hi := hInv i
  rw [hNil] at hi
  cases hi
  exact ⟨hNil, hPost⟩

/-- **Headline 6 (`ed25519_1core_core0_safely`, ZERO Kraken-RISCV types):**
`Safely` partial-correctness theorem for `ed25519_1core.bin` running on BIO core 0. -/
theorem ed25519_1core_core0_safely
    (hSG : SafeGcd590Assumptions) (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (hLen : clks.length = core1FullPcs.length)
    (hEn : sys₀.coreEnabled.get ⟨0, by decide⟩ = true)
    (hNotTrapped : (sys₀.cores.get ⟨0, by decide⟩).trapped = false)
    (hNoPending : (sys₀.cores.get ⟨0, by decide⟩).pendingWb = none)
    (hPc : (sys₀.cores.get ⟨0, by decide⟩).pc = 0#32)
    (hLoad : BioImageLoaded ⟨0, by decide⟩ sys₀.shared ed25519_1core)
    (hF0 : sys₀.shared.fifos.e0.entries = r) (hF1 : sys₀.shared.fifos.e1.entries = [])
    (hF2 : sys₀.shared.fifos.e2.entries = []) (hF3 : sys₀.shared.fifos.e3.entries = []) :
    Safely (fun s R => s.1 ≠ [] ∧ ∀ s', bioCore0Step s s' → R s')
      (fun s => s.1 = [] ∧
        (s.2.cores.get ⟨0, by decide⟩).trapped = true ∧
        words32ToBytes s.2.shared.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
        s.2.shared.fifos.e3.entries.length = 1)
      (clks, sys₀) := by
  have ⟨c', sh', hSys, hTr, _, _, hBytes, hF3L, _, _, _⟩ :=
    ed25519_1core_bioSystemSteps hSG sys₀ clks r hrL hValid hLen
      hEn hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  let sysF : BioSystem := { sys₀ with cores := sys₀.cores.set ⟨0, by decide⟩ c', shared := sh' }
  have hTrF : (sysF.cores.get ⟨0, by decide⟩).trapped = true := by
    cases sys₀.cores
    exact hTr
  exact bioSystemSteps_core0_safely clks sys₀ sysF hSys
    (fun s => (s.cores.get ⟨0, by decide⟩).trapped = true ∧
      words32ToBytes s.shared.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      s.shared.fifos.e3.entries.length = 1)
    ⟨hTrF, hBytes, hF3L⟩

/-- **Headline 7 (`ed25519_1core_core0_fair_terminates`, ZERO Kraken-RISCV types):**
`LiveRank` fair-termination theorem for `ed25519_1core.bin` running on BIO core 0. -/
theorem ed25519_1core_core0_fair_terminates
    (hSG : SafeGcd590Assumptions) (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (hLen : clks.length = core1FullPcs.length)
    (hEn : sys₀.coreEnabled.get ⟨0, by decide⟩ = true)
    (hNotTrapped : (sys₀.cores.get ⟨0, by decide⟩).trapped = false)
    (hNoPending : (sys₀.cores.get ⟨0, by decide⟩).pendingWb = none)
    (hPc : (sys₀.cores.get ⟨0, by decide⟩).pc = 0#32)
    (hLoad : BioImageLoaded ⟨0, by decide⟩ sys₀.shared ed25519_1core)
    (hF0 : sys₀.shared.fifos.e0.entries = r) (hF1 : sys₀.shared.fifos.e1.entries = [])
    (hF2 : sys₀.shared.fifos.e2.entries = []) (hF3 : sys₀.shared.fifos.e3.entries = [])
    (t : Nat → List (BitVec 30) × BioSystem)
    (hInit : t 0 = (clks, sys₀))
    (hStep : ∀ i, t (i + 1) = t i ∨ bioCore0Step (t i) (t (i + 1)))
    (hFair : Kraken.WeakFairOn (fun i => 0 < (t i).1.length)
      (fun i => (t (i + 1)).1.length < (t i).1.length)) :
    Kraken.LeadsTo (fun _ => True) (fun i => (t i).1 = [] ∧
      ((t i).2.cores.get ⟨0, by decide⟩).trapped = true ∧
      words32ToBytes (t i).2.shared.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      (t i).2.shared.fifos.e3.entries.length = 1) := by
  have ⟨c', sh', hSys, hTr, _, _, hBytes, hF3L, _, _, _⟩ :=
    ed25519_1core_bioSystemSteps hSG sys₀ clks r hrL hValid hLen
      hEn hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  let sysF : BioSystem := { sys₀ with cores := sys₀.cores.set ⟨0, by decide⟩ c', shared := sh' }
  have hTrF : (sysF.cores.get ⟨0, by decide⟩).trapped = true := by
    cases sys₀.cores
    exact hTr
  exact bioSystemSteps_core0_fair_terminates clks sys₀ sysF hSys
    (fun s => (s.cores.get ⟨0, by decide⟩).trapped = true ∧
      words32ToBytes s.shared.fifos.e2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      s.shared.fifos.e3.entries.length = 1)
    ⟨hTrF, hBytes, hF3L⟩ t hInit hStep hFair

/-- **Headline 8 (`ed25519_4core_scalar_s_core0_safely`, ZERO Kraken-RISCV types):**
`Safely` partial-correctness theorem for `ed25519_4core_scalar_s.bin` running on BIO core 0. -/
theorem ed25519_4core_scalar_s_core0_safely
    (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hLen : clks.length = 1518)
    (hEn : sys₀.coreEnabled.get ⟨0, by decide⟩ = true)
    (hNotTrapped : (sys₀.cores.get ⟨0, by decide⟩).trapped = false)
    (hNoPending : (sys₀.cores.get ⟨0, by decide⟩).pendingWb = none)
    (hPc : (sys₀.cores.get ⟨0, by decide⟩).pc = 0#32)
    (hLoad : BioImageLoaded ⟨0, by decide⟩ sys₀.shared ed25519_4core_scalar_s)
    (hF0 : sys₀.shared.fifos.e0.entries = r ++ rTail)
    (hF1 : sys₀.shared.fifos.e1.entries = h ++ hTail)
    (hF2 : sys₀.shared.fifos.e2.entries = a)
    (hF3 : sys₀.shared.fifos.e3.entries.length ≤ 8) :
    Safely (fun s R => s.1 ≠ [] ∧ ∀ s', bioCore0Step s s' → R s')
      (fun s => s.1 = [] ∧
        (s.2.cores.get ⟨0, by decide⟩).trapped = true ∧
        words32ToBytes s.2.shared.fifos.e2.entries =
          edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r))
      (clks, sys₀) := by
  have ⟨c', sh', hSys, hTr, _, hBytes, _, _, _⟩ :=
    ed25519_4core_scalar_s_bioSystemSteps_core0 sys₀ clks r h a rTail hTail
      hrL hhL haL hBound hLen hEn hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  let sysF : BioSystem := { sys₀ with cores := sys₀.cores.set ⟨0, by decide⟩ c', shared := sh' }
  have hTrF : (sysF.cores.get ⟨0, by decide⟩).trapped = true := by
    cases sys₀.cores
    exact hTr
  exact bioSystemSteps_core0_safely clks sys₀ sysF hSys
    (fun s => (s.cores.get ⟨0, by decide⟩).trapped = true ∧
      words32ToBytes s.shared.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r))
    ⟨hTrF, hBytes⟩

/-- **Headline 9 (`ed25519_4core_scalar_s_core0_fair_terminates`, ZERO Kraken-RISCV types):**
`LiveRank` fair-termination theorem for `ed25519_4core_scalar_s.bin` running on BIO core 0. -/
theorem ed25519_4core_scalar_s_core0_fair_terminates
    (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hLen : clks.length = 1518)
    (hEn : sys₀.coreEnabled.get ⟨0, by decide⟩ = true)
    (hNotTrapped : (sys₀.cores.get ⟨0, by decide⟩).trapped = false)
    (hNoPending : (sys₀.cores.get ⟨0, by decide⟩).pendingWb = none)
    (hPc : (sys₀.cores.get ⟨0, by decide⟩).pc = 0#32)
    (hLoad : BioImageLoaded ⟨0, by decide⟩ sys₀.shared ed25519_4core_scalar_s)
    (hF0 : sys₀.shared.fifos.e0.entries = r ++ rTail)
    (hF1 : sys₀.shared.fifos.e1.entries = h ++ hTail)
    (hF2 : sys₀.shared.fifos.e2.entries = a)
    (hF3 : sys₀.shared.fifos.e3.entries.length ≤ 8)
    (t : Nat → List (BitVec 30) × BioSystem)
    (hInit : t 0 = (clks, sys₀))
    (hStep : ∀ i, t (i + 1) = t i ∨ bioCore0Step (t i) (t (i + 1)))
    (hFair : Kraken.WeakFairOn (fun i => 0 < (t i).1.length)
      (fun i => (t (i + 1)).1.length < (t i).1.length)) :
    Kraken.LeadsTo (fun _ => True) (fun i => (t i).1 = [] ∧
      ((t i).2.cores.get ⟨0, by decide⟩).trapped = true ∧
      words32ToBytes (t i).2.shared.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r)) := by
  have ⟨c', sh', hSys, hTr, _, hBytes, _, _, _⟩ :=
    ed25519_4core_scalar_s_bioSystemSteps_core0 sys₀ clks r h a rTail hTail
      hrL hhL haL hBound hLen hEn hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  let sysF : BioSystem := { sys₀ with cores := sys₀.cores.set ⟨0, by decide⟩ c', shared := sh' }
  have hTrF : (sysF.cores.get ⟨0, by decide⟩).trapped = true := by
    cases sys₀.cores
    exact hTr
  exact bioSystemSteps_core0_fair_terminates clks sys₀ sysF hSys
    (fun s => (s.cores.get ⟨0, by decide⟩).trapped = true ∧
      words32ToBytes s.shared.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r))
    ⟨hTrF, hBytes⟩ t hInit hStep hFair

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
