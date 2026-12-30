/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.MainPhase2

/-!
# Full 3-Stage Driver Composition & `XyzzStepExec` Lowering (`P256.XyzzEcdsa1Bio.MainDriver`)

Composes all phases of `p256_1core_xyzz_ecdsa` (`_start` + Phase 0a/0b + Phase 1 comb +
Phase 2A SafeGCD mod `p256` + Phase 2B SafeGCD mod `n256` + Phase 3a/3b + halt trap at
`0x07b2`) into a 3-stage `BioIsa.stepCore` / `XyzzStepExec` execution respecting the exact
hardware 9-word FIFO depth (`bioFifoDepth = 9`):
- **Stage 0 (`53` steps):** `_start` (`pc = 0#32`) through `k` ingress (`0x0628#32`); drains
  8 words `k` from `FIFO0` into `955..962` + `FIFO3` (keeping `FIFO0` depth `≤ 8`).
- **Stage 1 (`xyzzStage1Steps` steps):** after host feeds 8 words `z` into `FIFO0`, runs Phase 0b,
  Phase 1 (`854,642`-step signed `2×4` comb), Phase 2A (`r = (k·G).x % n256`), Phase 2B
  (`k⁻¹·R² mod n256`), and Phase 3a (2× `fe_mac_mod_n` -> `s = k⁻¹·(z + r·d) % n256`, cycle
  delta, and pushing `r[0..7]` to `FIFO2`, keeping `FIFO2` depth `≤ 8`).
- **Stage 2 (`42` + `1` halt = `43` steps):** after host drains 8 words `r` from `FIFO2`,
  pushes `s[0..7]` to `FIFO2`, pushes 30-bit hardware cycle delta to `FIFO3`, restores
  `sp = 0x1000#32`, and cleanly traps at `0x07b2#32` (`trapped = true`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Exact Stage Step Counts & Secret-Independent PC / Observation Traces -/

noncomputable def xyzzStage0Steps : Nat := 53

noncomputable def xyzzStage1Steps : Nat := 102 + 854642 + mainP2ASteps + mainP2BSteps + 5821

noncomputable def xyzzStage2RunSteps : Nat := 42

noncomputable def xyzzStage2TotalSteps : Nat := 43

noncomputable def xyzzAllCoreSteps : Nat := xyzzStage0Steps + xyzzStage1Steps + xyzzStage2TotalSteps

noncomputable def xyzzStage1Pcs : List (BitVec 32) :=
  mainP0bPcs ++ combFullPcs ++ mainP2APcs ++ mainP2BPcs ++ mainP3aPcs

noncomputable def xyzzStage1Obs : List XyzzObsStepClass :=
  mainP0bObs ++ combFullObs ++ mainP2AObs ++ mainP2BObs ++ mainP3aObs

noncomputable def xyzzStage2FullPcs : List (BitVec 32) :=
  mainStage2Pcs ++ [0x07b2#32]

noncomputable def xyzzStage2FullObs : List XyzzObsStepClass :=
  mainStage2Obs ++ [{ pc := 0x07b2#32, memClass := .none, status := some .trapped }]

/-- Build the initial `XyzzFastState` from any architectural `(c, sh)` at `pc = 0#32`. -/
noncomputable def initXyzzFastState (c : BioCoreState) (sh : BioSharedState) : XyzzFastState :=
  { pc := c.pc
    regs := c.regs
    x26 := c.gpioMask
    x27 := c.eventMask
    mem := fun a => (sh.imems.get 0).readWord a
    f0 := sh.fifos.get 0
    f1 := sh.fifos.get 1
    f2 := sh.fifos.get 2
    f3 := sh.fifos.get 3 }

theorem initXyzzFastState_rel {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (heven : c.pc.getLsbD 0 = false) :
    XyzzFastRel c sh (initXyzzFastState c sh) :=
  ⟨hnt, hnp, heven, rfl, rfl, rfl, rfl, fun _ => rfl, by
    rcases sh with ⟨_, ⟨f0, f1, f2, f3⟩, _⟩; rfl⟩

/-! ## 2. Stage-1 Full Composition (`XyzzRun` on `XyzzFastState`) -/

/-- Exact `XyzzRun` contract for Stage 1 (`0x0628..0x07aa` iter 7, `xyzzStage1Steps` steps). -/
theorem main_stage1_spec {fs : XyzzFastState} {inp : XyzzEcdsaInput}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0628#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = inp.2.1) (hf1 : fs.f1.entries = inp.2.2)
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries = inp.1)
    (hro : FsRodataLoaded fs.mem) (hkMem : memReadWords fs.mem 955 8 = inp.1)
    (hV : XyzzEcdsaValidInput inp) (hclks : clks.length = xyzzStage1Steps) :
    let startClk := clks[100]'(by unfold xyzzStage1Steps mainP2ASteps mainP2BSteps at hclks; omega)
    let endClk := clks[102 + 854642 + mainP2ASteps + mainP2BSteps + 5774]'(by
      unfold xyzzStage1Steps at hclks; omega)
    ∃ fs' : XyzzFastState,
      XyzzRun xyzzStage1Pcs xyzzStage1Obs fs clks fs' ∧
      fs'.pc = 0x07a2#32 ∧ fs'.getR .x2 = 0x0f58#32 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * 1015) ∧ fs'.getR .x11 = 8#32 ∧
      fs'.getR .x13 = (((((0#2 : BitVec 2) ++ endClk) - ((0#2 : BitVec 2) ++
        startClk)) <<< 2) >>> 2) ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧
      fs'.f2.entries = xyzzExpectedRWords inp ∧ fs'.f3.entries = [] ∧
      memReadWords fs'.mem 1015 8 = xyzzExpectedSWords inp := by
  intro startClk endClk
  have hLenAll : clks.length = 102 + 854642 + mainP2ASteps + mainP2BSteps + 5821 := hclks
  let c0b := clks.take 102
  let cCb := (clks.drop 102).take 854642
  let c2a := (clks.drop (102 + 854642)).take mainP2ASteps
  let c2b := (clks.drop (102 + 854642 + mainP2ASteps)).take mainP2BSteps
  let c3a := clks.drop (102 + 854642 + mainP2ASteps + mainP2BSteps)
  have hSp : clks = c0b ++ cCb ++ c2a ++ c2b ++ c3a := by
    calc clks = c0b ++ clks.drop 102 := (List.take_append_drop 102 clks).symm
      _ = c0b ++ cCb ++ clks.drop (102 + 854642) := by
          rw [xyzz_drop_cut clks 102 854642]; simp [cCb]
      _ = c0b ++ cCb ++ c2a ++ clks.drop (102 + 854642 + mainP2ASteps) := by
          rw [xyzz_drop_cut clks (102 + 854642) mainP2ASteps]; simp [c2a]
      _ = _ := by
          rw [xyzz_drop_cut clks (102 + 854642 + mainP2ASteps) mainP2BSteps]; simp [c2b, c3a]
  -- 1. Phase 0b
  obtain ⟨f1, r0b, pc1, x2_1, f0_1, f1_1, f2_1, f3_1, hClk1, hpr1⟩ :=
    main_p0b_spec (clks := c0b) hpc hsp hf0 hf1 hf2 hf3 hV.2.1 hV.2.2.1
      (by dsimp only [c0b]; rw [List.length_take, hLenAll]; omega)
  have hClk1' : f1.mem 1015#10 = (0#2 : BitVec 2) ++ startClk := by
    simpa [c0b, startClk] using hClk1
  have hRo1 : FsRodataLoaded f1.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hpr1 _ ⟨Or.inl (by rw [BitVec.toNat_ofNat]; omega), by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
          omega⟩]
    exact hro i hi
  have hkVal1 : xyzzWordsVal (fsReadWords f1 955 8) = xyzzWordsVal inp.1 := by
    rw [← memReadWords_eq_fsReadWords, ← hkMem]
    have hEq : memReadWords f1.mem 955 8 = memReadWords fs.mem 955 8 := by
      have hC : ∀ (m₁ m₂ : BitVec 10 → BitVec 32) (b n : Nat),
          (∀ j < n, m₁ (BitVec.ofNat 10 (b + j)) = m₂ (BitVec.ofNat 10 (b + j))) →
          memReadWords m₁ b n = memReadWords m₂ b n := by
        intro m₁ m₂ b n; induction n generalizing b with
        | zero => intro _; rfl
        | succ m ih =>
          intro h; simp only [memReadWords]; congr 1
          · simpa using h 0 (Nat.zero_lt_succ m)
          · exact ih (b + 1) fun j hj => by
              rw [show b + 1 + j = b + (j + 1) by omega]; exact h (j + 1) (Nat.succ_lt_succ hj)
      exact hC f1.mem fs.mem 955 8 fun j hj =>
        hpr1 _ ⟨Or.inl (by rw [BitVec.toNat_ofNat]; omega), by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
          omega⟩
    rw [hEq]
  -- 2. Phase 1 Comb
  obtain ⟨f2, rCb, pc2, x2_2, f0_2, hzzNz, hxRel, hClk2, hRo2, f123_2, _⟩ :=
    xyzz_comb_full_spec (fs := f1) (k := xyzzWordsVal inp.1) (clks := cCb)
      pc1 x2_1 f0_1 hRo1 hkVal1 hV.2.2.2.1 hV.2.2.2.2.1
      (by dsimp only [cCb]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  -- 3. Phase 2A
  obtain ⟨f3, r2a, pc3, x2_3, f0_3, hr3, hClk3, hRo3, f123_3⟩ :=
    main_p2a_spec (fs := f2) (k := xyzzWordsVal inp.1) (clks := c2a)
      pc2 x2_2 f0_2 hRo2 hV.2.2.2.1 hV.2.2.2.2.1 hzzNz hxRel
      (by dsimp only [c2a]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  -- 4. Phase 2B
  rcases h600 : divstep2Iter 600 1 (n256 : Int) (xyzzWordsVal inp.1 : Int) with ⟨d600, f600, g600,
    mat600⟩
  obtain ⟨f4, r2b, pc4, x2_4, f0_4, f1_4, f2_4, f3_4, hkInv4, _, hr4Eq, hClk4, hRo4⟩ :=
    main_p2b_spec (fs := f3) (kWs := inp.1) (dWs := inp.2.2) (zWs := inp.2.1) (clks := c2b)
      pc3 x2_3 f0_3 (by rw [f123_3.1, f123_2.1]; exact f1_1)
      (by rw [f123_3.2.1, f123_2.2.1]; exact f2_1)
      (by rw [f123_3.2.2, f123_2.2.2]; exact f3_1)
      hRo3 hV.1 hV.2.2.2.1 hV.2.2.2.2.1
      (by dsimp only [c2b]; rw [List.length_take, List.length_drop, hLenAll]; omega)
      d600 f600 g600 mat600 h600
  -- 5. Phase 3a
  obtain ⟨f5, r3a, pc5, x2_5, x10_5, x11_5, x13_5, f0_5, f1_5, f2_5, f3_5, hs5⟩ :=
    main_p3a_spec (fs := f4) (k := xyzzWordsVal inp.1) (dWs := inp.2.2) (zWs := inp.2.1)
      (startClk := startClk) (clks := c3a) pc4 x2_4 f0_4 f1_4 f2_4 f3_4 hRo4 hV.2.2.1 hV.2.1
      hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2 h600 hkInv4 (by rw [hr4Eq]; exact hr3)
      (by rw [hClk4, hClk3, hClk2, hClk1'])
      (by dsimp only [c3a]; rw [List.length_drop, hLenAll]; omega)
  have hEndClkEq : c3a[5774]'(by dsimp only [c3a]; rw [List.length_drop, hLenAll]; omega) =
    endClk := by
    simp [c3a, endClk]
  rw [hEndClkEq] at x13_5
  have hfull : XyzzRun xyzzStage1Pcs xyzzStage1Obs fs clks f5 :=
    xyzzRun_cast ((((r0b.trans rCb).trans r2a).trans r2b).trans r3a)
      (by simp only [xyzzStage1Pcs, List.append_assoc])
      (by simp only [xyzzStage1Obs, List.append_assoc])
      hSp.symm
  exact ⟨f5, hfull, pc5, x2_5, x10_5, x11_5, x13_5, f0_5, f1_5, f2_5, f3_5, hs5⟩

/-! ## 3. Pure `BioCoreState` / `BioSharedState` 3-Stage Lowering (`XyzzStepExec` + Halt) -/

/-- Internal architectural state predicate between Stage 0 and Stage 1 (after host feeds `z`). -/
def XyzzStage1ArchReady (inp : XyzzEcdsaInput) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0628#32 ∧ c.regs.X2 = 0x0eec#32 ∧
  XyzzImemLoaded (sh.imems.get 0) ∧
  (sh.fifos.get 0).entries = inp.2.1 ∧ (sh.fifos.get 1).entries = inp.2.2 ∧
  (sh.fifos.get 2).entries = [] ∧ (sh.fifos.get 3).entries = inp.1 ∧
  xyzzReadWords (sh.imems.get 0) 955 8 = inp.1

/-- Internal architectural state predicate between Stage 1 and Stage 2 (after host drains `r`). -/
def XyzzStage2ArchReady (inp : XyzzEcdsaInput) (cyc : BitVec 32)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x07a2#32 ∧ c.regs.X2 = 0x0f58#32 ∧
  c.regs.X10 = BitVec.ofNat 32 (4 * 1015) ∧ c.regs.X11 = 8#32 ∧ c.regs.X13 = cyc ∧
  XyzzImemLoaded (sh.imems.get 0) ∧
  (sh.fifos.get 0).entries = [] ∧ (sh.fifos.get 1).entries = [] ∧
  (sh.fifos.get 2).entries = [] ∧ (sh.fifos.get 3).entries = [] ∧
  xyzzReadWords (sh.imems.get 0) 1015 8 = xyzzExpectedSWords inp

/-- **Stage 0 Lowering (`53` steps):** pure `BioCoreState`/`BioSharedState` execution from
`pc = 0#32` (`FIFO0 = k, FIFO1 = d`) to `pc = 0x0628#32` (`FIFO0 = [], FIFO1 = d, FIFO3 = k`). -/
theorem xyzz_core0_stage0_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {inp : XyzzEcdsaInput} {clks : List (BitVec 30)}
    (hV : XyzzEcdsaValidInput inp) (hclks : clks.length = xyzzStage0Steps)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : XyzzImemLoaded (sh₀.imems.get 0))
    (hf0 : (sh₀.fifos.get 0).entries = inp.1) (hf1 : (sh₀.fifos.get 1).entries = inp.2.2)
    (hf2 : (sh₀.fifos.get 2).entries = []) (hf3 : (sh₀.fifos.get 3).entries = []) :
    ∃ c₁ sh₁ ops,
      XyzzStepExec mainStage0Pcs mainStage0Obs ops c₀ sh₀ clks c₁ sh₁ ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x0628#32 ∧ c₁.regs.X2 = 0x0eec#32 ∧
      XyzzImemLoaded (sh₁.imems.get 0) ∧ XyzzNonFifoFrame sh₀ sh₁ ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = inp.2.2 ∧
      (sh₁.fifos.get 2).entries = [] ∧ (sh₁.fifos.get 3).entries = inp.1 ∧
      xyzzReadWords (sh₁.imems.get 0) 955 8 = inp.1 := by
  let fs₀ := initXyzzFastState c₀ sh₀
  obtain ⟨fs₁, hRun, pc1, x2_1, f0_1, f1_1, f2_1, f3_1, hkMem1, _⟩ :=
    main_stage0_spec (fs := fs₀) (kWs := inp.1) (dWs := inp.2.2) (clks := clks)
      hpc hf0 hf1 hf2 hf3 hV.1 hclks
  obtain ⟨c₁, sh₁, ops, hex, hrel₁, him₁, hfr₁⟩ :=
    hRun c₀ sh₀ (initXyzzFastState_rel hnt hnp (by rw [hpc]; decide)) him
  refine ⟨c₁, sh₁, ops, hex, hrel₁.notTrapped, hrel₁.noPending, hrel₁.pcEq.trans pc1,
    by rw [hrel₁.regsEq]; exact x2_1, him₁, hfr₁,
    by rw [hrel₁.fifosEq]; exact f0_1, by rw [hrel₁.fifosEq]; exact f1_1,
    by rw [hrel₁.fifosEq]; exact f2_1, by rw [hrel₁.fifosEq]; exact f3_1, ?_⟩
  rw [← fsReadWords_eq_xyzzReadWords hrel₁, ← memReadWords_eq_fsReadWords]
  exact hkMem1

/-- **Stage 1 Lowering (`xyzzStage1Steps` steps):** after host feeds `z` to `FIFO0`, executes
Phases 0b, 1, 2A, 2B, 3a emitting `r = xyzzExpectedRWords inp` on `FIFO2` and storing `s` at
`1015..1022`. -/
theorem xyzz_core0_stage1_exec {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {inp : XyzzEcdsaInput} {clks : List (BitVec 30)}
    (hV : XyzzEcdsaValidInput inp) (hclks : clks.length = xyzzStage1Steps)
    (hR1 : XyzzStage1ArchReady inp c₁ sh₁) :
    let startClk := clks[100]'(by unfold xyzzStage1Steps mainP2ASteps mainP2BSteps at hclks; omega)
    let endClk := clks[102 + 854642 + mainP2ASteps + mainP2BSteps + 5774]'(by
      unfold xyzzStage1Steps at hclks; omega)
    let cyc : BitVec 32 := (((((0#2 : BitVec 2) ++ endClk) - ((0#2 : BitVec 2) ++
      startClk)) <<< 2) >>> 2)
    ∃ c₂ sh₂ ops,
      XyzzStepExec xyzzStage1Pcs xyzzStage1Obs ops c₁ sh₁ clks c₂ sh₂ ∧
      c₂.trapped = false ∧ c₂.pendingWb = none ∧ c₂.pc = 0x07a2#32 ∧ c₂.regs.X2 = 0x0f58#32 ∧
      c₂.regs.X10 = BitVec.ofNat 32 (4 * 1015) ∧ c₂.regs.X11 = 8#32 ∧ c₂.regs.X13 = cyc ∧
      XyzzImemLoaded (sh₂.imems.get 0) ∧ XyzzNonFifoFrame sh₁ sh₂ ∧
      (sh₂.fifos.get 0).entries = [] ∧ (sh₂.fifos.get 1).entries = [] ∧
      (sh₂.fifos.get 2).entries = xyzzExpectedRWords inp ∧ (sh₂.fifos.get 3).entries = [] ∧
      xyzzReadWords (sh₂.imems.get 0) 1015 8 = xyzzExpectedSWords inp := by
  intro startClk endClk cyc
  rcases hR1 with ⟨hnt, hnp, hpc, hsp, him, hf0, hf1, hf2, hf3, hkMem⟩
  let fs₁ := initXyzzFastState c₁ sh₁
  have hrel₁ : XyzzFastRel c₁ sh₁ fs₁ := initXyzzFastState_rel hnt hnp (by rw [hpc]; decide)
  have hro₁ : FsRodataLoaded fs₁.mem := fsRodataLoaded_of_imem hrel₁ him
  have hkMem₁ : memReadWords fs₁.mem 955 8 = inp.1 := by
    rw [memReadWords_eq_fsReadWords, fsReadWords_eq_xyzzReadWords hrel₁]; exact hkMem
  obtain ⟨fs₂, hRun, pc2, x2_2, x10_2, x11_2, x13_2, f0_2, f1_2, f2_2, f3_2, hs2⟩ :=
    main_stage1_spec (fs := fs₁) (inp := inp) (clks := clks)
      hpc hsp hf0 hf1 hf2 hf3 hro₁ hkMem₁ hV hclks
  obtain ⟨c₂, sh₂, ops, hex, hrel₂, him₂, hfr₂⟩ := hRun c₁ sh₁ hrel₁ him
  refine ⟨c₂, sh₂, ops, hex, hrel₂.notTrapped, hrel₂.noPending, hrel₂.pcEq.trans pc2,
    by rw [hrel₂.regsEq]; exact x2_2, by rw [hrel₂.regsEq]; exact x10_2,
    by rw [hrel₂.regsEq]; exact x11_2, by rw [hrel₂.regsEq]; exact x13_2,
    him₂, hfr₂, by rw [hrel₂.fifosEq]; exact f0_2, by rw [hrel₂.fifosEq]; exact f1_2,
    by rw [hrel₂.fifosEq]; exact f2_2, by rw [hrel₂.fifosEq]; exact f3_2, ?_⟩
  rw [← fsReadWords_eq_xyzzReadWords hrel₂, ← memReadWords_eq_fsReadWords]
  exact hs2

/-- **Stage 2 Lowering (`42` run steps + `1` halt trap at `0x07b2` = `43` steps):**
after host drains `r` from `FIFO2`, pushes `s = xyzzExpectedSWords inp` to `FIFO2`, pushes
30-bit hardware cycle delta `cyc` to `FIFO3`, restores `sp = 0x1000#32`, and traps cleanly at
`pc = 0x07b2#32`. -/
theorem xyzz_core0_stage2_exec {c₂ : BioCoreState} {sh₂ : BioSharedState}
    {inp : XyzzEcdsaInput} {cyc : BitVec 32} {clks : List (BitVec 30)}
    (hclks : clks.length = xyzzStage2TotalSteps)
    (hR2 : XyzzStage2ArchReady inp cyc c₂ sh₂) :
    let cRun := clks.take 42
    let cHlt := clks[42]'(by unfold xyzzStage2TotalSteps at hclks; omega)
    ∃ c₃ cEnd sh₃ ops,
      XyzzStepExec mainStage2Pcs mainStage2Obs ops c₂ sh₂ cRun c₃ sh₃ ∧
      stepCore 0 c₃ sh₃ { quantum := false, clkCount := cHlt } = (cEnd, sh₃, .trapped) ∧
      (∀ e : BioCoreEnv, StepPrecondStream 0 c₃ sh₃ e) ∧
      NoQuantumAccess 0 c₃ sh₃ ∧ BioCoreGpioIrrel 0 c₃ sh₃ ∧
      BioObsStep.toXyzzClass (bioCoreStepObs 0 c₃ sh₃ { quantum := false, clkCount := cHlt }) =
        { pc := 0x07b2#32, memClass := .none, status := some .trapped } ∧
      bioCoreSteps 0 c₂ sh₂ (nonQuantumEnvs clks) = (cEnd, sh₃) ∧
      (bioCoreObsTrace 0 c₂ sh₂ (nonQuantumEnvs clks)).map BioObsStep.toXyzzClass =
        xyzzStage2FullObs ∧
      cEnd.trapped = true ∧ cEnd.pc = 0x07b2#32 ∧ cEnd.regs.X2 = 0x1000#32 ∧
      XyzzImemLoaded (sh₃.imems.get 0) ∧ XyzzNonFifoFrame sh₂ sh₃ ∧
      (sh₃.fifos.get 0).entries = [] ∧ (sh₃.fifos.get 1).entries = [] ∧
      (sh₃.fifos.get 2).entries = xyzzExpectedSWords inp ∧ (sh₃.fifos.get 3).entries = [cyc] := by
  intro cRun cHlt
  have hLen43 : clks.length = 43 := hclks
  have hSp : clks = cRun ++ [cHlt] := by
    rw [← List.take_append_drop 42 clks, xyzz_drop_split1 clks 42 (by omega),
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  rcases hR2 with ⟨hnt, hnp, hpc, hsp, hx10, hx11, hx13, him, hf0, hf1, hf2, hf3, hsMem⟩
  let fs₂ := initXyzzFastState c₂ sh₂
  have hrel₂ : XyzzFastRel c₂ sh₂ fs₂ := initXyzzFastState_rel hnt hnp (by rw [hpc]; decide)
  have hsMem₂ : memReadWords fs₂.mem 1015 8 = xyzzExpectedSWords inp := by
    rw [memReadWords_eq_fsReadWords, fsReadWords_eq_xyzzReadWords hrel₂]; exact hsMem
  obtain ⟨fs₃, hRun, pc3, x2_3, f0_3, f1_3, f2_3, f3_3, _⟩ :=
    main_stage2_spec (fs := fs₂) (sWs := xyzzExpectedSWords inp) (cyc := cyc) (clks := cRun)
      hpc hsp hx10 hx11 hx13 hf0 hf1 hf2 hf3 hsMem₂ (xyzzExpectedSWords_length inp)
      (by dsimp only [cRun]; rw [List.length_take, hLen43]; decide)
  obtain ⟨c₃, sh₃, ops, hex, hrel₃, him₃, hfr₃⟩ := hRun c₂ sh₂ hrel₂ him
  have hHalt := xyzzStep_halt hrel₃.notTrapped hrel₃.noPending (hrel₃.pcEq.trans pc3) him₃ cHlt
  have hRunEq : bioCoreSteps 0 c₂ sh₂ (nonQuantumEnvs cRun) = (c₃, sh₃) :=
    hex.toCoreIoExec.run_eq
  have hEnvSp : nonQuantumEnvs clks = nonQuantumEnvs cRun ++ [
    { quantum := false, clkCount := cHlt }] := by
    rw [hSp]; simp [nonQuantumEnvs]
  have hFullSteps : bioCoreSteps 0 c₂ sh₂ (nonQuantumEnvs clks) = (
    { c₃ with trapped := true }, sh₃) := by
    rw [hEnvSp, bioCoreSteps_append, hRunEq]
    simp only [bioCoreSteps, hHalt.1]
  have hFullObs :
      (bioCoreObsTrace 0 c₂ sh₂ (nonQuantumEnvs clks)).map BioObsStep.toXyzzClass =
        xyzzStage2FullObs := by
    have hApp : ∀ (c : BioCoreState) (sh : BioSharedState) (es₁ es₂ : List BioCoreEnv),
        bioCoreObsTrace 0 c sh (es₁ ++ es₂) =
          bioCoreObsTrace 0 c sh es₁ ++
            bioCoreObsTrace 0 (bioCoreSteps 0 c sh es₁).1 (bioCoreSteps 0 c sh es₁).2 es₂ := by
      intro c sh es₁ es₂
      induction es₁ generalizing c sh with
      | nil => rfl
      | cons e rest ih =>
        simp only [List.cons_append, bioCoreObsTrace, bioCoreSteps]
        exact congrArg (_ :: ·) (ih _ _)
    rw [hEnvSp, hApp, List.map_append, hex.toObsClassTrace, hRunEq]
    simp only [bioCoreObsTrace, List.map_cons, List.map_nil, xyzzStage2FullObs]
    exact congrArg (mainStage2Obs ++ [·]) hHalt.2.2.2.2
  exact ⟨c₃, { c₃ with trapped := true }, sh₃, ops, hex, hHalt.1, hHalt.2.1, hHalt.2.2.1,
    hHalt.2.2.2.1, hHalt.2.2.2.2, hFullSteps, hFullObs, rfl, hrel₃.pcEq.trans pc3,
    by rw [hrel₃.regsEq]; exact x2_3, him₃, hfr₃,
    by rw [hrel₃.fifosEq]; exact f0_3, by rw [hrel₃.fifosEq]; exact f1_3,
    by rw [hrel₃.fifosEq]; exact f2_3, by rw [hrel₃.fifosEq]; exact f3_3⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
