/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Spec2k1p
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.MlKem768Decaps
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# 3-Core BaoWeb Wave-14 `2K+1P` ML-KEM-768 Composition (`Pqc.BaoWeb2k1p.ThreeCoreCompose`)

Composes the landed per-core verified drivers (`KeccakCoreDriver` for Cores `0` & `1` and
`Core2Driver` for Core `2`) with `MlKem768Ops`/`MlKem768Decaps` into unified 3-core
`BioIsa.BioSystemSteps` theorems for full FIPS 203 ML-KEM-768 KeyGen, Encaps, and Decaps
matching `BoringSsl.Ref.MlKem768`, with:
- strict `isEvent012` event classification (ready for `StaticThreePlusOne`),
- strict `Core3Untouched` & `FIFO3` isolation,
- full secret GPR (`X5..X15`, `gpioMask`) + `K_SEED_BUF` scrub on halt (`BaoWeb2k1pHaltedScrubbed`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. IMEM Parity & Scrub Bridges (to Zero-Kraken `Spec2k1p` Predicates) -/

theorem c0ImageWords_eq_imemWords :
    c0ImageWords = imemWordsOfImage baoweb_2k1p_768_c0 := by
  decide +kernel

theorem c1ImageWords_eq_imemWords :
    c1ImageWords = imemWordsOfImage baoweb_2k1p_768_c1 := by
  decide +kernel

theorem baoWeb2k1pImemsLoaded_iff {imems : Vec4 Imem} :
    BaoWeb2k1pImemsLoaded imems ↔
      KeccakImemLoaded false imems ∧ KeccakImemLoaded true imems ∧ Core2ImemLoaded imems := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, h2⟩
    · intro i hi
      have hEq : kcImageWords false = imemWordsOfImage baoweb_2k1p_768_c0 :=
        c0ImageWords_eq_imemWords
      have hi' : i < (imemWordsOfImage baoweb_2k1p_768_c0).length := hEq ▸ hi
      simpa only [hEq, kcCid, Bool.false_eq_true, ↓reduceIte] using h0 i hi'
    · intro i hi
      have hEq : kcImageWords true = imemWordsOfImage baoweb_2k1p_768_c1 :=
        c1ImageWords_eq_imemWords
      have hi' : i < (imemWordsOfImage baoweb_2k1p_768_c1).length := hEq ▸ hi
      simpa only [hEq, kcCid, ↓reduceIte] using h1 i hi'
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, h2⟩
    · intro i hi
      have hEq : imemWordsOfImage baoweb_2k1p_768_c0 = kcImageWords false :=
        c0ImageWords_eq_imemWords.symm
      have hi' : i < (kcImageWords false).length := hEq ▸ hi
      simpa only [hEq, kcCid, Bool.false_eq_true, ↓reduceIte] using h0 i hi'
    · intro i hi
      have hEq : imemWordsOfImage baoweb_2k1p_768_c1 = kcImageWords true :=
        c1ImageWords_eq_imemWords.symm
      have hi' : i < (kcImageWords true).length := hEq ▸ hi
      simpa only [hEq, kcCid, ↓reduceIte] using h1 i hi'

theorem baoWeb2k1pEvCfg_to_parts {cfg : FifoEventConfig} (h : BaoWeb2k1pEvCfg cfg) :
    KeccakFifoEmptyEvCfg false cfg ∧ KeccakFifoEmptyEvCfg true cfg ∧
    Core2Fifo2EmptyEvCfg cfg ∧ FifoEventsDisjointFrom3 cfg :=
  ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2⟩

private theorem bioReadWord32_kStkSeed (cid : CoreId) (sh : BioSharedState) {j : Nat}
    (hj : j < 8) :
    (readBioWords cid sh kStkBase 244).getD (235 + j) 0#32 =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 (1015 + j)) := by
  have hmem : 235 + j < 244 := by omega
  have h1 : (readBioWords cid sh kStkBase 244).getD (235 + j) 0#32 =
      bioReadWord32 cid sh (kStkBase + BitVec.ofNat 32 (4 * (235 + j))) := by
    unfold readBioWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmem]
    rfl
  rw [h1]
  have h8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bioReadWord32, routeAddr, kStkBase]

theorem keccakHaltedScrubbed_to_clean {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    (h : KeccakHaltedScrubbed isC1 c sh) :
    c.trapped = true ∧ c.pc = kcHaltTrapPc isC1 ∧
    CoreGprsScrubbed c ∧ KeccakSeedBufScrubbed (kcCid isC1) sh := by
  rcases h with ⟨htr, hpc, hgpr, hgpio, hseed⟩
  refine ⟨htr, hpc,
    ⟨hgpr .t0 (by simp), hgpr .t1 (by simp), hgpr .t2 (by simp),
     hgpr .s0 (by simp), hgpr .s1 (by simp), hgpr .a0 (by simp),
     hgpr .a1 (by simp), hgpr .a2 (by simp), hgpr .a3 (by simp),
     hgpr .a4 (by simp), hgpr .a5 (by simp), hgpio⟩,
    fun j hj => ?_⟩
  rw [← bioReadWord32_kStkSeed (kcCid isC1) sh hj]
  exact hseed j hj

theorem core2Halted_to_clean {c : BioCoreState}
    (hgpr : ∀ r ∈ ([Reg.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] : List Reg),
      c.regs.get r = 0#32)
    (hgpio : c.gpioMask = 0#32) :
    CoreGprsScrubbed c :=
  ⟨hgpr .x5 (by simp), hgpr .x6 (by simp), hgpr .x7 (by simp),
   hgpr .x8 (by simp), hgpr .x9 (by simp), hgpr .x10 (by simp),
   hgpr .x11 (by simp), hgpr .x12 (by simp), hgpr .x13 (by simp),
   hgpr .x14 (by simp), hgpr .x15 (by simp), hgpio⟩

/-- Extract Core 2's initial 392-word stack function directly from `sh`. -/
noncomputable def c2StackFnOfShared (sh : BioSharedState) : Fin 392 → BitVec 32 :=
  fun i => (readBioWords 2 sh 0x09e0#32 392).getD i.val 0#32

theorem readBioWords_c2StackFnOfShared (sh : BioSharedState) :
    readBioWords 2 sh 0x09e0#32 392 = List.ofFn (c2StackFnOfShared sh) := by
  have hL : (readBioWords 2 sh 0x09e0#32 392).length = 392 := by simp [readBioWords]
  apply List.ext_getElem (by rw [List.length_ofFn, hL])
  intro i h1 _
  simp only [c2StackFnOfShared, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, Option.getD_some]

/-! ## 2. `BioSystemSteps` + `isEvent012` + `Core3Untouched` Lifts -/

private theorem applyBioIoOps_extMem_filter (sh : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps sh ops).extMem = sh.extMem ∧
    (applyBioIoOps sh ops).filter = sh.filter := by
  induction ops generalizing sh with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    have h1 : (applyBioIoOp sh op).extMem = sh.extMem ∧
        (applyBioIoOp sh op).filter = sh.filter := by
      cases op <;> exact ⟨rfl, rfl⟩
    obtain ⟨he, hf⟩ := ih (applyBioIoOp sh op)
    exact ⟨he.trans h1.1, hf.trans h1.2⟩

theorem KeccakStreamExec.preserves_extMem_filter {isC1 : Bool} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ins outs : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : KeccakStreamExec isC1 c₀ sh₀ c₁ sh₁ ins outs ops pcs) :
    sh₁.extMem = sh₀.extMem ∧ sh₁.filter = sh₀.filter := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @coreBurst _ _ sh₀' _ ops' pcs' hex _ =>
    have h0 := hex (List.replicate pcs'.length 0#30) List.length_replicate
    have hA := applyBioIoOps_extMem_filter sh₀' ops'
    exact ⟨h0.comm_eq.2.2.2.1.trans hA.1, h0.comm_eq.2.2.2.2.1.trans hA.2⟩
  | @coreClkStep _ _ sh₀' _ _ ops' _ hex _ =>
    have hA := applyBioIoOps_extMem_filter sh₀' ops'
    exact ⟨hex.comm_eq.2.2.2.1.trans hA.1, hex.comm_eq.2.2.2.2.1.trans hA.2⟩
  | hostPush | hostDrain => exact ⟨rfl, rfl⟩
  | trans _ _ ih1 ih2 => exact ⟨ih2.1.trans ih1.1, ih2.2.trans ih1.2⟩

theorem Core2Exec.preserves_isolation {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : Core2Exec c₀ sh₀ c₁ sh₁ inF outF ops pcs) :
    sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
    sh₁.eventBits = sh₀.eventBits ∧
    sh₁.fifoEvents = sh₀.fifoEvents ∧
    sh₁.gpio = sh₀.gpio ∧
    sh₁.extMem = sh₀.extMem ∧
    sh₁.filter = sh₀.filter ∧
    (∀ other : CoreId, other ≠ 2 → sh₁.imems.get other = sh₀.imems.get other) := by
  have hF := h.preserves_fifo3_events
  refine ⟨hF.1, hF.2.1, hF.2.2, ?_⟩
  clear hF
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | @coreBurst _ _ sh₀' _ _ ops' _ hex _ =>
    have hA := applyBioIoOps_extMem_filter sh₀' ops'
    exact ⟨hex.gpio_eq, hex.comm_eq.2.2.2.1.trans hA.1, hex.comm_eq.2.2.2.2.1.trans hA.2,
      hex.other_imem_eq⟩
  | peerPush | hostDrain2 => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨ih2.1.trans ih1.1, ih2.2.1.trans ih1.2.1, ih2.2.2.1.trans ih1.2.2.1,
      fun o ho => (ih2.2.2.2 o ho).trans (ih1.2.2.2 o ho)⟩

private theorem vec4_set_get_self {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases v with ⟨a, b, c, d⟩
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases v with ⟨x0, x1, x2, x3⟩
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem bioSystemSteps_append {e₁ e₂ : List BioEvent} {s₀ s₁ s₂ : BioSystem}
    (h₁ : BioSystemSteps e₁ s₀ s₁) (h₂ : BioSystemSteps e₂ s₁ s₂) :
    BioSystemSteps (e₁ ++ e₂) s₀ s₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact BioSystemSteps.cons hstep (ih h₂)

private theorem bioSystemSteps_coreRun_012 (s : BioSystem) (cid : CoreId)
    (hc3 : cid ≠ 3) (clks : List (BitVec 30)) (hen : s.coreEnabled.get cid = true) :
    let (c₁, sh₁) := bioCoreSteps cid (s.cores.get cid) s.shared (nonQuantumEnvs clks)
    BioSystemSteps (clks.map fun clk => .coreStep cid clk) s
      { s with cores := s.cores.set cid c₁, shared := sh₁ } ∧
    (∀ ev ∈ clks.map fun clk => .coreStep cid clk, isEvent012 (s.coreEnabled.get 3) ev = true) := by
  refine ⟨?_, fun ev hev => ?_⟩
  · induction clks generalizing s with
    | nil =>
      change BioSystemSteps [] s { s with cores := s.cores.set cid (s.cores.get cid) }
      rw [vec4_set_get_self]
      exact BioSystemSteps.nil _
    | cons clk rest ih =>
      simp only [List.map_cons, nonQuantumEnvs, bioCoreSteps]
      let r := stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk }
      let s1 : BioSystem := { s with cores := s.cores.set cid r.1, shared := r.2.1 }
      have hStep : (stepSystem s (.coreStep cid clk)).1 = s1 := by
        simp [stepSystem, hen, s1, r]
      have hRest := ih s1 (by simpa [s1] using hen)
      simp only [s1, Vec4.get_set_same, vec4_set_set_same] at hRest
      exact BioSystemSteps.cons hStep hRest
  · rcases List.mem_map.mp hev with ⟨clk, _, rfl⟩
    simp [isEvent012, hc3]

theorem KeccakStreamExec.to_bioSystemSteps_012 {isC1 : Bool} {sys : BioSystem}
    {c₁ : BioCoreState} {sh₁ : BioSharedState} {ins outs : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get (kcCid isC1) = true)
    (h : KeccakStreamExec isC1 (sys.cores.get (kcCid isC1)) sys.shared c₁ sh₁ ins outs ops pcs) :
    let sys₁ := { sys with cores := sys.cores.set (kcCid isC1) c₁, shared := sh₁ }
    ∃ evs : List BioEvent,
      BioSystemSteps evs sys sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys.coreEnabled.get 3) ev = true) ∧
      Core3Untouched sys sys₁ := by
  have hcid3 : kcCid isC1 ≠ 3 := by cases isC1 <;> decide
  have hfid3 : kcFifo isC1 ≠ 3 := by cases isC1 <;> decide
  have hIso := h.preserves_isolation
  have hEF := h.preserves_extMem_filter
  have hUnt :
      Core3Untouched sys { sys with cores := sys.cores.set (kcCid isC1) c₁, shared := sh₁ } :=
    ⟨⟨(Vec4.get_set_of_ne _ hcid3 _).symm, rfl, (hIso.2.2.2.2 3 hcid3.symm).symm,
      (hIso.1 3 hfid3.symm).symm, hEF.1.symm, hEF.2.symm⟩,
     hIso.2.1, hIso.2.2.1, hIso.2.2.2.1⟩
  suffices hGen : ∀ (c₀ c₁ : BioCoreState) (sh₀ sh₁ : BioSharedState) ins outs ops pcs,
      KeccakStreamExec isC1 c₀ sh₀ c₁ sh₁ ins outs ops pcs →
      ∀ s : BioSystem, s.coreEnabled.get (kcCid isC1) = true →
        s.cores.get (kcCid isC1) = c₀ → s.shared = sh₀ →
        ∃ evs : List BioEvent,
          BioSystemSteps evs s { s with cores := s.cores.set (kcCid isC1) c₁, shared := sh₁ } ∧
          (∀ ev ∈ evs, isEvent012 (s.coreEnabled.get 3) ev = true) by
    obtain ⟨evs, hS, h012⟩ := hGen _ _ _ _ _ _ _ _ h sys hen rfl rfl
    exact ⟨evs, hS, h012, hUnt⟩
  intro c₀ c₁ sh₀ sh₁ ins outs ops pcs hExec
  induction hExec with
  | refl c sh =>
    intro s _ hcg hsh
    refine ⟨[], ?_, fun _ hm => nomatch hm⟩
    have hEq : { s with cores := s.cores.set (kcCid isC1) c, shared := sh } = s := by
      cases s
      simp only [BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact vec4_set_get_self _ _, trivial, trivial, hsh.symm⟩
    rw [hEq]
    exact BioSystemSteps.nil _
  | @coreBurst c₀ c₁ sh₀ sh₁ ops pcs hex _ =>
    intro s henS hcg hsh
    let clks := List.replicate pcs.length 0#30
    have hrun := (hex clks List.length_replicate).run_eq
    obtain ⟨hS, h012⟩ := bioSystemSteps_coreRun_012 s (kcCid isC1) hcid3 clks henS
    rw [hcg, hsh, hrun] at hS
    exact ⟨_, hS, h012⟩
  | @coreClkStep c₀ c₁ sh₀ sh₁ clk ops pc hex _ =>
    intro s henS hcg hsh
    have hrun := hex.run_eq
    have hStep : (stepSystem s (.coreStep (kcCid isC1) clk)).1 =
        { s with cores := s.cores.set (kcCid isC1) c₁, shared := sh₁ } := by
      have h1 : (stepCore (kcCid isC1) c₀ sh₀ { quantum := false, clkCount := clk }).1 = c₁ ∧
          (stepCore (kcCid isC1) c₀ sh₀ { quantum := false, clkCount := clk }).2.1 = sh₁ := by
        simp only [nonQuantumEnvs, bioCoreSteps, List.map_cons, List.map_nil] at hrun
        cases hsc : stepCore (kcCid isC1) c₀ sh₀ { quantum := false, clkCount := clk } with
        | mk cx p =>
          cases p with
          | mk shx stx =>
            rw [hsc] at hrun
            cases hrun
            exact ⟨rfl, rfl⟩
      simp only [stepSystem, henS, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcg, hsh,
        h1.1, h1.2]
    exact ⟨[.coreStep (kcCid isC1) clk], BioSystemSteps.cons hStep (BioSystemSteps.nil _),
      fun ev hev => by
        simp only [List.mem_singleton] at hev; subst hev; simp [isEvent012, hcid3]⟩
  | @hostPush c sh w _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.pushFifo (kcFifo isC1) w)], ?_, fun ev hev => ?_⟩
    · have h1 : (stepSystem s (.host (.pushFifo (kcFifo isC1) w))).1 =
          { s with cores := s.cores.set (kcCid isC1) c,
                   shared := { sh with
                     fifos := sh.fifos.set (kcFifo isC1)
                       ((sh.fifos.get (kcFifo isC1)).push w) } } := by
        cases s
        simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
        exact ⟨by rw [← hcg]; exact (vec4_set_get_self _ _).symm, trivial, trivial,
          by subst hsh; rfl⟩
      exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
    · simp only [List.mem_singleton] at hev
      subst hev
      simp [isEvent012, hfid3]
  | @hostDrain c sh w tl _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.popFifo (kcFifo isC1))], ?_, fun ev hev => ?_⟩
    · have h1 : (stepSystem s (.host (.popFifo (kcFifo isC1)))).1 =
          { s with cores := s.cores.set (kcCid isC1) c,
                   shared := { sh with
                     fifos := sh.fifos.set (kcFifo isC1)
                       (sh.fifos.get (kcFifo isC1)).pop.2 } } := by
        cases s
        simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
        exact ⟨by rw [← hcg]; exact (vec4_set_get_self _ _).symm, trivial, trivial,
          by subst hsh; rfl⟩
      exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
    · simp only [List.mem_singleton] at hev
      subst hev
      simp [isEvent012, hfid3]
  | @trans _ c₁ c₂ _ sh₁ sh₂ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro s henS hcg hsh
    obtain ⟨e1, h1, h01⟩ := ih1 s henS hcg hsh
    let sMid := { s with cores := s.cores.set (kcCid isC1) c₁, shared := sh₁ }
    obtain ⟨e2, h2, h02⟩ := ih2 sMid henS (by dsimp only [sMid]; exact Vec4.get_set_same _ _ _) rfl
    have hEq : { sMid with cores := sMid.cores.set (kcCid isC1) c₂, shared := sh₂ } =
        { s with cores := s.cores.set (kcCid isC1) c₂, shared := sh₂ } := by
      dsimp only [sMid]
      exact congrArg (fun cs => { s with cores := cs, shared := sh₂ })
        (vec4_set_set_same s.cores (kcCid isC1) c₁ c₂)
    rw [hEq] at h2
    exact ⟨e1 ++ e2, bioSystemSteps_append h1 h2, fun ev hev =>
      (List.mem_append.mp hev).elim (h01 ev) (h02 ev)⟩

theorem Core2Exec.to_bioSystemSteps_012 {sys : BioSystem} {c₁ : BioCoreState}
    {sh₁ : BioSharedState} {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get 2 = true)
    (h : Core2Exec (sys.cores.get 2) sys.shared c₁ sh₁ inF outF ops pcs) :
    let sys₁ := { sys with cores := sys.cores.set 2 c₁, shared := sh₁ }
    ∃ evs : List BioEvent,
      BioSystemSteps evs sys sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys.coreEnabled.get 3) ev = true) ∧
      Core3Untouched sys sys₁ := by
  have hIso := h.preserves_isolation
  have hUnt : Core3Untouched sys { sys with cores := sys.cores.set 2 c₁, shared := sh₁ } :=
    ⟨⟨(Vec4.get_set_of_ne _ (by decide) _).symm, rfl,
      (hIso.2.2.2.2.2.2 3 (by decide)).symm, hIso.1.symm, hIso.2.2.2.2.1.symm,
      hIso.2.2.2.2.2.1.symm⟩,
     hIso.2.1, hIso.2.2.1, hIso.2.2.2.1⟩
  suffices hGen : ∀ (c₀ c₁ : BioCoreState) (sh₀ sh₁ : BioSharedState) inF outF ops pcs,
      Core2Exec c₀ sh₀ c₁ sh₁ inF outF ops pcs →
      ∀ s : BioSystem, s.coreEnabled.get 2 = true →
        s.cores.get 2 = c₀ → s.shared = sh₀ →
        ∃ evs : List BioEvent,
          BioSystemSteps evs s { s with cores := s.cores.set 2 c₁, shared := sh₁ } ∧
          (∀ ev ∈ evs, isEvent012 (s.coreEnabled.get 3) ev = true) by
    obtain ⟨evs, hS, h012⟩ := hGen _ _ _ _ _ _ _ _ h sys hen rfl rfl
    exact ⟨evs, hS, h012, hUnt⟩
  intro c₀ c₁ sh₀ sh₁ inF outF ops pcs hExec
  induction hExec with
  | refl c sh =>
    intro s _ hcg hsh
    refine ⟨[], ?_, fun _ hm => nomatch hm⟩
    have hEq : { s with cores := s.cores.set 2 c, shared := sh } = s := by
      cases s
      simp only [BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact vec4_set_get_self _ _, trivial, trivial, hsh.symm⟩
    rw [hEq]
    exact BioSystemSteps.nil _
  | @coreBurst c₀ c₁ sh₀ sh₁ clks ops pcs hex _ =>
    intro s henS hcg hsh
    obtain ⟨hS, h012⟩ := bioSystemSteps_coreRun_012 s 2 (by decide) clks henS
    rw [hcg, hsh, hex.run_eq] at hS
    exact ⟨_, hS, h012⟩
  | @peerPush c sh fid v hne3 _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.pushFifo fid v)], ?_, fun ev hev => ?_⟩
    · have h1 : (stepSystem s (.host (.pushFifo fid v))).1 =
          { s with cores := s.cores.set 2 c,
                   shared := { sh with
                     fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) } } := by
        cases s
        simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
        exact ⟨by rw [← hcg]; exact (vec4_set_get_self _ _).symm, trivial, trivial,
          by subst hsh; rfl⟩
      exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
    · simp only [List.mem_singleton] at hev
      subst hev
      simp only [isEvent012, bne_iff_ne]
      exact hne3
  | @hostDrain2 c sh v rest _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.popFifo 2)], ?_, fun ev hev => ?_⟩
    · have h1 : (stepSystem s (.host (.popFifo 2))).1 =
          { s with cores := s.cores.set 2 c,
                   shared := { sh with fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2 } } := by
        cases s
        simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
        exact ⟨by rw [← hcg]; exact (vec4_set_get_self _ _).symm, trivial, trivial,
          by subst hsh; rfl⟩
      exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
    · simp only [List.mem_singleton] at hev
      subst hev
      rfl
  | @trans _ c₁ c₂ _ sh₁ sh₂ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro s henS hcg hsh
    obtain ⟨e1, h1, h01⟩ := ih1 s henS hcg hsh
    let sMid := { s with cores := s.cores.set 2 c₁, shared := sh₁ }
    obtain ⟨e2, h2, h02⟩ := ih2 sMid henS (by dsimp only [sMid]; exact Vec4.get_set_same _ _ _) rfl
    have hEq : { sMid with cores := sMid.cores.set 2 c₂, shared := sh₂ } =
        { s with cores := s.cores.set 2 c₂, shared := sh₂ } := by
      dsimp only [sMid]
      exact congrArg (fun cs => { s with cores := cs, shared := sh₂ })
        (vec4_set_set_same s.cores 2 c₁ c₂)
    rw [hEq] at h2
    exact ⟨e1 ++ e2, bioSystemSteps_append h1 h2, fun ev hev =>
      (List.mem_append.mp hev).elim (h01 ev) (h02 ev)⟩

/-! ## 3. Unified 3-Core Session Execution & FIPS 203 KeyGen / Encaps / Decaps -/

/-- Core 2 full session preserving `FIFO0` and `FIFO1` emptiness so Core 0 & Core 1 run cleanly
immediately afterwards with zero artificial FIFO clear! -/
private theorem core2_session_exec_keep_empty01 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} (cmds : List Core2Cmd)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x000#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents)
    (hVal : Core2ProgValid cmds (c2BootStack st)) :
    let outWs := core2ProgOut cmds (c2BootStack st)
    ∃ c₁ sh₁ inF ops pcs,
      Core2Exec c₀ sh₀ c₁ sh₁ inF outWs ops pcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0c8#32 ∧ CoreGprsScrubbed c₁ ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] := by
  intro outWs
  obtain ⟨cB, shB, hExB, hInvB, _, _, _⟩ :=
    core2_boot_exec hnt hnp hpc him hst hemp hcfg
  obtain ⟨cP, shP, inP, opsP, pcsP, hExP, hInvP, _, _, _⟩ :=
    core2_program_exec cmds hInvB hVal
  obtain ⟨cH, shH, opsD, hExD, hntH, hnpH, hpcH, _, _, _, himH, hstH, _, hOthH, _, _⟩ :=
    core2_dispatch_exec 15#32 0#30 hInvP
  have hpcH' : cH.pc = 0x0b0#32 := by
    rw [hpcH]; unfold core2CmdEntryPc
    simp only [show (15#32 &&& 15#32 : BitVec 32).toNat = 15 by decide]
  have hstH' :
      readBioWords 2 shH 0x09e0#32 392 = List.ofFn (core2ProgStack cmds (c2BootStack st)) := by
    simpa only [show (15#32 &&& 15#32 : BitVec 32).toNat = 15 by decide, true_or, ↓reduceIte]
      using hstH
  obtain ⟨c1, sh1, hExH, hTr1, hpc1, hZero1, h26_1, _, hfif1, _, _⟩ :=
    core2_cmd_halt_exec hntH hnpH hpcH' himH hstH'
  have hTot := ((hExB.trans hExP).trans hExD).trans hExH
  refine ⟨c1, sh1, _, _, _,
    by simpa only [List.nil_append, List.append_nil] using hTot,
    hTr1, hpc1, core2Halted_to_clean hZero1 h26_1, ?_, ?_⟩
  · rw [hfif1, hOthH 0 (by decide)]
    exact hInvP.2.2.2.2.2.2.2.2.1 ⟨0, by decide⟩
  · rw [hfif1, hOthH 1 (by decide)]
    exact hInvP.2.2.2.2.2.2.2.2.1 ⟨1, by decide⟩

/-- **Unified 3-Core Session Composition (`baoweb_2k1p_3core_session_exec`):**
Composes Core 2 (`core2_session_exec`), Core 0 (`baoweb_2k1p_768_c0_end_to_end`), and Core 1
(`baoweb_2k1p_768_c1_end_to_end`) into ONE unified `BioSystemSteps evs sys₀ sys₁` with strictly
`isEvent012` events, `BaoWeb2k1pHaltedScrubbed sys₁`, and `Core3Untouched sys₀ sys₁`! -/
theorem baoweb_2k1p_3core_session_exec {sys₀ : BioSystem} (sess : MlKem768Session2k1p)
    (hReady : BaoWeb2k1pReady sys₀)
    (hVal2 : Core2ProgValid sess.cmds2 (c2BootStack (c2StackFnOfShared sys₀.shared))) :
    ∃ evs sys₁,
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ := by
  obtain ⟨hIm0, hIm1, hIm2⟩ := baoWeb2k1pImemsLoaded_iff.mp hReady.2.1
  obtain ⟨hEv0, hEv1, hEv2, _⟩ := baoWeb2k1pEvCfg_to_parts hReady.2.2.1
  have h0R := hReady.1 0 (by decide)
  have h1R := hReady.1 1 (by decide)
  have h2R := hReady.1 2 (by decide)
  have hEmp012 : ∀ f : Fin 3, (sys₀.shared.fifos.get ⟨f.val, by omega⟩).entries = [] :=
    fun f => hReady.2.2.2 ⟨f.val, by omega⟩ (fun h => by
      have hv : f.val = 3 := congrArg Fin.val h
      omega)
  -- Phase 1: Core 2 (`P`)
  obtain ⟨c2f, shA, _, _, _, hEx2, h2Tr, h2Pc, h2Scr, hEmp0A, hEmp1A⟩ :=
    core2_session_exec_keep_empty01 sess.cmds2 h2R.2.1 h2R.2.2.1 h2R.2.2.2 hIm2
      (readBioWords_c2StackFnOfShared sys₀.shared) hEmp012 hEv2 hVal2
  have hIso2 := hEx2.preserves_isolation
  obtain ⟨evs2, hSteps2, h012_2, hUnt2⟩ := hEx2.to_bioSystemSteps_012 h2R.1
  let sysA := { sys₀ with cores := sys₀.cores.set 2 c2f, shared := shA }
  -- Phase 2: Core 0 (`K0`)
  have hIm0A : KeccakImemLoaded false shA.imems := by
    intro i hi
    change (shA.imems.get 0).readWord (BitVec.ofNat 10 i) = (kcImageWords false)[i]
    rw [hIso2.2.2.2.2.2.2 0 (by decide)]
    exact hIm0 i hi
  have hIm1A : KeccakImemLoaded true shA.imems := by
    intro i hi
    change (shA.imems.get 1).readWord (BitVec.ofNat 10 i) = (kcImageWords true)[i]
    rw [hIso2.2.2.2.2.2.2 1 (by decide)]
    exact hIm1 i hi
  have hEv0A : KeccakFifoEmptyEvCfg false shA.fifoEvents := by rw [hIso2.2.2.1]; exact hEv0
  have hEv1A : KeccakFifoEmptyEvCfg true shA.fifoEvents := by rw [hIso2.2.2.1]; exact hEv1
  have hA0 : sysA.cores.get 0 = sys₀.cores.get 0 :=
    Vec4.get_set_of_ne (i := 2) (j := 0) sys₀.cores (by decide) c2f
  obtain ⟨_, c0f, shB, _, _, hEx0, h0Halt, h0Fif, _, h0Fe, _, h0Im⟩ :=
    baoweb_2k1p_768_c0_end_to_end (core₀ := sysA.cores.get 0) (sh₀ := shA) sess.cmds0
      (hA0 ▸ h0R.2.1) (hA0 ▸ h0R.2.2.1) (hA0 ▸ h0R.2.2.2) hIm0A hEv0A hEmp0A
  obtain ⟨evs0, hSteps0, h012_0, hUnt0⟩ :=
    hEx0.to_bioSystemSteps_012 (isC1 := false) (sys := sysA) h0R.1
  let sysB := { sysA with cores := sysA.cores.set 0 c0f, shared := shB }
  -- Phase 3: Core 1 (`K1`)
  have hIm1B : KeccakImemLoaded true shB.imems := by
    intro i hi
    change (shB.imems.get 1).readWord (BitVec.ofNat 10 i) = (kcImageWords true)[i]
    rw [h0Im 1 (by decide)]
    exact hIm1A i hi
  have hEv1B : KeccakFifoEmptyEvCfg true shB.fifoEvents := by rw [h0Fe]; exact hEv1A
  have hEmp1B : (shB.fifos.get 1).entries = [] := by rw [h0Fif 1 (by decide)]; exact hEmp1A
  have hB1 : sysB.cores.get 1 = sys₀.cores.get 1 := by
    dsimp only [sysB, sysA]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  obtain ⟨_, c1f, shC, _, _, hEx1, h1Halt, _, _, _, _, h1Im⟩ :=
    baoweb_2k1p_768_c1_end_to_end (core₀ := sysB.cores.get 1) (sh₀ := shB) sess.cmds1
      (hB1 ▸ h1R.2.1) (hB1 ▸ h1R.2.2.1) (hB1 ▸ h1R.2.2.2) hIm1B hEv1B hEmp1B
  obtain ⟨evs1, hSteps1, h012_1, hUnt1⟩ :=
    hEx1.to_bioSystemSteps_012 (isC1 := true) (sys := sysB) h1R.1
  let sysC := { sysB with cores := sysB.cores.set 1 c1f, shared := shC }
  obtain ⟨h0Tr, h0Pc, h0Scr, h0Seed⟩ := keccakHaltedScrubbed_to_clean h0Halt
  obtain ⟨h1Tr, h1Pc, h1Scr, h1Seed⟩ := keccakHaltedScrubbed_to_clean h1Halt
  have hC0 : sysC.cores.get 0 = c0f := by
    dsimp only [sysC]; rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
  have hC1 : sysC.cores.get 1 = c1f := by dsimp only [sysC]; exact Vec4.get_set_same _ _ _
  have hC2 : sysC.cores.get 2 = c2f := by
    dsimp only [sysC, sysB, sysA]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
  refine ⟨evs2 ++ evs0 ++ evs1, sysC,
    bioSystemSteps_append (bioSystemSteps_append hSteps2 hSteps0) hSteps1,
    fun ev hev => ?_,
    ⟨hC0 ▸ h0Tr, hC0 ▸ h0Pc, hC0 ▸ h0Scr,
     fun j hj => by rw [h1Im 0 (by decide)]; exact h0Seed j hj,
     hC1 ▸ h1Tr, hC1 ▸ h1Pc, hC1 ▸ h1Scr, h1Seed,
     hC2 ▸ h2Tr, hC2 ▸ h2Pc, hC2 ▸ h2Scr⟩,
    (hUnt2.trans hUnt0).trans hUnt1⟩
  rcases List.mem_append.mp hev with h20 | h1
  · rcases List.mem_append.mp h20 with h2 | h0
    · exact h012_2 ev h2
    · exact h012_0 ev h0
  · exact h012_1 ev h1

/-- **FIPS 203 ML-KEM-768 KeyGen 3-Core Execution (`baoweb_2k1p_keygen_3core_exec`):**
Zero-Kraken-TCB 3-core `BioSystemSteps` execution for ANY `(d, z)` with
`mlkem768KeyGenInternal d z = some (ek, dk)`. -/
theorem baoweb_2k1p_keygen_3core_exec {sys₀ : BioSystem} {d z ek dk : List UInt8}
    (hReady : BaoWeb2k1pReady sys₀) (hd : d.length = 32)
    (hkg : mlkem768KeyGenInternal d z = some (ek, dk)) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      out2.length = 576 ∧
      wordsLEBytes (out2.drop 288) ++ wordsLEBytes (out0.take 8) = ek ∧
      wordsLEBytes (out2.take 288) ++ ek ++
        wordsLEBytes (out0.drop (out0.length - 8)) ++ z = dk := by
  let seed0 := (readBioWords 0 sys₀.shared kStkBase 244).drop 235 |>.take 8
  obtain ⟨sess, hVal, hLen, hEk, hDk⟩ :=
    mlkem768_keygen_session_sound hd hkg (c2StackFnOfShared sys₀.shared) seed0
  obtain ⟨evs, sys₁, hSteps, h012, hHalt, hUnt⟩ :=
    baoweb_2k1p_3core_session_exec sess hReady hVal
  exact ⟨evs, sys₁, (evalKeccakSession sess.cmds0 seed0 0#32 0#32).2,
    core2ProgOut sess.cmds2 (c2BootStack (c2StackFnOfShared sys₀.shared)),
    hSteps, h012, hHalt, hUnt, hLen, hEk, hDk⟩

/-- **FIPS 203 ML-KEM-768 Encaps 3-Core Execution (`baoweb_2k1p_encaps_3core_exec`):**
Zero-Kraken-TCB 3-core `BioSystemSteps` execution for ANY `(ek, m)` with
`mlkem768EncapsInternal ek m = some (ct, ss)`. -/
theorem baoweb_2k1p_encaps_3core_exec {sys₀ : BioSystem} {ek m ct ss : List UInt8}
    (hReady : BaoWeb2k1pReady sys₀) (hm : m.length = 32)
    (henc : mlkem768EncapsInternal ek m = some (ct, ss)) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      wordsLEBytes out2 = ct ∧
      wordsLEBytes (out0.take 8) = ss := by
  let seed0 := (readBioWords 0 sys₀.shared kStkBase 244).drop 235 |>.take 8
  obtain ⟨sess, hVal, hCt, hSs⟩ :=
    mlkem768_encaps_session_sound hm henc (c2StackFnOfShared sys₀.shared) seed0
  obtain ⟨evs, sys₁, hSteps, h012, hHalt, hUnt⟩ :=
    baoweb_2k1p_3core_session_exec sess hReady hVal
  exact ⟨evs, sys₁, (evalKeccakSession sess.cmds0 seed0 0#32 0#32).2,
    core2ProgOut sess.cmds2 (c2BootStack (c2StackFnOfShared sys₀.shared)),
    hSteps, h012, hHalt, hUnt, hCt, hSs⟩

/-- **FIPS 203 ML-KEM-768 Decaps 3-Core Execution (`baoweb_2k1p_decaps_3core_exec`):**
Zero-Kraken-TCB 3-core `BioSystemSteps` execution for ANY `(dk, ct)` with
`mlkem768DecapsInternal dk ct = some ss`, including Core 2's constant-time `cmpMode = true`
FO re-encryption & `POP_FLAG` implicit-rejection selector! -/
theorem baoweb_2k1p_decaps_3core_exec {sys₀ : BioSystem} {dk ct ss : List UInt8}
    (hReady : BaoWeb2k1pReady sys₀)
    (hdk : dk.length = mlkem768DkBytes) (hct : ct.length = mlkem768CtBytes)
    (hdec : mlkem768DecapsInternal dk ct = some ss) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      (if out2.length = 9 then
        (if out2.getD 8 1#32 == 0#32 then wordsLEBytes (out0.take 8)
         else wordsLEBytes ((out0.drop 16).take 8)) = ss
       else wordsLEBytes ((out0.drop 16).take 8) = ss) := by
  let seed0 := (readBioWords 0 sys₀.shared kStkBase 244).drop 235 |>.take 8
  obtain ⟨sess, hVal, hSs⟩ :=
    mlkem768_decaps_session_sound hdk hct hdec (c2StackFnOfShared sys₀.shared) seed0
  obtain ⟨evs, sys₁, hSteps, h012, hHalt, hUnt⟩ :=
    baoweb_2k1p_3core_session_exec sess hReady hVal
  exact ⟨evs, sys₁, (evalKeccakSession sess.cmds0 seed0 0#32 0#32).2,
    core2ProgOut sess.cmds2 (c2BootStack (c2StackFnOfShared sys₀.shared)),
    hSteps, h012, hHalt, hUnt, hSs⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
