/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Zero-Kraken-TCB Multi-Core Kahn & Single-Core BIO Crypto Contract Builders (`MultiCoreKahn`)

Turns instruction-level `BioIsa.stepCore` executions (ZERO `.host _` events) into complete
`VexPerspective.BioCryptoOpContract` instances for 1-core and multi-core Baochip-1x BIO targets,
plus `Safely`, `LiveRank` fair termination, private-RAM isolation, and Kahn diamond/interleaving.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. `BioCryptoViewEq` & `.pinChange`/`.quantumTick`/`gpio` Non-Interference -/

private theorem vec4_ext {α : Type} {u v : Vec4 α} (h : ∀ i : Fin 4, u.get i = v.get i) :
    u = v := by
  cases u
  cases v
  exact congr (congr (congr (congrArg Vec4.mk (h 0)) (h 1)) (h 2)) (h 3)

@[expose] public section

theorem vec4_set_get_same {α : Type} (v : Vec4 α) (i : Fin 4) : v.set i (v.get i) = v :=
  vec4_ext fun _ => by grind [Vec4.get_set_same, Vec4.get_set_of_ne]

theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y :=
  vec4_ext fun _ => by grind [Vec4.get_set_same, Vec4.get_set_of_ne]

theorem vec4_set_comm {α : Type} (v : Vec4 α) {i j : Fin 4} (hne : i ≠ j) (x y : α) :
    (v.set i x).set j y = (v.set j y).set i x :=
  vec4_ext fun _ => by grind [Vec4.get_set_same, Vec4.get_set_of_ne]

/-- Equivalence of two `BioSystem` states modulo `shared.gpio` and `quantumEpoch`. -/
def BioCryptoViewEq (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores = s₂.cores ∧ s₁.coreEnabled = s₂.coreEnabled ∧ s₁.shared.imems = s₂.shared.imems ∧
  s₁.shared.fifos = s₂.shared.fifos ∧ s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents ∧ s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter ∧ s₁.shared.irqCfg = s₂.shared.irqCfg

theorem BioCryptoViewEq.refl (s : BioSystem) : BioCryptoViewEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem BioCryptoViewEq.symm {s₁ s₂ : BioSystem} (h : BioCryptoViewEq s₁ s₂) :
    BioCryptoViewEq s₂ s₁ := by grind [BioCryptoViewEq]

theorem BioCryptoViewEq.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : BioCryptoViewEq s₁ s₂) (h₂ : BioCryptoViewEq s₂ s₃) :
    BioCryptoViewEq s₁ s₃ := by grind [BioCryptoViewEq]

theorem BioCryptoViewEq.shared_eq_with_gpio {s₁ s₂ : BioSystem} (h : BioCryptoViewEq s₁ s₂) :
    s₂.shared = { s₁.shared with gpio := s₂.shared.gpio } := by
  rcases s₁ with ⟨_, _, _, ⟨⟩⟩
  rcases s₂ with ⟨_, _, _, ⟨⟩⟩
  grind [BioCryptoViewEq]

/-- `.pinChange rawPins` preserves `BioCryptoViewEq` unconditionally. -/
theorem stepSystem_pinChange_viewEq (sys : BioSystem) (rawPins : BitVec 32) :
    BioCryptoViewEq sys (stepSystem sys (.pinChange rawPins)).1 := BioCryptoViewEq.refl _

/-- Core `cid` at `(c, sh)` is not waiting on a quantum pulse (`x20`). -/
def NoQuantumAccess (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  isWaitingQuantum cid c sh = false

/-- Core `cid` at `(c, sh)` neither reads `x21` nor writes shared GPIO registers `x21..x25`
(`x26`/`x27` are per-core `gpioMask`/`eventMask` on `BioCoreState`, not `shared.gpio`). -/
def NoGpioAccess (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  if c.trapped then True else match c.pendingWb with
  | some wb => wb.rd ≠ .x21 ∧ wb.rd ≠ .x22 ∧ wb.rd ≠ .x23 ∧ wb.rd ≠ .x24 ∧ wb.rd ≠ .x25
  | none =>
    let pc32 := c.pc &&& ~~~1#32
    match bioDecode (bioFetchHalf cid sh pc32) (bioFetchWord32 cid sh pc32) with
    | none => True
    | some d =>
      ((d.raddr1 ≠ .x21 ∧ d.raddr2 ≠ .x21) ∨
        (d.ren1 = false ∧ d.ren2 = false ∧
          ∃ rd ofs, d.instr.op = .JAL rd (.int64 ofs) ∧
            d.rd = if rd == .x0 then none else some rd)) ∧
      match d.rd with
      | some rd => rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25
      | none => True
end

private theorem stepCore_map_shared (cid : CoreId) (f : BioSharedState → BioSharedState)
    (hRd : ∀ sh a, bioReadWord32 cid (f sh) a = bioReadWord32 cid sh a)
    (hWr : ∀ sh a w strb, bioWriteMasked cid (f sh) a w strb = f (bioWriteMasked cid sh a w strb))
    (hSh : ∀ sh m, (f sh).fifos = sh.fifos ∧ (f sh).aggregatedEvents = sh.aggregatedEvents ∧
      popMaskedFifos (f sh) m = f (popMaskedFifos sh m))
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (hWb : ∀ wb, c.trapped = false → c.pendingWb = some wb →
      applyDeviceWrite c (f sh) wb.rd wb.wdata =
        ((applyDeviceWrite c sh wb.rd wb.wdata).1, f (applyDeviceWrite c sh wb.rd wb.wdata).2))
    (hDec : ∀ d, c.trapped = false → c.pendingWb = none →
      bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      readBioReg cid c (f sh) env d.raddr1 = readBioReg cid c sh env d.raddr1 ∧
      readBioReg cid c (f sh) env d.raddr2 = readBioReg cid c sh env d.raddr2 ∧
      ∀ rd shM w, d.rd = some rd → applyDeviceWrite c (f shM) rd w =
        ((applyDeviceWrite c shM rd w).1, f (applyDeviceWrite c shM rd w).2)) :
    let r := stepCore cid c sh env
    stepCore cid c (f sh) env = (r.1, f r.2.1, r.2.2) := by
  have hEff : ∀ sh0 eff, evalBioEffects cid (f sh0) eff =
      (evalBioEffects cid sh0 eff).map fun p => (p.1, f p.2) := fun sh0 eff => by
    induction eff generalizing sh0 with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () sh0
    | nonmem_load _ _ _ _ ih =>
      simpa [evalBioEffects, bioReadByte, bioReadHalf, hRd] using ih _ _ sh0
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hCw : ∀ sh' rd, checkWriteBlock (f sh') env rd = checkWriteBlock sh' env rd :=
    fun _ rd => by cases rd <;> simp [checkWriteBlock, (hSh _ 0#4).1]
  have hDp : ∀ sh' er pc d, execBioDatapath cid (f sh') er pc d =
      (execBioDatapath cid sh' er pc d).map fun p => (p.1, p.2.1, f p.2.2) := fun sh' er pc d => by
    simp only [execBioDatapath, execBioDatapathOp, hEff]
    cases evalBioEffects cid sh' _ <;> try rfl
    cases d.instr.op <;>
      simp [execMisalignedFallback, bioReadHalf, hRd, bioWriteHalf, bioWriteWord32, hWr]
  unfold stepCore
  cases ht : c.trapped <;> try rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hpw : c.pendingWb with
  | some wb =>
    simp only [hCw]
    cases checkWriteBlock sh env wb.rd <;> simp [hWb wb ht hpw]
  | none =>
    simp only [bioFetchHalf, bioFetchWord32, bioReadHalf, hRd]
    cases hdec : bioDecode _ _ <;> try rfl
    rename_i d
    obtain ⟨hr1, hr2, hdw⟩ := hDec d ht hpw
      (by simpa [bioFetchHalf, bioFetchWord32, bioReadHalf] using hdec)
    dsimp only
    rw [show checkReadBlock c (f sh) env d = checkReadBlock c sh env d by
      simp [checkReadBlock, firstEmptyFifo, (hSh _ 0#4).1, (hSh _ 0#4).2.1]]
    cases checkReadBlock c sh env d <;> try rfl
    dsimp only
    rw [show buildKrakenEvalRegs cid c (f sh) env d = buildKrakenEvalRegs cid c sh env d by
      simp [buildKrakenEvalRegs, hr1, hr2], (hSh sh _).2.2, hDp]
    cases execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
        (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d <;> try rfl
    rename_i res
    rcases res with ⟨_, wbVal?, shM⟩
    cases hrd : d.rd <;> cases wbVal? <;> try rfl
    simp only [Option.map, hCw]
    cases checkWriteBlock shM env _ <;> try simp [hdw _ shM _ hrd]
    cases hasSideEffectOrVolatileRead d <;> rfl

private theorem execBioDatapath_fifos_wb {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d) (cid : CoreId)
    (sh : BioSharedState) (evalRegs : Kraken.RISCV.RegFile 32) (pc32 : BitVec 32)
    {nextPc : BitVec 32} {wbVal? : Option (BitVec 32)} {sh' : BioSharedState}
    (h : execBioDatapath cid sh evalRegs pc32 d = some (nextPc, wbVal?, sh')) :
    sh'.fifos = sh.fifos ∧ (∀ rd, d.rd = some rd → wbVal?.isSome = true) := by
  have hWm : ∀ s a w strb, (bioWriteMasked cid s a w strb).fifos = s.fifos :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have heff : ∀ sh0 eff {st' sh1}, evalBioEffects cid sh0 eff = some (st', sh1) →
      sh1.fifos = sh0.fifos := fun sh0 eff => by
    induction eff generalizing sh0 with
    | done _ => exact fun h => congrArg (fun p => p.2.fifos) (Option.some.inj h).symm
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact (ih () sh0 ·)
    | nonmem_load _ _ _ _ ih => exact (ih _ _ sh0 ·)
    | nonmem_store _ _ _ _ ih =>
      intro _ _ he
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
      split at he <;> try split at he
      all_goals exact (ih _ _ he).trans (hWm ..)
    | _ => exact fun h => nomatch h
  unfold execBioDatapath execBioDatapathOp at h
  dsimp only at h
  cases he : evalBioEffects cid sh _ with
  | some _ =>
    rw [he] at h
    cases h
    exact ⟨heff sh _ he, fun _ hrd => by simp [hrd]⟩
  | none =>
    rw [he] at h
    cases hop : d.instr.op <;>
      simp only [execMisalignedFallback, hop, bioWriteHalf, bioWriteWord32] at h <;> cases h
    all_goals first
      | exact ⟨rfl, fun _ _ => rfl⟩
      | exact ⟨hWm .., fun _ hrd => by
          have := (bioDecode_spec hdec).2.2.2.1 (by simp [isFenceOp, hop])
          grind [opArchRd, bioDestReg]⟩

@[expose] public section

/-- `stepCore`'s `StepStatus` is unconditionally independent of `shared.gpio` and `env.clkCount`. -/
theorem stepCore_status_gpio_clk_irrel (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (q : Bool) (clk₁ clk₂ : BitVec 30) (g : GpioState) :
    (stepCore cid c { sh with gpio := g } { quantum := q, clkCount := clk₂ }).2.2 =
      (stepCore cid c sh { quantum := q, clkCount := clk₁ }).2.2 := by
  let e1 : BioCoreEnv := ⟨q, clk₁⟩
  let e2 : BioCoreEnv := ⟨q, clk₂⟩
  let sh' : BioSharedState := { sh with gpio := g }
  change (stepCore cid c sh' e2).2.2 = (stepCore cid c sh e1).2.2
  unfold stepCore
  cases c.trapped <;> try rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases c.pendingWb with
  | some wb =>
    dsimp only
    rw [show checkWriteBlock sh' e2 wb.rd = checkWriteBlock sh e1 wb.rd by cases wb.rd <;> rfl]
    cases checkWriteBlock sh e1 wb.rd <;> rfl
  | none =>
    dsimp only
    generalize c.pc &&& ~~~1#32 = pc
    simp only [show bioFetchHalf cid sh' pc = bioFetchHalf cid sh pc from rfl,
      show bioFetchWord32 cid sh' pc = bioFetchWord32 cid sh pc from rfl]
    cases hdec : bioDecode (bioFetchHalf cid sh pc) (bioFetchWord32 cid sh pc) <;> try rfl
    rename_i d
    simp only [show checkReadBlock c sh' e2 d = checkReadBlock c sh e1 d from rfl]
    cases checkReadBlock c sh e1 d <;> try rfl
    dsimp only
    have hdp := fun s e => Option.isSome_iff_exists.mp
      (execBioDatapath_isSome_of_bioDecode cid (popMaskedFifos s (bioFifoRdMask d))
        (buildKrakenEvalRegs cid c s e d) pc hdec)
    obtain ⟨⟨_, wb1, shM1⟩, hdp1⟩ := hdp sh e1
    obtain ⟨⟨_, wb2, shM2⟩, hdp2⟩ := hdp sh' e2
    rw [hdp1, hdp2]
    cases hrd : d.rd <;> try rfl
    rename_i rd
    obtain ⟨hf1, hw1⟩ := execBioDatapath_fifos_wb hdec _ _ _ _ hdp1
    obtain ⟨hf2, hw2⟩ := execBioDatapath_fifos_wb hdec _ _ _ _ hdp2
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (hw1 rd hrd)
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (hw2 rd hrd)
    dsimp only
    rw [show checkWriteBlock shM2 e2 rd = checkWriteBlock shM1 e1 rd by
      cases rd <;> simp [checkWriteBlock, hf2.trans hf1.symm, e1, e2]]
    cases checkWriteBlock shM1 e1 rd <;> try rfl
    cases hasSideEffectOrVolatileRead d <;> rfl

theorem noQuantumAccess_withGpio (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (g : GpioState) : NoQuantumAccess cid c { sh with gpio := g } ↔ NoQuantumAccess cid c sh := by
  simp only [NoQuantumAccess, isWaitingQuantum,
    stepCore_status_gpio_clk_irrel cid c sh false 0#30 0#30 g]

theorem noQuantumAccess_of_trapped (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (ht : c.trapped = true) : NoQuantumAccess cid c sh := by
  simp [NoQuantumAccess, isWaitingQuantum, stepCore, ht]

theorem noQuantumAccess_of_stepCore_nonQuantum (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (clk : BitVec 30)
    (h1 : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 ≠ .blocked .quantum)
    (h2 : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 ≠
      .blockedWriteback .quantum) : NoQuantumAccess cid c sh := by
  unfold NoQuantumAccess isWaitingQuantum
  rw [stepCore_status_gpio_clk_irrel cid c sh false clk 0#30 sh.gpio]
  cases h : (stepCore cid c sh { clkCount := clk }).2.2 with
  | blocked r | blockedWriteback r => cases r <;> grind
  | stepped | trapped => rfl

/-- `.quantumTick mask clks` preserves `BioCryptoViewEq` when no enabled core waits on `x20`. -/
theorem stepSystem_quantumTick_viewEq (sys : BioSystem) (mask : BitVec 4)
    (clks : Vec4 (BitVec 30)) (hno : ∀ cid : CoreId, sys.coreEnabled.get cid = true →
      NoQuantumAccess cid (sys.cores.get cid) sys.shared) :
    BioCryptoViewEq sys (stepSystem sys (.quantumTick mask clks)).1 := by
  have hStep : ∀ (s : BioSystem) (cid : CoreId), BioCryptoViewEq sys s →
      BioCryptoViewEq sys (releaseQuantumCore s mask clks cid) := fun s cid hvs => by
    refine hvs.trans ?_
    unfold releaseQuantumCore
    cases h1 : mask.getLsbD cid.val <;> try exact .refl _
    dsimp only
    cases h2 : s.coreEnabled.get cid <;> try exact .refl _
    have hq : isWaitingQuantum cid (s.cores.get cid) s.shared = false := by
      rw [← hvs.1, hvs.shared_eq_with_gpio]
      exact (noQuantumAccess_withGpio ..).mpr (hno cid (hvs.2.1 ▸ h2))
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq]
    exact .refl _
  exact hStep _ 3 (hStep _ 2 (hStep _ 1 (hStep _ 0 (.refl _))))

/-- Whenever an instruction neither reads `x21` nor writes shared GPIO registers `x21..x25`,
`stepCore` commutes with changing `shared.gpio`. -/
theorem stepCore_gpio_irrel (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (g : GpioState) (hno : NoGpioAccess cid c sh) :
    let r := stepCore cid c sh env
    stepCore cid c { sh with gpio := g } env = (r.1, { r.2.1 with gpio := g }, r.2.2) := by
  have hDw : ∀ sh' rd w, (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
      applyDeviceWrite c { sh' with gpio := g } rd w =
        ((applyDeviceWrite c sh' rd w).1, { (applyDeviceWrite c sh' rd w).2 with gpio := g }) :=
    fun _ rd _ _ => by cases rd <;> first | rfl | grind
  cases ht : c.trapped
  · cases hpw : c.pendingWb with
    | some wb =>
      have hwb : wb.rd ≠ .x21 ∧ wb.rd ≠ .x22 ∧ wb.rd ≠ .x23 ∧ wb.rd ≠ .x24 ∧ wb.rd ≠ .x25 := by
        simpa [NoGpioAccess, ht, hpw] using hno
      unfold stepCore
      simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw]
      have hcw : checkWriteBlock { sh with gpio :=
        g } env wb.rd = checkWriteBlock sh env wb.rd := by
        cases wb.rd <;> rfl
      rw [hcw]
      cases checkWriteBlock sh env wb.rd <;> simp [hDw sh wb.rd wb.wdata hwb]
    | none =>
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none =>
        unfold stepCore
        simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw, bioFetchHalf, bioFetchWord32,
          bioReadHalf] at hdec ⊢
        simp only [bioReadWord32] at hdec ⊢
        rw [hdec]
      | some d =>
        simp only [NoGpioAccess, ht, Bool.false_eq_true, ↓reduceIte, hpw, hdec] at hno
        rcases hno with ⟨hsrc, hrd⟩
        rcases hsrc with ⟨hr1, hr2⟩ | ⟨_, _, rd', ofs', hop, hrdEq⟩
        · refine stepCore_map_shared cid ({ · with gpio := g }) (fun _ _ => rfl)
            (fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr])
            (fun _ _ => ⟨rfl, rfl, rfl⟩) c sh env
            (fun wb ht' hpw' => by rw [hpw] at hpw'; cases hpw')
            (fun d' _ _ hdec' => by
              rw [hdec] at hdec'; cases hdec'
              refine ⟨?_, ?_, fun rd shM w hEq => hDw shM rd w (by simpa [hEq] using hrd)⟩
              · cases h1 : d.raddr1 <;> first | rfl | grind
              · cases h2 : d.raddr2 <;> first | rfl | grind)
        · unfold stepCore
          simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw, bioFetchHalf, bioFetchWord32,
            bioReadHalf] at hdec ⊢
          have hRd : ∀ a, bioReadWord32 cid { sh with gpio := g } a = bioReadWord32 cid sh a :=
            fun _ => rfl
          simp only [hRd, hdec]
          have hcr : checkReadBlock c { sh with gpio := g } env d = checkReadBlock c sh env d := rfl
          rw [hcr]
          cases checkReadBlock c sh env d <;> try rfl
          dsimp only
          have hdp : ∀ er1 er2,
              execBioDatapath cid (popMaskedFifos { sh with gpio := g } (bioFifoRdMask d)) er1
                (c.pc &&& ~~~1#32) d =
              (execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d)) er2
                (c.pc &&& ~~~1#32) d).map fun p => (p.1, p.2.1, { p.2.2 with gpio := g }) := by
            intro er1 er2
            unfold execBioDatapath execBioDatapathOp
            rw [hop, hrdEq]
            dsimp only [RISCV.Operation.interp, evalBioEffects, opArchRd, bioDestReg,
              RISCV.ConstExpr.interp!, RISCV.ConstExpr.evalBranchTarget, RISCV.Config.bits,
              RISCV.Xlen.bits, isFenceOp, RISCV.MachineData.setReg]
            cases h0 : (rd' == .x0)
            · have hne : rd' ≠ .x0 := by
                intro heq; subst heq; cases h0
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
                RISCV.RegFile.get_set_same _ hne _]
              rfl
            · simp only [↓reduceIte, Option.map_none]
              rfl
          rw [hdp (buildKrakenEvalRegs cid c { sh with gpio := g } env d)
            (buildKrakenEvalRegs cid c sh env d)]
          cases hres : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
          | none => rfl
          | some res =>
            rcases res with ⟨_, wbVal?, shM⟩
            cases hrd' : d.rd <;> cases wbVal? <;> try rfl
            rename_i rd w
            simp only [Option.map]
            have hcw : checkWriteBlock { shM with gpio := g } env rd =
                checkWriteBlock shM env rd := by cases rd <;> rfl
            rw [hcw]
            cases checkWriteBlock shM env rd
            · simp only [hDw shM rd w (by simpa [hrd'] using hrd)]
            · cases hasSideEffectOrVolatileRead d <;> rfl
  · unfold stepCore; simp [ht]

/-- `.coreStep cid clk` preserves `BioCryptoViewEq` whenever `NoGpioAccess` holds on `cid`. -/
theorem stepSystem_coreStep_viewEq {s₁ s₂ : BioSystem} (cid : CoreId) (clk : BitVec 30)
    (hv : BioCryptoViewEq s₁ s₂)
    (hno : s₁.coreEnabled.get cid = true → NoGpioAccess cid (s₁.cores.get cid) s₁.shared) :
    BioCryptoViewEq (stepSystem s₁ (.coreStep cid clk)).1
      (stepSystem s₂ (.coreStep cid clk)).1 := by
  cases hen : s₁.coreEnabled.get cid with
  | false => simpa [stepSystem, hen, hv.2.1 ▸ hen] using hv
  | true =>
    simp only [stepSystem, hen, hv.2.1 ▸ hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← hv.1, hv.shared_eq_with_gpio, stepCore_gpio_irrel cid _ _ _ s₂.shared.gpio (hno hen)]
    exact ⟨rfl, hv.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Core-Step No-Op, Lift, `MultiCoreWaveStep`, & Dispatch Combinators -/

/-- Non-quantum `stepCore` environment stream from clock samples `clks`. -/
def nonQuantumEnvs (clks : List (BitVec 30)) : List BioCoreEnv :=
  clks.map fun clk => { quantum := false, clkCount := clk }

theorem bioCoreSteps_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    bioCoreSteps cid c sh (e1 ++ e2) =
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

theorem stepSystem_coreStep_disabled_eq (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (hdis : sys.coreEnabled.get cid = false) :
    (stepSystem sys (.coreStep cid clk)).1 = sys := by simp [stepSystem, hdis]

theorem stepSystem_coreStep_trapped_eq (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (htrap : (sys.cores.get cid).trapped = true) :
    (stepSystem sys (.coreStep cid clk)).1 = sys := by
  cases hen : sys.coreEnabled.get cid <;>
    simp [stepSystem, hen, stepCore_trapped_idempotent _ _ _ _ htrap, vec4_set_get_same]

theorem stepSystem_coreStep_blocked_eq (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    {reason : BlockReason}
    (hblk : (stepCore cid (sys.cores.get cid) sys.shared
      { quantum := false, clkCount := clk }).2.2 = .blocked reason) :
    (stepSystem sys (.coreStep cid clk)).1 = sys := by
  cases hen : sys.coreEnabled.get cid with
  | false => simp [stepSystem, hen]
  | true =>
    have ⟨hc, hsh⟩ := stepCore_blocked_no_state_change _ _ _ _ hblk
    simp [stepSystem, hen, hc, hsh, vec4_set_get_same]

/-- Core `cid` is parked in `sys`: disabled, trapped, or blocked on a non-quantum wait. -/
def IsParkedCore (cid : CoreId) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get cid = false ∨ (sys.cores.get cid).trapped = true ∨
  ∃ reason : BlockReason, reason ≠ .quantum ∧
    (stepCore cid (sys.cores.get cid) sys.shared { quantum := false }).2.2 = .blocked reason

theorem stepSystem_coreStep_parked_eq (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (hp : IsParkedCore cid sys) : (stepSystem sys (.coreStep cid clk)).1 = sys := by
  rcases hp with h | h | ⟨_, _, h⟩
  · exact stepSystem_coreStep_disabled_eq _ _ _ h
  · exact stepSystem_coreStep_trapped_eq _ _ _ h
  · exact stepSystem_coreStep_blocked_eq _ _ _
      ((stepCore_status_gpio_clk_irrel cid _ _ false 0#30 clk _).trans h)

theorem noQuantumAccess_of_parked (sys : BioSystem) (cid : CoreId) (hp : IsParkedCore cid sys)
    (hen : sys.coreEnabled.get cid = true) :
    NoQuantumAccess cid (sys.cores.get cid) sys.shared := by
  rcases hp with h | h | ⟨_, _, h⟩
  · grind
  · exact noQuantumAccess_of_trapped _ _ _ h
  · exact noQuantumAccess_of_stepCore_nonQuantum _ _ _ 0#30 (by grind) (by grind)

/-- Unified dispatch for `IsCryptoEnvBioEvent`: auto-handles `.pinChange`, `.quantumTick`,
and disabled `.coreStep`, leaving only enabled `.coreStep`. -/
theorem cryptoEnv_step_dispatch {P : BioSystem → Prop} {bio : BioSystem} {ev : BioEvent}
    (hEv : IsCryptoEnvBioEvent ev)
    (hNoQ : ∀ cid : CoreId, bio.coreEnabled.get cid = true →
      NoQuantumAccess cid (bio.cores.get cid) bio.shared)
    (hView : ∀ s', BioCryptoViewEq bio s' → P s')
    (hCore : ∀ cid clk, bio.coreEnabled.get cid = true →
      P (stepSystem bio (.coreStep cid clk)).1) : P (stepSystem bio ev).1 := by
  cases ev with
  | pinChange p => exact hView _ (stepSystem_pinChange_viewEq bio p)
  | quantumTick m clks => exact hView _ (stepSystem_quantumTick_viewEq bio m clks hNoQ)
  | coreStep cid clk =>
    cases hen : bio.coreEnabled.get cid with
    | false => exact (stepSystem_coreStep_disabled_eq bio cid clk hen).symm ▸ hView bio (.refl bio)
    | true => exact hCore cid clk hen
  | dmaReqSet _ | host _ => exact hEv.elim

/-- Lift any finite `bioCoreSteps` execution on enabled core `cid` to `.coreStep`-only
`BioSystemSteps` (ZERO `.host _` events). -/
theorem bioSystemSteps_coreRun_lift (sys : BioSystem) (cid : CoreId)
    (clks : List (BitVec 30)) (hen : sys.coreEnabled.get cid = true) :
    let (c', sh') := bioCoreSteps cid (sys.cores.get cid) sys.shared (nonQuantumEnvs clks)
    BioSystemSteps (clks.map fun clk => .coreStep cid clk) sys
      { sys with cores := sys.cores.set cid c', shared := sh' } := by
  induction clks generalizing sys with
  | nil => simpa [nonQuantumEnvs, bioCoreSteps, vec4_set_get_same] using BioSystemSteps.nil sys
  | cons clk _ ih =>
    rcases hst : stepCore cid (sys.cores.get cid) sys.shared { clkCount := clk } with ⟨c1, sh1, _⟩
    simpa [nonQuantumEnvs, bioCoreSteps, hst, Vec4.get_set_same, vec4_set_set_same] using
      BioSystemSteps.cons (by simp [stepSystem, hen, hst])
        (ih { sys with cores := sys.cores.set cid c1, shared := sh1 } hen)

/-- Composable `.coreStep`-only multi-core wave execution from `s0` to `s1`. -/
structure MultiCoreWaveStep (s0 s1 : BioSystem) where
  evs : List BioEvent
  only_coreStep : ∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk
  steps : BioSystemSteps evs s0 s1

def MultiCoreWaveStep.refl (s : BioSystem) : MultiCoreWaveStep s s :=
  ⟨[], (fun _ h => nomatch h), .nil s⟩

def MultiCoreWaveStep.trans {s0 s1 s2 : BioSystem}
    (w1 : MultiCoreWaveStep s0 s1) (w2 : MultiCoreWaveStep s1 s2) : MultiCoreWaveStep s0 s2 :=
  ⟨w1.evs ++ w2.evs,
   fun ev h => (List.mem_append.mp h).elim (w1.only_coreStep ev) (w2.only_coreStep ev),
   bioSystemSteps_append w1.steps w2.steps⟩

def MultiCoreWaveStep.ofCoreRun (sys : BioSystem) (cid : CoreId) (clks : List (BitVec 30))
    (hen : sys.coreEnabled.get cid = true) :
    MultiCoreWaveStep sys
      { sys with
        cores := sys.cores.set cid
          (bioCoreSteps cid (sys.cores.get cid) sys.shared (nonQuantumEnvs clks)).1
        shared :=
          (bioCoreSteps cid (sys.cores.get cid) sys.shared (nonQuantumEnvs clks)).2 } :=
  ⟨clks.map fun clk => .coreStep cid clk,
   fun _ h =>
     let ⟨clk, _, hEq⟩ := List.mem_map.mp h
     ⟨cid, clk, hEq.symm⟩,
   bioSystemSteps_coreRun_lift sys cid clks hen⟩

theorem MultiCoreWaveStep.all_cryptoEnv {s0 s1 : BioSystem} (w : MultiCoreWaveStep s0 s1) :
    ∀ ev ∈ w.evs, IsCryptoEnvBioEvent ev := fun ev h => by
  obtain ⟨_, _, rfl⟩ := w.only_coreStep ev h
  trivial

private theorem corePcTrace_append {cid : CoreId} {s0 s1 : BioSystem} {e1 e2 : List BioEvent}
    (h : BioSystemSteps e1 s0 s1) :
    corePcTrace cid s0 (e1 ++ e2) = (corePcTrace cid s0 e1).dropLast ++ corePcTrace cid s1 e2 := by
  induction h with
  | nil _ => rfl
  | cons hs hrest ih =>
    simp only [List.cons_append, corePcTrace, hs, ih]
    cases hrest <;> simp [corePcTrace, List.dropLast_cons_of_ne_nil]

/-- Compositional `corePcTrace` equality across concatenated `BioSystemSteps` waves. -/
theorem corePcTrace_append_eq {cid : CoreId} {s1 s2 s1' s2' : BioSystem}
    {e1 e1' e2 e2' : List BioEvent}
    (h1 : BioSystemSteps e1 s1 s1') (h2 : BioSystemSteps e1' s2 s2')
    (ht1 : corePcTrace cid s1 e1 = corePcTrace cid s2 e1')
    (ht2 : corePcTrace cid s1' e2 = corePcTrace cid s2' e2') :
    corePcTrace cid s1 (e1 ++ e2) = corePcTrace cid s2 (e1' ++ e2') := by
  rw [corePcTrace_append h1, corePcTrace_append h2, ht1, ht2]

theorem corePcTrace_coreRun_other (sys : BioSystem) (cid other : CoreId) (hne : other ≠ cid)
    (clks : List (BitVec 30)) (hen : sys.coreEnabled.get cid = true) :
    corePcTrace other sys (clks.map fun clk => .coreStep cid clk) =
      List.replicate (clks.length + 1) (sys.cores.get other).pc := by
  induction clks generalizing sys with
  | nil => rfl
  | cons clk _ ih =>
    rcases hst : stepCore cid (sys.cores.get cid) sys.shared { clkCount := clk } with ⟨c1, sh1, _⟩
    simpa [corePcTrace, stepSystem, hen, hst, List.replicate_succ, Vec4.get_set_of_ne _ hne.symm]
      using ih { sys with cores := sys.cores.set cid c1, shared := sh1 } hen

theorem corePcTrace_coreRun_self (sys : BioSystem) (cid : CoreId)
    (clks : List (BitVec 30)) (hen : sys.coreEnabled.get cid = true)
    (pcs : Fin (clks.length + 1) → BitVec 32)
    (hpc : ∀ (k : Nat) (hk : k ≤ clks.length),
      (bioCoreSteps cid (sys.cores.get cid) sys.shared (nonQuantumEnvs (clks.take k))).1.pc =
        pcs ⟨k, Nat.lt_succ_of_le hk⟩) :
    corePcTrace cid sys (clks.map fun clk => .coreStep cid clk) = List.ofFn pcs := by
  induction clks generalizing sys with
  | nil => simpa [corePcTrace, nonQuantumEnvs, bioCoreSteps] using hpc 0 (Nat.zero_le _)
  | cons clk _ ih =>
    rcases hst : stepCore cid (sys.cores.get cid) sys.shared { clkCount := clk } with ⟨c1, sh1, _⟩
    have hRest := ih { sys with cores := sys.cores.set cid c1, shared := sh1 } hen
      (fun i => pcs i.succ) fun k hk => by
        simpa [Vec4.get_set_same, nonQuantumEnvs, bioCoreSteps, hst] using
          hpc (k + 1) (Nat.succ_le_succ hk)
    simpa [corePcTrace, stepSystem, hen, hst, List.ofFn_succ, hRest, nonQuantumEnvs, bioCoreSteps]
      using hpc 0 (Nat.zero_le _)

/-! ## 3. Multi-Core Kahn Contract Builder (`MultiCoreExecSpec` → `mkMultiCoreBioContract`) -/

/-- One-step non-host `BioSystem` transition relation (`Verify.Concurrency.Safely`). -/
def cryptoEnvStepTrans (s : BioSystem) (R : BioSystem → Prop) : Prop :=
  ∀ ev : BioEvent, IsCryptoEnvBioEvent ev → R (stepSystem s ev).1

/-- Any `BioCryptoOpContract` immediately satisfies `Safely cryptoEnvStepTrans`. -/
theorem bioCryptoOpContract_safely {Inp mask imemPred validInp feedInputs expectedOut}
    (c : BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hInp : validInp inp)
    (hReady : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => c.Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  ⟨c.Inv inp, c.init_ok inp bio0 hInp hReady, fun y hy =>
    (Classical.em (c.Done y)).elim
      (fun hd =>
        let ⟨h2, _, h3⟩ := c.done_exact_output inp y hy hd
        .inl ⟨hd, h2, h3⟩)
      (fun _ => .inr ⟨c.Inv inp, fun _ => c.step_preserves inp y _ hy, fun _ => id⟩)⟩

private theorem bioSystemSteps_preserves {P : BioSystem → Prop}
    (hStep : ∀ s ev, P s → IsCryptoEnvBioEvent ev → P (stepSystem s ev).1)
    {es : List BioEvent} {s0 s1 : BioSystem}
    (hSteps : BioSystemSteps es s0 s1) (hEvs : ∀ ev ∈ es, IsCryptoEnvBioEvent ev) (h0 : P s0) :
    P s1 := by
  induction hSteps with
  | nil _ => exact h0
  | cons hs _ ih =>
    exact ih (fun e he => hEvs e (List.mem_cons_of_mem _ he))
      (hs ▸ hStep _ _ h0 (hEvs _ (List.mem_cons_self ..)))

/-- **Multi-Core Kahn BIO Execution Specification (`MultiCoreExecSpec`):**
Decouples view-invariant Kahn safety (`KInv`, `KDone`), enabled-core `.coreStep` preservation,
and a secret-independent `.coreStep`-only wave schedule `waveEvs`. -/
structure MultiCoreExecSpec (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (expectedOut : Inp → List (BitVec 32)) where
  KInv : Inp → BioSystem → Prop
  KDone : BioSystem → Prop
  inv_viewEq : ∀ inp s₁ s₂, BioCryptoViewEq s₁ s₂ → KInv inp s₁ → KInv inp s₂
  done_viewEq : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → KDone s₁ → KDone s₂
  no_quantum : ∀ inp bio, KInv inp bio → ∀ cid : CoreId, bio.coreEnabled.get cid = true →
    NoQuantumAccess cid (bio.cores.get cid) bio.shared
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KInv inp (feedInputs inp bio0)
  coreStep_preserves : ∀ inp bio cid clk, KInv inp bio → bio.coreEnabled.get cid = true →
    KInv inp (stepSystem bio (.coreStep cid clk)).1
  imem_preserved : ∀ inp bio, KInv inp bio → imemPred bio.shared.imems
  no_pre_done_traps : ∀ inp bio, KInv inp bio → ¬ KDone bio →
    ∀ cid : CoreId, (bio.cores.get cid).trapped = false
  done_coreStep_mono : ∀ inp bio cid clk, KInv inp bio → KDone bio →
    bio.coreEnabled.get cid = true → KDone (stepSystem bio (.coreStep cid clk)).1
  done_exact_output : ∀ inp bio, KInv inp bio → KDone bio →
    (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧ (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  waveEvs : List BioEvent
  wave_only_coreStep : ∀ ev ∈ waveEvs, ∃ cid clk, ev = .coreStep cid clk
  wave_reaches_done : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KDone (runTrace (feedInputs inp bio0) waveEvs)
  wave_pc_ct : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 → ∀ cid : CoreId,
    corePcTrace cid (feedInputs inp₁ bio0) waveEvs = corePcTrace cid (feedInputs inp₂ bio0) waveEvs

/-- Discharge `done_coreStep_mono` whenever `KDone` implies every core is parked. -/
theorem done_coreStep_mono_of_parked {KDone : BioSystem → Prop}
    (hParked : ∀ bio, KDone bio → ∀ cid : CoreId, IsParkedCore cid bio)
    {bio : BioSystem} {cid : CoreId} {clk : BitVec 30} (hd : KDone bio) :
    KDone (stepSystem bio (.coreStep cid clk)).1 :=
  (stepSystem_coreStep_parked_eq bio cid clk (hParked bio hd cid)).symm ▸ hd

section MultiCore

variable {Inp : Type} {mask : BitVec 4} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

/-- Concrete `MultiCoreWaveStep` reaching `KDone` from any `MultiCoreExecSpec`. -/
def MultiCoreExecSpec.waveRun
    (spec : MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio0 : BioSystem) (hInp : validInp inp)
    (hReady : CryptoBioReadyState mask imemPred bio0) :
    Σ' bioDone : BioSystem,
      MultiCoreWaveStep (feedInputs inp bio0) bioDone × PLift (spec.KDone bioDone) :=
  ⟨runTrace (feedInputs inp bio0) spec.waveEvs,
   ⟨spec.waveEvs, spec.wave_only_coreStep, bioSystemSteps_of_runTrace _ _⟩,
   ⟨spec.wave_reaches_done inp bio0 hInp hReady⟩⟩

theorem multiCore_step_preserves
    (spec : MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) (ev : BioEvent)
    (hInv : spec.KInv inp bio) (hEv : IsCryptoEnvBioEvent ev) :
    spec.KInv inp (stepSystem bio ev).1 :=
  cryptoEnv_step_dispatch hEv (spec.no_quantum inp bio hInv)
    (fun _ hv => spec.inv_viewEq inp bio _ hv hInv)
    (fun cid clk hen => spec.coreStep_preserves inp bio cid clk hInv hen)

/-- Construct a complete zero-Kraken-TCB `BioCryptoOpContract` from any `MultiCoreExecSpec`. -/
def mkMultiCoreBioContract
    (spec : MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut :=
  have hEvOk : ∀ ev ∈ spec.waveEvs, IsCryptoEnvBioEvent ev := fun ev h => by
    obtain ⟨_, _, rfl⟩ := spec.wave_only_coreStep ev h
    trivial
  { Inv := spec.KInv, Done := spec.KDone, init_ok := spec.init_ok,
    step_preserves := multiCore_step_preserves spec, imem_preserved := spec.imem_preserved,
    no_pre_done_traps := spec.no_pre_done_traps, done_exact_output := spec.done_exact_output,
    done_mono := fun inp bio ev hInv hDone hEv =>
      cryptoEnv_step_dispatch hEv (spec.no_quantum inp bio hInv)
        (fun _ hv => spec.done_viewEq bio _ hv hDone)
        (fun cid clk hen => spec.done_coreStep_mono inp bio cid clk hInv hDone hen),
    reaches_done := fun inp bio0 hInp hReady => by
      have hSteps := bioSystemSteps_of_runTrace (feedInputs inp bio0) spec.waveEvs
      have hInvDone := bioSystemSteps_preserves (multiCore_step_preserves spec inp)
        hSteps hEvOk (spec.init_ok inp bio0 hInp hReady)
      have hDone := spec.wave_reaches_done inp bio0 hInp hReady
      have hOut := spec.done_exact_output inp _ hInvDone hDone
      exact ⟨spec.waveEvs, _, hEvOk, hSteps, hDone, hOut.1, hOut.2.2⟩,
    timing_ct := fun inp₁ inp₂ bio0 hInp₁ hInp₂ hReady =>
      ⟨spec.waveEvs, spec.waveEvs, _, _, hEvOk, hEvOk,
        bioSystemSteps_of_runTrace _ _, bioSystemSteps_of_runTrace _ _,
        spec.wave_reaches_done inp₁ bio0 hInp₁ hReady,
        spec.wave_reaches_done inp₂ bio0 hInp₂ hReady,
        rfl, spec.wave_pc_ct inp₁ inp₂ bio0 hInp₁ hInp₂ hReady⟩ }

/-- `Safely` theorem for any multi-core BIO crypto spec (`MultiCoreExecSpec`). -/
theorem multiCore_safely
    (spec : MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hInp : validInp inp)
    (hReady : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => spec.KDone bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  bioCryptoOpContract_safely (mkMultiCoreBioContract spec) hInp hReady

/-- **Fair Termination (`LiveRank`) for Multi-Core Kahn BIO Specs (`multiCore_fair_terminates`):**
Given a `BioCryptoViewEq`-invariant rank non-increasing under enabled `.coreStep` whose zero
implies `KDone`, every weakly fair infinite trace reaches `KDone` with exact outputs. -/
theorem multiCore_fair_terminates
    (spec : MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hInp : validInp inp)
    (hReady : CryptoBioReadyState mask imemPred bio0) (rank : BioSystem → Nat)
    (hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → rank s₁ = rank s₂)
    (hRankCore : ∀ bio cid clk, spec.KInv inp bio → bio.coreEnabled.get cid = true →
      rank (stepSystem bio (.coreStep cid clk)).1 ≤ rank bio)
    (hRankZero : ∀ bio, spec.KInv inp bio → rank bio = 0 → spec.KDone bio)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent) (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < rank (tr i))
      (fun i => rank (tr (i + 1)) < rank (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => spec.KDone (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hInv : ∀ i, spec.KInv inp (tr i) := fun i => by
    induction i with
    | zero => exact h0 ▸ spec.init_ok inp bio0 hInp hReady
    | succ i ih => exact hStep i ▸ multiCore_step_preserves spec inp (tr i) (evs i) ih (hEv i)
  have hMono : ∀ i, rank (tr (i + 1)) ≤ rank (tr i) := fun i =>
    hStep i ▸ cryptoEnv_step_dispatch (P := fun s => rank s ≤ rank (tr i))
      (hEv i) (spec.no_quantum inp (tr i) (hInv i))
      (fun _ hv => Nat.le_of_eq (hRankView _ _ hv).symm)
      (fun cid clk hen => hRankCore (tr i) cid clk (hInv i) hen)
  exact (leadsTo_rank_zero_of_wf1 (fun i => rank (tr i)) hMono hFair).mono (fun _ => id)
    fun i hz =>
      let hd := hRankZero (tr i) (hInv i) hz
      let hout := spec.done_exact_output inp (tr i) (hInv i) hd
      ⟨hd, hout.1, hout.2.2⟩

end MultiCore

/-! ## 4. Single-Core BIO Contract Builder (`SingleCoreCryptoRun` → `mkSingleCoreBioContract`) -/

/-- Completion predicate for a 1-core BIO crypto program (`mask = 1#4`): Core 0 has halted. -/
def SingleCoreDone (bio : BioSystem) : Prop := (bio.cores.get 0).trapped = true

/-- Prefix invariant satisfied at step `clks.length ≤ steps` of a 1-core BIO crypto run. -/
def SingleCorePrefixOk {Inp : Type} (imemPred : Vec4 Imem → Prop)
    (feedInputs : Inp → BioSystem → BioSystem) (expectedOut : Inp → List (BitVec 32))
    (steps : Nat) (pcs : Fin (steps + 1) → BitVec 32)
    (inp : Inp) (bio0 : BioSystem) (clks : List (BitVec 30)) (hk : clks.length ≤ steps) : Prop :=
  let bioInit := feedInputs inp bio0
  let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs clks)
  imemPred sh'.imems ∧ c'.pc = pcs ⟨clks.length, Nat.lt_succ_of_le hk⟩ ∧
  (clks.length < steps →
    c'.trapped = false ∧ NoQuantumAccess 0 c' sh' ∧ NoGpioAccess 0 c' sh') ∧
  (clks.length = steps →
    c'.trapped = true ∧ (sh'.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧ (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1)

/-- **Single-Core BIO Crypto Execution Witness (`SingleCoreCryptoRun`):**
Packages a genuine `steps`-step Core-0 `BioIsa.stepCore` execution (`mask = 1#4`) over arbitrary
clock samples with fixed secret-independent `pcs`, lowering cleanly into `MultiCoreExecSpec`. -/
structure SingleCoreCryptoRun (Inp : Type) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (expectedOut : Inp → List (BitVec 32)) where
  steps : Nat
  pcs : Fin (steps + 1) → BitVec 32
  feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 1#4 imemPred bio0 →
    (feedInputs inp bio0).cores = bio0.cores ∧ (feedInputs inp bio0).coreEnabled = bio0.coreEnabled
  prefix_ok : ∀ inp bio0 (clks : List (BitVec 30)) (hk : clks.length ≤ steps),
    validInp inp → CryptoBioReadyState 1#4 imemPred bio0 →
    SingleCorePrefixOk imemPred feedInputs expectedOut steps pcs inp bio0 clks hk

section SingleCore

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

/-- Convert a prefix proof over infinite clock streams `Nat → BitVec 30` into
`SingleCoreCryptoRun`. -/
def SingleCoreCryptoRun.ofClockStream (steps : Nat) (pcs : Fin (steps + 1) → BitVec 32)
    (feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 1#4 imemPred bio0 →
      (feedInputs inp bio0).cores = bio0.cores ∧
      (feedInputs inp bio0).coreEnabled = bio0.coreEnabled)
    (stream_ok : ∀ inp bio0 (clkStream : Nat → BitVec 30) (k : Nat) (hk : k ≤ steps),
      validInp inp → CryptoBioReadyState 1#4 imemPred bio0 →
      SingleCorePrefixOk imemPred feedInputs expectedOut steps pcs inp bio0
        (List.ofFn fun i : Fin k => clkStream i.val) (by simpa using hk)) :
    SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut :=
  ⟨steps, pcs, feed_frame, fun inp bio0 clks hk hI hR => by
    have heq : (List.ofFn fun i : Fin clks.length => clks.getD i.val 0#30) = clks :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    simpa [SingleCorePrefixOk, heq] using
      stream_ok inp bio0 (fun i => clks.getD i 0#30) clks.length hk hI hR⟩

/-- Inductive invariant of `mkSingleCoreBioContract`. -/
def SingleCoreInv (run : SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) : Prop :=
  ∃ (bio0 : BioSystem) (clks : List (BitVec 30)),
    validInp inp ∧ CryptoBioReadyState 1#4 imemPred bio0 ∧ clks.length ≤ run.steps ∧
    let bioInit := feedInputs inp bio0
    let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs clks)
    BioCryptoViewEq bio { bioInit with cores := bioInit.cores.set 0 c', shared := sh' }

private theorem mask1_ne0 {c : CoreId} (hne : c ≠ 0) : (1#4).getLsbD c.val = false := by
  rcases c with ⟨_ | _ | _ | _ | _, _⟩ <;> simp_all

private theorem singleCore_enabled_is0 {bio0 bio bioInit : BioSystem} {c' : BioCoreState}
    {sh' : BioSharedState} {cid : CoreId}
    (hR : CryptoBioReadyState 1#4 imemPred bio0) (hEnInit : bioInit.coreEnabled = bio0.coreEnabled)
    (hV : BioCryptoViewEq bio { bioInit with cores := bioInit.cores.set 0 c', shared := sh' })
    (hen : bio.coreEnabled.get cid = true) : cid = 0 :=
  Classical.byContradiction fun hne => by
    have : bio.coreEnabled.get cid = false := by rw [hV.2.1, hEnInit, hR.1 cid, mask1_ne0 hne]
    grind

theorem singleCore_core0_step
    (run : SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 bio : BioSystem} {clks : List (BitVec 30)}
    (hI : validInp inp) (hR : CryptoBioReadyState 1#4 imemPred bio0)
    (hlt : clks.length < run.steps) (clk : BitVec 30)
    (hV :
      let bioInit := feedInputs inp bio0
      let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs clks)
      BioCryptoViewEq bio { bioInit with cores := bioInit.cores.set 0 c', shared := sh' }) :
    let bioInit := feedInputs inp bio0
    let (c'', sh'') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared
      (nonQuantumEnvs (clks ++ [clk]))
    BioCryptoViewEq (stepSystem bio (.coreStep 0 clk)).1
      { bioInit with cores := bioInit.cores.set 0 c'', shared := sh'' } := by
  have hPref := run.prefix_ok inp bio0 clks (Nat.le_of_lt hlt) hI hR
  dsimp only [SingleCorePrefixOk] at hV hPref ⊢
  rcases hRun : bioCoreSteps 0 ((feedInputs inp bio0).cores.get 0) (feedInputs inp bio0).shared
      (nonQuantumEnvs clks) with ⟨c', sh'⟩
  rw [hRun] at hV hPref
  have hV' := stepSystem_coreStep_viewEq 0 clk hV.symm
    (fun _ => by simpa [Vec4.get_set_same] using (hPref.2.2.1 hlt).2.2)
  have henRef : (feedInputs inp bio0).coreEnabled.get 0 = true :=
    (run.feed_frame inp bio0 hI hR).2.symm ▸ hR.1 0
  rw [show nonQuantumEnvs (clks ++ [clk]) = nonQuantumEnvs clks ++ [{ clkCount := clk }] by
      simp [nonQuantumEnvs], bioCoreSteps_append, hRun]
  dsimp only [bioCoreSteps]
  rcases hst : stepCore 0 c' sh' { clkCount := clk } with ⟨c2, sh2, _⟩
  simpa [stepSystem, henRef, Vec4.get_set_same, hst, vec4_set_set_same] using hV'.symm

/-- Lower any `SingleCoreCryptoRun` into a `MultiCoreExecSpec` (`mask = 1#4`). -/
def SingleCoreCryptoRun.toMultiCoreSpec
    (run : SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut) :
    MultiCoreExecSpec Inp 1#4 imemPred validInp feedInputs expectedOut :=
  let clks := List.replicate run.steps 0#30
  have hLen : clks.length = run.steps := List.length_replicate
  { KInv := SingleCoreInv run, KDone := SingleCoreDone,
    inv_viewEq := fun _ _ _ hv ⟨bio0, cs, hI, hR, hLe, hV⟩ =>
      ⟨bio0, cs, hI, hR, hLe, hv.symm.trans hV⟩,
    done_viewEq := fun _ _ hv hd => by simpa [SingleCoreDone, ← hv.1] using hd,
    no_quantum := fun inp bio ⟨bio0, cs, hI, hR, hLe, hV⟩ cid hen => by
      have hP := run.prefix_ok inp bio0 cs hLe hI hR
      rcases singleCore_enabled_is0 hR (run.feed_frame inp bio0 hI hR).2 hV hen with rfl
      rw [show bio.cores.get 0 = _ by rw [hV.1, Vec4.get_set_same],
        hV.symm.shared_eq_with_gpio, noQuantumAccess_withGpio]
      exact if hlt : cs.length < run.steps then (hP.2.2.1 hlt).2.1
        else noQuantumAccess_of_trapped _ _ _ (hP.2.2.2 (by omega)).1,
    init_ok := fun inp bio0 hI hR =>
      ⟨bio0, [], hI, hR, Nat.zero_le _, by
        simpa [nonQuantumEnvs, bioCoreSteps, vec4_set_get_same] using BioCryptoViewEq.refl _⟩,
    coreStep_preserves := fun inp bio cid clk ⟨bio0, cs, hI, hR, hLe, hV⟩ hen => by
      rcases singleCore_enabled_is0 hR (run.feed_frame inp bio0 hI hR).2 hV hen with rfl
      by_cases hlt : cs.length < run.steps
      · exact ⟨bio0, cs ++ [clk], hI, hR, by grind, singleCore_core0_step run hI hR hlt clk hV⟩
      · have hTrap : (bio.cores.get 0).trapped = true := by
          rw [hV.1, Vec4.get_set_same]
          exact ((run.prefix_ok inp bio0 cs hLe hI hR).2.2.2 (by omega)).1
        exact (stepSystem_coreStep_trapped_eq bio 0 clk hTrap).symm ▸ ⟨bio0, cs, hI, hR, hLe, hV⟩,
    imem_preserved := fun inp _ ⟨bio0, cs, hI, hR, hLe, hV⟩ =>
      hV.2.2.1 ▸ (run.prefix_ok inp bio0 cs hLe hI hR).1,
    no_pre_done_traps := fun inp _ ⟨bio0, _, hI, hR, _, hV⟩ hNotDone cid => by
      by_cases h0 : cid = 0
      · exact h0 ▸ Bool.eq_false_iff.mpr hNotDone
      · rw [hV.1, Vec4.get_set_of_ne _ (Ne.symm h0), (run.feed_frame inp bio0 hI hR).1]
        exact hR.2.2.1 cid (mask1_ne0 h0),
    done_coreStep_mono := fun inp bio cid clk ⟨bio0, _, hI, hR, _, hV⟩ hd hen => by
      rcases singleCore_enabled_is0 hR (run.feed_frame inp bio0 hI hR).2 hV hen with rfl
      simpa [stepSystem_coreStep_trapped_eq bio 0 clk hd] using hd,
    done_exact_output := fun inp _ ⟨bio0, cs, hI, hR, hLe, hV⟩ hd => by
      have hP := run.prefix_ok inp bio0 cs hLe hI hR
      by_cases hlt : cs.length < run.steps
      · simp [SingleCoreDone, hV.1, Vec4.get_set_same, (hP.2.2.1 hlt).1] at hd
      · exact hV.2.2.2.1 ▸ (hP.2.2.2 (by omega)).2,
    waveEvs := clks.map fun clk => .coreStep 0 clk,
    wave_only_coreStep := fun _ h =>
      let ⟨clk, _, hEq⟩ := List.mem_map.mp h
      ⟨0, clk, hEq.symm⟩,
    wave_reaches_done := fun inp bio0 hI hR => by
      rw [← bioSystemSteps_eq_runTrace
        (bioSystemSteps_coreRun_lift _ 0 clks ((run.feed_frame inp bio0 hI hR).2.symm ▸ hR.1 0))]
      simpa [SingleCoreDone, Vec4.get_set_same] using
        ((run.prefix_ok inp bio0 clks (Nat.le_of_eq hLen) hI hR).2.2.2 hLen).1,
    wave_pc_ct := fun inp₁ inp₂ bio0 hI1 hI2 hR cid => by
      have hEn : ∀ inp, validInp inp → (feedInputs inp bio0).coreEnabled.get 0 = true :=
        fun inp hvi => (run.feed_frame inp bio0 hvi hR).2.symm ▸ hR.1 0
      by_cases h0 : cid = 0
      · subst h0
        have hPcs : ∀ inp, validInp inp →
            corePcTrace 0 (feedInputs inp bio0) (clks.map fun clk => .coreStep 0 clk) =
              List.ofFn (fun i : Fin (clks.length + 1) => run.pcs ⟨i.val, by omega⟩) :=
          fun inp hvi => corePcTrace_coreRun_self _ 0 clks (hEn inp hvi) _ fun k hk => by
            have htk : (clks.take k).length = k := by simp [Nat.min_eq_left hk]
            simpa [htk] using (run.prefix_ok inp bio0 (clks.take k) (by omega) hvi hR).2.1
        rw [hPcs inp₁ hI1, hPcs inp₂ hI2]
      · rw [corePcTrace_coreRun_other _ _ _ h0 clks (hEn inp₁ hI1),
          corePcTrace_coreRun_other _ _ _ h0 clks (hEn inp₂ hI2),
          (run.feed_frame inp₁ bio0 hI1 hR).1, (run.feed_frame inp₂ bio0 hI2 hR).1] }

/-- Construct a complete zero-Kraken-TCB `BioCryptoOpContract` (`mask = 1#4`) from any
`SingleCoreCryptoRun`. -/
def mkSingleCoreBioContract
    (run : SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp 1#4 imemPred validInp feedInputs expectedOut :=
  mkMultiCoreBioContract run.toMultiCoreSpec

/-- `Safely` theorem for any 1-core BIO crypto run (`SingleCoreCryptoRun`). -/
theorem singleCore_safely
    (run : SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hInp : validInp inp)
    (hReady : CryptoBioReadyState 1#4 imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => SingleCoreDone bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  multiCore_safely run.toMultiCoreSpec hInp hReady

/-- Remaining Core-0 steps along an infinite `BioEvent` trace `evs`. -/
def singleCoreRem (steps : Nat) (evs : Nat → BioEvent) : Nat → Nat
  | 0 => steps
  | i + 1 =>
    match evs i with
    | .coreStep cid _ =>
      if cid = 0 then singleCoreRem steps evs i - 1 else singleCoreRem steps evs i
    | _ => singleCoreRem steps evs i

private def singleCoreClks (steps : Nat) (evs : Nat → BioEvent) : Nat → List (BitVec 30)
  | 0 => []
  | i + 1 =>
    let acc := singleCoreClks steps evs i
    match evs i with
    | .coreStep cid clk => if cid = 0 ∧ acc.length < steps then acc ++ [clk] else acc
    | _ => acc

/-- **Fair Termination (`LiveRank`) for 1-Core BIO Crypto Runs (`singleCore_fair_terminates`):**
Under weak fairness on Core 0 being scheduled whenever not yet halted, every infinite
`IsCryptoEnvBioEvent` trace reaches `SingleCoreDone` with exact `FIFO2`/`FIFO3` outputs. -/
theorem singleCore_fair_terminates
    (run : SingleCoreCryptoRun Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hInp : validInp inp)
    (hReady : CryptoBioReadyState 1#4 imemPred bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => ¬ SingleCoreDone (tr i))
      (fun i => ∃ clk, evs i = .coreStep 0 clk)) :
    LeadsTo (fun _ => True)
      (fun i => SingleCoreDone (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let cs := singleCoreClks run.steps evs
  let rem := singleCoreRem run.steps evs
  have hSum : ∀ i, (cs i).length + rem i = run.steps := fun i => by
    induction i with
    | zero => simp [cs, rem, singleCoreClks, singleCoreRem]
    | succ i ih => cases evs i <;> grind [singleCoreClks, singleCoreRem]
  have hMono : ∀ i, rem (i + 1) ≤ rem i := fun i => by cases evs i <;> grind [singleCoreRem]
  have hTrack : ∀ i,
      let bioInit := feedInputs inp bio0
      let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs (cs i))
      BioCryptoViewEq (tr i) { bioInit with cores := bioInit.cores.set 0 c', shared := sh' } := by
    intro i
    induction i with
    | zero =>
      simpa [cs, singleCoreClks, nonQuantumEnvs, bioCoreSteps, vec4_set_get_same, h0]
        using BioCryptoViewEq.refl _
    | succ i ih =>
      have hLe : (cs i).length ≤ run.steps :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (hSum i))
      rw [hStep i]
      cases hEvI : evs i with
      | pinChange p =>
        simpa [cs, singleCoreClks, hEvI] using (stepSystem_pinChange_viewEq _ p).symm.trans ih
      | quantumTick m qclks =>
        have hNoQ := run.toMultiCoreSpec.no_quantum inp (tr i) ⟨bio0, _, hInp, hReady, hLe, ih⟩
        simpa [cs, singleCoreClks, hEvI] using
          (stepSystem_quantumTick_viewEq _ m qclks hNoQ).symm.trans ih
      | coreStep cid clk =>
        by_cases hc0 : cid = 0
        · subst hc0
          by_cases hlt : (cs i).length < run.steps
          · simpa [cs, singleCoreClks, hEvI, hlt] using
              singleCore_core0_step run hInp hReady hlt clk ih
          · have hTrap : ((tr i).cores.get 0).trapped = true := by
              rw [ih.1, Vec4.get_set_same]
              exact ((run.prefix_ok inp bio0 _ hLe hInp hReady).2.2.2 (by omega)).1
            simpa [cs, singleCoreClks, hEvI, hlt, stepSystem_coreStep_trapped_eq _ 0 clk hTrap]
              using ih
        · have hdis : (tr i).coreEnabled.get cid = false := by
            rw [ih.2.1, (run.feed_frame inp bio0 hInp hReady).2, hReady.1 cid, mask1_ne0 hc0]
          simpa [cs, singleCoreClks, hEvI, hc0, stepSystem_coreStep_disabled_eq _ cid clk hdis]
            using ih
      | dmaReqSet _ | host _ => exact (hEvI ▸ hEv i).elim
  have hFairRank : WeakFairOn (fun i => 0 < rem i) (fun i => rem (i + 1) < rem i) :=
    fun ⟨n, hn⟩ m => by
      obtain ⟨j, hj, clk, hEvJ⟩ := hFair ⟨n, fun j hj hD => by
        have := hn j hj
        have := hSum j
        have hP := run.prefix_ok inp bio0 (cs j) (by omega) hInp hReady
        simp [SingleCoreDone, (hTrack j).1, Vec4.get_set_same, (hP.2.2.1 (by omega)).1] at hD⟩
        (max m n)
      have := hn j (by omega)
      refine ⟨j, by omega, ?_⟩
      simp only [rem, singleCoreRem, hEvJ, ↓reduceIte] at this ⊢
      omega
  refine (leadsTo_rank_zero_of_wf1 rem hMono hFairRank).mono (fun _ => id) fun i hz => ?_
  have hEqN : (cs i).length = run.steps := by
    have := hSum i
    omega
  have hTr := hTrack i
  have hOut := (run.prefix_ok inp bio0 _ (Nat.le_of_eq hEqN) hInp hReady).2.2.2 hEqN
  exact ⟨by simp [SingleCoreDone, hTr.1, Vec4.get_set_same, hOut.1],
    hTr.2.2.2.1 ▸ hOut.2.1, hTr.2.2.2.1 ▸ hOut.2.2.2⟩

end SingleCore

/-! ## 5. Private-RAM Isolation, Kahn Diamond & Product Interleaving Safety -/

/-- **Hardware Private-IMEM Isolation (`stepCore_other_imem_irrel`):**
Core `cid`'s `stepCore` is unconditionally independent of any other core `other ≠ cid`'s private
4 KiB RAM (`shared.imems.get other`). -/
theorem stepCore_other_imem_irrel (cid other : CoreId) (hne : other ≠ cid)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv) (im : Imem) :
    let r := stepCore cid c sh env
    stepCore cid c { sh with imems := sh.imems.set other im } env =
      (r.1, { r.2.1 with imems := r.2.1.imems.set other im }, r.2.2) :=
  stepCore_map_shared cid (fun s => { s with imems := s.imems.set other im })
    (fun s a => by
      cases hr : routeAddr s.filter a <;> simp [bioReadWord32, hr, Vec4.get_set_of_ne _ hne])
    (fun s a _ _ => by
      cases hr : routeAddr s.filter a <;>
        simp [bioWriteMasked, hr, Vec4.get_set_of_ne _ hne, vec4_set_comm _ hne])
    (fun _ _ => ⟨rfl, rfl, rfl⟩) c sh env
    (fun wb _ _ => by cases wb.rd <;> rfl)
    (fun d _ _ _ => ⟨by cases d.raddr1 <;> rfl, by cases d.raddr2 <;> rfl,
      fun rd _ _ _ => by cases rd <;> rfl⟩)

/-- Core `cid`'s `stepCore` never modifies any other core `other ≠ cid`'s private `Imem`. -/
theorem stepCore_preserves_other_imem (cid other : CoreId) (hne : other ≠ cid)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv) :
    (stepCore cid c sh env).2.1.imems.get other = sh.imems.get other := by
  have h := stepCore_other_imem_irrel cid other hne c sh env (sh.imems.get other)
  cases sh
  simpa [vec4_set_get_same, Vec4.get_set_same] using congrArg (fun x => x.2.1.imems.get other) h

/-- Shared communication/memory state equality (everything except `gpio` and `imems`). -/
def SharedCommStateEq (sh₁ sh₂ : BioSharedState) : Prop :=
  sh₁.fifos = sh₂.fifos ∧ sh₁.eventBits = sh₂.eventBits ∧ sh₁.fifoEvents = sh₂.fifoEvents ∧
  sh₁.extMem = sh₂.extMem ∧ sh₁.filter = sh₂.filter ∧ sh₁.irqCfg = sh₂.irqCfg

/-- Core `cid`'s step from `sh` to `sh'` is strictly local (only `imems.get cid` may change). -/
def LocalStepFrame (cid : CoreId) (sh sh' : BioSharedState) : Prop :=
  SharedCommStateEq sh sh' ∧ sh'.gpio = sh.gpio ∧
  ∀ c' : CoreId, c' ≠ cid → sh'.imems.get c' = sh.imems.get c'

/-- **Exact Kahn Diamond Theorem on Real `BioSystem` (`kahn_local_steps_commute`):**
Any two local steps on distinct cores `c₁ ≠ c₂` commute to **propositionally identical**
`BioSystem` states. -/
theorem kahn_local_steps_commute (sys : BioSystem) {c₁ c₂ : CoreId} (hne : c₁ ≠ c₂)
    (clk₁ clk₂ : BitVec 30)
    (h1 : LocalStepFrame c₁ sys.shared
      (stepCore c₁ (sys.cores.get c₁) sys.shared { quantum := false, clkCount := clk₁ }).2.1)
    (h2 : LocalStepFrame c₂ sys.shared
      (stepCore c₂ (sys.cores.get c₂) sys.shared { quantum := false, clkCount := clk₂ }).2.1) :
    (stepSystem (stepSystem sys (.coreStep c₁ clk₁)).1 (.coreStep c₂ clk₂)).1 =
      (stepSystem (stepSystem sys (.coreStep c₂ clk₂)).1 (.coreStep c₁ clk₁)).1 := by
  have hLocEq : ∀ {cid : CoreId} {sh sh' : BioSharedState}, LocalStepFrame cid sh sh' →
      sh' = { sh with imems := sh.imems.set cid (sh'.imems.get cid) } := fun {cid sh sh'} h => by
    have : sh'.imems = sh.imems.set cid (sh'.imems.get cid) :=
      vec4_ext fun j => by
        by_cases hj : j = cid <;> grind [Vec4.get_set_same, Vec4.get_set_of_ne, LocalStepFrame]
    cases sh
    cases sh'
    grind [LocalStepFrame, SharedCommStateEq]
  unfold stepSystem
  cases hen1 : sys.coreEnabled.get c₁ <;> cases hen2 : sys.coreEnabled.get c₂ <;>
    simp only [hen1, hen2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hs1 : stepCore c₁ (sys.cores.get c₁) sys.shared { clkCount := clk₁ } with ⟨r1c, sh1, _⟩
  rcases hs2 : stepCore c₂ (sys.cores.get c₂) sys.shared { clkCount := clk₂ } with ⟨r2c, sh2, _⟩
  have hEq1 := hLocEq (hs1 ▸ h1)
  have hEq2 := hLocEq (hs2 ▸ h2)
  have h21 := stepCore_other_imem_irrel c₂ c₁ hne (sys.cores.get c₂) sys.shared
    { clkCount := clk₂ } (sh1.imems.get c₁)
  have h12 := stepCore_other_imem_irrel c₁ c₂ hne.symm (sys.cores.get c₁) sys.shared
    { clkCount := clk₁ } (sh2.imems.get c₂)
  simp only [hs1, hs2] at hEq1 hEq2 h21 h12
  rw [Vec4.get_set_of_ne _ hne, Vec4.get_set_of_ne _ hne.symm, hEq1, hEq2, h21, h12]
  dsimp only
  rw [vec4_set_comm sys.cores hne, hEq1, hEq2]
  simp only [Vec4.get_set_same, vec4_set_comm sys.shared.imems hne.symm]

/-- **Multi-Core Kahn Product Invariant (`KahnProductInv`):**
Combines fixed core enable mask `en`, shared communication invariant `CommInv`, and per-core
local invariants `CoreInv cid (cores.get cid) (imems.get cid) shared`. -/
def KahnProductInv (en : Vec4 Bool) (CommInv : BioSharedState → Prop)
    (CoreInv : CoreId → BioCoreState → Imem → BioSharedState → Prop) (sys : BioSystem) : Prop :=
  sys.coreEnabled = en ∧ CommInv sys.shared ∧
  ∀ cid : CoreId, CoreInv cid (sys.cores.get cid) (sys.shared.imems.get cid) sys.shared

section KahnProduct

variable (en : Vec4 Bool) (CommInv : BioSharedState → Prop)
  (CoreInv : CoreId → BioCoreState → Imem → BioSharedState → Prop)
  (hCommEq : ∀ sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → CommInv sh₁ → CommInv sh₂)
  (hCoreEq : ∀ cid c im sh₁ sh₂, SharedCommStateEq sh₁ sh₂ →
    CoreInv cid c im sh₁ → CoreInv cid c im sh₂)
  (hNoQ : ∀ sys, KahnProductInv en CommInv CoreInv sys →
    ∀ cid : CoreId, sys.coreEnabled.get cid = true →
      NoQuantumAccess cid (sys.cores.get cid) sys.shared)
  (hCoreStep : ∀ (sys : BioSystem) (cid : CoreId) (clk : BitVec 30),
    KahnProductInv en CommInv CoreInv sys → sys.coreEnabled.get cid = true →
    let r := stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk }
    (LocalStepFrame cid sys.shared r.2.1 ∧ CoreInv cid r.1 (r.2.1.imems.get cid) r.2.1) ∨
    (CommInv r.2.1 ∧ CoreInv cid r.1 (r.2.1.imems.get cid) r.2.1 ∧
      ∀ other : CoreId, other ≠ cid →
        CoreInv other (sys.cores.get other) (sys.shared.imems.get other) r.2.1))

include hCommEq hCoreEq hNoQ hCoreStep

/-- **Kahn Product Step Preservation (`kahn_product_step_preserves`):**
Every `IsCryptoEnvBioEvent` preserves `KahnProductInv`. -/
theorem kahn_product_step_preserves {sys : BioSystem} {ev : BioEvent}
    (hInv : KahnProductInv en CommInv CoreInv sys) (hEv : IsCryptoEnvBioEvent ev) :
    KahnProductInv en CommInv CoreInv (stepSystem sys ev).1 :=
  cryptoEnv_step_dispatch hEv (hNoQ sys hInv)
    (fun s' hv =>
      have hsc : SharedCommStateEq sys.shared s'.shared := by
        grind [BioCryptoViewEq, SharedCommStateEq]
      ⟨hv.2.1 ▸ hInv.1, hCommEq _ _ hsc hInv.2.1,
        fun cid => hv.1 ▸ hv.2.2.1 ▸ hCoreEq cid _ _ _ _ hsc (hInv.2.2 cid)⟩)
    (fun cid clk hen => by
      have hRes := hCoreStep sys cid clk hInv hen
      simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hst : stepCore cid (sys.cores.get cid) sys.shared { clkCount := clk } with ⟨c', sh', _⟩
      rw [hst] at hRes
      rcases hRes with ⟨hLoc, hSelf⟩ | ⟨hC', hSelf, hOther⟩
      · refine ⟨hInv.1, hCommEq _ _ hLoc.1 hInv.2.1, fun other => ?_⟩
        by_cases ho : other = cid
        · simpa [ho, Vec4.get_set_same] using hSelf
        · rw [Vec4.get_set_of_ne _ (Ne.symm ho), hLoc.2.2 other ho]
          exact hCoreEq other _ _ _ _ hLoc.1 (hInv.2.2 other)
      · refine ⟨hInv.1, hC', fun other => ?_⟩
        by_cases ho : other = cid
        · simpa [ho, Vec4.get_set_same] using hSelf
        · have hIm := hst ▸ stepCore_preserves_other_imem cid other ho (sys.cores.get cid)
            sys.shared { clkCount := clk }
          rw [Vec4.get_set_of_ne _ (Ne.symm ho), hIm]
          exact hOther other ho)

/-- **Kahn Arbitrary-Interleaving Safety (`kahn_product_interleaving_safe`):**
ANY finite `BioSystemSteps` trace of arbitrarily interleaved `IsCryptoEnvBioEvent`s preserves
`KahnProductInv`. -/
theorem kahn_product_interleaving_safe {evs : List BioEvent} {s0 s1 : BioSystem}
    (hSteps : BioSystemSteps evs s0 s1)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (h0 : KahnProductInv en CommInv CoreInv s0) :
    KahnProductInv en CommInv CoreInv s1 :=
  bioSystemSteps_preserves
    (fun _ _ => kahn_product_step_preserves en CommInv CoreInv hCommEq hCoreEq hNoQ hCoreStep)
    hSteps hEvs h0

/-- **`Safely` Corollary for Kahn Product Invariants (`kahn_product_safely`).** -/
theorem kahn_product_safely {s0 : BioSystem} (h0 : KahnProductInv en CommInv CoreInv s0) :
    Safely cryptoEnvStepTrans (KahnProductInv en CommInv CoreInv) s0 :=
  ⟨_, h0, fun _ hy =>
    .inr ⟨_, fun _ => kahn_product_step_preserves en CommInv CoreInv hCommEq hCoreEq hNoQ
      hCoreStep hy, fun _ => id⟩⟩

end KahnProduct

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
