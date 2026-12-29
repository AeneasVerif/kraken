/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridgeScratch
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import Kraken.RISCV.CTByteSem
public import Kraken.SeparationMem
public import LeanQbe.T.Logic.LimbGrind
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Sequential BIO Core Execution & Kraken `ByteSem`/`CTByteSem` Lift (`KrakenKit.SeqCore`)

Shared sequential verification layer for Baochip-1x BIO crypto cores (reusable across 1-, 2-,
3-, and 4-core topologies) with zero duplicated RV32IMC semantics:

1. **Unified `BioIoOp` + `CoreIoExec`:** pure `BioIsa` execution judgment (zero Kraken types in
   its definition) tracking `bioCoreSteps`, exact PC trace `pcs`, per-step safety
   (`trapped = false`, `NoQuantumAccess`, `NoGpioAccess`), and shared-state framing.
2. **One-Shot Kraken `ByteSem` & `CTByteSem` (`CtProfile.bao1x`) Lifters:** lifts any
   `Eventually (byteStep1 Config.rv32imc ...)` or `Eventually (byteStepCT ... prof ...)` /
   `ByteIsConstantTimeAt ... CtProfile.bao1x ...` compute span (with `x0..x15` + `x26`/`x27`
   scratch GPRs on private 4 KiB local SRAM) directly into `CoreIoExec` emitting zero IO ops,
   transferring `CTByteSem` leakage traces directly into exact `pcs` equality, and connecting
   private-SRAM `O(1)` lookup timing irrelevance to `ImemRam.qImemRam_obs_irrelevant`.
3. **Composable 1-Step BIO IO Rules:** `fifoPush`, `fifoPop`, `evSet`, `evClr`, `evWait`
   (both ready and blocked), `clkRead`, `setEvMask`, `halt` (trap), and `park` (`c.j +0`).
4. **Word-Array SRAM Framing & `LimbGrind` Bridge:** `readBioWords`/`readImemWords` ↔
   `Kraken.Mem 32` (`(words32ToBytes ws).At baseAddr`), non-aliasing disjointness,
   `bioOffDmemPreserved`, and `evalWords32` / RV32I carry & borrow specs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Unified `BioIoOp` & `CoreIoExec` (Zero Kraken Types in Definition) -/

/-- Single BIO IO/synchronization/clock/halt boundary event emitted by one `stepCore` step. -/
inductive BioIoOp where
  | fifoPush (fid : FifoId) (val : BitVec 32)
  | fifoPop (fid : FifoId) (val : BitVec 32)
  | evSet (mask24 : BitVec 24)
  | evClr (mask24 : BitVec 24)
  | evWait (mask32 : BitVec 32) (seen : BitVec 32)
  | clkRead (val : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Pure shared-state effect of a single `BioIoOp`. -/
noncomputable def applyBioIoOp (sh : BioSharedState) : BioIoOp → BioSharedState
  | .fifoPush fid val =>
    { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
  | .fifoPop fid _ =>
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  | .evSet mask24 =>
    { sh with eventBits := sh.eventBits ||| mask24 }
  | .evClr mask24 =>
    { sh with eventBits := sh.eventBits &&& ~~~mask24 }
  | .evWait _ _ | .clkRead _ | .halt => sh

/-- Pure shared-state effect of a sequence of `BioIoOp`s. -/
noncomputable def applyBioIoOps (sh : BioSharedState) (ops : List BioIoOp) : BioSharedState :=
  ops.foldl applyBioIoOp sh

theorem applyBioIoOps_nil (sh : BioSharedState) : applyBioIoOps sh [] = sh := rfl

theorem applyBioIoOps_cons (sh : BioSharedState) (op : BioIoOp) (ops : List BioIoOp) :
    applyBioIoOps sh (op :: ops) = applyBioIoOps (applyBioIoOp sh op) ops := rfl

theorem applyBioIoOps_append (sh : BioSharedState) (ops₁ ops₂ : List BioIoOp) :
    applyBioIoOps sh (ops₁ ++ ops₂) = applyBioIoOps (applyBioIoOps sh ops₁) ops₂ :=
  List.foldl_append

theorem sharedCommStateEq_refl (sh : BioSharedState) : SharedCommStateEq sh sh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sharedCommStateEq_trans {s₁ s₂ s₃ : BioSharedState}
    (h₁ : SharedCommStateEq s₁ s₂) (h₂ : SharedCommStateEq s₂ s₃) :
    SharedCommStateEq s₁ s₃ := by
  grind [SharedCommStateEq]

theorem sharedCommStateEq_applyBioIoOp {s₁ s₂ : BioSharedState} (op : BioIoOp)
    (h : SharedCommStateEq s₁ s₂) :
    SharedCommStateEq (applyBioIoOp s₁ op) (applyBioIoOp s₂ op) := by
  cases op <;> grind [SharedCommStateEq, applyBioIoOp]

theorem sharedCommStateEq_applyBioIoOps {s₁ s₂ : BioSharedState} (ops : List BioIoOp)
    (h : SharedCommStateEq s₁ s₂) :
    SharedCommStateEq (applyBioIoOps s₁ ops) (applyBioIoOps s₂ ops) := by
  induction ops generalizing s₁ s₂ with
  | nil => exact h
  | cons op rest ih => exact ih (sharedCommStateEq_applyBioIoOp op h)

/-- Core `cid` at `(c, sh)` is insensitive to external `shared.gpio` state. -/
def BioCoreGpioIrrel (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∀ (env : BioCoreEnv) (g : GpioState),
    let r := stepCore cid c sh env
    stepCore cid c { sh with gpio := g } env = (r.1, { r.2.1 with gpio := g }, r.2.2)

theorem bioCoreGpioIrrel_of_noGpioAccess {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} (h : NoGpioAccess cid c sh) :
    BioCoreGpioIrrel cid c sh :=
  fun env g => stepCore_gpio_irrel cid c sh env g h

theorem stepSystem_coreStep_viewEq_of_gpioIrrel {s₁ s₂ : BioSystem} (cid : CoreId)
    (clk : BitVec 30) (hv : BioCryptoViewEq s₁ s₂)
    (hno : s₁.coreEnabled.get cid = true → BioCoreGpioIrrel cid (s₁.cores.get cid) s₁.shared) :
    BioCryptoViewEq (stepSystem s₁ (.coreStep cid clk)).1
      (stepSystem s₂ (.coreStep cid clk)).1 := by
  cases hen : s₁.coreEnabled.get cid with
  | false => simpa [stepSystem, hen, hv.2.1 ▸ hen] using hv
  | true =>
    simp only [stepSystem, hen, hv.2.1 ▸ hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← hv.1, hv.shared_eq_with_gpio,
      hno hen { quantum := false, clkCount := clk } s₂.shared.gpio]
    exact ⟨rfl, hv.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Unified Sequential BIO Core Execution Judgment (`CoreIoExec`):**
Certifies that core `cid`, starting from `(c₀, sh₀)` under non-quantum clock samples `clks`,
executes deterministically via `BioIsa.stepCore` to `(c₁, sh₁)`, emitting IO events `ops` and
visiting pre-step PCs `pcs` (`pcs.length = clks.length`), while keeping `trapped = false`,
`NoQuantumAccess`, and `BioCoreGpioIrrel` at every pre-step state and framing `gpio` and all other
cores' private `imems`. Contains **zero Kraken types** in its definition. -/
structure CoreIoExec (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) : Prop where
  run_eq : bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks) = (c₁, sh₁)
  pcs_len : pcs.length = clks.length
  pcs_at : ∀ (k : Nat) (hk : k < clks.length),
    (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc =
      pcs[k]'(by omega)
  prefix_safe : ∀ k, k < clks.length →
    let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
    ck.trapped = false ∧ NoQuantumAccess cid ck shk ∧ BioCoreGpioIrrel cid ck shk
  comm_eq : SharedCommStateEq sh₁ (applyBioIoOps sh₀ ops)
  gpio_eq : sh₁.gpio = sh₀.gpio
  other_imem_eq : ∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh₀.imems.get other

theorem CoreIoExec.refl (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) :
    CoreIoExec cid c sh [] c sh [] [] :=
  ⟨rfl, rfl, (fun _ hk => nomatch hk), (fun _ hk => nomatch hk),
   sharedCommStateEq_refl sh, rfl, (fun _ _ => rfl)⟩

theorem CoreIoExec.trans {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {clks₁ clks₂ : List (BitVec 30)}
    {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : CoreIoExec cid c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁)
    (h₂ : CoreIoExec cid c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂) :
    CoreIoExec cid c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun a b => by
    simp [nonQuantumEnvs]
  have hLen : (pcs₁ ++ pcs₂).length = (clks₁ ++ clks₂).length := by
    simp [h₁.pcs_len, h₂.pcs_len]
  refine ⟨?_, hLen, ?_, ?_, ?_, h₂.gpio_eq.trans h₁.gpio_eq,
    fun o ho => (h₂.other_imem_eq o ho).trans (h₁.other_imem_eq o ho)⟩
  · rw [hEnvApp, bioCoreSteps_append, h₁.run_eq]
    exact h₂.run_eq
  · intro k hk
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
        List.getElem_append_left (h₁.pcs_len.symm ▸ hlt)]
      exact h₁.pcs_at k hlt
    · have hge : clks₁.length ≤ k := Nat.le_of_not_lt hlt
      have hk2 : k - clks₁.length < clks₂.length := by
        simp only [List.length_append] at hk
        omega
      rw [List.take_append, List.take_of_length_le hge, hEnvApp, bioCoreSteps_append, h₁.run_eq,
        List.getElem_append_right (by rw [h₁.pcs_len]; omega)]
      simpa [h₁.pcs_len] using h₂.pcs_at (k - clks₁.length) hk2
  · intro k hk
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h₁.prefix_safe k hlt
    · have hge : clks₁.length ≤ k := Nat.le_of_not_lt hlt
      have hk2 : k - clks₁.length < clks₂.length := by
        simp only [List.length_append] at hk
        omega
      rw [List.take_append, List.take_of_length_le hge, hEnvApp, bioCoreSteps_append, h₁.run_eq]
      exact h₂.prefix_safe (k - clks₁.length) hk2
  · rw [applyBioIoOps_append]
    exact sharedCommStateEq_trans h₂.comm_eq (sharedCommStateEq_applyBioIoOps ops₂ h₁.comm_eq)

/-- A zero-IO `CoreIoExec` satisfies `LocalStepFrame` directly. -/
theorem CoreIoExec.localStepFrame {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)} {pcs : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] pcs) :
    LocalStepFrame cid sh₀ sh₁ :=
  ⟨⟨h.comm_eq.1.symm, h.comm_eq.2.1.symm, h.comm_eq.2.2.1.symm, h.comm_eq.2.2.2.1.symm,
    h.comm_eq.2.2.2.2.1.symm, h.comm_eq.2.2.2.2.2.symm⟩,
   h.gpio_eq, h.other_imem_eq⟩

/-- Single-step constructor for `CoreIoExec`. -/
theorem CoreIoExec.single {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clk : BitVec 30} {ops : List BioIoOp}
    (hstep : (stepCore cid c₀ sh₀ { quantum := false, clkCount := clk }).1 = c₁ ∧
      (stepCore cid c₀ sh₀ { quantum := false, clkCount := clk }).2.1 = sh₁)
    (hnt : c₀.trapped = false)
    (hnoq : NoQuantumAccess cid c₀ sh₀)
    (hnog : BioCoreGpioIrrel cid c₀ sh₀)
    (hcomm : SharedCommStateEq sh₁ (applyBioIoOps sh₀ ops))
    (hgpio : sh₁.gpio = sh₀.gpio)
    (hoth : ∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh₀.imems.get other) :
    CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc] := by
  refine ⟨?_, rfl, ?_, ?_, hcomm, hgpio, hoth⟩
  · simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps]
    rcases hst : stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', _⟩
    rw [hst] at hstep
    exact Prod.ext hstep.1 hstep.2
  · intro k _hk
    have hk0 : k = 0 := by simp at _hk; omega
    subst hk0
    rfl
  · intro k _hk
    have hk0 : k = 0 := by simp at _hk; omega
    subst hk0
    exact ⟨hnt, hnoq, hnog⟩

/-! ## 2. Lifting Pure `Kraken.RISCV.ByteSem` & `CTByteSem` (`CtProfile.bao1x`) Spans -/

/-- Every byte present in `dmem` lies in core-private 4 KiB local SRAM `[0, 0x1000)`. -/
def BioLocalSramDom (dmem : Mem 32) : Prop :=
  ∀ a : BitVec 32, a ∈ dmem → a.toNat < 0x1000

theorem bioLocalSramDom_implies_noAliasDom {cfg : FilterConfig} {dmem : Mem 32}
    (h : BioLocalSramDom dmem) : BioNoAliasDom cfg dmem :=
  fun a ha => Or.inl (h a ha)

/-- Extract the sequence of fetched instruction PCs from a `Kraken.RISCV.CT.LeakTrace 32`. -/
noncomputable def fetchPcsOfLeak : LeakTrace 32 → List (BitVec 32)
  | [] => []
  | .fetch pc _ :: rest => pc :: fetchPcsOfLeak rest
  | _ :: rest => fetchPcsOfLeak rest

theorem fetchPcsOfLeak_append (a b : LeakTrace 32) :
    fetchPcsOfLeak (a ++ b) = fetchPcsOfLeak a ++ fetchPcsOfLeak b := by
  induction a with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [fetchPcsOfLeak, ih]

private theorem fetchPcsOfLeak_nil_of_no_fetch {ts : LeakTrace 32}
    (h : ∀ e ∈ ts, e.isFetch = false) : fetchPcsOfLeak ts = [] := by
  induction ts with
  | nil => rfl
  | cons e rest ih =>
    have he := h e (List.mem_cons_self ..)
    have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases e <;> simp_all [LeakEvent.isFetch, fetchPcsOfLeak]

theorem fetchPcsOfLeak_byteStepDelta_inImage {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec 32} {ms ms' : MachineState 32}
    (hin : pcInImage baseAddr img.size ms.pc)
    (hr : byteStepRel Config.rv32imc img baseAddr ms ms') :
    fetchPcsOfLeak (byteStepDelta Config.rv32imc prof img baseAddr ms) =
      [ms.pc.toBitVec.setWidth 32] := by
  obtain ⟨sz, tail, _, hΔ, hnf⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin hr
  rw [hΔ, fetchPcsOfLeak, fetchPcsOfLeak_nil_of_no_fetch hnf]

private theorem and_not_one_eq_self_of_even {a : BitVec 32} (h : a.getLsbD 0 = false) :
    a &&& ~~~1#32 = a := by
  wnf_omega

private theorem int64_setWidth32_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  wnf_omega

private theorem int64_toUInt64_toNat_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toUInt64.toNat = a.toNat := by
  wnf_omega

private theorem isRv32eScratchReg_not_gpio {r : Reg} (h : isRv32eScratchReg r = true) :
    r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := by
  cases r <;> first
    | exact absurd h (by decide)
    | exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem bioCoreGpioIrrel_of_clean {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hs1 : (opSrcRegs d.instr.op).1 ≠ some .x21)
    (hs2 : (opSrcRegs d.instr.op).2 ≠ some .x21)
    (hrd : match opArchRd d.instr.op with
      | some rd => rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25
      | none => True) :
    BioCoreGpioIrrel cid c sh := by
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  have hFetchH : bioFetchHalf cid sh' (c.pc &&& ~~~1#32) = bioFetchHalf cid sh (c.pc &&& ~~~1#32) :=
    rfl
  have hFetchW : bioFetchWord32 cid sh' (c.pc &&& ~~~1#32) =
      bioFetchWord32 cid sh (c.pc &&& ~~~1#32) := rfl
  have hdec' : bioDecode (bioFetchHalf cid sh' (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh' (c.pc &&& ~~~1#32)) = some d := by
    rw [hFetchH, hFetchW, hdec]
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid c sh' env hnt hnp hdec' hwf]
  have hRdReg : ∀ r : Reg, r ≠ .x21 → readBioReg cid c sh' env r = readBioReg cid c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs cid c sh' env d.instr.op = archEvalRegs cid c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2
      have hr2 : r2 ≠ .x21 := fun h => hs2 (by rw [h2, h])
      simp only [h1, h2, hRdReg r2 hr2]
    · rename_i r1
      have hr1 : r1 ≠ .x21 := fun h => hs1 (by rw [h1, h])
      simp only [h1, h2, hRdReg r1 hr1]
    · rename_i r1 r2
      have hr1 : r1 ≠ .x21 := fun h => hs1 (by rw [h1, h])
      have hr2 : r2 ≠ .x21 := fun h => hs2 (by rw [h2, h])
      simp only [h1, h2, hRdReg r1 hr1, hRdReg r2 hr2]
  have hWr : ∀ s a w strb,
      bioWriteMasked cid { s with gpio := g } a w strb =
        { bioWriteMasked cid s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects cid { s with gpio := g } eff =
      (evalBioEffects cid s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hRdW : ∀ s a, bioReadWord32 cid { s with gpio := g } a = bioReadWord32 cid s a :=
    fun _ _ => rfl
  have hDp : ∀ s er pc op sz rd?,
      execBioDatapathOp cid { s with gpio := g } er pc op sz rd? =
        (execBioDatapathOp cid s er pc op sz rd?).map fun p =>
          (p.1, p.2.1, { p.2.2 with gpio := g }) := fun s er pc op sz rd? => by
    simp only [execBioDatapathOp, hEff]
    cases evalBioEffects cid s _ <;> try rfl
    cases op <;> simp [execMisalignedFallback, bioReadHalf, hRdW, bioWriteHalf, bioWriteWord32, hWr]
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
    cases execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hRdOpt : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata
      simp only [Option.map]
      rw [hRdOpt] at hrd
      rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata hrd]
      | some _ =>
        dsimp only
        split <;> rfl

private theorem bioCoreGpioIrrel_of_pureRv32eScratch {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel cid c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  refine bioCoreGpioIrrel_of_clean hnt hnp hdec hwf ?_ ?_ ?_
  · cases h1 : (opSrcRegs d.instr.op).1 with
    | none => simp
    | some r =>
      rw [h1] at hop
      intro h
      exact (isRv32eScratchReg_not_gpio hop.1.2).1 (Option.some.inj h)
  · cases h2 : (opSrcRegs d.instr.op).2 with
    | none => simp
    | some r =>
      rw [h2] at hop
      intro h
      exact (isRv32eScratchReg_not_gpio hop.2).1 (Option.some.inj h)
  · cases hrd : opArchRd d.instr.op with
    | none => trivial
    | some r =>
      rw [hrd] at hop
      exact isRv32eScratchReg_not_gpio hop.1.1

private theorem bioOffDmemPreserved_refl' (cid : CoreId) (dmem : Mem 32) (sh : BioSharedState) :
    bioOffDmemPreserved cid dmem sh sh :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem bioOffDmemPreserved_trans' {cid : CoreId} {dmem₀ dmem₁ : Mem 32}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hdom : ∀ a, a ∈ dmem₁ ↔ a ∈ dmem₀) (hflt : sh₁.filter = sh₀.filter)
    (h₁ : bioOffDmemPreserved cid dmem₀ sh₀ sh₁)
    (h₂ : bioOffDmemPreserved cid dmem₁ sh₁ sh₂) :
    bioOffDmemPreserved cid dmem₀ sh₀ sh₂ :=
  ⟨fun a hna hf => (h₂.1 a (fun h => hna ((hdom a).mp h)) (hflt ▸ hf)).trans (h₁.1 a hna hf),
   fun w hw => (h₂.2.1 w fun k hk hm => hw k hk ((hdom _).mp hm)).trans (h₁.2.1 w hw),
   fun w hw => (h₂.2.2 w fun k hk hm => hw k hk ((hdom _).mp hm)).trans (h₁.2.2 w hw)⟩

private theorem routeAddr_localRam (cfg : FilterConfig) {a : BitVec 32} (h : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold routeAddr
  dsimp only
  rw [htop]
  rfl

private theorem bioWriteMasked_extMem_of_local (cid : CoreId) (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4) (h : addr.toNat < 0x1000) :
    (bioWriteMasked cid sh addr wdata strb).extMem = sh.extMem := by
  unfold bioWriteMasked
  rw [routeAddr_localRam sh.filter h]

private theorem mem_loadInt_some_mem {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {v : Int}
    (hn : 0 < n) (h : Mem.loadInt dmem addr n = some v) : addr ∈ dmem := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, _⟩
  cases n with
  | zero => omega
  | succ m =>
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hbs
    cases h0 : dmem.get? (addr + BitVec.ofNat 32 0) with
    | none => rw [h0] at hbs; cases hbs
    | some b =>
      rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl)

private theorem bioReadHalf_eq_bytes_even (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a =
      bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    have := heven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]
    have hex : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
      simp [BitVec.extractLsb']
    rw [hex]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]
    have ha := a.isLt
    have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hex]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem bioFetch_eq_readU_of_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    baseAddr.toNat ≤ core.pc.toNat ∧
    (core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf cid shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat)) ∧
    (core.pc.toNat - baseAddr.toNat + 4 ≤ img.size →
      bioFetchWord32 cid shared core.pc = readU32LE img (core.pc.toNat - baseAddr.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  have hbo := hrel.codeEq.1
  let off := core.pc.toNat - baseAddr.toNat
  have hRB : ∀ k, off + k < img.size →
      bioReadByte cid shared (core.pc + BitVec.ofNat 32 k) =
        (byteAt img (off + k)).toBitVec := fun k hk => by
    have ha : core.pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ha]
    exact hrel.codeEq.2.2 (off + k) hk
  refine ⟨hle, fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte cid shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [bioReadHalf_eq_bytes_even cid shared core.pc hrel.pcEven,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
  · have h0 : bioReadByte cid shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (core.pc + 2#32).getLsbD 0 = false := by
      have := hrel.pcEven; wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [bioReadHalf_eq_bytes_even cid shared core.pc hrel.pcEven,
      bioReadHalf_eq_bytes_even cid shared (core.pc + 2#32) he2,
      show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    wnf_omega

private theorem bioImagePureRv32eScratch_at_rel
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hpure : BioImagePureRv32eScratch img baseAddr) :
    match bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨_, _, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_zeroExtend core.pc
  have hin' : pcInImage baseAddr img.size (Int64.ofBitVec (core.pc.zeroExtend 64)) := by
    rwa [← hrel.pcEq]
  obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel hrel hin
  unfold fetchDecode at hfd
  simp only [hin, ↓reduceIte, hpcNat] at hfd
  split at hfd
  · split at hfd
    · rename_i _ h2
      have himg := hpure core.pc hrel.pcEven hin' h2
      by_cases h32 :
          ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hfd himg
        split at hfd
        · rename_i h4
          cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd32] at hfd; cases hfd
          | some _ => rw [hloFn h2, hw32Fn h4]; exact himg h4 (by rw [hd32]; rfl)
        · cases hfd
      · rw [ite_eq_right h32] at hfd himg
        dsimp only [Config.rv32imc] at hfd
        cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
        | none => rw [hd16] at hfd; cases hfd
        | some _ =>
          rw [hloFn h2, show bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
              (bioFetchWord32 cid shared core.pc) =
            bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
              (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) by
            unfold bioDecode; simp [Bool.eq_false_iff.mpr h32]]
          exact himg (by rw [hd16]; rfl)
    · cases hfd
  · cases hfd

private def effectsLocalStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effectsLocalStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, effectsLocalStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    a.toNat < 0x1000 ∧ ∀ m, effectsLocalStores (ret m)
  | _ => True

private theorem effectsReach_require_access {ks' : MachineState 32} {ctor a n k}
    (hctor : ∀ sp c, effectsReach ks' (ctor sp c) → effectsReach ks' (c ()))
    (h : effectsReach ks' (Kraken.require_access ctor a n k)) :
    effectsReach ks' (k ()) := by
  unfold Kraken.require_access at h
  dsimp only at h
  split at h
  · exact hctor _ _ h
  · exact hctor _ _ (hctor _ _ h)

private theorem effectsLocalStores_require_access {ctor a n k}
    (hctor : ∀ sp c, effectsLocalStores (c ()) → effectsLocalStores (ctor sp c))
    (hk : effectsLocalStores (k ())) :
    effectsLocalStores (Kraken.require_access ctor a n k) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hctor _ _ hk
  · exact hctor _ _ (hctor _ _ hk)

private theorem evalBioEffects_extMem_eq_of_local (cid : CoreId) (s : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hloc : effectsLocalStores eff)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects cid s eff = some (st', sh')) :
    sh'.extMem = s.extMem := by
  induction eff generalizing s with
  | done _ => cases he; rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hloc he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hloc _ _) he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals
      exact (ih _ _ (hloc.2 _) he).trans (bioWriteMasked_extMem_of_local _ _ _ _ _ hloc.1)
  | _ => cases he

private theorem stepCore_extMem_eq_of_localSram
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hlocal : BioLocalSramDom ks.data.dmem)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eScratchBioInstr d = true
            | none   => False) :
    (stepCore cid core shared env).2.1.extMem = shared.extMem := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self_of_even hrel.pcEven
  cases hdec : bioDecode (bioFetchHalf cid shared core.pc)
      (bioFetchWord32 cid shared core.pc) with
  | none => rw [hdec] at hbio; exact hbio.elim
  | some d =>
    rw [hdec] at hbio
    have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hbio
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    rw [stepCore_eq_clean_of_wellFormed cid core shared env
      hrel.notTrapped hrel.noPending (by rwa [hpcAl]) hwf]
    -- Match `d.size = sz ∧ d.instr = ins`
    have ⟨hszMatch, hmatch⟩ : d.size = sz ∧ d.instr = ins := by
      have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
        rw [hrel.pcEq]; exact int64_toUInt64_toNat_zeroExtend core.pc
      obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel hrel hin
      unfold fetchDecode at hfd
      simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i _ h2
          by_cases h32 :
              ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hfd
            split at hfd
            · rename_i h4
              unfold bioDecode at hdec
              rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
              cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
              | none => rw [hd32] at hfd; cases hfd
              | some ins0 =>
                rw [hd32] at hfd hdec
                dsimp only at hfd hdec
                cases hfd
                cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
                · cases hdec
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hdec
                  subst hdec; exact ⟨rfl, rfl⟩
            · cases hfd
          · rw [ite_eq_right h32] at hfd
            dsimp only [Config.rv32imc] at hfd
            unfold bioDecode at hdec
            rw [hloFn h2, ite_eq_right h32] at hdec
            cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd16] at hfd; cases hfd
            | some ins0 =>
              rw [hd16] at hfd hdec
              dsimp only at hfd hdec
              cases hfd
              cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
        · cases hfd
      · cases hfd
    have hReadScratch : ∀ r : Reg, isRv32eScratchReg r = true →
        readBioReg cid core shared env r = ks.data.regs.get r := fun r hr => by
      by_cases h16 : r.toNat < 16
      · have hrg : readBioReg cid core shared env r = core.regs.get r := by
          cases r <;> first | rfl | exact absurd h16 (by decide)
        rw [hrg]; exact (hrel.regsEq r h16).symm
      · cases r with
        | x26 => exact hrel.x26Eq.symm
        | x27 => exact hrel.x27Eq.symm
        | _ =>
          first
            | exact absurd (by decide) h16
            | exact absurd hr (by decide)
    have hDeviceExt : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem :=
      fun _ _ rd _ => by cases rd <;> rfl
    unfold stepCoreCleanOp
    cases hrb : checkArchReadBlock core shared d.instr.op with
    | some _ => rfl
    | none =>
      dsimp only
      have hM : ∀ nextPc wbVal? shM,
          execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
            (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
            d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
          shM.extMem = shared.extMem := by
        intro nextPc wbVal? shM hdp
        letI : Kraken.Labels := ⟨fun _ => none⟩
        have hPopEq : (popMaskedFifos shared (archFifoRdMask d.instr.op)).extMem = shared.extMem :=
          rfl
        have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true :=
          ((Bool.and_eq_true _ _).mp hbio).2
        have hexec' : effectsReach ks' (execDecoded Config.rv32imc ks sz d.instr .done) :=
          hmatch ▸ hexec
        unfold execDecoded Instr.interp at hexec'
        have hNextPcEq :
            (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
              (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz := by
          rw [hpcAl, hszMatch, hrel.pcEq, int64_setWidth32_zeroExtend]
          have hszEven : sz = 2 ∨ sz = 4 := by
            have := (bioDecode_spec hdec).2.2.1; omega
          have hev : (core.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
            have := hrel.pcEven
            rcases hszEven with rfl | rfl <;> wnf_bv
          exact and_not_one_eq_self_of_even hev
        let nextPc32 := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
        have hStoreLocal : ∀ (rs2 : Reg) (dst : MemExpr),
            (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
            (dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec (nextPc32.zeroExtend 64)⟩).toNat <
              0x1000 := by
          intro rs2 dst hstore
          have hbaseSc : isRv32eScratchReg dst.base = true := by
            rcases hstore with hop | hop | hop <;>
              (rw [hop] at hopSc; unfold opUsesOnlyRv32eScratchRegs at hopSc;
               simp only [opSrcRegs, Bool.and_eq_true] at hopSc; exact hopSc.1.2)
          have hBaseStep : ∀ rf : RegFile 32,
              (if dst.base.toNat ≥ 16 then
                rf.set dst.base (readBioReg cid core shared env dst.base)
              else rf).get dst.base =
              if dst.base.toNat ≥ 16 then ks.data.regs.get dst.base
              else rf.get dst.base := fun rf => by
            by_cases h16 : dst.base.toNat ≥ 16
            · have hne0 : dst.base ≠ .x0 := fun h => by
                rw [h] at h16
                exact absurd h16 (by decide)
              rw [ite_eq_left h16, ite_eq_left h16, RegFile.get_set_same _ hne0,
                hReadScratch dst.base hbaseSc]
            · rw [ite_eq_right h16, ite_eq_right h16]
          have hFinish : ∀ (r : RegFile 32),
              (if dst.base.toNat ≥ 16 then ks.data.regs.get dst.base else r.get dst.base) =
                ks.data.regs.get dst.base ∨
              (r = core.regs.toRegFile →
                (if dst.base.toNat ≥ 16 then ks.data.regs.get dst.base else r.get dst.base) =
                  ks.data.regs.get dst.base) := fun _ => Or.inr fun hEqR => by
            subst hEqR
            by_cases h16 : dst.base.toNat ≥ 16
            · rw [ite_eq_left h16]
            · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega),
                (hrel.regsEq dst.base (by omega)).symm]
          have hbaseEq : (archEvalRegs cid core shared env d.instr.op).get dst.base =
              ks.data.regs.get dst.base := by
            have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
              rcases hstore with hop | hop | hop <;> simp [hop, opSrcRegs]
            unfold archEvalRegs
            rw [hsrc]
            dsimp only
            by_cases heq : rs2 = dst.base
            · subst heq
              rw [hBaseStep]
              by_cases h16 : dst.base.toNat ≥ 16
              · rw [ite_eq_left h16]
              · rw [ite_eq_right h16, hBaseStep, ite_eq_right h16,
                  BioRegs.toRegFile_get_lt16 _ (by omega), (hrel.regsEq dst.base (by omega)).symm]
            · by_cases h16_2 : rs2.toNat ≥ 16
              · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq, hBaseStep]
                exact (hFinish _).elim id (· rfl)
              · rw [ite_eq_right h16_2, hBaseStep]
                exact (hFinish _).elim id (· rfl)
          have hme : dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec
                 ((((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ =
              dst.eval ks.data.regs
                ⟨ks.pc, Int64.ofBitVec
                  (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)⟩ := by
            unfold MemExpr.eval
            rw [hbaseEq, hNextPcEq, hpcAl, ← hrel.pcEq]
          rw [hme]
          rcases hstore with hop | hop | hop <;>
            (rw [hop] at hexec'
             unfold effectsReach Operation.interp MachineData.store at hexec'
             dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec'
             split at hexec'
             · cases hexec'
             · have hexec'' := effectsReach_require_access
                 (ctor := Kraken.Effects.require_write_access) (fun _ _ h => h) hexec'
               cases hld : Mem.loadInt ks.data.dmem _ _ with
               | none =>
                 rw [hld] at hexec''
                 cases hexec''
               | some _ => exact hlocal _ (mem_loadInt_some_mem (by decide) hld))
        have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
            {ret : MachineData 32 → Effects 32},
            addr.toNat < 0x1000 → (∀ md, effectsLocalStores (ret md)) →
            effectsLocalStores (MachineData.store
              { regs := rf, dmem := ∅, csrs := {} } addr v ret) := by
          intro rf mw addr v ret hL hret
          unfold MachineData.store
          split
          · exact trivial
          · refine effectsLocalStores_require_access (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _ with
            | some _ => exact hret _
            | none => exact ⟨hL, fun _ => hret _⟩
        unfold execBioDatapathOp at hdp
        dsimp only at hdp
        cases heff : evalBioEffects cid (popMaskedFifos shared (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩
          rw [heff] at hdp
          cases hdp
          refine (evalBioEffects_extMem_eq_of_local cid _ _ ?_ heff).trans hPopEq
          cases hop : d.instr.op with
          | SB rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inl hop)
            rw [hop] at hL
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hL (fun _ => trivial)
          | SH rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inl hop))
            rw [hop] at hL
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hL (fun _ => trivial)
          | SW rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inr hop))
            rw [hop] at hL
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hL (fun _ => trivial)
          | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
            unfold Operation.interp MachineData.load
            dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
            split
            · exact trivial
            · refine effectsLocalStores_require_access (fun _ _ h => h) ?_
              cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact trivial
              | none => intro _ _; exact trivial
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
          | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
          | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
          | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
          | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
          | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
          | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
          | FENCE _ _ =>
            unfold Operation.interp
            dsimp only [Config.bits, Xlen.bits]
            repeat split
            all_goals exact trivial
          | _ =>
            rw [hop] at hsup
            cases hsup
        | none =>
          rw [heff] at hdp
          cases hop : d.instr.op with
          | SH rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inl hop))
            rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            exact (bioWriteMasked_extMem_of_local _ _ _ _ _ hL).trans hPopEq
          | SW rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inr hop))
            rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            exact (bioWriteMasked_extMem_of_local _ _ _ _ _ hL).trans hPopEq
          | _ =>
            rw [hop] at hdp
            simp only [execMisalignedFallback] at hdp
            cases hdp <;> exact hPopEq
      cases hdp : execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
          (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) with
      | none => rfl
      | some res =>
        rcases res with ⟨nextPc, wbVal?, shM⟩
        have hMeq := hM nextPc wbVal? shM hdp
        cases hrd : opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
        rename_i rd wdata
        dsimp only
        cases checkWriteBlock shM env rd with
        | none =>
          dsimp only
          rw [hDeviceExt, hMeq]
        | some _ =>
          dsimp only
          split <;> first | exact hMeq | rfl

private theorem coreIoExec_of_kraken_ct_aux
    {prof : CtProfile} {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr) Q ⟨ks₀, k₀⟩) :
    ∃ (L : LeakTrace 32) (core' : BioCoreState)
      (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      Q ⟨ks', k₀ ++ L⟩ ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  generalize hst₀ : (⟨ks₀, k₀⟩ : MachineStateCT 32) = st₀ at hev
  induction hev generalizing core₀ shared₀ ks₀ k₀ with
  | done st hq =>
    cases hst₀
    exact ⟨[], core₀, shared₀, ks₀,
      (fun clks hlen => by
        cases clks with
        | nil => exact CoreIoExec.refl cid core₀ shared₀
        | cons _ _ => cases hlen),
      hrel₀, (by simpa using hq), (fun _ => Iff.rfl), bioOffDmemPreserved_refl' _ _ _⟩
  | step st midP hstep _ ih =>
    cases hst₀
    have hstep1 : byteStep1 Config.rv32imc img baseAddr ks₀
        (fun ms' => midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc prof img baseAddr ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage baseAddr img.size ks₀.pc
    · have hbio := bioImagePureRv32eScratch_at_rel hrel₀ hin hstep1 hpure
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have hext := stepCore_extMem_eq_of_localSram (env := {}) hrel₀ hlocal₀ hin hstep1 hbio
      obtain ⟨_, hr1, _⟩ := byteStepRel_exists hstep1
      have hΔpc : fetchPcsOfLeak (byteStepDelta Config.rv32imc prof img baseAddr ks₀) =
          [core₀.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel₀.pcEq, int64_setWidth32_zeroExtend]
      rcases hst : stepCore cid core₀ shared₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hext
      rw [hst] at hsim hext
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff,
        ks1, hdom1, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := and_not_one_eq_self_of_even hrel₀.pcEven
      have ⟨hirr, hnog⟩ : (∀ env, stepCore cid core₀ shared₀ env = (c1, sh1, .stepped)) ∧
          BioCoreGpioIrrel cid core₀ shared₀ := by
        cases hdec : bioDecode (bioFetchHalf cid shared₀ core₀.pc)
            (bioFetchWord32 cid shared₀ core₀.pc) with
        | none => rw [hdec] at hbio; exact hbio.elim
        | some d =>
          rw [hdec] at hbio
          refine ⟨fun env => ?_,
            bioCoreGpioIrrel_of_pureRv32eScratch hrel₀.notTrapped hrel₀.noPending
              (by rwa [hpcAl]) hbio⟩
          rw [← hst]
          exact stepCore_env_irrelevant_of_pureRv32eScratch cid core₀ shared₀ env {}
            hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio
      have hnoq : NoQuantumAccess cid core₀ shared₀ :=
        noQuantumAccess_of_stepCore_nonQuantum cid core₀ shared₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      have hlocal1 : BioLocalSramDom ks1.data.dmem := fun a ha => hlocal₀ a ((hdom1 a).mp ha)
      let Δ := byteStepDelta Config.rv32imc prof img baseAddr ks₀
      obtain ⟨L', core', shared', ks', hExec, hrel', hQ', hdom', hoff'⟩ :=
        ih ⟨ks1, k₀ ++ Δ⟩ hmid1 hrel1 hlocal1 rfl
      refine ⟨Δ ++ L', core', shared', ks', fun clks hcl => ?_, hrel',
        (by simpa [List.append_assoc] using hQ'),
        (fun a => (hdom' a).trans (hdom1 a)), bioOffDmemPreserved_trans' hdom1 hflt hoff hoff'⟩
      rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : CoreIoExec cid core₀ shared₀ [clk] c1 sh1 [] [core₀.pc] :=
          CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
            ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp him
        have hRest := hExec rest (by simp at hcl; exact hcl)
        simpa using h1.trans hRest
    · have hΔnil : byteStepDelta Config.rv32imc prof img baseAddr ks₀ = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, k₀⟩ hmid hrel₀ hlocal₀ rfl

/-- **One-Shot Kraken `CTByteSem` (`CtProfile.bao1x` / any `prof`) → `CoreIoExec` Lifter
(`coreIoExec_of_kraken_ct_scratch`):**
Lifts any `Eventually (byteStepCT Config.rv32imc prof img baseAddr)` proof with public leakage
suffix `L` directly into `CoreIoExec` whose exact PC trace is **`fetchPcsOfLeak L`** and exact
step count is **`(fetchPcsOfLeak L).length`**. -/
theorem coreIoExec_of_kraken_ct_scratch
    {prof : CtProfile} {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨L', core', shared', ks', hExec, hrel', ⟨hpc', hP', hLk⟩, hdom', hoff'⟩ :=
    coreIoExec_of_kraken_ct_aux hrel₀ hlocal₀ hpure hev
  have hLeq : L' = L := List.append_cancel_left hLk
  subst hLeq
  exact ⟨core', shared', ks', hExec, hrel', hpc', hP', hdom', hoff'⟩

/-- **One-Shot Kraken `ByteSem` → `CoreIoExec` Lifter (`coreIoExec_of_kraken_scratch`):**
Lifts any pure RV32IMC + `{x26, x27}` scratch `Eventually (byteStep1 Config.rv32imc ...)` compute
proof directly into `CoreIoExec` emitting zero IO ops (`ops = []`), via `CTByteSem` erasure. -/
theorem coreIoExec_of_kraken_scratch
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
      (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ (pcs : List (BitVec 32)) (core' : BioCoreState)
      (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hevCT := (eventually_byteStepCT_erasure_iff Config.rv32imc CtProfile.bao1x img baseAddr
    ks₀ [] (fun ks => ks.pc = ra ∧ P ks)).mpr hev
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hP'⟩, hdom', hoff'⟩ :=
    coreIoExec_of_kraken_ct_aux hrel₀ hlocal₀ hpure hevCT
  exact ⟨fetchPcsOfLeak L, core', shared', ks', hExec, hrel', hpc', hP', hdom', hoff'⟩

/-- **Direct `ByteIsConstantTimeAt` (`CtProfile.bao1x`) → Uniform-PC `CoreIoExec` Erasure:**
Erases `Kraken.RISCV.CT.ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x` into a single
secret-independent BIO PC trace `pcs : List (BitVec 32)` shared identically across all valid
secret inputs `sec`. -/
theorem coreIoExec_ct_of_byteIsConstantTimeAt {Pub Sec : Type}
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState 32}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState 32 → Prop}
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hct : ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x img baseAddr ra
      mkInit valid funcPost)
    (pub : Pub) :
    ∃ pcs : List (BitVec 32),
      ∀ (sec : Sec) (core₀ : BioCoreState) (shared₀ : BioSharedState),
        valid pub sec →
        BioKrakenRelScratch cid img baseAddr core₀ shared₀ (mkInit pub sec) →
        BioLocalSramDom (mkInit pub sec).data.dmem →
        ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = pcs.length →
            CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
          BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
          ks'.pc = ra pub ∧ funcPost pub sec ks' ∧
          (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ (mkInit pub sec).data.dmem) ∧
          bioOffDmemPreserved cid (mkInit pub sec).data.dmem shared₀ shared' := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  refine ⟨fetchPcsOfLeak (pubLeak pub), fun sec core₀ shared₀ hv hrel hloc => ?_⟩
  exact coreIoExec_of_kraken_ct_scratch hrel hloc hpure (hpub pub sec [] hv)

/-- **Timing-Only Private-SRAM CT Erasure (`coreIoExec_timingCt_of_fetchPcs_eq`):**
Supports Baochip-1x private-SRAM `O(1)` comb indexing (`O1_LUT8`): if a `CtProfile.bao1x` run
yields any leakage trace `L` whose fetched PC projection `fetchPcsOfLeak L` equals a fixed
secret-independent `pcs`, it lowers to `CoreIoExec` with exact PC trace `pcs` while
`ImemRam.qImemRam_obs_irrelevant` certifies zero address-dependent SRAM timing leakage. -/
theorem coreIoExec_timingCt_of_fetchPcs_eq
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {pcs : List (BitVec 32)}
    {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧
        ∃ L, st.leak = k₀ ++ L ∧ fetchPcsOfLeak L = pcs) ⟨ks₀, k₀⟩) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨L', core', shared', ks', hExec, hrel', ⟨hpc', hP', L, hLk, hPcs⟩, hdom', hoff'⟩ :=
    coreIoExec_of_kraken_ct_aux hrel₀ hlocal₀ hpure hev
  have hLeq : L' = L := List.append_cancel_left hLk
  subst hLeq
  rw [hPcs] at hExec
  exact ⟨qImemRam_obs_irrelevant, core', shared', ks', hExec, hrel', hpc', hP', hdom', hoff'⟩

/-! ## 3. Clean 1-Step BIO IO Rules Composing with `CoreIoExec` -/

/-- Map a `FifoId` (`0..3`) to its architectural BIO register (`x16..x19`). -/
def fifoReg (fid : FifoId) : Reg :=
  match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19

private theorem fifoReg_not_gpio (fid : FifoId) :
    fifoReg fid ≠ .x21 ∧ fifoReg fid ≠ .x22 ∧ fifoReg fid ≠ .x23 ∧
    fifoReg fid ≠ .x24 ∧ fifoReg fid ≠ .x25 := by
  rcases fid with ⟨n, hn⟩
  have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> simp [fifoReg]

private theorem reg_lt16_not_gpio {r : Reg} (hr : r.toNat < 16) :
    r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 :=
  isRv32eScratchReg_not_gpio (isRv32eScratchReg_of_lt16 hr)

private theorem bioCoreGpioIrrel_of_mv {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs : Reg}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hop : d.instr.op = .ADDI rd rs (.int64 0))
    (hrs : rs ≠ .x21)
    (hrd : rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) :
    BioCoreGpioIrrel cid c sh := by
  refine bioCoreGpioIrrel_of_clean hnt hnp hdec hwf ?_ ?_ ?_
  · rw [hop]; simp [opSrcRegs, hrs]
  · rw [hop]; simp [opSrcRegs]
  · rw [hop]; unfold opArchRd bioDestReg; dsimp only
    cases h0 : (rd == .x0) <;> simp [hrd]

/-- 1-step BIO IO rule: **`fifoPush`** (`mv x(16+fid), rs`, `rs < 16`) when writable. -/
theorem coreIoExec_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI (fifoReg fid) rs (.int64 0))
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_mv_pushFifo_ok cid c sh e fid rs d.size hrs hw
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (reg_lt16_not_gpio hrs).1 (fifoReg_not_gpio fid))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Blocking lemma for **`fifoPush`** when FIFO `fid` is full (`writable = false`). -/
theorem stepCore_fifoPush_blocked_full {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI (fifoReg fid) rs (.int64 0))
    (hrs : rs.toNat < 16) (hfull : (sh.fifos.get fid).writable = false) :
    stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid)) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  exact stepCoreCleanOp_mv_pushFifo_full cid c sh env fid rs d.size hrs hfull

/-- 1-step BIO IO rule: **`fifoPop`** (`mv rd, x(16+fid)`, `rd ∈ x1..x15`) when non-empty. -/
theorem coreIoExec_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd (fifoReg fid) (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hv : (sh.fifos.get fid).pop.1 = v := by
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.pop, hent]
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd v },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hok := stepCoreCleanOp_mv_popFifo_ok cid c sh e fid rd d.size hrd0 hrd16 hr
    dsimp only at hok
    rw [hv] at hok
    exact hok
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (fifoReg_not_gpio fid).1 (reg_lt16_not_gpio hrd16))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Blocking lemma for **`fifoPop`** when FIFO `fid` is empty (`entries = []`). -/
theorem stepCore_fifoPop_blocked_empty {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd (fifoReg fid) (.int64 0))
    (hempty : (sh.fifos.get fid).entries = []) :
    stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid)) := by
  have he : (sh.fifos.get fid).readable = false := by simp [BioFifo.readable, hempty]
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  exact stepCoreCleanOp_mv_popFifo_empty cid c sh env fid rd d.size he

/-- 1-step BIO IO rule: **`evSet`** (`mv x28, rs`, `rs < 16`). -/
theorem coreIoExec_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x28 rs (.int64 0))
    (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits ||| (c.regs.get rs).extractLsb' 0 24 },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_mv_deviceWrite cid c sh e .x28 rs d.size (by decide) rfl hrs
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (reg_lt16_not_gpio hrs).1 (by decide))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule: **`evClr`** (`mv x29, rs`, `rs < 16`). -/
theorem coreIoExec_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x29 rs (.int64 0))
    (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits &&& ~~~m24 } [.evClr m24] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits &&& ~~~((c.regs.get rs).extractLsb' 0 24) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_mv_deviceWrite cid c sh e .x29 rs d.size (by decide) rfl hrs
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (reg_lt16_not_gpio hrs).1 (by decide))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule: **`setEvMask`** (`mv x27, rs`, `rs < 16`, reloads `eventMask`). -/
theorem coreIoExec_setEvMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x27 rs (.int64 0))
    (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := c.regs.get rs }
      sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  eventMask := c.regs.get rs }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_mv_deviceWrite cid c sh e .x27 rs d.size (by decide) rfl hrs
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (reg_lt16_not_gpio hrs).1 (by decide))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule: **`evWait`** (`mv rd, x30`, `rd ∈ x1..x15`) when event is ready. -/
theorem coreIoExec_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd .x30 (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_eventWait_ok cid c sh e rd d.size hrd0 hrd16 hready
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (by decide) (reg_lt16_not_gpio hrd16))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Blocking lemma for **`evWait`** (`mv rd, x30`) when `eventMask ≠ 0` and no bit matches. -/
theorem stepCore_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd .x30 (.int64 0))
    (hm : c.eventMask ≠ 0#32)
    (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  exact stepCoreCleanOp_eventWait_block cid c sh env rd d.size hm he

/-- 1-step BIO IO rule: **`clkRead`** (`mv rd, x31`, `rd ∈ x1..x15`). -/
theorem coreIoExec_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd .x31 (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh { quantum := false, clkCount := clk }
      hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_readClkId cid c sh { quantum := false, clkCount := clk } rd d.size
      hrd0 hrd16
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_mv hnt hnp hdec hwf hop (by decide) (reg_lt16_not_gpio hrd16))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule: **`halt`** (illegal instruction like `0x0000#16` sets `trapped := true`). -/
theorem coreIoExec_halt_trap {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none) :
    CoreIoExec cid c sh [clk] { c with trapped := true } sh [.halt] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e = ({ c with trapped := true }, sh, .trapped) :=
    fun e => by
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by
      dsimp only
      rw [hstep env]
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp,
        show bioFetchHalf cid { sh with gpio := g } (c.pc &&& ~~~1#32) =
          bioFetchHalf cid sh (c.pc &&& ~~~1#32) from rfl,
        show bioFetchWord32 cid { sh with gpio := g } (c.pc &&& ~~~1#32) =
          bioFetchWord32 cid sh (c.pc &&& ~~~1#32) from rfl, hdec])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO parking rule: **`j .` / `c.j +0`** (`JAL x0, 0`) stutters cleanly with zero IO. -/
theorem coreIoExec_park_jSelf {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL .x0 (.int64 0)) :
    CoreIoExec cid c sh [clk] c sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e = (c, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.JAL .x0 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.JAL .x0 (.int64 0)) = 0#4 from rfl]
      unfold firstEmptyFifo
      rfl
    have hpop : popMaskedFifos sh (archFifoRdMask (.JAL .x0 (.int64 0))) = sh := by
      rw [show archFifoRdMask (.JAL .x0 (.int64 0)) = 0#4 from rfl]
      unfold popMaskedFifos
      cases sh
      rfl
    have hpcBack :
        ((Int64.ofBitVec (c.pc.zeroExtend 64) + (0 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 =
          c.pc := by
      have h0 : Int64.ofBitVec (c.pc.zeroExtend 64) + (0 : Int64) =
          Int64.ofBitVec (c.pc.zeroExtend 64) := by simp
      rw [h0, int64_setWidth32_zeroExtend, heven]
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
      ConstExpr.evalBranchTarget, evalBioEffects, Config.bits, Xlen.bits, Config.rv32imc,
      MachineData.setReg]
    simp only [heven, int64_setWidth32_zeroExtend,
      show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte]
    rw [hpcBack, heven]
  have hnog : BioCoreGpioIrrel cid c sh := by
    have hPure : isPureRv32eScratchBioInstr d = true := by
      unfold isPureRv32eScratchBioInstr opUsesOnlyRv32eScratchRegs
      rw [hwf, hop]
      decide
    exact bioCoreGpioIrrel_of_pureRv32eScratch hnt hnp hdec hPure
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    hnog (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 4. Word-Array SRAM Framing & `LimbGrind` Bridge -/

/-- Read `n` consecutive 32-bit little-endian words starting at byte address `baseAddr`. -/
def readBioWords (cid : CoreId) (sh : BioSharedState) (baseAddr : BitVec 32) (n : Nat) :
    List (BitVec 32) :=
  (List.range n).map fun k => bioReadWord32 cid sh (baseAddr + BitVec.ofNat 32 (4 * k))

/-- Read `n` consecutive 32-bit words directly from core-local `Imem` starting at `baseWord`. -/
def readImemWords (im : Imem) (baseWord : Nat) (n : Nat) : List (BitVec 32) :=
  (List.range n).map fun k => im.readWord (BitVec.ofNat 10 (baseWord + k))

/-- Write a list of 32-bit words into core-local `Imem` starting at word index `baseWord`. -/
def writeImemWords (im : Imem) (baseWord : Nat) (ws : List (BitVec 32)) : Imem :=
  im.loadWords (BitVec.ofNat 10 baseWord) ws

@[grind =] theorem readBioWords_length (cid : CoreId) (sh : BioSharedState)
    (baseAddr : BitVec 32) (n : Nat) :
    (readBioWords cid sh baseAddr n).length = n := by
  simp [readBioWords]

@[grind =] theorem readImemWords_length (im : Imem) (baseWord n : Nat) :
    (readImemWords im baseWord n).length = n := by
  simp [readImemWords]

@[grind =] theorem readBioWords_getElem (cid : CoreId) (sh : BioSharedState)
    (baseAddr : BitVec 32) {n i : Nat} (hi : i < n) :
    (readBioWords cid sh baseAddr n)[i]'(by rw [readBioWords_length]; exact hi) =
      bioReadWord32 cid sh (baseAddr + BitVec.ofNat 32 (4 * i)) := by
  simp [readBioWords]

@[grind =] theorem readImemWords_getElem (im : Imem) (baseWord : Nat) {n i : Nat} (hi : i < n) :
    (readImemWords im baseWord n)[i]'(by rw [readImemWords_length]; exact hi) =
      im.readWord (BitVec.ofNat 10 (baseWord + i)) := by
  simp [readImemWords]

/-- For 4-byte-aligned local SRAM addresses `[baseAddr, baseAddr + 4*n) ⊆ [0, 0x1000)`,
`readBioWords` equals `readImemWords` on core `cid`'s private `Imem`. -/
theorem readBioWords_localRam_eq_readImemWords (cid : CoreId) (sh : BioSharedState)
    (baseAddr : BitVec 32) (n : Nat)
    (hal : baseAddr.toNat % 4 = 0) (hfit : baseAddr.toNat + 4 * n ≤ 0x1000) :
    readBioWords cid sh baseAddr n =
      readImemWords (sh.imems.get cid) (baseAddr.toNat / 4) n := by
  apply List.ext_getElem (by rw [readBioWords_length, readImemWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid sh baseAddr hi, readImemWords_getElem _ _ hi]
  have ha : (baseAddr + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold bioReadWord32
  rw [routeAddr_localRam sh.filter ha]
  apply congrArg (sh.imems.get cid).readWord
  have h1 : ((baseAddr + BitVec.ofNat 32 (4 * i)) &&& ~~~3#32).toNat = baseAddr.toNat + 4 * i := by
    have hmul : (baseAddr + BitVec.ofNat 32 (4 * i)).toNat = baseAddr.toNat + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

/-- Framing `readBioWords` across any `bioOffDmemPreserved` compute span whose `dmem` is disjoint
from `[baseAddr, baseAddr + 4*n)` in local SRAM. -/
theorem bioOffDmemPreserved_readBioWords {cid : CoreId} {dmem : Mem 32}
    {sh₀ sh₁ : BioSharedState} {baseAddr : BitVec 32} {n : Nat}
    (hal : baseAddr.toNat % 4 = 0) (hfit : baseAddr.toNat + 4 * n ≤ 0x1000)
    (hdisj : ∀ off : Nat, off < 4 * n → baseAddr + BitVec.ofNat 32 off ∉ dmem)
    (hoff : bioOffDmemPreserved cid dmem sh₀ sh₁) :
    readBioWords cid sh₁ baseAddr n = readBioWords cid sh₀ baseAddr n := by
  rw [readBioWords_localRam_eq_readImemWords cid sh₁ baseAddr n hal hfit,
      readBioWords_localRam_eq_readImemWords cid sh₀ baseAddr n hal hfit]
  apply List.ext_getElem (by rw [readImemWords_length, readImemWords_length])
  intro i hi _
  rw [readImemWords_length] at hi
  rw [readImemWords_getElem _ _ hi, readImemWords_getElem _ _ hi]
  refine hoff.2.1 (BitVec.ofNat 10 (baseAddr.toNat / 4 + i)) fun k hk => ?_
  have hAddr : (0#20 ++ BitVec.ofNat 10 (baseAddr.toNat / 4 + i) ++ 0#2) + BitVec.ofNat 32 k =
      baseAddr + BitVec.ofNat 32 (4 * i + k) := by
    wnf_omega
  rw [hAddr]
  exact hdisj (4 * i + k) (by omega)

/-- Any local-SRAM word region `(words32ToBytes ws).At baseAddr` satisfies `BioLocalSramDom`. -/
theorem bioLocalSramDom_words (ws : List (BitVec 32)) (baseAddr : BitVec 32)
    (hfit : baseAddr.toNat + 4 * ws.length ≤ 0x1000) :
    BioLocalSramDom ((words32ToBytes ws).At baseAddr) := by
  intro a ha
  rw [_root_.mem_At_iff, words32ToBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Two non-overlapping local-SRAM word regions are disjoint as `Kraken.Mem 32` maps. -/
theorem mem_words_disjoint (ws₁ ws₂ : List (BitVec 32)) (a₁ a₂ : BitVec 32)
    (hfit₁ : a₁.toNat + 4 * ws₁.length ≤ 0x1000)
    (hfit₂ : a₂.toNat + 4 * ws₂.length ≤ 0x1000)
    (hsep : a₁.toNat + 4 * ws₁.length ≤ a₂.toNat ∨ a₂.toNat + 4 * ws₂.length ≤ a₁.toNat) :
    ((words32ToBytes ws₁).At a₁).inter ((words32ToBytes ws₂).At a₂) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff,
      _root_.mem_At_iff, _root_.mem_At_iff, words32ToBytes_length, words32ToBytes_length] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

/-- Every byte in `((words32ToBytes (readBioWords cid sh baseAddr n)).At baseAddr)` agrees with
`bioReadByte cid sh`. -/
theorem bioMemAgrees_of_readBioWords (cid : CoreId) (sh : BioSharedState)
    (baseAddr : BitVec 32) (n : Nat)
    (hal : baseAddr.toNat % 4 = 0) (hfit : baseAddr.toNat + 4 * n ≤ 0x1000) :
    bioMemAgrees cid sh ((words32ToBytes (readBioWords cid sh baseAddr n)).At baseAddr) := by
  have hBytesAt : ∀ (ws : List (BitVec 32)) (off : Nat) (ho : off < 4 * ws.length),
      (words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact ho) =
        UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
    intro ws
    induction ws with
    | nil => intro _ ho; simp at ho
    | cons w rest ih =>
      intro off ho
      simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
      match off with
      | 0 | 1 | 2 | 3 => rfl
      | off' + 4 =>
        have ho' : off' < 4 * rest.length := by simp at ho; omega
        simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'
  intro a b hg
  rw [Std.ExtHashMap.get?_eq_getElem?] at hg
  have hmem : a ∈ (words32ToBytes (readBioWords cid sh baseAddr n)).At baseAddr :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl)
  rw [_root_.mem_At_iff, words32ToBytes_length, readBioWords_length] at hmem
  rcases hmem with ⟨off, hoff, rfl⟩
  have hget := _root_.get?_At_idx (words32ToBytes (readBioWords cid sh baseAddr n)) baseAddr off
    (by omega) (by rw [words32ToBytes_length, readBioWords_length]; omega)
  rw [Std.ExtHashMap.get?_eq_getElem?, hg] at hget
  have hb : b = (words32ToBytes (readBioWords cid sh baseAddr n))[off]'(by
      rw [words32ToBytes_length, readBioWords_length]; exact hoff) := by
    rw [List.getElem?_eq_getElem (by rw [words32ToBytes_length, readBioWords_length]; exact hoff)]
      at hget
    exact Option.some.inj hget
  rw [hb, hBytesAt _ off (by rw [readBioWords_length]; exact hoff),
      readBioWords_getElem cid sh baseAddr (by omega)]
  unfold bioReadByte
  have hWordEq : bioReadWord32 cid sh (baseAddr + BitVec.ofNat 32 off) =
      bioReadWord32 cid sh (baseAddr + BitVec.ofNat 32 (4 * (off / 4))) := by
    unfold bioReadWord32 routeAddr
    have : (baseAddr + BitVec.ofNat 32 off) &&& ~~~3#32 =
        (baseAddr + BitVec.ofNat 32 (4 * (off / 4))) &&& ~~~3#32 := by wnf_omega
    rw [this]
  have hLane : ((baseAddr + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by
    wnf_omega
  rw [hWordEq, hLane]
  have hmod : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h, BitVec.extractLsb']

/-- Read back a 32-bit word array from `BioSharedState` whenever `bioMemAgrees` holds on a
`Kraken.Mem 32` satisfying separation predicate `Eq ((words32ToBytes ws).At baseAddr) ⋆ R`. -/
theorem bioMemAgrees_readBioWords_sep {cid : CoreId} {sh : BioSharedState} {dmem : Mem 32}
    {ws : List (BitVec 32)} {baseAddr : BitVec 32} {R : Mem 32 → Prop}
    (hal : baseAddr.toNat % 4 = 0) (hfit : baseAddr.toNat + 4 * ws.length ≤ 0x1000)
    (hag : bioMemAgrees cid sh dmem)
    (hsep : dmem =⋆ Eq ((words32ToBytes ws).At baseAddr) ⋆ R) :
    readBioWords cid sh baseAddr ws.length = ws := by
  have hLoad := Mem.loadBytes_sep (words32ToBytes ws) baseAddr (4 * ws.length) R dmem hsep
    (words32ToBytes_length ws) (by omega)
  have hGetByte : ∀ off (ho : off < 4 * ws.length),
      bioReadByte cid sh (baseAddr + BitVec.ofNat 32 off) =
        ((words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact ho)).toBitVec := by
    intro off ho
    have hMapM : ∀ (l : List Nat) (out : List UInt8),
        (l.map fun i => dmem.get? (baseAddr + BitVec.ofNat 32 i)).mapM id = some out →
        ∃ hlen : out.length = l.length,
        ∀ k (hk : k < l.length),
          dmem.get? (baseAddr + BitVec.ofNat 32 (l[k]'hk)) =
            some (out[k]'(by omega)) := by
      intro l
      induction l with
      | nil =>
        intro out hm
        simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
        subst hm
        exact ⟨rfl, fun _ hk => nomatch hk⟩
      | cons a rest ih =>
        intro out hm
        simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
        rcases hm with ⟨b, hb, bs, hbs, rfl⟩
        obtain ⟨hlen, hrest⟩ := ih bs hbs
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => exact hb
        | succ k' => exact hrest k' (by simpa using hk)
    rw [LeanQbe.T.mem_loadBytes_def] at hLoad
    obtain ⟨_, hGet⟩ := hMapM (List.range (4 * ws.length)) (words32ToBytes ws) hLoad
    have hg := hGet off (by simp [ho])
    simp only [List.getElem_range] at hg
    exact hag _ _ hg
  have hBytesAt : ∀ (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length),
      ((words32ToBytes xs)[4 * i + 3]'(by rw [words32ToBytes_length]; omega)).toBitVec ++
      (((words32ToBytes xs)[4 * i + 2]'(by rw [words32ToBytes_length]; omega)).toBitVec ++
      (((words32ToBytes xs)[4 * i + 1]'(by rw [words32ToBytes_length]; omega)).toBitVec ++
       ((words32ToBytes xs)[4 * i]'(by rw [words32ToBytes_length]; omega)).toBitVec)) = xs[i] := by
    intro xs
    induction xs with
    | nil => intro _ hi; cases hi
    | cons w rest ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append,
          Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ,
          UInt8.toBitVec_ofBitVec]
        exact leBytesToU32_u32ToLEBytes w
      | succ j =>
        simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
        have hj : j < rest.length := by simp at hi; omega
        simpa [Nat.mul_succ, Nat.add_assoc] using ih j hj
  apply List.ext_getElem (by rw [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid sh baseAddr hi]
  let a := baseAddr + BitVec.ofNat 32 (4 * i)
  have haAl : a.toNat % 4 = 0 := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW : bioReadWord32 cid sh a =
      bioReadByte cid sh (a + 3#32) ++
        (bioReadByte cid sh (a + 2#32) ++
          (bioReadByte cid sh (a + 1#32) ++ bioReadByte cid sh a)) := by
    have hSame : ∀ k : Nat, k < 4 →
        bioReadWord32 cid sh (a + BitVec.ofNat 32 k) = bioReadWord32 cid sh a := fun k hk => by
      unfold bioReadWord32 routeAddr
      rw [show (a + BitVec.ofNat 32 k) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
    have hL : ∀ k : Nat, k < 4 → ((a + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k :=
      fun k hk => by wnf_omega
    unfold bioReadByte
    rw [show a + 3#32 = a + BitVec.ofNat 32 3 from rfl,
        show a + 2#32 = a + BitVec.ofNat 32 2 from rfl,
        show a + 1#32 = a + BitVec.ofNat 32 1 from rfl,
        hSame 3 (by omega), hSame 2 (by omega), hSame 1 (by omega),
        hL 3 (by omega), hL 2 (by omega), hL 1 (by omega),
        show (a.extractLsb' 0 2).toNat = 0 by simpa using hL 0 (by omega)]
    exact (leBytesToU32_u32ToLEBytes (bioReadWord32 cid sh a)).symm
  rw [hW]
  have hAdd : ∀ k : Nat, a + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (4 * i + k) :=
    fun k => by
      apply BitVec.eq_of_toNat_eq
      simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  rw [show a + 3#32 = baseAddr + BitVec.ofNat 32 (4 * i + 3) from hAdd 3,
      show a + 2#32 = baseAddr + BitVec.ofNat 32 (4 * i + 2) from hAdd 2,
      show a + 1#32 = baseAddr + BitVec.ofNat 32 (4 * i + 1) from hAdd 1,
      hGetByte (4 * i + 3) (by omega), hGetByte (4 * i + 2) (by omega),
      hGetByte (4 * i + 1) (by omega), hGetByte (4 * i) (by omega)]
  exact hBytesAt ws i hi

/-- `LimbGrind` positional radix-`2^32` evaluation of a 32-bit word array. -/
def evalWords32 (ws : List (BitVec 32)) : Nat :=
  evalRadix (2 ^ 32) (ws.map BitVec.toNat)

@[grind =] theorem evalWords32_nil : evalWords32 [] = 0 := rfl

@[grind =] theorem evalWords32_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    evalWords32 (w :: ws) = w.toNat + 2 ^ 32 * evalWords32 ws := rfl

theorem evalWords32_append (xs ys : List (BitVec 32)) :
    evalWords32 (xs ++ ys) = evalWords32 xs + 2 ^ (32 * xs.length) * evalWords32 ys := by
  simp only [evalWords32, List.map_append, evalRadix_append, List.length_map, radixPow_two_pow]

theorem evalWords32_radixBound (ws : List (BitVec 32)) :
    RadixBound ws.length (2 ^ 32) (ws.map BitVec.toNat) :=
  ⟨by simp, fun x hx => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact w.isLt⟩

theorem evalWords32_lt_pow (ws : List (BitVec 32)) :
    evalWords32 ws < 2 ^ (32 * ws.length) := by
  have h := evalRadix_lt_radixPow (evalWords32_radixBound ws)
  rwa [radixPow_two_pow] at h

theorem evalWords32_8_lt {ws : List (BitVec 32)} (hlen : ws.length = 8) :
    evalWords32 ws < 2 ^ 256 := by
  simpa [hlen] using evalWords32_lt_pow ws

/-- RV32I carry-producing 32-bit addition (`add s, a, b; sltu c, s, a`):
exact `LimbGrind`-compatible identity `s.toNat + 2^32 * c.toNat = a.toNat + b.toNat`. -/
theorem u32_add_carry_spec (a b : BitVec 32) :
    let s := a + b
    let c : BitVec 32 := if s.ult a then 1#32 else 0#32
    s.toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat ∧ c.toNat ≤ 1 := by
  dsimp only
  have ha : a.toNat < 4294967296 := a.isLt
  have hb : b.toNat < 4294967296 := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := BitVec.toNat_add a b
  by_cases h : (a + b).ult a = true
  · rw [ite_eq_left h]
    have hlt : (a + b).toNat < a.toNat := by simpa [BitVec.ult] using h
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right h]
    have hge : a.toNat ≤ (a + b).toNat := by
      have : ¬ (a + b).toNat < a.toNat := by simpa [BitVec.ult] using h
      omega
    simp only [BitVec.toNat_ofNat]
    omega

/-- RV32I 32-bit add-with-carry (`t := a+b`, `c1 := sltu t a`, `s := t+cin`, `c2 := sltu s t`,
`cout := c1+c2`): exact identity `s.toNat + 2^32 * cout.toNat = a.toNat + b.toNat + cin.toNat`
and `cout.toNat ≤ 1`. -/
theorem u32_adc_carry_spec (a b cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    let t := a + b
    let c1 : BitVec 32 := if t.ult a then 1#32 else 0#32
    let s := t + cin
    let c2 : BitVec 32 := if s.ult t then 1#32 else 0#32
    let cout := c1 + c2
    s.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat ∧ cout.toNat ≤ 1 := by
  have ⟨h1, hc1⟩ := u32_add_carry_spec a b
  have ⟨h2, hc2⟩ := u32_add_carry_spec (a + b) cin
  dsimp only at h1 h2 hc1 hc2 ⊢
  have hsum : (if (a + b).ult a then 1#32 else 0#32).toNat +
      (if (a + b + cin).ult (a + b) then 1#32 else 0#32).toNat ≤ 1 := by
    have ha := a.isLt
    have hb := b.isLt
    have ht := (a + b).isLt
    have hs := (a + b + cin).isLt
    omega
  have hcout : ((if (a + b).ult a then 1#32 else 0#32) +
      (if (a + b + cin).ult (a + b) then 1#32 else 0#32)).toNat =
      (if (a + b).ult a then 1#32 else 0#32).toNat +
      (if (a + b + cin).ult (a + b) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hcout]
  omega

/-- RV32I borrow-producing 32-bit subtraction (`sub d, a, b; sltu bor, a, b`):
exact identity `d.toNat + b.toNat = a.toNat + 2^32 * bor.toNat`. -/
theorem u32_sub_borrow_spec (a b : BitVec 32) :
    let d := a - b
    let bor : BitVec 32 := if a.ult b then 1#32 else 0#32
    d.toNat + b.toNat = a.toNat + 2 ^ 32 * bor.toNat ∧ bor.toNat ≤ 1 := by
  dsimp only
  have ha : a.toNat < 4294967296 := a.isLt
  have hb : b.toNat < 4294967296 := b.isLt
  have hsub : (a - b).toNat = (4294967296 - b.toNat + a.toNat) % 4294967296 := BitVec.toNat_sub a b
  by_cases h : a.ult b = true
  · rw [ite_eq_left h]
    have hlt : a.toNat < b.toNat := by simpa [BitVec.ult] using h
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right h]
    have hge : b.toNat ≤ a.toNat := by
      have : ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h
      omega
    simp only [BitVec.toNat_ofNat]
    omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
