/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataEd25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure `BioIsa.stepCore` Symbolic Stepper & Hardware Lift Engine (`Ed25519_1Bio.BioStepper`)

Zero-Kraken-TCB, zero-simp-bomb execution engine directly over `BioIsa.stepCore` for linked
Baochip-1x BIO RV32IMC + Zmmul + `{x16..x19, x26, x27, x31}` firmware binaries:
1. **`BioCoreExec`**: pure multi-step `BioIsa.stepCore` execution relation recording the exact
   step count, exact PC trace (`pcs`, yielding uniform-PC / fixed-step-count CT), arbitrary
   per-step environments (`envs`), and `StepPrecondStream` at every step.
2. **Direct lifts (ZERO Kraken in theorem types):**
   - `BioCoreExecPure.to_bioCoreSteps` & `BioCoreExec.to_bioCoreRunEnvs`,
   - `BioCoreExec.to_bioSystemSteps` (`BioIsa.System.BioSystemSteps`),
   - `qPicoRv32_of_bioCoreExec_family` (`CoreRefines.qPicoRv32_refines_bioCoreSteps_stream`).
3. **Compact `FastOp` / `FastState` abstraction**: handles all RV32IMC + Zmmul ALU/shift/branch/
   jump/word-SRAM/FIFO/clock/trap instructions in `ed25519_1core` and `ed25519_4core_scalar_s`
   with a single sound 1-step reduction (`bioCoreExec_step_of_fastOp`) and straight-line block
   executor (`bioCoreExecPure_of_fastBlock`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

/-! ## 1. Pure `BioCoreExec` Relation & Lifts (`BioCoreSteps`, `BioSystem`, `qPicoRv32`) -/

/-- Pure multi-step `BioIsa.stepCore` execution relation recording exact PC trace `pcs`,
exact per-step environment list `envs`, and `StepPrecondStream` at every step. -/
inductive BioCoreExec (cid : CoreId) :
    List (BitVec 32) → BioCoreState → BioSharedState →
    BioCoreState → BioSharedState → List BioCoreEnv → Prop where
  | nil (c : BioCoreState) (sh : BioSharedState) :
      BioCoreExec cid [] c sh c sh []
  | step {pcs : List (BitVec 32)} {c c₁ c₂ : BioCoreState}
      {sh sh₁ sh₂ : BioSharedState} {env : BioCoreEnv} {envs : List BioCoreEnv} :
      (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) →
      stepCore cid c sh env = (c₁, sh₁, .stepped) →
      BioCoreExec cid pcs c₁ sh₁ c₂ sh₂ envs →
      BioCoreExec cid (c.pc :: pcs) c sh c₂ sh₂ (env :: envs)
  | trapStep {c c₁ : BioCoreState} {sh sh₁ : BioSharedState} {env : BioCoreEnv} :
      (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) →
      stepCore cid c sh env = (c₁, sh₁, .trapped) →
      BioCoreExec cid [c.pc] c sh c₁ sh₁ [env]

/-- Step-only execution predicate (no trap step), allowing arbitrary right-composition. -/
inductive BioCoreExecPure (cid : CoreId) :
    List (BitVec 32) → BioCoreState → BioSharedState →
    BioCoreState → BioSharedState → List BioCoreEnv → Prop where
  | nil (c : BioCoreState) (sh : BioSharedState) :
      BioCoreExecPure cid [] c sh c sh []
  | step {pcs : List (BitVec 32)} {c c₁ c₂ : BioCoreState}
      {sh sh₁ sh₂ : BioSharedState} {env : BioCoreEnv} {envs : List BioCoreEnv} :
      (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) →
      stepCore cid c sh env = (c₁, sh₁, .stepped) →
      BioCoreExecPure cid pcs c₁ sh₁ c₂ sh₂ envs →
      BioCoreExecPure cid (c.pc :: pcs) c sh c₂ sh₂ (env :: envs)

theorem BioCoreExecPure.toExec {cid pcs c sh c' sh' envs}
    (h : BioCoreExecPure cid pcs c sh c' sh' envs) :
    BioCoreExec cid pcs c sh c' sh' envs := by
  induction h with
  | nil c sh => exact .nil c sh
  | step hpre hst _ ih => exact .step hpre hst ih

theorem BioCoreExecPure.trans {cid pcs₁ pcs₂ c₀ sh₀ c₁ sh₁ c₂ sh₂ envs₁ envs₂}
    (h1 : BioCoreExecPure cid pcs₁ c₀ sh₀ c₁ sh₁ envs₁)
    (h2 : BioCoreExecPure cid pcs₂ c₁ sh₁ c₂ sh₂ envs₂) :
    BioCoreExecPure cid (pcs₁ ++ pcs₂) c₀ sh₀ c₂ sh₂ (envs₁ ++ envs₂) := by
  induction h1 with
  | nil => exact h2
  | step hpre hst _ ih => exact .step hpre hst (ih h2)

theorem BioCoreExecPure.transExec {cid pcs₁ pcs₂ c₀ sh₀ c₁ sh₁ c₂ sh₂ envs₁ envs₂}
    (h1 : BioCoreExecPure cid pcs₁ c₀ sh₀ c₁ sh₁ envs₁)
    (h2 : BioCoreExec cid pcs₂ c₁ sh₁ c₂ sh₂ envs₂) :
    BioCoreExec cid (pcs₁ ++ pcs₂) c₀ sh₀ c₂ sh₂ (envs₁ ++ envs₂) := by
  induction h1 with
  | nil => exact h2
  | step hpre hst _ ih => exact .step hpre hst (ih h2)

theorem BioCoreExecPure.len_eq {cid pcs c sh c' sh' envs}
    (h : BioCoreExecPure cid pcs c sh c' sh' envs) :
    envs.length = pcs.length := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => simp [ih]

theorem BioCoreExec.len_eq {cid pcs c sh c' sh' envs}
    (h : BioCoreExec cid pcs c sh c' sh' envs) :
    envs.length = pcs.length := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => simp [ih]
  | trapStep _ _ => rfl

theorem BioCoreExecPure.to_bioCoreSteps {cid pcs c sh c' sh' envs}
    (h : BioCoreExecPure cid pcs c sh c' sh' envs) :
    BioCoreSteps cid pcs.length c sh c' sh' := by
  induction h with
  | nil c sh => exact .zero c sh
  | step _ hst _ ih => exact .step _ hst ih

theorem BioCoreExec.to_bioCoreRunEnvs {cid pcs c sh c' sh' envs}
    (h : BioCoreExec cid pcs c sh c' sh' envs) :
    bioCoreRunEnvs cid c sh envs = (c', sh') := by
  induction h with
  | nil => rfl
  | step _ hst _ ih =>
    dsimp only [bioCoreRunEnvs]
    rw [hst]
    exact ih
  | trapStep _ hst =>
    dsimp only [bioCoreRunEnvs]
    rw [hst]

theorem BioCoreExec.to_bioCoreSteps_fn {cid pcs c sh c' sh' envs}
    (h : BioCoreExec cid pcs c sh c' sh' envs) :
    bioCoreSteps cid c sh envs = (c', sh') := by
  induction h with
  | nil => rfl
  | step _ hst _ ih =>
    dsimp only [bioCoreSteps]
    rw [hst]
    exact ih
  | trapStep _ hst =>
    dsimp only [bioCoreSteps]
    rw [hst]

/-- Lift `BioCoreExec` directly to four-core `BioSystemSteps` on any enabled core `cid`. -/
theorem BioCoreExec.to_bioSystemSteps {cid pcs c sh c' sh' envs}
    (h : BioCoreExec cid pcs c sh c' sh' envs)
    (sys₀ : BioSystem) (hen : sys₀.coreEnabled.get cid = true)
    (hc : sys₀.cores.get cid = c) (hsh : sys₀.shared = sh)
    (hqu : ∀ e ∈ envs, e.quantum = false) :
    BioSystemSteps (envs.map fun e => .coreStep cid e.clkCount) sys₀
      { sys₀ with cores := sys₀.cores.set cid c', shared := sh' } := by
  induction h generalizing sys₀ with
  | nil c sh =>
    simp only [List.map_nil]
    have hset : sys₀.cores.set cid c = sys₀.cores := by
      rw [← hc]
      rcases cid with ⟨n, hn⟩
      cases sys₀.cores
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have heq : ({ sys₀ with cores := sys₀.cores.set cid c, shared := sh } : BioSystem) = sys₀ := by
      cases sys₀
      simp_all
    rw [heq]
    exact .nil sys₀
  | @step pcs c c₁ c₂ sh sh₁ sh₂ env rest _ hst _ ih =>
    have hq0 : env.quantum = false := hqu env (by simp)
    have henv : (⟨false, env.clkCount⟩ : BioCoreEnv) = env := by
      cases env
      simp_all
    let sys₁ : BioSystem := { sys₀ with cores := sys₀.cores.set cid c₁, shared := sh₁ }
    have hstep : (stepSystem sys₀ (.coreStep cid env.clkCount)).1 = sys₁ := by
      dsimp only [stepSystem, sys₁]
      rw [hen, Bool.not_true, hc, hsh, henv, hst]
      rfl
    have ih' := ih sys₁ hen (Vec4.get_set_same _ _ _) rfl (fun e he => hqu e (by simp [he]))
    have hset2 : sys₁.cores.set cid c₂ = sys₀.cores.set cid c₂ := by
      dsimp only [sys₁]
      rcases cid with ⟨n, hn⟩
      cases sys₀.cores
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    simp only [List.map_cons]
    refine .cons hstep ?_
    simpa [sys₁, hset2] using ih'
  | @trapStep c c₁ sh sh₁ env _ hst =>
    have hq0 : env.quantum = false := hqu env (by simp)
    have henv : (⟨false, env.clkCount⟩ : BioCoreEnv) = env := by
      cases env
      simp_all
    let sys₁ : BioSystem := { sys₀ with cores := sys₀.cores.set cid c₁, shared := sh₁ }
    have hstep : (stepSystem sys₀ (.coreStep cid env.clkCount)).1 = sys₁ := by
      dsimp only [stepSystem, sys₁]
      rw [hen, Bool.not_true, hc, hsh, henv, hst]
      rfl
    exact .cons hstep (.nil sys₁)

private theorem bioCoreSteps_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    bioCoreSteps cid c sh (e1 ++ e2) =
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    dsimp only [List.cons_append, bioCoreSteps]
    exact ih _ _

private theorem bioCoreExec_stepPrecond_at {cid pcs c sh c' sh' envs}
    (h : BioCoreExec cid pcs c sh c' sh' envs) :
    ∀ (k : Nat) (_hk : k < envs.length) (e : BioCoreEnv),
      let (ck, shk) := bioCoreSteps cid c sh (envs.take k)
      StepPrecondStream cid ck shk e := by
  induction h with
  | nil =>
    intro k hk
    cases hk
  | step hpre hst _ ih =>
    intro k hk e
    cases k with
    | zero => exact hpre e
    | succ m =>
      dsimp only [List.take_succ_cons, bioCoreSteps]
      rw [hst]
      exact ih m (Nat.lt_of_succ_lt_succ hk) e
  | trapStep hpre _ =>
    intro k hk e
    cases k with
    | zero => exact hpre e
    | succ m => simp at hk

private theorem bioCoreExec_trapped_end {cid pcs c sh c' sh' envs}
    (_ : BioCoreExec cid pcs c sh c' sh' envs) (ht : c'.trapped = true) :
    ∀ e : BioCoreEnv, StepPrecondStream cid c' sh' e ∧
      stepCore cid c' sh' e = (c', sh', .blocked .trapped) := by
  intro e
  refine ⟨?_, stepCore_trapped_idempotent cid c' sh' e ht⟩
  unfold StepPrecondStream StepPrecond
  simp [ht]

/-- **Universal Quartz `qPicoRv32` Lift (`qPicoRv32_of_bioCoreExec_family`):**
Given a family of `BioCoreExec` proofs over arbitrary environment lists `envs` of length `N`
ending in a trapped state, lifts directly to `CoreRefines.qPicoRv32_refines_bioCoreSteps_stream`
for ANY streaming `envs : Nat → BioCoreEnv` and `BusLive readys`. -/
theorem qPicoRv32_of_bioCoreExec_family
    {cid : CoreId} {N : Nat} {pcs : List (BitVec 32)}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {fCore : List BioCoreEnv → BioCoreState} {fShared : List BioCoreEnv → BioSharedState}
    (hexec : ∀ envs : List BioCoreEnv, envs.length = N →
      BioCoreExec cid pcs core₀ shared₀ (fCore envs) (fShared envs) envs ∧
      (fCore envs).trapped = true)
    (q : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core₀ shared₀) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ N ∧
      stepEnvs.length = N ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream cid q shared₀ envs readys t0 K = (q', fShared stepEnvs) ∧
      CoreBoundaryRel cid q' (fCore stepEnvs) (fShared stepEnvs) := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List BioCoreEnv),
      k ≤ N ∧ pre.length = k ∧ bioCoreSteps cid core₀ shared₀ pre = (c, sh)
  have hInv0 : Inv core₀ shared₀ := ⟨0, [], Nat.zero_le _, rfl, rfl⟩
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreLen, hpreRun⟩
    by_cases hlt : k < N
    · let full := pre ++ List.replicate (N - k) ({} : BioCoreEnv)
      have hfullLen : full.length = N := by
        simp [full, hpreLen]
        omega
      have ⟨he, _⟩ := hexec full hfullLen
      have htake : full.take k = pre := by
        simp [full, ← hpreLen]
      have hsp := bioCoreExec_stepPrecond_at he k (by omega) (envs t)
      rw [htake, hpreRun] at hsp
      exact hsp
    · have hN : pre.length = N := by omega
      have ⟨he, htr⟩ := hexec pre hN
      have hrun := he.to_bioCoreSteps_fn
      rw [hpreRun] at hrun
      cases hrun
      exact (bioCoreExec_trapped_end he htr (envs t)).1
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨k, pre, hkLe, hpreLen, hpreRun⟩
    dsimp only
    let stepEnv : BioCoreEnv :=
      { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : k < N
    · refine ⟨k + 1, pre ++ [stepEnv], by omega, by simp [hpreLen], ?_⟩
      rw [bioCoreSteps_append, hpreRun]
      rfl
    · have hN : pre.length = N := by omega
      have ⟨he, htr⟩ := hexec pre hN
      have hrun := he.to_bioCoreSteps_fn
      rw [hpreRun] at hrun
      cases hrun
      have hst := (bioCoreExec_trapped_end he htr stepEnv).2
      rw [hst]
      exact ⟨N, pre, Nat.le_refl _, hN, hpreRun⟩
  obtain ⟨K, stepEnvs, q', hK, hsLen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q core₀ shared₀ envs readys t0 N hlive hrel
      Inv hInv0 hInvPre hInvNext
  have ⟨he, _⟩ := hexec stepEnvs hsLen
  have hfn := he.to_bioCoreSteps_fn
  rw [hfn] at hrun hrel'
  exact ⟨K, stepEnvs, q', hK, hsLen, halign, hrun, hrel'⟩

/-! ## 2. Image Loading & Fetch Lemmas (Aligned + Halfword-Aligned RV32IMC) -/

/-- Exact 32-bit word image of a `BioCryptoImage` (`.text` words followed by `.rodata` words). -/
def bioImgWords (img : BioCryptoImage) : List (BitVec 32) :=
  bioHalfwordsToWords img.textHalfwords ++ img.rodataWords

/-- Predicate asserting core `cid`'s local 4 KiB SRAM matches `img` on words
`[0, img.imageBytes/4)`. -/
def BioImageLoaded (cid : CoreId) (shared : BioSharedState) (img : BioCryptoImage) : Prop :=
  ∀ i : Nat, i < img.imageBytes / 4 →
    (shared.imems.get cid).readWord (BitVec.ofNat 10 i) = (bioImgWords img).getD i 0#32

/-- Fetch one 16-bit halfword from `img`'s word list at even byte offset `off`. -/
def imgHalfAt (ws : List (BitVec 32)) (off : Nat) : BitVec 16 :=
  let w := ws.getD (off / 4) 0#32
  if (off / 2) % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

/-- Fetch one 32-bit instruction word from `img`'s word list at even byte offset `off`. -/
def imgWord32At (ws : List (BitVec 32)) (off : Nat) : BitVec 32 :=
  imgHalfAt ws (off + 2) ++ imgHalfAt ws off

/-- Raw latched word presented to `picoDecodeAll` at even byte offset `off`. -/
def imgLatchedAt (ws : List (BitVec 32)) (off : Nat) : BitVec 32 :=
  let lo16 := imgHalfAt ws off
  if ((off / 2) % 2 == 1) && (lo16.extractLsb' 0 2 != 3#2) then 0#16 ++ lo16 else imgWord32At ws off

theorem bioReadWord32_local_of_lt (cid : CoreId) (sh : BioSharedState) (a : BitVec 32)
    (hlt : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]

theorem bioReadWord32_img (cid : CoreId) (sh : BioSharedState) (img : BioCryptoImage)
    (hload : BioImageLoaded cid sh img) (off : Nat) (hlt : off / 4 < img.imageBytes / 4)
    (h4k : img.imageBytes ≤ 0x1000) :
    bioReadWord32 cid sh (BitVec.ofNat 32 off) = (bioImgWords img).getD (off / 4) 0#32 := by
  have hoff : (BitVec.ofNat 32 off).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]
    omega
  rw [bioReadWord32_local_of_lt cid sh _ hoff]
  have hidx : (BitVec.ofNat 32 off).extractLsb' 2 10 = BitVec.ofNat 10 (off / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hidx]
  exact hload (off / 4) hlt

theorem bioReadHalf_img (cid : CoreId) (sh : BioSharedState) (img : BioCryptoImage)
    (hload : BioImageLoaded cid sh img) (off : Nat)
    (hlt : off / 4 < img.imageBytes / 4) (h4k : img.imageBytes ≤ 0x1000) :
    bioReadHalf cid sh (BitVec.ofNat 32 off) = imgHalfAt (bioImgWords img) off := by
  unfold bioReadHalf imgHalfAt
  rw [bioReadWord32_img cid sh img hload off hlt h4k]
  have hoff32 : off < 2 ^ 32 := by omega
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = ((off / 2) % 2 == 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt hoff32]
    cases h : (off / 2) % 2 with
    | zero => rfl
    | succ k =>
      have : k = 0 := by omega
      subst this
      rfl
  rw [hb1]

theorem bioFetchHalf_img (cid : CoreId) (sh : BioSharedState) (img : BioCryptoImage)
    (hload : BioImageLoaded cid sh img) (off : Nat)
    (hlt : off / 4 < img.imageBytes / 4) (h4k : img.imageBytes ≤ 0x1000) :
    bioFetchHalf cid sh (BitVec.ofNat 32 off) = imgHalfAt (bioImgWords img) off :=
  bioReadHalf_img cid sh img hload off hlt h4k

theorem bioFetchWord32_img (cid : CoreId) (sh : BioSharedState) (img : BioCryptoImage)
    (hload : BioImageLoaded cid sh img) (off : Nat)
    (hlt1 : off / 4 < img.imageBytes / 4) (hlt2 : (off + 2) / 4 < img.imageBytes / 4)
    (h4k : img.imageBytes ≤ 0x1000) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 off) = imgWord32At (bioImgWords img) off := by
  unfold bioFetchWord32 imgWord32At
  have hadd : BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off + 2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  rw [hadd,
    bioReadHalf_img cid sh img hload off hlt1 h4k,
    bioReadHalf_img cid sh img hload (off + 2) hlt2 h4k]

theorem picoLatchedWord_img (cid : CoreId) (sh : BioSharedState) (img : BioCryptoImage)
    (hload : BioImageLoaded cid sh img) (off : Nat)
    (hlt1 : off / 4 < img.imageBytes / 4) (hlt2 : (off + 2) / 4 < img.imageBytes / 4)
    (h4k : img.imageBytes ≤ 0x1000) :
    picoLatchedWord cid sh (BitVec.ofNat 32 off) = imgLatchedAt (bioImgWords img) off := by
  unfold picoLatchedWord imgLatchedAt
  rw [bioFetchHalf_img cid sh img hload off hlt1 h4k,
      bioFetchWord32_img cid sh img hload off hlt1 hlt2 h4k]
  have hoff32 : off < 2 ^ 32 := by omega
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = ((off / 2) % 2 == 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt hoff32]
    cases h : (off / 2) % 2 with
    | zero => rfl
    | succ k =>
      have : k = 0 := by omega
      subst this
      rfl
  rw [hb1]
  rfl

/-! ## 3. Compact `SReg`, `FastOp`, and `FastState` Abstraction -/

/-- Architectural register set used by pure compute + scratch instructions (`x0..x15, x26, x27`). -/
inductive SReg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x26 | x27
  deriving Repr, BEq, DecidableEq

instance : LawfulBEq SReg where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)
  rfl {a} := by
    cases a <;> rfl

def SReg.toReg : SReg → Reg
  | .x0 => .x0 | .x1 => .x1 | .x2 => .x2 | .x3 => .x3
  | .x4 => .x4 | .x5 => .x5 | .x6 => .x6 | .x7 => .x7
  | .x8 => .x8 | .x9 => .x9 | .x10 => .x10 | .x11 => .x11
  | .x12 => .x12 | .x13 => .x13 | .x14 => .x14 | .x15 => .x15
  | .x26 => .x26 | .x27 => .x27

def SReg.ofReg? : Reg → Option SReg
  | .x0 => some .x0 | .x1 => some .x1 | .x2 => some .x2 | .x3 => some .x3
  | .x4 => some .x4 | .x5 => some .x5 | .x6 => some .x6 | .x7 => some .x7
  | .x8 => some .x8 | .x9 => some .x9 | .x10 => some .x10 | .x11 => some .x11
  | .x12 => some .x12 | .x13 => some .x13 | .x14 => some .x14 | .x15 => some .x15
  | .x26 => some .x26 | .x27 => some .x27
  | _ => none

def regToFifo? : Reg → Option FifoId
  | .x16 => some ⟨0, by decide⟩
  | .x17 => some ⟨1, by decide⟩
  | .x18 => some ⟨2, by decide⟩
  | .x19 => some ⟨3, by decide⟩
  | _ => none

/-- Compact instruction AST covering every instruction in `ed25519_1core` and
`ed25519_4core_scalar_s`. -/
inductive FastOp where
  | add    (rd rs1 rs2 : SReg)
  | sub    (rd rs1 rs2 : SReg)
  | and_   (rd rs1 rs2 : SReg)
  | or_    (rd rs1 rs2 : SReg)
  | xor_   (rd rs1 rs2 : SReg)
  | sltu   (rd rs1 rs2 : SReg)
  | mul    (rd rs1 rs2 : SReg)
  | mulh   (rd rs1 rs2 : SReg)
  | mulhsu (rd rs1 rs2 : SReg)
  | mulhu  (rd rs1 rs2 : SReg)
  | addi   (rd rs1 : SReg) (imm : BitVec 32)
  | andi   (rd rs1 : SReg) (imm : BitVec 32)
  | xori   (rd rs1 : SReg) (imm : BitVec 32)
  | sltiu  (rd rs1 : SReg) (imm : BitVec 32)
  | slli   (rd rs1 : SReg) (sh : Nat)
  | srli   (rd rs1 : SReg) (sh : Nat)
  | srai   (rd rs1 : SReg) (sh : Nat)
  | lui    (rd : SReg) (imm : BitVec 32)
  | lw     (rd rs1 : SReg) (off : BitVec 32)
  | sw     (rs2 rs1 : SReg) (off : BitVec 32)
  | jal    (rd : SReg) (off : BitVec 32)
  | jalr   (rd rs1 : SReg) (off : BitVec 32)
  | beq    (rs1 rs2 : SReg) (off : BitVec 32)
  | bne    (rs1 rs2 : SReg) (off : BitVec 32)
  | bge    (rs1 rs2 : SReg) (off : BitVec 32)
  | bltu   (rs1 rs2 : SReg) (off : BitVec 32)
  | fifoPop  (rd : SReg) (fid : FifoId)
  | fifoPush (fid : FifoId) (rs : SReg)
  | readClk  (rd : SReg)
  | pushClk  (fid : FifoId)
  deriving Repr, BEq, DecidableEq

/-- Translate a decoded `Kraken.RISCV.Operation` to `FastOp`. -/
def opToFastOp : Operation → Option FastOp
  | .ADD rd r1 r2 =>
    match SReg.ofReg? rd, SReg.ofReg? r1, SReg.ofReg? r2 with
    | some d, some s1, some s2 => some (.add d s1 s2)
    | some d, some .x0, none =>
      if r2 == .x31 then some (.readClk d)
      else (regToFifo? r2).map fun fid => .fifoPop d fid
    | none, some .x0, some s2 =>
      (regToFifo? rd).map fun fid => .fifoPush fid s2
    | none, some .x0, none =>
      if r2 == .x31 then (regToFifo? rd).map fun fid => .pushClk fid
      else none
    | _, _, _ => none
  | .SUB rd r1 r2 => do return .sub (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .AND rd r1 r2 => do return .and_ (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .OR  rd r1 r2 => do return .or_ (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .XOR rd r1 r2 => do return .xor_ (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .SLTU rd r1 r2 => do return .sltu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MUL rd r1 r2 => do return .mul (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MULH rd r1 r2 => do return .mulh (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MULHSU rd r1 r2 => do return .mulhsu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MULHU rd r1 r2 => do return .mulhu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .ADDI rd r1 (.int64 i) =>
    if i == 0 then
      match SReg.ofReg? rd, SReg.ofReg? r1 with
      | some d, some s => some (.addi d s 0#32)
      | some d, none =>
        if r1 == .x31 then some (.readClk d)
        else (regToFifo? r1).map fun fid => .fifoPop d fid
      | none, some s => (regToFifo? rd).map fun fid => .fifoPush fid s
      | none, none =>
        if r1 == .x31 then (regToFifo? rd).map fun fid => .pushClk fid
        else none
    else do
      return .addi (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .ANDI rd r1 (.int64 i) => do
      return .andi (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .XORI rd r1 (.int64 i) => do
      return .xori (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .SLTIU rd r1 (.int64 i) => do
      return .sltiu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .SLLI rd r1 sh =>
      if sh < 32 then do return .slli (← SReg.ofReg? rd) (← SReg.ofReg? r1) sh else none
  | .SRLI rd r1 sh =>
      if sh < 32 then do return .srli (← SReg.ofReg? rd) (← SReg.ofReg? r1) sh else none
  | .SRAI rd r1 sh =>
      if sh < 32 then do return .srai (← SReg.ofReg? rd) (← SReg.ofReg? r1) sh else none
  | .LUI rd (.int64 i) => do
      return .lui (← SReg.ofReg? rd) (i.toBitVec.setWidth 32)
  | .LW rd ⟨r1, .int64 i⟩ => do
      return .lw (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .SW r2 ⟨r1, .int64 i⟩ => do
      return .sw (← SReg.ofReg? r2) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .JAL rd (.int64 i) => do
      return .jal (← SReg.ofReg? rd) (i.toBitVec.setWidth 32)
  | .JALR rd r1 (.int64 i) => do
      return .jalr (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .BEQ r1 r2 (.int64 i) => do
      return .beq (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | .BNE r1 r2 (.int64 i) => do
      return .bne (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | .BGE r1 r2 (.int64 i) => do
      return .bge (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | .BLTU r1 r2 (.int64 i) => do
      return .bltu (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | _ => none

/-- Pure flat execution state for fast symbolic evaluation without `WordMem.entries` lookup chains.
-/
structure FastState where
  pc   : BitVec 32
  regs : BioRegs
  x26  : BitVec 32
  x27  : BitVec 32
  mem  : BitVec 10 → BitVec 32
  f0   : BioFifo
  f1   : BioFifo
  f2   : BioFifo
  f3   : BioFifo

def FastState.getR (fs : FastState) : SReg → BitVec 32
  | .x26 => fs.x26
  | .x27 => fs.x27
  | r => fs.regs.get r.toReg

def FastState.setR (fs : FastState) (r : SReg) (v : BitVec 32) : FastState :=
  match r with
  | .x0 => fs
  | .x26 => { fs with x26 := v }
  | .x27 => { fs with x27 := v }
  | _ => { fs with regs := fs.regs.set r.toReg v }

def FastState.getFifo (fs : FastState) (fid : FifoId) : BioFifo :=
  match fid.val with
  | 0 => fs.f0
  | 1 => fs.f1
  | 2 => fs.f2
  | _ => fs.f3

def FastState.setFifo (fs : FastState) (fid : FifoId) (f : BioFifo) : FastState :=
  match fid.val with
  | 0 => { fs with f0 := f }
  | 1 => { fs with f1 := f }
  | 2 => { fs with f2 := f }
  | _ => { fs with f3 := f }

def FastState.writeMem (fs : FastState) (widx : BitVec 10) (v : BitVec 32) : FastState :=
  { fs with mem := fun a => if a == widx then v else fs.mem a }

/-- Execute one `FastOp` on `FastState` (matching `BioIsa.stepCore` verbatim). -/
def execFastOp (cid : CoreId) (env : BioCoreEnv) (op : FastOp) (sz : Nat)
    (fs : FastState) : FastState :=
  let nextPc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32
  let setPC (s : FastState) (p : BitVec 32) := { s with pc := p }
  match op with
  | .add rd r1 r2 => setPC (fs.setR rd (fs.getR r1 + fs.getR r2)) nextPc
  | .sub rd r1 r2 => setPC (fs.setR rd (fs.getR r1 - fs.getR r2)) nextPc
  | .and_ rd r1 r2 => setPC (fs.setR rd (fs.getR r1 &&& fs.getR r2)) nextPc
  | .or_ rd r1 r2 => setPC (fs.setR rd (fs.getR r1 ||| fs.getR r2)) nextPc
  | .xor_ rd r1 r2 => setPC (fs.setR rd (fs.getR r1 ^^^ fs.getR r2)) nextPc
  | .sltu rd r1 r2 =>
      setPC (fs.setR rd (if fs.getR r1 < fs.getR r2 then 1#32 else 0#32)) nextPc
  | .mul rd r1 r2 => setPC (fs.setR rd (fs.getR r1 * fs.getR r2)) nextPc
  | .mulh rd r1 r2 => setPC (fs.setR rd (rvMulh (fs.getR r1) (fs.getR r2))) nextPc
  | .mulhsu rd r1 r2 => setPC (fs.setR rd (rvMulhsu (fs.getR r1) (fs.getR r2))) nextPc
  | .mulhu rd r1 r2 => setPC (fs.setR rd (rvMulhu (fs.getR r1) (fs.getR r2))) nextPc
  | .addi rd r1 imm => setPC (fs.setR rd (fs.getR r1 + imm)) nextPc
  | .andi rd r1 imm => setPC (fs.setR rd (fs.getR r1 &&& imm)) nextPc
  | .xori rd r1 imm => setPC (fs.setR rd (fs.getR r1 ^^^ imm)) nextPc
  | .sltiu rd r1 imm =>
      setPC (fs.setR rd (if fs.getR r1 < imm then 1#32 else 0#32)) nextPc
  | .slli rd r1 sh => setPC (fs.setR rd (fs.getR r1 <<< sh)) nextPc
  | .srli rd r1 sh => setPC (fs.setR rd (fs.getR r1 >>> sh)) nextPc
  | .srai rd r1 sh => setPC (fs.setR rd (BitVec.sshiftRight (fs.getR r1) sh)) nextPc
  | .lui rd imm => setPC (fs.setR rd (imm <<< 12)) nextPc
  | .lw rd r1 off =>
      let addr := fs.getR r1 + off
      setPC (fs.setR rd (fs.mem (addr.extractLsb' 2 10))) nextPc
  | .sw r2 r1 off =>
      let addr := fs.getR r1 + off
      setPC (fs.writeMem (addr.extractLsb' 2 10) (fs.getR r2)) nextPc
  | .jal rd off =>
      setPC (fs.setR rd nextPc) ((fs.pc + off) &&& ~~~1#32)
  | .jalr rd r1 off =>
      let tgt := (fs.getR r1 + off) &&& ~~~1#32
      setPC (fs.setR rd nextPc) tgt
  | .beq r1 r2 off =>
      let tgt := if fs.getR r1 == fs.getR r2 then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .bne r1 r2 off =>
      let tgt := if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .bge r1 r2 off =>
      let tgt := if !(fs.getR r1).slt (fs.getR r2) then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .bltu r1 r2 off =>
      let tgt := if fs.getR r1 < fs.getR r2 then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .fifoPop rd fid =>
      let (v, f') := (fs.getFifo fid).pop
      setPC ((fs.setFifo fid f').setR rd v) nextPc
  | .fifoPush fid rs =>
      let f' := (fs.getFifo fid).push (fs.getR rs)
      setPC (fs.setFifo fid f') nextPc
  | .readClk rd =>
      let clkId := (BitVec.ofNat 2 cid.val) ++ env.clkCount
      setPC (fs.setR rd clkId) nextPc
  | .pushClk fid =>
      let clkId := (BitVec.ofNat 2 cid.val) ++ env.clkCount
      let f' := (fs.getFifo fid).push clkId
      setPC (fs.setFifo fid f') nextPc

/-- Architectural coupling between `(BioCoreState, BioSharedState)` and `FastState`. -/
structure FastRel (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) (fs : FastState) :
    Prop where
  notTrapped : c.trapped = false
  noPending  : c.pendingWb = none
  pcEven     : fs.pc.getLsbD 0 = false
  pcEq       : c.pc = fs.pc
  regsEq     : c.regs = fs.regs
  x26Eq      : c.gpioMask = fs.x26
  x27Eq      : c.eventMask = fs.x27
  memEq      : ∀ a : BitVec 10, (sh.imems.get cid).readWord a = fs.mem a
  fifosEq    : sh.fifos = ⟨fs.f0, fs.f1, fs.f2, fs.f3⟩

/-- Runtime readiness side-condition for `FastOp` (aligned local SRAM, stack bounds, FIFO space). -/
def fastOpReady (stackLo : Nat) (op : FastOp) (fs : FastState) : Prop :=
  match op with
  | .lw _ r1 off =>
      let a := fs.getR r1 + off
      a.toNat < 0x1000 ∧ a.extractLsb' 0 2 = 0#2
  | .sw _ r1 off =>
      let a := fs.getR r1 + off
      stackLo ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.extractLsb' 0 2 = 0#2
  | .fifoPop _ fid => (fs.getFifo fid).readable = true
  | .fifoPush fid _ => (fs.getFifo fid).writable = true
  | .pushClk fid => (fs.getFifo fid).writable = true
  | _ => True

/-! ## 4. Shared Abbreviations, Framing Predicates & `FastOp` Frame Lemmas -/

abbrev w32 (n : Nat) : BitVec 32 := BitVec.ofNat 32 (4 * n)
abbrev a10 (n : Nat) : BitVec 10 := BitVec.ofNat 10 n
abbrev FifosEq (s₁ s₂ : FastState) : Prop :=
  s₁.f0 = s₂.f0 ∧ s₁.f1 = s₂.f1 ∧ s₁.f2 = s₂.f2 ∧ s₁.f3 = s₂.f3
abbrev F013Eq (s₁ s₂ : FastState) : Prop :=
  s₁.f0 = s₂.f0 ∧ s₁.f1 = s₂.f1 ∧ s₁.f3 = s₂.f3
abbrev RegsFrame (clob : List SReg) (s₁ s₂ : FastState) : Prop :=
  ∀ r, r ∉ clob → s₁.getR r = s₂.getR r
abbrev MemFrameRange (lo hi : Nat) (s₁ s₂ : FastState) : Prop :=
  ∀ a : BitVec 10, a.toNat < lo ∨ hi ≤ a.toNat → s₁.mem a = s₂.mem a

theorem bv10_ne {a b : Nat} (ha : a < 1024) (hb : b < 1024) (h : a ≠ b) : a10 a ≠ a10 b := by
  intro he
  have := congrArg BitVec.toNat he
  simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  omega

theorem getR_with_pc (fs : FastState) (p : BitVec 32) (r : SReg) :
    ({ fs with pc := p } : FastState).getR r = fs.getR r := rfl
theorem mem_with_pc (fs : FastState) (p : BitVec 32) :
    ({ fs with pc := p } : FastState).mem = fs.mem := rfl
theorem f0_with_pc (fs : FastState) (p : BitVec 32) :
    ({ fs with pc := p } : FastState).f0 = fs.f0 := rfl
theorem f1_with_pc (fs : FastState) (p : BitVec 32) :
    ({ fs with pc := p } : FastState).f1 = fs.f1 := rfl
theorem f2_with_pc (fs : FastState) (p : BitVec 32) :
    ({ fs with pc := p } : FastState).f2 = fs.f2 := rfl
theorem f3_with_pc (fs : FastState) (p : BitVec 32) :
    ({ fs with pc := p } : FastState).f3 = fs.f3 := rfl

theorem getR_setR_same (fs : FastState) (r : SReg) (v : BitVec 32) (hr : r ≠ .x0) :
    (fs.setR r v).getR r = v := by
  cases r <;> first | exact absurd rfl hr | rfl

theorem getR_setR_ne (fs : FastState) (r1 r2 : SReg) (v : BitVec 32) (hne : r1 ≠ r2) :
    (fs.setR r1 v).getR r2 = fs.getR r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem mem_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).mem = fs.mem := by cases r <;> rfl
theorem f0_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f0 = fs.f0 := by cases r <;> rfl
theorem f1_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f1 = fs.f1 := by cases r <;> rfl
theorem f2_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f2 = fs.f2 := by cases r <;> rfl
theorem f3_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f3 = fs.f3 := by cases r <;> rfl

theorem getR_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) (r : SReg) :
    (fs.writeMem a v).getR r = fs.getR r := by cases r <;> rfl
theorem mem_writeMem_same (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).mem a = v := by simp [FastState.writeMem]
theorem mem_writeMem_ne (fs : FastState) (a a' : BitVec 10) (v : BitVec 32) (h : a' ≠ a) :
    (fs.writeMem a v).mem a' = fs.mem a' := by simp [FastState.writeMem, h]
theorem f0_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f0 = fs.f0 := rfl
theorem f1_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f1 = fs.f1 := rfl
theorem f2_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f2 = fs.f2 := rfl
theorem f3_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f3 = fs.f3 := rfl

theorem getR_setFifo (fs : FastState) (fid : Fin 4) (f : BioFifo) (r : SReg) :
    (fs.setFifo fid f).getR r = fs.getR r := by
  rcases fid with ⟨n, hn⟩
  cases r <;> match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem mem_setFifo (fs : FastState) (fid : Fin 4) (f : BioFifo) :
    (fs.setFifo fid f).mem = fs.mem := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem FifosEq.refl (s : FastState) : FifosEq s s := ⟨rfl, rfl, rfl, rfl⟩
theorem FifosEq.symm {s₁ s₂ : FastState} (h : FifosEq s₁ s₂) : FifosEq s₂ s₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem FifosEq.trans {s₁ s₂ s₃ : FastState} (h1 : FifosEq s₁ s₂) (h2 : FifosEq s₂ s₃) :
    FifosEq s₁ s₃ :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
theorem FifosEq.f013 {s₁ s₂ : FastState} (h : FifosEq s₁ s₂) : F013Eq s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.2⟩
theorem FifosEq.of_with_pc (s : FastState) (p : BitVec 32) :
    FifosEq { s with pc := p } s := ⟨rfl, rfl, rfl, rfl⟩
theorem FifosEq.of_setR (s : FastState) (r : SReg) (v : BitVec 32) :
    FifosEq (s.setR r v) s := ⟨f0_setR s r v, f1_setR s r v, f2_setR s r v, f3_setR s r v⟩
theorem FifosEq.of_writeMem (s : FastState) (a : BitVec 10) (v : BitVec 32) :
    FifosEq (s.writeMem a v) s := ⟨rfl, rfl, rfl, rfl⟩

theorem F013Eq.refl (s : FastState) : F013Eq s s := ⟨rfl, rfl, rfl⟩
theorem F013Eq.symm {s₁ s₂ : FastState} (h : F013Eq s₁ s₂) : F013Eq s₂ s₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem F013Eq.trans {s₁ s₂ s₃ : FastState} (h1 : F013Eq s₁ s₂) (h2 : F013Eq s₂ s₃) :
    F013Eq s₁ s₃ := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
theorem F013Eq.of_with_pc (s : FastState) (p : BitVec 32) :
    F013Eq { s with pc := p } s := ⟨rfl, rfl, rfl⟩
theorem F013Eq.of_setR (s : FastState) (r : SReg) (v : BitVec 32) :
    F013Eq (s.setR r v) s := ⟨f0_setR s r v, f1_setR s r v, f3_setR s r v⟩
theorem F013Eq.of_writeMem (s : FastState) (a : BitVec 10) (v : BitVec 32) :
    F013Eq (s.writeMem a v) s := ⟨rfl, rfl, rfl⟩
theorem F013Eq.of_setFifo2 (s : FastState) (f : BioFifo) :
    F013Eq (s.setFifo 2 f) s := ⟨rfl, rfl, rfl⟩

def FastOp.dstReg? : FastOp → Option SReg
  | .add d _ _ | .sub d _ _ | .and_ d _ _ | .or_ d _ _ | .xor_ d _ _ | .sltu d _ _
  | .mul d _ _ | .mulh d _ _ | .mulhsu d _ _ | .mulhu d _ _
  | .addi d _ _ | .andi d _ _ | .xori d _ _ | .sltiu d _ _
  | .slli d _ _ | .srli d _ _ | .srai d _ _ | .lui d _ | .lw d _ _
  | .jal d _ | .jalr d _ _ | .fifoPop d _ | .readClk d => some d
  | .sw _ _ _ | .beq _ _ _ | .bne _ _ _ | .bge _ _ _ | .bltu _ _ _
  | .fifoPush _ _ | .pushClk _ => none

def FastOp.writesMem : FastOp → Bool
  | .sw _ _ _ => true
  | _ => false

def FastOp.writesFifo : FastOp → Bool
  | .fifoPop _ _ | .fifoPush _ _ | .pushClk _ => true
  | _ => false

def FastOp.writesFifo013 : FastOp → Bool
  | .fifoPop _ fid | .fifoPush fid _ | .pushClk fid => fid.val != 2
  | _ => false

def FastOp.isAlu : FastOp → Bool
  | .lw _ _ _ | .sw _ _ _ | .fifoPop _ _ | .fifoPush _ _ | .pushClk _ => false
  | _ => true

theorem execFastOp_mem_of_noMem (cid : CoreId) (env : BioCoreEnv) (op : FastOp)
    (sz : Nat) (fs : FastState) (h : op.writesMem = false) :
    (execFastOp cid env op sz fs).mem = fs.mem := by
  cases op <;> simp_all [FastOp.writesMem, execFastOp, mem_with_pc, mem_setR, mem_setFifo]

theorem execFastOp_fifos_of_noFifo (cid : CoreId) (env : BioCoreEnv) (op : FastOp)
    (sz : Nat) (fs : FastState) (h : op.writesFifo = false) :
    FifosEq (execFastOp cid env op sz fs) fs := by
  cases op <;>
    simp_all [FastOp.writesFifo, execFastOp, FifosEq, f0_with_pc, f1_with_pc, f2_with_pc,
      f3_with_pc, f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem,
      f2_writeMem, f3_writeMem]

theorem execFastOp_f013_of_noFifo013 (cid : CoreId) (env : BioCoreEnv) (op : FastOp)
    (sz : Nat) (fs : FastState) (h : op.writesFifo013 = false) :
    F013Eq (execFastOp cid env op sz fs) fs := by
  cases op with
  | fifoPop _ fid =>
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 2, _ => exact ⟨f0_setR _ _ _, f1_setR _ _ _, f3_setR _ _ _⟩
    | 0, _ | 1, _ | 3, _ => simp [FastOp.writesFifo013] at h
  | fifoPush fid _ | pushClk fid =>
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 2, _ => exact ⟨rfl, rfl, rfl⟩
    | 0, _ | 1, _ | 3, _ => simp [FastOp.writesFifo013] at h
  | _ => exact (execFastOp_fifos_of_noFifo cid env _ sz fs rfl).f013

theorem execFastOp_getR_of_ne (cid : CoreId) (env : BioCoreEnv) (op : FastOp)
    (sz : Nat) (fs : FastState) (r : SReg) (h : (op.dstReg? != some r) = true) :
    (execFastOp cid env op sz fs).getR r = fs.getR r := by
  cases op with
  | sw _ _ _ | beq _ _ _ | bne _ _ _ | bge _ _ _ | bltu _ _ _ =>
    simp [execFastOp, getR_with_pc, getR_writeMem]
  | fifoPush _ _ | pushClk _ =>
    simp [execFastOp, getR_with_pc, getR_setFifo]
  | fifoPop d _ =>
    have hne : d ≠ r := by simpa [FastOp.dstReg?] using h
    simp [execFastOp, getR_with_pc, getR_setR_ne _ _ _ _ hne, getR_setFifo]
  | add d _ _ | sub d _ _ | and_ d _ _ | or_ d _ _ | xor_ d _ _ | sltu d _ _
  | mul d _ _ | mulh d _ _ | mulhsu d _ _ | mulhu d _ _
  | addi d _ _ | andi d _ _ | xori d _ _ | sltiu d _ _
  | slli d _ _ | srli d _ _ | srai d _ _ | lui d _ | lw d _ _
  | jal d _ | jalr d _ _ | readClk d =>
    have hne : d ≠ r := by simpa [FastOp.dstReg?] using h
    simp [execFastOp, getR_with_pc, getR_setR_ne _ _ _ _ hne]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
