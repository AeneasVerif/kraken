/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeEval
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure `BioIsa.stepCore` Execution Relation & Static `StepPrecondStream` Cert
(`Verify1Bio.StreamCert`)

Provides:
1. **`VerifyBioExec` / `VerifyBioExecPure`**: pure `BioIsa.stepCore` multi-step execution
   relations recording `StepPrecondStream` at every step (ZERO Kraken types in definition),
   with direct lifts to `BioCoreSteps`, `bioCoreSteps`, `BioSystemSteps` (`.coreStep cid clk`),
   and `qPicoRv32_refines_bioCoreSteps_stream` (`qPicoRv32_of_verifyBioExec_family`).
2. **Image loading predicate `VerifyImageLoaded`** (all `841` words = `3,364` bytes of
   `p256_verify_1core`, `.text` + halt trap + `.rodata` in `[0x0000, 0x0d24)`).
3. **Kernel-decided `StepPrecondStream` certificates** (`verify_noq_all`, `verify_ops_all`,
   `verify_badHalf_not_pure`, `verify_io_stream_ok`, `verify_trap_0b9a_ok`) discharging
   `StepPrecondStream` for every pure `verifyStep` step, every BIO IO `c.mv` step
   (`0x9ee`, `0x9f8`, `0xb8e`, `0xb96`, `0xb98`), and the `0x0b9a` halt trap.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Pure `VerifyBioExec` Relation & Lifts (`BioCoreSteps`, `BioSystemSteps`, `qPicoRv32`) -/

/-- Pure multi-step `BioIsa.stepCore` execution relation recording `StepPrecondStream` at every
step (ZERO Kraken types in its definition). -/
inductive VerifyBioExec (cid : CoreId) :
    BioCoreState → BioSharedState → BioCoreState → BioSharedState →
    List BioCoreEnv → Prop where
  | nil (c : BioCoreState) (sh : BioSharedState) :
      VerifyBioExec cid c sh c sh []
  | step {c c₁ c₂ : BioCoreState} {sh sh₁ sh₂ : BioSharedState}
      {env : BioCoreEnv} {envs : List BioCoreEnv} :
      (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) →
      stepCore cid c sh env = (c₁, sh₁, .stepped) →
      VerifyBioExec cid c₁ sh₁ c₂ sh₂ envs →
      VerifyBioExec cid c sh c₂ sh₂ (env :: envs)
  | trapStep {c c₁ : BioCoreState} {sh sh₁ : BioSharedState} {env : BioCoreEnv} :
      (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) →
      stepCore cid c sh env = (c₁, sh₁, .trapped) →
      VerifyBioExec cid c sh c₁ sh₁ [env]

/-- Step-only execution predicate (zero traps), supporting right-composition. -/
inductive VerifyBioExecPure (cid : CoreId) :
    BioCoreState → BioSharedState → BioCoreState → BioSharedState →
    List BioCoreEnv → Prop where
  | nil (c : BioCoreState) (sh : BioSharedState) :
      VerifyBioExecPure cid c sh c sh []
  | step {c c₁ c₂ : BioCoreState} {sh sh₁ sh₂ : BioSharedState}
      {env : BioCoreEnv} {envs : List BioCoreEnv} :
      (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) →
      stepCore cid c sh env = (c₁, sh₁, .stepped) →
      VerifyBioExecPure cid c₁ sh₁ c₂ sh₂ envs →
      VerifyBioExecPure cid c sh c₂ sh₂ (env :: envs)

theorem VerifyBioExecPure.trans {cid c₀ sh₀ c₁ sh₁ c₂ sh₂ envs₁ envs₂}
    (h1 : VerifyBioExecPure cid c₀ sh₀ c₁ sh₁ envs₁)
    (h2 : VerifyBioExecPure cid c₁ sh₁ c₂ sh₂ envs₂) :
    VerifyBioExecPure cid c₀ sh₀ c₂ sh₂ (envs₁ ++ envs₂) := by
  induction h1 with
  | nil => exact h2
  | step hpre hst _ ih => exact .step hpre hst (ih h2)

theorem VerifyBioExecPure.transExec {cid c₀ sh₀ c₁ sh₁ c₂ sh₂ envs₁ envs₂}
    (h1 : VerifyBioExecPure cid c₀ sh₀ c₁ sh₁ envs₁)
    (h2 : VerifyBioExec cid c₁ sh₁ c₂ sh₂ envs₂) :
    VerifyBioExec cid c₀ sh₀ c₂ sh₂ (envs₁ ++ envs₂) := by
  induction h1 with
  | nil => exact h2
  | step hpre hst _ ih => exact .step hpre hst (ih h2)

theorem VerifyBioExecPure.to_bioCoreSteps {cid c sh c' sh' envs}
    (h : VerifyBioExecPure cid c sh c' sh' envs) :
    BioCoreSteps cid envs.length c sh c' sh' := by
  induction h with
  | nil c sh => exact .zero c sh
  | step _ hst _ ih => exact .step _ hst ih

theorem VerifyBioExec.to_bioCoreSteps_fn {cid c sh c' sh' envs}
    (h : VerifyBioExec cid c sh c' sh' envs) :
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

/-- Lift `VerifyBioExec` directly to `BioSystemSteps` using ONLY `.coreStep cid clk`. -/
theorem VerifyBioExec.to_bioSystemSteps {cid c sh c' sh' envs}
    (h : VerifyBioExec cid c sh c' sh' envs)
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
  | @step c c₁ c₂ sh sh₁ sh₂ env rest _ hst _ ih =>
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

private theorem bioCoreSteps_append_local (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (e1 e2 : List BioCoreEnv) :
    bioCoreSteps cid c sh (e1 ++ e2) =
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    dsimp only [List.cons_append, bioCoreSteps]
    exact ih _ _

private theorem verifyBioExec_stepPrecond_at {cid c sh c' sh' envs}
    (h : VerifyBioExec cid c sh c' sh' envs) :
    ∀ (k : Nat) (_hk : k < envs.length) (e : BioCoreEnv),
      let (ck, shk) := bioCoreSteps cid c sh (envs.take k)
      StepPrecondStream cid ck shk e := by
  induction h with
  | nil => intro k hk; cases hk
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

private theorem verifyBioExec_trapped_end {cid c sh c' sh' envs}
    (_ : VerifyBioExec cid c sh c' sh' envs) (ht : c'.trapped = true) :
    ∀ e : BioCoreEnv, StepPrecondStream cid c' sh' e ∧
      stepCore cid c' sh' e = (c', sh', .blocked .trapped) := by
  intro e
  refine ⟨?_, stepCore_trapped_idempotent cid c' sh' e ht⟩
  unfold StepPrecondStream StepPrecond
  simp [ht]

/-- Direct Quartz `1,202`-FF `qPicoRv32` lift discharging `StepPrecondStream` for any family of
`VerifyBioExec` executions of length `N` ending in a trapped state. -/
theorem qPicoRv32_of_verifyBioExec_family
    {cid : CoreId} {N : Nat}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {fCore : List BioCoreEnv → BioCoreState} {fShared : List BioCoreEnv → BioSharedState}
    (hexec : ∀ envs : List BioCoreEnv, envs.length = N →
      VerifyBioExec cid core₀ shared₀ (fCore envs) (fShared envs) envs ∧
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
      have hfullLen : full.length = N := by simp [full, hpreLen]; omega
      have ⟨he, _⟩ := hexec full hfullLen
      have htake : full.take k = pre := by simp [full, ← hpreLen]
      have hsp := verifyBioExec_stepPrecond_at he k (by omega) (envs t)
      rw [htake, hpreRun] at hsp
      exact hsp
    · have hN : pre.length = N := by omega
      have ⟨he, htr⟩ := hexec pre hN
      have hrun := he.to_bioCoreSteps_fn
      rw [hpreRun] at hrun
      cases hrun
      exact (verifyBioExec_trapped_end he htr (envs t)).1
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
      rw [bioCoreSteps_append_local, hpreRun]
      rfl
    · have hN : pre.length = N := by omega
      have ⟨he, htr⟩ := hexec pre hN
      have hrun := he.to_bioCoreSteps_fn
      rw [hpreRun] at hrun
      cases hrun
      have hst := (verifyBioExec_trapped_end he htr stepEnv).2
      rw [hst]
      exact ⟨N, pre, Nat.le_refl _, hN, hpreRun⟩
  obtain ⟨K, stepEnvs, q', hK, hsLen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q core₀ shared₀ envs readys t0 N hlive hrel
      Inv hInv0 hInvPre hInvNext
  have ⟨he, _⟩ := hexec stepEnvs hsLen
  have hfn := he.to_bioCoreSteps_fn
  rw [hfn] at hrun hrel'
  exact ⟨K, stepEnvs, q', hK, hsLen, halign, hrun, hrel'⟩

/-! ## 2. Image Loading & Fetch Lemmas for `p256_verify_1core` -/

/-- Exact 32-bit word image of `p256_verify_1core` (`743` `.text` words + `98` `.rodata` words
= `841` words = `3,364` bytes in `[0x0000, 0x0d24)`). -/
noncomputable def verifyImgWords : List (BitVec 32) :=
  bioHalfwordsToWords p256_verify_1core.textHalfwords ++ p256_verify_1core.rodataWords

/-- Core `cid`'s local 4 KiB SRAM matches `p256_verify_1core` on all `743` `.text` + halt-trap
words `[0x0000, 0x0b9c)`. -/
def VerifyTextLoaded (cid : CoreId) (shared : BioSharedState) : Prop :=
  ∀ i : Nat, i < 743 →
    (shared.imems.get cid).readWord (BitVec.ofNat 10 i) = verifyImgWords.getD i 0#32

/-- Core `cid`'s local 4 KiB SRAM matches `p256_verify_1core` on all `841` image words
`[0x0000, 0x0d24)` (`.text`, halt trap at `0x0b9a`, and `.rodata`). -/
def VerifyImageLoaded (cid : CoreId) (shared : BioSharedState) : Prop :=
  ∀ i : Nat, i < p256_verify_1core.imageBytes / 4 →
    (shared.imems.get cid).readWord (BitVec.ofNat 10 i) = verifyImgWords.getD i 0#32

theorem verify_imageBytes_eq : p256_verify_1core.imageBytes = 3364 := by decide

theorem VerifyImageLoaded.toText {cid : CoreId} {sh : BioSharedState}
    (h : VerifyImageLoaded cid sh) : VerifyTextLoaded cid sh :=
  fun i hi => h i (by rw [verify_imageBytes_eq]; omega)

/-- Fast chunked halfword lookup across the entire `p256_verify_1core` image `[0x0000, 0x0d24)`. -/
noncomputable def verifyHwAt (off : Nat) : BitVec 16 :=
  let k := off / 2
  if k < 1485 then chunkedHwAt verify1Chunks k
  else if k == 1485 then 0#16
  else
    let w := p256_verify_1core.rodataWords.getD ((k - 1486) / 2) 0#32
    if k % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

noncomputable def verifyW32At (off : Nat) : BitVec 32 :=
  verifyHwAt (off + 2) ++ verifyHwAt off

noncomputable def verifyLatchedAt (off : Nat) : BitVec 32 :=
  let lo := verifyHwAt off
  if ((off / 2) % 2 == 1) && (lo.extractLsb' 0 2 != 3#2) then 0#16 ++ lo else verifyW32At off

private theorem bioHalfwordsToWords_len_and_getD :
    ∀ (hs : List (BitVec 16)), hs.length % 2 = 0 →
      (bioHalfwordsToWords hs).length = hs.length / 2 ∧
      ∀ w, 2 * w + 1 < hs.length →
        (bioHalfwordsToWords hs).getD w 0#32 = hs.getD (2 * w + 1) 0#16 ++ hs.getD (2 * w) 0#16
  | [], _ => ⟨rfl, fun _ hw => by simp at hw⟩
  | [_], h => by simp at h
  | lo :: hi :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    obtain ⟨hlen, hget⟩ := bioHalfwordsToWords_len_and_getD rest hrest
    refine ⟨by simp [bioHalfwordsToWords, hlen]; omega, fun w hw => ?_⟩
    cases w with
    | zero => rfl
    | succ m =>
      have hm : 2 * m + 1 < rest.length := by simp at hw; omega
      simpa [bioHalfwordsToWords, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega] using hget m hm

private theorem flatten_getD_eq_chunkedHwAt :
    ∀ (cs : List (List (BitVec 16))) (k : Nat), k < cs.flatten.length →
      cs.flatten.getD k 0#16 = chunkedHwAt cs k
  | [], _, hk => by simp at hk
  | c :: rest, k, hk => by
    simp only [List.flatten_cons, List.length_append] at hk ⊢
    unfold chunkedHwAt
    by_cases hlt : k < c.length
    · rw [ite_eq_left hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
    · rw [ite_eq_right hlt, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_of_not_lt hlt), ← List.getD_eq_getElem?_getD]
      exact flatten_getD_eq_chunkedHwAt rest (k - c.length) (by omega)

private theorem verify_textHalfwords_eq :
    p256_verify_1core.textHalfwords = p256_verify_1core.execHalfwords ++ [0#16] := by
  simp only [BioCryptoImage.textHalfwords, BioCryptoImage.execHalfwords, BioCryptoImage.execChunks,
    p256_verify_1core, regionsToHalfwords, regionsExecChunks, BioTextRegion.toHalfwords,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.replicate]

private theorem div2_sub1486 {w : Nat} (hw : 743 ≤ w) :
    (2 * w + 1 - 1486) / 2 = w - 743 ∧ (2 * w - 1486) / 2 = w - 743 :=
  ⟨by omega, by omega⟩

theorem verifyImgWords_getD_eq (w : Nat) (hw : w < 841) :
    verifyImgWords.getD w 0#32 = verifyHwAt (4 * w + 2) ++ verifyHwAt (4 * w) := by
  have htLen : p256_verify_1core.textHalfwords.length = 1486 := by
    rw [verify_textHalfwords_eq, List.length_append, verify1_execHalfwords_len]; rfl
  obtain ⟨htWLen, htWGet⟩ := bioHalfwordsToWords_len_and_getD p256_verify_1core.textHalfwords
    (by rw [htLen])
  rw [htLen] at htWLen
  unfold verifyImgWords
  by_cases hlt : w < 743
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, htWGet w (by omega)]
    have hhw : ∀ j, j < 1486 →
        p256_verify_1core.textHalfwords.getD j 0#16 = verifyHwAt (2 * j) := fun j hj => by
      rw [verify_textHalfwords_eq]
      unfold verifyHwAt
      rw [show 2 * j / 2 = j by omega]
      by_cases hj5 : j < 1485
      · rw [ite_eq_left hj5, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [verify1_execHalfwords_len]; exact hj5),
          ← List.getD_eq_getElem?_getD]
        exact flatten_getD_eq_chunkedHwAt verify1Chunks j
          (by change j <
            p256_verify_1core.execHalfwords.length; rw [verify1_execHalfwords_len]; exact hj5)
      · have hjEq : j = 1485 := by omega
        subst hjEq
        rw [ite_eq_right (by decide : ¬(1485 < 1485)),
          ite_eq_left (by decide : (1485 == 1485) = true),
          List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [verify1_execHalfwords_len]; exact Nat.le_refl _),
          verify1_execHalfwords_len]
        rfl
    rw [hhw (2 * w + 1) (by omega), hhw (2 * w) (by omega),
      show 2 * (2 * w + 1) = 4 * w + 2 by omega, show 2 * (2 * w) = 4 * w by omega]
  · clear htLen htWGet
    have hdiv : 1486 / 2 = 743 := rfl
    rw [hdiv] at htWLen
    have h1 : (4 * w + 2) / 2 = 2 * w + 1 := by omega
    have h2 : (4 * w) / 2 = 2 * w := by omega
    have ⟨h3, h4⟩ := div2_sub1486 (w := w) (by omega)
    have hne1 : ¬(2 * w + 1 < 1485) := by omega
    have hne2 : ¬(2 * w < 1485) := by omega
    have hne3 : (2 * w + 1 == 1485) = false := beq_false_of_ne (by omega)
    have hne4 : (2 * w == 1485) = false := beq_false_of_ne (by omega)
    have hm1 : ((2 * w + 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
    have hm2 : ((2 * w) % 2 == 1) = false := beq_false_of_ne (by omega)
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [htWLen]; omega),
      ← List.getD_eq_getElem?_getD, htWLen]
    unfold verifyHwAt
    rw [h1, h2, ite_eq_right hne1, ite_eq_right hne2, hne3, hne4,
      ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true),
      h3, h4, hm1, hm2, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
    have hre : ∀ v : BitVec 32, v.extractLsb' 16 16 ++ v.extractLsb' 0 16 = v := fun v => by
      wnf_bv
    exact (hre _).symm

theorem bioReadWord32_verify_text (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyTextLoaded cid sh) (off : Nat) (hlt : off / 4 < 743) :
    bioReadWord32 cid sh (BitVec.ofNat 32 off) = verifyImgWords.getD (off / 4) 0#32 := by
  have hoff : (BitVec.ofNat 32 off).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]
    omega
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hoff]
  have hidx : (BitVec.ofNat 32 off).extractLsb' 2 10 = BitVec.ofNat 10 (off / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hidx]
  exact hload (off / 4) hlt

theorem bioReadHalf_verify_text (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyTextLoaded cid sh) (off : Nat) (hlt : off / 4 < 743) :
    bioReadHalf cid sh (BitVec.ofNat 32 off) = verifyHwAt off := by
  unfold bioReadHalf
  rw [bioReadWord32_verify_text cid sh hload off hlt, verifyImgWords_getD_eq (off / 4) (by omega)]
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
  have hHi : ∀ a b : BitVec 16, (a ++ b).extractLsb' 16 16 = a := fun a b => by wnf_bv
  have hLo : ∀ a b : BitVec 16, (a ++ b).extractLsb' 0 16 = b := fun a b => by wnf_bv
  cases hm : ((off / 2) % 2 == 1) with
  | true =>
    have hdiv : (4 * (off / 4) + 2) / 2 = off / 2 := by
      simp only [beq_iff_eq] at hm
      omega
    rw [ite_eq_left rfl, hHi]
    unfold verifyHwAt
    rw [hdiv]
  | false =>
    have hdiv : (4 * (off / 4)) / 2 = off / 2 := by
      simp only [beq_eq_false_iff_ne] at hm
      omega
    rw [ite_eq_right (by decide), hLo]
    unfold verifyHwAt
    rw [hdiv]

theorem bioFetchHalf_verify_text (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyTextLoaded cid sh) (off : Nat) (hlt : off / 4 < 743) :
    bioFetchHalf cid sh (BitVec.ofNat 32 off) = verifyHwAt off :=
  bioReadHalf_verify_text cid sh hload off hlt

theorem bioFetchWord32_verify_text (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyTextLoaded cid sh) (off : Nat)
    (hlt1 : off / 4 < 743) (hlt2 : (off + 2) / 4 < 743) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 off) = verifyW32At off := by
  unfold bioFetchWord32 verifyW32At
  have hadd : BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hadd, bioReadHalf_verify_text cid sh hload off hlt1,
    bioReadHalf_verify_text cid sh hload (off + 2) hlt2]

theorem picoLatchedWord_verify_text (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyTextLoaded cid sh) (off : Nat)
    (hlt1 : off / 4 < 743) (hlt2 : (off + 2) / 4 < 743) :
    picoLatchedWord cid sh (BitVec.ofNat 32 off) = verifyLatchedAt off := by
  unfold picoLatchedWord verifyLatchedAt
  rw [bioFetchHalf_verify_text cid sh hload off hlt1,
    bioFetchWord32_verify_text cid sh hload off hlt1 hlt2]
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

theorem bioReadWord32_verify (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyImageLoaded cid sh) (off : Nat) (hlt : off / 4 < 841) :
    bioReadWord32 cid sh (BitVec.ofNat 32 off) = verifyImgWords.getD (off / 4) 0#32 := by
  have hoff : (BitVec.ofNat 32 off).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]
    omega
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hoff]
  have hidx : (BitVec.ofNat 32 off).extractLsb' 2 10 = BitVec.ofNat 10 (off / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hidx]
  exact hload (off / 4) (by rw [verify_imageBytes_eq]; omega)

theorem bioReadHalf_verify (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyImageLoaded cid sh) (off : Nat) (hlt : off / 4 < 841) :
    bioReadHalf cid sh (BitVec.ofNat 32 off) = verifyHwAt off := by
  unfold bioReadHalf
  rw [bioReadWord32_verify cid sh hload off hlt, verifyImgWords_getD_eq (off / 4) hlt]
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
  have hHi : ∀ a b : BitVec 16, (a ++ b).extractLsb' 16 16 = a := fun a b => by wnf_bv
  have hLo : ∀ a b : BitVec 16, (a ++ b).extractLsb' 0 16 = b := fun a b => by wnf_bv
  cases hm : ((off / 2) % 2 == 1) with
  | true =>
    have hdiv : (4 * (off / 4) + 2) / 2 = off / 2 := by
      simp only [beq_iff_eq] at hm
      omega
    rw [ite_eq_left rfl, hHi]
    unfold verifyHwAt
    rw [hdiv]
  | false =>
    have hdiv : (4 * (off / 4)) / 2 = off / 2 := by
      simp only [beq_eq_false_iff_ne] at hm
      omega
    rw [ite_eq_right (by decide), hLo]
    unfold verifyHwAt
    rw [hdiv]

theorem bioFetchHalf_verify (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyImageLoaded cid sh) (off : Nat) (hlt : off / 4 < 841) :
    bioFetchHalf cid sh (BitVec.ofNat 32 off) = verifyHwAt off :=
  bioReadHalf_verify cid sh hload off hlt

theorem bioFetchWord32_verify (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyImageLoaded cid sh) (off : Nat)
    (hlt1 : off / 4 < 841) (hlt2 : (off + 2) / 4 < 841) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 off) = verifyW32At off := by
  unfold bioFetchWord32 verifyW32At
  have hadd : BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hadd, bioReadHalf_verify cid sh hload off hlt1,
    bioReadHalf_verify cid sh hload (off + 2) hlt2]

theorem picoLatchedWord_verify (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyImageLoaded cid sh) (off : Nat)
    (hlt1 : off / 4 < 841) (hlt2 : (off + 2) / 4 < 841) :
    picoLatchedWord cid sh (BitVec.ofNat 32 off) = verifyLatchedAt off := by
  unfold picoLatchedWord verifyLatchedAt
  rw [bioFetchHalf_verify cid sh hload off hlt1,
    bioFetchWord32_verify cid sh hload off hlt1 hlt2]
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

/-! ## 3. Fast `NoQuantaRdWord` Checker & Static `StepPrecondStream` Certificates -/

/-- Pure `Nat`-level silicon E2 (`NoQuantaRdWord`) check matching `decodeStage1Eval`. -/
noncomputable def fastNoQNat (v : Nat) : Bool :=
  let q := v % 4
  if q == 3 then
    ((v / 32768) % 32 != 20) && ((v / 1048576) % 32 != 20)
  else
    let f3 := (v / 8192) % 8
    let b12 := (v / 4096) % 2 == 1
    let rd5 := (v / 128) % 32
    let rs2_5 := (v / 4) % 32
    let q1 := q == 1
    let q2 := q == 2
    let cAddi := q1 && f3 == 0
    let cAddi16sp := q1 && f3 == 3 && (b12 || rs2_5 != 0) && rd5 == 2
    let cSr := q1 && f3 == 4 && ((v / 2048) % 2 == 0) && !b12
    let cSlli := q2 && f3 == 0 && !b12
    let cJr := q2 && f3 == 4 && !b12 && rd5 != 0 && rs2_5 == 0
    let cMv := q2 && f3 == 4 && !b12 && rs2_5 != 0
    let cJalr := q2 && f3 == 4 && b12 && rd5 != 0 && rs2_5 == 0
    let cAdd := q2 && f3 == 4 && b12 && rs2_5 != 0
    let cSwsp := q2 && f3 == 6
    let ok1 := !(cAddi || cAddi16sp || cSlli || cJr || cJalr || cAdd) || rd5 != 20
    let ok2 := !(cSr || cSlli || cMv || cAdd || cSwsp) || rs2_5 != 20
    ok1 && ok2

private theorem picoDecodeAll_rs1_eq (m : BitVec 32) :
    (picoDecodeAll m).decoded_rs1 = (decodeStage1Eval m).decoded_rs1 :=
  congrArg PicoDecState.decoded_rs1 (picoDecodeAll_eq_direct m)

private theorem picoDecodeAll_rs2_eq (m : BitVec 32) :
    (picoDecodeAll m).decoded_rs2 = (decodeStage1Eval m).decoded_rs2 :=
  congrArg PicoDecState.decoded_rs2 (picoDecodeAll_eq_direct m)

theorem fastNoQNat_sound (m : BitVec 32) (h : fastNoQNat m.toNat = true) :
    NoQuantaRdWord m := by
  unfold NoQuantaRdWord
  dsimp only
  rw [picoDecodeAll_rs1_eq, picoDecodeAll_rs2_eq]
  unfold decodeStage1Eval
  dsimp only
  unfold fastNoQNat at h
  have hq : m.extractLsb' 0 2 = BitVec.ofNat 2 (m.toNat % 4) := by wnf_omega
  have hf3 : m.extractLsb' 13 3 = BitVec.ofNat 3 ((m.toNat / 8192) % 8) := by wnf_omega
  have hb12 : m.extractLsb' 12 1 = BitVec.ofNat 1 ((m.toNat / 4096) % 2) := by wnf_omega
  have hb11 : m.extractLsb' 11 1 = BitVec.ofNat 1 ((m.toNat / 2048) % 2) := by wnf_omega
  have hrd5 : m.extractLsb' 7 5 = BitVec.ofNat 5 ((m.toNat / 128) % 32) := by wnf_omega
  have hrs2 : m.extractLsb' 2 5 = BitVec.ofNat 5 ((m.toNat / 4) % 32) := by wnf_omega
  have h32_1 : m.extractLsb' 15 5 = BitVec.ofNat 5 ((m.toNat / 32768) % 32) := by wnf_omega
  have h32_2 : m.extractLsb' 20 5 = BitVec.ofNat 5 ((m.toNat / 1048576) % 32) := by wnf_omega
  have hr1p_ne : ((1#2 ++ m.extractLsb' 7 3).cast (by decide) : BitVec 5) ≠ 20#5 := by wnf_bv
  have hr2p_ne : ((1#2 ++ m.extractLsb' 2 3).cast (by decide) : BitVec 5) ≠ 20#5 := by wnf_bv
  have hqB : m.toNat % 4 < 4 := by omega
  have hf3B : (m.toNat / 8192) % 8 < 8 := by omega
  have hb12B : (m.toNat / 4096) % 2 < 2 := by omega
  have hb11B : (m.toNat / 2048) % 2 < 2 := by omega
  have hrdB : (m.toNat / 128) % 32 < 32 := by omega
  have hrsB : (m.toNat / 4) % 32 < 32 := by omega
  have h321B : (m.toNat / 32768) % 32 < 32 := by omega
  have h322B : (m.toNat / 1048576) % 32 < 32 := by omega
  rw [hq, hf3, hb12, hb11, hrd5, hrs2, h32_1, h32_2]
  dsimp only at h
  generalize m.toNat % 4 = q, (m.toNat / 8192) % 8 = f3, (m.toNat / 4096) % 2 = b12,
    (m.toNat / 2048) % 2 = b11, (m.toNat / 128) % 32 = rd5, (m.toNat / 4) % 32 = rs2,
    (m.toNat / 32768) % 32 = r32_1, (m.toNat / 1048576) % 32 = r32_2
    at h hqB hf3B hb12B hb11B hrdB hrsB h321B h322B ⊢
  have hneOf : ∀ a : Nat, a < 32 → a ≠ 20 → BitVec.ofNat 5 a ≠ 20#5 := fun a ha hne heq =>
    hne (by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega)
  by_cases hq3 : q = 3
  · subst hq3
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
    have hnot : (BitVec.ofNat 2 3 != 3#2) = false := by decide
    rw [hnot, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact ⟨hneOf r32_1 h321B h.1, hneOf r32_2 h322B h.2⟩
  · have hqf : (q == 3) = false := beq_false_of_ne hq3
    rw [hqf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hcomp : (BitVec.ofNat 2 q != 3#2) = true := by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> decide
    rw [hcomp, ite_eq_left rfl, ite_eq_left rfl]
    have hbvEq : ∀ (w a b : Nat), a < 2 ^ w → b < 2 ^ w →
        (BitVec.ofNat w a == BitVec.ofNat w b) = (a == b) := fun w a b ha hb => by
      by_cases hab : a = b
      · subst hab; simp
      · rw [beq_false_of_ne hab]
        apply beq_false_of_ne
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact hab this
    have hbvNe : ∀ (w a b : Nat), a < 2 ^ w → b < 2 ^ w →
        (BitVec.ofNat w a != BitVec.ofNat w b) = (a != b) := fun w a b ha hb => by
      simp only [bne, hbvEq w a b ha hb]
    have hne2 : (2#5 : BitVec 5) ≠ 20#5 := by decide
    have hne0 : (0#5 : BitVec 5) ≠ 20#5 := by decide
    have hb12Eq : (b12 != 0) = (b12 == 1) := by
      rcases (by omega : b12 = 0 ∨ b12 = 1) with rfl | rfl <;> decide
    have hb11Eq : (!(b11 != 0)) = (b11 == 0) := by
      rcases (by omega : b11 = 0 ∨ b11 = 1) with rfl | rfl <;> decide
    simp only [
      hbvEq 2 q 0 hqB (by decide), hbvEq 2 q 1 hqB (by decide), hbvEq 2 q 2 hqB (by decide),
      hbvEq 3 f3 0 hf3B (by decide), hbvEq 3 f3 2 hf3B (by decide), hbvEq 3 f3 3 hf3B (by decide),
      hbvEq 3 f3 4 hf3B (by decide), hbvEq 3 f3 6 hf3B (by decide), hbvEq 3 f3 7 hf3B (by decide),
      hbvEq 5 rd5 2 hrdB (by decide), hbvNe 5 rd5 0 hrdB (by decide),
      hbvEq 5 rs2 0 hrsB (by decide), hbvNe 5 rs2 0 hrsB (by decide),
      hbvNe 1 b12 0 hb12B (by decide), hbvNe 1 b11 0 hb11B (by decide),
      hb12Eq, hb11Eq]
    constructor
    · split
      · exact hne2
      · split
        · exact hr1p_ne
        · split
          · rename_i hc
            have h1 := h.1
            rw [hc] at h1
            simp only [Bool.not_true, Bool.false_or, bne_iff_ne] at h1
            exact hneOf rd5 hrdB h1
          · exact hne0
    · split
      · exact hr2p_ne
      · split
        · rename_i hc
          have h2 := h.2
          rw [hc] at h2
          simp only [Bool.not_true, Bool.false_or, bne_iff_ne] at h2
          exact hneOf rs2 hrsB h2
        · exact hne0

noncomputable def verifyLatchedNatAt (off : Nat) : Nat :=
  let lo := (verifyHwAt off).toNat
  if ((off / 2) % 2 == 1) && (lo % 4 != 3) then lo
  else (verifyHwAt (off + 2)).toNat * 65536 + lo

theorem verifyLatchedAt_toNat (off : Nat) :
    (verifyLatchedAt off).toNat = verifyLatchedNatAt off := by
  unfold verifyLatchedAt verifyLatchedNatAt
  have hlo3 : ((verifyHwAt off).extractLsb' 0 2 != 3#2) = ((verifyHwAt off).toNat % 4 != 3) := by
    have he : ((verifyHwAt off).extractLsb' 0 2 == 3#2) = ((verifyHwAt off).toNat % 4 == 3) := by
      have h1 : ((verifyHwAt off).extractLsb' 0 2).toNat = (verifyHwAt off).toNat % 4 := by
        wnf_omega
      by_cases hm : (verifyHwAt off).toNat % 4 = 3
      · rw [beq_iff_eq.mpr hm]
        apply beq_iff_eq.mpr
        apply BitVec.eq_of_toNat_eq
        rw [h1, hm]
        rfl
      · rw [beq_false_of_ne hm]
        apply beq_false_of_ne
        intro heq
        exact hm (by rw [← h1, heq]; rfl)
    simp only [bne, he]
  dsimp only
  rw [hlo3]
  cases hc : (((off / 2) % 2 == 1) && ((verifyHwAt off).toNat % 4 != 3)) with
  | true =>
    simp only [↓reduceIte]
    wnf_omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold verifyW32At
    wnf_omega

noncomputable def isBadVerifyHalf (k : Nat) : Bool :=
  k == 91 || k == 211 || k == 253 || k == 295 || k == 563 ||
  k == 713 || k == 1172 || k == 1197 || k == 1204

noncomputable def checkVerifyNoQGo (cIdx : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let k := cIdx * 64 + n
    (if k ≤ 1485 && !isBadVerifyHalf k then fastNoQNat (verifyLatchedNatAt (2 * k)) else true) &&
    checkVerifyNoQGo cIdx n

noncomputable def checkVerifyNoQChunk (cIdx : Nat) : Bool := checkVerifyNoQGo cIdx 64

noncomputable def checkVerifyOpAt (k : Nat) : Bool :=
  if k ≥ 1485 || isBadVerifyHalf k then true
  else
    let off := 2 * k
    let lo := (verifyHwAt off).toNat
    let q := lo % 4
    let is32 := q == 3
    let sz := if is32 then 4 else 2
    let nextOff := off + sz
    let nextOk := !isBadVerifyHalf (nextOff / 2)
    let isBranch := (is32 && lo % 128 == 0x63) || (!is32 && q == 1 && (lo / 8192) % 8 ≥ 6)
    if !nextOk then !chunkedPure verify1Chunks k
    else if isBranch then
      match bioDecode (verifyHwAt off) (verifyW32At off) with
      | none => true
      | some d =>
        if !isPureRv32eScratchBioInstr d then true
        else match d.instr.op with
          | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm)
          | .BLT _ _ (.int64 imm) | .BGE _ _ (.int64 imm)
          | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
            let tgt := ((BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
            (tgt + 4 ≤ 2972) &&
            fastNoQNat (verifyLatchedNatAt tgt) &&
            (if (tgt / 2) % 2 == 1 then fastNoQNat (verifyHwAt ((nextOff / 4) * 4 + 2)).toNat
             else true)
          | _ => true
    else true

noncomputable def checkVerifyOpGo (cIdx : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkVerifyOpAt (cIdx * 64 + n) && checkVerifyOpGo cIdx n

noncomputable def checkVerifyOpChunk (cIdx : Nat) : Bool := checkVerifyOpGo cIdx 64

private theorem verify_noq_all : (List.range 24).all checkVerifyNoQChunk = true := by decide
private theorem verify_ops_all : (List.range 24).all checkVerifyOpChunk = true := by decide
private theorem verify_badHalf_not_pure :
    [91, 211, 253, 295, 563, 713, 1172, 1197, 1204].all
      (fun k => !chunkedPure verify1Chunks k) = true := by decide

private theorem verify_tail3_not_store :
    [1482, 1483, 1484].all (fun k =>
      match bioDecode (verifyHwAt (2 * k)) (verifyW32At (2 * k)) with
      | some d => match d.instr.op with | .SB _ _ | .SH _ _ | .SW _ _ => false | _ => true
      | none => false) = true := by decide

private theorem verify_noq_of_le1485 {k : Nat} (hk : k ≤ 1485) (hnb : isBadVerifyHalf k = false) :
    fastNoQNat (verifyLatchedNatAt (2 * k)) = true := by
  have hc : k / 64 < 24 := by omega
  have hch := List.all_eq_true.mp verify_noq_all (k / 64) (List.mem_range.mpr hc)
  have hgo : ∀ m, checkVerifyNoQGo (k / 64) m = true →
      ∀ j, j < m →
        (if (k / 64) * 64 + j ≤ 1485 && !isBadVerifyHalf ((k / 64) * 64 + j) then
          fastNoQNat (verifyLatchedNatAt (2 * ((k / 64) * 64 + j))) else true) = true := by
    intro m
    induction m with
    | zero => intro _ _ hj; cases hj
    | succ n ih =>
      intro h j hj
      unfold checkVerifyNoQGo at h
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      by_cases hjn : j = n
      · subst hjn; exact h1
      · exact ih h2 j (by omega)
  have hres := hgo 64 hch (k % 64) (by omega)
  have hmul : (k / 64) * 64 + k % 64 = k := by omega
  rw [hmul, decide_eq_true hk, hnb] at hres
  exact hres

private theorem verify_op_at_true {k : Nat} (hk : k < 1485) : checkVerifyOpAt k = true := by
  have hc : k / 64 < 24 := by omega
  have hch := List.all_eq_true.mp verify_ops_all (k / 64) (List.mem_range.mpr hc)
  have hgo : ∀ m, checkVerifyOpGo (k / 64) m = true →
      ∀ j, j < m → checkVerifyOpAt ((k / 64) * 64 + j) = true := by
    intro m
    induction m with
    | zero => intro _ _ hj; cases hj
    | succ n ih =>
      intro h j hj
      unfold checkVerifyOpGo at h
      simp only [Bool.and_eq_true] at h
      by_cases hjn : j = n
      · subst hjn; exact h.1
      · exact ih h.2 j (by omega)
  have hres := hgo 64 hch (k % 64) (by omega)
  have hmul : (k / 64) * 64 + k % 64 = k := by omega
  rw [hmul] at hres
  exact hres

private theorem verify_not_bad_of_pure {k : Nat} (hp : chunkedPure verify1Chunks k = true) :
    isBadVerifyHalf k = false := by
  by_cases hb : isBadVerifyHalf k = true
  · exfalso
    unfold isBadVerifyHalf at hb
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    have hmem : k ∈ [91, 211, 253, 295, 563, 713, 1172, 1197, 1204] := by
      rcases hb with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
        simp
    have hnp := List.all_eq_true.mp verify_badHalf_not_pure k hmem
    rw [hp] at hnp
    cases hnp
  · exact Bool.eq_false_iff.mpr hb

private theorem verify_tail2_not_pure :
    chunkedPure verify1Chunks 1483 = false ∧ chunkedPure verify1Chunks 1484 = false ∧
    (verifyHwAt 0xb94).toNat % 4 ≠ 3 := by decide

theorem noQuantaRdAt_verify_text_of_fastNoQ (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyTextLoaded cid sh) (off : Nat) (_heven : off % 2 = 0)
    (hlt1 : off / 4 < 743) (hlt2 : (off + 2) / 4 < 743)
    (hnoq : fastNoQNat (verifyLatchedNatAt off) = true) :
    NoQuantaRdAt cid sh (BitVec.ofNat 32 off) := by
  unfold NoQuantaRdAt
  dsimp only
  rw [picoLatchedWord_verify_text cid sh hload off hlt1 hlt2]
  exact fastNoQNat_sound (verifyLatchedAt off) (by rw [verifyLatchedAt_toNat]; exact hnoq)

theorem noQuantaRdAt_verify_of_fastNoQ (cid : CoreId) (sh : BioSharedState)
    (hload : VerifyImageLoaded cid sh) (off : Nat) (_heven : off % 2 = 0)
    (hlt1 : off / 4 < 841) (hlt2 : (off + 2) / 4 < 841)
    (hnoq : fastNoQNat (verifyLatchedNatAt off) = true) :
    NoQuantaRdAt cid sh (BitVec.ofNat 32 off) := by
  unfold NoQuantaRdAt
  dsimp only
  rw [picoLatchedWord_verify cid sh hload off hlt1 hlt2]
  have hsound := fastNoQNat_sound (verifyLatchedAt off)
    (by rw [verifyLatchedAt_toNat]; exact hnoq)
  exact hsound

private theorem isBranch_of_picoBranch {m : BitVec 32} {d : DecodedBioInstr}
    {k : PicoBranchKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (hdec : bioDecode (m.extractLsb' 0 16) m = some d)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64) :
    let lo := (m.extractLsb' 0 16).toNat
    let q := lo % 4
    let is32 := q == 3
    ((is32 && lo % 128 == 0x63) || (!is32 && q == 1 && (lo / 8192) % 8 ≥ 6)) = true := by
  have hspec := picoDecode_op_spec m hdec
  rw [hop] at hspec
  have hbr : (picoDecodeAll m).cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    cases hspec with
    | branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbr _ => exact hbr
    | lui _ _ h | auipc _ _ h | jal _ _ h | jalr _ _ _ h =>
      cases k <;> cases h
    | fence _ _ h =>
      cases k <;> cases h
    | load k' _ _ _ h | store k' _ _ _ h | aluImm k' _ _ _ h
    | shiftImm k' _ _ _ h | aluReg k' _ _ _ h | mul k' _ _ _ h =>
      cases k <;> cases k' <;> cases h
  have hbr' : (decodeStage1Eval m).is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    have h := congrArg (fun d => d.cls.is_beq_bne_blt_bge_bltu_bgeu) (picoDecodeAll_eq_direct m)
    rw [h] at hbr
    exact hbr
  unfold decodeStage1Eval at hbr'
  dsimp only at hbr'
  have hlo : (m.extractLsb' 0 16).toNat = m.toNat % 65536 := by wnf_omega
  have hq : m.extractLsb' 0 2 = BitVec.ofNat 2 ((m.extractLsb' 0 16).toNat % 4) := by wnf_omega
  have hop7 : m.extractLsb' 0 7 = BitVec.ofNat 7 ((m.extractLsb' 0 16).toNat % 128) := by wnf_omega
  have hf3 : m.extractLsb' 13 3 = BitVec.ofNat 3 (((m.extractLsb' 0 16).toNat / 8192) % 8) := by
    wnf_omega
  rw [hq, hop7, hf3] at hbr'
  dsimp only
  generalize (m.extractLsb' 0 16).toNat = lo at hbr' ⊢
  by_cases hq3 : lo % 4 = 3
  · have hcomp : (BitVec.ofNat 2 (lo % 4) != 3#2) = false := by rw [hq3]; decide
    rw [hcomp, ite_eq_right (by decide)] at hbr'
    have hopEq : lo % 128 = 0x63 := by
      by_cases h63 : (BitVec.ofNat 7 (lo % 128) == 0x63#7) = true
      · have he := congrArg BitVec.toNat (beq_iff_eq.mp h63)
        simp only [BitVec.toNat_ofNat] at he
        omega
      · rw [Bool.eq_false_iff.mpr h63] at hbr'
        cases hbr'
    simp [hq3, hopEq]
  · have hcomp : (BitVec.ofNat 2 (lo % 4) != 3#2) = true := by
      rcases (by omega : lo % 4 = 0 ∨ lo % 4 = 1 ∨ lo % 4 = 2) with h | h | h <;>
        (rw [h]; decide)
    rw [hcomp, ite_eq_left rfl] at hbr'
    have hcbr : ((BitVec.ofNat 2 (lo % 4) == 1#2) &&
        ((BitVec.ofNat 3 ((lo / 8192) % 8) == 6#3) ||
         (BitVec.ofNat 3 ((lo / 8192) % 8) == 7#3))) = true := by
      by_cases hb : ((BitVec.ofNat 2 (lo % 4) == 1#2) &&
          ((BitVec.ofNat 3 ((lo / 8192) % 8) == 6#3) ||
           (BitVec.ofNat 3 ((lo / 8192) % 8) == 7#3))) = true
      · exact hb
      · rw [Bool.eq_false_iff.mpr hb] at hbr'
        cases hbr'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcbr
    have hq1 : lo % 4 = 1 := by
      have := congrArg BitVec.toNat hcbr.1
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hf3ge : 6 ≤ (lo / 8192) % 8 := by
      rcases hcbr.2 with h6 | h7
      · have := congrArg BitVec.toNat h6; simp only [BitVec.toNat_ofNat] at this; omega
      · have := congrArg BitVec.toNat h7; simp only [BitVec.toNat_ofNat] at this; omega
    simp [hq1, hf3ge]

private theorem bioWriteMasked_readWord32_ne (cid : CoreId) (sh : BioSharedState)
    (a b : BitVec 32) (v : BitVec 32) (mask : BitVec 4)
    (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : b.extractLsb' 2 10 ≠ a.extractLsb' 2 10) :
    bioReadWord32 cid (bioWriteMasked cid sh a v mask) b = bioReadWord32 cid sh b := by
  unfold bioReadWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ ha]
  dsimp only
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hb, Vec4.get_set_same]
  dsimp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord]
  by_cases hm : (mask == 0#4) = true
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    simp only [List.lookup, beq_false_of_ne hne]

/-- **Master `StepPrecondStream` Theorem for ALL Pure `verifyStep` Steps (`0x0000..0x0b98`):**
Whenever `VerifyImageLoaded cid sh`, `c.pc = BitVec.ofNat 32 off` is an even pure offset
`< 2970`, and any store writes into `[0x0b9c, 0x1000)` (disjoint from `.text`), `StepPrecondStream`
holds for ALL `e : BioCoreEnv`! -/
theorem stepPrecondStream_of_pure_verify
    {cid : CoreId} {c : BioCoreState} {sh : BioSharedState} {off : Nat}
    (hload : VerifyTextLoaded cid sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 off)
    (heven : off % 2 = 0) (hbnd : off + 4 ≤ 2970)
    (hpure : chunkedPure verify1Chunks (off / 2) = true)
    (hstoreBounds : ∀ (d : DecodedBioInstr) (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64)
        (e : BioCoreEnv),
      bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      d.instr.op = k.toOp rs1 rs2 imm64 →
      let a := (buildKrakenEvalRegs cid c sh e d).get rs1 + imm64.toBitVec.setWidth 32
      0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) :
    ∀ e : BioCoreEnv, StepPrecondStream cid c sh e := by
  intro e
  have hkLt : off / 2 < 1485 := by omega
  have hkLe1482 : off / 2 ≤ 1482 := by
    have ⟨h83, h84, _⟩ := verify_tail2_not_pure
    by_cases hle : off / 2 ≤ 1482
    · exact hle
    · exfalso
      rcases (by omega : off / 2 = 1483 ∨ off / 2 = 1484) with h | h <;> rw [h] at hpure
      · rw [h83] at hpure; cases hpure
      · rw [h84] at hpure; cases hpure
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have hlt : off < 2 ^ 32 := by omega
    wnf_omega
  have hfh : bioFetchHalf cid sh (BitVec.ofNat 32 off) = verifyHwAt off :=
    bioFetchHalf_verify_text cid sh hload off (by omega)
  have hfw : bioFetchWord32 cid sh (BitVec.ofNat 32 off) = verifyW32At off :=
    bioFetchWord32_verify_text cid sh hload off (by omega) (by omega)
  have hloEq : verifyHwAt off = chunkedHwAt verify1Chunks (off / 2) := by
    unfold verifyHwAt; rw [ite_eq_left hkLt]
  have hdecSome : ∃ d, bioDecode (verifyHwAt off) (verifyW32At off) = some d ∧
      isPureRv32eScratchBioInstr d = true := by
    unfold chunkedPure at hpure
    rw [← hloEq] at hpure
    by_cases h32 : ((verifyHwAt off).extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32] at hpure
      have hhiEq : verifyHwAt (off + 2) = chunkedHwAt verify1Chunks (off / 2 + 1) := by
        unfold verifyHwAt
        have hk1 : (off + 2) / 2 = off / 2 + 1 := by omega
        rw [hk1, ite_eq_left (by omega)]
      have hwEq : chunkedHwAt verify1Chunks (off / 2 + 1) ++ verifyHwAt off = verifyW32At off := by
        unfold verifyW32At; rw [hhiEq]
      rw [hwEq] at hpure
      cases hd : bioDecode (verifyHwAt off) (verifyW32At off) with
      | none => rw [hd] at hpure; cases hpure
      | some d => rw [hd] at hpure; exact ⟨d, rfl, hpure⟩
    · rw [ite_eq_right h32] at hpure
      have hbd : bioDecode (verifyHwAt off) (verifyW32At off) =
          bioDecode (verifyHwAt off) (0#16 ++ verifyHwAt off) := by
        unfold bioDecode
        rw [ite_eq_right h32, ite_eq_right h32]
      rw [← hbd] at hpure
      cases hd : bioDecode (verifyHwAt off) (verifyW32At off) with
      | none => rw [hd] at hpure; cases hpure
      | some d => rw [hd] at hpure; exact ⟨d, rfl, hpure⟩
  obtain ⟨d, hdec, hpureD⟩ := hdecSome
  have hszEq : d.size = if (verifyHwAt off).toNat % 4 == 3 then 4 else 2 := by
    have hlo3 : ((verifyHwAt off).extractLsb' 0 2 == 3#2) = ((verifyHwAt off).toNat % 4 == 3) := by
      have h1 : ((verifyHwAt off).extractLsb' 0 2).toNat = (verifyHwAt off).toNat % 4 := by
        wnf_omega
      by_cases hm : (verifyHwAt off).toNat % 4 = 3
      · rw [beq_iff_eq.mpr hm]
        apply beq_iff_eq.mpr
        apply BitVec.eq_of_toNat_eq
        rw [h1, hm]; rfl
      · rw [beq_false_of_ne hm]
        apply beq_false_of_ne
        intro heq
        exact hm (by rw [← h1, heq]; rfl)
    unfold bioDecode at hdec
    rw [hlo3] at hdec
    cases h3 : ((verifyHwAt off).toNat % 4 == 3) with
    | true =>
      rw [h3] at hdec
      simp only [↓reduceIte] at hdec
      cases h32 : decode32 .RV32 (verifyW32At off) with
      | none => rw [h32] at hdec; cases hdec
      | some ins =>
        rw [h32] at hdec
        dsimp only at hdec
        split at hdec
        · cases hdec
        · simp only [Option.some.injEq] at hdec; rw [← hdec]; rfl
    | false =>
      rw [h3] at hdec
      simp only [Bool.false_eq_true, ↓reduceIte] at hdec
      cases h16 : decode16 .RV32 (verifyHwAt off) with
      | none => rw [h16] at hdec; cases hdec
      | some ins =>
        rw [h16] at hdec
        dsimp only at hdec
        split at hdec
        · cases hdec
        · simp only [Option.some.injEq] at hdec; rw [← hdec]; rfl
  have hnb : isBadVerifyHalf (off / 2) = false := verify_not_bad_of_pure hpure
  have hopChk := verify_op_at_true hkLt
  unfold checkVerifyOpAt at hopChk
  have hnotGe : decide (off / 2 ≥ 1485) = false := decide_eq_false (by omega)
  have h2mul : 2 * (off / 2) = off := by omega
  rw [hnotGe, hnb, Bool.or_false, ite_eq_right (by decide), h2mul] at hopChk
  dsimp only at hopChk
  have hnextNb : isBadVerifyHalf ((off + d.size) / 2) = false := by
    by_cases hbadN : isBadVerifyHalf ((off + d.size) / 2) = true
    · exfalso
      rw [← hszEq] at hopChk
      rw [hbadN] at hopChk
      simp only [Bool.not_true, hpure] at hopChk
      cases hopChk
    · exact Bool.eq_false_iff.mpr hbadN
  have hnextLe : (off + d.size) / 2 ≤ 1485 := by
    have hszLe : d.size ≤ 4 := by rw [hszEq]; split <;> omega
    omega
  have hnextEven : (off + d.size) % 2 = 0 := by
    rw [hszEq]; split <;> omega
  have hnextAddr : BitVec.ofNat 32 off + BitVec.ofNat 32 d.size =
      BitVec.ofNat 32 (off + d.size) := by
    apply BitVec.eq_of_toNat_eq
    have hszLe : d.size ≤ 4 := by rw [hszEq]; split <;> omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hnextLe2968 : off + d.size + 2 < 2972 := by
    by_cases hlt82 : off / 2 < 1482
    · have hszLe : d.size ≤ 4 := by rw [hszEq]; split <;> omega
      omega
    · have hoffEq : off = 0xb94 := by omega
      have hne3 := verify_tail2_not_pure.2.2
      rw [hoffEq, beq_false_of_ne hne3, ite_eq_right (by decide)] at hszEq
      omega
  unfold StepPrecondStream StepPrecond
  rw [hnt, hnp]
  simp only [Bool.false_eq_true, ↓reduceIte, hpc32, hfh, hfw, hdec]
  refine ⟨⟨isPureRv32eScratchBioInstr_implies_refinable hpureD, ?_, ?_⟩, ?_⟩
  · rw [hnextAddr]
    have hnoqN := verify_noq_of_le1485 hnextLe hnextNb
    rw [show 2 * ((off + d.size) / 2) = off + d.size by omega] at hnoqN
    exact noQuantaRdAt_verify_text_of_fastNoQ cid sh hload (off + d.size) hnextEven
      (by omega) (by omega) hnoqN
  · intro k rs1 rs2 imm64 hop
    have hszLe : d.size ≤ 4 := by rw [hszEq]; split <;> omega
    have hnextLt : off + d.size + 4 < 0x0b9c := by
      by_cases hlt1482 : off / 2 < 1482
      · omega
      · exfalso
        have hmem : off / 2 ∈ [1482, 1483, 1484] := by
          rcases (by omega : off / 2 = 1482 ∨ off / 2 = 1483 ∨ off / 2 = 1484) with h | h | h <;>
            simp [h]
        have hns := List.all_eq_true.mp verify_tail3_not_store (off / 2) hmem
        rw [h2mul, hdec] at hns
        dsimp only at hns
        rw [hop] at hns
        cases k <;> cases hns
    have ⟨haLo, haHi⟩ := hstoreBounds d k rs1 rs2 imm64 e
      (by rw [hpc32, hfh, hfw]; exact hdec) hop
    rw [hnextAddr]
    have hne : ∀ δ : Nat, δ ≤ 4 →
        (BitVec.ofNat 32 (off + d.size) + BitVec.ofNat 32 δ).toNat < 0x1000 ∧
        (BitVec.ofNat 32 (off + d.size) + BitVec.ofNat 32 δ).extractLsb' 2 10 ≠
          ((buildKrakenEvalRegs cid c sh e d).get rs1 +
            imm64.toBitVec.setWidth 32).extractLsb' 2 10 :=
      fun δ hδ => by
        have hadd : (BitVec.ofNat 32 (off + d.size) + BitVec.ofNat 32 δ).toNat =
            off + d.size + δ := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        refine ⟨by omega, fun heq => ?_⟩
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hadd] at ht
        omega
    have ⟨h0lt, h0ne⟩ := hne 0 (by omega)
    have ⟨h2lt, h2ne⟩ := hne 2 (by omega)
    have ⟨h4lt, h4ne⟩ := hne 4 (by omega)
    simp only [BitVec.add_zero] at h0lt h0ne
    cases k with
    | sb =>
      unfold bioWriteByte
      exact ⟨bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h0lt h0ne,
             bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h2lt h2ne,
             bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h4lt h4ne⟩
    | sh =>
      unfold bioWriteHalf
      exact ⟨bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h0lt h0ne,
             bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h2lt h2ne,
             bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h4lt h4ne⟩
    | sw =>
      unfold bioWriteWord32
      exact ⟨bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h0lt h0ne,
             bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h2lt h2ne,
             bioWriteMasked_readWord32_ne cid _ _ _ _ _ haHi h4lt h4ne⟩
  · intro k rs1 rs2 imm64 hop _
    have hlatLo : (verifyLatchedAt off).extractLsb' 0 16 = verifyHwAt off := by
      unfold verifyLatchedAt verifyW32At
      dsimp only
      split <;> wnf_bv
    have hdecLat : bioDecode ((verifyLatchedAt off).extractLsb' 0 16) (verifyLatchedAt off) =
        some d := by
      rw [hlatLo]
      unfold verifyLatchedAt
      dsimp only
      by_cases h32 : ((verifyHwAt off).extractLsb' 0 2 == 3#2) = true
      · have hne : ((verifyHwAt off).extractLsb' 0 2 != 3#2) = false := by
          simp [bne, h32]
        rw [hne, Bool.and_false, ite_eq_right (by decide)]
        exact hdec
      · unfold bioDecode at hdec ⊢
        rw [ite_eq_right h32] at hdec ⊢
        exact hdec
    have hbr := isBranch_of_picoBranch hdecLat hop
    dsimp only at hbr
    rw [hlatLo] at hbr
    rw [← hszEq, hnextNb] at hopChk
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopChk
    rw [hbr, ite_eq_left rfl, hdec] at hopChk
    dsimp only at hopChk
    rw [hpureD] at hopChk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopChk
    rw [hop] at hopChk
    cases k <;> (
      dsimp only [PicoBranchKind.toOp] at hopChk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hopChk
      obtain ⟨⟨htgtBnd, hnoqTgt⟩, hhiChk⟩ := hopChk
      have htgtEq : (BitVec.ofNat 32 off + imm64.toBitVec.setWidth 32) &&& ~~~1#32 =
          BitVec.ofNat 32 ((BitVec.ofNat 32 off +
            imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have htgtEven : ((BitVec.ofNat 32 off +
          imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by wnf_omega
      refine ⟨?_, ?_⟩
      · rw [htgtEq]
        exact noQuantaRdAt_verify_text_of_fastNoQ cid sh hload _ htgtEven
          (by omega) (by omega) hnoqTgt
      · intro hodd
        have hoddN : ((BitVec.ofNat 32 off +
            imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat / 2 % 2 = 1 := by
          simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
            Nat.one_and_eq_mod_two, bne_iff_ne] at hodd
          omega
        rw [show (((BitVec.ofNat 32 off + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat / 2 %
          2 == 1) = true from
          beq_iff_eq.mpr hoddN] at hhiChk
        simp only [↓reduceIte] at hhiChk
        rw [hnextAddr, bioReadWord32_verify_text cid sh hload (off + d.size) (by omega),
          verifyImgWords_getD_eq ((off + d.size) / 4) (by omega)]
        have hHi : ∀ a b : BitVec 16, (a ++ b).extractLsb' 16 16 = a := fun a b => by wnf_bv
        rw [hHi]
        have htoNat : (0#16 ++ verifyHwAt (4 * ((off + d.size) / 4) + 2)).toNat =
            (verifyHwAt (((off + d.size) / 4) * 4 + 2)).toNat := by
          rw [Nat.mul_comm 4]
          wnf_omega
        exact fastNoQNat_sound _ (by rw [htoNat]; exact hhiChk))

/-! ## 4. Static `StepPrecondStream` for the 5 BIO IO `c.mv` PCs and `0x0b9a` Halt Trap -/

private theorem verify_io_noq_ok :
    [0x9ee, 0x9f8, 0xb8e, 0xb96, 0xb98].all (fun off =>
      fastNoQNat (verifyLatchedNatAt (off + 2))) = true := by decide

private theorem verify_trap_0b9a_ok :
    let dec := decodeStage1Eval (verifyLatchedAt 0x0b9a)
    let r1 := dec.decoded_rs1
    let r2 := dec.decoded_rs2
    ((bioDecode (verifyHwAt 0x0b9a) (verifyW32At 0x0b9a)).isNone &&
      (r1 != 20#5) && (r2 != 20#5) && (r1 != 30#5) && (r2 != 30#5) &&
      (r1 != 16#5) && (r1 != 17#5) && (r1 != 18#5) && (r1 != 19#5) &&
      (r2 != 16#5) && (r2 != 17#5) && (r2 != 18#5) && (r2 != 19#5)) = true := by decide

/-- `StepPrecondStream` for any of the 5 compressed `c.mv` (`.ADD`) BIO IO instructions
(`0x9ee`, `0x9f8`, `0xb8e`, `0xb96`, `0xb98`). -/
theorem stepPrecondStream_of_io_cmv
    {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {off : Nat} {d : DecodedBioInstr} {rd rs1 rs2 : Reg}
    (hload : VerifyImageLoaded cid sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 off)
    (hmem : off ∈ [0x9ee, 0x9f8, 0xb8e, 0xb96, 0xb98])
    (hdec : bioDecode (verifyHwAt off) (verifyW32At off) = some d)
    (hwf : bioWellFormedInstr d = true) (hsz : d.size = 2)
    (hop : d.instr.op = .ADD rd rs1 rs2) :
    ∀ e : BioCoreEnv, StepPrecondStream cid c sh e := by
  intro e
  have hoffB : off % 2 = 0 ∧ off + 4 ≤ 2972 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have hlt : off < 2 ^ 32 := by omega
    wnf_omega
  have hfh : bioFetchHalf cid sh (BitVec.ofNat 32 off) = verifyHwAt off :=
    bioFetchHalf_verify cid sh hload off (by omega)
  have hfw : bioFetchWord32 cid sh (BitVec.ofNat 32 off) = verifyW32At off :=
    bioFetchWord32_verify cid sh hload off (by omega) (by omega)
  have hnoq := List.all_eq_true.mp verify_io_noq_ok off hmem
  have hnextAddr : BitVec.ofNat 32 off + BitVec.ofNat 32 2 = BitVec.ofNat 32 (off + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold StepPrecondStream StepPrecond
  rw [hnt, hnp]
  simp only [Bool.false_eq_true, ↓reduceIte, hpc32, hfh, hfw, hdec, hsz, hnextAddr]
  refine ⟨⟨bioWellFormedInstr_implies_refinable hwf,
    noQuantaRdAt_verify_of_fastNoQ cid sh hload (off + 2) (by omega) (by omega) (by omega) hnoq,
    fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h⟩,
    fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h⟩

/-- Halt trap step at `0x0b9a` (`0x0000#16`) with full `StepPrecondStream` discharge. -/
theorem verifyBioExec_halt_0b9a (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hload : VerifyImageLoaded cid sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0b9a#32) :
    VerifyBioExec cid c sh { c with trapped := true } sh [env] := by
  have hchk := verify_trap_0b9a_ok
  dsimp only at hchk
  simp only [Bool.and_eq_true, bne_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnone, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hchk
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 0x0b9a := by
    rw [hpc]; decide
  have hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = verifyHwAt 0x0b9a := by
    rw [hpc32]; exact bioFetchHalf_verify cid sh hload 0x0b9a (by decide)
  have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = verifyW32At 0x0b9a := by
    rw [hpc32]; exact bioFetchWord32_verify cid sh hload 0x0b9a (by decide) (by decide)
  have hdecNone : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
    rw [hfh, hfw]; exact Option.isNone_iff_eq_none.mp hnone
  have hpre : ∀ e : BioCoreEnv, StepPrecondStream cid c sh e := fun e => by
    unfold StepPrecondStream StepPrecond
    rw [hnt, hnp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdecNone, hpc32, picoLatchedWord_verify cid sh hload 0x0b9a (by decide) (by decide),
      picoDecodeAll_rs1_eq, picoDecodeAll_rs2_eq]
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, trivial⟩
  have hstep : stepCore cid c sh env = ({ c with trapped := true }, sh, .trapped) := by
    unfold stepCore
    rw [hnt, hnp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdecNone]
  exact .trapStep hpre hstep

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
