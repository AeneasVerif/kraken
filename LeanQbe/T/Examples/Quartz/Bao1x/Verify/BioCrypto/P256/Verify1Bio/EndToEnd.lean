/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# End-to-End 1-BIO NIST P-256 ECDSA Verify (`p256_verify_1core`)

Top-level **ZERO-Kraken-semantics** verification headlines for the linked Baochip-1x 1-BIO
NIST P-256 ECDSA signature verification firmware binary **`p256_verify_1core`** (`3,364` bytes:
`[0x0000, 0x0b9a)` `.text`, `0x0b9a` `0x0000` halt trap, `[0x0b9c, 0x0d24)` `.rodata`):

1. **Initial state & concrete non-vacuity witness** (`Verify1BioInit`,
   `p256_verify_1bio_init_exists`, `p256_verify_1bio_system_init_exists`).
2. **Pure `BioIsa.stepCore` / `bioCoreSteps` end-to-end refinement**
   (`p256_verify_1bio_bioCoreSteps`): exact refinement to `BoringSsl.Ref.ecdsaP256VerifyFixed`
   on FIFO 2 (`1#32` iff valid, `0#32` otherwise), exact cycle delta on FIFO 3, clean halt
   at `pc = 0x0b9a#32` (`trapped = true`), `.text`/`.rodata` preservation (`VerifyImageLoaded`),
   and full shared-state framing (`VerifySharedFrame`).
3. **`BioSystemSteps` lift** (`p256_verify_1bio_bioSystemSteps`): core 0 execution using
   **ONLY `.coreStep 0 clk`** events (ZERO `.host _` events).
4. **Concurrency safety (`Safely`) & fair termination (`LiveRank`)**
   (`p256_verify_1bio_safely`, `p256_verify_1bio_fair_terminates`) with real step-countdown
   rank and explicit `CoreFair evs 0`.
5. **Direct fabricated Quartz `1,202`-FF `qPicoRv32` lift**
   (`p256_verify_1bio_qPicoRv32_end_to_end`): `runPicoCoreStream` + `CoreBoundaryRel` +
   `StreamSampleAligned`, completely discharging `StepPrecondStream` (ZERO `StepPrecondStream`
   hypothesis in the public theorem!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

/-! ## 1. Pure Initial-State Predicate, Expected Verdict, & Non-Vacuity Witnesses -/

/-- Exact 32-bit FIFO 2 verdict word matching `BoringSsl.Ref.ecdsaP256VerifyFixed` on little-endian
8-word inputs `(sWs, rWs, zWs, qxWs, qyWs)`. -/
def VerifyExpectedWord (sWs rWs zWs qxWs qyWs : List (BitVec 32)) : BitVec 32 :=
  if ecdsaP256VerifyFixed
      (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
      (ecdsaNatToBe32 (words32Nat zWs))
      (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs))
    then 1#32 else 0#32

/-- Pure BIO architectural initial state predicate for core `cid` executing `p256_verify_1core`
on 40 input words `sWs ++ rWs ++ zWs ++ qxWs ++ qyWs` preloaded in FIFO 0. -/
def Verify1BioInit (cid : CoreId) (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  sWs.length = 8 ∧ rWs.length = 8 ∧ zWs.length = 8 ∧ qxWs.length = 8 ∧ qyWs.length = 8 ∧
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32 ∧
  VerifyImageLoaded cid sh ∧
  (sh.fifos.get 0).entries = sWs ++ rWs ++ zWs ++ qxWs ++ qyWs ∧
  (sh.fifos.get 2).entries = [] ∧
  (sh.fifos.get 3).entries = []

/-- Concrete initial 4 KiB IMEM containing the exact `841` 32-bit words of `p256_verify_1core`. -/
noncomputable def verifyInitImem : Imem :=
  ⟨(List.range 841).map fun i => (BitVec.ofNat 10 i, verifyImgWords.getD i 0#32)⟩

private theorem lookup_map_range_bv10 (f : Nat → BitVec 32) :
    ∀ (n i : Nat), n ≤ 1024 → i < n →
      List.lookup (BitVec.ofNat 10 i) ((List.range n).map fun j => (BitVec.ofNat 10 j, f j)) =
        some (f i) := by
  intro n
  induction n with
  | zero =>
    intro i _ hi
    cases hi
  | succ m ih =>
    intro i hle hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hlookupApp : ∀ (xs : List (BitVec 10 × BitVec 32)) (p : BitVec 10 × BitVec 32)
        (k : BitVec 10),
        List.lookup k (xs ++ [p]) =
          match List.lookup k xs with
          | some v => some v
          | none => List.lookup k [p] := by
      intro xs p k
      induction xs with
      | nil => rfl
      | cons hd tl ihx =>
        simp only [List.cons_append, List.lookup]
        cases k == hd.1
        · exact ihx
        · rfl
    rw [hlookupApp]
    by_cases hlt : i < m
    · rw [ih i (by omega) hlt]
    · have him : i = m := by omega
      subst him
      have hnone : List.lookup (BitVec.ofNat 10 i)
          ((List.range i).map fun j => (BitVec.ofNat 10 j, f j)) = none := by
        have hgo : ∀ (k : Nat), k ≤ i →
            List.lookup (BitVec.ofNat 10 i)
              ((List.range k).map fun j => (BitVec.ofNat 10 j, f j)) = none := by
          intro k
          induction k with
          | zero =>
            intro _
            rfl
          | succ k' ihk =>
            intro hk'
            rw [List.range_succ, List.map_append, List.map_singleton, hlookupApp,
              ihk (by omega)]
            have hne : BitVec.ofNat 10 i ≠ BitVec.ofNat 10 k' := by
              intro hEq
              have hnat := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at hnat
              omega
            simp only [List.lookup, beq_false_of_ne hne]
        exact hgo i (Nat.le_refl i)
      rw [hnone]
      simp [List.lookup]

/-- **Concrete Non-Vacuity Witness (`p256_verify_1bio_init_exists`):**
For ANY core `cid` and ANY 5 8-word inputs `(sWs, rWs, zWs, qxWs, qyWs)`, there exist concrete
`(c₀, sh₀)` satisfying `Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀`. -/
theorem p256_verify_1bio_init_exists (cid : CoreId)
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hsL : sWs.length = 8) (hrL : rWs.length = 8) (hzL : zWs.length = 8)
    (hqxL : qxWs.length = 8) (hqyL : qyWs.length = 8) :
    ∃ c₀ sh₀, Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀ := by
  let c₀ : BioCoreState := {}
  let emptyFifos : Vec4 BioFifo := ⟨{}, {}, {}, {}⟩
  let emptyImems : Vec4 Imem := ⟨{}, {}, {}, {}⟩
  let sh₀ : BioSharedState :=
    { fifos := emptyFifos.set 0 { entries := sWs ++ rWs ++ zWs ++ qxWs ++ qyWs },
      imems := emptyImems.set cid verifyInitImem }
  refine ⟨c₀, sh₀, hsL, hrL, hzL, hqxL, hqyL, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [verify_imageBytes_eq] at hi
    dsimp only [sh₀]
    rw [Vec4.get_set_same]
    unfold WordMem.readWord verifyInitImem
    rw [lookup_map_range_bv10 (fun j => verifyImgWords.getD j 0#32) 841 i (by decide) (by omega)]
  · dsimp only [sh₀]
    rw [Vec4.get_set_same]
  · dsimp only [sh₀]
    rw [Vec4.get_set_of_ne _ (by decide)]
    rfl
  · dsimp only [sh₀]
    rw [Vec4.get_set_of_ne _ (by decide)]
    rfl

/-- Concrete `BioSystem` non-vacuity witness with core 0 enabled and `Verify1BioInit` satisfied. -/
theorem p256_verify_1bio_system_init_exists
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hsL : sWs.length = 8) (hrL : rWs.length = 8) (hzL : zWs.length = 8)
    (hqxL : qxWs.length = 8) (hqyL : qyWs.length = 8) :
    ∃ sys₀ : BioSystem,
      sys₀.coreEnabled.get 0 = true ∧
      Verify1BioInit 0 sWs rWs zWs qxWs qyWs (sys₀.cores.get 0) sys₀.shared := by
  obtain ⟨c₀, sh₀, hInit⟩ :=
    p256_verify_1bio_init_exists 0 sWs rWs zWs qxWs qyWs hsL hrL hzL hqxL hqyL
  let emptyCores : Vec4 BioCoreState := ⟨{}, {}, {}, {}⟩
  let emptyEn : Vec4 Bool := ⟨false, false, false, false⟩
  let sys₀ : BioSystem :=
    { cores := emptyCores.set 0 c₀,
      shared := sh₀,
      coreEnabled := emptyEn.set 0 true }
  refine ⟨sys₀, ?_, ?_⟩
  · dsimp only [sys₀]
    rw [Vec4.get_set_same]
  · dsimp only [sys₀]
    rw [Vec4.get_set_same]
    exact hInit

/-! ## 2. Headline 1: Pure `BioIsa.stepCore` / `bioCoreSteps` End-to-End Refinement -/

private theorem range_map_take (f : Nat → BioCoreEnv) (N₁ N₂ : Nat) :
    ((List.range (N₁ + N₂)).map f).take N₁ = (List.range N₁).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]

private theorem range_map_drop (f : Nat → BioCoreEnv) (N₁ N₂ : Nat) :
    ((List.range (N₁ + N₂)).map f).drop N₁ = (List.range N₂).map (fun k => f (N₁ + k)) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]

private theorem range_map_getD (f : Nat → BioCoreEnv) {N i : Nat} (hi : i < N) :
    ((List.range N).map f).getD i {} = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- **Headline 1 (`p256_verify_1bio_bioCoreSteps`, ZERO Kraken types):**
For ANY core `cid`, ANY valid initial state `Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀`,
and ANY environment stream `envStream : Nat → BioCoreEnv`, executing the exact linked binary
`p256_verify_1core` on `BioIsa.stepCore` for `N` steps (`envsL := (List.range N).map envStream`):
- executes `VerifyBioExec` (with `StepPrecondStream` satisfied at every step and zero pre-halt
  traps) and `bioCoreSteps cid c₀ sh₀ envsL = (c', sh')`,
- traps cleanly at `pc = 0x0b9a#32` (`c'.trapped = true`),
- drains FIFO 0, preserves FIFO 1,
- pushes `[1#32]` to FIFO 2 iff `BoringSsl.Ref.ecdsaP256VerifyFixed` accepts, else `[0#32]`,
- pushes the exact hardware cycle delta `(cid ++ endClk) - (cid ++ startClk)` to FIFO 3,
- preserves `.text`/`.rodata` (`VerifyImageLoaded`) and all external state (`VerifySharedFrame`). -/
theorem p256_verify_1bio_bioCoreSteps
    (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hInit : Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀)
    (envStream : Nat → BioCoreEnv) :
    ∃ (N idxStart idxEnd : Nat) (c' : BioCoreState) (sh' : BioSharedState),
      idxStart < N ∧ idxEnd < N ∧
      let envsL := (List.range N).map envStream
      VerifyBioExec cid c₀ sh₀ c' sh' envsL ∧
      bioCoreSteps cid c₀ sh₀ envsL = (c', sh') ∧
      c'.trapped = true ∧
      c'.pc = 0x0b9a#32 ∧
      (sh'.fifos.get 0).entries = [] ∧
      sh'.fifos.get 1 = sh₀.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [VerifyExpectedWord sWs rWs zWs qxWs qyWs] ∧
      (sh'.fifos.get 3).entries =
        [(BitVec.ofNat 2 cid.val ++ (envStream idxEnd).clkCount) -
         (BitVec.ofNat 2 cid.val ++ (envStream idxStart).clkCount)] ∧
      VerifyImageLoaded cid sh' ∧
      VerifySharedFrame cid sh₀ sh' := by
  rcases hInit with ⟨hsL, hrL, hzL, hqxL, hqyL, hnt, hnp, hpc, hld, hf0, hf2, hf3⟩
  obtain ⟨N₁, idxStart, fC1, fS1, hStartLt, hStage1, hStage2⟩ :=
    p256_verify_1core_twoStage cid c₀ sh₀ sWs rWs zWs qxWs qyWs hsL hrL hzL hqxL hqyL
      hnt hnp hpc hld hf0 hf2 hf3
  let e1 := (List.range N₁).map envStream
  have he1L : e1.length = N₁ := by simp [e1]
  have hEx1 := hStage1 e1 he1L
  obtain ⟨N₂, idxEnd2, fC2, fS2, hEndLt, hRun2⟩ := hStage2 e1 he1L
  let e2 := (List.range N₂).map (fun k => envStream (N₁ + k))
  have he2L : e2.length = N₂ := by simp [e2]
  obtain ⟨hEx2, hTr, hPc', hF0', hF1', hF2', hF3', hLd', hFr'⟩ := hRun2 e2 he2L
  have hSplit : (List.range (N₁ + N₂)).map envStream = e1 ++ e2 := by
    dsimp only [e1, e2]
    rw [← range_map_take envStream N₁ N₂, ← range_map_drop envStream N₁ N₂, List.take_append_drop]
  have hExAll : VerifyBioExec cid c₀ sh₀ (fC2 e2) (fS2 e2)
      ((List.range (N₁ + N₂)).map envStream) := by
    rw [hSplit]
    exact hEx1.transExec hEx2
  have hClkStart : e1.getD idxStart {} = envStream idxStart :=
    range_map_getD envStream hStartLt
  have hClkEnd : e2.getD idxEnd2 {} = envStream (N₁ + idxEnd2) :=
    range_map_getD (fun k => envStream (N₁ + k)) hEndLt
  rw [hClkStart, hClkEnd] at hF3'
  exact ⟨N₁ + N₂, idxStart, N₁ + idxEnd2, fC2 e2, fS2 e2, by omega, by omega,
    hExAll, hExAll.to_bioCoreSteps_fn, hTr, hPc', hF0', hF1', hF2', hF3', hLd', hFr'⟩

/-! ## 3. Headline 2: Core-0 `BioSystemSteps` Lift (`.coreStep 0 clk` ONLY — ZERO `.host _`) -/

/-- **Headline 2 (`p256_verify_1bio_bioSystemSteps`, ZERO Kraken types):**
`BioSystemSteps` lift of `p256_verify_1core` on BIO core 0 using **ONLY `.coreStep 0 clk`**
events (ZERO `.host _` events). -/
theorem p256_verify_1bio_bioSystemSteps
    (sys₀ : BioSystem) (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hEn : sys₀.coreEnabled.get 0 = true)
    (hInit : Verify1BioInit 0 sWs rWs zWs qxWs qyWs (sys₀.cores.get 0) sys₀.shared)
    (clkStream : Nat → BitVec 30) :
    ∃ (N idxStart idxEnd : Nat) (c' : BioCoreState) (sh' : BioSharedState),
      idxStart < N ∧ idxEnd < N ∧
      let clks := (List.range N).map clkStream
      BioSystemSteps (clks.map fun clk => BioEvent.coreStep 0 clk) sys₀
        { sys₀ with cores := sys₀.cores.set 0 c', shared := sh' } ∧
      c'.trapped = true ∧
      c'.pc = 0x0b9a#32 ∧
      (sh'.fifos.get 0).entries = [] ∧
      sh'.fifos.get 1 = sys₀.shared.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [VerifyExpectedWord sWs rWs zWs qxWs qyWs] ∧
      (sh'.fifos.get 3).entries =
        [(0#2 ++ clkStream idxEnd) - (0#2 ++ clkStream idxStart)] ∧
      VerifyImageLoaded 0 sh' ∧
      VerifySharedFrame 0 sys₀.shared sh' := by
  let envStream : Nat → BioCoreEnv := fun i => { quantum := false, clkCount := clkStream i }
  obtain ⟨N, idxStart, idxEnd, c', sh', hStartLt, hEndLt, hEx, _, hTr, hPc', hF0', hF1',
    hF2', hF3', hLd', hFr'⟩ :=
    p256_verify_1bio_bioCoreSteps 0 (sys₀.cores.get 0) sys₀.shared sWs rWs zWs qxWs qyWs
      hInit envStream
  have hSys := hEx.to_bioSystemSteps sys₀ hEn rfl rfl (by
    intro e he
    simp only [List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩
    rfl)
  have hMapEq : ((List.range N).map envStream).map (fun e => BioEvent.coreStep 0 e.clkCount) =
      ((List.range N).map clkStream).map (fun clk => BioEvent.coreStep 0 clk) := by
    simp only [List.map_map, envStream]
    rfl
  rw [hMapEq] at hSys
  exact ⟨N, idxStart, idxEnd, c', sh', hStartLt, hEndLt, hSys, hTr, hPc', hF0', hF1',
    hF2', hF3', hLd', hFr'⟩

/-! ## 4. Headlines 3 & 4: `Safely` Safety & `LiveRank` Fair Termination (`CoreFair evs 0`) -/

/-- Single core-0 step transition on a remaining clock schedule and `BioSystem` state
(ONLY `.coreStep 0 clk`, ZERO `.host _` events). -/
def bioVerifyCore0Step (s s' : List (BitVec 30) × BioSystem) : Prop :=
  ∃ clk rest, s.1 = clk :: rest ∧ s' = (rest, (stepSystem s.2 (.coreStep 0 clk)).1)

/-- Postcondition holding once core 0 completes `p256_verify_1core`. -/
def Verify1BioPost (sys₀ : BioSystem) (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (s : BioSystem) : Prop :=
  (s.cores.get 0).trapped = true ∧
  (s.cores.get 0).pc = 0x0b9a#32 ∧
  (s.shared.fifos.get 0).entries = [] ∧
  s.shared.fifos.get 1 = sys₀.shared.fifos.get 1 ∧
  (s.shared.fifos.get 2).entries = [VerifyExpectedWord sWs rWs zWs qxWs qyWs] ∧
  (s.shared.fifos.get 3).entries.length = 1 ∧
  VerifyImageLoaded 0 s.shared ∧
  VerifySharedFrame 0 sys₀.shared s.shared

/-- Weak fairness predicate for core `cid` in an infinite `BioEvent` schedule `evs`:
core `cid` is scheduled infinitely often (`.coreStep cid _`). -/
def CoreFair (evs : Nat → BioEvent) (cid : CoreId) : Prop :=
  ∀ m : Nat, ∃ j : Nat, m ≤ j ∧ ∃ clk : BitVec 30, evs j = .coreStep cid clk

/-- **Headline 3 (`p256_verify_1bio_safely`, ZERO Kraken-RISCV types):**
`Safely` partial-correctness theorem for `p256_verify_1core` running on BIO core 0 via
`.coreStep 0 clk` transitions. -/
theorem p256_verify_1bio_safely
    (sys₀ : BioSystem) (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hEn : sys₀.coreEnabled.get 0 = true)
    (hInit : Verify1BioInit 0 sWs rWs zWs qxWs qyWs (sys₀.cores.get 0) sys₀.shared)
    (clkStream : Nat → BitVec 30) :
    ∃ N : Nat,
      let clks := (List.range N).map clkStream
      Safely (fun s R => s.1 ≠ [] ∧ ∀ s', bioVerifyCore0Step s s' → R s')
        (fun s => s.1 = [] ∧ Verify1BioPost sys₀ sWs rWs zWs qxWs qyWs s.2)
        (clks, sys₀) := by
  obtain ⟨N, _, _, c', sh', _, _, hSys, hTr, hPc', hF0', hF1', hF2', hF3', hLd', hFr'⟩ :=
    p256_verify_1bio_bioSystemSteps sys₀ sWs rWs zWs qxWs qyWs hEn hInit clkStream
  let sysF : BioSystem := { sys₀ with cores := sys₀.cores.set 0 c', shared := sh' }
  have hPost : Verify1BioPost sys₀ sWs rWs zWs qxWs qyWs sysF := by
    refine ⟨?_, ?_, hF0', hF1', hF2', ?_, hLd', hFr'⟩
    · dsimp only [sysF]
      rw [Vec4.get_set_same]
      exact hTr
    · dsimp only [sysF]
      rw [Vec4.get_set_same]
      exact hPc'
    · rw [hF3']
      rfl
  refine ⟨N, fun s => BioSystemSteps (s.1.map fun clk => .coreStep 0 clk) s.2 sysF,
    hSys, fun s hInv => ?_⟩
  rcases s with ⟨rem, sys⟩
  cases rem with
  | nil =>
    dsimp only at hInv
    cases hInv
    exact Or.inl ⟨rfl, hPost⟩
  | cons clk rest =>
    dsimp only at hInv
    cases hInv with
    | cons hEq hRest =>
      refine Or.inr ⟨fun s' => s' = (rest, (stepSystem sys (.coreStep 0 clk)).1),
        ⟨by simp, fun s' hs' => ?_⟩, fun s' hs' => ?_⟩
      · rcases hs' with ⟨clk', rest', hCons, rfl⟩
        cases hCons
        rfl
      · rw [hs', hEq]
        exact hRest

/-- Extract the index of the `k`-th core-0 event in a fair `BioEvent` schedule `evs`. -/
noncomputable def nthCore0Step (evs : Nat → BioEvent) (hFair : CoreFair evs 0) : Nat → Nat
  | 0 => Classical.choose (hFair 0)
  | k + 1 => Classical.choose (hFair (nthCore0Step evs hFair k + 1))

/-- Extract the `k`-th core-0 clock word from a fair `BioEvent` schedule `evs`. -/
noncomputable def fairCore0Clk (evs : Nat → BioEvent) (hFair : CoreFair evs 0) (k : Nat) :
    BitVec 30 :=
  match evs (nthCore0Step evs hFair k) with
  | .coreStep _ clk => clk
  | _ => 0#30

/-- **Headline 4 (`p256_verify_1bio_fair_terminates`, ZERO Kraken-RISCV types):**
`LiveRank` (`Kraken.WeakFairOn` → `Kraken.LeadsTo`) fair termination for `p256_verify_1core`
on BIO core 0 under ANY fair `BioEvent` schedule `evs` (`CoreFair evs 0`) with real
step-countdown rank `fun i => (t i).1.length` (from `N` down to `0`). -/
theorem p256_verify_1bio_fair_terminates
    (sys₀ : BioSystem) (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hEn : sys₀.coreEnabled.get 0 = true)
    (hInit : Verify1BioInit 0 sWs rWs zWs qxWs qyWs (sys₀.cores.get 0) sys₀.shared)
    (evs : Nat → BioEvent) (hCoreFair : CoreFair evs 0) :
    ∃ N : Nat,
      let clks := (List.range N).map (fairCore0Clk evs hCoreFair)
      ∀ (t : Nat → List (BitVec 30) × BioSystem),
        t 0 = (clks, sys₀) →
        (∀ i, t (i + 1) = t i ∨ bioVerifyCore0Step (t i) (t (i + 1))) →
        (∀ i clk, evs i = .coreStep 0 clk → 0 < (t i).1.length →
          bioVerifyCore0Step (t i) (t (i + 1))) →
        Kraken.LeadsTo (fun _ => True)
          (fun i => (t i).1 = [] ∧ Verify1BioPost sys₀ sWs rWs zWs qxWs qyWs (t i).2) := by
  obtain ⟨N, _, _, c', sh', _, _, hSys, hTr, hPc', hF0', hF1', hF2', hF3', hLd', hFr'⟩ :=
    p256_verify_1bio_bioSystemSteps sys₀ sWs rWs zWs qxWs qyWs hEn hInit
      (fairCore0Clk evs hCoreFair)
  let sysF : BioSystem := { sys₀ with cores := sys₀.cores.set 0 c', shared := sh' }
  have hPost : Verify1BioPost sys₀ sWs rWs zWs qxWs qyWs sysF := by
    refine ⟨?_, ?_, hF0', hF1', hF2', ?_, hLd', hFr'⟩
    · dsimp only [sysF]
      rw [Vec4.get_set_same]
      exact hTr
    · dsimp only [sysF]
      rw [Vec4.get_set_same]
      exact hPc'
    · rw [hF3']
      rfl
  refine ⟨N, fun t hInitT hStepT hSched => ?_⟩
  have hInv : ∀ i, BioSystemSteps ((t i).1.map fun clk => .coreStep 0 clk) (t i).2 sysF := by
    intro i
    induction i with
    | zero =>
      rw [hInitT]
      exact hSys
    | succ k ih =>
      rcases hStepT k with hEq | ⟨clk, rest, hHead, hNext⟩
      · rw [hEq]
        exact ih
      · rw [hHead] at ih
        cases ih with
        | cons hStepSys hRest =>
          rw [hNext]
          simpa only [hStepSys] using hRest
  have hMono : ∀ i, (t (i + 1)).1.length ≤ (t i).1.length := by
    intro i
    rcases hStepT i with hEq | ⟨clk, rest, hHead, hNext⟩
    · rw [hEq]
      exact Nat.le_refl _
    · rw [hNext, hHead]
      simp only [List.length_cons]
      omega
  have hFairRank : Kraken.WeakFairOn (fun i => 0 < (t i).1.length)
      (fun i => (t (i + 1)).1.length < (t i).1.length) := by
    rintro ⟨n, hEnFrom⟩ m
    obtain ⟨j, hmj, clk, hEvj⟩ := hCoreFair (max n m)
    have hpos : 0 < (t j).1.length := hEnFrom j (Nat.le_trans (Nat.le_max_left n m) hmj)
    rcases hSched j clk hEvj hpos with ⟨clk', rest, hHead, hNext⟩
    refine ⟨j, Nat.le_trans (Nat.le_max_right n m) hmj, ?_⟩
    dsimp only
    rw [hNext, hHead]
    simp only [List.length_cons]
    omega
  refine (Kraken.leadsTo_rank_zero_of_wf1 (fun i => (t i).1.length) hMono hFairRank).mono
    (fun _ => id) fun i hZero => ?_
  have hNil : (t i).1 = [] := List.eq_nil_of_length_eq_zero hZero
  have hi := hInv i
  rw [hNil] at hi
  have hEqSys : (t i).2 = sysF := by
    have hNilEq : ∀ {s1 s2 : BioSystem}, BioSystemSteps [] s1 s2 → s1 = s2 := by
      intro s1 s2 h
      cases h
      rfl
    exact hNilEq hi
  rw [hEqSys]
  exact ⟨hNil, hPost⟩

/-! ## 5. Headline 5: Direct Fabricated Quartz `1,202`-FF `qPicoRv32` Lift -/

/-- **Headline 5 (`p256_verify_1bio_qPicoRv32_end_to_end`,
  ZERO Kraken & ZERO `StepPrecondStream`):**
Direct end-to-end refinement of the fabricated Quartz `1,202`-FF `qPicoRv32` RTL
(`runPicoCoreStream` + `CoreBoundaryRel` + `StreamSampleAligned`) executing `p256_verify_1core`
for arbitrary streaming `envs : Nat → BioCoreEnv` and live `readys : Nat → Bool`, completely
discharging `StepPrecondStream` and matching `BoringSsl.Ref.ecdsaP256VerifyFixed`. -/
theorem p256_verify_1bio_qPicoRv32_end_to_end
    (cid : CoreId) (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hLive : BusLive readys) (hRel : CoreBoundaryRel cid q₀ c₀ sh₀)
    (hInit : Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀) :
    ∃ (N₁ N₂ idxStart idxEnd K : Nat) (stepEnvs : List BioCoreEnv)
      (q' : PicoRv32State) (c' : BioCoreState) (sh' : BioSharedState),
      idxStart < N₁ ∧ idxEnd < N₂ ∧
      stepEnvs.length = N₁ + N₂ ∧
      K ≥ N₁ + N₂ ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      bioCoreSteps cid c₀ sh₀ stepEnvs = (c', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x0b9a#32 ∧
      (sh'.fifos.get 0).entries = [] ∧
      sh'.fifos.get 1 = sh₀.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [VerifyExpectedWord sWs rWs zWs qxWs qyWs] ∧
      (sh'.fifos.get 3).entries =
        [(BitVec.ofNat 2 cid.val ++ (stepEnvs.getD (N₁ + idxEnd) {}).clkCount) -
         (BitVec.ofNat 2 cid.val ++ (stepEnvs.getD idxStart {}).clkCount)] ∧
      VerifyImageLoaded cid sh' ∧
      VerifySharedFrame cid sh₀ sh' := by
  rcases hInit with ⟨hsL, hrL, hzL, hqxL, hqyL, hnt, hnp, hpc, hld, hf0, hf2, hf3⟩
  obtain ⟨N₁, idxStart, fC1, fS1, hStartLt, hStage1, hStage2⟩ :=
    p256_verify_1core_twoStage cid c₀ sh₀ sWs rWs zWs qxWs qyWs hsL hrL hzL hqxL hqyL
      hnt hnp hpc hld hf0 hf2 hf3
  let Post : List BioCoreEnv → List BioCoreEnv → BioCoreState → BioSharedState → Prop :=
    fun e1 e2 c' sh' =>
      ∃ idxEnd : Nat,
        idxEnd < e2.length ∧
        c'.pc = 0x0b9a#32 ∧
        (sh'.fifos.get 0).entries = [] ∧
        sh'.fifos.get 1 = sh₀.fifos.get 1 ∧
        (sh'.fifos.get 2).entries = [VerifyExpectedWord sWs rWs zWs qxWs qyWs] ∧
        (sh'.fifos.get 3).entries =
          [(BitVec.ofNat 2 cid.val ++ (e2.getD idxEnd {}).clkCount) -
           (BitVec.ofNat 2 cid.val ++ (e1.getD idxStart {}).clkCount)] ∧
        VerifyImageLoaded cid sh' ∧
        VerifySharedFrame cid sh₀ sh'
  have hStage2Pack : ∀ e1 : List BioCoreEnv, e1.length = N₁ →
      ∃ (N₂ : Nat) (fC2 : List BioCoreEnv → BioCoreState) (fS2 : List BioCoreEnv → BioSharedState),
        ∀ e2 : List BioCoreEnv, e2.length = N₂ →
          VerifyBioExec cid (fC1 e1) (fS1 e1) (fC2 e2) (fS2 e2) e2 ∧
          (fC2 e2).trapped = true ∧
          Post e1 e2 (fC2 e2) (fS2 e2) := by
    intro e1 he1L
    obtain ⟨N₂, idxEnd, fC2, fS2, hEndLt, hR2⟩ := hStage2 e1 he1L
    refine ⟨N₂, fC2, fS2, fun e2 he2L => ?_⟩
    obtain ⟨hEx2, hTr2, hPc2, hF0, hF1, hF2, hF3, hLd2, hFr2⟩ := hR2 e2 he2L
    exact ⟨hEx2, hTr2, ⟨idxEnd, he2L ▸ hEndLt, hPc2, hF0, hF1, hF2, hF3, hLd2, hFr2⟩⟩
  obtain ⟨e1, e2, K, q', c', sh', he1L, hK, hAlign, hRun, hSteps, _, hRel', hTr,
    ⟨idxEnd, hEndLt, hPc', hF0', hF1', hF2', hF3', hLd', hFr'⟩⟩ :=
    qPicoRv32_of_twoStage_verifyBioExec (Post := Post) hStage1 hStage2Pack q₀ envs readys t₀
      hLive hRel
  have hGet1 : (e1 ++ e2).getD idxStart {} = e1.getD idxStart {} := by
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : idxStart < e1.length)]
  have hGet2 : (e1 ++ e2).getD (N₁ + idxEnd) {} = e2.getD idxEnd {} := by
    have hge : e1.length ≤ N₁ + idxEnd := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, he1L,
      Nat.add_sub_cancel_left]
  rw [← hGet1, ← hGet2] at hF3'
  refine ⟨N₁, e2.length, idxStart, idxEnd, K, e1 ++ e2, q', c', sh', hStartLt, hEndLt,
    by rw [List.length_append, he1L], ?_, hAlign, hRun, hSteps, hRel', hTr, hPc',
    hF0', hF1', hF2', hF3', hLd', hFr'⟩
  rw [List.length_append, he1L] at hK
  exact hK

/-! ## 6. Explicit FIPS 186-4 Soundness/Completeness & Honest `qImemRam` Framing -/

/-- Soundness & completeness characterization of `VerifyExpectedWord`: FIFO 2 outputs `1#32`
if and only if `BoringSsl.Ref.ecdsaP256VerifyFixed` accepts. -/
theorem verifyExpectedWord_eq_one_iff (sWs rWs zWs qxWs qyWs : List (BitVec 32)) :
    VerifyExpectedWord sWs rWs zWs qxWs qyWs = 1#32 ↔
      ecdsaP256VerifyFixed
        (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
        (ecdsaNatToBe32 (words32Nat zWs))
        (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs)) = true := by
  unfold VerifyExpectedWord
  cases h : ecdsaP256VerifyFixed
      (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
      (ecdsaNatToBe32 (words32Nat zWs))
      (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs))
  · simp
  · simp

/-- Rejection characterization of `VerifyExpectedWord`: FIFO 2 outputs `0#32` if and only if
`BoringSsl.Ref.ecdsaP256VerifyFixed` rejects. -/
theorem verifyExpectedWord_eq_zero_iff (sWs rWs zWs qxWs qyWs : List (BitVec 32)) :
    VerifyExpectedWord sWs rWs zWs qxWs qyWs = 0#32 ↔
      ecdsaP256VerifyFixed
        (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
        (ecdsaNatToBe32 (words32Nat zWs))
        (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs)) = false := by
  unfold VerifyExpectedWord
  cases h : ecdsaP256VerifyFixed
      (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
      (ecdsaNatToBe32 (words32Nat zWs))
      (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs))
  · simp
  · simp

/-- **Headline 6 (`p256_verify_1bio_sound_and_complete`, ZERO Kraken types):**
Explicit FIPS 186-4 ECDSA P-256 verification **soundness and completeness**:
running `p256_verify_1core` on `BioIsa.stepCore` halts at `0x0b9a#32` and pushes `[1#32]` to
FIFO 2 iff `BoringSsl.Ref.ecdsaP256VerifyFixed` accepts (and `[0#32]` iff it rejects). -/
theorem p256_verify_1bio_sound_and_complete
    (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hInit : Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀)
    (envStream : Nat → BioCoreEnv) :
    ∃ (N : Nat) (c' : BioCoreState) (sh' : BioSharedState),
      let envsL := (List.range N).map envStream
      bioCoreSteps cid c₀ sh₀ envsL = (c', sh') ∧
      c'.trapped = true ∧
      c'.pc = 0x0b9a#32 ∧
      ((sh'.fifos.get 2).entries = [1#32] ↔
        ecdsaP256VerifyFixed
          (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
          (ecdsaNatToBe32 (words32Nat zWs))
          (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs)) = true) ∧
      ((sh'.fifos.get 2).entries = [0#32] ↔
        ecdsaP256VerifyFixed
          (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
          (ecdsaNatToBe32 (words32Nat zWs))
          (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs)) = false) := by
  obtain ⟨N, _, _, c', sh', _, _, _, hSteps, hTr, hPc', _, _, hF2', _, _, _⟩ :=
    p256_verify_1bio_bioCoreSteps cid c₀ sh₀ sWs rWs zWs qxWs qyWs hInit envStream
  refine ⟨N, c', sh', hSteps, hTr, hPc', ?_, ?_⟩
  · rw [hF2']
    simpa only [List.cons.injEq, and_true] using
      verifyExpectedWord_eq_one_iff sWs rWs zWs qxWs qyWs
  · rw [hF2']
    simpa only [List.cons.injEq, and_true] using
      verifyExpectedWord_eq_zero_iff sWs rWs zWs qxWs qyWs

/-- **Headline 7 (`p256_verify_1bio_qImemRam_framing`, ZERO Kraken types):**
Honest `qImemRam` framing and fabricated RTL end-to-end bundle for `p256_verify_1core`:
1. Fabricated `qImemRam` (`Ram_1rw_s + rbspmux`) wrapper transparency (`qImemRam_transparent`),
   ATPG flop observability irrelevance (`qImemRam_obs_irrelevant`), and multi-cycle closed-loop
   equivalence to `SimpleImemState` (`imemClosedRun_equiv_simple`).
2. Full `qPicoRv32` (`1,202`-FF) execution preserving all `841` `.text`/`.rodata` words in core
   `cid`'s private 4 KiB IMEM (`VerifyImageLoaded cid sh'`) and all other cores' IMEMs, host RAM,
   GPIO, events, and FIFO 1 (`VerifySharedFrame cid sh₀ sh'`). -/
theorem p256_verify_1bio_qImemRam_framing
    (cid : CoreId) (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hLive : BusLive readys) (hRel : CoreBoundaryRel cid q₀ c₀ sh₀)
    (hInit : Verify1BioInit cid sWs rWs zWs qxWs qyWs c₀ sh₀) :
    (∀ (st₁ st₂ : ImemRamState) (inp : ImemRamIn),
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ (tickNegs : Nat → BitVec 1) (ramtrms : Nat → BitVec 16)
        (accs : Nat → ImemAccess) (cs0 : ImemClosedState) (k : Nat),
      (imemClosedStateAt tickNegs ramtrms accs cs0 k).toSimple =
        simpleImemStateAt accs cs0.toSimple k ∧
      imemClosedOutAt tickNegs ramtrms accs cs0 k = simpleImemOutAt accs cs0.toSimple k) ∧
    ∃ (N₁ N₂ K : Nat) (stepEnvs : List BioCoreEnv)
      (q' : PicoRv32State) (c' : BioCoreState) (sh' : BioSharedState),
      stepEnvs.length = N₁ + N₂ ∧
      K ≥ N₁ + N₂ ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x0b9a#32 ∧
      (sh'.fifos.get 2).entries = [VerifyExpectedWord sWs rWs zWs qxWs qyWs] ∧
      VerifyImageLoaded cid sh' ∧
      VerifySharedFrame cid sh₀ sh' := by
  obtain ⟨N₁, N₂, _, _, K, stepEnvs, q', c', sh', _, _, hLen, hK, hAlign, hRun, _, hRel',
    hTr, hPc', _, _, hF2', _, hLd', hFr'⟩ :=
    p256_verify_1bio_qPicoRv32_end_to_end cid q₀ c₀ sh₀ envs readys t₀ sWs rWs zWs qxWs qyWs
      hLive hRel hInit
  exact ⟨qImemRam_obs_irrelevant, imemClosedRun_equiv_simple,
    ⟨N₁, N₂, K, stepEnvs, q', c', sh', hLen, hK, hAlign, hRun, hRel', hTr, hPc', hF2',
      hLd', hFr'⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
