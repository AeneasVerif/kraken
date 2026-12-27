/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine

/-!
# X25519 3-Core End-to-End Verification (`x25519_3bio`)

Zero-hypothesis, zero-Kraken-TCB end-to-end verification of the real linked 3-core Baochip-1x BIO
X25519 firmware (`x25519_3core_c0`, `x25519_3core_c1`, `x25519_3core_c2`, `coreEnabled = 7#4`):

1. **`x25519_3bio_contract : BioSystemX25519Contract .x25519_3bio`:**
   Complete parametric `VexPerspective.BioCryptoOpContract` (arbitrary-interleaving `Inv`,
   IMEM preservation, zero pre-done traps on all 4 cores, monotone `Done`, exact 8-word
   `FIFO2 = x25519SpecWords kW uW`, 1-word `FIFO3` cycle count, constructive `.coreStep`-only
   reachability, and 4-core timing-only constant time).
2. **`x25519_3bio_end_to_end` & `x25519_3bio_end_to_end_bytes`:**
   Constructive `BioSystemSteps` execution using **ONLY `.coreStep cid clk`** events
   (ZERO `.host _` events, ZERO SafeGCD assumptions) refining RFC 7748 `X25519.x25519Spec`.
3. **`x25519_3bio_trace_safe` & `x25519_3bio_safely`:**
   Arbitrary-interleaving safety (`Safely cryptoEnvStepTrans`) over all `IsCryptoEnvBioEvent`s.
4. **`x25519_3bio_fair_terminates`:**
   Deadlock-free fair termination (`WeakFairOn` → `LeadsTo`) via `KahnRun3.rank`.
5. **`x25519_3bio_constant_time`:**
   Uniform 4-core PC trace independence across all secret `(k, u)` pairs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open Kraken (WeakFairOn LeadsTo)
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

public section

/-! ## 1. `MultiCoreExecSpec` & `BioSystemX25519Contract .x25519_3bio` -/

/-- Complete zero-Kraken-TCB `MultiCoreExecSpec` for 3-core X25519 (`x25519_3bio`, `mask = 7#4`). -/
noncomputable def x25519_3bio_spec :
    MultiCoreExecSpec (List (BitVec 32) × List (BitVec 32)) 7#4
      (TargetImemsLoaded .x25519_3bio) (fun inp => inp.1.length = 8 ∧ inp.2.length = 8)
      feedX25519Inputs (fun inp => x25519SpecWords inp.1 inp.2) :=
  x25519KahnRun3.toMultiCoreSpec x25519KahnRun3_lastPc

/-- Complete zero-Kraken-TCB `BioSystemX25519Contract .x25519_3bio` (`BioCryptoOpContract`)
discharged directly from the linked 3-core firmware binaries with zero unproven hypotheses. -/
noncomputable def x25519_3bio_contract : BioSystemX25519Contract .x25519_3bio :=
  x25519KahnRun3.toContract x25519KahnRun3_lastPc

private theorem x25519_3bio_spec_KDone : x25519_3bio_spec.KDone = KahnDone3 :=
  x25519KahnRun3.toMultiCoreSpec_KDone x25519KahnRun3_lastPc

private theorem x25519_3bio_contract_Done : x25519_3bio_contract.Done = KahnDone3 :=
  x25519KahnRun3.toContract_Done x25519KahnRun3_lastPc

/-! ## 2. Zero-Hypothesis `.coreStep`-Only End-to-End Correctness (Word & Byte APIs) -/

/-- **Zero-Hypothesis 3-Core End-to-End `BioSystemSteps` Theorem (`x25519_3bio`, word API):**
For ANY 8-word `(kW, uW)` and ANY clean ready 3-core `BioSystem` (`coreEnabled = 7#4`,
`TargetImemsLoaded .x25519_3bio`), there exists an explicit `.coreStep`-only schedule `evs`
(ZERO `.host _` events, ZERO SafeGCD hypotheses) executing `x25519_3core_c{0,1,2}` to halt
(`(bioDone.cores.get 0).trapped = true`) with IMEMs preserved,
`FIFO2 = x25519SpecWords kW uW`, and 1-word cycle count in `FIFO3`. -/
theorem x25519_3bio_end_to_end {kW uW : List (BitVec 32)} {bio0 : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (kW, uW) bio0) bioDone ∧
      TargetImemsLoaded .x25519_3bio bioDone.shared.imems ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  let spec := x25519_3bio_spec
  let bioDone := runTrace (feedX25519Inputs (kW, uW) bio0) spec.waveEvs
  have hSteps : BioSystemSteps spec.waveEvs (feedX25519Inputs (kW, uW) bio0) bioDone :=
    bioSystemSteps_of_runTrace _ _
  have hEvs : ∀ ev ∈ spec.waveEvs, IsCryptoEnvBioEvent ev := fun ev he => by
    obtain ⟨_, _, rfl⟩ := spec.wave_only_coreStep ev he
    trivial
  have hSafe := x25519_3bio_contract.trace_safe ⟨hk, hu⟩ hReady hEvs hSteps
  have hDone : KahnDone3 bioDone :=
    x25519_3bio_spec_KDone ▸ spec.wave_reaches_done (kW, uW) bio0 ⟨hk, hu⟩ hReady
  have hOut := x25519_3bio_contract.done_exact_output (kW, uW) bioDone hSafe.1
    (x25519_3bio_contract_Done.symm ▸ hDone)
  exact ⟨spec.waveEvs, bioDone, spec.wave_only_coreStep, hSteps, hSafe.2.1, hDone, hOut.1, hOut.2.2⟩

/-- **Zero-Hypothesis 3-Core End-to-End `BioSystemSteps` Theorem (`x25519_3bio`, 32-byte API):**
For ANY 32-byte little-endian `(k, u)` and ANY ready 3-core `BioSystem`, executes via
`.coreStep`-only events (ZERO `.host _` events) to halted Core 0 with
`FIFO2 = bytesToWords32 (X25519.x25519Spec k u)` (`words32ToBytes FIFO2 = X25519.x25519Spec k u`)
and 1-word cycle count in `FIFO3`. -/
theorem x25519_3bio_end_to_end_bytes {k u : List UInt8} {bio0 : BioSystem}
    (hk : k.length = 32) (hu : u.length = 32)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (bytesToWords32 k, bytesToWords32 u) bio0) bioDone ∧
      TargetImemsLoaded .x25519_3bio bioDone.shared.imems ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        bytesToWords32 (X25519.x25519Spec k u) ∧
      VexPerspective.words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        X25519.x25519Spec k u ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hkW : (bytesToWords32 k).length = 8 := by
    rw [bytesToWords32_length, hk]
  have huW : (bytesToWords32 u).length = 8 := by
    rw [bytesToWords32_length, hu]
  obtain ⟨evs, bioDone, hCore, hSteps, hIm, hTr, hF2, hF3⟩ :=
    x25519_3bio_end_to_end hkW huW hReady
  have hSpecEq : x25519SpecWords (bytesToWords32 k) (bytesToWords32 u) =
      bytesToWords32 (X25519.x25519Spec k u) := by
    unfold x25519SpecWords
    rw [words32ToBytes_bytesToWords32 k (by omega), words32ToBytes_bytesToWords32 u (by omega)]
  have hF2' : (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
      bytesToWords32 (X25519.x25519Spec k u) := hF2.trans hSpecEq
  have hBytes : VexPerspective.words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
      X25519.x25519Spec k u := by
    rw [hF2', words32ToBytes_bytesToWords32 _ (by rw [x25519Spec_length])]
  exact ⟨evs, bioDone, hCore, hSteps, hIm, hTr, hF2', hBytes, hF3⟩

/-! ## 3. Arbitrary-Interleaving Safety (`Safely`), Fair Termination (`LiveRank`) & Constant Time -/

/-- **Arbitrary-Interleaving Trace Safety (`x25519_3bio_trace_safe`):**
Along ANY `BioSystemSteps` trace of non-host `IsCryptoEnvBioEvent`s from `feedX25519Inputs`,
IMEMs remain intact, no core traps before Core 0 halts, and once halted popping 8 words from
`FIFO2` returns exact `x25519SpecWords kW uW` with 1-word cycle count in `FIFO3`. -/
theorem x25519_3bio_trace_safe {kW uW : List (BitVec 32)} {bio0 bio' : BioSystem}
    {evs : List BioEvent} (hk : kW.length = 8) (hu : uW.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedX25519Inputs (kW, uW) bio0) bio') :
    TargetImemsLoaded .x25519_3bio bio'.shared.imems ∧
    (¬ (bio'.cores.get 0).trapped = true → ∀ cid : CoreId, (bio'.cores.get cid).trapped = false) ∧
    ((bio'.cores.get 0).trapped = true →
      (hostPopFifoWords bio' ⟨2, by decide⟩ 8).1 = x25519SpecWords kW uW ∧
      (bio'.shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have h := x25519_3bio_contract.trace_safe ⟨hk, hu⟩ hReady hEvs hSteps
  rw [x25519_3bio_contract_Done] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **`Safely` Safety Theorem for 3-Core X25519 (`x25519_3bio_safely`):**
Arbitrary interleavings of `IsCryptoEnvBioEvent` transitions safely preserve the 3-core Kahn
invariant and guarantee exact `FIFO2 = x25519SpecWords kW uW` and `FIFO3.length = 1` upon halt. -/
theorem x25519_3bio_safely {kW uW : List (BitVec 32)} {bio0 : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => (bio.cores.get 0).trapped = true ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedX25519Inputs (kW, uW) bio0) := by
  have h := bioCryptoOpContract_safely x25519_3bio_contract (inp := (kW, uW)) ⟨hk, hu⟩ hReady
  rw [x25519_3bio_contract_Done] at h
  exact h

/-- **`LiveRank` Fair Termination Theorem (`x25519_3bio_fair_terminates`):**
Under weak fairness on rank-decreasing steps, every infinite `IsCryptoEnvBioEvent` execution of
the real 3-core `x25519_3bio` binaries `LeadsTo` halted Core 0 with exact
`FIFO2 = x25519SpecWords kW uW` and 1-word cycle count in `FIFO3`. -/
theorem x25519_3bio_fair_terminates {kW uW : List (BitVec 32)} {bio0 : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs (kW, uW) bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < x25519KahnRun3.rank (kW, uW) (tr i))
      (fun i => x25519KahnRun3.rank (kW, uW) (tr (i + 1)) <
        x25519KahnRun3.rank (kW, uW) (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  exact x25519KahnRun3.fair_terminates x25519KahnRun3_lastPc (inp := (kW, uW)) ⟨hk, hu⟩ hReady
    tr evs h0 hEv hStep hFair

/-- **Timing-Only Constant-Time Theorem (`x25519_3bio_constant_time`):**
For ANY two 8-word secret input pairs `(k₁, u₁)` and `(k₂, u₂)` starting from the same ready
3-core `BioSystem`, there exists a single secret-independent `.coreStep`-only schedule `evs`
reaching completion on both inputs with **identical per-core PC traces across all 4 cores**. -/
theorem x25519_3bio_constant_time {k₁ u₁ k₂ u₂ : List (BitVec 32)} {bio0 : BioSystem}
    (hk₁ : k₁.length = 8) (hu₁ : u₁.length = 8)
    (hk₂ : k₂.length = 8) (hu₂ : u₂.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (k₁, u₁) bio0) bioDone₁ ∧
      BioSystemSteps evs (feedX25519Inputs (k₂, u₂) bio0) bioDone₂ ∧
      (bioDone₁.cores.get 0).trapped = true ∧
      (bioDone₂.cores.get 0).trapped = true ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedX25519Inputs (k₁, u₁) bio0) evs =
          corePcTrace cid (feedX25519Inputs (k₂, u₂) bio0) evs) :=
  ⟨x25519_3bio_spec.waveEvs,
   runTrace (feedX25519Inputs (k₁, u₁) bio0) x25519_3bio_spec.waveEvs,
   runTrace (feedX25519Inputs (k₂, u₂) bio0) x25519_3bio_spec.waveEvs,
   x25519_3bio_spec.wave_only_coreStep,
   bioSystemSteps_of_runTrace _ _,
   bioSystemSteps_of_runTrace _ _,
   (congrFun x25519_3bio_spec_KDone _).mp
     (x25519_3bio_spec.wave_reaches_done (k₁, u₁) bio0 ⟨hk₁, hu₁⟩ hReady),
   (congrFun x25519_3bio_spec_KDone _).mp
     (x25519_3bio_spec.wave_reaches_done (k₂, u₂) bio0 ⟨hk₂, hu₂⟩ hReady),
   x25519_3bio_spec.wave_pc_ct (k₁, u₁) (k₂, u₂) bio0 ⟨hk₁, hu₁⟩ ⟨hk₂, hu₂⟩ hReady⟩

/-! ## 4. Deadlock-Freedom (`kahn_progress`), `CoreFair` Liveness & Non-Vacuity Witness -/

/-- **Universal Arbitrary-Interleaving Deadlock-Freedom (`x25519_3bio_kahn_progress`):**
Every reachable `x25519StaticKahn3.SInv` progress triple `(p0, p1, p2)` with remaining steps
has at least one unblocked active core (`kahnTagEnabled`). -/
theorem x25519_3bio_kahn_progress {p0 p1 p2 : Nat}
    (hS : x25519StaticKahn3.SInv p0 p1 p2)
    (hRem : p0 < x25519StaticKahn3.tags0.length ∨ p1 < x25519StaticKahn3.tags1.length ∨
      p2 < x25519StaticKahn3.tags2.length) :
    (∃ h0 : p0 < x25519StaticKahn3.tags0.length,
        kahnTagEnabled x25519StaticKahn3.tags0 x25519StaticKahn3.tags1 x25519StaticKahn3.tags2
          p0 p1 p2 (x25519StaticKahn3.tags0[p0]'h0)) ∨
    (∃ h1 : p1 < x25519StaticKahn3.tags1.length,
        kahnTagEnabled x25519StaticKahn3.tags0 x25519StaticKahn3.tags1 x25519StaticKahn3.tags2
          p0 p1 p2 (x25519StaticKahn3.tags1[p1]'h1)) ∨
    (∃ h2 : p2 < x25519StaticKahn3.tags2.length,
        kahnTagEnabled x25519StaticKahn3.tags0 x25519StaticKahn3.tags1 x25519StaticKahn3.tags2
          p0 p1 p2 (x25519StaticKahn3.tags2[p2]'h2)) :=
  x25519StaticKahn3_kahn_progress hS hRem

/-- **Constructive Non-Vacuity Witness (`x25519_3bio_init_exists`):**
Exhibits a concrete `BioSystem` satisfying
`CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio)` with all 3 linked firmware binaries
`x25519_3core_c{0,1,2}` loaded into core IMEMs. -/
theorem x25519_3bio_init_exists :
    ∃ bio0 : BioSystem, CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 := by
  let mkImem : List (BitVec 32) → Imem := fun ws =>
    ⟨(List.range ws.length).map fun i => (BitVec.ofNat 10 i, ws.getD i 0#32)⟩
  have hApp : ∀ {α β : Type} [BEq α] (a b : List (α × β)) (k : α),
      List.lookup k (a ++ b) = (List.lookup k a).or (List.lookup k b) := by
    intro α β _ a b k
    induction a with
    | nil => rfl
    | cons hd tl iha =>
      simp only [List.cons_append, List.lookup]
      cases k == hd.1 with
      | false => exact iha
      | true => rfl
  have hLookup : ∀ (ws : List (BitVec 32)), ws.length ≤ 1024 →
      ∀ (n i : Nat) (hi : i < n) (hn : n ≤ ws.length),
      List.lookup (BitVec.ofNat 10 i)
        ((List.range n).map fun j => (BitVec.ofNat 10 j, ws.getD j 0#32)) =
        some (ws.getD i 0#32) := by
    intro ws hlen n
    induction n with
    | zero => intro i hi _; omega
    | succ m ih =>
      intro i hi hn
      rw [List.range_succ, List.map_append, List.map_singleton, hApp]
      by_cases him : i < m
      · rw [ih i him (by omega)]; rfl
      · have heq : i = m := by omega
        subst heq
        have hnone : ∀ k, k ≤ i → List.lookup (BitVec.ofNat 10 i)
            ((List.range k).map fun j => (BitVec.ofNat 10 j, ws.getD j 0#32)) = none := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k' ihk =>
            rw [List.range_succ, List.map_append, List.map_singleton, hApp, ihk (by omega)]
            have hne : (BitVec.ofNat 10 i == BitVec.ofNat 10 k') = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro he
              have ht := congrArg BitVec.toNat he
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 10),
                Nat.mod_eq_of_lt (by omega : k' < 2 ^ 10)] at ht
              omega
            simp [List.lookup, hne]
        rw [hnone i (Nat.le_refl i)]
        simp [List.lookup]
  have hImOk : ∀ (ci : CoreImg), ci.Loaded (mkImem (imemWordsOfImage ci.img)) := fun ci i hi => by
    have hle : (imemWordsOfImage ci.img).length ≤ 1024 := by
      rw [ci.imemWords_length]; have := ci.hStackGe; have := ci.hStackLe; omega
    unfold WordMem.readWord
    dsimp only [mkImem]
    rw [hLookup (imemWordsOfImage ci.img) hle _ i hi (Nat.le_refl _),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hMkReady : ∀ im0 im1 im2 : Imem, c0Img.Loaded im0 → c1Img.Loaded im1 → c2Img.Loaded im2 →
      ∃ bio0 : BioSystem, CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 := by
    intro im0 im1 im2 h0 h1 h2
    let bio0 : BioSystem :=
      { cores := ⟨{}, {}, {}, {}⟩
        coreEnabled := ⟨true, true, true, false⟩
        shared := { ({} : BioSharedState) with imems := ⟨im0, im1, im2, {}⟩ } }
    refine ⟨bio0, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · intro c; match c with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [bio0, Vec4.get]
    · intro c _; match c with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · intro c h; match c with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp at h
      | ⟨3, _⟩ => rfl
    · intro f; match f with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    · rw [targetImemsLoaded_x25519_3bio_iff]; exact ⟨h0, h1, h2⟩
  exact hMkReady _ _ _ (hImOk c0Img) (hImOk c1Img) (hImOk c2Img)

/-- **Deadlock-Free Per-Core Scheduler-Fair Termination
(`x25519_3bio_fair_terminates_of_coreFair`):**
Using `KrakenKit.CoreFairLiveness` + `x25519_3bio_kahn_progress`, proves that EVERY infinite
`IsCryptoEnvBioEvent` execution in which each active core `cid ∈ {0, 1, 2}` is scheduled infinitely
often (`KrakenKit.ActiveCoresFair evs 7#4`, ZERO rank-decrease fairness assumption!) terminates in
halted Core 0 with exact RFC 7748 output `x25519SpecWords kW uW` in FIFO2 and 1-word cycle count in
FIFO3. -/
theorem x25519_3bio_fair_terminates_of_coreFair {kW uW : List (BitVec 32)} {bio0 : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs (kW, uW) bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : KrakenKit.ActiveCoresFair evs 7#4) :
    LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  exact x25519KahnRun3.fair_terminates_of_coreFair x25519KahnRun3_lastPc
    x25519KahnRun3_waitClrOther (inp := (kW, uW)) ⟨hk, hu⟩ hReady tr evs h0 hEv hStep hFair

/-! ## 5. Fabricated 1,202-FF Quartz `qPicoRv32` Multi-Core Hardware Lift (All 3 Active Cores) -/

/-- Reachable single-core `(BioCoreState, BioSharedState)` states along `bioCoreSteps` for core
`cid` of `x25519_3bio`. -/
@[expose] def X25519_3BioCoreReach (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ stepEnvs : List BioCoreEnv, bioCoreSteps cid c₀ sh₀ stepEnvs = (c, sh)

private theorem bioCoreSteps_append_aux (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    let (c1, sh1) := bioCoreSteps cid c sh e1
    bioCoreSteps cid c sh (e1 ++ e2) = bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreSteps]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact ih c' sh'

/-- **Fabricated 1,202-FF Quartz `qPicoRv32` Per-Core Lift (`x25519_3bio_qPicoRv32_core_lift`):**
Instantiates fabricated `qPicoRv32` RTL streaming refinement (`runPicoCoreStream`) directly onto
all 3 active cores `cid ∈ {0, 1, 2}` running `x25519_3core_c{0,1,2}` from ANY reachable
`x25519_3bio` system state `bio` under arbitrary `BusLive readys` wait states and arbitrary
per-cycle `envs`. Certifies all 3 firmware IMEMs remain intact, `NoQuantumAccess` holds, cores 1/2
never trap, and whenever Core 0 halts on `qPicoRv32`, FIFO2 holds exact RFC 7748
`x25519SpecWords kW uW` and FIFO3 holds the 1-word cycle count. ZERO Kraken types in the signature!
-/
theorem x25519_3bio_qPicoRv32_core_lift (cid : CoreId)
    (hAct : (7#4 : BitVec 4).getLsbD cid.val = true)
    {kW uW : List (BitVec 32)} {bio0 bio : BioSystem} {evs : List BioEvent}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hReach : BioSystemSteps evs (feedX25519Inputs (kW, uW) bio0) bio)
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q₀ (bio.cores.get cid) bio.shared)
    (hPre : ∀ c sh t, X25519_3BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      StepPrecondStream cid c sh (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream cid q₀ bio.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      TargetImemsLoaded .x25519_3bio sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hCInv : x25519_3bio_contract.Inv = x25519KahnRun3.Inv :=
    x25519KahnRun3.toContract_Inv x25519KahnRun3_lastPc
  have hSInv : x25519_3bio_spec.KInv = x25519KahnRun3.Inv :=
    x25519KahnRun3.toMultiCoreSpec_KInv x25519KahnRun3_lastPc
  have hInv0 : x25519KahnRun3.Inv (kW, uW) bio := by
    have h := (x25519_3bio_contract.trace_safe ⟨hk, hu⟩ hR hEv hReach).1
    rwa [hCInv] at h
  have hInvNext : ∀ c sh tRd tWb, X25519_3BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      X25519_3BioCoreReach cid (bio.cores.get cid) bio.shared c' sh' := by
    rintro c sh tRd tWb ⟨es, hes⟩
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [e], ?_⟩
    have h := bioCoreSteps_append_aux cid (bio.cores.get cid) bio.shared es [e]
    rw [hes] at h
    rw [h]
    rfl
  have hStepsPres : ∀ (es : List BioCoreEnv),
      let (c', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared es
      x25519KahnRun3.Inv (kW, uW)
        { bio with cores := bio.cores.set cid c', shared := sh' } := by
    intro es
    have hGen : ∀ (es : List BioCoreEnv) (b : BioSystem),
        x25519KahnRun3.Inv (kW, uW) b →
        let (c', sh') := bioCoreSteps cid (b.cores.get cid) b.shared es
        x25519KahnRun3.Inv (kW, uW)
          { b with cores := b.cores.set cid c', shared := sh' } := by
      intro es
      induction es with
      | nil =>
        intro b hb
        simpa [bioCoreSteps, vec4_set_get_same] using hb
      | cons e rest ih =>
        intro b hb
        simp only [bioCoreSteps]
        have h1 := x25519KahnRun3.stepCore_preserves hb cid hAct e
        rcases hsc : stepCore cid (b.cores.get cid) b.shared e with ⟨c1, sh1, st⟩
        rw [hsc] at h1
        dsimp only at h1
        let b1 : BioSystem := { b with cores := b.cores.set cid c1, shared := sh1 }
        have h2 := ih b1 h1
        have hget : b1.cores.get cid = c1 := Vec4.get_set_same b.cores cid c1
        rw [hget] at h2
        rcases hRes : bioCoreSteps cid c1 sh1 rest with ⟨c', sh'⟩
        rw [hRes] at h2
        dsimp only at h2 ⊢
        simpa [b1, vec4_set_set_same] using h2
    exact hGen es bio hInv0
  have hSpec : ∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
      let (c', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs
      TargetImemsLoaded .x25519_3bio sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
    intro stepEnvs _
    have hK := hStepsPres stepEnvs
    rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨c', sh'⟩
    rw [hRes] at hK
    dsimp only at hK ⊢
    let b' : BioSystem := { bio with cores := bio.cores.set cid c', shared := sh' }
    have hK' : x25519_3bio_spec.KInv (kW, uW) b' := hSInv.symm ▸ hK
    have hIm : TargetImemsLoaded .x25519_3bio sh'.imems :=
      x25519_3bio_spec.imem_preserved (kW, uW) b' hK'
    have hEn' : b'.coreEnabled.get cid = true := by
      rcases hK with ⟨_, _, _, _, _, _, hm⟩
      rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.1.1 cid]; exact hAct
    have hNq : NoQuantumAccess cid c' sh' := by
      have h := x25519_3bio_spec.no_quantum (kW, uW) b' hK' cid hEn'
      simpa [b', Vec4.get_set_same] using h
    refine ⟨hIm, hNq, fun htr => ?_⟩
    by_cases h0 : cid = 0
    · subst h0
      have hDone : x25519_3bio_spec.KDone b' := by
        rw [x25519_3bio_spec_KDone]
        simpa [KahnDone3, b', Vec4.get_set_same] using htr
      have hOut := x25519_3bio_spec.done_exact_output (kW, uW) b' hK' hDone
      exact ⟨rfl, hOut.1, hOut.2.2⟩
    · exfalso
      have hnt := x25519KahnRun3.nonCore0_untrapped hK h0
      simp [Vec4.get_set_same, htr] at hnt
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    bioCoreSteps_to_qPicoRv32_crypto cid q₀ (bio.cores.get cid) bio.shared envs readys t0 n
      hlive hrel (X25519_3BioCoreReach cid (bio.cores.get cid) bio.shared)
      (fun c' sh' => TargetImemsLoaded .x25519_3bio sh'.imems ∧ NoQuantumAccess cid c' sh' ∧
        (c'.trapped = true → cid = 0 ∧
          (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
          (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1))
      ⟨[], rfl⟩ hPre hInvNext hSpec
  rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨c', sh'⟩
  rw [hRes] at hRun hRel' hPost
  exact ⟨K, stepEnvs, q', c', sh', hK, hLen, hAlign, hRes, hRun, hRel', hPost.1, hPost.2.1,
    hPost.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
