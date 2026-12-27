/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnRun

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
