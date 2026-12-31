/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts

/-!
# Multi-Core System-Level Verification of `x25519_4bio` (4 Cores: `c0, c1, c2, c3`, `coreEnabled =
15`)

Wires the full end-to-end 4-core instruction-level proofs from `X25519_4Bio.EndToEnd` directly onto
`BioIsa.BioSystem` (`coreEnabled = ⟨true, true, true, true⟩`, active core mask `15#4`) for the
4 linked Baochip-1x RV32IMC+Zmmul+BIO firmware binaries `x25519_4core_c{0,1,2,3}`, with:
- **ZERO `.host _` events** during crypto execution (pure `.coreStep`-only witnesses),
- **ZERO unproved hypotheses** (unconditional RFC 7748 `X25519.x25519Spec` equivalence), and
- **ZERO Kraken ISA/effect types** in any top-level theorem signature (only standard
  `Kraken.WeakFairOn` / `Kraken.LeadsTo` on `x25519_4core_full_proto_fair_terminates`):

1. `x25519_4core_sys_wellFormed`: static errata & 4 KiB SRAM budget certificates on all 4 images.
2. `x25519_4core_contract`: complete `BioSystemX25519Contract .x25519_4bio`.
3. `x25519_4core_full_proto_safely`: arbitrary-interleaving `Safely` theorem over `BioSystem`.
4. `x25519_4core_full_proto_fair_terminates`: `LiveRank` (`WeakFairOn` → `LeadsTo`) fair
termination.
5. `x25519_4core_biosystem_reaches_spec`: constructive `.coreStep`-only `BioSystemSteps` witness
   reaching halted Core 0 with `FIFO2 = x25519SpecWords k u` and `FIFO3.length = 1`.
6. `x25519_4core_system_uniform_pc_ct`: full-program timing-only constant-time across all 4 cores.
7. `x25519_4core_qPicoRv32_all_cores_lift`: fabricated 1,202-FF Quartz `qPicoRv32` streaming lift.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

public section

/-! ## 1. Static Certificates & Top-Level `BioSystemX25519Contract` -/

/-- **System Well-Formedness & Static Certificates (`x25519_4bio`):**
All 4 linked binaries `x25519_4core_c{0,1,2,3}` pass full Baochip-1x errata & 4 KiB SRAM budget
certificates (`checkBioCryptoImage`). -/
theorem x25519_4core_sys_wellFormed :
    checkBioCryptoImage x25519_4core_c0 = true ∧
    checkBioCryptoImage x25519_4core_c1 = true ∧
    checkBioCryptoImage x25519_4core_c2 = true ∧
    checkBioCryptoImage x25519_4core_c3 = true :=
  ⟨x25519_4core_c0_cert, x25519_4core_c1_cert, x25519_4core_c2_cert, x25519_4core_c3_cert⟩

/-- **Complete Zero-Kraken-TCB `BioSystemX25519Contract` for `x25519_4bio`:**
Unconditionally certifies safety, IMEM preservation, zero pre-halt traps, constructive
`.coreStep`-only reachability to exact RFC 7748 `x25519SpecWords`, and timing-only CT. -/
noncomputable def x25519_4core_contract : BioSystemX25519Contract .x25519_4bio :=
  x25519_4bio_contract

/-! ## 2. Arbitrary-Interleaving Safety, Fair Termination, Reachability & Constant-Time -/

/-- **Arbitrary-Interleaving `Safely` Theorem for `x25519_4bio` on Real `BioSystem`:**
ZERO `.host _` events, ZERO hypotheses, ZERO Kraken TCB types. -/
theorem x25519_4core_full_proto_safely {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core4Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedX25519Inputs (k, u) bio0) :=
  x25519_4bio_safely hk hu hR

/-- **Deadlock-Free Fair Termination (`LiveRank`) for `x25519_4bio` on Real `BioSystem`:**
Every weakly fair infinite `IsCryptoEnvBioEvent` execution reaches `Core4Done` with exact
RFC 7748 output `x25519SpecWords k u` in FIFO2 and 1-word cycle count in FIFO3. -/
theorem x25519_4core_full_proto_fair_terminates {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs (k, u) bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < x25519_4bio_rank (k, u) (tr i))
      (fun i => x25519_4bio_rank (k, u) (tr (i + 1)) < x25519_4bio_rank (k, u) (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  x25519_4bio_fair_terminates hk hu hR tr evs h0 hEv hStep hFair

/-- **Constructive `.coreStep`-Only `BioSystemSteps` Witness Executing All 4 Linked Binaries:**
Starts from any clean 4-core ready state fed with 8-word `(k, u)` and executes ONLY `.coreStep`
events (ZERO `.host _` events, ZERO hypotheses) to halted Core 0 with exact RFC 7748 output
`x25519SpecWords k u` in FIFO2, 1-word cycle count in FIFO3, and all 4 IMEMs intact. -/
theorem x25519_4core_biosystem_reaches_spec {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (k, u) bio0) bioDone ∧
      Core4Done bioDone ∧
      TargetImemsLoaded .x25519_4bio bioDone.shared.imems ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 :=
  x25519_4bio_reaches_spec hk hu hR

/-- **Full-Program 4-Core Timing-Only Constant-Time Theorem (`x25519_4bio`):**
For any two valid 8-word secret inputs `(k₁, u₁)` and `(k₂, u₂)` from any clean ready state,
the `.coreStep`-only schedule reaches `Core4Done` with identical step count and identical
per-core PC traces across all 4 cores `cid ∈ {0, 1, 2, 3}`. -/
theorem x25519_4core_system_uniform_pc_ct {k₁ u₁ k₂ u₂ : List (BitVec 32)} {bio0 : BioSystem}
    (hk₁ : k₁.length = 8) (hu₁ : u₁.length = 8)
    (hk₂ : k₂.length = 8) (hu₂ : u₂.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (k₁, u₁) bio0) bioDone₁ ∧
      BioSystemSteps evs (feedX25519Inputs (k₂, u₂) bio0) bioDone₂ ∧
      Core4Done bioDone₁ ∧ Core4Done bioDone₂ ∧
      ∀ cid : CoreId,
        corePcTrace cid (feedX25519Inputs (k₁, u₁) bio0) evs =
          corePcTrace cid (feedX25519Inputs (k₂, u₂) bio0) evs :=
  x25519_4bio_constant_time hk₁ hu₁ hk₂ hu₂ hR

/-- **Constructive Non-Vacuity Witness (`x25519_4core_init_exists`):**
Exhibits a concrete `BioSystem` satisfying
`CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio)` with all 4 linked firmware binaries
`x25519_4core_c{0,1,2,3}` loaded into core IMEMs. -/
theorem x25519_4core_init_exists :
    ∃ bio0 : BioSystem, CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0 :=
  x25519_4bio_init_exists

/-- **Deadlock-Free Per-Core Fair Termination (`CoreFair`) for `x25519_4bio` on Real `BioSystem`:**
Every infinite `IsCryptoEnvBioEvent` execution in which each core `cid ∈ {0, 1, 2, 3}` is scheduled
infinitely often (`CoreFair evs`, NO rank-decrease fairness hypothesis!) reaches `Core4Done` with
exact RFC 7748 output `x25519SpecWords k u` in FIFO2 and 1-word cycle count in FIFO3. -/
theorem x25519_4core_full_proto_fair_terminates_of_coreFair {k u : List (BitVec 32)}
    {bio0 : BioSystem} (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs (k, u) bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  x25519_4bio_fair_terminates_of_coreFair hk hu hR tr evs h0 hEv hStep hFair

/-! ## 3. Fabricated 1,202-FF Quartz `qPicoRv32` Multi-Core Hardware Lift (All 4 Cores) -/

/-- **Quartz 1,202-FF `qPicoRv32` Multi-Core Hardware Lift (All 4 Cores of `x25519_4bio`):**
Instantiates fabricated `qPicoRv32` RTL (`runPicoCoreStream`) directly onto all 4 cores
`cid ∈ {0, 1, 2, 3}` running `x25519_4core_c{0,1,2,3}` from any reachable `x25519_4bio` system
state `bio` under arbitrary `BusLive readys` wait states and arbitrary per-cycle `envs`.
ZERO Kraken types in the theorem signature! -/
theorem x25519_4core_qPicoRv32_all_cores_lift (cid : CoreId)
    {k u : List (BitVec 32)} {bio0 bio : BioSystem} {evs : List BioEvent}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hReach : BioSystemSteps evs (feedX25519Inputs (k, u) bio0) bio)
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q₀ (bio.cores.get cid) bio.shared)
    (hPre : ∀ c sh t, X25519_4BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      StepPrecondStream cid c sh (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream cid q₀ bio.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      TargetImemsLoaded .x25519_4bio sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  x25519_4bio_qPicoRv32_core_lift cid hk hu hR hEv hReach q₀ envs readys t0 n hlive hrel hPre

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi
