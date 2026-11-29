# `framecalc` v3 Rollout & Parallel Pilot Evaluation Plan

## 1. Purpose & Current Status

`framecalc` v3 is ready to land on `leanqbe/main` as an opt-in, zero-disruption separation-logic framing and stepping suite. Existing non-test proofs are untouched by the initial merge.

**What is landing on `leanqbe/main`:**
* **Core engine & standard library (`LeanQbe/T/Logic/FrameCalc/`):**
  * Top-level re-export & quick-reference guide: `LeanQbe.T.Logic.FrameCalc`.
  * Engine modules: `Lemmas`, `AC`, `Steps`, `Registry`, `FastProp`, `Session`, `Match`, `Rules`, `Heap`, `Frame`, `Repack`, `Tactic`.
  * Standard library: `Std.{Addr, List, Bytes, Region, Cell, Array, Store, C0}` (re-exported via `Std` / `FrameCalc`, with `Std.C0` opt-in for C0 typed `cell`/`array`).
  * Program-proof integrations:
    * `LeanQbe.T.Logic.FrameCalc.C0Stepper` — hybrid C0 `wp` stepper (`fstep`, `fsteps`, `ftactic =>`).
    * `LeanQbe.T.Logic.FrameCalc.KStep` — Kraken `kstep` adapter (`kframe` in `sym =>`).
* **v1 retirement:** legacy `FrameCalc.lean` (2,545 LOC), `FrameCalcLemmas.lean`, and 6 duplicate v1 test files are retired; all v1 coverage is preserved under `LeanQbeTest/T/FrameCalc/`.
* **Verification baseline:**
  * 189 `fc_budget` performance regression gates passing across 30 test files (`set_option framecalc.check true` and `false` both green).
  * 0 `sorry` outside the explicitly deferred `B2MemOpsTest.memmove_safe` overlapping-copy benchmark (2 lines).
  * Clean axiom footprint (`[propext, Classical.choice, Quot.sound]` only).
  * `scripts/sync_hubs.py --check --strict` green (all 24 `FrameCalc*` modules registered in `LeanQbe.T.CoreHub`).
  * `scripts/check_firewall.py --require-isa --data-proof --purity-ref` green (0 leaks).

---

## 2. Caller Quick-Reference & Risk Guardrails

### Minimal Setup
```lean
import LeanQbe.T.Logic.FrameCalc
open scoped LeanQbe.T.FC -- activates `[scoped grind hom]` lemmas for addresses & lists
```
For C0 programs, also import `LeanQbe.T.Logic.FrameCalc.Std.C0` and `LeanQbe.T.Logic.FrameCalc.C0Stepper`.
For Kraken Amd64/Arm64 programs, also import `LeanQbe.T.Logic.FrameCalc.KStep`.

### Key Guardrails
1. **Always `open scoped LeanQbe.T.FC`:** address/list homomorphism lemmas (`[scoped grind hom]`) are scoped. If omitted, `framecalc` emits a fail-time hint reminding the caller to open the scope.
2. **Hygienic (`✝`) binders:** `framecalc` and `fsteps` introduce hygienic names (`m'`, `ld`, `pk`). Never depend on auto-generated names; let `framecalc` / `grind` match by type rather than using `rename_i`.
3. **Rule precedence (`←` before `=` in `pass3`):** backward rules (`@[framecalc ←]`) are tried before equations (`@[framecalc]`). Decoders such as `cell64_of_bytes` fire when the value is an unknown metavariable and fall through to the equation when the value is concrete. Keep one canonical rule per predicate head globally and override locally with `framecalc [-rule, r]`.
4. **`bytesSlice` length bound:** slicing a byte buffer may leave a residual `xs.length ≤ 2 ^ 64` obligation. Discharge it with `omega` or keep the buffer's length bound in context.
5. **`have`-before-`fsteps` for non-linear guards:** prove non-linear arithmetic bounds (e.g., `i * stride + k ≤ n`, no-wrap inequalities) with `have` *before* calling `fsteps` so the facts are already in the E-graph when memory steps fire.
6. **Diagnostic & safety switches:**
   * `set_option framecalc.check true` — kernel-checks every proof term built by `framecalc` immediately (great for debugging; leave `false` in production builds for speed).
   * `set_option framecalc.fastProp false` — disables the fast `Prop` short-circuit and routes all pure side conditions through full `grind` (escape hatch if a fast-path discrepancy is suspected).
   * `framecalc using h` / `fstep using h` — restrict framing to a specific heap hypothesis `h`.
   * `framecalc [-rule]` — disable a specific rule for one call.
   * `set_option trace.framecalc.search true` / `trace.framecalc.solver true` / `trace.fstep true` — inspect search passes, pure queries, and C0 step traces.

---

## 3. Parallel Sub-Agent Pilot Roll-Out Protocol

### Landing & Branching Discipline
1. **Land first:** Merge `framecalc-v3-rebased` onto `leanqbe/main` with zero changes to existing non-test proofs.
2. **Branch per track:** Spawn parallel sub-agents on **independent per-subagent feature branches** cut from the post-merge `leanqbe/main` (e.g., `pilot/fc-track1-kissat-arena`, `pilot/fc-track2-kissat-loops`, ...).
3. **Hold unmerged:** **HOLD all pilot branches unmerged** until all tracks report metrics and a human/coordinator reviews the results against the Go/No-Go rubric below.

### Independent Pilot Tracks (Non-Overlapping Files)

| Track | Domain / Pattern | Candidate Target Module(s) | Integration Used |
| :--- | :--- | :--- | :--- |
| **Track 1** | C0 arena / state framing | `LeanQbe/T/Examples/Kissat/SolverArena.lean` or `LeanQbe/T/Examples/Kissat/ExportCnfStateProof.lean` | `Std.C0`, `C0Stepper` |
| **Track 2** | C0 loops / symbolic bounds | `LeanQbe/T/Examples/Kissat/PlainIngestLemmas2.lean` or `LeanQbe/T/Examples/Kissat/PlainMinLemmas1.lean` | `Std.C0`, `C0Stepper` |
| **Track 3** | C0 Bitblast / struct & protocol | `LeanQbe/T/Examples/Bitblast/Proof/Arena.lean` or `LeanQbe/T/Examples/Bitblast/Proof/OpsCore1.lean` | `Std.C0`, `C0Stepper` |
| **Track 4** | Kraken Amd64 `kstep` + `kframe` | `LeanQbe/T/Amd64/Litmus.lean`, `LeanQbe/T/Amd64/UnionFind.lean`, or `LeanQbe/T/Amd64/FrameLemmas.lean` | `KStep` |
| **Track 5** | Kraken Arm64 `kstep` + `kframe` | `LeanQbe/T/Arm64/FrameLemmas.lean` or `LeanQbe/T/Arm64/Bignum.lean` | `KStep` |

### Mandatory Per-Subagent Constraints
* **No merge / no push:** Work strictly on the assigned feature branch; do not merge into `main` or push.
* **Strict file scope:** Modify only the assigned target module(s) (no edits to `LeanQbe/T/Logic/FrameCalc/` unless explicitly escalated as a blocker).
* **Statement & axiom invariance:** Preserve all existing public theorem statements verbatim, maintain `[propext, Classical.choice, Quot.sound]` axioms only, and leave `0` `sorry`.
* **Firewall & hubs:** Run `scripts/check_firewall.py --require-isa --data-proof --purity-ref` and `scripts/sync_hubs.py --check --strict` before reporting.
* **No brittle hygienic dependencies:** Avoid `rename_i`; if unavoidable, explicitly count and justify every occurrence.
* **Structured metrics report (before vs. after):**
  1. Total proof LOC and framing/stepping-specific LOC.
  2. `lake build <target>` wall time (warm cache, 3-run median) with `framecalc.check false`.
  3. `set_option profiler true` breakdown (elaboration, `grind`/`framecalc`, kernel typechecking).
  4. Total heartbeats (`framecalc.check false`).
  5. Friction log: missing `[grind hom]` lemmas, rules that required `[-rule]` or `using h`, whether `framecalc.fastProp false` was needed, and any `rename_i` count.

---

## 4. Quantitative Go/No-Go Evaluation Rubric & Follow-Up Criteria

### Go/No-Go Rubric (Evaluated Across Pilot Tracks)

| Criterion | Go Threshold | Notes |
| :--- | :--- | :--- |
| **Proof LOC reduction** | ≥ 30% reduction in framing/stepping LOC | Measured on converted theorems |
| **Build wall time** | ≤ 1.15× baseline `lake build` time | Measured with `framecalc.check false` |
| **Debuggability** | < 2 min to diagnose a failing frame/step | Using `trace.framecalc.search` / `solver` / `fstep` |
| **Edit resilience** | Survives minor reorderings / local renames | 0 brittle `rename_i` chains |
| **Hygiene** | 100% pass on axioms, 0 `sorry`, firewall & hubs green | Hard gate (no exceptions) |

### Follow-Up Investment Criteria
Only invest in additional engine work if pilot data demonstrates a concrete bottleneck:
* **Cross-`fstep` memoization:** Invest if `profiler` shows repeated framing/normalization work across long straight-line C0 blocks pushing wall time above 1.15×.
* **Overlapping read+write views (e.g., `memmove`):** Invest if ≥ 2 pilot tracks hit overlapping-buffer framing patterns that cannot be cleanly split with `bytesSlice`.
* **Additional `[scoped grind hom]` lemmas:** Upstream any missing address/list/BitVec homomorphism lemma that appears in ≥ 2 pilot friction logs directly into `Std/Addr.lean` or `Std/List.lean`.
