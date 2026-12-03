# FrameCalc Guide

**FrameCalc** (`framecalc`) is LeanQbe's separation-logic framing, repacking, and symbolic stepping
engine for Lean 4. It automates the repetitive heap algebra that arises when verifying pointer- and
byte-manipulating code—whether you are writing standalone separation-logic proofs over raw memory,
verifying typed C0 programs compiled through QBE, reasoning about Bedrock2-style data structures,
or discharging machine-level memory goals for Kraken's Amd64 and Arm64 backends.

## Why Separation-Logic Framing in Lean 4?

In separation logic, a heap state `m` is described as a separating conjunction `P ⋆ Q ⋆ R` of
disjoint memory footprints (individual cells, arrays, structs, raw byte slices, or opaque caller
frames `R`). Even a single load, store, or function call requires proving a *framing entailment*:

1. **Shuffle and cancel** atoms up to associativity and commutativity (AC) of `⋆`.
2. **Prove pointer and offset equalities** across modular 64-bit bitvector arithmetic
   (`a + (i.zeroExtend 64 <<< 2)` vs. `a + BitVec.ofNat 64 (4 * i.toNat)`).
3. **Carve out a sub-footprint** (one element of an array, one field of a struct, a byte slice of a
   buffer, or a subset of an array bundle) while preserving the remaining frame `F`.
4. **Repack** the modified sub-footprint back into the original container after a store or callee
   returns.

Doing those steps by hand creates brittle, verbose proof scripts and quadratic proof terms.
FrameCalc handles all four automatically on top of Lean 4's `SymM` and `GrindTacticM`
infrastructure: inside `sym =>` sessions, framing and stepping reuse a single ambient Grind E-graph
and `Sym` hash-consing table across steps, keeping proof DAGs linear, kernel-checked, and within
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound` — `<= std3`) with zero
`maxHeartbeats` overrides.

## How This Guide Is Organized

- **[Part 1 — Generic `framecalc` Capabilities](#part-1--generic-framecalc-capabilities)**: The
  standalone separation-logic framing engine (heap model, AC matching, search passes, repacking,
  user extensibility via the registry, record-projection/byte-view handling, options, and
  troubleshooting).
- **[Part 2 — Companion Tactics & Standard Library (`FrameCalc/Std/*`)](#part-2--companion-tactics--standard-library-framecalcstd)**:
  Every `Std/*` module and every companion tactic (`fold_pk`, `fc_unfold`, `wnf`, `upd_nf`,
  `fcall`/`fcall!`, `floop`/`floop_tailrec`, and `fcarve`).
- **[Part 3 — Integration with Kraken, Bedrock2, and C0](#part-3--integration-with-kraken-bedrock2-and-c0)**:
  C0 `wp` stepping (`C0Stepper`, `Std.C0`), C0 struct-to-bytes views (`c0_record_bytes!`), Kraken
  assembly stepping (`KStep`), Bedrock2 patterns, and modular `Spec/` + `Proofs/` architecture.
- **[Part 4 — Worked Examples & Real-World Use Cases](#part-4--worked-examples--real-world-use-cases)**:
  Progressive examples grounded in tested code from this repository, followed by a summary of
  production verification suites powered by FrameCalc.

## Quick Start

For standalone generic separation-logic framing:

```lean
import LeanQbe.T.Logic.FrameCalc

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC   -- activates `[scoped grind hom]` rules and `m =*> P` notation
```

Add domain-specific imports as needed:

```lean
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView -- opt-in `array (t := i32)` <-> `array64` bridges
import LeanQbe.T.Logic.FrameCalc.Std.C0        -- C0 typed `cell`/`array` rules & scaled indexing
import LeanQbe.T.Logic.FrameCalc.C0Stepper     -- `fstep`, `fsteps`, `fsteps_nogrp`, `fcall`, `fcall!`, `ftactic =>`
import LeanQbe.T.Logic.FrameCalc.KStep         -- `kframe` for Kraken Amd64/Arm64 `kstep`
import LeanQbe.T.Logic.FrameCalc.WnfTactics    -- `wnf` word normal form tactic
import LeanQbe.T.Logic.FrameCalcUpdNf          -- `upd_nf` read-over-update normalizer
import LeanQbe.T.Logic.TailrecLoop             -- `floop`, `floop_tailrec` relational loop tactics
import LeanQbe.T.Frontend.C0.RecordBytesElab   -- `c0_record_bytes!`, `c0_header_record_bytes!`
```

Always include `open scoped LeanQbe.T.FC` in proof files: it enables the `m =*> P` containment
notation and activates `[scoped grind hom]` lemmas for `BitVec` address arithmetic, `List.length`
of slices/updates, and 1-byte raw `bytes` decoding.

---

# Part 1 — Generic `framecalc` Capabilities

Everything in Part 1 works on arbitrary separation-logic predicates over `Mem 64` without depending
on C0, QBE, or Kraken assembly semantics. The core engine lives in
[`LeanQbe/T/Logic/FrameCalc/`](../LeanQbe/T/Logic/FrameCalc/).

## 1.1 Heap & Separation-Logic Model

Heaps are partial finite byte maps (`Mem 64`, defined in Kraken's `Kraken.Separation`) combined
with separating conjunction `⋆` (`Std.ExtHashMap.sep`) and empty-heap predicate `emp`. Built-in
memory predicates from [`LeanQbe/T/Logic/Mem.lean`](../LeanQbe/T/Logic/Mem.lean) are:

| Predicate | Definition / Meaning |
|---|---|
| `Eq (bs.At a)` | Exact byte slice `bs : List UInt8` laid out starting at address `a : BitVec 64`. |
| `bytes a bs` | `Eq (bs.At a)` — concrete byte slice `bs` at `a`. |
| `region a n` | `∃ bs : List UInt8, bs.length = n ∧ m = bs.At a` — `n` mapped bytes with arbitrary contents. |
| `cell64 a v` | 64-bit little-endian word `v : BitVec 64` at `a` (`Eq ((Int.toBytes 8 v.toInt).At a)`). |
| `array64 a xs` | Consecutive 64-bit words `xs : List (BitVec 64)` at `a, a + 8, …`. |
| `m =*> P` | Scoped notation (`LeanQbe.T.FC.contains m P`) for `∃ R, (P ⋆ R) m` — `m` contains a disjoint subheap satisfying `P`. |

All core spatial reasoning is generic over any user-defined predicate `MyPred : … → Mem 64 → Prop`.

## 1.2 How the Engine Works

### Two Execution Modes (`by` vs. `sym =>`)

- **`by framecalc`** (ordinary tactic mode): initializes a fresh `Grind.Goal` from the pure
  hypotheses in the local context, runs framing on the main goal plus any sibling goals sharing
  metavariables with it, and returns any residual pure obligations.
- **`sym => framecalc`** / **`sym => fframe`** (symbolic `GrindTacticM` mode): runs directly inside
  the ambient `sym =>` session, reusing the existing Grind E-graph and `Sym` hash-consing table
  without re-internalizing the local context. `fframe` is a `sym =>` alias for `framecalc`.

### Four-Pass Search Pipeline

Given a source heap hypothesis `(S₁ ⋆ … ⋆ Sₖ) m` and target `(T₁ ⋆ … ⋆ Tₙ) m` (possibly with a
frame unknown `?F`), [`AC.lean`](../LeanQbe/T/Logic/FrameCalc/AC.lean),
[`Match.lean`](../LeanQbe/T/Logic/FrameCalc/Match.lean), and
[`Rules.lean`](../LeanQbe/T/Logic/FrameCalc/Rules.lean) normalize both sides into AC atom lists and
run:

1. **Pass 0 (`norm`)**: Eagerly applies `@[framecalc norm]` rewrites to both source and target
   atoms (e.g., `Eq (bs.At a) → bytes a bs`, `cell (t := i64) → cell64`).
2. **Pass 1 (`match`)**: Cancels matching source and target atoms, instantiating unknown arguments
   (such as a loaded value `?v` or slice `?sub`), verifying coupled pure goals (such as
   `?sub.length = 4`), and checking argument equality through the pure solver stack.
3. **Pass 2 (`source split / unfold`)**: When unmatched targets remain, fires `@[frameproc]`
   procedures (e.g., slicing an `array64` or `bytes` buffer at a target address) and `@[framecalc]`
   / `@[framecalc →]` rules on source atoms, prioritized by address affinity and pruned by
   `AddrCanon` base-pointer bucketing.
4. **Pass 3 (`target combine / close`)**: Applies `@[frametproc]` combiners (e.g., `bytesMerge`),
   then `@[framecalc ←]` backward rules **before** `@[framecalc]` equations—so decoders such as
   `cell64_of_bytes` fire when the value is an unknown metavariable and fall through to `=` when
   the value is already known.

Passes 1–3 repeat up to a bounded step limit (`maxSteps = 64`), finally assigning any leftover
source atoms to the frame metavariable `?F` (or verifying no sources remain when there is no frame
slot).

### Fast Pure Solver Stack

To discharge address equalities, bounds guards, and record/list equalities without blowing up
heartbeats, [`Session.lean`](../LeanQbe/T/Logic/FrameCalc/Session.lean) and
[`FastProp.lean`](../LeanQbe/T/Logic/FrameCalc/FastProp.lean) layer four tiers:

1. **Memoization & bounded structural reduction**: Per-session `memo`/`failed` caches (surviving
   backtracking when the E-graph and context are unchanged), exact assumption lookup, and
   `reduceRecordProjChainProof?` / `proveStructEq?` for record-update chains.
2. **`FastProp`**: Read-only E-graph `Nat`/`BitVec` decision procedures (ground arithmetic,
   `BitVec` affine equalities, and E-graph `Nat` evaluation).
3. **Ambient Grind E-graph**: Congruence closure, pointer aliasing (`p = q` and `p = q + c`),
   reflective `Sym.Arith` ring certificates (when `framecalc.canonAddr` is enabled), and `List.set`
   chain congruence.
4. **Bounded Grind contradiction search**: `ematch := 0` with normalizer, `[grind hom]` rules,
   commutative ring, CutSat linear arithmetic, and optional bounded fallback.

## 1.3 Tactic Forms & Goal Shapes

Exact syntax from [`Tactic.lean`](../LeanQbe/T/Logic/FrameCalc/Tactic.lean):

```lean
framecalc (using <term>)? ([<rule>, ...])?   -- works in both `by` and `sym =>` modes
fframe    (using <term>)? ([<rule>, ...])?   -- `sym =>` alias for `framecalc`
```

Each entry in `[<rule>, ...]` accepts one of four local-override forms (resolving local hypotheses
first, then global theorems):

| Form | Meaning for this single call |
|---|---|
| `r` | Add equation rule `r` (`P = Q`). |
| `→ r` | Add forward implication rule `r` (`H m → Q m`). |
| `← r` | Add backward implication rule `r` (`P m → H m`). |
| `-r` | Disable global rule `r` (e.g., `framecalc [-region_open]`). |

**Supported goal shapes:**

- **Spatial application**: `(T₁ ⋆ … ⋆ Tₙ) m` or `∃ x₁ … F, (T₁ ⋆ … ⋆ F) m ∧ Pure₁ ∧ …` —
  `framecalc` automatically peels leading `∃` binders and couples sibling pure conjuncts (such as
  `sub.length = 4`).
- **Containment**: `m =*> P` (including conjunctions like `(m =*> P₁) ∧ (m =*> P₂)`).
- **Predicate equality**: `H = P` (as `Mem 64 → Prop`, proved by AC permutation and rules).
- **Explicit source selection (`using`)**: When multiple hypotheses describe the same memory `m`,
  disambiguate with `framecalc using hm` or by type with `framecalc using ‹(Q ⋆ pt a 1) m›`.

## 1.4 Repacking (`Repack`)

When a proof splits a container (an array, byte buffer, struct, or custom predicate) to perform a
store or call a helper function, the post-state has the *updated* slice plus the remaining pieces.
[`Repack.lean`](../LeanQbe/T/Logic/FrameCalc/Repack.lean) records a `Steps.Replay` trace of every
rule and `frameproc` firing during framing and runs `FC.repackIn` in reverse order on the updated
heap:

- **Equational rules (`@[framecalc]`)** automatically invert via `Eq.mpr`.
- **Forward rules (`@[framecalc → repack := closeThm]`)** invert using the registered `closeThm`.
- **Procedural splitters (`@[frameproc]`)** supply a `FC.Fold` closure that recombines the updated
  element/slice with its surrounding remainder (for example, re-packing `xs.take i ++ [v] ++
  xs.drop (i + 1)` into `xs.set i v`, or folding byte-slice updates back into a record via
  `@[fc_bytes]`).

Steppers (`C0Stepper`, `fcall`, `fcall!`, `Std.Store`) invoke `repackIn` automatically, so stores
and helper calls leave the heap cleanly reassembled in its high-level representation.

## 1.5 Extending `framecalc` via the Registry

[`Registry.lean`](../LeanQbe/T/Logic/FrameCalc/Registry.lean),
[`Rules.lean`](../LeanQbe/T/Logic/FrameCalc/Rules.lean), and
[`Heap.lean`](../LeanQbe/T/Logic/FrameCalc/Heap.lean) expose both declarative attributes and
procedural hooks for user-defined predicates.

### Declarative Rule Attributes

```lean
@[framecalc]                      -- definitional equation `P = Q` (unfolds on source or target demand)
@[framecalc norm]                 -- eager normalization (no `Prop` hypotheses allowed)
@[framecalc →]                    -- forward source implication `∀ …, ∀ m : Mem 64, H m → Q m`
@[framecalc → repack := closeThm] -- forward rule paired with its reverse repack theorem
@[framecalc ←]                    -- backward target implication `∀ …, ∀ m : Mem 64, P m → H m`
```

All `@[framecalc ...]` attributes also accept Lean's standard `scoped` and `local` modifiers (e.g.,
`@[scoped framecalc]` or `@[local framecalc →]`). Keep **one canonical rule per predicate head** in
the global registry and use local overrides `framecalc [-r, alt]` for alternate views.

### Guards vs. Obligations (`FC.Later`)

- Any ordinary `Prop` hypothesis on a rule is treated as a **search guard**: the rule only fires if
  the solver proves the hypothesis immediately (or an `autoParam` tactic discharges it).
- Wrapping a side condition in `FC.Later P` (`abbrev` for `P` in
  [`Lemmas.lean`](../LeanQbe/T/Logic/FrameCalc/Lemmas.lean)) marks it as a **deferred obligation**:
  if the solver cannot discharge `P` immediately, the rule still fires and leaves `P` as a residual
  goal for the user.

### One-Line `*Mem` Unfolding (`fc_unfold`)

Inside any non-anonymous namespace, `fc_unfold MyMem` generates a `@[scoped framecalc]` definitional
unfolding theorem `MyMem_fc_eq ... := rfl` for any heap-predicate abbreviation/definition whose
unfolded RHS has head `Eq`, `Std.ExtHashMap.sep` (`⋆`), or `ArrSet` (exported as `public` whenever
all referenced constants are public).

### Procedural Hooks

For containers where unfolding statically would explode or loop (such as variable-length arrays,
byte slices, or multi-array bundles), register metaprograms keyed by the predicate's head constant:

- **`@[frameproc HeadConst]`** (`FC.FrameProc`): Inspects a source atom with head `HeadConst` and
  an unmatched target atom, returning a rewrite/implication plus a `FC.Fold` repack closure.
- **`@[frametproc HeadConst]`** (`FC.TargetProc`): Combines adjacent source atoms to satisfy a
  target atom with head `HeadConst` (e.g., `bytesMerge` merging contiguous byte slices).
- **`@[framecalc_heap HeadConst]`** (`FC.HeapProc`): Extracts post-update heap facts from a heap
  expression whose head is `HeadConst` (e.g., `storeHeap` for `Mem.storeInt`).

See [Example 1](#41-example-1-standalone-generic-heap-framing--custom-containers) for a complete
worked example using `@[framecalc → repack := ...]` and `@[frameproc]`.

## 1.6 Record-Projection & Byte-View Normalization

When a byte buffer holds a serialized record (`bytes a (S.toBytes s)` or `Eq (s.At a)`), slicing a
field or storing into a field produces byte-level `List.take`/`List.drop`/`++` terms. Two generic
mechanisms collapse these back to high-level record expressions:

- **`@[fc_bytes]` `Sym.Simp` normalizer** ([`Std/Bytes.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Bytes.lean)):
  After a byte-slice load or store, `bytesSlice` runs `Sym.Simp` with the `@[fc_bytes]` theorem set
  to fold slices into field projections (`s.f`) and byte replacements into record updates
  (`{ s with f := v }` or compact setters `S.set_f s v`).
- **Bounded record-projection & setter reduction** ([`Session.lean`](../LeanQbe/T/Logic/FrameCalc/Session.lean)):
  `reduceRecordProjChainProof?`, `flattenSetterChainProof?`, and `proveStructEq?` bridge compact
  2-argument setters (`S.set_f s v`) and native Lean record updates (`{ s with f := v }`) in O(1)
  per projection without unfolding unrelated fields.

## 1.7 Configuration Options, Tracing & Troubleshooting

### Options Reference

| Option | Default | Scope / Effect |
|---|---:|---|
| `framecalc.check` | `false` | Kernel type-check every proof term at the step that builds it (recommended in development and proofs). |
| `framecalc.fastProp` | `true` | Enable the fast read-only E-graph `Nat`/`BitVec` decision path before calling Grind. Set `false` to route all pure queries through Grind. |
| `framecalc.addr.prune` | `true` | Prune address-disjoint source/target candidates via `AddrCanon` and relevance components. |
| `framecalc.addr.pruneCheck` | `false` | Debug check verifying that no pruned address candidate is actually provable by the solver. |
| `framecalc.addr.fullSolverFallback` | `true` | Allow full Grind solver (with splits) in `.addr` mode when fast paths are inconclusive. |
| `framecalc.addr.boundedFirst` | `false` | Try bounded `addrGrindConfig` before full solver in `.addr` mode. |
| `framecalc.canonAddr` | `false` | Enable canonical `Sym.Arith` address focusing (`focusIndex?`), ring certificates (`ringEq?`), and `wnf` index normalization. |
| `framecalc.normIdx` | `false` | Normalize new non-spatial `u64`/shift index hypotheses during `C0Stepper` stepping. |
| `framecalc.foldPk` | `false` | Automatically fold post-store `pk = xs.set …` chains into targets and pure postconditions at `fsteps` exit. |
| `framecalc.rankHyps` | `false` | Pick a strictly dominant spatial hypothesis by similarity when multiple hypotheses match. |
| `framecalc.fcall.v2` | `false` | Make `fcall` behave like `fcall!` (nested `*Mem` unfolding, `ExtraFrame` inference, hypothesis ranking, `ArrSet` post-call merge). |
| `fstep.stepBudget` | `0` | Fail `fsteps` if any single step exceeds this many thousand heartbeats (`0` = disabled). |
| `upd_nf.discharger` | `"grind"` | Default side-condition discharger for `upd_nf`: `"grind"` or `"lia"`. |
| `upd_nf.strict` | `false` | Fail `upd_nf` whenever any read-over-update redex remains undecided (printing CutSat countermodels). |

### Trace Classes

Enable any of these with `set_option trace.<class> true`:

| Trace Class | What It Logs |
|---|---|
| `trace.framecalc` | Umbrella trace class (enables `search`, `match`, `solver`, `ctx`, `repack`, `check`, `addr`). |
| `trace.framecalc.search` | Pass 0–3 progression, rule firings, and `frameproc` / `frametproc` calls. |
| `trace.framecalc.match` | Atom matching attempts and argument-equality failure reasons. |
| `trace.framecalc.solver` | Pure guard and obligation solver queries (`FastProp` vs. Grind). |
| `trace.framecalc.ctx` | E-graph context updates, opened existentials, and hypothesis retirement. |
| `trace.framecalc.repack` | `@[fc_bytes]` `Sym.Simp` rewrites and post-store repacking. |
| `trace.framecalc.check` | Kernel check telemetry when `framecalc.check` is enabled. |
| `trace.framecalc.addr` | `AddrCanon` polynomial reification, bucketing, and pruning telemetry. |
| `trace.fstep` | Each C0 `wp` step taken by `fstep` / `fsteps` / `fsteps_nogrp`. |
| `trace.wnf` | Retained wraps and interval diagnostics in `wnf`. |
| `trace.upd_nf` | Read-over-update rewrites and undecided redexes in `upd_nf`. |

### Common Diagnostics & Fixes

- **`several hypotheses frame …; select one with 'framecalc using h'`**: Two hypotheses describe the
  same heap `m`. Specify `framecalc using hm` (or `using ‹type›`), or enable
  `set_option framecalc.rankHyps true`.
- **`the goal has no frame, but these source atoms are left over`**: The target lacks a trailing
  `⋆ ?F` frame unknown and does not account for all source atoms. Either consume/fold the leftover
  atoms or add a frame existential.
- **`caller-created metavariable ?m would need the witness x`**: An existential hypothesis (such as
  `region`) was opened inside a session, introducing a fresh witness `x` that cannot escape into an
  outer metavariable `?m` created before opening. Open the existential before creating `?m`, or
  disable `region_open` with `framecalc [-region_open]`.
- **Missing `open scoped LeanQbe.T.FC`**: If `framecalc` fails on `List.length` of slices/updates
  or address arithmetic (the diagnostic even reminds you about `length_take_ite`), add
  `open scoped LeanQbe.T.FC`.
- **Non-linear arithmetic guards**: Grind's CutSat is linear. Prove non-linear bounds (such as
  `i * stride + k ≤ n` or `u32` addition no-wrap `a.toNat + b.toNat < 2 ^ 32`) with `have`
  *before* entering `sym => fsteps` so they sit in the E-graph when memory steps fire.
- **Hygienic `✝` binders**: `fsteps` and `framecalc` introduce hygienic binders (`ld✝`, `pk✝`,
  `m'✝`). Avoid fragile `rename_i` on them; match by type (`‹...›`), use `fold_pk`, or let
  `fframe` / `grind` discharge them directly.

---

# Part 2 — Companion Tactics & Standard Library (`FrameCalc/Std/*`)

## 2.1 Standard Library Modules (`LeanQbe/T/Logic/FrameCalc/Std/*`)

Importing `LeanQbe.T.Logic.FrameCalc` re-exports `LeanQbe.T.Logic.FrameCalc.Std`, which includes
8 core standard modules; `Std.ArrayView` and `Std.C0` are opt-in imports.

| Module | Re-exported by `FrameCalc`? | Role |
|---|---:|---|
| [`Std/Addr.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Addr.lean) | Yes | `[scoped grind hom]` `BitVec`/`Int64` address lemmas; affine address peeling (`peelAddr`, `offsetChecked?`, `mayEq`). |
| [`Std/AddrCanon.lean`](../LeanQbe/T/Logic/FrameCalc/Std/AddrCanon.lean) | Yes | Polynomial `BitVec 64` reification, base-pointer bucketing, relevance pruning, `Sym.Arith` `ringEq?`, and `focusIndex?`. |
| [`Std/List.lean`](../LeanQbe/T/Logic/FrameCalc/Std/List.lean) | Yes | `[scoped grind hom]` `List.length_*` (incl. `length_take_ite`), `List.set` chain congruence, `atomizeHyp`. |
| [`Std/Bytes.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Bytes.lean) | Yes | `Eq (bs.At a) = bytes a bs` (`norm`), `@[fc_bytes]` `Sym.Simp`, `bytesSlice` (`@[frameproc]`), `bytesMerge` (`@[frametproc]`), 1-byte raw decoding. |
| [`Std/Region.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Region.lean) | Yes | `region_open` (`→`), `region_len0` (`→`), `region_of_bytes` (`←`), `region_zero_of_emp` (`←`). |
| [`Std/Cell.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Cell.lean) | Yes | `cell64_of_bytes` (`←`), `cell64_eq_bytes` (`@[framecalc]`), `[scoped grind hom]` `ofBytes_toBytes_mod`. |
| [`Std/Array.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Array.lean) | Yes | `IsArray` abstraction (split/slice/replace lemmas), `array64_nil`/`array64_cons`, `@[frameproc]` `array64Slice`. |
| [`Std/Store.lean`](../LeanQbe/T/Logic/FrameCalc/Std/Store.lean) | Yes | `@[framecalc_heap Mem.storeInt]` `storeHeap`, `frameAccessAll` post-store transport across all framing hypotheses. |
| [`Std/ArrayView.lean`](../LeanQbe/T/Logic/FrameCalc/Std/ArrayView.lean) | Explicit import | Value-preserving little-endian `array (t := i32)` ↔ `array64` opt-in bridges (`u32PairToU64`, `packU32ToU64`, `unpackU64ToU32`, `*_to_*`, `*_of_*`, `*_sep`). |
| [`Std/C0.lean`](../LeanQbe/T/Logic/FrameCalc/Std/C0.lean) | Explicit import | C0 typed `cell`/`array` (`i8`, `i16`, `i32`, `i64`) rules, `@[frameproc]` `arraySlice`, opt-in `array*_to_bytes`, and 38 `[scoped grind hom]` scaled `BitVec 32 → 64` shift/mul lemmas. |

### Key Standard Library Highlights

- **Canonical Address Indexing & Pruning (`Std.AddrCanon`)**: Reifies `BitVec 64` expressions into
  base + polynomial offsets, groups atoms by E-graph base-pointer buckets, and prunes
  provably disjoint candidates before invoking the pure solver—allowing framing over 40+ heap atoms
  in O(1) solver queries. Enabling `set_option framecalc.canonAddr true` additionally activates
  reflective `Sym.Arith` ring certificates and `wnf`-backed index extraction (`focusIndex?`).
- **Byte Slicing & Merging (`Std.Bytes`)**: `bytesSlice` carves any sub-slice `bytes (a + off) sub`
  from `bytes a bs` and repacks updates via `@[fc_bytes]`. `bytesMerge` merges adjacent source
  slices (`bytes a xs ⋆ bytes (a + xs.length) ys`) to satisfy a contiguous target, including
  partial metavariables (`xs ++ ?tail`). With `open scoped LeanQbe.T.FC`, 1-byte loads decode
  automatically via `[scoped grind hom]` (`ofInt_ofBytes_take1_zero_getD`, `getD_drop`) inside
  `framecalc` and `[scoped grind =]` (`ofInt_ofBytes_take1_zero`) in user `grind`.
- **Region Conversion (`Std.Region`)**: `region_open` opens `region a n` to `∃ bs, bs.length = n ∧
  bytes a bs` on demand, while `region_of_bytes` closes any `bytes a bs` back into `region a n`
  (useful before `Free`). Use `framecalc [-region_open]` when you want to keep a `region` intact.
- **Value-Preserving Array View Bridges (`Std.ArrayView`)**: Converts an even-length
  `array (t := i32) a xs` into `array64 a (packU32ToU64 xs)` (and vice versa via
  `unpackU64ToU32`) without routing through `region` or requiring `2 ^ 64` length bounds. Intentionally
  opt-in so `arraySlice` repacking never ping-pongs:
  - Forward: `framecalc [→ array_i32_to_array64]` or `framecalc [→ array64_to_array_i32]`
  - Backward (existential): `framecalc [← array64_of_array_i32]` or `framecalc [← array_i32_of_array64]`
  - Scratch-buffer helpers: `array_i32_to_array64_sep`, `array64_to_array_i32_sep`.

## 2.2 Companion Tactics

Each companion tactic below works in both `by` and `sym =>` modes (unless noted otherwise) and is
designed to compose cleanly with `framecalc`.

### `fold_pk` — Post-Store `pk` Chain Folding

- **Module**: [`LeanQbe/T/Logic/FrameCalc/Tactic.lean`](../LeanQbe/T/Logic/FrameCalc/Tactic.lean)
- **Syntax**: `fold_pk (location)?` (both `by` and `sym =>` modes)
- **When to use**: After stepping through array stores, `C0Stepper` introduces local equations
  `pk = xs.set i v` for updated arrays. Call `fold_pk` (or enable
  `set_option framecalc.foldPk true` to run it automatically when `fsteps` exits) to fold those
  `pk` chains newest-first into the goal or specified hypotheses.
- **Example**:
  ```lean
  set_option framecalc.foldPk true
  -- or explicitly inside a proof:
  fold_pk at *
  ```

### `fc_unfold` — Scoped `*Mem` Predicate Registration

- **Module**: [`LeanQbe/T/Logic/FrameCalc/Registry.lean`](../LeanQbe/T/Logic/FrameCalc/Registry.lean)
- **Syntax**: `fc_unfold <ident>` (command; must be inside a namespace)
- **When to use**: Whenever a proof file defines a local or specification heap-bundle abbreviation
  (e.g., `private abbrev MyMem ... : Mem 64 → Prop := Eq (h.At hp) ⋆ array ...`) and you want
  `framecalc` / `fsteps` / `fcall!` to unfold it on demand without manually writing a `@[framecalc]`
  boilerplate theorem.
- **Example**:
  ```lean
  namespace MyMod
  private abbrev FfMem (hp : BitVec 64) (h : FullHdr) ... : Mem 64 → Prop := ...
  fc_unfold FfMem
  -- Generates `@[scoped framecalc] theorem FfMem_fc_eq ... := rfl`.
  end MyMod
  ```

### `wnf` — Word Normal Form (`BitVec` → `Nat`/`Int`)

- **Modules**: [`WnfAttr.lean`](../LeanQbe/T/Logic/FrameCalc/WnfAttr.lean),
  [`WnfTactics.lean`](../LeanQbe/T/Logic/FrameCalc/WnfTactics.lean)
- **Syntax**:
  ```lean
  wnf (strict := true | false)? (location)?   -- both `by` and `sym =>` modes
  ```
- **Attributes**: `@[wnf]` (unconditional rewrites pushing `BitVec.toNat`/`toInt` through word ops
  and normalizing comparisons) and `@[wnf_wrap]` (conditional wrap-elimination lemmas).
- **When to use**: Before calling `omega` / `lia` / `grind` on arithmetic goals involving 8/16/32/64-bit
  words (`+`, `-`, `*`, `/`, `%`, `<<<`, `>>>`, `&&& (2^k - 1)`, `setWidth`, `signExtend`). `wnf`
  uses fast bottom-up interval arithmetic over `BitVec.isLt` and context bounds, falling back to
  bounded symbolic `grind` (no E-matching/splits), dropping only wraps it can prove vacuous while
  preserving genuine wraparound (e.g., carry arithmetic). It never closes goals and is idempotent.
  Use `wnf (strict := true)` to fail immediately with exact missing bounds and derived intervals if
  any wrap could not be eliminated.
- **Example**:
  ```lean
  wnf at hBound ⊢
  omega
  ```

### `upd_nf` — Read-Over-Update Normalizer

- **Module**: [`LeanQbe/T/Logic/FrameCalcUpdNf.lean`](../LeanQbe/T/Logic/FrameCalcUpdNf.lean)
- **Syntax**:
  ```lean
  upd_nf (discharger := grind | lia)? ([extraRule₁, ...])? (location)?   -- `by` and `sym =>`
  ```
- **Attributes**: `@[upd_nf]` (custom read-over-update rewrite rules) and `@[upd_nf_view]` (global
  attribute marking record-projection view functions so `π (S.set_f s v) ↦ π s` when `π` does not
  read `f`).
- **When to use**: After a sequence of struct or array updates, to normalize postcondition goals
  involving:
  - Record projections over `{ s with f := v }` or `S.set_f s v` (in O(1) without touching sibling
    fields),
  - Record views and view-equality aliases (e.g., `h0.CfgEq (h.set_f v) ↦ h0.CfgEq h`),
  - Tag-keyed value bundles (`(vs.set .tag₁ v) .tag₂`), and
  - `List.set` / `Array.set` / `getD` / `length` / `size` read-over-update redexes.
  Like `wnf`, `upd_nf` is a pure idempotent normalizer—it never introduces `if` terms or closes
  goals. Set `upd_nf.strict true` to get exact undecided redexes plus CutSat countermodels.
- **Example** (from [`Kissat/Proofs/Reduce/CallHelpers.lean`](../LeanQbe/T/Examples/Kissat/Proofs/Reduce/CallHelpers.lean)):
  ```lean
  have hCfg : h0.CfgEq h' := by upd_nf; exact hst.cfg_eq
  upd_nf at hpos ⊢
  exact hst.trail_pres hpos
  ```

### `fcall` and `fcall!` — Automated Callee Specification Calls

- **Module**: [`LeanQbe/T/Logic/FrameCalc/C0Stepper.lean`](../LeanQbe/T/Logic/FrameCalc/C0Stepper.lean)
- **Syntax**:
  ```lean
  fcall  (<specHyp>)? (using <heapHyp>)?   -- both `by` and `sym =>` modes
  fcall! (<specHyp>)? (using <heapHyp>)?   -- extended mode (or set `framecalc.fcall.v2 true`)
  ```
- **When to use**: Whenever a C0 `wp` goal reaches a function call (`Expr.call`). `fcall` resolves
  the callee's `Γ.Has` hypothesis (automatically if omitted, or using the explicit `<specHyp>`),
  applies `wp_call_of_spec`, unfolds the callee's specification, frames its heap precondition (using
  `<heapHyp>` if specified), resolves `ite` postconditions, introduces continuation binders, and
  repacks the post-call heap.
  Use `fcall!` (or `set_option framecalc.fcall.v2 true`) when the callee spec involves nested `*Mem`
  predicates, needs automatic `ExtraFrame` inference / hypothesis ranking, or requires post-call
  `ArrSet` merge/let-extraction.
- **Example**:
  ```lean
  sym =>
    fsteps
    fcall hMkAnd
  ```

### `floop` and `floop_tailrec` — Relational Tail-Recursive Loop Tactics

- **Module**: [`LeanQbe/T/Logic/TailrecLoop.lean`](../LeanQbe/T/Logic/TailrecLoop.lean)
- **Syntax** (`by` and `sym =>` modes; `floop` and `floop_tailrec` accept the same clauses):
  ```lean
  floop (x₁ : T₁) … (xₙ : Tₙ)
    [at mL]
    [ghost (g₁ : U₁) …]
    [inv (h₁ : P₁) …]
    [mem H]
    [exit Q_exit]
    [break B_exit after BrkPost]
    decreasing μ [wf lt Hwf]
  ```
- **When to use**: For C0 `while` / tail-recursive loops where you want clean named loop binders,
  ghost parameters, invariant hypotheses, well-founded termination measures (`Nat`, `Prod.Lex`, or
  custom `wf`), and optional relational `exit` / `break ... after ...` continuations—eliminating
  boilerplate `Blocks.get_here` / tuple-projection cleanup and avoiding manual prefix/suffix
  invariants on heap-mutating loops.
- **Example** (from [`Cec/Proofs/AigStrash/cec_mk_and.lean`](../LeanQbe/T/Examples/Cec/Proofs/AigStrash/cec_mk_and.lean)):
  ```lean
  fsteps_nogrp
  ftactic =>
    floop (slot : BitVec 32) (probe : BitVec 32)
      inv (hMod : ((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat + probe.toNat) %
            s.ht_cap.toNat = slot.toNat)
          (hProbeLe : probe.toNat ≤ s.ht_cap.toNat)
      mem (fun m' => m' = m1)
      decreasing (s.ht_cap.toNat - probe.toNat)
  ```

### `fcarve` and `ArrSetAuto` — Lazy Subset Carving for Large Array Bundles

- **Module**: [`LeanQbe/T/Examples/Kissat/Proofs/Lib/ArrSetAuto.lean`](../LeanQbe/T/Examples/Kissat/Proofs/Lib/ArrSetAuto.lean)
- **Syntax**:
  ```lean
  fcarve [tag₁, ..., tagₖ] (at hyp)?     -- both `by` and `sym =>` modes
  fcarve for <tgtSpec> (at hyp)?         -- extract tags automatically from a target spec/term
  ```
- **When to use**: Domain-specific automation for Kissat's 41-array `ArrSet` heap bundle (and a
  blueprint for building custom `@[frameproc]` tactics for large multi-array state bundles).
  `arrSetCarveProc` lazily carves only the requested subset of array tags out of `ArrSet h as vs`
  and merges them back on repack—never exploding all 41 arrays into individual atoms. Use explicit
  `fcarve [tags] at hm` or `fcarve for subSpec at hm` when you want to expose specific arrays in a
  hypothesis upfront.
- **Example** (from [`LeanQbeTest/T/KissatArrSetTest.lean`](../LeanQbeTest/T/KissatArrSetTest.lean)):
  ```lean
  sym =>
    fcarve for sub25 at hm
    framecalc
  ```

---

# Part 3 — Integration with Kraken, Bedrock2, and C0

FrameCalc serves as the shared spatial reasoning layer across three verification frontends/backends
in LeanQbe: C0 weakest-precondition proofs, Kraken machine-code proofs, and Bedrock2-style pointer
programs.

## 3.1 C0 Weakest-Precondition Stepping (`Std.C0` & `C0Stepper`)

[`Std/C0.lean`](../LeanQbe/T/Logic/FrameCalc/Std/C0.lean) connects LeanQbe's typed C0 memory
predicates (`cell (t := i8/i16/i32/i64)` and `array (t := t)`) to FrameCalc:

- Normalizes `cell (t := i64)` / `array (t := i64)` to `cell64` / `array64` (`@[framecalc norm]`).
- Registers decoders (`cell_i8_of_bytes`, `cell_i16_of_bytes`, `cell_i32_of_bytes`) and `@[frameproc]`
  `arraySlice` for element and sub-slice focusing on typed C0 arrays.
- Provides 38 `[scoped grind hom]` lemmas for scaled `BitVec 32 → 64` indexing (`* 2/4/8`,
  `<<< 1/2/3`, `>>> 1`, `&&& 0x7FFFFFFF#32`), so C0 array-indexing arithmetic discharges cleanly.
- Keeps `array64_to_bytes`, `array_i32_to_bytes`, `array_i16_to_bytes`, and `array_i8_to_bytes`
  opt-in (pass via `framecalc [→ array64_to_bytes]` when needed) so typed arrays never degrade
  prematurely into raw bytes.

[`C0Stepper.lean`](../LeanQbe/T/Logic/FrameCalc/C0Stepper.lean) provides the `sym =>` stepping
tactics for `LeanQbe.T.wp` and `Func.wp`:

| Tactic | Mode | Behavior |
|---|---|---|
| `fstep (using h)?` | `sym =>` | Take one C0 `wp` step (pure ops, loads, stores, branches, joins, `c0_hstep`). |
| `fsteps` | `sym =>` | Repeatedly step until a call, unhandled join/loop, or postcondition is reached. Runs `fold_pk` on exit if `framecalc.foldPk` is `true`. |
| `fsteps_nogrp` | `sym =>` | Like `fsteps`, but stops before decomposing `Expr.group` so you can apply `wp_join_group`, `wp_loop_inv`, `wp_while_record`, or `floop` cleanly. |
| `ftactic => <tactics>` | `sym =>` | Run ordinary Lean tactics inside a `sym =>` block, then re-internalize newly introduced hypotheses into the ambient E-graph. |
| `fcall` / `fcall!` | `by`, `sym =>` | Apply a callee specification, frame its precondition, and repack its post-call heap. |

**Structured control-flow pattern (`fsteps_nogrp` + `wp_join_group`):**

```lean
sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_join_group JoinInv ?_ ?_
      · rintro J ⟨ret, ⟨⟩⟩ ml hJ
        sym =>
          fsteps
          fframe
      · intro J hJ
        sym =>
          fsteps
          ftactic => exact hJ ...
```

## 3.2 C0 Structs & Byte Views (`c0_record_bytes!`)

[`LeanQbe/T/Frontend/C0/RecordBytesElab.lean`](../LeanQbe/T/Frontend/C0/RecordBytesElab.lean)
provides three commands that turn C0 `struct` declarations into verified Lean record types and
`@[fc_bytes]` byte-layout theorems:

- `c0_record_bytes! [S1, S2] "<C0 source>"`
- `c0_decl_and_record_bytes! [modPfx] [S1, S2] "<C0 source>"`
- `c0_header_record_bytes! [S1, S2] "<header.h>"`

For each struct `S`, the elaborator generates: `structure S` (with explicit `_pad<k>` fields for
any alignment/trailing padding), `S.sizeof`, `@[reducible] S.At`, `S.toBytes` (balanced binary
tree), `S.fromBytes`, 2-argument `S.set_<path>` setters, `[grind hom] S.toBytes_length`,
`@[fc_bytes]` `S.slice_<path>` and `S.set_<path>_toBytes` rules, `S.fromBytes_toBytes`,
`S.toBytes_fromBytes`, `S.toBytes_inj`, `S.of_region`, and `S.of_region_frame` (plus `whole_<f>`
and `toBytes_eq` for 1-field unpadded structs so loads/stores need zero `dsimp`).

### Canonical Heap Spelling: `Eq (s.At a)`

Use `Eq (s.At a)` as the canonical heap predicate for a C0 struct `s : S` at address `a`:

```lean
abbrev S.At (s : S) (a : BitVec 64) : Mem 64 := (S.toBytes s).At a
```

Because `S.At` is `@[reducible]`, `Eq (s.At a)` is definitionally equal to `Eq ((S.toBytes s).At a)`
and matches `eq_At_eq_bytes` in Pass 0 with zero extra normalization rules. It works uniformly with
`fsteps`, `framecalc`, `fframe`, `kframe`, and nested sub-structs (`Eq (s.d.At h)`).

### Small vs. Large Structs & Structural Nesting

- **Small structs (`≤ 8` slots)**: `@[fc_bytes] S.set_<path>_toBytes` rewrites stores directly to
  native Lean `{ s with f := v }` syntax (`S.mk ...`).
- **Large structs (`> 8` slots)**: `@[fc_bytes] S.set_<path>_toBytes` rewrites stores to compact
  2-argument `S.set_<path> s v` (`@[expose] def`, `rfl`-defEq to `{ s with ... }`), keeping
  multi-store stepping O(K) rather than O(N·K²) even on 140+ field headers. `framecalc` and
  `upd_nf` bridge `S.set_<path>` and `{ s with ... }` automatically.
- **Structural nested records**: Named embedded non-union structs become real Lean fields (e.g.,
  `FullHdr.d : KissatDimacs`), while only anonymous inline `struct { ... }` fields are flattened.
  You get both whole-substruct callee framing (`&h->d` carves `Eq (s.d.At h)` from `Eq (s.At h)`)
  and O(1) direct leaf access (`h->d.val` reads/writes `s.d.val` without splitting `d`).
- **Design guideline**: Decompose large C state headers into cohesive sub-structs (`≤ 8` fields
  each) embedded structurally inside a top-level header.

### Cross-Module Header Sharing & Legacy Specs

Keep C0 source headers strictly data-pure (`Src/Header.lean` using `c0_header!`, with no proof
imports). Invoke `c0_header_record_bytes!` once in a shared `public section` specification-header
module:

```lean
module
public import MyProj.Src.Header
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Frontend.C0.RecordBytesElab -- private import!

public section
namespace MyProj.Spec
c0_header_record_bytes! [SubRec, MainHdr] "my_header.h"
end MyProj.Spec
end
```

All generated types, setters, `[grind hom]` lemmas, and `@[fc_bytes]` rules export to downstream
proof modules without leaking elaborator or tactic imports into `Src/`.

For **legacy specs** that already expose custom heap predicates (e.g., `legacyMem a s`), define an
`abbrev` state mapper `toRec` and register a single `@[framecalc]` bridge equation so existing
theorem signatures stay unchanged:

```lean
@[framecalc] theorem legacyMem_eq_At (a : BitVec 64) (s : LegacyState) :
    legacyMem a s = Eq (s.toRec.At a) := by ...
```

### Padded Structs, Allocator Lifecycles & Coexistence

- **After `Malloc`**: Use `S.of_region` or `S.of_region_frame` to turn `region a S.sizeof ⋆ R` into
  `∃ s : S, (Eq (s.At a) ⋆ R) m`.
- **Before `Free`**: `framecalc` frames `Eq (s.At a) ⊢ region a S.sizeof` automatically via
  `region_of_bytes` + `[grind hom] S.toBytes_length`.
- **Coexistence**: Records (`Eq (s.At a)`), typed arrays (`array (t := i32) p xs`, `array64 p xs`),
  and raw byte buffers (`bytes buf bs`) coexist freely in the same heap; E-graph aliasing matches
  `p = q` and `p = q + c` across all of them.

## 3.3 Kraken Assembly / Machine-Level Stepping (`KStep`)

[`LeanQbe/T/Logic/FrameCalc/KStep.lean`](../LeanQbe/T/Logic/FrameCalc/KStep.lean) adapts FrameCalc
to Kraken's machine-code symbolic stepper `kstep` (used in LeanQbe's Amd64 and Arm64 backend
correctness proofs):

- **`kframe`** (`sym =>` tactic): Finds the heap goal `(Eq (?bs.At a) ⋆ ?R) m` emitted by `kstep`
  for a machine load or store, groups it with its coupled `?bs.length = n` goal and any goals
  sharing those metavariables, cleans Kraken address arithmetic and width matches with `Sym.Simp`
  (`ksimpExt` + base arithmetic rules), and invokes `framecalc`.
- **Post-store transport**: Facts about `Mem.storeInt m a n v` are produced automatically by
  `Std.Store`'s `@[framecalc_heap Mem.storeInt]` procedure, so consecutive stores (such as Arm64
  `STP` storing two 64-bit registers or Amd64 `movq` to memory) step cleanly as
  `sym => kstep; kframe; kstep; ...`.
- **Existential opening**: When `kstep` writes into a `region`, `kframe` packs isolated root
  metavariables into an existential and discharges them cleanly so `region_open` does not hit the
  caller-metavariable escape restriction.

## 3.4 Bedrock2-Style Data Structures & Idioms

LeanQbe's test suite includes 9 complete C0 ports of classic Bedrock2 benchmarks in
[`LeanQbeTest/T/FrameCalc/Bedrock2/`](../LeanQbeTest/T/FrameCalc/Bedrock2/) and their proofs in
`LeanQbeTest/T/FrameCalc/B2*Test.lean`. These exercise key low-level systems patterns:

- **Aliased read-only containment (`B2Uint128Test`)**: Deriving multiple `m =*> array64 x xs`
  views from a single heap hypothesis alongside a disjoint read-write output buffer.
- **Unaligned overlapping byte stores (`B2FlatConstMemTest`, `C0ArpTest`)**: Storing 4 bytes at
  `a + 14` between loads at `a + 16` via `bytesSlice` + `bytesMerge`.
- **Pointer-bumping byte loops (`B2MemOpsTest`, `C0LoopTest`)**: `memset`, `memcpy`, `memconst4`,
  `memswap`, and `memequal` using `bytes_len0`, `bytesMerge`, and `wp_loop_inv` / `floop`.
- **Typed array loops & modulo indexing (`B2BsearchTest`, `B2RingBufferTest`)**: Shift-based
  midpoint arithmetic and ring-buffer wraparound indices discharged via `array64` / `array (t := i32)`
  focusing.
- **Allocator lifecycles & recursive heaps (`B2StackAllocTest`, `B2TreeSetTest`, `B2CritbitTest`)**:
  `Malloc` → `of_region_frame` → `fsteps` → `Free`, custom `@[framecalc]` recursive tree/critbit
  rules, and modular helper calls.

## 3.5 Scalable Proof Architecture (`Spec/` + `Proofs/` Modularity)

Large verified C0 codebases in this repository (Kissat, ARiSCA, CEC, Bitblast, LeanLCNF Runtime,
LRAT-Bytes) follow a uniform modular layout that keeps build times fast and proofs `<= std3` with
zero `maxHeartbeats` overrides:

1. **Pure `Src/`**: Contains only C0 source definitions and headers (no proof or tactic imports).
2. **Pure `Spec/`**: One spec file per C0 function (`Spec/<Sub>/<fn>.lean`) plus a single shared
   `Spec/HdrRecord.lean` that privately imports `Src.Header` and runs `c0_header_record_bytes!`.
   Other `Spec/` files have zero `Src/` imports.
3. **Leaf `Proofs/<Sub>/<fn>.lean`**: Imports only its own `Spec`, its `Src` file, local helper
   lemmas, and direct callee `Spec` files—abstracting callees via `(hFn : Γ.Has "fn" fnSpec)`
   parameters. Uses `set_option framecalc.check true`, `sym => fsteps` / `fsteps_nogrp`, `fcall`,
   and `floop`.
4. **File hubs `Proofs/<Sub>.lean`**: Privately import the leaf WP theorems and assemble the
   subsystem's `SegCert` / signature table.

For a full walkthrough of porting C0 modules into this architecture, see
[c0_spec_porting_guide.md](c0_spec_porting_guide.md).

---

# Part 4 — Worked Examples & Real-World Use Cases

All snippets below are taken directly from verified test and production files in this repository.

## 4.1 Example 1: Standalone Generic Heap Framing & Custom Containers

### Basic AC Framing, Aliasing, `using`, and `m =*> P`

From [`V1GoalsTest.lean`](../LeanQbeTest/T/FrameCalc/V1GoalsTest.lean) and
[`SessionTest.lean`](../LeanQbeTest/T/FrameCalc/SessionTest.lean):

```lean
import LeanQbe.T.Logic.FrameCalc

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

-- 1. AC framing inside `sym =>` mode:
theorem cancel_sym_mode (a b v1 v2 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a v1 ⋆ (cell64 b v2 ⋆ R)) m) :
    ∃ F, (cell64 b v2 ⋆ F) m := by
  sym => framecalc

-- 2. E-graph pointer aliasing (`sCur_m = s_m`) and negative offsets:
theorem neg_offset_and_alias (hdr s_m sCur_m v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (halias : sCur_m = s_m)
    (hm : (cell64 (hdr - 2304) v ⋆ cell64 s_m v ⋆ R) m) :
    ∃ F, (cell64 (hdr - 2304#64) v ⋆ cell64 sCur_m v ⋆ F) m := by
  framecalc

-- 3. Disambiguating multiple heap hypotheses with `using` (by name or by type):
theorem using_type_selects (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop)
    (h1 : (cell64 a 1 ⋆ P) m) (h2 : (Q ⋆ cell64 a 1) m) :
    ∃ F : Mem 64 → Prop, (cell64 a 1 ⋆ F) m := by
  framecalc using ‹(Q ⋆ cell64 a 1) m›

-- 4. Coupled byte-slice carving (`sub.length = 4` solved alongside framing):
theorem bytes_carve (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 64) (hm : (bytes a bs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 14) sub ⋆ F) m ∧ sub.length = 4 := by
  framecalc

-- 5. Deriving multiple read-only containment views (`m =*> P`) from one hypothesis:
theorem aliased_views (x : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 x xs ⋆ R) m) :
    (m =*> array64 x xs) ∧ (m =*> array64 x xs) ∧ (m =*> array64 x xs) := by
  framecalc
```

### Custom Predicates: `@[framecalc → repack := ...]` and `@[frameproc]`

From [`ToyTest.lean`](../LeanQbeTest/T/FrameCalc/ToyTest.lean): you can teach `framecalc` about any
custom separation-logic predicate with a declarative rule (plus a `repack` inverse) or a
procedural `@[frameproc]` splitter:

```lean
opaque word : BitVec 64 → Nat → Mem 64 → Prop

def pair (a : BitVec 64) (x y : Nat) : Mem 64 → Prop := word a x ⋆ word (a + 8) y

theorem pair_close (a : BitVec 64) (x y : Nat) (m : Mem 64)
    (h : (word a x ⋆ word (a + 8) y) m) : pair a x y m := h

@[framecalc → repack := pair_close]
theorem pair_open (a : BitVec 64) (x y : Nat) (m : Mem 64)
    (h : pair a x y m) : (word a x ⋆ word (a + 8) y) m := h

theorem toy_pair_open (m : Mem 64) (a : BitVec 64) (h : pair a 1 2 m) :
    ∃ F : Mem 64 → Prop, (word (a + 8) 2 ⋆ F) m := by
  framecalc
```

For recursive or indexed containers (such as `stk a [1, 2, 3]` in `ToyTest.lean`), registering
`@[frameproc MyMod.stk]` returns `.rewrite rhs eq msg fold`, allowing `framecalc` to pop on demand
until addresses like `a + 8 + 8` meet `a + 16` in the E-graph and then fold back via `fold`.

## 4.2 Example 2: Record Views, Array Views & Lazy Subset Carving

### C0 Structs (`Eq (s.At a)`) and Nested Sub-Structs

From [`RecordBytesTest.lean`](../LeanQbeTest/T/FrameCalc/RecordBytesTest.lean):

```lean
-- Turn a freshly allocated `region` into a typed record view:
theorem bst_of_region_frame_At (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region a BstNode.sizeof ⋆ R) m) :
    ∃ s : BstNode, (Eq (s.At a) ⋆ R) m := by
  obtain ⟨s, hs⟩ := BstNode.of_region_frame hm
  exact ⟨s, by framecalc⟩

-- Step a C0 struct initializer directly to native Lean record update syntax:
theorem bst_init_At_safe (Γ : Env) (X : XPost) (p l r : BitVec 64) (k : BitVec 32) (s : BstNode)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At p) ⋆ R) m) :
    Func.wp Γ bst_init_body (p, l, k, r, ()) m
      (fun _ m' =>
        (Eq (({ s with left := l, key := k, right := r } : BstNode).At p) ⋆ R) m') X := by
  sym =>
  fsteps
  fframe

-- Carve an embedded sub-struct (`&h->d`) directly from a 144-field outer header:
theorem fullhdr_At_slice_d_At (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At h) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (Eq (s.d.At h) ⋆ F) m := by
  framecalc
```

### Opt-In `ArrayView` (`i32` ↔ `i64`) Bridges

From [`ArrayViewBridgeTest.lean`](../LeanQbeTest/T/FrameCalc/ArrayViewBridgeTest.lean):

```lean
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView

-- Forward view conversion (exact packed value):
theorem fc_i32_to_u64_fwd (a : BitVec 64) (xs : List (BitVec 32)) (n : Nat)
    (hlen : xs.length = 2 * n) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    (array64 a (packU32ToU64 xs) ⋆ R) m := by
  framecalc [→ array_i32_to_array64]

-- Backward view conversion (existential target):
theorem fc_i32_to_u64_bwd (a : BitVec 64) (xs : List (BitVec 32)) (n : Nat)
    (hlen : xs.length = 2 * n) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ ys : List (BitVec 64), ys.length = n ∧ (array64 a ys ⋆ R) m := by
  framecalc [← array64_of_array_i32]
```

### `fc_unfold` + `fcarve` on Large Array Bundles

From [`KissatArrSetTest.lean`](../LeanQbeTest/T/KissatArrSetTest.lean):

```lean
fc_unfold AnalyzeReasonsMem

theorem test_fcarve_by_and_sym (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    (ArrSet h [.heap, .score] vs ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ∉ [.heap, .score])) vs ⋆ R) m := by
  fcarve [.heap, .score] at hm
  framecalc
```

## 4.3 Example 3: Bedrock2 C0 Loop & Production C0 Function Call

### Bedrock2 `bsearch` Loop (`fsteps` + `wp_loop_inv` + `framecalc`)

From [`B2BsearchTest.lean`](../LeanQbeTest/T/FrameCalc/B2BsearchTest.lean): a C0 binary search over
a 64-bit array with shift-computed midpoint `left + (((right - left) >> 4ULL) << 3ULL)` is verified
in 11 lines of proof:

```lean
theorem bsearch_safe (Γ : Env) (X : XPost) (left right target : BitVec 64)
    (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i64) left xs ⋆ R) m) (hlen : (right - left).toNat = 8 * xs.length) :
    Func.wp Γ bsearch_body (left, right, target, ()) m
      (fun _ m' => (array (t := i64) left xs ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (l, r, ()) m' => (l - left).toNat % 8 = 0 ∧ (r - left).toNat % 8 = 0 ∧
        (l - left).toNat ≤ (r - left).toNat ∧ (r - left).toNat ≤ 8 * xs.length ∧
        (array (t := i64) left xs ⋆ R) m')
      (fun (l, r, ()) _ => (r - left).toNat - (l - left).toNat) (fun J hJ => ?_)
      (fun J (l, r, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)
```

### Production C0 Callee Composition (`fsteps` + `fcall`)

From [`Cec/Proofs/AigStrash/cec_aig_or.lean`](../LeanQbe/T/Examples/Cec/Proofs/AigStrash/cec_aig_or.lean):
`cec_aig_or` delegates to `cec_mk_and` via De Morgan's law. `fsteps` steps up to the call, `fcall`
automatically frames `cecMkAndSpec` and repacks the post-call heap, and `fsteps` splits the return
branches:

```lean
public theorem cec_aig_or_wp (Γ : Env) (hMkAnd : Γ.Has "cec_mk_and" cecMkAndSpec) :
    ∀ xs m Q X, cecAigOrSpec xs m Q X → Func.wp Γ cec_aig_or_body xs m Q X := by
  rintro ⟨cx, lhs, rhs, ⟨⟩⟩ m Q X ⟨s, newW, ht, ng, R, hInv, hLhs, hRhs, hMem, hQ⟩
  sym =>
    fsteps
    fcall hMkAnd
    · fsteps
      · ftactic => ...   -- error return (`cecNone32`)
      · ftactic => ...   -- success return (`out' ^^^ 1`)
```

## 4.4 Example 4: Kraken Assembly Machine-Level Stepping (`kframe`)

From [`Amd64/FrameLemmas.lean`](../LeanQbe/T/Amd64/FrameLemmas.lean) (64-bit memory store) and
[`Arm64/FrameLemmas.lean`](../LeanQbe/T/Arm64/FrameLemmas.lean) (paired stack-register store `STP`):

```lean
-- Amd64: `movq %r, addr` into an 8-byte `region` produces `cell64 a (s.regs.get64 r) ⋆ R`
private theorem x64StAddr_fallsTo (r : Reg64) (addr : AddrExpr) (a : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hmem : (region a 8 ⋆ R) s.dmem) :
    Directive.FallsTo (ins (.mov (.mem addr) (.reg (q r)))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        (cell64 a (s.regs.get64 r) ⋆ R) s'.dmem) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, haddr p]
  sym => kstep; kframe; kstep; tactic =>
  exact hk _ ⟨rfl, rfl, rfl, by framecalc⟩
```

On Arm64, `armStpSpXReg_wp` steps a two-register `STP` instruction with two back-to-back
`kstep; kframe` calls in the same `sym =>` session (`sym => kstep; kframe; kstep; kframe; kstep;
tactic => exact hk _ ⟨rfl, fun _ _ => rfl, rfl, by framecalc⟩`), sharing the ambient E-graph across
both 8-byte stores.

## 4.5 Real-World Use Cases Across the Repository

FrameCalc powers both the repository's large-scale verified C0 applications and its machine-code
backend frame lemmas—with **zero `set_option maxHeartbeats`** overrides across all production
proof suites and kernel-checked `<= std3` theorems:

| Suite / Component | FC Proof Files | Typical Tactics & Features Used | Highlights |
|---|---:|---|---|
| **Kissat SAT Solver** (`Kissat/Proofs/`) | 524 / 583 | `fsteps_nogrp` (5,183), `framecalc` (1,619), `fsteps` (455), `canonAddr`, `normIdx`, `foldPk`, `fc_unfold`, `fcarve`, `upd_nf`, `fcall` | 38 subsystems, 144-field `FullHdr` (`Eq (h.At hp)`), 41-array `ArrSet` bundle; `493` files run with `framecalc.check true`. |
| **LeanLCNF Runtime** (`LeanLCNF/Runtime/`) | 107 / 258 | `framecalc` (554), `fsteps` (175), `fsteps_nogrp` (133), `fcall` (42) | Verified C0 runtime primitives including multi-precision `BigNum` arithmetic; `107` files with `framecalc.check true`. |
| **ARiSCA** (`Arisca/Proofs/`) | 65 / 95 | `framecalc` (381), `fsteps_nogrp` (66), `fsteps` (28), `fframe`, `c0_header_record_bytes!` | Verified C0 arithmetic/AIG routines; pure `Spec/` (`0` `Src/` imports); `65` files with `framecalc.check true`. |
| **CEC** (`Cec/Proofs/`) | 57 / 65 | `framecalc` (280), `fsteps` (233), `fsteps_nogrp` (94), `fcall` (14), `floop` | Combinational equivalence checker (`CecCtx` record view, hash-table strash loops via `floop`); `57` files with `framecalc.check true`. |
| **Bitblast** (`Bitblast/Proofs/`) | 47 / 100 | `framecalc` (285), `fsteps` (173), `fsteps_nogrp` (65), `fcall` (54), `fframe` | Bit-vector bitblaster over 22-field `BVHdr` and arena memory; `45` files with `framecalc.check true`. |
| **LRAT-Bytes** (`LratBytes/Proofs/`) | 10 / 21 | `framecalc` (87), `fsteps`, `@[framecalc]` | Streaming byte-level DIMACS/LRAT parsing proofs; pure `Spec/` (`0` `Src/` imports). |
| **Kraken Backends** (`Amd64/`, `Arm64/FrameLemmas.lean`) | 2 / 2 | `sym => kstep; kframe; ...`, `framecalc` | Machine-level stack and address load/store frame lemmas for both x86-64 and AArch64. |
| **Bedrock2 Benchmarks & Unit Suite** (`LeanQbeTest/T/FrameCalc/`) | 56 test files | All tactics, options, and negative `#guard_msgs` tests | 9 Bedrock2 C0 ports (`bsearch`, `critbit`, `flat_const_mem`, `memops`, `ring_buffer`, `stackalloc`, `swap`, `tree_set`, `uint128`) plus scale/budget regression gates. |
