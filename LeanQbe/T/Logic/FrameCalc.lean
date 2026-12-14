module

public import LeanQbe.T.Logic.FrameCalc.Std
public import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
public import LeanQbe.T.Logic.FrameCalc.FcFields
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# `framecalc`: Separation-Logic Framing and Repacking

Top-level re-export of the `SymM`/`GrindTacticM`-based `framecalc` tactic and standard library
(`Addr`, `List`, `Bytes`, `Region`, `Cell`, `Array`, `Store`). See `docs/framecalc_guide.md` for
the full user & contributor guide (including C0 record-bytes workflows, `Eq (s.At a)`, hybrid
legacy migration, and troubleshooting).

## Quick Start

```lean
import LeanQbe.T.Logic.FrameCalc
open scoped LeanQbe.T.FC -- activates `[scoped grind hom]` lemmas for addresses, lists, 1-byte loads
```

For domain-specific integrations, import as needed:
* `LeanQbe.T.Logic.FrameCalc.Std.C0` — C0 typed `cell (t := i8/i16/i32/i64)` and `array (t := t)`
  rules and slicing procedure.
* `LeanQbe.T.Logic.FrameCalc.C0Stepper` — hybrid C0 `wp` stepper (`fstep`, `fsteps`,
  `fsteps_nogrp`, `ftactic =>`).
* `LeanQbe.T.Logic.FrameCalc.KStep` — Kraken `kstep` adapter (`kframe` in `sym =>` mode).
* `LeanQbe.T.Frontend.C0.RecordBytesElab` — `c0_record_bytes!` / `c0_header_record_bytes!` record
  views (`S.At`, `S.toBytes`, `S.fromBytes`, `S.set_*`, `@[fc_bytes]` rules).

## Rule Attributes

* `@[framecalc]` — definitional equation `P = Q` (unfolds on source or target demand).
* `@[framecalc →]` — forward implication `H → C` (applies to source atoms).
* `@[framecalc ←]` — backward implication `H → C` (applies to target atoms; in `pass3`, `←`
  rules are tried **before** `=` equations, so decoders like `cell64_of_bytes` fire when the value
  is an unknown metavariable and fall through to `=` when the value is known).
* `@[framecalc norm]` — eager normalization (e.g. `cell (t := i64) a v = cell64 a v`).
* **Guards vs. obligations (`FC.Later`)**: ordinary `Prop` hypotheses on a rule are checked as
  search guards; wrap a side condition in `FC.Later P` to defer it as a post-search obligation.
* Keep **one canonical rule per predicate head** in the global registry; override locally with
  `framecalc [-rule, r]`.

## Tactic Forms

* `framecalc` — frame the main spatial goal (`P m` or `m =*> P` / `∃ …, P m ∧ …`).
* `framecalc using h` — restrict framing to a specific heap hypothesis `h`.
* `framecalc [r, → r, ← r, -r]` — add (local hypothesis or global theorem) or disable (global)
  rules for a single call.
* `sym => framecalc` / `sym => fframe` — run inside a `sym =>` session, sharing the ambient E-graph
  and `Sym` hash-consing table.
* `fstep` / `fsteps` / `fsteps_nogrp` (`C0Stepper`) — step C0 `wp` goals (loads, stores, joins,
  `c0_hstep`; `fsteps_nogrp` stops before `Expr.group` for `wp_join_group` / `wp_while_record`).
* `kframe` (`KStep`) — frame Kraken `kstep` load/store heap and length goals in `sym =>`.
* `m =*> P` — notation for `∃ R, (P ⋆ R) m` (frame-existential target).

## Robust Proof Style

* **Canonical C0 record spelling**: use `Eq (s.At a)` (`@[reducible]` alias for
  `bytes a (S.toBytes s)`).
* **Non-linear guards**: prove non-linear arithmetic facts (e.g. `i * stride + k ≤ n`, overflow
  bounds) with `have` *before* `fsteps` so they are in the E-graph when memory steps fire.
* **Hygienic binders**: `fsteps` / `framecalc` generate hygienic (`✝`) binders (`m'`, `ld`, `pk`);
  do not rely on auto-generated names or `rename_i`—let `fframe` / `grind` match by type.
* **Existentials**: let `framecalc` peel leading `∃` binders on spatial goals directly rather than
  manually supplying witnesses.
* **`bytesSlice` bound**: slicing a byte buffer may leave a residual `xs.length ≤ 2 ^ 64`
  obligation; discharge it with `omega` or keep the buffer length bound in context.

## Debugging & Safety Switches

* `set_option trace.framecalc.{search,solver,match,repack} true` — trace framing internals.
* `set_option trace.fstep true` — trace C0 `wp` steps.
* `set_option framecalc.check true` — kernel-check every proof term built by `framecalc`
  immediately (recommended during development and in tests; off by default for speed).
* `set_option framecalc.fastProp false` — disable the fast `Prop` short-circuit and route all
  pure side conditions through full `grind` (diagnostic/escape hatch).
* `set_option fstep.stepBudget 256` — adjust maximum steps per `fsteps` call.
-/

set_option autoImplicit false
