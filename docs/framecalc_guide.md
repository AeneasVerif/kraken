# FrameCalc User & Contributor Guide

`framecalc` is LeanQbe's separation-logic framing, repacking, and symbolic stepping engine built on
Lean 4's `SymM` / `GrindTacticM` infrastructure. It automates heap framing (`framecalc` / `fframe`),
C0 `wp` stepping (`fstep` / `fsteps` / `fsteps_nogrp`), Kraken Arm64/Amd64 `kstep` framing
(`kframe`), and C0 struct-to-bytes reasoning (`c0_record_bytes!`).

---

## 1. Quick Start

```lean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0       -- C0 typed `cell` / `array` rules & slicing
import LeanQbe.T.Logic.FrameCalc.C0Stepper    -- `fstep`, `fsteps`, `fsteps_nogrp`, `ftactic =>`
import LeanQbe.T.Logic.FrameCalc.KStep        -- `kframe` for Kraken `kstep` (Arm64 / Amd64)

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC                      -- activates `[scoped grind hom]` rules
```

Always `open scoped LeanQbe.T.FC` in proof files: it activates `[scoped grind hom]` rules for
address arithmetic, `List.length` of slices/updates, and 1-byte raw `bytes` decoding.

---

## 2. Architecture Overview

* **`SymM` / `GrindTacticM` engine**: In `sym =>` mode, `fsteps`, `fframe`, `framecalc`, and
  `kframe` share the ambient Grind E-graph and `Sym` hash-consing table across steps—never
  rebuilding the E-graph per step and keeping proof DAGs linear.
* **Two framing spellings**:
  * `framecalc` (works in both `by` mode and `sym =>` mode).
  * `fframe` (`sym =>` alias for `framecalc` that reuses the ambient E-graph directly).
* **Steppers**:
  * `fstep` / `fsteps`: step C0 `wp` goals (loads, stores, pure ops, branches, joins, `c0_hstep`).
  * `fsteps_nogrp`: like `fsteps`, but stops before decomposing `Expr.group` so you can apply
    `wp_join_group` or `wp_while_record` cleanly.
  * `kframe`: frames Kraken `kstep` load/store heap and byte-length goals inside `sym =>`.
* **Fast pure solver stack (`Session.lean`, `FastProp.lean`)**:
  1. Memo table (`memo` / `failed`), exact assumption match, and bounded record-projection
     reduction (`reduceRecordProjChain?`).
  2. Read-only `FastProp` (ground arithmetic, `BitVec` affine equality, E-graph `Nat` evaluation).
  3. Ambient Grind E-graph (congruence closure, pointer aliasing `p = q` and `p = q + c`, and
     `List.set` equations `pk = xs.set i v`).
  4. Grind contradiction search with `ematch := 0` (normalizer, `[grind hom]` rules, ring, CutSat,
     case splits).
* **`@[fc_bytes]` `Sym.Simp` normalizer**: After byte-slice loads or stores on `bytes a bs`,
  `FC.Bytes.bytesSlice` runs `Sym.Simp` with `@[fc_bytes]` rules to fold slices back into record
  projections (`s.f`) and record updates (`{ s with f := v }` or `S.set_f s v`).

---

## 3. Effective Use with C0 Records (`c0_record_bytes!`)

`LeanQbe.T.Frontend.C0.RecordBytesElab` provides three commands:
* `c0_record_bytes! [S1, S2] "<C0 source>"`
* `c0_decl_and_record_bytes! [modPfx] [S1, S2] "<C0 source>"`
* `c0_header_record_bytes! [S1, S2] "<header.h>"`

For each struct `S`, it emits `structure S`, `S.sizeof`, `S.At`, `S.toBytes`, `S.fromBytes`,
2-arg `S.set_<path>` setters, `[grind hom] S.toBytes_length`, `@[fc_bytes]` slice/update lemmas,
`S.fromBytes_toBytes`, `S.toBytes_fromBytes`, `S.toBytes_inj`, `S.of_region`, and
`S.of_region_frame`.

### 3.1 Canonical Heap Spelling: `Eq (s.At a)`

Use `Eq (s.At a)` as the canonical heap predicate for a C0 record `s : S` at address `a`:

```lean
abbrev S.At (s : S) (a : BitVec 64) : Mem 64 := (S.toBytes s).At a
```

Because `S.At` is `@[reducible]`, `Eq (s.At a)` is definitionally equal to `Eq ((S.toBytes s).At a)`
and `bytes a (S.toBytes s)` at `.reducible` transparency—it matches `eq_At_eq_bytes` in Pass 0 with
zero extra `norm` rules, and works seamlessly with `fsteps`, `framecalc`, `fframe`, `kframe`, and
nested sub-structs (`Eq (s.d.At h)`).

### 3.2 Keep Structs Small & Modular

* **Small structs (`≤ 8` slots)**: `@[fc_bytes] S.set_<path>_toBytes` automatically rewrites stores
  to native Lean `{ s with f := v }` (`S.mk ...`, nesting `Sub.mk ...` when `Sub` is also small).
  This gives native record syntax with zero boilerplate.
* **Large structs (`> 8` slots)**: `@[fc_bytes] S.set_<path>_toBytes` automatically rewrites stores
  to compact 2-arg `S.set_<path> s v` (`@[expose] def`, `rfl`-defEq to `{ s with ... }`). This
  keeps multi-store stepping `O(K)` instead of `O(N·K²)` on 20–150+ field structs.
* `S.set_<path>` is emitted uniformly for every struct regardless of size, and `framecalc`'s
  `proveStructEq?` / `reduceRecordProjChain?` bridges `S.set_<path> s v` and `{ s with ... }`
  automatically.
* **Design advice**: decompose large C state headers into cohesive sub-structs (`≤ 8` fields each)
  embedded structurally in a top-level header.

### 3.3 Structural Nested Records

Named embedded non-union structs become real Lean fields (`FullHdr.d : KissatDimacs`), while only
truly anonymous inline `struct { ... }` fields are flattened. This gives you **both**:
1. **Whole-substruct callee framing** for `&h->d`: `FullHdr.slice_d` / `FullHdr.set_d_toBytes`
   carves `Eq (s.d.At h)` directly from `Eq (s.At h)`.
2. **Direct leaf access** for `h->d.val`: `FullHdr.slice_d_val` / `FullHdr.set_d_val_toBytes`
   reads/writes `s.d.val` in O(1) without manually splitting `d`.

### 3.4 Cross-Module Header Sharing

Keep C0 source headers strictly data-pure (`Src/Header.lean` using `c0_header!`, with no proof
imports). Invoke `c0_header_record_bytes!` once in a shared `public section` proof-header module:

```lean
module
public import MyProj.Src.Header
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Frontend.C0.RecordBytesElab -- private import!

public section
namespace MyProj.Proof
c0_header_record_bytes! [SubRec, MainHdr] "my_header.h"
end MyProj.Proof
end
```

All generated types, `S.sizeof`, `S.At`, `S.toBytes`, `S.fromBytes`, `S.set_*`, `[grind hom]`, and
global `@[fc_bytes]` rules export cleanly to every downstream proof module without leaking
elaborator/tactic imports into `Src/`.

### 3.5 Hybrid Migration for Legacy Specs

* For **new or self-contained modules**, write specs directly with `Eq (s.At a)`.
* For **legacy specs** with existing named heap predicates (`bvHdrMem`, `dimacsState`, `FullMem`),
  define an `abbrev` state mapper `toRec` and register a single `@[framecalc]` bridge equation:
  ```lean
  @[framecalc] theorem legacyMem_eq_At (a : BitVec 64) (s : LegacyState) :
      legacyMem a s = Eq (s.toRec.At a) := by ...
  ```
  Existing theorem signatures stay completely unchanged while `framecalc`/`fsteps` operate on the
  generated record view with zero manual unfolding.

### 3.6 Padded Structs & Allocator Lifecycles

* Alignment gaps and trailing padding are tiled explicitly with `_pad<k> : BitVec _ := 0` slots
  (collision-checked against user field names), so `S.toBytes` and `S.fromBytes` form a total
  bijection on `bs.length = S.sizeof` (`S.fromBytes_toBytes`, `S.toBytes_fromBytes`,
  `S.toBytes_inj`).
* **After `Malloc`**: use `S.of_region` or `S.of_region_frame` to turn `region a S.sizeof ⋆ R`
  into `∃ s : S, (Eq (s.At a) ⋆ R) m`.
* **Before `Free`**: `framecalc` frames `Eq (s.At a) ⊢ region a S.sizeof` automatically via
  `bytes_to_region` + `[grind hom] S.toBytes_length`.

### 3.7 Typed Arrays & Raw Byte Buffers

* **Coexistence**: records (`Eq (s.At a)`), typed arrays (`array (t := i32) p xs`,
  `array64 p xs`), and raw byte buffers (`bytes buf bs`) coexist freely in the same heap.
* **E-graph pointer aliasing**: `framecalc` matches `p` against `q` (when `p = q`) and `p` against
  `q + c` (when `p = q + c` is in the E-graph) automatically for both `bytes` and `array` slicing.
* **No-wrap index bounds**: for `array (t := i32) a xs` at index `i`, prove `i.toNat < xs.length`
  and (when `i` is computed by `u32` addition) the no-wrap bound upfront with `have`.
* **Opt-in bridges**: `array*_to_bytes` is opt-in (pass `[array64_to_bytes]` when needed) so typed
  arrays do not prematurely degrade into raw bytes.
* **1-byte raw `bytes` decoding**: with `open scoped LeanQbe.T.FC`, loading 1 byte (`u8`/`char`)
  from `bytes buf bs` decodes automatically via `[scoped grind hom]` (`ofInt_ofBytes_singleton`,
  `ofInt_ofBytes_take1_zero_getD`, `getD_drop`) inside `framecalc` (`(bs.getD i 0).toBitVec`), and
  via `[scoped grind =]` (`ofInt_ofBytes_take1`, `ofInt_ofBytes_take1_zero`) in user `grind`
  (`bs[i].toBitVec`).

---

## 4. Tactic Patterns & Troubleshooting

### 4.1 Structured Control Flow (`fsteps_nogrp`, `wp_join_group`, `wp_while_record`)

Use scoped `sym =>` blocks with `fsteps_nogrp` around join points and loops, ending branches with
`fframe`:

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

### 4.2 Common Pitfalls & Fixes

* **Non-linear arithmetic guards**: Grind's CutSat is linear. Prove non-linear facts (e.g.,
  `i * stride + k ≤ n`, `u32` addition no-wrap `a.toNat + b.toNat < 2 ^ 32`) with `have` *before*
  entering `sym => fsteps` so they sit in the E-graph when memory steps fire.
* **Duplicate heap hypotheses**: If two hypotheses assert the same memory state `m`, specify which
  one to frame from with `framecalc using hm` / `fframe using hm`.
* **Suppressing `region_open`**: If you want to keep `region a n` intact instead of opening it to
  `∃ bs, bytes a bs`, use `framecalc [-region_open]`.
* **Hygienic `✝` binders**: `fsteps` introduces hygienic binders (`ld✝`, `pk✝`, `m'✝`). Do not
  `rename_i` them—match by type (`‹...›`) or let `fframe` / `grind` discharge them automatically.
  (Note: `List.set` updates `pk✝ = xs.set i v` enter Grind's E-graph automatically.)
* **Helper calls (`c0_hcall`)**: Apply `c0_hcall hFn` inside `ftactic =>`, frame the callee's
  precondition with `by framecalc`, and resume stepping the continuation inside a fresh `sym =>`.

### 4.3 Debugging & Safety Switches

| Option | Effect |
|---|---|
| `set_option trace.framecalc.search true` | Trace framing passes, rule firings, and procs. |
| `set_option trace.framecalc.solver true` | Trace pure guard & obligation solver queries. |
| `set_option trace.framecalc.match true` | Trace atom matching and argument equality failures. |
| `set_option trace.framecalc.repack true` | Trace `Sym.Simp` (`@[fc_bytes]`) and repacking. |
| `set_option trace.fstep true` | Trace each C0 `wp` step in `fstep`/`fsteps`. |
| `set_option framecalc.check true` | Kernel-check every proof term immediately (use in tests/dev). |
| `set_option framecalc.fastProp false` | Bypass `FastProp` and route all pure queries through Grind. |
| `set_option fstep.stepBudget 256` | Adjust maximum steps taken by a single `fsteps` call. |
