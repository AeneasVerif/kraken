# C0 Specification & Proof Porting Guide for FrameCalc

*A practical, end-to-end engineering guide for writing new C0 specifications and incrementally porting existing LeanQbe WP proofs to `framecalc` (`SymM` / `GrindTacticM`) and `c0_record_bytes!`.*

---

## Table of Contents

1. [Mental Model: C0 WP, Separation Logic, and FrameCalc](#1-mental-model-c0-wp-separation-logic-and-framecalc)
2. [Canonical Heap Vocabulary & `c0_record_bytes!`](#2-canonical-heap-vocabulary--c0_record_bytes)
3. [Target Specification Design (Final State)](#3-target-specification-design-final-state)
4. [Target Module & File Architecture (Build Parallelism)](#4-target-module--file-architecture-build-parallelism)
5. [Writing Proofs with FrameCalc: Worked Examples](#5-writing-proofs-with-framecalc-worked-examples)
6. [Anti-Patterns & Common Pitfalls](#6-anti-patterns--common-pitfalls)
7. [The Transition Path: Porting an Existing Codebase](#7-the-transition-path-porting-an-existing-codebase)
8. [Quick-Reference Cheat Sheet & Pre-Merge Checklist](#8-quick-reference-cheat-sheet--pre-merge-checklist)

---

## 1. Mental Model: C0 WP, Separation Logic, and FrameCalc

### 1.1 How C0 functions are specified in LeanQbe

In LeanQbe, every C0 function `f` with argument types `as : List Ty` and return types `rs : List Ty` is verified via a **weakest-precondition (`Func.wp`) judgment** against a **continuation-passing specification (`Spec as rs`)**:

```lean
-- Conceptually:
-- Spec as rs := Vals as → Mem 64 → (Vals rs → Mem 64 → Prop) → XPost → Prop
```

Given:
- an environment `Γ : Env` assigning specifications to callees,
- input arguments `xs : Vals as`,
- initial byte-addressed heap `m : Mem 64`,
- normal postcondition `Q : Vals rs → Mem 64 → Prop`, and
- exit postcondition `X : XPost` (ignored when the function never calls `exit`),

the theorem `∀ xs m Q X, myFnSpec xs m Q X → Func.wp Γ myFn_body xs m Q X` says: *"whenever the initial state satisfies `myFnSpec`, executing `myFn_body` is memory-safe (no out-of-bounds loads/stores or UB) and any terminating state satisfies `Q`."*

To support modular composition via the **separation-logic frame rule**, every `Spec` universally quantifies over an opaque **frame predicate `R : Mem 64 → Prop`** representing the rest of the heap that this function does not touch:

```lean
@[expose] def dimacsBumpSpec : Spec [i64, i64] [] :=
  fun (d_addr, dv, ()) m Q _X =>
    ∃ (d : KissatDimacs) (R : Mem 64 → Prop),
      -- 1. Spatial precondition: only what this function owns + frame R
      (Eq (d.At d_addr) ⋆ R) m ∧
      -- 2. Continuation: caller receives updated footprint + same frame R
      ∀ m',
        (Eq ({ d with mv := d.mv + dv, val := d.val + 1#64 }.At d_addr) ⋆ R) m' →
        Q () m'
```

Look closely at what happens when a caller invokes `dimacs_bump`:
1. The caller has a bigger heap `(Eq (d.At d_addr) ⋆ array64 a xs ⋆ R₀) m`.
2. It instantiates `dimacsBumpSpec`'s frame `R := array64 a xs ⋆ R₀`.
3. `dimacs_bump` returns a new memory `m'` satisfying `(Eq (d'.At d_addr) ⋆ (array64 a xs ⋆ R₀)) m'` — guaranteeing `array64 a xs` and `R₀` are completely untouched.

### 1.2 What FrameCalc does for you

Historically, C0 proofs in LeanQbe had to juggle:
- dozens of hand-written `@[c0_load]` / `@[c0_store]` lemmas per struct field and array stride,
- brittle `sep_ac` / `focus` / `unfocus` lemmas to pull one heap atom to the left of `⋆` before every load, store, or call,
- manual byte-slice reasoning whenever raw memory (`region` / `bytes`) was cast to or from a C struct.

**FrameCalc** replaces that machinery with four integrated pieces built on Lean 4's `SymM` / `GrindTacticM` engine:

| Component | What it automates |
|---|---|
| `c0_record_bytes!` / `c0_header_record_bytes!` | Generates a Lean `structure S`, canonical heap predicate `S.At`, exact byte bijection (`S.toBytes`/`S.fromBytes`), field setters `S.set_<path>`, `S.of_region{_frame}`, and `@[fc_bytes]` slice/update rewrite rules directly from your C0 struct definitions. |
| `sym => fsteps` / `fsteps_nogrp` | Symbolically steps C0 `wp` goals (pure ops, loads, stores, branches, joins) inside a **single persistent ambient Grind E-graph**, automatically slicing structs/arrays/bytes and folding stores back into clean record updates or `List.set`. |
| `framecalc` / `fframe` | Solves separation-logic entailments `P ⊢ Q` up to AC, pointer aliasing (`p = q`, `p = q + c`), array/byte slicing, struct-to-region coercions, and pure side conditions (via `FastProp` + ambient Grind E-graph + CutSat/ring). |
| `kframe` | Same framing engine for Kraken low-level Arm64/Amd64 `kstep` proofs. |

> **Key performance insight:** Inside a `sym =>` block, `fsteps`, `fsteps_nogrp`, `fframe`, and `framecalc` **reuse one ambient E-graph and hash-consing table** across every step of a function. Avoid dropping out of `sym =>` and re-entering on every instruction; stay inside `sym =>` across straight-line code and use `ftactic =>` only for branch/call/loop combinators.

---

## 2. Canonical Heap Vocabulary & `c0_record_bytes!`

### 2.1 The five standard heap atoms

Every FrameCalc-friendly specification should express spatial ownership using these five primitives (and compositions via `⋆`):

| Atom | Meaning | Typical use |
|---|---|---|
| `Eq (s.At a)` | Struct `s : S` serialized at address `a` (`abbrev S.At s a := (S.toBytes s).At a`) | Any C0 `struct` (`BstNode`, `BVHdr`, `KissatDimacs`, `FullHdr`, `KissatExportOut`). |
| `cell (t := τ) a v` / `cell64 a v` | Single typed scalar (`u8`, `u32`, `u64`, …) at `a` | Standalone scalar pointers (`u64 *out`, allocator head `*(u64 *)heap`). |
| `array (t := τ) a xs` / `array64 a xs` | Contiguous typed array of `xs : List (Val τ)` at `a` | Dynamic/fixed arrays (`aigWords`, `htSlots`, `litsPool`, `M6HdrExt` word array). |
| `bytes a bs` | Raw byte buffer `bs : List UInt8` at `a` | DIMACS input buffers, formatted text output buffers, unparsed byte slices. |
| `region a n` | Uninitialized / existentially owned `n` bytes at `a` | Newly allocated slabs (`Malloc`), scratch slack space, memory about to be `Free`d. |

**Why `Eq (s.At a)` is the canonical struct spelling:**
`c0_record_bytes!` emits:
```lean
abbrev S.At (s : S) (a : BitVec 64) : Mem 64 := (S.toBytes s).At a
```
Because `S.At` is `@[reducible]`, `Eq (s.At a)` is definitionally equal to `Eq ((S.toBytes s).At a)` and `bytes a (S.toBytes s)` at `.reducible` transparency. FrameCalc's Pass 0 recognizes it immediately with **zero extra normalization rules**, and it composes identically with `fsteps`, `framecalc`, `fframe`, `kframe`, and nested sub-structs (`Eq (s.d.At h)`).

*(Note: older tests and examples write `bytes a (S.toBytes s)`; both are definitionally equivalent, and `Eq (s.At a)` is the concise canonical spelling for all new and ported specs.)*

### 2.2 Generating record bindings with `c0_record_bytes!`

Three elaborator commands exist in `LeanQbe.T.Frontend.C0.RecordBytesElab`:

1. **`c0_header_record_bytes! [S1, S2] "my_header.h"`** *(Standard for multi-file projects)* — reads structs registered by a prior `c0_header! "my_header.h"` in `Src/Header.lean`. Omit `[S1, S2]` to emit all structs in the header.
2. **`c0_record_bytes! [S1, S2] "<C0 source>"`** — parses struct definitions inline without emitting C0 `Func` bodies.
3. **`c0_decl_and_record_bytes! modPfx [S1, S2] "<C0 source>"`** — emits both C0 function declarations (`c0_decl!`) and record byte bindings in one shot (ideal for self-contained tests).

For each struct `S`, the command generates:
- `structure S` with exact C0 field types (`BitVec 8/16/32/64` and nested `SubStruct` types) and explicit `_pad<k> : BitVec _ := 0` slots for any alignment or trailing padding (collision-checked against user fields).
- `@[expose] def S.sizeof : Nat` (exact C `sizeof(S)`).
- `abbrev S.At (s : S) (a : BitVec 64) : Mem 64 := (S.toBytes s).At a`.
- `S.toBytes : S → List UInt8` and `S.fromBytes : List UInt8 → S` forming a total bijection on `bs.length = S.sizeof`:
  - `[grind hom] S.toBytes_length : (S.toBytes s).length = S.sizeof`
  - `S.fromBytes_toBytes`, `S.toBytes_fromBytes`, `S.toBytes_inj`.
- **2-argument setters** `@[expose] def S.set_<path> (s : S) (v : FieldTy) : S` (definitionally equal to `{ s with ... }` by `rfl`).
- **`@[fc_bytes]` rules** for every leaf field and every embedded sub-struct (`S.slice_<path>`, `S.set_<path>_toBytes`), automatically fired by `fsteps` / `framecalc` via `Sym.Simp`.
- **Region constructors** `S.of_region` and `S.of_region_frame` converting `(region a S.sizeof ⋆ R) m` into `∃ s : S, (Eq (s.At a) ⋆ R) m`.

### 2.3 Struct sizing: small (`≤ 8` slots) vs. large (`> 8` slots)

Lean 4 elaborates native record updates `{ s with f := v }` into a full constructor call `S.mk s.f1 ... v ... s.fN`. On a 144-field struct (`FullHdr`), `K` chained updates explode into an `O(N·K²)` term.

FrameCalc handles this automatically based on the struct's slot count:
- **Small structs (`≤ 8` total slots, e.g., `BstNode`, `KissatDimacs`, `KissatExportOut`):** `@[fc_bytes]` rewrites stores directly to native Lean `{ s with f := v }`.
- **Large structs (`> 8` total slots, e.g., 22-field `BVHdr`, 144-field `FullHdr`):** `@[fc_bytes]` rewrites stores to compact 2-argument `S.set_<path> s v`, keeping `K` sequential stores strictly `O(K)`.

**What this means for spec authors:**
- You can still write `{ s with f := v }` in your **specifications** if you prefer readability (as `RecordKissatScaleTest` does on 144-field `FullHdr`!), because FrameCalc's `proveStructEq?` and `reduceRecordProjChain?` automatically bridge `S.set_<path> s v` and `{ s with ... }`.
- For very large structs with many updates in a single spec, `S.set_<path>` is even cheaper to typecheck.
- **Best C0 design advice:** When designing new C0 state headers, decompose huge flat structs into cohesive nested sub-structs (`≤ 8` fields each) embedded inside a top-level header.

### 2.4 Structural nested records (`FullHdr.d : KissatDimacs`)

Named embedded non-union structs become genuine Lean fields (`FullHdr.d : KissatDimacs`); only anonymous inline `struct { ... }` declarations are flattened. This unlocks **both** styles of access simultaneously:
1. **Direct leaf access** (`h->d.mv = ...`): `fsteps` hits `FullHdr.slice_d_mv` / `FullHdr.set_d_mv_toBytes` in `O(1)` without unpacking `d`.
2. **Whole-substruct callee framing** (`dimacs_bump(&h->d, dv)`): `FullHdr.slice_d` carves `Eq (s.d.At h)` out of `Eq (s.At h)` to satisfy a callee expecting `KissatDimacs *`, and `FullHdr.set_d_toBytes` repacks `d'` back into `Eq ({ s with d := d' }.At h)`.

### 2.5 Padded structs & allocator lifecycles

Because alignment gaps and trailing padding are explicitly modeled as `_pad<k>` fields, `S.toBytes` is **exact and bijective** (no existential padding bytes to chase through every step!):
- **After `Malloc`:** Call `S.of_region_frame` to turn `(region p S.sizeof ⋆ R) m` into `∃ nd : S, (Eq (nd.At p) ⋆ R) m`. Then step the C0 initialization stores (`p->left = l; p->key = k; p->right = r;`) normally — `_pad0` stays untouched as `nd._pad0`.
- **Before `Free`:** Frame `Eq (nd.At p) ⊢ region p S.sizeof` directly via `framecalc` (`bytes_to_region` + `[grind hom] S.toBytes_length`).

### 2.6 Typed arrays, raw `bytes`, and 1-byte decoding

- **Coexistence:** `Eq (s.At a)`, `array (t := i32) p xs`, `array64 q ys`, and `bytes buf bs` coexist freely in one `⋆`-chain.
- **No accidental degradation:** `array*_to_bytes` is opt-in (pass `framecalc [array64_to_bytes]` only when intentionally reinterpreting a typed array as raw bytes).
- **E-graph pointer aliasing:** If `p = q` or `p = q + c` (or `p = q + off`) is in context, FrameCalc automatically matches `array`/`bytes` accesses through `p` against heap atoms rooted at `q` — no manual `rw [hp]` boilerplate.
- **`List.set` equations:** Array stores introduce `pk✝ = xs.set i v`, which enters Grind's E-graph automatically so subsequent reads/postconditions discharge without manual `rw`.
- **1-byte raw `bytes` decoding:** Always put `open scoped LeanQbe.T.FC` in proof files. It enables `[scoped grind hom]` rules so loading a `u8`/`char` from `bytes buf bs` decodes automatically to `(bs.getD i 0).toBitVec` inside `framecalc` (and `bs[i].toBitVec` in user `grind`).

### 2.7 Fixed arrays (`C0Arr`), unions, bitfields, `f64`, and `c0_switch_dispatch`

- **Fixed-size struct arrays (`T arr[N]`, multidimensional `T mat[M][N]`, arrays of structs):** Represented as `C0Arr Elem N` (`LeanQbe.T.FC.C0Arr`, carrying `toList : List Elem` and `[scoped grind hom] toList_length : xs.toList.length = N`). Arrays with `N ≤ 16` automatically emit per-index `@[fc_bytes]` rules (`S.slice_<arr>_<i>`, `S.set_<arr>_<i>_toBytes`) so constant-index reads/writes (`p->xs[2]`) step in `O(1)` inside `sym => fsteps`. Dynamic `i < N` accesses and pointer-decay calls bridge cleanly between `bytes` and `array`/`array64` via `bytes_c0Arr_i{8,16,32,64}_eq_array*`. Trailing flexible array markers (`T arr[]`) contribute `0` bytes to `S.sizeof`.
- **Unions (top-level `union U` and inline `union { ... } u`):** Modeled as bijective byte-overlay slots with typed member accessors `U.<m>` / `U.set_<m>`, `[simp, grind =] U.<m>_set_<m>` read-over-write laws, and canonical sub-width `@[fc_bytes]` slice/replace rules so both full-width and narrower union arm accesses (`p->u.lo32 = v`) step automatically in `sym => fsteps`.
- **Packed bitfields:** Grouped per SysV LP64 storage unit into `_bf_<off>` slots (preserving exact `S.toBytes`/`S.fromBytes` bijection) with typed `BitVec width` projections `S.<f>` / `S.set_<f>` (`c0BfGet` / `c0BfSet`), automatic `[simp, grind =]` read-over-write & disjoint-field laws (`c0BfGet_c0BfSet_same_decide`, `c0BfGet_c0BfSet_of_disjoint`), and C0 shift/mask lowering bridges (`c0Bf_extract_zero`, `c0Bf_extract_shr`).
- **`f64` (`double`) fields:** Modeled as `BitVec 64` (matching `Val f64`) and stepped natively by `C0Stepper` (`fstep` / `fsteps`) on `.float` loads and stores.
- **OPT-12 `.ult`-bisected `switch` proofs (`c0_switch_dispatch`):** Import `LeanQbe.T.Logic.C0Switch` and invoke `c0_switch_dispatch` (works in both `by` and `sym =>` modes after `fsteps_nogrp`) to discharge dense, shifted-`.sub`, sparse `.ult`+`.eq`, and linear `.eq` switch trees in `O(K)` kernel steps without cloning Grind E-graphs, leaving one clean per-arm `wp` subgoal with case hypothesis `hsw`.

### 2.8 Single-instance vs. re-entrant global state rules

C0 enforces **explicit state-pointer passing** with **zero mutable globals**:
- Top-level mutable or scalar global variables (`static u32 counter = 0;`, `u64 g_ctx;`, `extern u64 g;`) and function-local `static` / block-scoped `extern` variables (`static u32 seen = 0;`) are **rejected at parse time** (`Parser.lean`).
- **Mutable subsystem/application state** must live in caller-passed heap structs (`Ctx *ctx`, owned as `Eq (ctx.At ctx_ptr)` in separation logic). Passing distinct disjoint `Eq (c₁.At p₁) ⋆ Eq (c₂.At p₂)` footprints gives **multi-instance re-entrancy** automatically via the frame rule; single-instance callers simply own one `Eq (ctx.At p)`.
- **Read-only compile-time constants and `.rodata` tables** use `enum` / `#define` (`c0_export_consts!`), inline `static const T tbl[N] = {...};` (`total_bits ≤ 64` or `N ≤ 16`, lowered without global memory), or `c0_rodata_blob! Name <hex|ByteArray>` passed via an explicit `const T *` base pointer (`bytes p bs` + `Name.TableWf bs`).

---

## 3. Target Specification Design (Final State)

Every ported or greenfield C0 function specification should follow five concrete principles.

### Principle 1: Smallest-Possible Spatial Footprint + Opaque Frame `R`

A function's `Spec` should mention **only** the structs, arrays, and buffers that the function (and its callees) actually read or write, combined with a universally quantified frame `R : Mem 64 → Prop`.

**Good (Bitblast `bvAigBinSpecR` — touches header + 2 arrays, frames everything else):**
```lean
@[expose] def bvAigBinSpecR (op : Bool → Bool → Bool) (maxNewGates : Nat) :
    Spec [i64, i32, i32] [i32] :=
  fun (h, lhs, rhs, ()) m Q _X =>
    ∃ (hdr : BVHdr) (g : Aig) (aigWords : List (BitVec 64))
      (htSlots : List (BitVec 32)) (R : Mem 64 → Prop),
      -- Pure precondition & invariants
      AigInvR hdr g aigWords htSlots ∧
      (hdr.oom = 0#32 →
        (lhs >>> 1).toNat < hdr.aig_len.toNat ∧ (rhs >>> 1).toNat < hdr.aig_len.toNat) ∧
      -- Minimal flat spatial footprint + frame R
      (Eq (hdr.At h) ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) m ∧
      -- Continuation postcondition
      ∀ (ret : BitVec 32) (hdr' : BVHdr) (g' : Aig)
        (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
        AigFrameR hdr hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + maxNewGates →
        AigInvR hdr' g' aigWords' htSlots' →
        -- ... functional postconditions ...
        (Eq (hdr'.At h) ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
        Q (ret, ()) m'
```

Notice what `bvAigBinSpecR` does **not** mention: `lits_ptr`, `atom_base_ptr`, `slice_off_ptr`, `marks_ptr`, `progBytes`, or `dimacs_start`. When `bv_blast_bin_bitwise` calls `bv_mk_and`, `array (t := i32) hdr.lits_ptr litsPool` sits silently inside `R` and never moves!

**Compare with a Kissat DIMACS scanner (`kissatReadNatSpec` using `KissatDimacs`):**
```lean
@[expose] def kissatReadNatSpec : Spec [i64, i64] [.bool] :=
  fun (cend, d_ptr, ()) m Q _X =>
    ∃ (d : KissatDimacs) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8)
      (i0 : Nat) (R : Mem 64 → Prop),
      d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      i0 ≤ cnfBytes.length ∧
      (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
      match parseNat (cnfBytes.drop i0) with
      | none => Q (false, ()) m
      | some (v, rest) =>
        ∀ j m', v < dimacsBound → i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
          (bytes cnf_ptr cnfBytes ⋆
            Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j,
                         val := BitVec.ofNat 64 v }.At d_ptr) ⋆ R) m' →
          Q (true, ()) m'
```

### Principle 2: Keep Spatial Predicates Flat; Put Math & Coupling in `Prop`

Separate **what memory is owned** from **what logical invariants hold over the data**:
- **Spatial layer (`Mem 64 → Prop`):** A flat `⋆`-chain of concrete atoms (`Eq (hdr.At h) ⋆ array64 hdr.aig_ptr aigW ⋆ array (t := i32) hdr.ht_ptr htS ⋆ R`).
- **Pure layer (`Prop`):** Named `structure` invariants (`AigInvR hdr g aigW htS`, `SliceAigWf`, `SortedRange`).

**Why?** FrameCalc's AC matcher and `fsteps` operate directly on flat `⋆`-chains in `O(atoms)`. Wrapping 3–5 atoms inside an opaque spatial definition like `bvBlastMem` or `opMem` forces you to write `opMem_to_aig` / `opMem_of_lits` / `drv_blast_focus_hdr_so` glue lemmas to unpack before every step and repack after.

**When *is* a spatial helper definition appropriate?**
- **Recursive heap structures** (`freeList l`, `Tree t p`) where unfolding one node is genuine inductive reasoning.
- **Self-contained abstract resources** never partially accessed by callers (e.g., `allocator heap` — callers only pass `heap` to `Malloc`/`Free`, never indexing inside the free list).
- **Large opaque sub-heaps passed wholesale to a callee** where the caller never touches the internals. Even then, keep it at the granularity of the **callee's exact footprint** so there is no partial unpacking.

### Principle 3: Choose the Right Frame Relation for Record Updates

When a function modifies a struct `hdr : S`:
- **For leaf / small-update functions (1–4 known field writes):** Write the exact updated struct directly in the postcondition (`{ hdr with lits_len := hdr.lits_len + count }`, or `FullHdr.set_wlen hdr wlen'` for large structs). Example: `bvLitsAllocSpecR`, `dimacsBumpSpec`, `kissatReadNatSpec`.
- **For complex multi-call functions (e.g., `bv_mk_and`, `bv_blast_bin_bitwise`):** Quantify over `hdr' : S` and attach a **frame relation `structure`** stating which fields are preserved (`AigFrameR hdr hdr'`, `BlastFrameR hdr hdr'`), with tiny `.refl`, `.trans`, `.toBlast`, and `.set_<field>` lemmas:
  ```lean
  structure AigFrameR (h1 h2 : BVHdr) : Prop where
    work_base : h2.work_base = h1.work_base
    -- ... all fields untouched by AIG ops (everything except aig_len, oom) ...
    lits_ptr  : h2.lits_ptr  = h1.lits_ptr
  ```
  Notice how clean this is with `c0_record_bytes!`: `AigFrameR` lets the caller know `hdr'.aig_ptr = hdr.aig_ptr`, `hdr'.lits_ptr = hdr.lits_ptr`, etc., so Grind's E-graph automatically aligns all pointer expressions across chained helper calls!

### Principle 4: Per-Callee `Γ.Has` Hypotheses (Never `Γ.Sat specs`)

A function's WP theorem must state **only the individual callees it actually invokes**, using `Γ.Has`:

```lean
-- GOOD: per-callee Γ.Has (imports ONLY Spec files of actual callees)
theorem bv_full_adder_carry_wp (Γ : Env)
    (hMkAnd  : Γ.Has "bv_mk_and"  bvMkAndSpecR)
    (hAigOr  : Γ.Has "bv_aig_or"  bvAigOrSpecR)
    (hAigXor : Γ.Has "bv_aig_xor" bvAigXorSpecR) :
    ∀ xs m Q X, bvFullAdderCarrySpecR xs m Q X →
      Func.wp Γ bv_full_adder_carry_body xs m Q X := by
  ...
```

**Never** write `(hΓ : Γ.Sat Watch.Spec.specs)` on an individual WP theorem. Passing the whole subsystem spec table forces every caller proof to depend on every sibling function's spec in the callee's file. Only the file-level assembly (`Proofs/<File>.lean` / `Cert.lean`) projects `hΓ : Γ.Sat specs` into individual `Γ.Has` arguments via `hΓ.has mem_<fn> <fn>_xfree`.

### Principle 5: Zero `Src.*` Imports in `Spec` Modules

A function's specification must depend **only** on data types, pure math (`Ref` / `Theory`), and heap predicates — **never** on `Src.<File>` (the C0 AST).
- Currently in Kissat, `30 / 42` `Proof/*/Spec.lean` files `public import Kissat.Src.<File>` solely to prove `specs_sigs : specs.map ... = Src.<File>.fns.map ...` (`by rfl`).
- Move `specs_sigs` and `SegCert` into `Proofs/<File>.lean` (the proof assembly hub, which already imports `Src.<File>`). Then editing a C0 function body never invalidates any `Spec` file or any caller's WP proof!

---

## 4. Target Module & File Architecture (Build Parallelism)

### 4.1 Why current coarse subsystem files hurt build parallelism

Measuring the current `924`-file Kissat tree revealed four concrete coupling leaks:
1. **`Src.*` AST leakage:** `30 / 42` `Proof/*/Spec.lean` files publicly import `Src.*`.
2. **Coarse subsystem `Spec.lean` fan-in:** Editing one contract in `Backtrack.Spec` (**53** direct importers), `Watch.Spec` (**44**), `Float64.Spec` (**40**), `PropSearch.Spec` (**38**), or `Arena.Spec` (**37**) cascades across dozens of unrelated proof files.
3. **Central multi-subsystem funnels:** `Proof/Spec/Contracts.lean` (**68** importers), `Contracts1` (**76**), `Contracts3` (**42**), `Header` (**54**), `Arena1` (**125**), and `Tactics` (**291**) force unrelated subsystems to serialize and rebuild together.
4. **`Γ.Sat <Subsys>.Spec.specs` coupling:** Every caller pulls in the entire callee subsystem spec list instead of just the 1–3 functions it calls.

### 4.2 Recommended directory layout

Mirror upstream C files cleanly, separating **pure math**, **shared record headers**, **per-function specs**, **per-function proofs**, and **one-way top-level hubs**:

```text
<Project>/
├── Src/
│   ├── Header.lean                      -- c0_header! (strictly data-pure: 0 Proof/Logic imports)
│   └── <UpstreamFile>.lean              -- c0_decl! C0 ASTs (data-pure)
├── Ref/                                 -- Pure math/SAT/BV semantics (0 LeanQbe.T / Kraken imports)
│   └── ...                              -- (or Spec/<UpstreamFile>/Theory.lean for file-local pure math)
├── Spec/
│   ├── HdrRecord.lean                   -- ONE shared `public section` c0_header_record_bytes! module
│   ├── <UpstreamFile>/
│   │   ├── Base.lean                    -- Shared heap/state invariants & helpers for this file (NO Src.*)
│   │   ├── <fn_a>.lean                  -- Spec + XFree + any fn_a-only return struct (NO Src.*, NO hubs)
│   │   └── <fn_b>.lean
│   ├── <UpstreamFile>.lean              -- HUB: re-exports Spec/<File>/*, defines `specs` list + `mem_*`/`has_*`
│   └── <Subsystem>.lean                 -- HUB: rolls up multi-file subsystem spec lists
└── Proofs/
    ├── <UpstreamFile>/
    │   ├── Basic.lean                   -- Pure & data-structure lemmas about Spec/<File>/Base (NO Src.*)
    │   ├── <fn_a>.lean                  -- Leaf WP proof: imports Src.<File>, Spec/<File>/<fn_a>, and ONLY callee Spec/<F>/<g>
    │   └── <fn_b>.lean                  -- Compiles IN PARALLEL with <fn_a>.lean even if fn_a calls fn_b!
    ├── <UpstreamFile>.lean              -- HUB (Cert): imports Src.<File>, Spec.<File>, private Proofs/<File>/*; proves `specs_sigs` + `SegCert`
    ├── <Subsystem>.lean                 -- HUB: combines file `SegCert`s
    └── Full.lean                        -- Top-level linked program certificate
```

### 4.3 The resulting dependency DAG

```text
Ref / Theory  ──►  Spec/HdrRecord  ──►  Spec/<File>/Base  ──►  Spec/<File>/<fn>  ──►  Spec/<File> (hub)  ──►  Spec/<Subsys> (hub)
                                               │                       │                                               │
                                               ▼                       ▼ (direct callees via Γ.Has)                    │
                                      Proofs/<File>/Basic ──► Proofs/<File>/<fn>  ◄── Src/<File>                       │
                                                                       │                                               ▼
                                                                       └──► Proofs/<File> (Cert + sigs) ──► Proofs/<Subsys> ──► Full
```

Look at what happens to parallelism:
- **Every `Proofs/<File>/<fn>.lean` is a leaf.** Even if `fn_a` calls `fn_b` in the same C file, `Proofs/<File>/fn_a.lean` imports `Spec/<File>/fn_b.lean` — **never** `Proofs/<File>/fn_b.lean` — so all 400+ WP proofs compile completely in parallel!
- **`Proofs/<File>/Basic.lean`** has no `Src.*` import, so data-structure lemmas compile in parallel with `Src/<File>.lean` and leaf specs.
- **`Ref/` (pure theory)** stays decoupled from `LeanQbe.T`/`Kraken`, so pure math compiles first and can be reused by non-WP consumers (`Dimacs`, `ExportCnf`, certifiers) without dragging in heap machinery.
- **Editing a C0 function body** in `Src/<File>.lean` rebuilds *only* `Proofs/<File>/<fn>.lean` (plus the thin `Proofs/<File>.lean` hub) — zero spec files and zero caller proofs!
- **Editing one function's spec** in `Spec/<File>/<fn>.lean` rebuilds *only* its own proof, its **direct** callers' proofs, and the thin hubs.

### 4.4 Four mandatory architecture rules (enforce in `scripts/check_firewall.py`)

1. **One-way hubs:** No leaf file (`Spec/<File>/Base`, `Spec/<File>/<fn>`, `Proofs/<File>/Basic`, `Proofs/<File>/<fn>`) may **ever** import a hub (`Spec/<File>.lean`, `Spec/<Subsys>.lean`, or any `Proofs/*` hub). One accidental hub import collapses the entire parallelism win.
2. **No `Src.*` under `Spec/**`:** Keep `specs_sigs` in `Proofs/<File>.lean`, not in `Spec/<File>.lean`.
3. **One shared `Spec/HdrRecord.lean` with private elaborator import:**
   ```lean
   module
   public import MyProj.Src.Header
   public import LeanQbe.T.Logic.Mem
   import LeanQbe.T.Frontend.C0.RecordBytesElab  -- PRIVATE import!

   public section
   namespace MyProj.Spec
   c0_header_record_bytes! [SubRec, MainHdr] "my_header.h"
   end MyProj.Spec
   end
   ```
   All generated types, `S.sizeof`, `S.At`, `S.toBytes`, `S.fromBytes`, `S.set_*`, `[grind hom]`, and global `@[fc_bytes]` rules export cleanly without leaking elaborator/tactic imports into `Src/`. **Never** import `HdrRecord.lean` into a legacy giant hub like `Kissat/Proof/Spec/Arena.lean` (which would bloat `.olean`s across 300 unrelated files).
4. **Granularity rule for tiny `static` helpers:** Lean 4 has a ~250–400 ms per-module import/startup floor. For tiny 10–20 line file-private (`static`) helpers called by only a single function in the same C file, it is fine to colocate them with their sole caller (or in `<File>/Private.lean`) rather than creating an empty wrapper file — unless you explicitly prefer strict 1:1 `File/Fn` naming for automated tooling.

---

## 5. Writing Proofs with FrameCalc: Worked Examples

### 5.1 Standard proof-file header

Every FrameCalc proof file should start with these imports and scopes:

```lean
module

public import MyProj.Spec.MyFile.my_fn
import MyProj.Src.MyFile
import MyProj.Spec.OtherFile.callee_fn         -- ONLY direct callees!
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0        -- C0 cell/array slicing & bridges
import LeanQbe.T.Logic.FrameCalc.C0Stepper     -- fstep, fsteps, fsteps_nogrp, fcall, ftactic =>
import LeanQbe.T.Logic.FrameCalcExt            -- optional: c0_subexpr, fwhile, fjoin, flist

set_option autoImplicit false
-- Enable during development & tests to kernel-check every proof term immediately:
-- set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC                       -- REQUIRED: activates [scoped grind hom] rules!
```

> **Don't forget `open scoped LeanQbe.T.FC`!** Without it, `[scoped grind hom]` lemmas for address arithmetic, `List.length` of slices/updates, and 1-byte raw `bytes` decoding will not fire.

---

### 5.2 Example 1: Straight-line record loads, stores, and algebraic postconditions

On a 144-field `FullHdr` (1,152 bytes, containing nested `KissatDimacs d` at offset 0), suppose C0 executes:

```c
u64 kissat_upd_4(u64 h_addr, u64 v) {
  FullHdr *h = (FullHdr *)h_addr;
  h->d.mv = h->d.mv + v;
  h->d.val = h->d.val + 1ULL;
  h->arena_len = h->arena_len + 2ULL;
  h->wlen = h->wlen + 3ULL;
  return h->d.mv + h->wlen + h->d.nc + h->fuel;
}
```

The entire WP proof — even with a **commuted** algebraic postcondition (`v + s.d.mv` instead of `s.d.mv + v`) and a nested struct update — is **3 lines**:

```lean
theorem kissat_upd_4_alg_safe (Γ : Env) (X : XPost) (h v : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At h) ⋆ R) m) :
    Func.wp Γ kissat_upd_4_body (h, v, ()) m
      (fun res m' =>
        res.1 = (v + s.d.mv) + (s.wlen + 3#64) + s.d.nc + s.fuel ∧
        (Eq ({ s with
          d := { s.d with mv := v + s.d.mv, val := s.d.val + 1#64 },
          arena_len := s.arena_len + 2#64,
          wlen := s.wlen + 3#64 }.At h) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc
```

What happened automatically:
1. `fsteps` loaded `h->d.mv`, `h->d.val`, `h->arena_len`, `h->wlen` via `FullHdr.slice_*` and folded each store via `FullHdr.set_*_toBytes` into compact 2-arg `FullHdr.set_*` calls (no 144-arg constructor blowup!).
2. Subsequent loads (`h->d.mv`, `h->wlen`, `h->d.nc`, `h->fuel`) read straight through the updated `FullHdr` via `reduceRecordProjChain?`.
3. `framecalc` proved the commuted `BitVec 64` return equality and matched the chain of `FullHdr.set_*` updates against the spec's `{ s with ... }` via `proveStructEq?` + Grind's CommRing!

---

### 5.3 Example 2: Padded struct lifecycle (`Malloc → of_region_frame → init → Free`)

Consider a padded 24-byte BST node (8B `left`, 4B `key`, 4B implicit padding `_pad0`, 8B `right`):

```c
typedef struct { u64 left; u32 key; u64 right; } BstNode;

u64 bst_alloc_init_and_free(u64 heap, u64 l, u32 k, u64 r) {
  u64 p = Malloc(heap, sizeof(BstNode));
  if (p) {
    ((BstNode *)p)->left = l;
    ((BstNode *)p)->key = k;
    ((BstNode *)p)->right = r;
    Free(heap, p);
    return 1ULL;
  } else {
    return 0ULL;
  }
}
```

Here is the idiomatic lifecycle pattern:
1. Call `Malloc` via `c0_hcall hMalloc`; in the non-null branch you receive `(allocator heap ⋆ region p 24 ⋆ R) m1`.
2. Materialize an arbitrary `BstNode` from the raw region with `BstNode.of_region_frame`:
   ```lean
   obtain ⟨nd0, hnd0⟩ := BstNode.of_region_frame (by framecalc : (region p BstNode.sizeof ⋆ (allocator heap ⋆ R)) m1)
   -- hnd0 : (Eq (nd0.At p) ⋆ (allocator heap ⋆ R)) m1
   ```
3. Run `sym => fsteps` to step the three field stores (`left`, `key`, `right`). Because `BstNode` has 4 slots (`≤ 8`), `fsteps` rewrites the heap directly to `Eq ({ nd0 with left := l, key := k, right := r }.At p)`.
4. Call `Free` via `c0_hcall hFree`: `Free` expects `allocator heap ⋆ region p 24 ⋆ R`. Discharge its precondition in one line with `by framecalc` (which automatically applies `bytes_to_region` + `[grind hom] BstNode.toBytes_length` to convert `Eq (nd'.At p)` back to `region p 24`)!

---

### 5.4 Example 3: Calling helpers (`c0_hcall`) and whole-substruct framing (`&h->d`)

#### Pattern A — Direct callee call with `c0_hcall` (Bitblast `bv_full_adder_carry_wp`)

Inside `sym =>`, `fsteps` stops right at a function call (`Expr.call`). Drop into `ftactic =>`, apply `c0_hcall hCallee`, instantiate the callee's existentials, discharge its spatial precondition with `by framecalc`, introduce the continuation variables, and resume `sym => fsteps`:

```lean
theorem bv_full_adder_carry_wp (Γ : Env)
    (hMkAnd  : Γ.Has "bv_mk_and"  bvMkAndSpecR)
    (hAigOr  : Γ.Has "bv_aig_or"  bvAigOrSpecR)
    (hAigXor : Γ.Has "bv_aig_xor" bvAigXorSpecR) :
    ∀ xs m Q X, bvFullAdderCarrySpecR xs m Q X →
      Func.wp Γ bv_full_adder_carry_body xs m Q X := by
  rintro ⟨h, a, b, cin, ()⟩ m Q X ⟨hdr, g, aigW, htS, R, hinv0, hbnd, hm, hQ⟩
  sym =>
    fsteps
    · -- Early OOM branch (`hdr.oom ≠ 0#32`)
      ftactic =>
        exact hQ 0#32 hdr g aigW htS m (AigFrameR.refl hdr) (aig_le_refl g) ... hm
    · -- Main branch (`hdr.oom = 0#32`): call `bv_aig_xor`
      ftactic =>
        have h0 : hdr.oom = 0#32 := ‹hdr.oom = 0#32›
        obtain ⟨ha0, hb0, hc0⟩ := hbnd h0
        c0_hcall hAigXor
        refine ⟨hdr, g, aigW, htS, R, hinv0, fun _ => ⟨ha0, hb0⟩, by framecalc, ?_⟩
        intro p1 hdr1 g1 aig1 ht1 m1 hfr1 hgg1 hsz1 hinv1 _ hok1 hpost1 hm1
        dsimp only [Arg.val]
        -- Continue stepping in a fresh `sym =>` block...
        sym =>
          fsteps
          ...
```

#### Pattern B — Whole-substruct callee framing (`dimacs_bump(&h->d, dv)`)

When a caller owns `Eq (s.At h)` (`FullHdr`, 1152B) and calls a callee expecting `Eq (d.At h)` (`KissatDimacs`, 32B at offset 0):
1. Instantiate the callee's frame with the tail of `FullHdr`: `bytes (h + 32#64) (List.drop 32 (FullHdr.toBytes s)) ⋆ R`.
2. `framecalc` discharges the callee's precondition automatically using `FullHdr.slice_d`.
3. In the continuation, repack the returned `Eq (d'.At h)` + tail back into `Eq ({ s with d := d' }.At h)` via `bytes_prefix_replace` + `FullHdr.set_d_toBytes`:
   ```lean
   have hpref := bytes_prefix_replace h (FullHdr.toBytes s)
     (KissatDimacs.toBytes d') 32
     (by rw [FullHdr.toBytes_length]; decide)
     (KissatDimacs.toBytes_length _)
     (by rw [FullHdr.toBytes_length]; decide)
   rw [FullHdr.set_d_toBytes] at hpref
   ```
   Then resume `fsteps; framecalc` — the caller immediately sees `h->d.mv` updated to `d'.mv` and `h->fuel` still equal to `s.fuel`!

---

### 5.5 Example 4: Structured control flow (`fsteps_nogrp`, `wp_join_group`, `wp_while_record`)

C0 compiles `if (...) { ... } else { ... }; rest` into `Expr.group` (a join point) and `while` loops into `Expr.loop`.

- **`fsteps`** automatically splits `Expr.group` by duplicating the continuation across both branches — great for tiny branches, **bad** for multi-branch chains or loops (exponential blowup!).
- **`fsteps_nogrp`** stops right before `Expr.group` so you can introduce a shared join invariant with `wp_join_group` (or a loop invariant with `wp_while_record`):

```lean
sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_join_group JoinInv ?_ ?_
      · -- Shared post-join continuation (proved ONCE)
        rintro J ⟨ret, ()⟩ ml hJ
        sym =>
          fsteps
          fframe
      · -- Branching body establishing `JoinInv` on every exit path
        intro J hJ
        sym =>
          fsteps
          · ftactic => exact hJ ...   -- then-branch
          · ftactic => exact hJ ...   -- else-branch
```

For loops, define a small `private structure LoopInv` holding the loop variables, heap state, and pure bounds, apply `wp_while_record` inside `ftactic =>`, and step the condition + body inside `sym => fsteps_nogrp`.

---

### 5.6 Example 5: Arrays, pointer aliasing, and raw `bytes` scanning

FrameCalc automatically handles:
- **Pointer aliasing:** `let p := hdr.lits_ptr + off; ... *(u32 *)p = v` matches `array (t := i32) hdr.lits_ptr litsPool` directly through the E-graph (`p = hdr.lits_ptr + off`), eliminating workarounds like `rw [hlp]` or `ops_ptr_sub_div4`.
- **`List.set` updates:** Storing to `litsPool[i]` produces `pk✝ = litsPool.set i v`, which enters Grind's E-graph automatically.
- **1-byte raw `bytes` loads:** With `open scoped LeanQbe.T.FC`, reading `*(u8 *)(cnf_ptr + i)` from `bytes cnf_ptr cnfBytes` decodes automatically to `(cnfBytes.getD i.toNat 0).toBitVec`.

**What you should still prove upfront with `have` before `sym => fsteps`:**
1. **Non-linear bounds:** Grind's CutSat is linear. If an array index involves multiplication (`i * stride + k < n`), assert the bound with `have` before entering `sym =>`.
2. **`u32` addition no-wrap:** When C0 computes `u32 idx = base + j; a[idx]`, assert `have hnw : base.toNat + j.toNat < 2 ^ 32 := by omega` upfront so Grind knows `(base + j).toNat = base.toNat + j.toNat`.
3. **Scaled `BitVec 32 → 64` indexing (current limitation):** For `base + idx.setWidth 64 * 4` where `idx : BitVec 32`, a 3-line helper like:
   ```lean
   private theorem u32_add_mul4_div4 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
       (BitVec.setWidth 64 (a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by bv_omega
   ```
   keeps `array (t := i32)` offset calculations effortless until scaled `BitVec 32→64` indexing lands directly in `FrameCalc.Std.C0`.

---

## 6. Anti-Patterns & Common Pitfalls

### Anti-pattern 1: Unpacking monolithic multi-array predicates (`FullMem`) via plain `@[framecalc]` rules

In Kissat, `FullMem c s` packs 144 header words and **41 separate arrays** into one monolithic predicate, with sub-predicates like `FullScrDynArrs c s.scratch` projecting 4 fields out of a 30-field `FullScratch` structure.

**Why naive `@[framecalc]` unfolding fails here:**
- Unfolding `FullMem` dumps ~43 atoms into the spatial goal (heavy AC framing overhead).
- Even worse, **repacking fails**: when a sub-predicate projects `s.scratch.f1, ..., s.scratch.f4` from a 30-field `FullScratch`, `ruleFold` cannot anti-unify the updated `FullScratch` back from 4 fields.
- This is why converting Kissat's `Parse/WpFinish.lean` to unpack `FullMem` *grew* the proof by `+81` LOC.

**What to do instead:**
- Either **refactor the subsystem's spec** to a small-footprint spec (`Eq (r.At h) ⋆ array ... ⋆ R`, mentioning only the 2–5 arrays that function uses), **or**
- Leave `FullArenaTactics` files on `FullArenaTactics` (it already provides `O(1)` 1-step accessors for all 144 words + 41 arrays directly on `FullMem` without unpacking!). If you ever want FrameCalc on `FullMem` without changing its spec, it requires a dedicated custom `@[frameproc FullMem]` handler, not plain `@[framecalc]` equations.

### Anti-pattern 2: Forcing inline fixed-array structs into `c0_record_bytes!` when C casts them to `u64 *`

Kissat's `M6HdrExt` has 11 inline fixed arrays (288 `u64` words), yet C code **never** accesses it via `->field` syntax — it always does `u64 *e = (u64 *)((u64)h - 2304ULL); e[M6W_*]`. Keep such buffers as `array64 (c.hdr - 2304) ext`, not as a giant struct record.

### Anti-pattern 3: Importing `HdrRecord.lean` into a high-fan-in legacy hub

`c0_header_record_bytes! [FullHdr] "kissat_internal.h"` takes ~40M heartbeats once to elaborate all 144 fields' `@[fc_bytes]` lemmas. Putting it in a shared sibling leaf (`Kissat/Spec/HdrRecord.lean`) means it compiles **once** and is imported only by files that actually use `FullHdr`. Importing it into `Kissat/Proof/Spec/Arena.lean` (66+ direct importers, 300+ transitive) would unnecessarily inflate `.olean` load times across unrelated proofs.

### Anti-pattern 4: Using `rename_i` on hygienic `✝` binders

`fsteps` introduces hygienic names (`ld✝`, `pk✝`, `m'✝`). **Never** `rename_i` them — renaming breaks whenever an upstream step changes binder order. Instead:
- Let `fframe` / `framecalc` / `grind` use them automatically from the local context, or
- Reference them by type: `have h0 : hdr.oom = 0#32 := ‹hdr.oom = 0#32›`.

### Anti-pattern 5: Forgetting `framecalc using hm` or `[-region_open]`

- **Duplicate heap hypotheses:** If two hypotheses in context mention the same `m : Mem 64`, FrameCalc may pick the wrong one. Always disambiguate with `framecalc using hm` / `fframe using hm`.
- **Unwanted `region` opening:** By default, `region_open` can open `region a n` into `∃ bs, bytes a bs`. When you want to keep `region a n` intact (e.g., merging `Eq (s.At h) ⋆ region (h + 128) slack ⊢ region h avail`), pass `framecalc [-region_open]` if needed, and make sure the no-wrap bound `avail ≤ 2 ^ 64` is in context.

---

## 7. The Transition Path: Porting an Existing Codebase

You do **not** need a flag-day rewrite. Porting works best in **four staged phases**, starting with high-ROI modules and zero external signature churn.

### Step 0: Triage Your Modules (ROI Matrix)

Classify every file before touching it:

| Tier | Characteristics | Examples (Bitblast & Kissat) | Action |
|---|---|---|---|
| **Tier 1 (Port First — High ROI)** | Explicit `⋆`-separated heaps, raw `region` carving, small standalone structs, or struct initialization before a monolithic invariant exists. | Bitblast `Arena`, `Aig`, `Driver*`, `Tseitin*`; Kissat `Proof/Internal/Wp0-1` (retiring ~3,960 LOC of `hdrTail4`/`HdrView`/`HdrViewEquiv`), `Proof/Dimacs/*`, `ExportCnf*`. | **Port immediately** via Phases A → B → C. |
| **Tier 2 (Port Next — Medium ROI)** | Heavy array arithmetic + many helper calls, or `u32 ↔ u64` work-array re-aliasing. | Bitblast `OpsCore*`, `OpsShiftMul*`, `OpsDivCpop*`; Kissat `Factor/Wp0`, `Congruence/Mem`, legacy `Solver*`. | Port via Phase A/B (even cleaner once scaled `u32→u64` indexing & `fcall` land). |
| **Tier 3 (Keep Legacy / Do Not Force)** | Monolithic `FullMem` / `M6HdrExt` / dynamic slab `K6Mem` already served by `O(1)` bespoke `FullArenaTactics` / `K6MemATactics`; pure math; frozen legacy code. | Kissat's 272 `FullArenaTactics` files, `Kitten/*`, `Ref/*`, frozen `Plain*`. | **Do NOT convert** unless refactoring the subsystem's spec to small-footprint (or adding a dedicated `@[frameproc FullMem]`). |

---

### Phase A: Zero-Churn Hybrid Bridge (Port Proof Bodies First)

Goal: Switch proof bodies to `sym => fsteps; fframe` and delete manual `@[c0_load]`/`@[c0_store]`/focus boilerplate **without changing a single external spec or theorem signature**.

1. **Create one shared `Spec/HdrRecord.lean`** for the suite (see §4.4 rule 3). Verify it builds cleanly with `--wfail`.
2. **Add a 1-equation `@[framecalc]` bridge** from the legacy struct predicate to `Eq (s.toRec.At a)`:
   ```lean
   -- Example: Bitblast Arena.lean
   abbrev BVHdrState.toBVHdr (s : BVHdrState) : BVHdr :=
     { work_base := s.work_base, ..., dimacs_len := s.dimacs_len }

   @[framecalc] theorem bvHdrMem_eq_At (h : BitVec 64) (s : BVHdrState) :
       bvHdrMem h s = Eq (s.toBVHdr.At h) := by ...
   ```
   ```lean
   -- Example: Kissat Dimacs
   @[framecalc] theorem dimacsState_eq_At (d mv nc cur val : BitVec 64) :
       dimacsState d mv nc cur val = Eq ({ mv, nc, cur, val : KissatDimacs }.At d) := by ...
   ```
   *(Make `toRec` an `abbrev` so projections like `s.toBVHdr.aig_ptr` reduce definitionally to `s.aig_ptr`.)*
3. **Port one proof file at a time:**
   - Add `open scoped LeanQbe.T.FC` and the FrameCalc imports.
   - Replace `c0_hsteps` / manual `sep_ac` / `focus` / `unfocus` blocks with `sym => fsteps` / `fsteps_nogrp` + `fframe`.
   - Delete the file's local `@[c0_load]` / `@[c0_store]` wrappers and pointer-offset glue (`ops_ptr_sub_div4`, `list_drop_take_eq`, `Blocks.get_here`).
   - Run verification gates (§8.3) and confirm LOC, heartbeats, and wall-time improve.

---

### Phase B: Spec Refactoring (Native Records + Small Footprint + `Γ.Has`)

Once a subsystem's proofs are running on FrameCalc, clean up its specifications:

1. **Retire legacy mirror structs & bridges:** Replace `BVHdrState` / `bvHdrMem` with `BVHdr` / `Eq (hdr.At h)`; replace `dimacsState d mv nc cur val` with `Eq (d.At d_ptr)`; replace `HdrView` / `hdrTail4` in `Internal/Wp0-1` with `FullHdr.of_region_frame` + `FullHdr.set_*`.
2. **Flatten unnecessary spatial wrappers:** Replace multi-atom wrappers (`opMem`, `bvBlastMem`) with flat `⋆`-chains (`Eq (hdr.At h) ⋆ array64 hdr.aig_ptr aigW ⋆ ... ⋆ R`) and move pure properties into `Prop` structures (`AigInvR`, `AigFrameR`).
3. **Switch WP signatures from `Γ.Sat specs` to per-callee `Γ.Has`:**
   - Update each `foo_wp` to take `(hBar : Γ.Has "bar" barSpec)` per direct callee.
   - In `Cert.lean` (or `Proofs/<File>.lean`), keep the thin one-line adapter:
     ```lean
     · exact impl_of_noExit_wp (foo_wp Γ (has_bar hΓ) (has_baz hΓ))
     ```

---

### Phase C: Per-Function Module Split & CI Firewall Enforcement

Do this **one upstream C file at a time** (no big-bang migration):

1. Create `Spec/<UpstreamFile>/Base.lean` (file invariants/helpers, zero `Src.*` imports) and `Spec/<UpstreamFile>/<fn>.lean` for each non-trivial function (moving any specs currently buried in `Proof/Spec/Contracts*.lean` back to their owning file!).
2. Create `Spec/<UpstreamFile>.lean` (re-export hub + `specs` list + `mem_*` / `has_*`, **still zero `Src.*` imports**).
3. Move pure/data-structure helper lemmas into `Proofs/<UpstreamFile>/Basic.lean` (zero `Src.*` imports).
4. Split `Wp0.lean..WpN.lean` into leaf `Proofs/<UpstreamFile>/<fn>.lean` files, each importing *only* `Src.<UpstreamFile>`, `Spec.<UpstreamFile>.<fn>`, `Proofs.<UpstreamFile>.Basic`, and the exact `Spec.<CalleeFile>.<callee>` files it calls.
5. Update `Proofs/<UpstreamFile>.lean` (formerly `Cert.lean`) to privately import `Proofs.<UpstreamFile>.*` and prove `specs_sigs` + `SegCert`.
6. Add the migrated subtree to `scripts/check_firewall.py` enforcing:
   - zero `Src.*` imports under `Spec/**`,
   - zero hub imports from any leaf `Spec/<File>/*` or `Proofs/<File>/*`.


### 7.5 Bottom-Up Wave Schedule & Legacy Retirement (Kissat 9-Layer DAG Example)

For large multi-subsystem codebases like Kissat (`42` subsystems across an acyclic `9`-layer DAG,
`Layer 0` leaves through `Layer 8` `Search`), always port **bottom-up (leaf-first)**:

1. **Wave 0 (Scaffolding):** Land `Spec/HdrRecord.lean` (`c0_header_record_bytes! [FullHdr]`),
   the shared `LegacyBridge.lean` (`FullMem -> small-footprint` strangler helper), and porting
   conventions.
2. **Wave 1 (Non-`FullMem` Leaves):** Layer 0 `Lib`, `Ref`, `Dimacs`, plus `ExportCnf*` and
   `Internal/Wp0-1` (retiring `HdrView.lean` + `HdrViewEquiv.lean`, ~1,700 LOC).
3. **Wave 2 (High-Fan-In Core Leaves):** Layer 0 `Arena`, `Heap`, `Float64`, `Extend`, `Watch`;
   Layer 1 `Tiers`, `Limits`, `Backtrack`. Start with 1–2 leaves as a checkpoint before fanning out.
4. **Wave 3 (Mid-Level Solver Core):** Layer 2 `Config`, `Decide`, `Clause`, `Bump`, remaining
   `Internal`, `PropSearch`, `Collect`.
5. **Wave 4 (Parallel Inprocessing Fan-Out):** Independent single-caller tracks (`Probe` feeders
   `Backbone`/`Substitute`/`Transitive`/`Vivify`/`Factor`/`Congruence`/`Sweep`/`Kitten`; `Analyze`
   feeders `Minimize`/`Deduce`/`Learn`; `Eliminate` chain `Gates -> Definition -> Eliminate`;
   plus `Dense`, `Forward`, `Compact`, `Reduce`, `Parse`, `Reorder`, `Restart`, `Walk`).
6. **Wave 5 (Top-Level Cutover):** Layer 6 `Analyze`/`Probe`, Layer 7 `Lucky`, Layer 8 `Search`
   and the new `Proofs/Full.lean`.

**Three-stage legacy deletion rule (zero duplicate WP proofs, `Proof/Full.lean` green at every PR):**
- **Delete old WP proofs immediately** in the same PR that lands `Proofs/<File>/<fn>.lean`,
  replacing the entry in `Proof/<Subsys>/Cert.lean` with a 5–10 line strangler shim
  `foo_oldSpec_to_newSpec : ∀ xs m Q X, foo_oldSpec xs m Q X → foo_newSpec xs m Q X` (small-footprint
  specs are strictly more general than `FullMem`, so the shim simply unpacks the touched atoms,
  parks the rest of `FullMem` in `R`, and repacks on return).
- **Delete old `Proof/<Subsys>/{Spec,Cert}.lean` & shims** as soon as `<Subsys>` reaches `0`
  remaining unported callers (pruning its dead contracts from `Proof/Spec/Contracts*.lean`).
- **Delete central legacy infrastructure** (`HdrView*` after Wave 1; `Contracts*`, `FullMem` /
  `Spec/Arena*`, `Tactics*`, `LegacyBridge.lean`, and old `Proof/Full.lean` in Wave 5).

---

## 8. Quick-Reference Cheat Sheet & Pre-Merge Checklist

### 8.1 Tactic & option cheat sheet

| Tool / Option | When to use |
|---|---|
| `sym => fsteps` | Straight-line C0 stepping (reuses ambient Grind E-graph). |
| `sym => fsteps_nogrp` | Stop before `Expr.group` so you can apply `wp_join_group` / `wp_while_record`. |
| `framecalc` / `fframe` | Discharge separation-logic framing & pure postconditions (`fframe` is the `sym =>` alias). |
| `framecalc using hm` | Disambiguate when two hypotheses mention the same `m : Mem 64`. |
| `framecalc [-region_open]` | Keep `region a n` unopened (e.g., when merging into a larger `region`). |
| `framecalc [array64_to_bytes]` | Opt-in bridge converting `array64` into raw `bytes`. |
| `ftactic => ...` | Drop from `sym =>` into normal tactic mode for `c0_hcall`, `wp_join_group`, `wp_while_record`, or `exact hQ ...`. |
| `set_option framecalc.check true` | Kernel-check every proof term immediately (use during development & in tests). |
| `set_option trace.framecalc.search true` | Inspect framing passes, rule firings, and procs when a goal gets stuck. |
| `set_option trace.framecalc.match true` | Inspect why a spatial atom failed to match (usually an address/length mismatch). |
| `set_option trace.framecalc.solver true` | Inspect pure side-condition queries sent to `FastProp` / Grind. |
| `set_option trace.framecalc.repack true` | Inspect `@[fc_bytes]` `Sym.Simp` rewrites and struct repacking. |
| `set_option trace.fstep true` | Trace each C0 step taken by `fstep` / `fsteps`. |
| `set_option fstep.stepBudget 256` | Raise if a long straight-line block hits the default step limit. |

### 8.2 Troubleshooting quick lookup

| Symptom | Most likely cause & fix |
|---|---|
| `framecalc` leaves a 1-byte `BitVec.ofInt 8 (Int.ofBytes ...)` unsimplified | Missing `open scoped LeanQbe.T.FC`. |
| `fsteps` stops on a `u32`-indexed array load/store | Add `have hnw : a.toNat + b.toNat < 2 ^ 32 := by omega` (or `i.toNat < xs.length`) before `sym => fsteps`. |
| `framecalc` picks the wrong heap hypothesis | Use `framecalc using hm` / `fframe using hm`. |
| `region` merge fails after a struct (`Eq (s.At h) ⋆ region (h + sz) slack ⊢ region h avail`) | Ensure `avail ≤ 2 ^ 64` and `sz ≤ avail` are in context; try `framecalc [-region_open]`. |
| `fsteps` blows up on nested `if`/`else` chains | Switch from `fsteps` to `fsteps_nogrp` + `wp_join_group`. |
| `c0_header_record_bytes!` fails to export to downstream files | Make sure it is inside `public section` and `RecordBytesElab` is a **private** `import` (not `public import`). |
| Proof slows down or grows after porting a `FullMem` file | You hit Anti-pattern 1 (Tier 3): either refactor the spec to small-footprint or keep the file on `FullArenaTactics`. |

### 8.3 Pre-merge verification checklist (per porting PR)

- [ ] **Build cleanly with warnings-as-errors:** `timeout ... lake build <targets> --wfail`
- [ ] **Kernel-checked FrameCalc dev pass:** verify new/modified proof files pass with `set_option framecalc.check true` (or in test suites).
- [ ] **Axiom audit:** `AuditAxioms` reports `≤ std3` (`propext`, `Classical.choice`, `Quot.sound`), zero `sorryAx`, zero `@[implemented_by]`, zero `import all`.
- [ ] **Firewall & hub checks:** `scripts/preflight.sh <base>` passes (including `check_firewall.py`, `sync_hubs --check --strict`, `<= 100` cols, `<= 450` LOC/decl).
- [ ] **Performance sanity:** compare `lean` wall time and peak heartbeats against the pre-port baseline (ported Tier 1/2 files should shrink LOC and match or beat build time).
