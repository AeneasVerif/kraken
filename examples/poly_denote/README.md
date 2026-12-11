# poly_denote: a kernel-fast `denote` for polynomials encoded as bytes

A normalizer written in an imperative language (LeanQbe C0) works on polynomials encoded as byte
arrays. A proof by reflection also needs a `denote` function that maps those bytes to a ring
element. `denote ctx bytes` is not a closed term (`ctx` holds the atoms of the goal), so no native
evaluator can run it: the Lean kernel has to reduce it. This example contains

* a `denote` on bytes that the kernel reduces in linear time, for the setting of Lean core's
  `grind` commutative-ring solver (upstream file Init/Grind/Ring/CommSolver.lean: `Poly`, `Mon`,
  `Context := RArray`);
* a polynomial normalizer written in C0 on the same bytes, verified against that `denote`;
* a tactic that proves goals over an arbitrary commutative ring by running the C0 code;
* a benchmark of the alternatives, run in the real kernel.

The sources live in the `tier1/` Lake workspace under `tier1/Examples/PolyDenote/` (moved there
from this directory in 7f46b7284, JIT-CONSOL-6). This directory now only holds this README.

## The design in four sentences

1. The kernel never sees a `ByteArray`. It sees the bytes as one `Nat` literal, their
   little-endian value. That is already how LeanQbe passes buffers to and from native code
   (`SizedBytes` in `LeanQbe/T/Native/NatBytes.lean`), so nothing changes at the C0 boundary.
2. The wire format uses fixed-width little-endian fields. The kernel reads a field with one
   `Nat.shiftRight` and one `Nat.land`, both GMP-accelerated, whatever the field's width. C0
   reads the same field with one `u64` load.
3. `denoteK` is written with `Nat.rec` and `Bool.rec` on `Nat.beq`/`Nat.blt`, like the `_k`
   definitions of the upstream CommSolver: no `match`, no `ite`, no well-founded recursion.
4. `denoteK` reduces to exactly the term `Poly.denote` produces on the decoded polynomial
   (`denoteK_eq`), and `denoteK'` to the term of `Poly.denote'` (`denoteK'_eq`), so every theorem
   of the upstream CommSolver about `Poly.denote` applies to the bytes.

## Wire format W16

A polynomial is `16 * R` bytes: `R` records of two little-endian `u64` words.

| word | bytes | contents |
|---|---|---|
| 0 | 0..7 | monomial: 4 slots of 16 bits, slot `j` at bits `16j..16j+15`, each `var + 256 * pow` |
| 1 | 8..15 | coefficient, two's-complement `i64` |

A monomial is the product of its slots, from slot 0 up to the first slot with `pow = 0`. The
polynomial is the sum of its records. A last record with the empty monomial is the constant
term. Limits of this profile: 4 factors per monomial, `var < 256`, `pow < 256`, coefficients in
`i64`.

The monomial word comes first on purpose: see "Nat literals hash by their low 64 bits" below.

## What is in the example

There are two Lake libraries in `tier1/lakefile.toml`, both with `srcDir = "Examples/PolyDenote"`.
`PolyDenote` imports Lean core only. `PolyNorm` also needs LeanQbe, `native`, and `attest`, which
the `tier1` package requires.

| File | Contents |
|---|---|
| [PolyDenote/Wire](../../tier1/Examples/PolyDenote/PolyDenote/Wire.lean) | the format, `denoteK`, `denoteK'`, their correctness |
| [PolyDenote/Spec](../../tier1/Examples/PolyDenote/PolyDenote/Spec.lean) | the ring-free contract of a normalizer |
| [PolyDenote/Records](../../tier1/Examples/PolyDenote/PolyDenote/Records.lean) | records as memory words; steps of the normalizer |
| [PolyDenote/Examples](../../tier1/Examples/PolyDenote/PolyDenote/Examples.lean) | open-term examples checked by the kernel alone |
| [PolyNorm/Elab](../../tier1/Examples/PolyDenote/PolyNorm/Elab.lean) | `poly_c0!`, a C0 translation unit with exported bodies (C0 elaboration, not the tactic) |
| [PolyNorm/Bytes](../../tier1/Examples/PolyDenote/PolyNorm/Bytes.lean) | byte buffers as word arrays, and as the kernel's `Nat` |
| [PolyNorm/Program](../../tier1/Examples/PolyDenote/PolyNorm/Program.lean) | the C0 normalizer and its contracts |
| [PolyNorm/Proofs](../../tier1/Examples/PolyDenote/PolyNorm/Proofs.lean) | the C0 code satisfies its contracts |
| [PolyNorm/Proc](../../tier1/Examples/PolyDenote/PolyNorm/Proc.lean) | the normalizer as a `NativeProc`; what a run means |
| [PolyNorm/Demo](../../tier1/Examples/PolyDenote/PolyNorm/Demo.lean) | the tactics `poly_c0`, `poly_c0!` and examples |
| [bench/](../../tier1/Examples/PolyDenote/bench/Bench.lean), [bench.sh](../../tier1/Examples/PolyDenote/bench.sh) | the kernel benchmark |

### The denotation

`polyOf count n : Poly` is the specification: the structured polynomial of the first `count`
records of the stream `n`. `denoteK ctx count n` is its kernel-fast denotation:

```lean
example {α : Type} [CommRing α] (x y : α) :
    denoteK' (.branch 1 (.leaf x) (.leaf y)) 2
        0x0000000000000005_0000000000000000_0000000000000003_0000000001010200 =
      (3 : Int) • (x ^ 2 * y) + Int.cast (5 : Int) := by
  kernel_rfl
```

`kernel_rfl` hands `Eq.refl` to the kernel without asking the elaborator.

### The C0 normalizer

`poly_norm(a, alen, b, blen, work, worklen)` writes a normal form of `a - b` to the first half
of `work`: one record per monomial word, none with coefficient `0`, in order of first
occurrence. It returns the number of records, or `~0` if a length is malformed, `work` is too
small, or a coefficient overflows `i64`. It is five C0 functions (`poly_find`, `poly_accum`,
`poly_compact`, `poly_norm_words`, `poly_norm`; 65 lines).

Its contract mentions no ring. `PolyEq o a b` says that every monomial word has the same total
coefficient in `o` as in `a - b`. What is proved, each step from the one before:

| Theorem | Statement |
|---|---|
| `poly_find_wp` … `poly_norm_wp` | each function body satisfies its contract (`Func.wp`) |
| `polyModule_ok` | the module is a verified `QbeUnit` |
| `poly_callSpec` | `poly_norm` on byte buffers establishes `polyPost`, for every capacity |
| `PolyEq.den` | equal coefficients give equal denotations, in every ring |
| `polyNorm_denote` | a run with output `O` gives `denoteK O = denoteK A - denoteK B` |
| `polyNorm_eq` | a run that returns `0` records gives `denoteK' A = denoteK' B` |

`A`, `B`, `O` are the `SizedBytes` literals in which `LeanQbe.Attest.runExec` states a run;
the last two rows hold in every ring and for every `ctx`.

What is not proved or not done: that the output is a normal form (only that it denotes the
same polynomial); monomials are compared as words, so `x * y` and `y * x` are different
monomials; there is no multiplication.

### The tactics

`poly_c0` and `poly_c0!` prove `p = q` (the normalizer must return `0` records for `p - q`; only
the inputs are denoted) and `p - q = r` (`r` is the normal form; the kernel also denotes the
bytes the C0 code wrote). A polynomial is a sum of terms `m`, `k • m` and, last, `Int.cast c`.

```lean
theorem normal_form (x y z : α) :
    x * y + (3 : Int) • z + (2 : Int) • (x * y) + x ^ 2 -
        ((3 : Int) • z + (-2 : Int) • x ^ 2 + Int.cast (-5 : Int)) =
      (3 : Int) • (x * y) + (3 : Int) • x ^ 2 + Int.cast (5 : Int) := by
  poly_c0!
```

* `poly_c0` runs the C0 code in the kernel (`ExecPolicy.kernelOnly`). The proof uses no axiom
  beyond `propext`, `Classical.choice`, `Quot.sound`. It is slow. When the example landed
  (7edb9ae75), `x + x = 2 • x` (`kernel_only`) took about two minutes, nearly all of the time it
  took to compile `Demo.lean`, and about 2 s with `poly_c0!`.
* `poly_c0!` uses the default policy, here the compiled verified interpreter. The proof
  depends on one observation axiom stating the run, as in the other `native_*` examples.

`Demo.lean` checks both facts about its theorems when it is compiled.

## Measurements

Kernel time to check `T = denote ctx data` for a pseudo-random polynomial with `N` terms over 16
atoms of an arbitrary `CommRing α`, where `T` is the term `Poly.denote` produces. Lean
`nightly-2026-11-08`, milliseconds, best of 5 checks, on a shared 48-core machine; runs differ
by up to 30%. Heartbeats and node counts are deterministic. The harness calls the kernel
directly (`Environment.addDeclCore`) with no recursion-depth limit. These numbers come from one
run, reported in this README when the benchmark landed (7edb9ae75). They have not been
re-measured since. Reproduce with `bash tier1/Examples/PolyDenote/bench.sh`.

| `data`, `denote` (row) | N=10 | N=50 | N=200 | N=1000 | heartbeats | nodes |
|---|---|---|---|---|---|---|
| none: type-check `T` (`base`) | 0.4 | 1.3 | 4.5 | 24 | 0.38 M | 5 635 |
| `Poly` literal, `Poly.denote` (`poly`) | 2.3 | 6.5 | 17 | 68 | 1.06 M | 9 152 |
| `Poly` literal, `Poly.rec` (`polyrec`) | 1.6 | 5.0 | 13 | 47 | 0.69 M | 9 152 |
| **one `Nat`, `denoteK` (`denoteK`)** | 2.4 | 8.5 | 33 | 177 | 2.08 M | 5 708 |
| one `Nat`, `if`/`%`/`match` (`natNaive`) | 4.2 | 18 | 81 | 528 | 4.14 M | 5 708 |
| `List UInt8`, `List.rec` (`listRec`) | 3.9 | 15 | 55 | 267 | 3.57 M | 22 969 |
| `List UInt8`, `match` (`listMatch`) | 7.4 | 31 | 123 | 664 | 6.93 M | 22 969 |
| compact code, `List UInt8` (`compactList`) | 3.6 | 12 | 41 | 179 | 2.71 M | 14 727 |
| compact code, one `Nat` (`compactNat`) | 3.0 | 13 | 54 | 278 | 3.57 M | 5 708 |
| `ByteArray`, `get!`, fuel (`getFuel`) | 1 154 | | | | | |
| `ByteArray`, `get!`, well-founded (`getWF`) | 757 | | | | | |

The last two columns are for N=1000 (16 016 bytes; 7 776 in the compact code). `getFuel` takes
8.1 M heartbeats at N=10, 29 M at N=20 (4.8 s) and 110 M at N=40 (656 bytes, 12 s); the `get!`
rows are checked once, so their times are the noisiest. The closed check `encPolyK p = n` for a
structured `p` (`dual`) takes 0.47, 1.6, 5.2 and 26 ms.

Size of the `.olean` of the theorem at N=1000, minus that of the `base` theorem
(`bench.sh --olean`): 19 KB for the `Nat`, 113 KB for the `Poly` literal, 293 KB for the
compact `List UInt8`, 557 KB for the W16 `List UInt8`.

What the measurements say:

* **Indexing is the trap.** `ByteArray.get!` is `List.get` on the underlying list, so the naive
  `denote` is quadratic: about 1 s at 176 bytes, 12 s at 656 bytes. A closed sum over the bytes
  takes 3.9 s at 400 bytes. `String.toUTF8` of a literal is linear at about 0.1 ms per byte.
* **A byte list is linear but pays per byte.** A `List.rec` step that reads a byte costs about
  7 µs. The literal costs about 35 bytes of `.olean` per byte, and somewhere between 6.4 and
  9.6 KB the kernel starts to reject the theorem with `deep recursion detected` under the
  default `maxRecDepth`. The `Nat` and `Poly` rows pass at N=4000 with the default.
* **The `Nat` pays per field, not per byte.** At 1000 terms `denoteK` takes 177 ms, against 68
  ms for `Poly.denote` and 47 ms for `Poly.rec` on a structured literal; 24 ms of each is
  type-checking `T`. At 50 terms they take 8.5, 6.5 and 5.0 ms.
* **How it is written matters as much as the representation.** The same `Nat` decoded with
  `if`, `%` and `match` takes 528 ms.
* **A byte-oriented compact code is not faster.** Half the bytes, read by a per-byte state
  machine, take 179 ms: the kernel's work follows the number of fields, not of bytes.
* **A witness is cheaper than decoding, if you can afford the term.** `encPolyK p = n` plus the
  `Poly.rec` denotation of `p` is 73 ms at N=1000, against 177 ms, with both `p` and `n` in the
  proof term.
* **Nat literals hash by their low 64 bits.** A list of 4001 record literals with the
  coefficient in the low word costs 31.0 M heartbeats and 1.5 s; with the monomial low, 10.7 M
  and 0.9 s (`recsCoefLow`, `recsMonLow`). Many records share a small coefficient, few share a
  monomial. The hash of `Expr.lit (.natVal n)` is computed from `UInt64.ofNat n` (upstream Lean
  core sources Lean/Expr.lean and Init/Data/Hashable.lean), so literals that agree on their low word
  collide. That these collisions are what costs the time is inferred from the measurement; the
  kernel's C++ caches were not inspected.
* **Atom lookup is a separate, equal cost.** With 256 atoms instead of 16, `Poly.rec` goes from
  47 to 120 ms and `denoteK` from 177 to 243 ms at N=1000: `RArray.get` is the same work in
  every row.
* Time grows a little faster than `N` (from N=1000 to N=4000: `base` 4.6x, `Poly.rec` 3.9x,
  `denoteK` 5.1x); heartbeats grow linearly (`denoteK` 4.0x).

## Build and check

```
(cd tier1 && lake build --wfail PolyDenote PolyNorm)
(cd tier1 && lake lean Examples/PolyDenote/PolyNorm/Demo.lean)
bash tier1/Examples/PolyDenote/bench.sh            # add --olean for the .olean sizes
```

`bench.sh` builds `PolyDenote` and runs every Lean process under the repository's cgroup limits
(`build_cgroup_cmd` from `scripts/common.sh`, 16G, `leanqbe-builds.slice`, `BENCH_TIMEOUT`
default 1800 s). Wrap your own `lake` calls the same way. `bash scripts/tier1_check.sh --suite
examples` builds `PolyDenote` and `PolyNorm` and audits the `PolyNorm.Demo` theorems listed in
`scripts/headlines.d/tier1/examples.txt` (the standard three axioms plus at most one attestation
observation). Step 11 of `scripts/native_ci.sh` builds both libraries and runs `Demo.lean`.

When it is compiled, `Demo.lean` checks that `kernel_only` uses only `propext`,
`Classical.choice`, and `Quot.sound`. It also checks that `combine_cancel`, `powers_constants`, and
`normal_form` each add exactly one observation axiom to those three.
