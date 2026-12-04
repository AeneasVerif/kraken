# poly_denote: a kernel-fast `denote` for polynomials encoded as bytes

A normalizer written in an imperative language (LeanQbe C0) works on polynomials encoded as byte
arrays. A proof by reflection also needs a `denote` function that maps those bytes to a ring
element. `denote ctx bytes` is not a closed term (`ctx` holds the atoms of the goal), so no native
evaluator can run it: the Lean kernel has to reduce it. This package is a `denote` the kernel
reduces in linear time, for the setting of `Init/Grind/Ring/CommSolver.lean` (`Poly`, `Mon`,
`Context := RArray`).

## The design in four sentences

1. The kernel never sees a `ByteArray`. It sees the bytes as one `Nat` literal, their
   little-endian value. That is already how LeanQbe passes buffers to and from native code
   (`SizedBytes` in `LeanQbe/T/Native/NatBytes.lean`), so nothing changes at the C0 boundary.
2. The wire format uses fixed-width little-endian fields. The kernel reads a field with one
   `Nat.shiftRight` and one `Nat.land`, both GMP-accelerated, whatever the field's width. C0
   reads the same field with one `u64` load.
3. `denoteK` is written with `Nat.rec` and `Bool.rec` on `Nat.beq`/`Nat.blt`, like the `_k`
   definitions of `CommSolver.lean`: no `match`, no `ite`, no well-founded recursion.
4. `denoteK` reduces to exactly the term `Poly.denote` produces on the decoded polynomial
   (`denoteK_eq`), and `denoteK'` to the term of `Poly.denote'` (`denoteK'_eq`), so every theorem
   of `CommSolver.lean` about `Poly.denote` applies to the bytes.

## Wire format W16

A polynomial is `16 * R` bytes: `R` records of two little-endian `u64` words.

| word | bytes | contents |
|---|---|---|
| 0 | 0..7 | monomial: 4 slots of 16 bits, slot `j` at bits `16j..16j+15`, each `var + 256 * pow` |
| 1 | 8..15 | coefficient, two's-complement `i64` |

A monomial is the product of its slots, from slot 0 up to the first slot with `pow = 0`. The
polynomial is the sum of its records. A last record with the empty monomial is the constant
term. Limits of this profile: 4 distinct variables per monomial, `var < 256`, `pow < 256`,
coefficients in `i64`.

The monomial word comes first on purpose: see "Nat literals hash by their low 64 bits" below.

## What is in the package

| File | Contents |
|---|---|
| [Wire.lean](PolyDenote/Wire.lean) | the format, `denoteK`, `denoteK'` and their correctness |
| [Spec.lean](PolyDenote/Spec.lean) | the ring-free contract of a normalizer and its meaning |
| [Examples.lean](PolyDenote/Examples.lean) | open-term examples checked by the kernel alone |

* `Wire.lean`: `polyOf count n : Poly` is the specification (the structured polynomial of the
  first `count` records of the stream `n`). `denoteK_eq`, `denoteK'_eq` and `denoteK'_eq_denoteK`
  relate the two kernel-fast functions to `Poly.denote`, `Poly.denote'` and each other.
* `Spec.lean`: a record list is a linear combination of monomial words (`LC`, `LC.coeff`).
  `PolyEq.den` says that equal coefficients give equal denotations in every ring, and
  `denoteK_eq_den` identifies the denotation of the records of a stream with `denoteK`.
* `Examples.lean`: goals over an arbitrary `CommRing α`, closed by `kernel_rfl`, which hands
  `Eq.refl` to the kernel without asking the elaborator.

`denoteK ctx count n` is the denotation of the first `count` records of the stream `n`:

```lean
example {α : Type} [CommRing α] (x y : α) :
    denoteK' (.branch 1 (.leaf x) (.leaf y)) 2
        0x0000000000000005_0000000000000000_0000000000000003_0000000001010200 =
      (3 : Int) • (x ^ 2 * y) + Int.cast (5 : Int) := by
  kernel_rfl
```

`Spec.lean` is what a C0 normalizer is verified against. Its contract mentions no ring: the output
records `o` and the input records `a`, `b` satisfy `PolyEq o a b` (every monomial word has the same
total coefficient in `o` as in `a - b`). `PolyEq.den` and `denoteK_eq_den` turn that into
`denoteK ctx _ o = denoteK ctx _ a - denoteK ctx _ b` for every ring and every `ctx`.

Nothing here depends on LeanQbe; the package builds against Lean core alone.

## Measurements

Kernel time to check `T = denote ctx data` for a random polynomial with `N` terms over 16 atoms
of an arbitrary `CommRing α`, where `T` is the term `Poly.denote` produces. Lean
`nightly-2026-11-08`, milliseconds, best of 3 to 5 checks on a shared machine (about ±30%); the
heartbeat column is deterministic.

| `denote` of | N=10 | N=50 | N=200 | N=1000 | heartbeats, N=1000 |
|---|---|---|---|---|---|
| nothing (type-check `T` only) | 0.4 | 1.4 | 5.6 | 28 | 0.38 M |
| a structured `Poly` literal, `Poly.denote` | 2.4 | 7.4 | 19 | 81 | 1.06 M |
| a structured `Poly` literal, written with `Poly.rec` | 1.6 | 5.3 | 14 | 51 | 0.69 M |
| **the bytes as one `Nat`, `denoteK` (this package)** | 2.2 | 8.5 | 37 | 213 | 2.08 M |
| a `List UInt8` literal, read with `List.rec` | 4.0 | 16 | 60 | 320 | 3.7 M |
| a `List UInt8` literal, read with `match` | 8.0 | 33 | 137 | 715 | 7.1 M |
| a `ByteArray` literal, read with `get!` | 844 | (N=40: 11 477) | | | |

These numbers come from a scratch harness. The reproducible runner, the verified C0 normalizer
and the end-to-end reflection examples are the next commits to this package.

What the measurements say:

* **Indexing is the trap.** `ByteArray.get!` is `List.get` on the underlying list: each read
  costs kernel steps proportional to the index, so the naive `denote` is quadratic and already
  takes 11 s at 656 bytes. `String.toUTF8` of a literal is linear but about 85 µs per byte.
* **A byte list is linear but pays per byte**: about 5 µs for each `List.rec` step, plus the
  literal is one list cell per byte in the proof term (about 17 000 expression nodes for 16 KB
  against 1 for the `Nat`).
* **The `Nat` pays per field, not per byte.** `denoteK` is within 2.6x of `Poly.denote` on a
  structured literal at 1000 terms and on par with it up to 50 terms.
* **A witness is cheaper than decoding, if you can afford the term.** Checking the closed
  equation `encode p = n` for a structured `p` costs 32 ms at N=1000; adding it to the `Poly.rec`
  denotation of `p` gives 83 ms against 213 ms for `denoteK`, at twice the proof-term size.
* **Nat literals hash by their low 64 bits.** A list of 128-bit record literals whose low word is
  a small coefficient made the kernel's caches collide and the check quadratic (30 M heartbeats
  at N=4000, against 11 M with the monomial word low). With the monomial in the low word the
  records of a normalized polynomial have distinct low words.

## Build and check

```
lake build --wfail
```

Run it under the repository's resource limits as
`timeout 600 systemd-run --user --scope --slice=leanqbe-builds.slice -p MemoryMax=16G
-p OOMPolicy=kill env -u LAKE_CACHE_DIR lake build --wfail`. The headline theorems use no axiom
beyond `propext`, `Classical.choice` and `Quot.sound` (`audit_axioms --fingerprints`).
