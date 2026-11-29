module

import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0

/-!
# Bedrock2 memory-operation examples, ported to C0

C0 ports of the byte-buffer loops in `mit-plv/bedrock2`. They are the targets for `framecalc`
verification. This file has **no proofs**. Each function has its C0 body, a doc comment with
the intended spec in LeanQbe separation-logic vocabulary, and a `#check` smoke test.

## Sources (fetched from GitHub, `master`)

* `bedrock2/src/bedrock2Examples/memequal.v`: `memequal`
* `bedrock2/src/bedrock2Examples/memswap.v`: `memswap`
* `bedrock2/src/bedrock2Examples/memmove.v`: `memmove`
* `bedrock2/src/bedrock2Examples/memcpy.v`: `br_memcpy` (a wrapper that calls `memmove`)
* `bedrock2/src/bedrock2Examples/memconst.v`: `memconst bs` (a family of functions indexed by a
  byte list)
* `LiveVerif/src/LiveVerifExamples/memset.v`: `Memset`
* `LiveVerif/src/LiveVerifExamples/memcpy.v`: `Memcpy`

`bedrock2Examples` has no `memset`. The `memset` and index-based `memcpy` come from the
LiveVerif examples in the same repository. LiveVerif writes them as C-like bedrock2 code
(`uintptr_t`, `store8`, `load8`).

## Mapping

| Bedrock2 function        | C0 function | Notes                                        |
|--------------------------|-------------|----------------------------------------------|
| `Memset` (LiveVerif)     | `memset`    | index loop `i < n`                           |
| `Memcpy` (LiveVerif)     | `memcpy`    | index loop `i < n`, no overlap allowed       |
| `memmove`                | `memmove`   | two pointer-bumping loops (forward/backward) |
| `br_memcpy` (`memcpy.v`) | `br_memcpy` | tail call to `memmove`                       |
| `memequal`               | `memequal`  | pointer-bumping loop with an OR accumulator  |
| `memswap`                | `memswap`   | pointer-bumping loop                         |
| `memconst bs`            | `memconst4` | one instance, `bs = [0x11,0x22,0x33,0x44]`   |

## Deviations (all deliberate)

* **Word size.** A Bedrock2 `word` (generic `width`) becomes `u64`. Every overflow side
  condition (`n ≤ 2^(width-1)`, `2*n ≤ 2^width`, `length bs < 2^width`) uses `width = 64`.
* **Byte accesses.** `load1`/`store1` (and LiveVerif `load8`/`store8`) become `u8` reads and
  writes through a `u8 *`. A loaded byte is zero-extended to `u64` with an explicit `(u64)`
  cast, as `load1` does.
* **Pointer parameters.** A Bedrock2 pointer is just a word. C0 parameters that are only
  dereferenced are `u8 *`. Pointers that need arithmetic or comparison as integers (`memmove`
  computes `src - dst` and an unsigned `<` on it) are `u64` and get cast to `u8 *` at each
  access.
* **Loop guards.** `while n { … }` means "while `n ≠ 0`" and becomes `while (n != 0ULL)`.
* **`memmove`'s `require x`.** In Bedrock2, `require e` ends the function early (as a skip)
  when `e = 0`. Here it becomes `if (x != 0ULL) { … }` around the rest of the body. This is
  the same control flow, because the body has no code after the `if`.
* **`memequal` result.** `r = r == $0` produces a 0/1 word. C0 writes it as
  `return (u64)(r == 0ULL);`. The Bedrock2 version is a `LeakageProgramLogic` (constant-time)
  spec with a leakage function `f`. C0 has no leakage trace, so the spec below keeps only the
  functional part.
* **`memconst`.** `memconst bs` is a Coq-level family that uses `expr.inlinetable` (a
  read-only lookup table inlined into the code). C0 has no read-only data tables. We port one
  instance with `|bs| = 4`, with the table packed into a `u64` literal and indexed by shifting:
  `(u8)(TABLE >> (i << 3))`. A load from an `inlinetable` is pure (it touches no memory), so
  the shift is a faithful stand-in. The general `bs` cannot be expressed.
* **Traces.** Bedrock2 specs carry an I/O trace `t` with `t' = t`. These functions do no I/O
  and C0 has no trace, so that conjunct is omitted.
* **Ghost memory split.** `memequal` and `memmove` state their precondition as two
  *overlapping* views of `m` (`m =* xs$@x * Rx /\ m =* ys$@y * Ry`). The translation keeps
  two separate frames `Rx`/`Ry` (or `R`/`Rs`), each a full `⋆` view of the same `m`.

## Spec conventions

`Func.wp Γ f_body args m Q X` is the weakest precondition of `f_body` on arguments `args`
(a right-nested tuple ending in `()`), initial memory `m`, normal postcondition
`Q : rets → Mem 64 → Prop`, and exit postcondition `X`. `bytes a bs` is the concrete byte
slice `bs` at `a`. `region a n` is `n` bytes at `a` with arbitrary contents. `⋆` is the
separating conjunction. `.toNat` turns a `BitVec 64` argument into a length.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FrameCalc.Bedrock2.MemOps

open LeanQbe.T LeanQbe.T.Frontend.C0

c0_decl! b2memops "
void memset(u8 *a, u64 b, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    a[i] = (u8)b;
    i = i + 1ULL;
  }
}

void memcpy(u8 *dst, u8 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
}

void memmove(u64 dst, u64 src, u64 n) {
  u64 x = src - dst;
  if (x != 0ULL) {
    if (x < x + n) {
      while (n != 0ULL) {
        *(u8 *)dst = *(u8 *)src;
        src = src + 1ULL;
        dst = dst + 1ULL;
        n = n - 1ULL;
      }
    } else {
      dst = dst + (n - 1ULL);
      src = src + (n - 1ULL);
      while (n != 0ULL) {
        *(u8 *)dst = *(u8 *)src;
        src = src - 1ULL;
        dst = dst - 1ULL;
        n = n - 1ULL;
      }
    }
  }
}

void br_memcpy(u64 d, u64 s, u64 n) {
  memmove(d, s, n);
}

u64 memequal(u8 *x, u8 *y, u64 n) {
  u64 r = 0ULL;
  while (n != 0ULL) {
    r = r | ((u64)*x ^ (u64)*y);
    x = x + 1ULL;
    y = y + 1ULL;
    n = n - 1ULL;
  }
  return (u64)(r == 0ULL);
}

void memswap(u8 *x, u8 *y, u64 n) {
  while (n != 0ULL) {
    u8 vx = *x;
    u8 vy = *y;
    *x = vy;
    *y = vx;
    x = x + 1ULL;
    y = y + 1ULL;
    n = n - 1ULL;
  }
}

void memconst4(u8 *p) {
  u64 i = 0ULL;
  while (i < 4ULL) {
    *p = (u8)(1144201745ULL >> (i << 3ULL));
    p = p + 1ULL;
    i = i + 1ULL;
  }
}
"

/-! ## Specs (doc comments only; no proofs yet) -/

/-! ### `memset`

**`memset`**, from LiveVerif `Memset(a, b, n)`.

Bedrock2 spec:
```
requires t m := <{ * array (uint 8) \[n] bs a * R }> m /\ \[b] < 2^8
ensures t' m' := t' = t /\ <{ * array (uint 8) \[n] (List.repeatz \[b] \[n]) a * R }> m'
```
Translated:
```
∀ (a b n : BitVec 64) (bs : List UInt8) R m,
  bs.length = n.toNat → b.toNat < 2^8 → (bytes a bs ⋆ R) m →
  (∀ m', (bytes a (List.replicate n.toNat (b.toNat.toUInt8)) ⋆ R) m' → Q () m') →
  Func.wp Γ memset_body (a, b, n, ()) m Q X
```
The precondition `b < 2^8` is kept so the spec is literally Bedrock2's. The C0 `(u8)b` cast
makes it unnecessary.

Loop invariant (LiveVerif's `swap bs with (repeatz b i ++ bs[i:])`), over `i`:
`i.toNat ≤ n.toNat ∧ (bytes a (List.replicate i.toNat b8 ++ bs.drop i.toNat) ⋆ R) m`,
measure `n.toNat - i.toNat`. -/
#check @memset_body

/-! ### `memcpy`

**`memcpy`**, from LiveVerif `Memcpy(dst, src, n)` (index loop, *no overlap*).

Bedrock2 spec:
```
requires t m := <{ * array (uint 8) \[n] oldDstData dst * array (uint 8) \[n] srcData src * R }> m
ensures t' m' := t' = t /\
  <{ * array (uint 8) \[n] srcData dst * array (uint 8) \[n] srcData src * R }> m'
```
Translated:
```
∀ (dst src n : BitVec 64) (d s : List UInt8) R m,
  d.length = n.toNat → s.length = n.toNat → (bytes dst d ⋆ bytes src s ⋆ R) m →
  (∀ m', (bytes dst s ⋆ bytes src s ⋆ R) m' → Q () m') →
  Func.wp Γ memcpy_body (dst, src, n, ()) m Q X
```
Loop invariant (LiveVerif's `swap oldDstData with (srcData[:i] ++ oldDstData[i:])`):
`i.toNat ≤ n.toNat ∧ (bytes dst (s.take i.toNat ++ d.drop i.toNat) ⋆ bytes src s ⋆ R) m`,
measure `n.toNat - i.toNat`. -/
#check @memcpy_body

/-! ### `memmove`

**`memmove`**, from `bedrock2Examples/memmove.v` (overlap allowed).

Bedrock2 spec (`$@` here is `map.of_list_word_at`, an exact-footprint byte map):
```
requires t m := m =* s$@src * Rs /\ m =* d$@dst * R /\
                length s = n /\ length d = n /\ n <= 2^(width-1)
ensures t' m := m =* s$@dst * R /\ t = t'
```
Translated (two `⋆` views of the same `m`, so the buffers may overlap):
```
∀ (dst src n : BitVec 64) (d s : List UInt8) R Rs m,
  s.length = n.toNat → d.length = n.toNat → n.toNat ≤ 2^63 →
  (bytes src s ⋆ Rs) m → (bytes dst d ⋆ R) m →
  (∀ m', (bytes dst s ⋆ R) m' → Q () m') →
  Func.wp Γ memmove_body (dst, src, n, ()) m Q X
```
Control flow: `x = src - dst`. If `x = 0` the call is a no-op. Otherwise, when `x < x + n`
(unsigned, so `src` is above `dst` or the buffers are disjoint, without wrapping) it copies
forward, and else backward from the last byte.

Forward loop invariant (Bedrock2's `tailrec`, ghost `s d` shrink as the pointers advance):
`x.toNat + n'.toNat < 2^64 ∧ (bytes src' s' ⋆ Rs') m ∧ (bytes dst' d' ⋆ Rd') m ∧
 x = src' - dst' ∧ s'.length = n'.toNat ∧ d'.length = n'.toNat`.
Bedrock2 writes the two `⋆` facts as exact `map.split`s, `split m (s'$@src') mRs`. The
per-iteration post is `(bytes dst' s' ⋆ Rd') m'`: the dst footprint now holds `s'`.
The backward loop is symmetric, with `src'`/`dst'` at the *last* byte of the remaining
window and the slices taken from the end. Measure: `n'.toNat`.

framecalc note: the forward loop reads `src'` after earlier writes to `dst'`, and the two
may overlap. So the source bytes cannot stay as a fixed `bytes src s` frame. The
invariant needs a *view* of the source suffix in the current memory (the Bedrock2 trick
above). With `x < x + n` and `x ≠ 0`, every byte read is either outside the dst footprint
or not yet overwritten. -/
#check @memmove_body

/-! ### `br_memcpy`

**`br_memcpy`**, from `bedrock2Examples/memcpy.v`: a wrapper that calls `memmove`.

Bedrock2 spec:
```
requires t m := m =* d$@p_d * s$@p_s * R /\ length d = n /\ length s = n /\ 2*n <= 2^width
ensures t' m := t' = t /\ m =* s$@p_d * s$@p_s * R
```
Translated (here `$@` is `Array.array ptsto`, i.e. `bytes`. The buffers are disjoint):
```
∀ (p_d p_s n : BitVec 64) (d s : List UInt8) R m,
  d.length = n.toNat → s.length = n.toNat → 2 * n.toNat ≤ 2^64 →
  (bytes p_d d ⋆ bytes p_s s ⋆ R) m →
  (∀ m', (bytes p_d s ⋆ bytes p_s s ⋆ R) m' → Q () m') →
  Func.wp Γ br_memcpy_body (p_d, p_s, n, ()) m Q X
```
under `hMove : ∀ a m Q X, memmoveSpec a m Q X → Γ "memmove" [i64, i64, i64] [] a m Q X`.
There is no loop. The proof is one `c0_call hMove` with `Rs := bytes p_d d ⋆ R` and
`R := bytes p_s s ⋆ R`. -/
#check @br_memcpy_body

/-! ### `memequal`

**`memequal`**, from `bedrock2Examples/memequal.v`.

Bedrock2 spec (leakage-aware):
```
fnspec! exists f, "memequal" (x y n : word) / (xs ys : list byte) (Rx Ry : mem -> Prop) ~> r,
{ requires k t m := m =* xs$@x * Rx /\ m =* ys$@y * Ry /\ length xs = n /\ length ys = n;
  ensures k' t' m' := f x y n ++ k = k' /\ m = m' /\ t = t' /\
                      (r = 0 \/ r = 1) /\ (r = 1 <-> xs = ys) }
```
Translated (the leakage `f`/`k` is dropped, and `x`/`y` may alias):
```
∀ (x y n : BitVec 64) (xs ys : List UInt8) Rx Ry m,
  xs.length = n.toNat → ys.length = n.toNat →
  (bytes x xs ⋆ Rx) m → (bytes y ys ⋆ Ry) m →
  (∀ r, (r = 0 ∨ r = 1) → (r = 1 ↔ xs = ys) → Q (r, ()) m) →
  Func.wp Γ memequal_body (x, y, n, ()) m Q X
```
Loop invariant (Bedrock2's, over the shrinking suffixes `xs' ys'` at the current `x' y'`):
`(bytes x' xs' ⋆ Rx') m ∧ (bytes y' ys' ⋆ Ry') m ∧ xs'.length = n'.toNat ∧
 ys'.length = n'.toNat`. The loop's postcondition (the `tailrec` "post") is
`m' = m ∧ ∃ z, R = r ||| z ∧ (z = 0 ↔ xs' = ys')`. Measure: `n'.toNat`. -/
#check @memequal_body

/-! ### `memswap`

**`memswap`**, from `bedrock2Examples/memswap.v`.

Bedrock2 spec:
```
requires t m := m =* xs$@x * ys$@y * R /\ length xs = n /\ length ys = n
ensures t' m := m =* ys$@x * xs$@y * R /\ t = t'
```
Translated:
```
∀ (x y n : BitVec 64) (xs ys : List UInt8) R m,
  xs.length = n.toNat → ys.length = n.toNat → (bytes x xs ⋆ bytes y ys ⋆ R) m →
  (∀ m', (bytes x ys ⋆ bytes y xs ⋆ R) m' → Q () m') →
  Func.wp Γ memswap_body (x, y, n, ()) m Q X
```
Loop invariant (Bedrock2's `tailrec`, over the remaining suffixes at the current pointers):
`(bytes x' xs' ⋆ bytes y' ys' ⋆ R') m ∧ xs'.length = n'.toNat ∧ ys'.length = n'.toNat`.
Per-iteration post: `(bytes x' ys' ⋆ bytes y' xs' ⋆ R') m'`. Measure: `n'.toNat`.
Equivalently, with a fixed base, the swapped prefix of length `k` is
`bytes x (ys.take k ++ xs.drop k) ⋆ bytes y (xs.take k ++ ys.drop k) ⋆ R`. -/
#check @memswap_body

/-! ### `memconst4`

**`memconst4`**, one instance of `bedrock2Examples/memconst.v`'s `memconst bs`, with
`bs = [0x11, 0x22, 0x33, 0x44]`. The inline table is the little-endian literal
`0x44332211 = 1144201745`.

Bedrock2 spec:
```
fnspec! ident (p : word) / (ds : list byte) (R : mem -> Prop),
{ requires t m := m =* ds$@p * R /\ length ds = length bs /\ length bs < 2^width;
  ensures t' m := m =* bs$@p * R /\ t = t' }
```
Translated (`length bs = 4 < 2^64` holds trivially):
```
∀ (p : BitVec 64) (ds : List UInt8) R m,
  ds.length = 4 → (bytes p ds ⋆ R) m →
  (∀ m', (bytes p [0x11, 0x22, 0x33, 0x44] ⋆ R) m' → Q () m') →
  Func.wp Γ memconst4_body (p, ()) m Q X
```
Equivalently, the precondition is `region p 4 ⋆ R`.
Loop invariant (Bedrock2's): `(bytes p' ds' ⋆ R') m ∧ i.toNat + ds'.length = 4`, with
per-iteration post `(bytes p' (bs.drop i.toNat) ⋆ R') m'`. Measure: `4 - i.toNat`. -/
#check @memconst4_body

end LeanQbeTest.T.FrameCalc.Bedrock2.MemOps
