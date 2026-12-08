module

public import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0

/-!
# Bedrock2 `stackalloc` examples, ported to C0

C0 ports of the small, self-contained `stackalloc` examples in `mit-plv/bedrock2`. They are
the targets for `framecalc` verification. This file has **no proofs**. Each function has
its C0 body, a doc comment with the intended spec in LeanQbe separation-logic vocabulary,
and a `#check` smoke test.

## Sources (fetched from GitHub, `master`)

* `bedrock2/src/bedrock2Examples/stackalloc.v`: `stacktrivial`, `stacknondet`, `stackdisj`,
  `stackswap`
* `bedrock2/src/bedrock2Examples/swap.v`: `swap` (the callee of `stackswap`)
* `bedrock2/src/bedrock2Examples/indirect_add.v`: `indirect_add` and `indirect_add_three'`
  (the one that uses `stackalloc`)

## How `stackalloc` is mapped

C0 has **no stack arrays and no `alloca`**. The parser rejects `T x[N];` locals with
"stack arrays are not supported in C0". So each `stackalloc N as x; body` becomes an explicit
**caller-provided scratch-buffer parameter `x`**. Its precondition is `region x N`, separated
by `⋆` from everything else the function touches. Bedrock2's semantics give a fresh block
that is disjoint from the caller's memory and has arbitrary contents. That is exactly the
footprint `region x N ⋆ (rest of m)` that the scratch parameter requires. In the
postcondition the scratch area comes back as `region x N` (any contents). This stands in for
Bedrock2 freeing the block on exit, where its specs say `m' = m`, or `R m'` with `R` the
caller's frame.

The scratch parameters are added **after** the original parameters, in `stackalloc` order.

## Mapping

| Bedrock2 function       | C0 function            | Scratch parameters (precondition)          |
|-------------------------|------------------------|--------------------------------------------|
| `stacktrivial`          | `stacktrivial`         | `t : u8 *` (`region t 4`)                   |
| `stacknondet`           | `stacknondet`          | `t : u8 *` (`region t 4`)                   |
| `stackdisj`             | `stackdisj`            | `a b : u64` (`region a 4 ⋆ region b 4`)     |
| `swap` (`swap.v`)       | `swap`                 | none (callee)                              |
| `stackswap`             | `stackswap`            | `x y : u64 *` (`region x 8 ⋆ region y 8`)   |
| `indirect_add`          | `indirect_add`         | none (callee)                              |
| `indirect_add_three'`   | `indirect_add_three_s` | `v : u64 *` (`region v 8`)                  |

## Deviations (all deliberate)

* **`stackalloc` becomes a scratch parameter**, as described above.
* **Word size.** `stackalloc.v` and `indirect_add.v` fix `word := bits 32`. Following the
  framecalc convention (Bedrock2 words are `u64`), every word-sized value, `load`/`store`
  and `scalar` becomes `u64`. A `stackalloc 4` that holds one *word* (in `stackswap` and
  `indirect_add_three'`) therefore becomes an 8-byte scratch buffer (`region x 8`).
  `stackalloc 4` buffers accessed with explicit byte sizes (`stacktrivial`, `stacknondet`,
  `stackdisj`) stay 4 bytes. `load4` stays a 4-byte `u32` load, zero-extended to `u64`.
* **Names.** `indirect_add_three'` is not a C identifier, so it becomes `indirect_add_three_s`.
* **Multiple returns.** `~> (a, b)` becomes the C0 tuple return type `(u64, u64)` and
  `return (a, b);`. In `stackswap` the output list is `~> (B, A)` (in the order `b, a`).
  The C0 version returns `(b, a)` in that order.
* **`stackdisj` returns addresses.** Bedrock2 returns the two `stackalloc` addresses. Here they
  are the scratch parameters, passed as `u64` and returned unchanged. The interesting fact
  `a ≠ b` follows from `region a 4 ⋆ region b 4`.
* **Leakage and trace.** `stackswap` and the other `stackalloc.v` specs use
  `LeakageWeakestPrecondition` with a leakage trace `k` (`k' = f k ++ k`). C0 has no
  leakage or I/O trace, so those conjuncts are dropped. `stackswap`'s Bedrock2 spec has
  *only* leakage content (`requires True`). The translation below adds the functional fact
  that its proof establishes along the way.
* **Not ported:** `ct.v`'s `password_checker` (`stackalloc 8`, then `getline` and
  `memequal`). It depends on the `getline` external I/O call and on `memequal` from another
  module, and its spec is about the I/O trace and constant-time leakage. Neither exists in
  C0's `Func.wp`.

## Spec conventions

`Func.wp Γ f_body args m Q X` is the weakest precondition of `f_body` on the argument
tuple `args` (ending in `()`), memory `m`, normal postcondition `Q`, and exit postcondition
`X`. `region a n` is `n` bytes at `a` with arbitrary contents. `bytes a bs` is concrete
bytes. `cell (t := i64) a v` (= `cell64 a v`) is one 64-bit little-endian word.
`array (t := i64) a vs` is consecutive words. `⋆` is the separating conjunction.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.FrameCalc.Bedrock2.StackAlloc

open LeanQbe.T LeanQbe.T.Frontend.C0

run_cmd LeanQbe.T.Frontend.C0.elabC0Module (some `b2stackalloc) (forceExpose := true) "
void stacktrivial(u8 *t) {
}

(u64, u64) stacknondet(u8 *t) {
  u64 a = (u64)*(u32 *)t >> 8ULL;
  *t = (u8)42ULL;
  u64 b = (u64)*(u32 *)t >> 8ULL;
  return (a, b);
}

(u64, u64) stackdisj(u64 a, u64 b) {
  return (a, b);
}

void swap(u64 *a, u64 *b) {
  u64 t = *b;
  *b = *a;
  *a = t;
}

(u64, u64) stackswap(u64 a, u64 b, u64 *x, u64 *y) {
  *x = a;
  *y = b;
  swap(y, x);
  a = *x;
  b = *y;
  return (b, a);
}

void indirect_add(u64 *a, u64 *b, u64 *c) {
  *a = *b + *c;
}

void indirect_add_three_s(u64 *out, u64 *a, u64 *b, u64 *c, u64 *v) {
  indirect_add(v, a, b);
  indirect_add(out, v, c);
}
"

/-! ## Specs (doc comments only; no proofs yet) -/

/-! ### `stacktrivial`

**`stacktrivial`**: `func! { stackalloc 4 as t; /*skip*/ }`.

Bedrock2 spec:
```
forall k t m, call functions "stacktrivial" k t m []
  (fun k' t' m' rets => rets = [] /\ m' = m /\ t' = t)
```
Translated (scratch `t`, untouched):
```
∀ (t : BitVec 64) R m, (region t 4 ⋆ R) m → Q () m →
  Func.wp Γ stacktrivial_body (t, ()) m Q X
```
No loop. -/
#check @stacktrivial_body

/-! ### `stacknondet`

**`stacknondet`**: `stackalloc 4 as t; a = load4(t) >> 8; store1(t, 42); b = load4(t) >> 8`.
It checks that uninitialized `stackalloc` memory reads consistently: `store1` changes only
byte 0, and `>> 8` discards it.

Bedrock2 spec:
```
forall m t k, call functions "stacknondet" k t m []
  (fun k' t' m' rets => exists a b, rets = [a; b] /\ a = b /\ m' = m /\ t' = t)
```
Translated (`m' = m` becomes "frame unchanged, scratch has some contents"):
```
∀ (t : BitVec 64) R m, (region t 4 ⋆ R) m →
  (∀ a b m', a = b → (region t 4 ⋆ R) m' → Q (a, b, ()) m') →
  Func.wp Γ stacknondet_body (t, ()) m Q X
```
Sharper intermediate fact for framecalc: from `bytes t [b0, b1, b2, b3]`, both reads give
`b1 + 2^8*b2 + 2^16*b3` and the final state is `bytes t [42, b1, b2, b3]`. No loop. -/
#check @stacknondet_body

/-! ### `stackdisj`

**`stackdisj`**: `stackalloc 4 as a; stackalloc 4 as b; /*skip*/`, returning `(a, b)`.

Bedrock2 spec:
```
forall m t k, call functions "stackdisj" k t m []
  (fun k' t' m' rets => exists a b, rets = [a; b] /\ a <> b /\ m' = m /\ t' = t)
```
Translated (the disjointness that `stackalloc` provides is now in the precondition):
```
∀ (a b : BitVec 64) R m, (region a 4 ⋆ region b 4 ⋆ R) m →
  (a ≠ b → Q (a, b, ()) m) →
  Func.wp Γ stackdisj_body (a, b, ()) m Q X
```
Proving the side condition `a ≠ b` from `region a 4 ⋆ region b 4` is a small framecalc lemma:
two non-empty separated regions have different base addresses. No loop. -/
#check @stackdisj_body

/-! ### `swap`

**`swap`**, from `swap.v` (callee of `stackswap`):
`t = load(b); store(b, load(a)); store(a, t)`.

Bedrock2 spec:
```
fnspec! exists f, "swap" a_addr b_addr / a b R,
{ requires k t m := m =* scalar a_addr a * scalar b_addr b * R;
  ensures K T M := M =* scalar a_addr b * scalar b_addr a * R /\ T = t /\ K = f a_addr b_addr ++ k }
```
Translated:
```
∀ (pa pb a b : BitVec 64) R m, (cell (t := i64) pa a ⋆ cell (t := i64) pb b ⋆ R) m →
  (∀ m', (cell (t := i64) pa b ⋆ cell (t := i64) pb a ⋆ R) m' → Q () m') →
  Func.wp Γ swap_body (pa, pb, ()) m Q X
```
No loop. -/
#check @swap_body

/-! ### `stackswap`

**`stackswap`**: `func! (a, b) ~> (b, a) { stackalloc 4 as x; store(x, a); stackalloc 4 as y;
store(y, b); swap(y, x); a = load(x); b = load(y) }`.

Bedrock2 spec (leakage only):
```
fnspec! exists f, "stackswap" a b ~> B A,
  { requires k t m := True; ensures k' t' m' := k' = f k ++ k }
```
Translated (leakage dropped, plus the functional fact: after `swap`, `x` holds `b` and `y`
holds `a`, so `a := b`, `b := a`, and the output `(b, a)` is the *original* `(a, b)`):
```
∀ (a b x y : BitVec 64) R m, (region x 8 ⋆ region y 8 ⋆ R) m →
  (∀ m', (region x 8 ⋆ region y 8 ⋆ R) m' → Q (a, b, ()) m') →
  Func.wp Γ stackswap_body (a, b, x, y, ()) m Q X
```
under `hSwap : ∀ args m Q X, swapSpec args m Q X → Γ "swap" [i64, i64] [] args m Q X`.
The proof turns `region x 8` into `cell (t := i64) x a` after the first store, and
similarly for `y`. Then it calls `swap` with frame `R` and reads the swapped cells. No
loop. -/
#check @stackswap_body

/-! ### `indirect_add`

**`indirect_add`**, from `indirect_add.v`: `store(a, load(b) + load(c))`.

Bedrock2 spec (three *overlapping* views, so `a`, `b`, `c` may alias):
```
fnspec! "indirect_add" a b c / va Ra vb Rb vc Rc,
{ requires t m := m =* scalar a va * Ra /\ m =* scalar b vb * Rb /\ m =* scalar c vc * Rc;
  ensures t' m' := t = t' /\ m' =* scalar a (vb + vc) * Ra }
```
Translated:
```
∀ (a b c va vb vc : BitVec 64) Ra Rb Rc m,
  (cell (t := i64) a va ⋆ Ra) m → (cell (t := i64) b vb ⋆ Rb) m → (cell (t := i64) c vc ⋆ Rc) m →
  (∀ m', (cell (t := i64) a (vb + vc) ⋆ Ra) m' → Q () m') →
  Func.wp Γ indirect_add_body (a, b, c, ()) m Q X
```
No loop. -/
#check @indirect_add_body

/-! ### `indirect_add_three_s`

**`indirect_add_three_s`**, from `indirect_add.v`'s `indirect_add_three'`:
`stackalloc 4 as v; indirect_add(v, a, b); indirect_add(out, v, c)`.

Bedrock2 spec:
```
fnspec! "indirect_add_three'" out a b c / vout va vb vc Ra Rb Rc R,
{ requires t m := m =* scalar out vout * R /\ m =* scalar a va * Ra /\
                  m =* scalar b vb * Rb /\ m =* scalar c vc * Rc;
  ensures t' m' := t = t' /\ m' =* scalar out (va + vb + vc) * R }
```
Translated (scratch `v`, separated from the caller's memory `m₀`, on which the four
overlapping views are stated):
```
∀ (out a b c v vout va vb vc : BitVec 64) R Ra Rb Rc m,
  (region v 8 ⋆ (fun m₀ => (cell (t := i64) out vout ⋆ R) m₀ ∧ (cell (t := i64) a va ⋆ Ra) m₀ ∧
                          (cell (t := i64) b vb ⋆ Rb) m₀ ∧ (cell (t := i64) c vc ⋆ Rc) m₀)) m →
  (∀ m', (region v 8 ⋆ cell (t := i64) out (va + vb + vc) ⋆ R) m' → Q () m') →
  Func.wp Γ indirect_add_three_s_body (out, a, b, c, v, ()) m Q X
```
under `hAdd : ∀ args m Q X, indirectAddSpec args m Q X →
  Γ "indirect_add" [i64, i64, i64] [] args m Q X`.
The first call uses the views `v ↦ ?` (from `region v 8`), `a`, and `b`, each framed by
the scratch region. The second call uses `out`, `v ↦ va + vb`, and `c`. No loop. -/
#check @indirect_add_three_s_body

end LeanQbeTest.T.FrameCalc.Bedrock2.StackAlloc
