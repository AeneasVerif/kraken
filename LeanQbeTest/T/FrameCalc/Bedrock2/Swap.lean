module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Bedrock2 `swap.v`, ported to C0

Source: `bedrock2/src/bedrock2Examples/swap.v` in `mit-plv/bedrock2` (master), the standard
small example of modular verification: `swap_swap` is proved from the *spec* of `swap`, not from
its body.

```
Definition swap := func! (a, b) {
  t = load(b);
  store(b, load(a));
  store(a, t)
}.

Definition bad_swap := func! (a, b) {
  store(b, load(a));
  store(a, load(b))
}.

Definition swap_swap := func! (a, b) {
  swap(a, b);
  swap(a, b)
}.
```

## Mapping

| Bedrock2 function | C0 function | Signature                          |
|-------------------|-------------|------------------------------------|
| `swap`            | `swap`      | `void swap(u64 *a, u64 *b)`        |
| `bad_swap`        | `bad_swap`  | `void bad_swap(u64 *a, u64 *b)`    |
| `swap_swap`       | `swap_swap` | `void swap_swap(u64 *a, u64 *b)`   |

Bedrock2 specs used: `spec_of_swap`, `spec_of_bad_swap` (whose proof is `Abort`ed: it is false),
`spec_of_swap_same` (an alternative spec of `swap` for `a_addr = b_addr`), and `spec_of_swap_swap`.

## Deviations

* **Word width.** `swap.v` uses 32-bit words (`word := bits 32`, `scalar` is a 4-byte cell);
  LeanQbe words are 64-bit, so `load` / `store` (word accesses) become `u64` accesses and
  `scalar p v` becomes `cell64 p v`.
* **Typed pointers.** Bedrock2 arguments are untyped words; here they are `u64 *` so that `*a` is a
  word load / store. This changes no behaviour (pointers are 64-bit values in C0).
* **Nested load in `store`.** Bedrock2 `store(b, load(a))` becomes `*b = *a;`; C0 evaluates the
  load before the store, like Bedrock2.
* **Traces.** Bedrock2 specs also state `T = t` (the I/O trace is unchanged) and, for the leakage
  semantics, `K = f a_addr b_addr ++ k` (a leakage trace that depends only on the addresses).
  LeanQbe's `Func.wp` has no I/O or leakage trace, so these conjuncts have no counterpart and are
  dropped. (No function here does I/O, so `T = t` holds trivially.)
* **Calls.** `swap_swap` calls `swap` as a C0 statement call `swap(a, b);`. In proofs, it is
  verified against an environment `Γ` that provides `swap`'s spec (as `Env.ofTable` /
  `c0_call` do in `LeanQbeTest/T/C0StepTest.lean`), mirroring Bedrock2's modular proof.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FrameCalc.Bedrock2.Swap

open LeanQbe.T LeanQbe.T.Frontend.C0

c0_decl! swapmod "
void swap(u64 *a, u64 *b) {
  u64 t = *b;
  *b = *a;
  *a = t;
}

void bad_swap(u64 *a, u64 *b) {
  *b = *a;
  *a = *b;
}

void swap_swap(u64 *a, u64 *b) {
  swap(a, b);
  swap(a, b);
}
"

/-!
## `swap`

Bedrock2 spec (`spec_of_swap`):
```
fnspec! exists f, "swap" a_addr b_addr / a b R,
{ requires k t m := m =* scalar a_addr a * scalar b_addr b * R;
  ensures K T M :=  M =* scalar a_addr b * scalar b_addr a * R /\ T = t /\
                      K = f a_addr b_addr ++ k }.
```

Translated (trace conjuncts dropped, see the module docstring):
```
∀ (Γ : Env) (X : XPost) (pa pb va vb : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []),
  (cell64 pa va ⋆ cell64 pb vb ⋆ R) m →
  (∀ m', (cell64 pa vb ⋆ cell64 pb va ⋆ R) m' → Q () m') →
  Func.wp Γ swap_body (pa, pb, ()) m Q X
```

Alternative spec (`spec_of_swap_same`, aliased pointers): `swap` is the identity when both
arguments are the same address:
```
  pb = pa →
  (cell64 pa va ⋆ R) m →
  (∀ m', (cell64 pa va ⋆ R) m' → Q () m') →
  Func.wp Γ swap_body (pa, pb, ()) m Q X
```
-/
#check @swap_body

/-!
## `bad_swap`

Bedrock2 states the *same* spec as `swap` (`spec_of_bad_swap`), and the proof attempt ends in
`Abort`: after `*b = *a`, both cells hold `va`, so `*a = *b` stores `va` back into `a`.

Spec it does **not** meet (negative test; same statement as `swap`'s, with `bad_swap_body`):
```
  (cell64 pa va ⋆ cell64 pb vb ⋆ R) m →
  (∀ m', (cell64 pa vb ⋆ cell64 pb va ⋆ R) m' → Q () m') →
  Func.wp Γ bad_swap_body (pa, pb, ()) m Q X          -- false in general (va ≠ vb)
```

Spec it does meet (the true behaviour):
```
  (cell64 pa va ⋆ cell64 pb vb ⋆ R) m →
  (∀ m', (cell64 pa va ⋆ cell64 pb va ⋆ R) m' → Q () m') →
  Func.wp Γ bad_swap_body (pa, pb, ()) m Q X
```
-/
#check @bad_swap_body

/-!
## `swap_swap`

Bedrock2 spec (`spec_of_swap_swap`):
```
fnspec! "swap_swap" a_addr b_addr / a b R,
{ requires k t m := m =* scalar a_addr a * scalar b_addr b * R;
  ensures K T M :=  M =* scalar a_addr a * scalar b_addr b * R /\ T = t }.
```

Translated. The proof uses only `swap`'s spec, through the environment `Γ` (`SwapSpec` stands for
`swap`'s translated spec above, as a `Spec [i64, i64] []`):
```
∀ (Γ : Env) (X : XPost),
  (∀ args m Q X, SwapSpec args m Q X → Γ "swap" [i64, i64] [] args m Q X) →
  ∀ (pa pb va vb : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []),
    (cell64 pa va ⋆ cell64 pb vb ⋆ R) m →
    (∀ m', (cell64 pa va ⋆ cell64 pb vb ⋆ R) m' → Q () m') →
    Func.wp Γ swap_swap_body (pa, pb, ()) m Q X
```
-/
#check @swap_swap_body

end LeanQbeTest.T.FrameCalc.Bedrock2.Swap
