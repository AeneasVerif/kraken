module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Bedrock2 `bsearch.v`, ported to C0

Source: `bedrock2/src/bedrock2Examples/bsearch.v` in `mit-plv/bedrock2` (master). That file only
contains the spec and proof (`spec_of_bsearch`, `bsearch_ok`); the program itself is
`Definition bsearch := Demos.bsearch`, from `bedrock2/src/bedrock2Examples/Demos.v`:

```
Definition bsearch := func! (left, right, target) ~> left {
  while (right - left) {
    mid = left + (((right-left) >> $4) << $3);
    if (load(mid) < target) {
      left = mid + $8
    } else {
      right = mid
    };
    coq:(cmd.unset "mid")
  }
}.
```

## Mapping

| Bedrock2 function | C0 function | Signature                                     |
|-------------------|-------------|-----------------------------------------------|
| `bsearch`         | `bsearch`   | `u64 bsearch(u64 left, u64 right, u64 target)` |

Bedrock2 spec used: `spec_of_bsearch` (`bsearch.v`); loop invariant: the `tailrec` instance in
`bsearch_ok`.

## Deviations

* **Words.** Bedrock2 words (`BasicC64Semantics`, 64-bit) become `u64`. `left`, `right` and `mid`
  stay untyped words (not `u64 *`), so the address arithmetic `mid + $8` and the shift-based
  midpoint are byte arithmetic exactly as in Bedrock2; `load(mid)` (a word load) becomes
  `*(u64 *)mid`.
* **Comparison.** Bedrock2 `<` on words is unsigned (`ltu`); C0 `<` on `u64` is unsigned too.
* **Loop condition.** `while (right - left)` is kept verbatim: C0, like Bedrock2, treats a nonzero
  word as true.
* **`cmd.unset "mid"`.** Bedrock2 removes `mid` from the locals at the end of each iteration (so
  the loop invariant does not mention it). C0 has no `unset`; instead `mid` is declared inside the
  loop body, so its scope ends with the iteration, which has the same effect.
* **Return.** `func! (…) ~> left` returns the final value of the local `left`; C0 writes
  `return left;` after the loop.
* **Traces.** The Bedrock2 spec states `t = t'` (I/O trace unchanged). LeanQbe's `Func.wp` has no
  trace, so that conjunct is dropped (the function does no I/O).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FrameCalc.Bedrock2.Bsearch

open LeanQbe.T LeanQbe.T.Frontend.C0

c0_decl! bsearchmod "
u64 bsearch(u64 left, u64 right, u64 target) {
  while (right - left) {
    u64 mid = left + (((right - left) >> 4ULL) << 3ULL);
    if (*(u64 *)mid < target) {
      left = mid + 8ULL;
    } else {
      right = mid;
    }
  }
  return left;
}
"

/-!
## `bsearch`

`u64 bsearch(u64 left, u64 right, u64 target)`: binary search over the sorted `u64` array
`[left, right)`, returning the address of the first element that is `≥ target` (lower bound).

**Bedrock2 spec (`spec_of_bsearch`), translated.**

* *requires*: `(array (t := i64) left xs ⋆ R) m` and `(right - left).toNat = 8 * xs.length`
  (Bedrock2: `sep (array scalar 8 left xs) R m` and `\_ (right ^- left) = 8 * length xs`).
* *ensures*: the array is unchanged and one word is returned; the Bedrock2 functional part is the
  placeholder `(*sorted*) False -> True`, i.e. *no* claim about the result.

```
∀ (Γ : Env) (X : XPost) (left right target : BitVec 64) (xs : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64),
  (array (t := i64) left xs ⋆ R) m →
  (right - left).toNat = 8 * xs.length →
  Func.wp Γ bsearch_body (left, right, target, ()) m
    (fun (_i, ()) m' => (array (t := i64) left xs ⋆ R) m') X
```

A natural strengthening (not in the Bedrock2 file): if `xs` is sorted (unsigned), the result is
`left + 8 * k` with `k ≤ xs.length`, `∀ j < k, xs[j] < target` and `∀ j, k ≤ j → target ≤ xs[j]`.

**Loop invariant (Bedrock2 `tailrec` in `bsearch_ok`).** Bedrock2 uses a *framed* invariant:
ghosts `xs` and `R` are re-chosen each iteration, measure `l := xs.length` decreasing under `<`.

* pre of an iteration (current `left`, `right`):
  `(array (t := i64) left xs ⋆ R) m ∧ (right - left).toNat = 8 * xs.length ∧ xs.length = l`;
  when the loop continues with the upper or lower half, the other half (and `xs[mid]` in the
  `left = mid + 8` case) moves into `R` (via `array_address_inbounds`).
* post of the remaining loop: `t' = t ∧ (array (t := i64) left xs ⋆ R) m'` for *that* iteration's
  `left`, `xs`, `R`.

Equivalent unframed invariant (no stores, so the whole array stays put), for a loop rule with a
fixed footprint: with `left₀`, `xs` the inputs,
`∃ i j, left = left₀ + 8 * i ∧ right = left₀ + 8 * j ∧ i ≤ j ≤ xs.length ∧
  (array (t := i64) left₀ xs ⋆ R) m`, measure `j - i` (the C0 `mid` is
`left₀ + 8 * (i + (j - i) / 2)`, in bounds whenever `i < j`).
-/

#check @bsearch_body

end LeanQbeTest.T.FrameCalc.Bedrock2.Bsearch
