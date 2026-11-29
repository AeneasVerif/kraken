module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Bedrock2 `FlatConstMem.v`, ported to C0

Source: a Bedrock2 test file `FlatConstMem.v` (stand-alone; it imports `bedrock2.Syntax`,
`bedrock2.NotationsCustomEntry`, `bedrock2.FE310CSemantics`, and proves `silly1_ok`). It defines one
`func!`, `silly1`, which does constant-offset 4-byte loads and an *overlapping, unaligned* 4-byte
store inside a 32-byte buffer. Its point is the frame calculation: carving 4-byte subranges out of
one `map.of_list_word_at a bs` (i.e. `bytes a bs`), and repacking after the store.

```
Definition silly1 := func! (a) ~> c {
  b = load4(a + $16);
  store4(a + $14, b);
  c = load4(a + $16)
}.
```

## Mapping

| Bedrock2 function | C0 function | Signature                 |
|-------------------|-------------|---------------------------|
| `silly1`          | `silly1`    | `u64 silly1(u8 *a)`       |

## Deviations

* **Word width.** `FlatConstMem.v` uses 32-bit words (`word := bits 32`); LeanQbe words are
  64-bit, so the Bedrock2 word variables `b` and `c` and the return value become `u64`. The
  argument `a` becomes `u8 *` (byte pointer) because the Bedrock2 spec describes it as the base of
  a byte list; C0 pointer arithmetic on `u8 *` is then byte arithmetic, exactly like Bedrock2's
  `a + $16` on addresses.
* **`load4` / `store4`.** `load4(e)` becomes `(u64)*(u32 *)(e)`: a 4-byte little-endian load
  zero-extended to a word, as in Bedrock2. `store4(e, b)` becomes `*(u32 *)(e) = (u32)b`: the word
  is truncated to its low 4 bytes, as in Bedrock2.
* **Address arithmetic wrap-around.** Bedrock2 adds mod `2^32`, C0 mod `2^64`. This makes no
  difference here: the 32-byte buffer is assumed mapped, so `a + 16` and `a + 14` do not wrap.
* **Alignment.** The store at `a + 14` is unaligned. Bedrock2 has no alignment requirement and
  neither does C0 / LeanQbe memory (byte-addressed `Mem 64`), so the port does not change it.
* Bedrock2 `func!` returns through the named output `c`; C0 uses `return c;`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FrameCalc.Bedrock2.FlatConstMem

open LeanQbe.T LeanQbe.T.Frontend.C0

c0_decl! flatconstmem "
u64 silly1(u8 *a) {
  u64 b = (u64)*(u32 *)(a + 16ULL);
  *(u32 *)(a + 14ULL) = (u32)b;
  u64 c = (u64)*(u32 *)(a + 16ULL);
  return c;
}
"

/-!
## `silly1`

Bedrock2 spec (`spec_of_silly1`):
```
forall t m a bs R, Z.of_nat (length bs) = 32 ->
  (sep (map.of_list_word_at a bs) R) m ->
  WeakestPrecondition.call functions "silly1" t m [a] (fun T M rets => True).
```

Translated (`map.of_list_word_at a bs` is `bytes a bs`):
```
∀ (Γ : Env) (X : XPost) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64),
  bs.length = 32 →
  (bytes a bs ⋆ R) m →
  Func.wp Γ silly1_body (a, ()) m (fun _ _ => True) X
```

The Bedrock2 postcondition is `True`, so it only proves memory safety: all three 4-byte accesses
(`[a+16, a+20)`, `[a+14, a+18)`, `[a+16, a+20)`) lie inside the 32 owned bytes.

Intended stronger spec (the functional result; not in the Bedrock2 file). Write
`bs[i]` for the bytes and `le4 x y z w = x ||| y <<< 8 ||| z <<< 16 ||| w <<< 24` as a `u64`.
The store copies `bs[16..20)` to `a + 14`, so bytes 16 and 17 become `bs[18]`, `bs[19]`:
```
  Func.wp Γ silly1_body (a, ()) m
    (fun (c, ()) m' =>
      c = le4 bs[18] bs[19] bs[18] bs[19] ∧
      (bytes a (bs.take 14 ++ [bs[16], bs[17], bs[18], bs[19]] ++ bs.drop 18) ⋆ R) m') X
```
-/
#check @silly1_body

end LeanQbeTest.T.FrameCalc.Bedrock2.FlatConstMem
