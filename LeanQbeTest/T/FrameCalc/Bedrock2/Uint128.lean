module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# Bedrock2 `uint128_32` ported to C0

Port of `bedrock2/src/bedrock2Examples/uint128_32.v` (mit-plv/bedrock2): 128-bit addition of two
little-endian arrays of four 32-bit limbs, written as a hand-scheduled straight-line program with
the carries computed by unsigned comparison (`s < a`). Only the program is ported here; the
`uint128_add_ok` proof is not.

## Mapping

| Bedrock2 (`func!`)                  | C0 (`c0_decl! b2u128`)                     |
|-------------------------------------|--------------------------------------------|
| `uint128_add (s, a, b) ~> c`        | `u32 uint128_add(u64 s, u64 a, u64 b)`     |

## Deviations

* **Address width.** Bedrock2 instantiates `word := bits 32`, so pointers are 32-bit words.
  C0 memory is `Mem 64`, so the three pointer arguments are `u64` byte addresses. Every *data*
  value (limbs, partial sums, carries, and the result `c`) stays `u32`, as in the source.
* **Pointers as integers.** Bedrock2 addresses are plain words and the program bumps them with
  `a = a+$4`. The port keeps this literally: the arguments are `u64` byte addresses, bumped by
  `4ULL`, and `load4(p)` / `store4(p, v)` become `*(u32 *)p` / `*(u32 *)p = v`.
* **Carry bits.** Bedrock2's `x < y` yields the word `0` or `1`. In C0, `<` is `bool`, so each
  carry is `(u32)(x < y)`. The comparison-based carries are kept and not replaced by
  `c0_addc64` / `C0_TIE2`: the frontend only provides the 64-bit `c0_addc64`, and this program
  works on 32-bit limbs. Keeping the comparisons also keeps the source's
  `ltu_as_carry` reasoning.
* **Declarations.** C0 requires each local to be declared with an initialiser, so the first
  assignment of each Bedrock2 variable becomes `u32 x = …;` and later ones are plain
  assignments (`s1`, `s2`, `s3`, `c2`, `c3`, `c`, and the pointers are reassigned, as in the
  source). The statement order follows the source's interleaving exactly.
* **Return.** `~> c` becomes `return c;` at the end.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.FrameCalc.Bedrock2.Uint128

open LeanQbe.T LeanQbe.T.Frontend.C0

run_cmd LeanQbe.T.Frontend.C0.elabC0Module (some `b2u128) (forceExpose := true) "
u32 uint128_add(u64 s, u64 a, u64 b) {
  u32 a0 = *(u32 *)a; a = a + 4ULL;
  u32 b0 = *(u32 *)b; b = b + 4ULL;
  u32 s0 = a0 + b0;
  u32 a1 = *(u32 *)a; a = a + 4ULL;
  u32 b1 = *(u32 *)b; b = b + 4ULL;
  u32 c1 = (u32)(s0 < a0);
  u32 s1 = a1 + b1;
  u32 a2 = *(u32 *)a;
  u32 c2 = (u32)(s1 < a1);
  s1 = c1 + s1;
  a = a + 4ULL;
  u32 c2p = (u32)(s1 < c1);
  u32 b2 = *(u32 *)b; b = b + 4ULL;
  c2 = c2 + c2p;
  u32 s2 = a2 + b2;
  u32 a3 = *(u32 *)a;
  u32 b3 = *(u32 *)b;
  u32 c3 = (u32)(s2 < a2);
  s2 = c2 + s2;
  *(u32 *)s = s0; s = s + 4ULL;
  u32 c3p = (u32)(s2 < c2);
  c3 = c3 + c3p;
  u32 s3 = a3 + b3;
  *(u32 *)s = s1; s = s + 4ULL;
  u32 c = (u32)(s3 < a3);
  s3 = c3 + s3;
  *(u32 *)s = s2; s = s + 4ULL;
  u32 c4p = (u32)(s3 < c3);
  *(u32 *)s = s3;
  c = c + c4p;
  return c;
}
"

/-!
## Spec

`eval : List (BitVec 32) → Nat := List.foldr (fun a s => a.toNat + 2^32 * s) 0`, the
little-endian value of a limb list, as Bedrock2's `eval`.
-/

/-- **`uint128_add`** (Bedrock2 `spec_of_uint128_add`).

Bedrock2:
```
fnspec! "uint128_add" ps pa pb / a b s R ~> c,
{ requires t m := m =*> array32 pa a /\ length a = 4 /\
                  m =*> array32 pb b /\ length b = 4 /\
                  m =*  array32 ps s * R /\ length s = 4;
  ensures T M := exists s, M =* array32 ps s * R /\ length s = 4 /\
                 T = t /\ 2^128*c + eval s = eval a + eval b }
```

Translated, for `ps pa pb : BitVec 64`, `a b s : List (BitVec 32)` of length 4, and frames
`Ra Rb R : Mem 64 → Prop`:
```
(array (t := i32) pa a ⋆ Ra) m → (array (t := i32) pb b ⋆ Rb) m →
(array (t := i32) ps s ⋆ R) m →
(∀ c s' m', s'.length = 4 → (array (t := i32) ps s' ⋆ R) m' →
   2^128 * c.toNat + eval s' = eval a + eval b → Q (c, ()) m') →
Func.wp Γ uint128_add_body (ps, pa, pb, ()) m Q X
```
The three footprints are asserted *separately* (Bedrock2's `=*>`). This is deliberate: `pa`,
`pb` and `ps` may alias, which is sound because every load comes before the first store.
Bedrock2's trace equation `T = t` has no counterpart here (C0 functions have no I/O trace);
`X` is the exit postcondition and is not used. -/
add_decl_doc uint128_add_body

#check @uint128_add_body

end LeanQbeTest.T.FrameCalc.Bedrock2.Uint128
