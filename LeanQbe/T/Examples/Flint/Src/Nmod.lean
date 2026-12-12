/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.UlongExtras
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT `nmod` Core in Extended C0 (`Flint/Src/Nmod.lean`)

High-fidelity port of upstream FLINT 3 `src/nmod/`:
* `nmod_init(nmod_t *mod, ulong n)`
* `nmod_add(ulong a, ulong b, const nmod_t *mod)`
* `nmod_sub(ulong a, ulong b, const nmod_t *mod)`
* `nmod_neg(ulong a, const nmod_t *mod)`
* `nmod_mul(ulong a, ulong b, const nmod_t *mod)`
* `nmod_pow_ui(ulong a, ulong exp, const nmod_t *mod)`
* `nmod_inv(ulong a, const nmod_t *mod)`
* `nmod_div(ulong a, ulong b, const nmod_t *mod)`

Intentional deviation (documented in `docs/verified_cas_roadmap.md`): `const nmod_t *mod` is passed
by pointer rather than 24-byte by-value struct to respect Extended C0's verified 6-GPR ABI.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Nmod

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! nmodCore "
#include \"flint_types.h\"

extern ulong n_preinvert_limb_prenorm(ulong d);
extern ulong n_mulmod2_preinv_norm(ulong a, ulong b, ulong n, ulong ninv, ulong norm);
extern ulong n_powmod2_ui_preinv_norm(ulong a, ulong exp, ulong n, ulong ninv, ulong norm);
extern ulong n_gcdinv(ulong *s, ulong x, ulong y);

/* Upstream src/nmod.h nmod_init: initialize nmod_t for n >= 1. */
void nmod_init(nmod_t *mod, ulong n) {
  ulong norm = c0_clz64(n);
  mod->n = n;
  mod->ninv = n_preinvert_limb_prenorm(n << norm);
  mod->norm = norm;
}

/* Upstream src/nmod.h _nmod_add / nmod_add: overflow-free (a + b) % mod->n for a, b < n. */
// -- intentional deviation: takes const nmod_t *mod by pointer (C0 6-GPR scalar ABI).
ulong nmod_add(ulong a, ulong b, const nmod_t *mod) {
  ulong n = mod->n;
  ulong neg_b = n - b;
  return (a >= neg_b) ? (a - neg_b) : (a + b);
}

/* Upstream src/nmod.h _nmod_sub / nmod_sub: overflow-free (a - b) % mod->n for a, b < n. */
// -- intentional deviation: takes const nmod_t *mod by pointer (C0 6-GPR scalar ABI).
ulong nmod_sub(ulong a, ulong b, const nmod_t *mod) {
  ulong n = mod->n;
  return (a >= b) ? (a - b) : (a + (n - b));
}

/* Upstream src/nmod.h nmod_neg: (-a) % mod->n for a < n. */
// -- intentional deviation: takes const nmod_t *mod by pointer (C0 6-GPR scalar ABI).
ulong nmod_neg(ulong a, const nmod_t *mod) {
  return (a == 0ULL) ? 0ULL : (mod->n - a);
}

/* Upstream src/nmod.h nmod_mul: (a * b) % mod->n for a, b < n via preinv. */
// -- intentional deviation: takes const nmod_t *mod by pointer (C0 6-GPR scalar ABI).
ulong nmod_mul(ulong a, ulong b, const nmod_t *mod) {
  return n_mulmod2_preinv_norm(a, b, mod->n, mod->ninv, mod->norm);
}

/* Upstream src/nmod.h nmod_pow_ui: a^exp % mod->n for a < n. */
// -- intentional deviation: takes const nmod_t *mod by pointer (C0 6-GPR scalar ABI).
ulong nmod_pow_ui(ulong a, ulong exp, const nmod_t *mod) {
  return n_powmod2_ui_preinv_norm(a, exp, mod->n, mod->ninv, mod->norm);
}

/* Upstream src/nmod/inv.c: modular inverse a^{-1} mod n (writes 0 if non-invertible). */
// -- intentional deviation: returns 0 instead of flint_throw when gcd(a, n) != 1 (0-exit C0),
// -- and takes scratch slot *inv_out rather than stack-local &s (zero stack arrays/alloca).
ulong nmod_inv_checked(ulong *inv_out, ulong a, const nmod_t *mod) {
  ulong n = mod->n;
  ulong g = n_gcdinv(inv_out, a, n);
  if (g != 1ULL) {
    *inv_out = 0ULL;
    return 0ULL;
  }
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Flint.Src.Nmod
