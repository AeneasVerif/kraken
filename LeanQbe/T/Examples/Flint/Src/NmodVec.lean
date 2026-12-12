/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.UlongExtras
public import LeanQbe.T.Examples.Flint.Src.Nmod
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT `nmod_vec` Core & 6-Arg Native/FastInterp Driver (`Flint/Src/NmodVec.lean`)

High-fidelity port of upstream FLINT 3 `src/nmod_vec/`:
* `_nmod_vec_add(ulong *res, const ulong *vec1, const ulong *vec2, ulong len, const nmod_t *mod)`
* `_nmod_vec_sub(ulong *res, const ulong *vec1, const ulong *vec2, ulong len, const nmod_t *mod)`
* `_nmod_vec_neg(ulong *res, const ulong *vec, ulong len, const nmod_t *mod)`
* `_nmod_vec_scalar_mul_nmod(ulong *res, const ulong *vec, ulong len, ulong c, const nmod_t *mod)`
* `_nmod_vec_scalar_mul_nmod_shoup(ulong *res, const ulong *vec, ulong len, ulong c,
   const nmod_t *mod)`
* `_nmod_vec_dot(const ulong *vec1, const ulong *vec2, ulong len, const nmod_t *mod)` (exact
  192-bit 3-limb delayed-reduction accumulator matching upstream `_nmod_vec_dot`)
* `flint_nmod_exec`: canonical 6-arg base-0 `NativeProc` / `FastInterp` driver exposing all core
  operations (`POW`, `GCDINV`, `VEC_DOT`, `VEC_ADD`, `VEC_SHOUP`) on aligned `u64` byte buffers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.NmodVec

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.UlongExtras
open LeanQbe.T.Examples.Flint.Src.Nmod

@[expose] public section

flint_c0! nmodVec "
#include \"flint_types.h\"

extern ulong n_mod2_preinv_norm(ulong a, ulong n, ulong ninv, ulong norm);
extern ulong n_ll_mod_preinv_norm(ulong a_hi, ulong a_lo, ulong n, ulong ninv, ulong norm);
extern ulong n_mulmod2_preinv_norm(ulong a, ulong b, ulong n, ulong ninv, ulong norm);
extern ulong n_mulmod_precomp_shoup_preinv(ulong w, ulong n, ulong ninv, ulong norm);
extern ulong n_mulmod_shoup(ulong w, ulong t, ulong w_precomp, ulong n);
extern ulong n_gcdinv(ulong *s, ulong x, ulong y);
extern void nmod_init(nmod_t *mod, ulong n);
extern ulong nmod_add(ulong a, ulong b, const nmod_t *mod);
extern ulong nmod_sub(ulong a, ulong b, const nmod_t *mod);
extern ulong nmod_neg(ulong a, const nmod_t *mod);
extern ulong nmod_pow_ui(ulong a, ulong exp, const nmod_t *mod);

/* Upstream src/nmod_vec/add.c: res[i] = (vec1[i] + vec2[i]) % n. */
void _nmod_vec_add(ulong *res, const ulong *vec1, const ulong *vec2,
                   ulong len, const nmod_t *mod) {
  ulong n = mod->n;
  ulong i = 0ULL;
  while (i < len) {
    ulong a = vec1[i];
    ulong b = vec2[i];
    ulong neg_b = n - b;
    res[i] = (a >= neg_b) ? (a - neg_b) : (a + b);
    i = i + 1ULL;
  }
}

/* Upstream src/nmod_vec/sub.c: res[i] = (vec1[i] - vec2[i]) % n. */
void _nmod_vec_sub(ulong *res, const ulong *vec1, const ulong *vec2,
                   ulong len, const nmod_t *mod) {
  ulong n = mod->n;
  ulong i = 0ULL;
  while (i < len) {
    ulong a = vec1[i];
    ulong b = vec2[i];
    res[i] = (a >= b) ? (a - b) : (a + (n - b));
    i = i + 1ULL;
  }
}

/* Upstream src/nmod_vec/neg.c: res[i] = (-vec[i]) % n. */
void _nmod_vec_neg(ulong *res, const ulong *vec, ulong len, const nmod_t *mod) {
  ulong n = mod->n;
  ulong i = 0ULL;
  while (i < len) {
    ulong a = vec[i];
    res[i] = (a == 0ULL) ? 0ULL : (n - a);
    i = i + 1ULL;
  }
}

/* Upstream src/nmod_vec/scalar_mul_nmod.c: res[i] = (vec[i] * c) % n via preinv. */
void _nmod_vec_scalar_mul_nmod(ulong *res, const ulong *vec, ulong len,
                               ulong c, const nmod_t *mod) {
  ulong n = mod->n;
  ulong ninv = mod->ninv;
  ulong norm = mod->norm;
  ulong i = 0ULL;
  while (i < len) {
    res[i] = n_mulmod2_preinv_norm(vec[i], c, n, ninv, norm);
    i = i + 1ULL;
  }
}

/* Upstream src/nmod_vec/scalar_mul_nmod_shoup.c: res[i] = (vec[i] * c) % n via Shoup. */
void _nmod_vec_scalar_mul_nmod_shoup(ulong *res, const ulong *vec, ulong len,
                                     ulong c, const nmod_t *mod) {
  ulong n = mod->n;
  ulong c_pre = n_mulmod_precomp_shoup_preinv(c, n, mod->ninv, mod->norm);
  ulong i = 0ULL;
  while (i < len) {
    res[i] = n_mulmod_shoup(c, vec[i], c_pre, n);
    i = i + 1ULL;
  }
}

/* Upstream src/nmod_vec/dot.c: 3-limb 192-bit delayed-reduction dot product (mod n). */
ulong _nmod_vec_dot(const ulong *vec1, const ulong *vec2, ulong len, const nmod_t *mod) {
  ulong s0 = 0ULL;
  ulong s1 = 0ULL;
  ulong s2 = 0ULL;
  ulong i = 0ULL;
  while (i < len) {
    ulong plo = 0ULL;
    ulong phi = 0ULL;
    C0_TIE2(plo, phi, c0_umul128(vec1[i], vec2[i]));
    ulong t0 = 0ULL;
    bool c0 = false;
    C0_TIE2(t0, c0, c0_addc64(s0, plo, false));
    ulong t1 = 0ULL;
    bool c1 = false;
    C0_TIE2(t1, c1, c0_addc64(s1, phi, c0));
    s0 = t0;
    s1 = t1;
    s2 = s2 + (c1 ? 1ULL : 0ULL);
    i = i + 1ULL;
  }
  ulong n = mod->n;
  ulong ninv = mod->ninv;
  ulong norm = mod->norm;
  ulong r2 = n_mod2_preinv_norm(s2, n, ninv, norm);
  ulong r1 = n_ll_mod_preinv_norm(r2, s1, n, ninv, norm);
  return n_ll_mod_preinv_norm(r1, s0, n, ninv, norm);
}

/* Helper: verify every element of vec[0..len) is strictly less than n. */
ulong flint_vec_lt(const ulong *vec, ulong len, ulong n) {
  ulong i = 0ULL;
  while (i < len) {
    if (vec[i] >= n) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Canonical 6-arg base-0 NativeProc / FastInterp entrypoint (out_buf tail holds nmod_t). */
ulong flint_nmod_exec(const u8 *in_buf, ulong in_len, const u8 *aux_buf, ulong aux_len,
                      u8 *out_buf, ulong out_len) {
  if ((in_len & 7ULL) != 0ULL || (aux_len & 7ULL) != 0ULL || (out_len & 7ULL) != 0ULL) {
    return 0ULL;
  }
  ulong in_words = in_len >> 3ULL;
  ulong aux_words = aux_len >> 3ULL;
  ulong out_words = out_len >> 3ULL;
  if (in_words < 3ULL || out_words < 4ULL) {
    return 0ULL;
  }
  const ulong *in_w = (const ulong *)in_buf;
  const ulong *aux_w = (const ulong *)aux_buf;
  ulong *out_w = (ulong *)out_buf;
  ulong op = in_w[0ULL];
  ulong n = in_w[1ULL];
  if (n == 0ULL) {
    return 0ULL;
  }
  nmod_t *mod = (nmod_t *)(out_w + (out_words - 3ULL));
  nmod_init(mod, n);
  if (op == FLINT_NMOD_OP_POW) {
    if (in_words < 4ULL) {
      return 0ULL;
    }
    ulong a = in_w[2ULL];
    ulong exp = in_w[3ULL];
    if (a >= n) {
      return 0ULL;
    }
    out_w[0ULL] = nmod_pow_ui(a, exp, mod);
    return 1ULL;
  }
  if (op == FLINT_NMOD_OP_GCDINV) {
    if (out_words < 5ULL) {
      return 0ULL;
    }
    ulong a = in_w[2ULL];
    if (a >= n) {
      return 0ULL;
    }
    ulong g = n_gcdinv(out_w + 1ULL, a, n);
    out_w[0ULL] = g;
    return 1ULL;
  }
  if (op == FLINT_NMOD_OP_VEC_DOT) {
    ulong len = in_w[2ULL];
    if (in_words - 3ULL < len || aux_words < len) {
      return 0ULL;
    }
    const ulong *v1 = in_w + 3ULL;
    if (flint_vec_lt(v1, len, n) == 0ULL || flint_vec_lt(aux_w, len, n) == 0ULL) {
      return 0ULL;
    }
    out_w[0ULL] = _nmod_vec_dot(v1, aux_w, len, mod);
    return 1ULL;
  }
  if (op == FLINT_NMOD_OP_VEC_ADD) {
    ulong len = in_w[2ULL];
    if (in_words - 3ULL < len || aux_words < len || out_words - 3ULL < len) {
      return 0ULL;
    }
    const ulong *v1 = in_w + 3ULL;
    if (flint_vec_lt(v1, len, n) == 0ULL || flint_vec_lt(aux_w, len, n) == 0ULL) {
      return 0ULL;
    }
    _nmod_vec_add(out_w, v1, aux_w, len, mod);
    return 1ULL;
  }
  if (op == FLINT_NMOD_OP_VEC_SHOUP) {
    if (in_words < 4ULL || n > 0x8000000000000000ULL) {
      return 0ULL;
    }
    ulong len = in_w[2ULL];
    ulong c = in_w[3ULL];
    if (c >= n || in_words - 4ULL < len || out_words - 3ULL < len) {
      return 0ULL;
    }
    const ulong *v1 = in_w + 4ULL;
    _nmod_vec_scalar_mul_nmod_shoup(out_w, v1, len, c, mod);
    return 1ULL;
  }
  return 0ULL;
}
"

/-- Closed, acyclic, zero-extern, zero-exit FLINT `ulong_extras + nmod + nmod_vec` C0 module
(`29` functions total: `14` `ulong_extras` + `7` `nmod` + `8` `nmod_vec`/driver). -/
def flintNmodFns : List Fn :=
  ulongExtras_fns ++ nmodCore_fns ++ nmodVec_fns

def flintNmodModule : Module :=
  ⟨flintNmodFns, [], [], []⟩

end

public section

theorem flintNmodModule_checkAcyclic : flintNmodModule.checkAcyclic = true := by
  flint_kernel_rfl

end

end LeanQbe.T.Examples.Flint.Src.NmodVec
