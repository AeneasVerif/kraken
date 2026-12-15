/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Universal `Arb`-Filtered `Qqbar` Geometric Predicates & Knife-Edge Sector Ordering
  (`BRep/Src/QqbarGeom.lean`)

Pure Extended C0 geometric kernel over arbitrary-degree real algebraic numbers (`qqbar_t` —
zero degree-16 cap, zero IEEE-754 `double` / `atan2`, zero `0.01` probe nudges), calling only
verified FLINT `Arb` / `Acb` / `fmpz_poly` / `qqbar` primitives from `flintQqbarRootsMod`:

* **Layer 1 (`Arb` interval filter helpers, `1`–`5`)**:
  `brep_arb_sgn_filter`, `brep_arb_det2`, `brep_arb_dot3`, `brep_arb_det3`, `brep_arb_vec3_sub`.
* **Layer 2 (Certified fail-closed scalar/vector order & equality, `6`–`11`)**:
  `brep_qqbar_vec3_init`, `brep_qqbar_cmp_re_cert`, `brep_qqbar_sgn`, `brep_qqbar_eq_re`,
  `brep_qqbar_vec2_eq`, `brep_qqbar_vec3_eq` (`rc ∈ {0, 1, 2}`: fast `Arb` disjointness filter
  falling back to certified exact `qqbar` comparison with OOM/budget fail-closed).
* **Layer 3 (Exact algebraic dot/cross products & `Arb`-filtered orientation, `12`–`20`)**:
  `brep_qqbar_dot2d`, `brep_qqbar_dot3d`, `brep_qqbar_det2`, `brep_qqbar_cross3d`,
  `brep_qqbar_vec3_sub`, `brep_qqbar_cross2d_sgn`, `brep_qqbar_orient2d`,
  `brep_qqbar_det3_sgn`, `brep_qqbar_orient3d`.
* **Layer 4 (Exact knife-edge radial & curvature-jet sector ordering, `21`–`23`)**:
  `brep_qqbar_halfplane`, `brep_qqbar_radial_cmp` (exact half-plane + `cross2d_sgn` strict total
  cyclic order on `ℝ² \ {(0, 0)}`, zero `atan2`), and `brep_qqbar_sector_jet_cmp` (exact normal
  ray ordering with exact signed normal-curvature `κ` tie-break on tangential knife-edges).

All `23` functions have `<= 6` GPR arguments, zero loops, zero recursion, zero exits, zero
`FlintArena` leaks (mark/release frames on every temporary allocation), and strict acyclicity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.QqbarGeom

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_qqbar_geom_types.h" "
#ifndef LEANQBE_BREP_QQBAR_GEOM_TYPES_H
#define LEANQBE_BREP_QQBAR_GEOM_TYPES_H

#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

/* Certified tri-state return codes for brep_qqbar_*_eq predicates:
 *   0 = certified NOT equal
 *   1 = certified EQUAL
 *   2 = OOM / precision-budget fail-closed */
#define BREP_QQBAR_EQ_FALSE   0ULL
#define BREP_QQBAR_EQ_TRUE    1ULL
#define BREP_QQBAR_EQ_ERR     2ULL

/* Half-plane tags for exact cyclic radial ordering (zero atan2). */
#define BREP_QQBAR_HP_UPPER   0ULL  /* y > 0 or (y == 0 and x > 0) : theta in [0, pi)   */
#define BREP_QQBAR_HP_LOWER   1ULL  /* y < 0 or (y == 0 and x < 0) : theta in [pi, 2pi) */
#define BREP_QQBAR_HP_DEGEN   2ULL  /* (x, y) == (0, 0) degenerate zero ray             */
#define BREP_QQBAR_HP_ERR     3ULL  /* OOM / precision-budget fail-closed               */

/* Default Arb interval filter precision (bits). */
#define BREP_QQBAR_ARB_PREC   64ULL

/* Exact arbitrary-degree 2D real algebraic vector/point (208 bytes, LP64-locked). */
typedef struct {
  qqbar_t x;  /* offset 0,   104 B */
  qqbar_t y;  /* offset 104, 104 B */
} BrepQqbarVec2;

_Static_assert(sizeof(BrepQqbarVec2) == 208, \"BrepQqbarVec2 must be 208 bytes\");
_Static_assert(offsetof(BrepQqbarVec2, x) == 0, \"BrepQqbarVec2.x offset\");
_Static_assert(offsetof(BrepQqbarVec2, y) == 104, \"BrepQqbarVec2.y offset\");

/* Exact arbitrary-degree 3D real algebraic vector/point (312 bytes, LP64-locked). */
typedef struct {
  qqbar_t x;  /* offset 0,   104 B */
  qqbar_t y;  /* offset 104, 104 B */
  qqbar_t z;  /* offset 208, 104 B */
} BrepQqbarVec3;

_Static_assert(sizeof(BrepQqbarVec3) == 312, \"BrepQqbarVec3 must be 312 bytes\");
_Static_assert(offsetof(BrepQqbarVec3, x) == 0, \"BrepQqbarVec3.x offset\");
_Static_assert(offsetof(BrepQqbarVec3, y) == 104, \"BrepQqbarVec3.y offset\");
_Static_assert(offsetof(BrepQqbarVec3, z) == 208, \"BrepQqbarVec3.z offset\");

/* Exact knife-edge sector jet: non-zero 2D outward normal ray + signed normal curvature
 * kappa in Qqbar for tangential knife-edge tie-breaking (312 bytes, LP64-locked). */
typedef struct {
  BrepQqbarVec2 normal;  /* offset 0,   208 B */
  qqbar_t       kappa;   /* offset 208, 104 B */
} BrepQqbarSectorJet;

_Static_assert(sizeof(BrepQqbarSectorJet) == 312, \"BrepQqbarSectorJet must be 312 bytes\");
_Static_assert(offsetof(BrepQqbarSectorJet, normal) == 0, \"BrepQqbarSectorJet.normal offset\");
_Static_assert(offsetof(BrepQqbarSectorJet, kappa) == 208, \"BrepQqbarSectorJet.kappa offset\");

#endif
"

brep_c0! brepQqbarGeom "
#include \"brep_qqbar_geom_types.h\"

extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern ulong arb_is_zero(const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern void acb_set(acb_t *res, const acb_t *z);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 qqbar_poly_commit(QqbarCtx *ctx, fmpz_poly_t *dst, const fmpz_poly_t *src,
                             u64 saved_top);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_zero(QqbarCtx *ctx, qqbar_t *res);
extern ulong qqbar_is_zero(const qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_part_equal_exact(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y,
                                    ulong is_im);
extern i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);

/* ===== Layer 1: Certified Arb Interval Filter Helpers ===== */

/* 1. Certified Arb sign filter: returns 1 with *sgn_out in {-1, 0, +1} when ball sign is
 * strictly determined (or exact point-zero [0 +/- 0]); returns 0 if indeterminate. */
u64 brep_arb_sgn_filter(BiPool *pool, i64 *sgn_out, const arb_t *x) {
  if (arb_is_positive(pool, x) != 0ULL) {
    *sgn_out = 1;
    return BREP_OK;
  }
  if (arb_is_negative(pool, x) != 0ULL) {
    *sgn_out = -1;
    return BREP_OK;
  }
  if (arb_is_zero(x) != 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  return BREP_ERR_OOM;
}

/* 2. Fast Arb 2x2 determinant enclosure: out = a*d - b*c at BREP_QQBAR_ARB_PREC. */
u64 brep_arb_det2(ArbCtx *ac, arb_t *out, const arb_t *a, const arb_t *b,
                  const arb_t *c, const arb_t *d) {
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *t = (arb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(arb_t));
  u64 ok = 0ULL;
  if ((u64)t != 0ULL) {
    if (arb_mul(ac, t, a, d, BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_mul(ac, t + 1, b, c, BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_sub(ac, out, t, t + 1, BREP_QQBAR_ARB_PREC) != 0ULL) {
      ok = 1ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* 3. Fast Arb 3D dot-product enclosure: out = u0*v3[0] + u1*v3[1] + u2*v3[2]. */
u64 brep_arb_dot3(ArbCtx *ac, arb_t *out, const arb_t *u0, const arb_t *u1,
                  const arb_t *u2, const arb_t *v3) {
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *t = (arb_t *)arb_ctx_alloc(ac, 4ULL * sizeof(arb_t));
  u64 ok = 0ULL;
  if ((u64)t != 0ULL) {
    if (arb_mul(ac, t, u0, v3, BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_mul(ac, t + 1, u1, v3 + 1, BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_mul(ac, t + 2, u2, v3 + 2, BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_add(ac, t + 3, t, t + 1, BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_add(ac, out, t + 3, t + 2, BREP_QQBAR_ARB_PREC) != 0ULL) {
      ok = 1ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* 4. Fast Arb 3x3 determinant enclosure: out = u3 . (v3 x w3). */
u64 brep_arb_det3(ArbCtx *ac, arb_t *out, const arb_t *u3, const arb_t *v3,
                  const arb_t *w3) {
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *c = (arb_t *)arb_ctx_alloc(ac, 3ULL * sizeof(arb_t));
  u64 ok = 0ULL;
  if ((u64)c != 0ULL) {
    if (brep_arb_det2(ac, c, v3 + 1, v3 + 2, w3 + 1, w3 + 2) != 0ULL &&
        brep_arb_det2(ac, c + 1, v3 + 2, v3, w3 + 2, w3) != 0ULL &&
        brep_arb_det2(ac, c + 2, v3, v3 + 1, w3, w3 + 1) != 0ULL &&
        brep_arb_dot3(ac, out, u3, u3 + 1, u3 + 2, c) != 0ULL) {
      ok = 1ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* 5. Fast Arb componentwise difference out3[0..2] = p.{x,y,z}.re - q.{x,y,z}.re. */
u64 brep_arb_vec3_sub(ArbCtx *ac, arb_t *out3, const BrepQqbarVec3 *p,
                      const BrepQqbarVec3 *q) {
  if (arb_sub(ac, out3, &p->x.enclosure.real, &q->x.enclosure.real,
              BREP_QQBAR_ARB_PREC) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (arb_sub(ac, out3 + 1, &p->y.enclosure.real, &q->y.enclosure.real,
              BREP_QQBAR_ARB_PREC) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (arb_sub(ac, out3 + 2, &p->z.enclosure.real, &q->z.enclosure.real,
              BREP_QQBAR_ARB_PREC) == 0ULL) {
    return BREP_ERR_OOM;
  }
  return BREP_OK;
}

/* ===== Layer 2: Certified Fail-Closed Scalar & Vector Order / Equality ===== */

/* 6. Initialize all three qqbar_t slots of a raw BrepQqbarVec3 header. */
void brep_qqbar_vec3_init(BrepQqbarVec3 *v) {
  qqbar_init(&v->x);
  qqbar_init(&v->y);
  qqbar_init(&v->z);
}

/* 7. Certified fail-closed real-part comparison: on BREP_OK (1), *sgn_out in {-1, 0, +1}
 * is exact sgn(Re(x) - Re(y)); returns BREP_ERR_BUDGET (2) if uncertified. */
u64 brep_qqbar_cmp_re_cert(QqbarCtx *ctx, i64 *sgn_out, const qqbar_t *x, const qqbar_t *y) {
  if (x == y) {
    *sgn_out = 0;
    return BREP_OK;
  }
  ArbCtx *ac = ctx->arb;
  if (arb_lt(ac, &x->enclosure.real, &y->enclosure.real) != 0ULL) {
    *sgn_out = -1;
    return BREP_OK;
  }
  if (arb_gt(ac, &x->enclosure.real, &y->enclosure.real) != 0ULL) {
    *sgn_out = 1;
    return BREP_OK;
  }
  if (qqbar_equal(ctx, x, y) != 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  i64 c = qqbar_cmp_re(ctx, x, y);
  if (c < 0) {
    *sgn_out = -1;
    return BREP_OK;
  }
  if (c > 0) {
    *sgn_out = 1;
    return BREP_OK;
  }
  if (qqbar_part_equal_exact(ctx, x, y, 0ULL) != 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  return BREP_ERR_BUDGET;
}

/* 8. Certified Arb-filtered exact sign of Re(x): on BREP_OK (1), *sgn_out = sgn(Re(x));
 * returns BREP_ERR_OOM (0) or BREP_ERR_BUDGET (2) fail-closed otherwise. */
u64 brep_qqbar_sgn(QqbarCtx *ctx, i64 *sgn_out, const qqbar_t *x) {
  BiPool *pool = ctx->poly->pool;
  if (brep_arb_sgn_filter(pool, sgn_out, &x->enclosure.real) != 0ULL) {
    return BREP_OK;
  }
  if (qqbar_is_zero(x) != 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *z0 = (qqbar_t *)fmpz_poly_arena_alloc(arena, sizeof(qqbar_t));
  if ((u64)z0 == 0ULL) {
    return BREP_ERR_OOM;
  }
  qqbar_init(z0);
  u64 rc = BREP_ERR_OOM;
  if (qqbar_zero(ctx, z0) != 0ULL) {
    rc = brep_qqbar_cmp_re_cert(ctx, sgn_out, x, z0);
  }
  arena->top = saved_top;
  return rc;
}

/* 9. Certified tri-state real-part equality: 0 = not equal, 1 = equal, 2 = fail-closed. */
u64 brep_qqbar_eq_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  if (x == y) {
    return BREP_QQBAR_EQ_TRUE;
  }
  ArbCtx *ac = ctx->arb;
  if (arb_overlaps(ac, &x->enclosure.real, &y->enclosure.real) == 0ULL) {
    return BREP_QQBAR_EQ_FALSE;
  }
  if (qqbar_equal(ctx, x, y) != 0ULL) {
    return BREP_QQBAR_EQ_TRUE;
  }
  i64 c = qqbar_cmp_re(ctx, x, y);
  if (c != 0) {
    return BREP_QQBAR_EQ_FALSE;
  }
  if (qqbar_part_equal_exact(ctx, x, y, 0ULL) != 0ULL) {
    return BREP_QQBAR_EQ_TRUE;
  }
  return BREP_QQBAR_EQ_ERR;
}

/* 10. Arb-filtered exact 2D real algebraic vector equality (rc in {0, 1, 2}). */
u64 brep_qqbar_vec2_eq(QqbarCtx *ctx, const BrepQqbarVec2 *a, const BrepQqbarVec2 *b) {
  if (a == b) {
    return BREP_QQBAR_EQ_TRUE;
  }
  ArbCtx *ac = ctx->arb;
  if (arb_overlaps(ac, &a->x.enclosure.real, &b->x.enclosure.real) == 0ULL) {
    return BREP_QQBAR_EQ_FALSE;
  }
  if (arb_overlaps(ac, &a->y.enclosure.real, &b->y.enclosure.real) == 0ULL) {
    return BREP_QQBAR_EQ_FALSE;
  }
  u64 rx = brep_qqbar_eq_re(ctx, &a->x, &b->x);
  if (rx != BREP_QQBAR_EQ_TRUE) {
    return rx;
  }
  return brep_qqbar_eq_re(ctx, &a->y, &b->y);
}

/* 11. Arb-filtered exact 3D real algebraic vector equality (rc in {0, 1, 2}). */
u64 brep_qqbar_vec3_eq(QqbarCtx *ctx, const BrepQqbarVec3 *a, const BrepQqbarVec3 *b) {
  if (a == b) {
    return BREP_QQBAR_EQ_TRUE;
  }
  ArbCtx *ac = ctx->arb;
  if (arb_overlaps(ac, &a->x.enclosure.real, &b->x.enclosure.real) == 0ULL) {
    return BREP_QQBAR_EQ_FALSE;
  }
  if (arb_overlaps(ac, &a->y.enclosure.real, &b->y.enclosure.real) == 0ULL) {
    return BREP_QQBAR_EQ_FALSE;
  }
  if (arb_overlaps(ac, &a->z.enclosure.real, &b->z.enclosure.real) == 0ULL) {
    return BREP_QQBAR_EQ_FALSE;
  }
  u64 rx = brep_qqbar_eq_re(ctx, &a->x, &b->x);
  if (rx != BREP_QQBAR_EQ_TRUE) {
    return rx;
  }
  u64 ry = brep_qqbar_eq_re(ctx, &a->y, &b->y);
  if (ry != BREP_QQBAR_EQ_TRUE) {
    return ry;
  }
  return brep_qqbar_eq_re(ctx, &a->z, &b->z);
}

/* ===== Layer 3: Exact Algebraic Dot / Cross / Det & Orientation Predicates ===== */

/* 12. Exact 2D algebraic inner product: res = a.x*b.x + a.y*b.y (mark/release commit). */
u64 brep_qqbar_dot2d(QqbarCtx *ctx, qqbar_t *res, const BrepQqbarVec2 *a,
                     const BrepQqbarVec2 *b) {
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 3ULL * sizeof(qqbar_t));
  if ((u64)t == 0ULL) {
    return BREP_ERR_OOM;
  }
  qqbar_init(t);
  qqbar_init(t + 1);
  qqbar_init(t + 2);
  if (qqbar_mul(ctx, t, &a->x, &b->x) == 0ULL ||
      qqbar_mul(ctx, t + 1, &a->y, &b->y) == 0ULL ||
      qqbar_add(ctx, t + 2, t, t + 1) == 0ULL) {
    arena->top = saved_top;
    return BREP_ERR_OOM;
  }
  acb_set(&res->enclosure, &t[2ULL].enclosure);
  return qqbar_poly_commit(ctx, &res->poly, &t[2ULL].poly, saved_top);
}

/* 13. Exact 3D algebraic inner product: res = a.x*b.x + a.y*b.y + a.z*b.z. */
u64 brep_qqbar_dot3d(QqbarCtx *ctx, qqbar_t *res, const BrepQqbarVec3 *a,
                     const BrepQqbarVec3 *b) {
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 5ULL * sizeof(qqbar_t));
  if ((u64)t == 0ULL) {
    return BREP_ERR_OOM;
  }
  qqbar_init(t);
  qqbar_init(t + 1);
  qqbar_init(t + 2);
  qqbar_init(t + 3);
  qqbar_init(t + 4);
  if (qqbar_mul(ctx, t, &a->x, &b->x) == 0ULL ||
      qqbar_mul(ctx, t + 1, &a->y, &b->y) == 0ULL ||
      qqbar_add(ctx, t + 2, t, t + 1) == 0ULL ||
      qqbar_mul(ctx, t + 3, &a->z, &b->z) == 0ULL ||
      qqbar_add(ctx, t + 4, t + 2, t + 3) == 0ULL) {
    arena->top = saved_top;
    return BREP_ERR_OOM;
  }
  acb_set(&res->enclosure, &t[4ULL].enclosure);
  return qqbar_poly_commit(ctx, &res->poly, &t[4ULL].poly, saved_top);
}

/* 14. Exact 2x2 algebraic determinant: res = a*d - b*c (mark/release commit). */
u64 brep_qqbar_det2(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *a, const qqbar_t *b,
                    const qqbar_t *c, const qqbar_t *d) {
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 3ULL * sizeof(qqbar_t));
  if ((u64)t == 0ULL) {
    return BREP_ERR_OOM;
  }
  qqbar_init(t);
  qqbar_init(t + 1);
  qqbar_init(t + 2);
  if (qqbar_mul(ctx, t, a, d) == 0ULL ||
      qqbar_mul(ctx, t + 1, b, c) == 0ULL ||
      qqbar_sub(ctx, t + 2, t, t + 1) == 0ULL) {
    arena->top = saved_top;
    return BREP_ERR_OOM;
  }
  acb_set(&res->enclosure, &t[2ULL].enclosure);
  return qqbar_poly_commit(ctx, &res->poly, &t[2ULL].poly, saved_top);
}

/* 15. Exact 3D algebraic cross product: out = v x w. */
u64 brep_qqbar_cross3d(QqbarCtx *ctx, BrepQqbarVec3 *out, const BrepQqbarVec3 *v,
                       const BrepQqbarVec3 *w) {
  if (brep_qqbar_det2(ctx, &out->x, &v->y, &v->z, &w->y, &w->z) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (brep_qqbar_det2(ctx, &out->y, &v->z, &v->x, &w->z, &w->x) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (brep_qqbar_det2(ctx, &out->z, &v->x, &v->y, &w->x, &w->y) == 0ULL) {
    return BREP_ERR_OOM;
  }
  return BREP_OK;
}

/* 16. Exact 3D algebraic vector difference: out = p - q. */
u64 brep_qqbar_vec3_sub(QqbarCtx *ctx, BrepQqbarVec3 *out, const BrepQqbarVec3 *p,
                        const BrepQqbarVec3 *q) {
  if (qqbar_sub(ctx, &out->x, &p->x, &q->x) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (qqbar_sub(ctx, &out->y, &p->y, &q->y) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (qqbar_sub(ctx, &out->z, &p->z, &q->z) == 0ULL) {
    return BREP_ERR_OOM;
  }
  return BREP_OK;
}

/* 17. Arb-filtered exact 2D cross-product sign: sgn(u.x*v.y - u.y*v.x) in {-1, 0, +1}.
 * Uses Arb fast-path, falling back to exact qqbar_mul + brep_qqbar_cmp_re_cert (degree-safe). */
u64 brep_qqbar_cross2d_sgn(QqbarCtx *ctx, i64 *sgn_out, const BrepQqbarVec2 *u,
                           const BrepQqbarVec2 *v) {
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ac, sizeof(arb_t));
  u64 fast_ok = 0ULL;
  if ((u64)w != 0ULL) {
    if (brep_arb_det2(ac, w, &u->x.enclosure.real, &u->y.enclosure.real,
                      &v->x.enclosure.real, &v->y.enclosure.real) != 0ULL) {
      fast_ok = brep_arb_sgn_filter(ac->pool, sgn_out, w);
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (fast_ok != 0ULL) {
    return BREP_OK;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 2ULL * sizeof(qqbar_t));
  if ((u64)t == 0ULL) {
    return BREP_ERR_OOM;
  }
  qqbar_init(t);
  qqbar_init(t + 1);
  u64 rc = BREP_ERR_OOM;
  if (qqbar_mul(ctx, t, &u->x, &v->y) != 0ULL &&
      qqbar_mul(ctx, t + 1, &u->y, &v->x) != 0ULL) {
    rc = brep_qqbar_cmp_re_cert(ctx, sgn_out, t, t + 1);
  }
  arena->top = saved_top;
  return rc;
}

/* 18. Arb-filtered exact 2D orientation: sgn((b.x - a.x)*(c.y - a.y) - (b.y - a.y)*(c.x - a.x)). */
u64 brep_qqbar_orient2d(QqbarCtx *ctx, i64 *sgn_out, const BrepQqbarVec2 *a,
                        const BrepQqbarVec2 *b, const BrepQqbarVec2 *c) {
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ac, 5ULL * sizeof(arb_t));
  u64 fast_ok = 0ULL;
  if ((u64)w != 0ULL) {
    if (arb_sub(ac, w, &b->x.enclosure.real, &a->x.enclosure.real,
                BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_sub(ac, w + 1, &b->y.enclosure.real, &a->y.enclosure.real,
                BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_sub(ac, w + 2, &c->x.enclosure.real, &a->x.enclosure.real,
                BREP_QQBAR_ARB_PREC) != 0ULL &&
        arb_sub(ac, w + 3, &c->y.enclosure.real, &a->y.enclosure.real,
                BREP_QQBAR_ARB_PREC) != 0ULL &&
        brep_arb_det2(ac, w + 4, w, w + 1, w + 2, w + 3) != 0ULL) {
      fast_ok = brep_arb_sgn_filter(ac->pool, sgn_out, w + 4);
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (fast_ok != 0ULL) {
    return BREP_OK;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  BrepQqbarVec2 *dv = (BrepQqbarVec2 *)fmpz_poly_arena_alloc(arena, 2ULL * sizeof(BrepQqbarVec2));
  if ((u64)dv == 0ULL) {
    return BREP_ERR_OOM;
  }
  BrepQqbarVec2 *d1 = dv + 1;
  qqbar_init(&dv->x);
  qqbar_init(&dv->y);
  qqbar_init(&d1->x);
  qqbar_init(&d1->y);
  u64 rc = BREP_ERR_OOM;
  if (qqbar_sub(ctx, &dv->x, &b->x, &a->x) != 0ULL &&
      qqbar_sub(ctx, &dv->y, &b->y, &a->y) != 0ULL &&
      qqbar_sub(ctx, &d1->x, &c->x, &a->x) != 0ULL &&
      qqbar_sub(ctx, &d1->y, &c->y, &a->y) != 0ULL) {
    rc = brep_qqbar_cross2d_sgn(ctx, sgn_out, dv, d1);
  }
  arena->top = saved_top;
  return rc;
}

/* 19. Arb-filtered exact 3x3 determinant sign: sgn(u . (v x w)) in {-1, 0, +1}. */
u64 brep_qqbar_det3_sgn(QqbarCtx *ctx, i64 *sgn_out, const BrepQqbarVec3 *u,
                        const BrepQqbarVec3 *v, const BrepQqbarVec3 *w) {
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *a = (arb_t *)arb_ctx_alloc(ac, 4ULL * sizeof(arb_t));
  u64 fast_ok = 0ULL;
  if ((u64)a != 0ULL) {
    if (brep_arb_det2(ac, a, &v->y.enclosure.real, &v->z.enclosure.real,
                      &w->y.enclosure.real, &w->z.enclosure.real) != 0ULL &&
        brep_arb_det2(ac, a + 1, &v->z.enclosure.real, &v->x.enclosure.real,
                      &w->z.enclosure.real, &w->x.enclosure.real) != 0ULL &&
        brep_arb_det2(ac, a + 2, &v->x.enclosure.real, &v->y.enclosure.real,
                      &w->x.enclosure.real, &w->y.enclosure.real) != 0ULL &&
        brep_arb_dot3(ac, a + 3, &u->x.enclosure.real, &u->y.enclosure.real,
                      &u->z.enclosure.real, a) != 0ULL) {
      fast_ok = brep_arb_sgn_filter(ac->pool, sgn_out, a + 3);
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (fast_ok != 0ULL) {
    return BREP_OK;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 4ULL * sizeof(qqbar_t));
  if ((u64)t == 0ULL) {
    return BREP_ERR_OOM;
  }
  BrepQqbarVec3 *cx = (BrepQqbarVec3 *)t;
  qqbar_t *det = t + 3;
  brep_qqbar_vec3_init(cx);
  qqbar_init(det);
  u64 rc = BREP_ERR_OOM;
  if (brep_qqbar_cross3d(ctx, cx, v, w) != 0ULL &&
      brep_qqbar_dot3d(ctx, det, u, cx) != 0ULL) {
    rc = brep_qqbar_sgn(ctx, sgn_out, det);
  }
  arena->top = saved_top;
  return rc;
}

/* 20. Arb-filtered exact 3D orientation: sgn(det[b - a, c - a, d - a]) in {-1, 0, +1}. */
u64 brep_qqbar_orient3d(QqbarCtx *ctx, i64 *sgn_out, const BrepQqbarVec3 *a,
                        const BrepQqbarVec3 *b, const BrepQqbarVec3 *c,
                        const BrepQqbarVec3 *d) {
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ac, 10ULL * sizeof(arb_t));
  u64 fast_ok = 0ULL;
  if ((u64)w != 0ULL) {
    if (brep_arb_vec3_sub(ac, w, b, a) != 0ULL &&
        brep_arb_vec3_sub(ac, w + 3, c, a) != 0ULL &&
        brep_arb_vec3_sub(ac, w + 6, d, a) != 0ULL &&
        brep_arb_det3(ac, w + 9, w, w + 3, w + 6) != 0ULL) {
      fast_ok = brep_arb_sgn_filter(ac->pool, sgn_out, w + 9);
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (fast_ok != 0ULL) {
    return BREP_OK;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  BrepQqbarVec3 *dv = (BrepQqbarVec3 *)fmpz_poly_arena_alloc(arena, 3ULL * sizeof(BrepQqbarVec3));
  if ((u64)dv == 0ULL) {
    return BREP_ERR_OOM;
  }
  brep_qqbar_vec3_init(dv);
  brep_qqbar_vec3_init(dv + 1);
  brep_qqbar_vec3_init(dv + 2);
  u64 rc = BREP_ERR_OOM;
  if (brep_qqbar_vec3_sub(ctx, dv, b, a) != 0ULL &&
      brep_qqbar_vec3_sub(ctx, dv + 1, c, a) != 0ULL &&
      brep_qqbar_vec3_sub(ctx, dv + 2, d, a) != 0ULL) {
    rc = brep_qqbar_det3_sgn(ctx, sgn_out, dv, dv + 1, dv + 2);
  }
  arena->top = saved_top;
  return rc;
}

/* ===== Layer 4: Exact Algebraic Knife-Edge Radial & Curvature-Jet Sector Ordering ===== */

/* 21. Exact half-plane classification of a 2D ray r = (x, y) (zero atan2, zero trig):
 *   BREP_QQBAR_HP_UPPER (0): y > 0 or (y == 0 and x > 0)
 *   BREP_QQBAR_HP_LOWER (1): y < 0 or (y == 0 and x < 0)
 *   BREP_QQBAR_HP_DEGEN (2): (x, y) == (0, 0)
 *   BREP_QQBAR_HP_ERR   (3): OOM / precision-budget fail-closed. */
u64 brep_qqbar_halfplane(QqbarCtx *ctx, i64 *sgn_tmp, const BrepQqbarVec2 *r) {
  u64 rc = brep_qqbar_sgn(ctx, sgn_tmp, &r->y);
  if (rc != BREP_OK) {
    return BREP_QQBAR_HP_ERR;
  }
  i64 sy = *sgn_tmp;
  if (sy > 0) {
    return BREP_QQBAR_HP_UPPER;
  }
  if (sy < 0) {
    return BREP_QQBAR_HP_LOWER;
  }
  rc = brep_qqbar_sgn(ctx, sgn_tmp, &r->x);
  if (rc != BREP_OK) {
    return BREP_QQBAR_HP_ERR;
  }
  i64 sx = *sgn_tmp;
  if (sx > 0) {
    return BREP_QQBAR_HP_UPPER;
  }
  if (sx < 0) {
    return BREP_QQBAR_HP_LOWER;
  }
  return BREP_QQBAR_HP_DEGEN;
}

/* 22. Exact cyclic angular ordering of two 2D rays r1, r2 in Qqbar^2 (ZERO atan2, ZERO trig):
 *   Returns BREP_OK (1) with *sgn_out = radialCmp(r1, r2) in {-1, 0, +1},
 *           BREP_ERR_DEGENERATE (3) if r1 == (0,0) or r2 == (0,0),
 *           BREP_ERR_OOM (0) / BREP_ERR_BUDGET (2) fail-closed. */
u64 brep_qqbar_radial_cmp(QqbarCtx *ctx, i64 *sgn_out, const BrepQqbarVec2 *r1,
                          const BrepQqbarVec2 *r2) {
  u64 h1 = brep_qqbar_halfplane(ctx, sgn_out, r1);
  if (h1 == BREP_QQBAR_HP_DEGEN) {
    return BREP_ERR_DEGENERATE;
  }
  if (h1 == BREP_QQBAR_HP_ERR) {
    return BREP_ERR_BUDGET;
  }
  u64 h2 = brep_qqbar_halfplane(ctx, sgn_out, r2);
  if (h2 == BREP_QQBAR_HP_DEGEN) {
    return BREP_ERR_DEGENERATE;
  }
  if (h2 == BREP_QQBAR_HP_ERR) {
    return BREP_ERR_BUDGET;
  }
  if (h1 < h2) {
    *sgn_out = -1;
    return BREP_OK;
  }
  if (h1 > h2) {
    *sgn_out = 1;
    return BREP_OK;
  }
  u64 rc = brep_qqbar_cross2d_sgn(ctx, sgn_out, r1, r2);
  if (rc != BREP_OK) {
    return rc;
  }
  *sgn_out = -(*sgn_out);
  return BREP_OK;
}

/* 23. Exact knife-edge sector jet ordering: orders two sectors by exact outward normal ray
 * (brep_qqbar_radial_cmp), tie-breaking tangential faces (identical ray) via exact signed
 * normal-curvature jet kappa1 vs kappa2 in Qqbar (ZERO double atan2, ZERO 0.01 probe nudges). */
u64 brep_qqbar_sector_jet_cmp(QqbarCtx *ctx, i64 *sgn_out, const BrepQqbarSectorJet *j1,
                              const BrepQqbarSectorJet *j2) {
  u64 rc = brep_qqbar_radial_cmp(ctx, sgn_out, &j1->normal, &j2->normal);
  if (rc != BREP_OK) {
    return rc;
  }
  if (*sgn_out != 0) {
    return BREP_OK;
  }
  return brep_qqbar_cmp_re_cert(ctx, sgn_out, &j1->kappa, &j2->kappa);
}
"

end

end LeanQbe.T.Examples.BRep.Src.QqbarGeom
