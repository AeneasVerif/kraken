/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Phase 5a Pure-GPR 3D Polyhedral BSP/Nef Boolean Producer Core (`BRep/Src/Bsp3D.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, `<= 6` GPR args/fn Extended C0 kernel (`12` fns: `10`
public API exports + `2` internal helpers `graft_part_b` and `classify_poly_sided`):
1. `brep_bsp3d_eval_plane`: exact overflow-checked `a*x + b*y + c*z + d` sign (`-1 / 0 / +1`,
   or `2` on out-of-range/zero-normal) for `|a,b,c,x,y,z| <= 2^18`, `|d| <= 2^38`.
2. `brep_bsp3d_check_tree_wf`: O(N) topological-DAG acyclicity (`child_neg > i`, `child_pos > i`),
   leaf-tag, and non-zero bounded plane validator.
3. `brep_bsp3d_point_in_tree`: exact deterministic point-in-solid classifier over a well-formed
   flat `BrepBsp3DNode[]` tree (`0 = OUT`, `1 = IN`, `2 = ON_BOUNDARY`, `6 = ERR`).
4. `brep_bsp3d_complement`: exact in-place or out-buffer BSP complement (`leaf(b) -> leaf(!b)`).
5. `brep_bsp3d_prune_inplace`: bottom-up `i = n-1..0` plane-coincidence short-circuiting
   (identical & opposite planes) and identical-leaf-pair collapse (guarded for `n_nodes == 0`).
6. `brep_bsp3d_graft_part_b` (internal) + `brep_bsp3d_boolean_merge`: total linear-space
   `O(|A| + |B|)` iterative flat-array BSP Boolean producer (`UNION=0`, `INTER=1`, `DIFF=2`) with
   bottom-up pruning and fail-closed capacity guard.
7. `brep_bsp3d_classify_poly`: classifies a convex 3D integer polygon against a plane
   (`BACK=0`, `FRONT=1`, `COPLANAR_SAME=2`, `COPLANAR_OPP=3`, `SPANNING=4`, `ERR=6`).
8. `brep_bsp3d_check_poly_wf`: fail-closed `Bsp3DPolyWf` validator (`v_count >= 3`, vertex-slice
   bounds, non-zero bounded plane normal, and bounded vertex coordinates).
9. `brep_bsp3d_classify_poly_sided` (internal): upfront `Bsp3DPolyWf`-checked single-sided
   (`-ε*n` / `+ε*n`) polygon classification in a well-formed flat BSP DAG.
10. `brep_bsp3d_classify_poly_in_tree`: exact coplanar tie-breaking polygon-in-tree classifier
    (`DISCARD=0`, `KEEP=1`, `SPLIT_NEEDED=2`, `ERR=6`; zero duplicate walls, zero `Cond4` internal
    walls; validates `Bsp3DPolyWf` upfront even on 1-node leaf trees).
11. `brep_bsp3d_filter_faces`: batch boundary face filter writing surviving faces (with automatic
    normal flip for `DIFF` cavity walls from `B`), exact kept count, and split count.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.Bsp3D

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_bsp3d_types.h" "
#ifndef LEANQBE_BREP_BSP3D_TYPES_H
#define LEANQBE_BREP_BSP3D_TYPES_H

#include \"brep_types.h\"

/* Bounds & sentinels for overflow-free exact 3D polyhedral BSP/Nef arithmetic */
#define BREP_BSP3D_MAX_COUNT     0x0FFFFFFFULL
#define BREP_BSP3D_COORD_BOUND   262144ULL       /* 2^18 */
#define BREP_BSP3D_COORD_SPAN    524288ULL       /* 2^19 */
#define BREP_BSP3D_PLANE_D_BOUND 274877906944ULL /* 2^38 */
#define BREP_BSP3D_PLANE_D_SPAN  549755813888ULL /* 2^39 */
#define BREP_BSP3D_EVAL_ERR      2LL

/* Polygon-vs-plane classification tags */
#define BREP_BSP3D_POLY_BACK          0ULL
#define BREP_BSP3D_POLY_FRONT         1ULL
#define BREP_BSP3D_POLY_COPLANAR_SAME 2ULL
#define BREP_BSP3D_POLY_COPLANAR_OPP  3ULL
#define BREP_BSP3D_POLY_SPANNING      4ULL

/* Polygon-in-tree boundary filter tags */
#define BREP_BSP3D_FACE_DISCARD      0ULL
#define BREP_BSP3D_FACE_KEEP         1ULL
#define BREP_BSP3D_FACE_SPLIT_NEEDED 2ULL

/* 64-byte LP64 ABI-locked flat topological-DAG BSP node (1 cache line, stride 64 = 2^6). */
typedef struct {
  i64 a;         /* offset 0:  plane normal x (|a| <= 2^18) */
  i64 b;         /* offset 8:  plane normal y (|b| <= 2^18) */
  i64 c;         /* offset 16: plane normal z (|c| <= 2^18) */
  i64 d;         /* offset 24: plane offset   (|d| <= 2^38) */
  u64 is_leaf;   /* offset 32: 0 = internal, 1 = leaf */
  u64 solid;     /* offset 40: leaf tag: 0 = OUT, 1 = IN (0 on internal) */
  u64 child_neg; /* offset 48: back/inside child (> idx, < n_nodes; 0 on leaf) */
  u64 child_pos; /* offset 56: front/outside child (> idx, < n_nodes; 0 on leaf) */
} BrepBsp3DNode;

_Static_assert(sizeof(BrepBsp3DNode) == 64, \"BrepBsp3DNode must be 64 bytes\");
_Static_assert(offsetof(BrepBsp3DNode, a) == 0, \"BrepBsp3DNode.a\");
_Static_assert(offsetof(BrepBsp3DNode, b) == 8, \"BrepBsp3DNode.b\");
_Static_assert(offsetof(BrepBsp3DNode, c) == 16, \"BrepBsp3DNode.c\");
_Static_assert(offsetof(BrepBsp3DNode, d) == 24, \"BrepBsp3DNode.d\");
_Static_assert(offsetof(BrepBsp3DNode, is_leaf) == 32, \"BrepBsp3DNode.is_leaf\");
_Static_assert(offsetof(BrepBsp3DNode, solid) == 40, \"BrepBsp3DNode.solid\");
_Static_assert(offsetof(BrepBsp3DNode, child_neg) == 48, \"BrepBsp3DNode.child_neg\");
_Static_assert(offsetof(BrepBsp3DNode, child_pos) == 56, \"BrepBsp3DNode.child_pos\");

/* 32-byte LP64 ABI-locked output BSP tree buffer descriptor. */
typedef struct {
  BrepBsp3DNode *nodes; /* offset 0:  caller-supplied output node buffer */
  u64            cap;   /* offset 8:  buffer capacity in BrepBsp3DNode entries */
  u64            count; /* offset 16: written node count on BREP_OK */
  u64            pad;   /* offset 24: reserved */
} BrepBsp3DBuf;

_Static_assert(sizeof(BrepBsp3DBuf) == 32, \"BrepBsp3DBuf must be 32 bytes\");
_Static_assert(offsetof(BrepBsp3DBuf, nodes) == 0, \"BrepBsp3DBuf.nodes\");
_Static_assert(offsetof(BrepBsp3DBuf, cap) == 8, \"BrepBsp3DBuf.cap\");
_Static_assert(offsetof(BrepBsp3DBuf, count) == 16, \"BrepBsp3DBuf.count\");
_Static_assert(offsetof(BrepBsp3DBuf, pad) == 24, \"BrepBsp3DBuf.pad\");

/* 32-byte LP64 ABI-locked 3D integer/scaled polygon vertex (stride 32 = 2^5). */
typedef struct {
  i64 x;   /* offset 0:  |x| <= 2^18 */
  i64 y;   /* offset 8:  |y| <= 2^18 */
  i64 z;   /* offset 16: |z| <= 2^18 */
  u64 pad; /* offset 24: reserved */
} BrepBsp3DVert;

_Static_assert(sizeof(BrepBsp3DVert) == 32, \"BrepBsp3DVert must be 32 bytes\");
_Static_assert(offsetof(BrepBsp3DVert, x) == 0, \"BrepBsp3DVert.x\");
_Static_assert(offsetof(BrepBsp3DVert, y) == 8, \"BrepBsp3DVert.y\");
_Static_assert(offsetof(BrepBsp3DVert, z) == 16, \"BrepBsp3DVert.z\");
_Static_assert(offsetof(BrepBsp3DVert, pad) == 24, \"BrepBsp3DVert.pad\");

/* 64-byte LP64 ABI-locked 3D convex boundary polygon (1 cache line, stride 64 = 2^6). */
typedef struct {
  i64 a;         /* offset 0:  outward normal x (|a| <= 2^18) */
  i64 b;         /* offset 8:  outward normal y (|b| <= 2^18) */
  i64 c;         /* offset 16: outward normal z (|c| <= 2^18) */
  i64 d;         /* offset 24: plane offset     (|d| <= 2^38) */
  u64 v_start;   /* offset 32: first vertex index in BrepBsp3DVert[] */
  u64 v_count;   /* offset 40: vertex count (>= 3) */
  u64 src_solid; /* offset 48: 0 = solid A, 1 = solid B */
  u64 face_id;   /* offset 56: caller face lineage id */
} BrepBsp3DPoly;

_Static_assert(sizeof(BrepBsp3DPoly) == 64, \"BrepBsp3DPoly must be 64 bytes\");
_Static_assert(offsetof(BrepBsp3DPoly, a) == 0, \"BrepBsp3DPoly.a\");
_Static_assert(offsetof(BrepBsp3DPoly, b) == 8, \"BrepBsp3DPoly.b\");
_Static_assert(offsetof(BrepBsp3DPoly, c) == 16, \"BrepBsp3DPoly.c\");
_Static_assert(offsetof(BrepBsp3DPoly, d) == 24, \"BrepBsp3DPoly.d\");
_Static_assert(offsetof(BrepBsp3DPoly, v_start) == 32, \"BrepBsp3DPoly.v_start\");
_Static_assert(offsetof(BrepBsp3DPoly, v_count) == 40, \"BrepBsp3DPoly.v_count\");
_Static_assert(offsetof(BrepBsp3DPoly, src_solid) == 48, \"BrepBsp3DPoly.src_solid\");
_Static_assert(offsetof(BrepBsp3DPoly, face_id) == 56, \"BrepBsp3DPoly.face_id\");

/* 32-byte LP64 ABI-locked input polygon set descriptor. */
typedef struct {
  const BrepBsp3DPoly *polys;   /* offset 0:  input face array */
  u64                  n_polys; /* offset 8:  number of input faces */
  const BrepBsp3DVert *verts;   /* offset 16: shared vertex array */
  u64                  n_verts; /* offset 24: number of vertices */
} BrepBsp3DPolySet;

_Static_assert(sizeof(BrepBsp3DPolySet) == 32, \"BrepBsp3DPolySet must be 32 bytes\");
_Static_assert(offsetof(BrepBsp3DPolySet, polys) == 0, \"BrepBsp3DPolySet.polys\");
_Static_assert(offsetof(BrepBsp3DPolySet, n_polys) == 8, \"BrepBsp3DPolySet.n_polys\");
_Static_assert(offsetof(BrepBsp3DPolySet, verts) == 16, \"BrepBsp3DPolySet.verts\");
_Static_assert(offsetof(BrepBsp3DPolySet, n_verts) == 24, \"BrepBsp3DPolySet.n_verts\");

/* 32-byte LP64 ABI-locked output filtered face buffer descriptor. */
typedef struct {
  BrepBsp3DPoly *polys;  /* offset 0:  caller output array of surviving faces */
  u64            cap;    /* offset 8:  capacity in BrepBsp3DPoly entries */
  u64            count;  /* offset 16: exact kept face count on BREP_OK */
  u64            splits; /* offset 24: count of SPLIT_NEEDED faces encountered */
} BrepBsp3DPolyBuf;

_Static_assert(sizeof(BrepBsp3DPolyBuf) == 32, \"BrepBsp3DPolyBuf must be 32 bytes\");
_Static_assert(offsetof(BrepBsp3DPolyBuf, polys) == 0, \"BrepBsp3DPolyBuf.polys\");
_Static_assert(offsetof(BrepBsp3DPolyBuf, cap) == 8, \"BrepBsp3DPolyBuf.cap\");
_Static_assert(offsetof(BrepBsp3DPolyBuf, count) == 16, \"BrepBsp3DPolyBuf.count\");
_Static_assert(offsetof(BrepBsp3DPolyBuf, splits) == 24, \"BrepBsp3DPolyBuf.splits\");

#endif
"

brep_c0! brepBsp3D "
#include \"brep_bsp3d_types.h\"

/* 1. Exact overflow-checked plane sign: -1 (NEG), 0 (ON), +1 (POS), or 2 (ERR). */
i64 brep_bsp3d_eval_plane(const BrepBsp3DNode *nd, i64 x, i64 y, i64 z) {
  i64 a = nd->a;
  i64 b = nd->b;
  i64 c = nd->c;
  i64 d = nd->d;
  if (((u64)a + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_BSP3D_EVAL_ERR;
  if (((u64)b + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_BSP3D_EVAL_ERR;
  if (((u64)c + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_BSP3D_EVAL_ERR;
  if ((((u64)a | (u64)b) | (u64)c) == 0ULL) return BREP_BSP3D_EVAL_ERR;
  if (((u64)d + BREP_BSP3D_PLANE_D_BOUND) > BREP_BSP3D_PLANE_D_SPAN) return BREP_BSP3D_EVAL_ERR;
  if (((u64)x + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_BSP3D_EVAL_ERR;
  if (((u64)y + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_BSP3D_EVAL_ERR;
  if (((u64)z + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_BSP3D_EVAL_ERR;
  i64 val = a * x + b * y + c * z + d;
  if (val < 0LL) return 0LL - 1LL;
  if (val > 0LL) return 1LL;
  return 0LL;
}

/* 2. O(N) flat topological-DAG acyclicity, leaf-tag, & bounded non-zero plane validator. */
u64 brep_bsp3d_check_tree_wf(const BrepBsp3DNode *nodes, u64 n_nodes) {
  if (n_nodes == 0ULL || n_nodes > BREP_BSP3D_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_nodes) {
    u64 is_l = nodes[i].is_leaf;
    u64 sol = nodes[i].solid;
    u64 cn = nodes[i].child_neg;
    u64 cp = nodes[i].child_pos;
    if (is_l == 1ULL) {
      if (sol > 1ULL || cn != 0ULL || cp != 0ULL) return BREP_ERR_CERT_FAIL;
    } else {
      if (is_l != 0ULL || sol != 0ULL) return BREP_ERR_CERT_FAIL;
      if (cn <= i || cn >= n_nodes || cp <= i || cp >= n_nodes) return BREP_ERR_CERT_FAIL;
      i64 a = nodes[i].a;
      i64 b = nodes[i].b;
      i64 c = nodes[i].c;
      i64 d = nodes[i].d;
      if (((u64)a + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
      if (((u64)b + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
      if (((u64)c + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
      if ((((u64)a | (u64)b) | (u64)c) == 0ULL) return BREP_ERR_CERT_FAIL;
      if (((u64)d + BREP_BSP3D_PLANE_D_BOUND) > BREP_BSP3D_PLANE_D_SPAN) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 3. Exact deterministic point-in-solid classifier over a well-formed flat BSP DAG. */
u64 brep_bsp3d_point_in_tree(const BrepBsp3DNode *nodes, u64 n_nodes, i64 x, i64 y, i64 z) {
  if (brep_bsp3d_check_tree_wf(nodes, n_nodes) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (((u64)x + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  u64 idx = 0ULL;
  while (idx < n_nodes) {
    if (nodes[idx].is_leaf == 1ULL) {
      return nodes[idx].solid;
    }
    i64 s = brep_bsp3d_eval_plane(&nodes[idx], x, y, z);
    if (s == BREP_BSP3D_EVAL_ERR) return BREP_ERR_CERT_FAIL;
    if (s == 0LL) return BREP_CLASS_ON_BOUNDARY;
    if (s < 0LL) {
      idx = nodes[idx].child_neg;
    } else {
      idx = nodes[idx].child_pos;
    }
  }
  return BREP_ERR_CERT_FAIL;
}

/* 4. Exact in-place or out-buffer BSP tree complement (leaf(b) -> leaf(1-b)). */
u64 brep_bsp3d_complement(const BrepBsp3DNode *src, u64 n_src, BrepBsp3DNode *dst, u64 cap) {
  if (brep_bsp3d_check_tree_wf(src, n_src) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (n_src > cap) return BREP_ERR_CAPACITY;
  u64 i = 0ULL;
  while (i < n_src) {
    i64 a = src[i].a;
    i64 b = src[i].b;
    i64 c = src[i].c;
    i64 d = src[i].d;
    u64 is_l = src[i].is_leaf;
    u64 sol = src[i].solid;
    u64 cn = src[i].child_neg;
    u64 cp = src[i].child_pos;
    if (is_l == 1ULL) {
      sol = 1ULL - sol;
    }
    dst[i].a = a;
    dst[i].b = b;
    dst[i].c = c;
    dst[i].d = d;
    dst[i].is_leaf = is_l;
    dst[i].solid = sol;
    dst[i].child_neg = cn;
    dst[i].child_pos = cp;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 5. Bottom-up i=n-1..0 plane-coincidence short-circuiting & identical-leaf-pair collapse. */
u64 brep_bsp3d_prune_inplace(BrepBsp3DNode *nodes, u64 n_nodes) {
  if (n_nodes == 0ULL) return 0ULL;
  u64 rem = n_nodes;
  while (rem > 0ULL) {
    rem = rem - 1ULL;
    if (nodes[rem].is_leaf == 0ULL) {
      i64 pa = nodes[rem].a;
      i64 pb = nodes[rem].b;
      i64 pc = nodes[rem].c;
      i64 pd = nodes[rem].d;
      u64 cn = nodes[rem].child_neg;
      u64 cp = nodes[rem].child_pos;
      if (nodes[cn].is_leaf == 0ULL) {
        i64 na = nodes[cn].a;
        i64 nb = nodes[cn].b;
        i64 nc = nodes[cn].c;
        i64 nd = nodes[cn].d;
        u64 same_n = (((u64)na ^ (u64)pa) | ((u64)nb ^ (u64)pb)) |
                     (((u64)nc ^ (u64)pc) | ((u64)nd ^ (u64)pd));
        if (same_n == 0ULL) {
          cn = nodes[cn].child_neg;
        } else {
          u64 opp_n = (((u64)na ^ (u64)(0LL - pa)) | ((u64)nb ^ (u64)(0LL - pb))) |
                      (((u64)nc ^ (u64)(0LL - pc)) | ((u64)nd ^ (u64)(0LL - pd)));
          if (opp_n == 0ULL) {
            cn = nodes[cn].child_pos;
          }
        }
      }
      if (nodes[cp].is_leaf == 0ULL) {
        i64 qa = nodes[cp].a;
        i64 qb = nodes[cp].b;
        i64 qc = nodes[cp].c;
        i64 qd = nodes[cp].d;
        u64 same_p = (((u64)qa ^ (u64)pa) | ((u64)qb ^ (u64)pb)) |
                     (((u64)qc ^ (u64)pc) | ((u64)qd ^ (u64)pd));
        if (same_p == 0ULL) {
          cp = nodes[cp].child_pos;
        } else {
          u64 opp_p = (((u64)qa ^ (u64)(0LL - pa)) | ((u64)qb ^ (u64)(0LL - pb))) |
                      (((u64)qc ^ (u64)(0LL - pc)) | ((u64)qd ^ (u64)(0LL - pd)));
          if (opp_p == 0ULL) {
            cp = nodes[cp].child_neg;
          }
        }
      }
      if (nodes[cn].is_leaf == 1ULL && nodes[cp].is_leaf == 1ULL &&
          nodes[cn].solid == nodes[cp].solid) {
        u64 col_sol = nodes[cn].solid;
        nodes[rem].a = 0LL;
        nodes[rem].b = 0LL;
        nodes[rem].c = 0LL;
        nodes[rem].d = 0LL;
        nodes[rem].is_leaf = 1ULL;
        nodes[rem].solid = col_sol;
        nodes[rem].child_neg = 0ULL;
        nodes[rem].child_pos = 0ULL;
      } else {
        nodes[rem].child_neg = cn;
        nodes[rem].child_pos = cp;
      }
    }
  }
  if (nodes[0].is_leaf == 1ULL) return 1ULL;
  return n_nodes;
}

/* 6a. Helper: copy & shift B[0..n_b-1] into dst[n_a..n_a+n_b-1] (complementing on DIFF). */
u64 brep_bsp3d_graft_part_b(const BrepBsp3DNode *b, u64 n_b, u64 n_a, u64 op,
                            BrepBsp3DNode *dst) {
  u64 j = 0ULL;
  while (j < n_b) {
    u64 idx = n_a + j;
    i64 ba = b[j].a;
    i64 bb = b[j].b;
    i64 bc = b[j].c;
    i64 bd = b[j].d;
    u64 bl = b[j].is_leaf;
    u64 bsol = b[j].solid;
    u64 bcn = 0ULL;
    u64 bcp = 0ULL;
    if (bl == 1ULL) {
      if (op == BREP_OP_DIFF) {
        bsol = 1ULL - bsol;
      }
    } else {
      bcn = n_a + b[j].child_neg;
      bcp = n_a + b[j].child_pos;
    }
    dst[idx].a = ba;
    dst[idx].b = bb;
    dst[idx].c = bc;
    dst[idx].d = bd;
    dst[idx].is_leaf = bl;
    dst[idx].solid = bsol;
    dst[idx].child_neg = bcn;
    dst[idx].child_pos = bcp;
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 6. Total linear-space iterative flat-array BSP Boolean producer (UNION/INTER/DIFF). */
u64 brep_bsp3d_boolean_merge(const BrepBsp3DNode *a, u64 n_a,
                             const BrepBsp3DNode *b, u64 n_b,
                             u64 op, BrepBsp3DBuf *out) {
  if (op > BREP_OP_DIFF) return BREP_ERR_CERT_FAIL;
  if (brep_bsp3d_check_tree_wf(a, n_a) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_bsp3d_check_tree_wf(b, n_b) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 total = n_a + n_b;
  if (total > BREP_BSP3D_MAX_COUNT) return BREP_ERR_CAPACITY;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (total > cap) return BREP_ERR_CAPACITY;
  i64 b0_a = b[0].a;
  i64 b0_b = b[0].b;
  i64 b0_c = b[0].c;
  i64 b0_d = b[0].d;
  u64 b0_leaf = b[0].is_leaf;
  u64 b0_sol = b[0].solid;
  u64 b0_cn = 0ULL;
  u64 b0_cp = 0ULL;
  if (b0_leaf == 1ULL) {
    if (op == BREP_OP_DIFF) {
      b0_sol = 1ULL - b0_sol;
    }
  } else {
    b0_cn = n_a + b[0].child_neg;
    b0_cp = n_a + b[0].child_pos;
  }
  u64 i = 0ULL;
  while (i < n_a) {
    i64 oa = a[i].a;
    i64 ob = a[i].b;
    i64 oc = a[i].c;
    i64 od = a[i].d;
    u64 ol = a[i].is_leaf;
    u64 osol = a[i].solid;
    u64 ocn = a[i].child_neg;
    u64 ocp = a[i].child_pos;
    u64 graft = 0ULL;
    if (ol == 1ULL) {
      if (op == BREP_OP_UNION) {
        if (osol == 0ULL) graft = 1ULL;
      } else {
        if (osol == 1ULL) graft = 1ULL;
      }
    }
    if (graft == 1ULL) {
      oa = b0_a;
      ob = b0_b;
      oc = b0_c;
      od = b0_d;
      ol = b0_leaf;
      osol = b0_sol;
      ocn = b0_cn;
      ocp = b0_cp;
    }
    dst[i].a = oa;
    dst[i].b = ob;
    dst[i].c = oc;
    dst[i].d = od;
    dst[i].is_leaf = ol;
    dst[i].solid = osol;
    dst[i].child_neg = ocn;
    dst[i].child_pos = ocp;
    i = i + 1ULL;
  }
  brep_bsp3d_graft_part_b(b, n_b, n_a, op, dst);
  u64 final_n = brep_bsp3d_prune_inplace(dst, total);
  out->count = final_n;
  return BREP_OK;
}

/* 7. Convex 3D integer polygon-vs-plane classifier (BACK/FRONT/COPL_SAME/COPL_OPP/SPAN/ERR). */
u64 brep_bsp3d_classify_poly(const BrepBsp3DPoly *poly,
                             const BrepBsp3DVert *verts, u64 n_verts,
                             const BrepBsp3DNode *plane_nd) {
  if (n_verts > BREP_BSP3D_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 vs = poly->v_start;
  u64 vc = poly->v_count;
  if (vc < 3ULL || vs > n_verts || vc > n_verts - vs) return BREP_ERR_CERT_FAIL;
  i64 pa = poly->a;
  i64 pb = poly->b;
  i64 pc = poly->c;
  i64 pd = poly->d;
  if (((u64)pa + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)pb + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)pc + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if ((((u64)pa | (u64)pb) | (u64)pc) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)pd + BREP_BSP3D_PLANE_D_BOUND) > BREP_BSP3D_PLANE_D_SPAN) return BREP_ERR_CERT_FAIL;
  i64 qa = plane_nd->a;
  i64 qb = plane_nd->b;
  i64 qc = plane_nd->c;
  i64 qd = plane_nd->d;
  if (((u64)qa + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)qb + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)qc + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if ((((u64)qa | (u64)qb) | (u64)qc) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)qd + BREP_BSP3D_PLANE_D_BOUND) > BREP_BSP3D_PLANE_D_SPAN) return BREP_ERR_CERT_FAIL;
  u64 has_neg = 0ULL;
  u64 has_pos = 0ULL;
  u64 k = 0ULL;
  while (k < vc) {
    u64 vi = vs + k;
    i64 s = brep_bsp3d_eval_plane(plane_nd, verts[vi].x, verts[vi].y, verts[vi].z);
    if (s == BREP_BSP3D_EVAL_ERR) return BREP_ERR_CERT_FAIL;
    if (s < 0LL) {
      has_neg = 1ULL;
    } else {
      if (s > 0LL) {
        has_pos = 1ULL;
      }
    }
    k = k + 1ULL;
  }
  if (has_neg == 1ULL && has_pos == 1ULL) return BREP_BSP3D_POLY_SPANNING;
  if (has_neg == 1ULL) return BREP_BSP3D_POLY_BACK;
  if (has_pos == 1ULL) return BREP_BSP3D_POLY_FRONT;
  i64 dot = pa * qa + pb * qb + pc * qc;
  if (dot > 0LL) return BREP_BSP3D_POLY_COPLANAR_SAME;
  if (dot < 0LL) return BREP_BSP3D_POLY_COPLANAR_OPP;
  return BREP_ERR_CERT_FAIL;
}

/* 7b. Fail-closed polygon well-formedness validator (bounds, non-zero normal, vertex range). */
u64 brep_bsp3d_check_poly_wf(const BrepBsp3DPoly *poly,
                             const BrepBsp3DVert *verts, u64 n_verts) {
  if (n_verts > BREP_BSP3D_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 vc = poly->v_count;
  if (vc < 3ULL) return BREP_ERR_CERT_FAIL;
  u64 vs = poly->v_start;
  if (vs > n_verts) return BREP_ERR_CERT_FAIL;
  if (vc > n_verts - vs) return BREP_ERR_CERT_FAIL;
  i64 pa = poly->a;
  i64 pb = poly->b;
  i64 pc = poly->c;
  i64 pd = poly->d;
  if (((u64)pa + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)pb + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)pc + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)pd + BREP_BSP3D_PLANE_D_BOUND) > BREP_BSP3D_PLANE_D_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)pa | (u64)pb | (u64)pc) == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 k = 0ULL;
  while (k < vc) {
    u64 vi = vs + k;
    i64 vx = verts[vi].x;
    i64 vy = verts[vi].y;
    i64 vz = verts[vi].z;
    if (((u64)vx + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vy + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vz + BREP_BSP3D_COORD_BOUND) > BREP_BSP3D_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 8. Single-sided polygon classification in a well-formed flat BSP DAG
 * (probe_sign=0 probes -eps*n_F, probe_sign=1 probes +eps*n_F). */
u64 brep_bsp3d_classify_poly_sided(const BrepBsp3DPoly *poly,
                                   const BrepBsp3DVert *verts, u64 n_verts,
                                   const BrepBsp3DNode *tree, u64 n_nodes,
                                   u64 probe_sign) {
  if (brep_bsp3d_check_poly_wf(poly, verts, n_verts) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 idx = 0ULL;
  while (idx < n_nodes) {
    if (tree[idx].is_leaf == 1ULL) {
      return tree[idx].solid;
    }
    u64 side = brep_bsp3d_classify_poly(poly, verts, n_verts, &tree[idx]);
    if (side == BREP_BSP3D_POLY_BACK) {
      idx = tree[idx].child_neg;
    } else {
      if (side == BREP_BSP3D_POLY_FRONT) {
        idx = tree[idx].child_pos;
      } else {
        if (side == BREP_BSP3D_POLY_COPLANAR_SAME) {
          if (probe_sign == 0ULL) {
            idx = tree[idx].child_neg;
          } else {
            idx = tree[idx].child_pos;
          }
        } else {
          if (side == BREP_BSP3D_POLY_COPLANAR_OPP) {
            if (probe_sign == 0ULL) {
              idx = tree[idx].child_pos;
            } else {
              idx = tree[idx].child_neg;
            }
          } else {
            if (side == BREP_BSP3D_POLY_SPANNING) {
              return BREP_BSP3D_FACE_SPLIT_NEEDED;
            }
            return BREP_ERR_CERT_FAIL;
          }
        }
      }
    }
  }
  return BREP_ERR_CERT_FAIL;
}

/* 9. Exact coplanar tie-breaking polygon-in-tree classifier (DISCARD/KEEP/SPLIT_NEEDED/ERR). */
u64 brep_bsp3d_classify_poly_in_tree(const BrepBsp3DPoly *poly,
                                     const BrepBsp3DVert *verts, u64 n_verts,
                                     const BrepBsp3DNode *tree, u64 n_nodes,
                                     u64 op) {
  if (op > BREP_OP_DIFF) return BREP_ERR_CERT_FAIL;
  u64 src = poly->src_solid;
  if (src > 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_bsp3d_check_tree_wf(tree, n_nodes) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (src == 0ULL) {
    if (op == BREP_OP_UNION) {
      u64 sp = brep_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 1ULL);
      if (sp == 0ULL) return BREP_BSP3D_FACE_KEEP;
      if (sp == 1ULL) return BREP_BSP3D_FACE_DISCARD;
      return sp;
    }
    u64 sn = brep_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 0ULL);
    if (op == BREP_OP_INTER) {
      if (sn == 1ULL) return BREP_BSP3D_FACE_KEEP;
      if (sn == 0ULL) return BREP_BSP3D_FACE_DISCARD;
      return sn;
    }
    if (sn == 0ULL) return BREP_BSP3D_FACE_KEEP;
    if (sn == 1ULL) return BREP_BSP3D_FACE_DISCARD;
    return sn;
  }
  u64 sn = brep_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 0ULL);
  if (sn >= 2ULL) return sn;
  u64 sp = brep_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 1ULL);
  if (sp >= 2ULL) return sp;
  if (op == BREP_OP_UNION) {
    if (sn == 0ULL && sp == 0ULL) return BREP_BSP3D_FACE_KEEP;
    return BREP_BSP3D_FACE_DISCARD;
  }
  if (sn == 1ULL && sp == 1ULL) return BREP_BSP3D_FACE_KEEP;
  return BREP_BSP3D_FACE_DISCARD;
}

/* 10. Batch boundary face filter with automatic normal flip for DIFF cavity walls from B. */
u64 brep_bsp3d_filter_faces(const BrepBsp3DPolySet *src,
                            const BrepBsp3DNode *tree, u64 n_nodes,
                            u64 op, BrepBsp3DPolyBuf *out) {
  if (op > BREP_OP_DIFF) return BREP_ERR_CERT_FAIL;
  if (brep_bsp3d_check_tree_wf(tree, n_nodes) != BREP_OK) return BREP_ERR_CERT_FAIL;
  const BrepBsp3DPoly *polys = src->polys;
  u64 n_polys = src->n_polys;
  const BrepBsp3DVert *verts = src->verts;
  u64 n_verts = src->n_verts;
  if (n_polys > BREP_BSP3D_MAX_COUNT || n_verts > BREP_BSP3D_MAX_COUNT) {
    return BREP_ERR_CERT_FAIL;
  }
  BrepBsp3DPoly *dst = out->polys;
  u64 cap = out->cap;
  u64 kept = 0ULL;
  u64 splits = 0ULL;
  u64 i = 0ULL;
  while (i < n_polys) {
    u64 cls = brep_bsp3d_classify_poly_in_tree(&polys[i], verts, n_verts, tree, n_nodes, op);
    if (cls == BREP_ERR_CERT_FAIL) return BREP_ERR_CERT_FAIL;
    if (cls == BREP_BSP3D_FACE_KEEP) {
      if (kept >= cap) return BREP_ERR_CAPACITY;
      i64 pa = polys[i].a;
      i64 pb = polys[i].b;
      i64 pc = polys[i].c;
      i64 pd = polys[i].d;
      u64 vs = polys[i].v_start;
      u64 vc = polys[i].v_count;
      u64 ss = polys[i].src_solid;
      u64 fid = polys[i].face_id;
      if (op == BREP_OP_DIFF && ss == 1ULL) {
        pa = 0LL - pa;
        pb = 0LL - pb;
        pc = 0LL - pc;
        pd = 0LL - pd;
      }
      dst[kept].a = pa;
      dst[kept].b = pb;
      dst[kept].c = pc;
      dst[kept].d = pd;
      dst[kept].v_start = vs;
      dst[kept].v_count = vc;
      dst[kept].src_solid = ss;
      dst[kept].face_id = fid;
      kept = kept + 1ULL;
    } else {
      if (cls == BREP_BSP3D_FACE_SPLIT_NEEDED) {
        splits = splits + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  out->count = kept;
  out->splits = splits;
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Phase-5a 3D Polyhedral BSP/Nef C0 module (`12` fns). -/
def brepBsp3DMod : Module :=
  { fns := brepBsp3D_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.Bsp3D
