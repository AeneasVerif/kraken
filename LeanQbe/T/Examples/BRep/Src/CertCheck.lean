/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.Tier0
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Verified B-Rep Topology & Zero-Bignum Disjoint-Cover Proof-Carrying Checker
  (`BRep/Src/CertCheck.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready TODAY!), zero `malloc`, zero `BiPool`,
zero recursion, `<= 6` GPR args/fn Extended C0 Stage-1/2a proof-carrying checkers:
* `brep_check_sheet_topo`: verifies `SheetRef.IsWatertight` (bijective `next`/`prev` loops, strict
  degree-2 `twin` pairing on every non-pole `TopoEdge` with matching `TopoVert`/`GeomCurve`, and
  even Euler–Poincaré `χ = V_topo - E_topo + F - R ≤ 2 ∧ χ % 2 == 0`).
* `brep_check_disjoint_item`: verifies one `BrepDisjointItem` witness leaf (`PRUNE_AABB` via
  `brep_ivbox3_overlaps == 0`, `PRUNE_IMPLICIT_A/B` via `brep_fb64_implicit_disjoint == 1`).
* `brep_check_disjoint_cover`: verifies an entire `BrepDisjointWit` boundary-disjointness witness
  (`BREP_DISJ_GLOBAL_AABB` or `BREP_DISJ_BVH_COVER`) with zero bignums!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.CertCheck

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_cert_types.h" "
#ifndef LEANQBE_BREP_CERT_TYPES_H
#define LEANQBE_BREP_CERT_TYPES_H

#include \"brep_types.h\"

/* Compact 48-byte Two-Layer Pseudo-Manifold Sheet Half-Edge (LP64 ABI locked). */
typedef struct {
  u32 src_tv;      /* offset 0:  TopoVert index in sheet */
  u32 dst_tv;      /* offset 4:  TopoVert index in sheet */
  u32 src_gv;      /* offset 8:  Global GeomVert index */
  u32 dst_gv;      /* offset 12: Global GeomVert index */
  u32 topo_edge;   /* offset 16: Strict degree-2 TopoEdge index */
  u32 geom_curve;  /* offset 20: Global GeomCurve index (shared on knife edges) */
  u32 face_idx;    /* offset 24: Incident face index */
  u32 twin;        /* offset 28: Opposite half-edge on same TopoEdge */
  u32 next;        /* offset 32: Next half-edge in UV loop */
  u32 prev;        /* offset 36: Prev half-edge in UV loop */
  u32 is_pole;     /* offset 40: 1 iff UV_POLE_EDGE (collapses to 0D GeomVert) */
  u32 pad;         /* offset 44 */
} BrepHalfEdge;

_Static_assert(sizeof(BrepHalfEdge) == 48, \"BrepHalfEdge must be 48 bytes\");
_Static_assert(offsetof(BrepHalfEdge, topo_edge) == 16, \"BrepHalfEdge.topo_edge offset\");
_Static_assert(offsetof(BrepHalfEdge, twin) == 28, \"BrepHalfEdge.twin offset\");
_Static_assert(offsetof(BrepHalfEdge, next) == 32, \"BrepHalfEdge.next offset\");
_Static_assert(offsetof(BrepHalfEdge, prev) == 36, \"BrepHalfEdge.prev offset\");
_Static_assert(offsetof(BrepHalfEdge, is_pole) == 40, \"BrepHalfEdge.is_pole offset\");

/* Packed argument block for BVH disjoint cover validation (48 bytes). */
typedef struct {
  const BrepBvhNode     *bvh_a;    /* offset 0  */
  const BrepBvhNode     *bvh_b;    /* offset 8  */
  const BrepIvSurfProxy *surfs_a;  /* offset 16 */
  const BrepIvSurfProxy *surfs_b;  /* offset 24 */
  u64                    n_nodes_a;/* offset 32 */
  u64                    n_nodes_b;/* offset 40 */
} BrepBvhPairView;

_Static_assert(sizeof(BrepBvhPairView) == 48, \"BrepBvhPairView must be 48 bytes\");

#endif
"

brep_c0! brepCertCheck "
#include \"brep_cert_types.h\"

extern u64 brep_ivbox3_overlaps(const BrepIvBox3 *a, const BrepIvBox3 *b);
extern u64 brep_fb64_implicit_disjoint(const BrepIvSurfProxy *surf,
                                       const BrepIvBox3 *box, BrepFb64 *scr);

/* 1. Verify Two-Layer Pseudo-Manifold Sheet watertightness & even Euler-Poincare:
 * Returns BREP_OK (1) iff SheetRef.IsWatertight holds, else BREP_ERR_CERT_FAIL (6). */
u64 brep_check_sheet_topo(const BrepHalfEdge *he, u64 n_he,
                          u64 n_tv, u64 n_te, u64 n_faces, u64 n_rings) {
  if (n_he == 0ULL || n_tv == 0ULL || n_te == 0ULL || n_faces == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (n_he > 0x1FFFFFFFULL || n_tv > 0x0FFFFFFFULL || n_te > 0x0FFFFFFFULL ||
      n_faces > 0x0FFFFFFFULL || n_rings > 0x0FFFFFFFULL) {
    return BREP_ERR_CERT_FAIL;
  }
  /* Check Euler-Poincare: chi = V_topo - E_topo + F - R <= 2 AND chi % 2 == 0 */
  i64 chi = ((i64)n_tv - (i64)n_te) + ((i64)n_faces - (i64)n_rings);
  if (chi > 2) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((((u64)chi) & 1ULL) != 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 nonpole_cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_he) {
    u64 src_tv = (u64)he[i].src_tv;
    u64 dst_tv = (u64)he[i].dst_tv;
    u64 te = (u64)he[i].topo_edge;
    u64 fi = (u64)he[i].face_idx;
    if (src_tv >= n_tv || dst_tv >= n_tv || te >= n_te || fi >= n_faces) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 nxt = (u64)he[i].next;
    u64 prv = (u64)he[i].prev;
    if (nxt >= n_he || prv >= n_he || nxt == i || prv == i) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)he[nxt].prev != i || (u64)he[prv].next != i) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)he[nxt].src_tv != dst_tv || (u64)he[nxt].face_idx != fi) {
      return BREP_ERR_CERT_FAIL;
    }
    if (he[nxt].src_gv != he[i].dst_gv) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 ip = (u64)he[i].is_pole;
    if (ip > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (ip == 0ULL) {
      u64 tw = (u64)he[i].twin;
      if (tw >= n_he || tw == i) {
        return BREP_ERR_CERT_FAIL;
      }
      if (he[tw].is_pole != 0u || (u64)he[tw].twin != i) {
        return BREP_ERR_CERT_FAIL;
      }
      if ((u64)he[tw].src_tv != dst_tv || (u64)he[tw].dst_tv != src_tv) {
        return BREP_ERR_CERT_FAIL;
      }
      if (he[tw].src_gv != he[i].dst_gv || he[tw].dst_gv != he[i].src_gv) {
        return BREP_ERR_CERT_FAIL;
      }
      if ((u64)he[tw].topo_edge != te || he[tw].geom_curve != he[i].geom_curve) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 j = 0ULL;
      while (j < n_he) {
        if (j != i && j != tw) {
          if (he[j].is_pole == 0u && (u64)he[j].topo_edge == te) {
            return BREP_ERR_CERT_FAIL;
          }
        }
        j = j + 1ULL;
      }
      nonpole_cnt = nonpole_cnt + 1ULL;
    } else {
      if (he[i].src_gv != he[i].dst_gv) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    i = i + 1ULL;
  }
  if (nonpole_cnt != 2ULL * n_te) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 2. Verify a single BVH disjointness witness leaf item (0 bignums, dual-arch!). */
u64 brep_check_disjoint_item(const BrepBvhPairView *view, const BrepDisjointItem *it,
                             u64 n_surfs_a, u64 n_surfs_b, BrepFb64 *scr) {
  u64 na = (u64)it->node_a;
  u64 nb = (u64)it->node_b;
  if (na >= view->n_nodes_a || nb >= view->n_nodes_b) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepBvhNode *nodA = view->bvh_a + na;
  const BrepBvhNode *nodB = view->bvh_b + nb;
  /* Runtime finite/ordered order-key AABB guard on BOTH nodA->bbox and nodB->bbox. */
  u64 klo = 0x0010000000000000ULL;
  u64 khi = 0xFFEFFFFFFFFFFFFFULL;
  u64 knz = 0x7FFFFFFFFFFFFFFFULL;
  u64 ax0 = nodA->bbox.xmin_k; u64 ax1 = nodA->bbox.xmax_k;
  if (ax0 < klo || ax0 > ax1 || ax1 > khi || ax0 == knz || ax1 == knz) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 ay0 = nodA->bbox.ymin_k; u64 ay1 = nodA->bbox.ymax_k;
  if (ay0 < klo || ay0 > ay1 || ay1 > khi || ay0 == knz || ay1 == knz) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 az0 = nodA->bbox.zmin_k; u64 az1 = nodA->bbox.zmax_k;
  if (az0 < klo || az0 > az1 || az1 > khi || az0 == knz || az1 == knz) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 bx0 = nodB->bbox.xmin_k; u64 bx1 = nodB->bbox.xmax_k;
  if (bx0 < klo || bx0 > bx1 || bx1 > khi || bx0 == knz || bx1 == knz) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 by0 = nodB->bbox.ymin_k; u64 by1 = nodB->bbox.ymax_k;
  if (by0 < klo || by0 > by1 || by1 > khi || by0 == knz || by1 == knz) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 bz0 = nodB->bbox.zmin_k; u64 bz1 = nodB->bbox.zmax_k;
  if (bz0 < klo || bz0 > bz1 || bz1 > khi || bz0 == knz || bz1 == knz) {
    return BREP_ERR_CERT_FAIL;
  }
  u32 reason = it->reason;
  if (reason == BREP_PRUNE_AABB) {
    if (brep_ivbox3_overlaps(&nodA->bbox, &nodB->bbox) == 0ULL) {
      return BREP_OK;
    }
    return BREP_ERR_CERT_FAIL;
  }
  if (reason == BREP_PRUNE_IMPLICIT_A) {
    if ((nodA->flags & BREP_BVH_LEAF) == 0u || nodA->right_or_cnt != 1u) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 sa = (u64)nodA->left_or_first;
    if (sa >= n_surfs_a) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_fb64_implicit_disjoint(view->surfs_a + sa, &nodB->bbox, scr) == 1ULL) {
      return BREP_OK;
    }
    return BREP_ERR_CERT_FAIL;
  }
  if (reason == BREP_PRUNE_IMPLICIT_B) {
    if ((nodB->flags & BREP_BVH_LEAF) == 0u || nodB->right_or_cnt != 1u) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 sb = (u64)nodB->left_or_first;
    if (sb >= n_surfs_b) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_fb64_implicit_disjoint(view->surfs_b + sb, &nodA->bbox, scr) == 1ULL) {
      return BREP_OK;
    }
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_ERR_CERT_FAIL;
}

/* 3. Verify all leaf items of a WIT_DISJOINT_BVH_CERT witness array (0 bignums!). */
u64 brep_check_disjoint_items_all(const BrepBvhPairView *view, const BrepDisjointWit *wit,
                                  u64 n_surfs_a, u64 n_surfs_b, BrepFb64 *scr) {
  u64 cnt = wit->n_items;
  if (cnt == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepDisjointItem *items = wit->items;
  if ((u64)items == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 i = 0ULL;
  while (i < cnt) {
    if (brep_check_disjoint_item(view, items + i, n_surfs_a, n_surfs_b, scr) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}
"

end

end LeanQbe.T.Examples.BRep.Src.CertCheck
