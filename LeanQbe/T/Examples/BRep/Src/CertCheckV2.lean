/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Src.CertCheck
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.CertCheck
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage 2a Full 5-Part Proof-Carrying Boolean Verifier (`BRep/Src/CertCheckV2.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero `BiPool`,
zero recursion, `<= 6` GPR args/fn Extended C0 Stage-2a verifier extending
`BRep/Src/CertCheck.lean`:
* `brep_check_regop_bit`: exact `RegOp` truth table (`UNION=0`, `INTER=1`, `DIFF=2`).
* `brep_check_bvh_cover_tree`: O(|steps|) bottom-up cover-tree verifier lifting leaf disjointness
  (`brep_check_disjoint_items_all`) to global `SetDisjoint3 (GeomBoundary A) (GeomBoundary B)`.
* `brep_check_disjoint_sheet_map`: `Cond3` sheet bijection & cavity orientation-flip verifier for
  `WIT_DISJOINT_BVH_CERT` (`B01`, `B03`, `T12+`, `T19`; rejects `T22a/c/d`).
* `brep_check_ray_samples_all`: `Cond5` transverse ray-parity & zero infinity-winding verifier
  (rejects `T22d` globally inverted shells and `T22a/b/f` missing boundaries).
* `brep_check_uv_face_cover`: `Cond2 + Cond3` full dual-partition sub-face bijection, UV loop/hole
  orientation, and `RegOp` survival/flip parity verifier (`WIT_FULL_DUAL_PARTITION`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.CertCheckV2

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_cert_v2_types.h" "
#ifndef LEANQBE_BREP_CERT_V2_TYPES_H
#define LEANQBE_BREP_CERT_V2_TYPES_H

#include \"brep_cert_types.h\"

#define BREP_COVER_LEAF    0u
#define BREP_COVER_SPLIT_A 1u
#define BREP_COVER_SPLIT_B 2u

/* 32-byte bottom-up BVH disjointness cover-tree step (LP64 ABI locked). */
typedef struct {
  u32 kind;    /* offset 0:  0=LEAF(item_idx), 1=SPLIT_A(l,r), 2=SPLIT_B(l,r) */
  u32 node_a;  /* offset 4:  BVH A node index */
  u32 node_b;  /* offset 8:  BVH B node index */
  u32 child0;  /* offset 12: item_idx (LEAF) or left step < k (SPLIT) */
  u32 child1;  /* offset 16: right step < k (SPLIT) */
  u32 pad0;    /* offset 20 */
  u64 pad1;    /* offset 24 */
} BrepBvhCoverStep;

_Static_assert(sizeof(BrepBvhCoverStep) == 32, \"BrepBvhCoverStep must be 32 bytes\");
_Static_assert(offsetof(BrepBvhCoverStep, node_a) == 4, \"BrepBvhCoverStep.node_a offset\");
_Static_assert(offsetof(BrepBvhCoverStep, node_b) == 8, \"BrepBvhCoverStep.node_b offset\");
_Static_assert(offsetof(BrepBvhCoverStep, child0) == 12, \"BrepBvhCoverStep.child0 offset\");
_Static_assert(offsetof(BrepBvhCoverStep, child1) == 16, \"BrepBvhCoverStep.child1 offset\");

/* 32-byte Cond3 disjoint-boundary sheet map & orientation-flip witness (LP64 ABI locked). */
typedef struct {
  u32 origin_shell; /* offset 0:  0 = A, 1 = B */
  u32 origin_sheet; /* offset 4:  sheet index in A or B */
  u32 in_other;     /* offset 8:  certified membership bit in the other solid {0, 1} */
  u32 kept;         /* offset 12: 1 iff this sheet survives into C */
  u32 out_sheet;    /* offset 16: sequential output sheet index in C (when kept == 1) */
  u32 flip_orient;  /* offset 20: 1 iff face orientation is inverted (cavity in DIFF!) */
  u32 ray_in_a;     /* offset 24: certified interior witness bit in A {0, 1} */
  u32 ray_in_c;     /* offset 28: certified interior witness bit in C {0, 1} */
} BrepSheetMapEntry;

_Static_assert(sizeof(BrepSheetMapEntry) == 32, \"BrepSheetMapEntry must be 32 bytes\");

/* 32-byte Cond5 certified generic ray-parity witness sample (LP64 ABI locked). */
typedef struct {
  u32 in_a;        /* offset 0:  {0, 1} */
  u32 in_b;        /* offset 4:  {0, 1} */
  u32 in_c;        /* offset 8:  {0, 1} */
  u32 transverse;  /* offset 12: 1 iff ray-surface gcd(h, h') == 1 on all hits */
  u32 inf_wind_a;  /* offset 16: infinity winding of A along ray (must be 0) */
  u32 inf_wind_b;  /* offset 20: infinity winding of B along ray (must be 0) */
  u32 inf_wind_c;  /* offset 24: infinity winding of C along ray (must be 0) */
  u32 cell_id;     /* offset 28: connected component id */
} BrepRaySample;

_Static_assert(sizeof(BrepRaySample) == 32, \"BrepRaySample must be 32 bytes\");

/* 32-byte Cond2/Cond3 dual-partition sub-face provenance & UV loop witness (LP64 ABI locked). */
typedef struct {
  u32 origin_shell; /* offset 0:  0 = A, 1 = B */
  u32 origin_face;  /* offset 4:  parent face index in A or B */
  /* offset 8: 0 = strictly outside, 1 = strictly inside,
   *           2 = coplanar same normal, 3 = coplanar opposite normal */
  u32 in_other;
  u32 kept;         /* offset 12: 1 iff sub-face survives into C */
  u32 out_face;     /* offset 16: sequential output face index in C (when kept == 1) */
  u32 flip_orient;  /* offset 20: 1 iff face orientation flipped relative to parent */
  u32 uv_loops_ok;  /* offset 24: 1 iff outer CCW + all inner holes CW + non-empty rat wit */
  u32 no_cross_ok;  /* offset 28: 1 iff non-crossing against non-incident faces certified */
} BrepFaceMapEntry;

_Static_assert(sizeof(BrepFaceMapEntry) == 32, \"BrepFaceMapEntry must be 32 bytes\");

#endif
"

brep_c0! brepCertCheckV2 "
#include \"brep_cert_v2_types.h\"

/* 1. Exact Boolean truth-table check: RegOp(op, in_a, in_b) == in_c. */
u64 brep_check_regop_bit(u64 op, u64 in_a, u64 in_b, u64 in_c) {
  if (op > 2ULL || in_a > 1ULL || in_b > 1ULL || in_c > 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 want = 0ULL;
  if (op == BREP_OP_UNION) {
    want = in_a | in_b;
  } else {
    if (op == BREP_OP_INTER) {
      want = in_a & in_b;
    } else {
      want = in_a & (1ULL - in_b);
    }
  }
  return (in_c == want) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

/* 2. O(|steps|) bottom-up BVH disjointness cover-tree verifier (zero bignums, zero recursion!).
 * Given that every item in items[0..n_items) is already certified disjoint by
 * brep_check_disjoint_items_all, returning BREP_OK certifies root pair (0, 0) is disjoint! */
u64 brep_check_bvh_cover_tree(const BrepBvhPairView *view, const BrepDisjointItem *items,
                              u64 n_items, const BrepBvhCoverStep *steps, u64 n_steps) {
  if (n_steps == 0ULL || view->n_nodes_a == 0ULL || view->n_nodes_b == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepBvhNode *bvh_a = view->bvh_a;
  const BrepBvhNode *bvh_b = view->bvh_b;
  u64 na_tot = view->n_nodes_a;
  u64 nb_tot = view->n_nodes_b;
  u64 k = 0ULL;
  while (k < n_steps) {
    u32 kind = steps[k].kind;
    u64 na = (u64)steps[k].node_a;
    u64 nb = (u64)steps[k].node_b;
    if (na >= na_tot || nb >= nb_tot) {
      return BREP_ERR_CERT_FAIL;
    }
    if (kind == BREP_COVER_LEAF) {
      u64 idx = (u64)steps[k].child0;
      if (idx >= n_items) {
        return BREP_ERR_CERT_FAIL;
      }
      if ((u64)items[idx].node_a != na || (u64)items[idx].node_b != nb) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      u64 c0 = (u64)steps[k].child0;
      u64 c1 = (u64)steps[k].child1;
      if (c0 >= k || c1 >= k) {
        return BREP_ERR_CERT_FAIL;
      }
      if (kind == BREP_COVER_SPLIT_A) {
        if ((bvh_a[na].flags & BREP_BVH_LEAF) != 0u) {
          return BREP_ERR_CERT_FAIL;
        }
        u64 la = (u64)bvh_a[na].left_or_first;
        u64 ra = (u64)bvh_a[na].right_or_cnt;
        if ((u64)steps[c0].node_a != la || (u64)steps[c0].node_b != nb ||
            (u64)steps[c1].node_a != ra || (u64)steps[c1].node_b != nb) {
          return BREP_ERR_CERT_FAIL;
        }
      } else {
        if (kind == BREP_COVER_SPLIT_B) {
          if ((bvh_b[nb].flags & BREP_BVH_LEAF) != 0u) {
            return BREP_ERR_CERT_FAIL;
          }
          u64 lb = (u64)bvh_b[nb].left_or_first;
          u64 rb = (u64)bvh_b[nb].right_or_cnt;
          if ((u64)steps[c0].node_a != na || (u64)steps[c0].node_b != lb ||
              (u64)steps[c1].node_a != na || (u64)steps[c1].node_b != rb) {
            return BREP_ERR_CERT_FAIL;
          }
        } else {
          return BREP_ERR_CERT_FAIL;
        }
      }
    }
    k = k + 1ULL;
  }
  if (steps[n_steps - 1ULL].node_a != 0u || steps[n_steps - 1ULL].node_b != 0u) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 3. Cond3 disjoint-boundary sheet bijection & orientation-flip parity verifier.
 * Expects map[0..n_sheets_a + n_sheets_b) ordered with all A sheets first (0..n_sheets_a-1)
 * followed by all B sheets (0..n_sheets_b-1), and surviving sheets indexed 0..n_sheets_c-1! */
u64 brep_check_disjoint_sheet_map(u64 op, const BrepSheetMapEntry *map, u64 n_map,
                                  u64 n_sheets_a, u64 n_sheets_b, u64 n_sheets_c) {
  if (op > 2ULL || n_map == 0ULL || n_sheets_a == 0ULL || n_sheets_b == 0ULL ||
      n_sheets_a > 0x0FFFFFFFULL || n_sheets_b > 0x0FFFFFFFULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (op == BREP_OP_UNION && n_sheets_c == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (n_map != n_sheets_a + n_sheets_b) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 out_cnt = 0ULL;
  u64 any_outside = 0ULL;
  u64 i = 0ULL;
  while (i < n_map) {
    u64 sh = (u64)map[i].origin_shell;
    u64 idx = (u64)map[i].origin_sheet;
    u64 in_oth = (u64)map[i].in_other;
    u64 kept = (u64)map[i].kept;
    u64 flip = (u64)map[i].flip_orient;
    if (in_oth > 1ULL || kept > 1ULL || flip > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (i < n_sheets_a) {
      if (sh != 0ULL || idx != i) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      if (sh != 1ULL || idx != i - n_sheets_a) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    if (in_oth == 0ULL) {
      any_outside = 1ULL;
    }
    u64 want_kept = 0ULL;
    u64 want_flip = 0ULL;
    if (op == BREP_OP_UNION) {
      want_kept = 1ULL - in_oth;
      want_flip = 0ULL;
    } else {
      if (op == BREP_OP_INTER) {
        want_kept = in_oth;
        want_flip = 0ULL;
      } else {
        /* DIFF: A minus B keeps A outside B (flip=0) and B inside A (flip=1, cavity!). */
        if (sh == 0ULL) {
          want_kept = 1ULL - in_oth;
          want_flip = 0ULL;
        } else {
          want_kept = in_oth;
          want_flip = in_oth;
        }
      }
    }
    if (kept != want_kept || flip != want_flip) {
      return BREP_ERR_CERT_FAIL;
    }
    if (kept == 1ULL) {
      if ((u64)map[i].out_sheet != out_cnt) {
        return BREP_ERR_CERT_FAIL;
      }
      out_cnt = out_cnt + 1ULL;
    }
    u64 ra = (u64)map[i].ray_in_a;
    u64 rc = (u64)map[i].ray_in_c;
    u64 exp_ra = (sh == 0ULL) ? 1ULL : in_oth;
    if (ra != exp_ra) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 rb = (sh == 0ULL) ? in_oth : 1ULL;
    if (brep_check_regop_bit(op, ra, rb, rc) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  if (any_outside == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (out_cnt != n_sheets_c) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 4. Cond5 generic ray-parity & zero infinity-winding verifier across all cell samples. */
u64 brep_check_ray_samples_all(u64 op, const BrepRaySample *samples, u64 n_samples) {
  if (op > 2ULL || n_samples == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 i = 0ULL;
  while (i < n_samples) {
    if (samples[i].transverse != 1u ||
        samples[i].inf_wind_a != 0u ||
        samples[i].inf_wind_b != 0u ||
        samples[i].inf_wind_c != 0u) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_check_regop_bit(op, (u64)samples[i].in_a, (u64)samples[i].in_b,
                             (u64)samples[i].in_c) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 5. Cond2 + Cond3 dual-partition sub-face bijection, UV loop & RegOp survival verifier.
 * in_other: 0=OUTSIDE, 1=INSIDE, 2=COPLANAR_SAME_NORMAL, 3=COPLANAR_OPP_NORMAL. */
u64 brep_check_uv_face_cover(u64 op, const BrepFaceMapEntry *fmap, u64 n_fmap, u64 n_faces_c) {
  if (op > 2ULL || n_fmap == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (op == BREP_OP_UNION && n_faces_c == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 out_cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_fmap) {
    u64 sh = (u64)fmap[i].origin_shell;
    u64 cls = (u64)fmap[i].in_other;
    u64 kept = (u64)fmap[i].kept;
    u64 flip = (u64)fmap[i].flip_orient;
    if (sh > 1ULL || cls > 3ULL || kept > 1ULL || flip > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fmap[i].uv_loops_ok != 1u || fmap[i].no_cross_ok != 1u) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 want_kept = 0ULL;
    u64 want_flip = 0ULL;
    if (op == BREP_OP_UNION) {
      /* Keep A outside B, B outside A, and A coplanar-same (deduping B coplanar-same). */
      if (cls == 0ULL) { want_kept = 1ULL; want_flip = 0ULL; }
      if (cls == 2ULL && sh == 0ULL) { want_kept = 1ULL; want_flip = 0ULL; }
    } else {
      if (op == BREP_OP_INTER) {
        /* Keep A inside B, B inside A, and A coplanar-same (deduping B coplanar-same). */
        if (cls == 1ULL) { want_kept = 1ULL; want_flip = 0ULL; }
        if (cls == 2ULL && sh == 0ULL) { want_kept = 1ULL; want_flip = 0ULL; }
      } else {
        /* DIFF (A minus B): Keep A outside B (flip=0), B inside A (flip=1),
         * A coplanar-opp (flip=0). */
        if (sh == 0ULL) {
          if (cls == 0ULL || cls == 3ULL) { want_kept = 1ULL; want_flip = 0ULL; }
        } else {
          if (cls == 1ULL) { want_kept = 1ULL; want_flip = 1ULL; }
        }
      }
    }
    if (kept != want_kept || flip != want_flip) {
      return BREP_ERR_CERT_FAIL;
    }
    if (kept == 1ULL) {
      if ((u64)fmap[i].out_face != out_cnt) {
        return BREP_ERR_CERT_FAIL;
      }
      out_cnt = out_cnt + 1ULL;
    }
    i = i + 1ULL;
  }
  if (out_cnt != n_faces_c) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
"

def brepCertCheckV2Mod : Module :=
  { fns := brepCertCheckV2_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.CertCheckV2
