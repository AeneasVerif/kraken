/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab

/-!
# Verified Exact B-Rep Core ABI Types & Constants (`BRep/Src/Header.lean`)

LP64 ABI-locked C0 header (`brep_types.h`) shared across all verified B-Rep modules:
* Status return codes (`BREP_ERR_OOM` .. `BREP_ERR_CERT_FAIL`) & Boolean op tags (`BREP_OP_*`)
* Tier -1 / Tier 0 pure-GPR dual-arch non-bignum filter caches:
  - `BrepFb64` (`16 B`): 60-bit shared-exponent pure-GPR ball (`0` `BiPool`, Amd64 + Arm64)
  - `BrepIvBox2` (`32 B`) & `BrepIvBox3` (`48 B`): monotonic `u64` IEEE-754 order-key AABBs
  - `BrepBvhNode` (`64 B`): flat 1-cache-line iterative BVH node
  - `BrepDop14` (`112 B`): 7-axis 14-DOP shell bounding slab
  - `BrepIvSurfProxy` (`224 B`): centered-form plane / quadric implicit sign filter proxy
  - `BrepDisjointItem` (`40 B`) & `BrepDisjointWit` (`64 B`): proof-carrying disjointness witness

Strictly data-pure public interface (`0` proof/spec/lemma/ISA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "brep_types.h" "
#ifndef LEANQBE_BREP_TYPES_H
#define LEANQBE_BREP_TYPES_H

/* Return codes (total fail-safe C0 ABI, 0 exits) */
#define BREP_ERR_OOM         0ULL
#define BREP_OK              1ULL
#define BREP_ERR_BUDGET      2ULL
#define BREP_ERR_DEGENERATE  3ULL
#define BREP_ERR_UNSUPPORTED 4ULL
#define BREP_ERR_CAPACITY    5ULL
#define BREP_ERR_CERT_FAIL   6ULL

/* Regularized CSG Boolean operation tags */
#define BREP_OP_UNION        0ULL
#define BREP_OP_INTER        1ULL
#define BREP_OP_DIFF         2ULL

/* Point-in-solid classification tags */
#define BREP_CLASS_OUTSIDE     0ULL
#define BREP_CLASS_INSIDE      1ULL
#define BREP_CLASS_ON_BOUNDARY 2ULL

/* Pure-GPR 60-bit shared-exponent ball constants */
#define BREP_FB64_INDET      0xFFFFFFFFu
#define BREP_FB64_MAX_RAD    0x3FFFFFFFu
#define BREP_FB64_MAX_EXP    536870912

typedef struct {
  i64 mid_m;
  u32 rad_m;
  i32 exp;
} BrepFb64;

_Static_assert(sizeof(BrepFb64) == 16, \"BrepFb64 must be 16 bytes\");
_Static_assert(offsetof(BrepFb64, mid_m) == 0, \"BrepFb64.mid_m offset\");
_Static_assert(offsetof(BrepFb64, rad_m) == 8, \"BrepFb64.rad_m offset\");
_Static_assert(offsetof(BrepFb64, exp) == 12, \"BrepFb64.exp offset\");

typedef struct {
  u64 umin_k;
  u64 umax_k;
  u64 vmin_k;
  u64 vmax_k;
} BrepIvBox2;

_Static_assert(sizeof(BrepIvBox2) == 32, \"BrepIvBox2 must be 32 bytes\");
_Static_assert(offsetof(BrepIvBox2, umin_k) == 0, \"BrepIvBox2.umin_k offset\");
_Static_assert(offsetof(BrepIvBox2, vmax_k) == 24, \"BrepIvBox2.vmax_k offset\");

typedef struct {
  u64 xmin_k;
  u64 xmax_k;
  u64 ymin_k;
  u64 ymax_k;
  u64 zmin_k;
  u64 zmax_k;
} BrepIvBox3;

_Static_assert(sizeof(BrepIvBox3) == 48, \"BrepIvBox3 must be 48 bytes\");
_Static_assert(offsetof(BrepIvBox3, xmin_k) == 0, \"BrepIvBox3.xmin_k offset\");
_Static_assert(offsetof(BrepIvBox3, xmax_k) == 8, \"BrepIvBox3.xmax_k offset\");
_Static_assert(offsetof(BrepIvBox3, ymin_k) == 16, \"BrepIvBox3.ymin_k offset\");
_Static_assert(offsetof(BrepIvBox3, ymax_k) == 24, \"BrepIvBox3.ymax_k offset\");
_Static_assert(offsetof(BrepIvBox3, zmin_k) == 32, \"BrepIvBox3.zmin_k offset\");
_Static_assert(offsetof(BrepIvBox3, zmax_k) == 40, \"BrepIvBox3.zmax_k offset\");

#define BREP_BVH_LEAF 1u

typedef struct {
  BrepIvBox3 bbox;
  u32        left_or_first;
  u32        right_or_cnt;
  u32        flags;
  u32        pad;
} BrepBvhNode;

_Static_assert(sizeof(BrepBvhNode) == 64, \"BrepBvhNode must be 64 bytes\");
_Static_assert(offsetof(BrepBvhNode, bbox) == 0, \"BrepBvhNode.bbox offset\");
_Static_assert(offsetof(BrepBvhNode, left_or_first) == 48, \"BrepBvhNode.left_or_first offset\");
_Static_assert(offsetof(BrepBvhNode, right_or_cnt) == 52, \"BrepBvhNode.right_or_cnt offset\");
_Static_assert(offsetof(BrepBvhNode, flags) == 56, \"BrepBvhNode.flags offset\");

typedef struct {
  u64 lo_k[7];
  u64 hi_k[7];
} BrepDop14;

_Static_assert(sizeof(BrepDop14) == 112, \"BrepDop14 must be 112 bytes\");
_Static_assert(offsetof(BrepDop14, lo_k) == 0, \"BrepDop14.lo_k offset\");
_Static_assert(offsetof(BrepDop14, hi_k) == 56, \"BrepDop14.hi_k offset\");

#define BREP_PROXY_NONE    0ULL
#define BREP_PROXY_PLANE   1ULL
#define BREP_PROXY_QUADRIC 2ULL

typedef struct {
  u64      kind;
  u64      flags;
  BrepFb64 center[3];
  BrepFb64 coeff[10];
} BrepIvSurfProxy;

_Static_assert(sizeof(BrepIvSurfProxy) == 224, \"BrepIvSurfProxy must be 224 bytes\");
_Static_assert(offsetof(BrepIvSurfProxy, kind) == 0, \"BrepIvSurfProxy.kind offset\");
_Static_assert(offsetof(BrepIvSurfProxy, center) == 16, \"BrepIvSurfProxy.center offset\");
_Static_assert(offsetof(BrepIvSurfProxy, coeff) == 64, \"BrepIvSurfProxy.coeff offset\");

#define BREP_PRUNE_AABB        1u
#define BREP_PRUNE_SEP_PLANE   2u
#define BREP_PRUNE_IMPLICIT_A  3u
#define BREP_PRUNE_IMPLICIT_B  4u

typedef struct {
  u32 node_a;
  u32 node_b;
  u32 reason;
  u32 sign_and_depth;
  u64 sep_nx_bits;
  u64 sep_ny_bits;
  u64 sep_nz_bits;
} BrepDisjointItem;

_Static_assert(sizeof(BrepDisjointItem) == 40, \"BrepDisjointItem must be 40 bytes\");
_Static_assert(offsetof(BrepDisjointItem, node_a) == 0, \"BrepDisjointItem.node_a offset\");
_Static_assert(offsetof(BrepDisjointItem, sep_nx_bits) == 16,
               \"BrepDisjointItem.sep_nx_bits offset\");

#define BREP_DISJ_GLOBAL_AABB 1ULL
#define BREP_DISJ_GLOBAL_SEP  2ULL
#define BREP_DISJ_BVH_COVER   3ULL

typedef struct {
  u64               mode;
  u64               n_items;
  BrepDisjointItem *items;
  u64               n_sheet_rays;
  u64              *sheet_rays;
  u32              *sheet_map;
  u64               global_sep[2];
} BrepDisjointWit;

_Static_assert(sizeof(BrepDisjointWit) == 64, \"BrepDisjointWit must be 64 bytes\");
_Static_assert(offsetof(BrepDisjointWit, mode) == 0, \"BrepDisjointWit.mode offset\");
_Static_assert(offsetof(BrepDisjointWit, global_sep) == 48, \"BrepDisjointWit.global_sep offset\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src
