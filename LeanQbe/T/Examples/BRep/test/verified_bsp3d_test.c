/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 Silicon Unit Test for ALL 10 Exported Kernel-Verified Phase-5a 3D Polyhedral
 * BSP/Nef Boolean Producer Functions emitted by scripts/EmitBRepCertsAsm.lean
 * (--target bsp3d, from NativeBRepBsp3D.brepBsp3DReal; 12 verified fns total including 2 internal
 * helpers graft_part_b and classify_poly_sided):
 *   1. leanqbe_brep_bsp3d_eval_plane
 *   2. leanqbe_brep_bsp3d_check_tree_wf
 *   3. leanqbe_brep_bsp3d_point_in_tree
 *   4. leanqbe_brep_bsp3d_complement
 *   5. leanqbe_brep_bsp3d_prune_inplace
 *   6. leanqbe_brep_bsp3d_boolean_merge
 *   7. leanqbe_brep_bsp3d_classify_poly
 *   8. leanqbe_brep_bsp3d_check_poly_wf
 *   9. leanqbe_brep_bsp3d_classify_poly_in_tree
 *  10. leanqbe_brep_bsp3d_filter_faces
 *
 * Exercises coplanar flush unions (zero duplicate / zero Cond4 internal walls),
 * identical box A \ A = empty & half-box coplanar diff, kissing-edge/vertex L-brackets,
 * nested hollow box cavities (with automatic flipped cavity-wall normals), 3- and 4-step
 * chained CSG verified against an exact 1,331+ point analytical oracle, and adversarial
 * fail-closed tests under both -O3 -Wall -Wextra -Werror and ASan+UBSan+LSan!
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define BREP_OK             1ULL
#define BREP_ERR_CAPACITY   5ULL
#define BREP_ERR_CERT_FAIL  6ULL

#define BREP_OP_UNION       0ULL
#define BREP_OP_INTER       1ULL
#define BREP_OP_DIFF        2ULL

#define BREP_BSP3D_OUT      0ULL
#define BREP_BSP3D_IN       1ULL
#define BREP_BSP3D_ON_BNDRY 2ULL

#define BREP_BSP3D_EVAL_ERR 2LL

#define BREP_BSP3D_POLY_BACK          0ULL
#define BREP_BSP3D_POLY_FRONT         1ULL
#define BREP_BSP3D_POLY_COPLANAR_SAME 2ULL
#define BREP_BSP3D_POLY_COPLANAR_OPP  3ULL
#define BREP_BSP3D_POLY_SPANNING      4ULL

#define BREP_BSP3D_FACE_DISCARD       0ULL
#define BREP_BSP3D_FACE_KEEP          1ULL
#define BREP_BSP3D_FACE_SPLIT_NEEDED  2ULL

typedef struct {
  int64_t  a;
  int64_t  b;
  int64_t  c;
  int64_t  d;
  uint64_t is_leaf;
  uint64_t solid;
  uint64_t child_neg;
  uint64_t child_pos;
} BrepBsp3DNode;

_Static_assert(sizeof(BrepBsp3DNode) == 64, "BrepBsp3DNode must be 64 bytes");
_Static_assert(offsetof(BrepBsp3DNode, a) == 0, "BrepBsp3DNode.a");
_Static_assert(offsetof(BrepBsp3DNode, b) == 8, "BrepBsp3DNode.b");
_Static_assert(offsetof(BrepBsp3DNode, c) == 16, "BrepBsp3DNode.c");
_Static_assert(offsetof(BrepBsp3DNode, d) == 24, "BrepBsp3DNode.d");
_Static_assert(offsetof(BrepBsp3DNode, is_leaf) == 32, "BrepBsp3DNode.is_leaf");
_Static_assert(offsetof(BrepBsp3DNode, solid) == 40, "BrepBsp3DNode.solid");
_Static_assert(offsetof(BrepBsp3DNode, child_neg) == 48, "BrepBsp3DNode.child_neg");
_Static_assert(offsetof(BrepBsp3DNode, child_pos) == 56, "BrepBsp3DNode.child_pos");

typedef struct {
  BrepBsp3DNode *nodes;
  uint64_t       cap;
  uint64_t       count;
  uint64_t       pad;
} BrepBsp3DBuf;

_Static_assert(sizeof(BrepBsp3DBuf) == 32, "BrepBsp3DBuf must be 32 bytes");
_Static_assert(offsetof(BrepBsp3DBuf, nodes) == 0, "BrepBsp3DBuf.nodes");
_Static_assert(offsetof(BrepBsp3DBuf, cap) == 8, "BrepBsp3DBuf.cap");
_Static_assert(offsetof(BrepBsp3DBuf, count) == 16, "BrepBsp3DBuf.count");
_Static_assert(offsetof(BrepBsp3DBuf, pad) == 24, "BrepBsp3DBuf.pad");

typedef struct {
  int64_t  x;
  int64_t  y;
  int64_t  z;
  uint64_t pad;
} BrepBsp3DVert;

_Static_assert(sizeof(BrepBsp3DVert) == 32, "BrepBsp3DVert must be 32 bytes");
_Static_assert(offsetof(BrepBsp3DVert, x) == 0, "BrepBsp3DVert.x");
_Static_assert(offsetof(BrepBsp3DVert, y) == 8, "BrepBsp3DVert.y");
_Static_assert(offsetof(BrepBsp3DVert, z) == 16, "BrepBsp3DVert.z");
_Static_assert(offsetof(BrepBsp3DVert, pad) == 24, "BrepBsp3DVert.pad");

typedef struct {
  int64_t  a;
  int64_t  b;
  int64_t  c;
  int64_t  d;
  uint64_t v_start;
  uint64_t v_count;
  uint64_t src_solid;
  uint64_t face_id;
} BrepBsp3DPoly;

_Static_assert(sizeof(BrepBsp3DPoly) == 64, "BrepBsp3DPoly must be 64 bytes");
_Static_assert(offsetof(BrepBsp3DPoly, a) == 0, "BrepBsp3DPoly.a");
_Static_assert(offsetof(BrepBsp3DPoly, b) == 8, "BrepBsp3DPoly.b");
_Static_assert(offsetof(BrepBsp3DPoly, c) == 16, "BrepBsp3DPoly.c");
_Static_assert(offsetof(BrepBsp3DPoly, d) == 24, "BrepBsp3DPoly.d");
_Static_assert(offsetof(BrepBsp3DPoly, v_start) == 32, "BrepBsp3DPoly.v_start");
_Static_assert(offsetof(BrepBsp3DPoly, v_count) == 40, "BrepBsp3DPoly.v_count");
_Static_assert(offsetof(BrepBsp3DPoly, src_solid) == 48, "BrepBsp3DPoly.src_solid");
_Static_assert(offsetof(BrepBsp3DPoly, face_id) == 56, "BrepBsp3DPoly.face_id");

typedef struct {
  const BrepBsp3DPoly *polys;
  uint64_t             n_polys;
  const BrepBsp3DVert *verts;
  uint64_t             n_verts;
} BrepBsp3DPolySet;

_Static_assert(sizeof(BrepBsp3DPolySet) == 32, "BrepBsp3DPolySet must be 32 bytes");
_Static_assert(offsetof(BrepBsp3DPolySet, polys) == 0, "BrepBsp3DPolySet.polys");
_Static_assert(offsetof(BrepBsp3DPolySet, n_polys) == 8, "BrepBsp3DPolySet.n_polys");
_Static_assert(offsetof(BrepBsp3DPolySet, verts) == 16, "BrepBsp3DPolySet.verts");
_Static_assert(offsetof(BrepBsp3DPolySet, n_verts) == 24, "BrepBsp3DPolySet.n_verts");

typedef struct {
  BrepBsp3DPoly *polys;
  uint64_t       cap;
  uint64_t       count;
  uint64_t       splits;
} BrepBsp3DPolyBuf;

_Static_assert(sizeof(BrepBsp3DPolyBuf) == 32, "BrepBsp3DPolyBuf must be 32 bytes");
_Static_assert(offsetof(BrepBsp3DPolyBuf, polys) == 0, "BrepBsp3DPolyBuf.polys");
_Static_assert(offsetof(BrepBsp3DPolyBuf, cap) == 8, "BrepBsp3DPolyBuf.cap");
_Static_assert(offsetof(BrepBsp3DPolyBuf, count) == 16, "BrepBsp3DPolyBuf.count");
_Static_assert(offsetof(BrepBsp3DPolyBuf, splits) == 24, "BrepBsp3DPolyBuf.splits");

/* Kernel-verified SysV x86-64 symbols from NativeBRepBsp3D.brepBsp3DReal (10 public API exports) */
extern int64_t leanqbe_brep_bsp3d_eval_plane(const BrepBsp3DNode *nd,
                                             int64_t x, int64_t y, int64_t z);
extern uint64_t leanqbe_brep_bsp3d_check_tree_wf(const BrepBsp3DNode *nodes,
                                                 uint64_t n_nodes);
extern uint64_t leanqbe_brep_bsp3d_point_in_tree(const BrepBsp3DNode *nodes,
                                                 uint64_t n_nodes,
                                                 int64_t x, int64_t y, int64_t z);
extern uint64_t leanqbe_brep_bsp3d_complement(const BrepBsp3DNode *src, uint64_t n_src,
                                              BrepBsp3DNode *dst, uint64_t cap);
extern uint64_t leanqbe_brep_bsp3d_prune_inplace(BrepBsp3DNode *nodes, uint64_t n_nodes);
extern uint64_t leanqbe_brep_bsp3d_boolean_merge(const BrepBsp3DNode *a, uint64_t n_a,
                                                 const BrepBsp3DNode *b, uint64_t n_b,
                                                 uint64_t op, BrepBsp3DBuf *out);
extern uint64_t leanqbe_brep_bsp3d_classify_poly(const BrepBsp3DPoly *poly,
                                                 const BrepBsp3DVert *verts,
                                                 uint64_t n_verts,
                                                 const BrepBsp3DNode *plane_nd);
extern uint64_t leanqbe_brep_bsp3d_check_poly_wf(const BrepBsp3DPoly *poly,
                                                 const BrepBsp3DVert *verts,
                                                 uint64_t n_verts);
extern uint64_t leanqbe_brep_bsp3d_classify_poly_in_tree(const BrepBsp3DPoly *poly,
                                                         const BrepBsp3DVert *verts,
                                                         uint64_t n_verts,
                                                         const BrepBsp3DNode *tree,
                                                         uint64_t n_nodes,
                                                         uint64_t op);
extern uint64_t leanqbe_brep_bsp3d_filter_faces(const BrepBsp3DPolySet *src,
                                                const BrepBsp3DNode *tree,
                                                uint64_t n_nodes,
                                                uint64_t op,
                                                BrepBsp3DPolyBuf *out);

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg)                                                         \
  do {                                                                           \
    if (cond) {                                                                  \
      g_pass++;                                                                  \
    } else {                                                                     \
      g_fail++;                                                                  \
      fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));          \
    }                                                                            \
  } while (0)

static BrepBsp3DNode mk_leaf(uint64_t solid) {
  BrepBsp3DNode nd;
  memset(&nd, 0, sizeof(nd));
  nd.is_leaf = 1ULL;
  nd.solid = solid;
  return nd;
}

static BrepBsp3DNode mk_node(int64_t a, int64_t b, int64_t c, int64_t d,
                             uint64_t cn, uint64_t cp) {
  BrepBsp3DNode nd;
  memset(&nd, 0, sizeof(nd));
  nd.a = a;
  nd.b = b;
  nd.c = c;
  nd.d = d;
  nd.is_leaf = 0ULL;
  nd.solid = 0ULL;
  nd.child_neg = cn;
  nd.child_pos = cp;
  return nd;
}

/* Build canonical 8-node topological-DAG BSP tree for axis-aligned box [x0,x1]x[y0,y1]x[z0,z1].
 * Convention: a*x + b*y + c*z + d < 0 is INSIDE (child_neg), > 0 is OUTSIDE (child_pos). */
static uint64_t build_box_tree(BrepBsp3DNode out[8],
                               int64_t x0, int64_t x1,
                               int64_t y0, int64_t y1,
                               int64_t z0, int64_t z1) {
  /* 6 internal planes chained along child_neg; child_pos -> node 7 (OUT), final neg -> node 6 (IN) */
  out[0] = mk_node(-1,  0,  0,  x0, 1, 7); /* -x + x0 <= 0  <=>  x >= x0 */
  out[1] = mk_node( 1,  0,  0, -x1, 2, 7); /*  x - x1 <= 0  <=>  x <= x1 */
  out[2] = mk_node( 0, -1,  0,  y0, 3, 7); /* -y + y0 <= 0  <=>  y >= y0 */
  out[3] = mk_node( 0,  1,  0, -y1, 4, 7); /*  y - y1 <= 0  <=>  y <= y1 */
  out[4] = mk_node( 0,  0, -1,  z0, 5, 7); /* -z + z0 <= 0  <=>  z >= z0 */
  out[5] = mk_node( 0,  0,  1, -z1, 6, 7); /*  z - z1 <= 0  <=>  z <= z1 */
  out[6] = mk_leaf(1ULL);                  /* IN  */
  out[7] = mk_leaf(0ULL);                  /* OUT */
  return 8ULL;
}

/* Build 6 axis-aligned boundary quads (24 vertices) for box [x0,x1]x[y0,y1]x[z0,z1]. */
static void build_box_faces(BrepBsp3DPoly polys[6], BrepBsp3DVert verts[24],
                            int64_t x0, int64_t x1,
                            int64_t y0, int64_t y1,
                            int64_t z0, int64_t z1,
                            uint64_t src_solid, uint64_t base_id) {
  memset(polys, 0, 6 * sizeof(BrepBsp3DPoly));
  memset(verts, 0, 24 * sizeof(BrepBsp3DVert));
  /* 0: -X face (x = x0, outward normal (-1,0,0), d = x0) */
  verts[0]  = (BrepBsp3DVert){x0, y0, z0, 0};
  verts[1]  = (BrepBsp3DVert){x0, y0, z1, 0};
  verts[2]  = (BrepBsp3DVert){x0, y1, z1, 0};
  verts[3]  = (BrepBsp3DVert){x0, y1, z0, 0};
  polys[0]  = (BrepBsp3DPoly){-1, 0, 0, x0, 0, 4, src_solid, base_id + 0};
  /* 1: +X face (x = x1, outward normal (+1,0,0), d = -x1) */
  verts[4]  = (BrepBsp3DVert){x1, y0, z0, 0};
  verts[5]  = (BrepBsp3DVert){x1, y1, z0, 0};
  verts[6]  = (BrepBsp3DVert){x1, y1, z1, 0};
  verts[7]  = (BrepBsp3DVert){x1, y0, z1, 0};
  polys[1]  = (BrepBsp3DPoly){ 1, 0, 0, -x1, 4, 4, src_solid, base_id + 1};
  /* 2: -Y face (y = y0, outward normal (0,-1,0), d = y0) */
  verts[8]  = (BrepBsp3DVert){x0, y0, z0, 0};
  verts[9]  = (BrepBsp3DVert){x1, y0, z0, 0};
  verts[10] = (BrepBsp3DVert){x1, y0, z1, 0};
  verts[11] = (BrepBsp3DVert){x0, y0, z1, 0};
  polys[2]  = (BrepBsp3DPoly){0, -1, 0, y0, 8, 4, src_solid, base_id + 2};
  /* 3: +Y face (y = y1, outward normal (0,+1,0), d = -y1) */
  verts[12] = (BrepBsp3DVert){x0, y1, z0, 0};
  verts[13] = (BrepBsp3DVert){x0, y1, z1, 0};
  verts[14] = (BrepBsp3DVert){x1, y1, z1, 0};
  verts[15] = (BrepBsp3DVert){x1, y1, z0, 0};
  polys[3]  = (BrepBsp3DPoly){0,  1, 0, -y1, 12, 4, src_solid, base_id + 3};
  /* 4: -Z face (z = z0, outward normal (0,0,-1), d = z0) */
  verts[16] = (BrepBsp3DVert){x0, y0, z0, 0};
  verts[17] = (BrepBsp3DVert){x0, y1, z0, 0};
  verts[18] = (BrepBsp3DVert){x1, y1, z0, 0};
  verts[19] = (BrepBsp3DVert){x1, y0, z0, 0};
  polys[4]  = (BrepBsp3DPoly){0, 0, -1, z0, 16, 4, src_solid, base_id + 4};
  /* 5: +Z face (z = z1, outward normal (0,0,+1), d = -z1) */
  verts[20] = (BrepBsp3DVert){x0, y0, z1, 0};
  verts[21] = (BrepBsp3DVert){x1, y0, z1, 0};
  verts[22] = (BrepBsp3DVert){x1, y1, z1, 0};
  verts[23] = (BrepBsp3DVert){x0, y1, z1, 0};
  polys[5]  = (BrepBsp3DPoly){0, 0,  1, -z1, 20, 4, src_solid, base_id + 5};
}

static int in_box_open(int64_t x, int64_t y, int64_t z,
                       int64_t x0, int64_t x1,
                       int64_t y0, int64_t y1,
                       int64_t z0, int64_t z1) {
  return (x > x0 && x < x1 && y > y0 && y < y1 && z > z0 && z < z1);
}

/* 1. Exact plane evaluation, WF validation, complement (in-place & out-buf), graft_part_b, prune */
static void test_primitives(void) {
  BrepBsp3DNode pl = mk_node(3, -4, 5, -10, 1, 2);
  CHECK(leanqbe_brep_bsp3d_eval_plane(&pl, 0, 0, 0) == -1LL, "eval_plane neg");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&pl, 2, 1, 2) ==  1LL, "eval_plane pos (6-4+10-10=+2)");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&pl, 0, 0, 2) ==  0LL, "eval_plane exact zero (0-0+10-10=0)");

  /* Boundary extremes: |a,b,c,x,y,z| = 2^18 = 262144, |d| = 2^38 = 274877906944 */
  BrepBsp3DNode pl_max = mk_node(262144, 262144, 262144, 274877906944LL, 1, 2);
  CHECK(leanqbe_brep_bsp3d_eval_plane(&pl_max, 262144, 262144, 262144) == 1LL,
        "eval_plane max +2^18 overflow-free");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&pl_max, -262144, -262144, -262144) == 1LL,
        "eval_plane -3*2^36 + 2^38 > 0");
  BrepBsp3DNode pl_min = mk_node(-262144, -262144, -262144, -274877906944LL, 1, 2);
  CHECK(leanqbe_brep_bsp3d_eval_plane(&pl_min, 262144, 262144, 262144) == -1LL,
        "eval_plane min -2^18 overflow-free");

  /* Box WF, out-buffer complement, and in-place complement */
  BrepBsp3DNode box[8], comp[8];
  uint64_t n = build_box_tree(box, 0, 10, 0, 10, 0, 10);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(box, n) == BREP_OK, "box WF ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(box, n, 5, 5, 5) == BREP_BSP3D_IN, "box center IN");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(box, n, 11, 5, 5) == BREP_BSP3D_OUT, "box ext OUT");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(box, n, 0, 5, 5) == BREP_BSP3D_ON_BNDRY,
        "box wall ON_BOUNDARY");

  CHECK(leanqbe_brep_bsp3d_complement(box, n, comp, 8) == BREP_OK, "complement out-buf ok");
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(comp, n) == BREP_OK, "complement WF ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(comp, n, 5, 5, 5) == BREP_BSP3D_OUT, "comp center OUT");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(comp, n, 11, 5, 5) == BREP_BSP3D_IN, "comp ext IN");

  /* In-place double complement restores original */
  CHECK(leanqbe_brep_bsp3d_complement(comp, n, comp, 8) == BREP_OK, "complement in-place ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(comp, n, 5, 5, 5) == BREP_BSP3D_IN, "comp^2 center IN");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(comp, n, 11, 5, 5) == BREP_BSP3D_OUT, "comp^2 ext OUT");

  /* Direct test of prune_inplace: n_nodes=0 guard, identical-leaf collapse, & stacked DAGs */
  CHECK(leanqbe_brep_bsp3d_prune_inplace(box, 0ULL) == 0ULL,
        "prune_inplace n_nodes=0 guard returns 0");

  /* Prune redundant node whose two children are identical IN leaves -> collapses to 1 node! */
  BrepBsp3DNode red[3];
  red[0] = mk_node(1, 0, 0, 0, 1, 2);
  red[1] = mk_leaf(1ULL);
  red[2] = mk_leaf(1ULL);
  CHECK(leanqbe_brep_bsp3d_prune_inplace(red, 3) == 1ULL, "prune identical-leaf collapse -> 1");
  CHECK(red[0].is_leaf == 1ULL && red[0].solid == 1ULL, "pruned root is IN leaf");

  /* Multi-node stacked same-plane & opposite-plane DAGs: adjacent short-circuit + non-adjacent */
  BrepBsp3DNode stack[6];
  stack[0] = mk_node(1, 0, 0, -5, 1, 2);   /* x <= 5 */
  stack[1] = mk_node(1, 0, 0, -5, 3, 4);   /* duplicate x <= 5 on neg -> short-circuits to 3 */
  stack[2] = mk_node(-1, 0, 0, 5, 4, 5);   /* opposite -x+5 <= 0 on pos -> short-circuits to 4 */
  stack[3] = mk_leaf(1ULL);
  stack[4] = mk_leaf(0ULL);
  stack[5] = mk_leaf(1ULL);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(stack, 6ULL) == BREP_OK, "stacked DAG WF ok");
  uint64_t pruned_n = leanqbe_brep_bsp3d_prune_inplace(stack, 6ULL);
  CHECK(pruned_n == 6ULL && stack[0].child_neg == 3ULL && stack[0].child_pos == 4ULL,
        "stacked same/opp planes short-circuit children directly to leaves");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(stack, pruned_n, 2, 0, 0) == BREP_BSP3D_IN &&
        leanqbe_brep_bsp3d_point_in_tree(stack, pruned_n, 8, 0, 0) == BREP_BSP3D_OUT,
        "pruned stacked DAG preserves exact half-space semantics");

  /* Non-adjacent same-plane separated by an orthogonal plane y <= 5: semantics preserved */
  BrepBsp3DNode nonadj[6];
  nonadj[0] = mk_node(1, 0, 0, -5, 1, 5);  /* x <= 5 */
  nonadj[1] = mk_node(0, 1, 0, -5, 2, 5);  /* y <= 5 */
  nonadj[2] = mk_node(1, 0, 0, -5, 3, 4);  /* non-adjacent duplicate x <= 5 */
  nonadj[3] = mk_leaf(1ULL);
  nonadj[4] = mk_leaf(0ULL);
  nonadj[5] = mk_leaf(0ULL);
  CHECK(leanqbe_brep_bsp3d_prune_inplace(nonadj, 6ULL) == 6ULL, "non-adjacent stacked prune ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(nonadj, 6ULL, 2, 2, 0) == BREP_BSP3D_IN &&
        leanqbe_brep_bsp3d_point_in_tree(nonadj, 6ULL, 2, 8, 0) == BREP_BSP3D_OUT &&
        leanqbe_brep_bsp3d_point_in_tree(nonadj, 6ULL, 8, 2, 0) == BREP_BSP3D_OUT,
        "non-adjacent stacked DAG preserves exact wedge semantics");
}

/* 2. Coplanar flush box union: A=[0,10]^3, B=[10,20]x[0,10]^2 (zero Cond4 internal walls!) */
static void test_coplanar_flush_union(void) {
  BrepBsp3DNode boxA[8], boxB[8], merged[32];
  build_box_tree(boxA,  0, 10, 0, 10, 0, 10);
  build_box_tree(boxB, 10, 20, 0, 10, 0, 10);
  BrepBsp3DBuf out = { merged, 32, 0, 0 };

  CHECK(leanqbe_brep_bsp3d_boolean_merge(boxA, 8, boxB, 8, BREP_OP_UNION, &out) == BREP_OK,
        "flush union merge ok");
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(merged, out.count) == BREP_OK, "flush union WF ok");
  CHECK(out.count <= 16ULL, "flush union linear size <= 16");

  /* Shared touching wall x=10 interior (10,5,5): on-plane for boxA's x<=10 plane ->
   * check strictly interior points on both sides + boundary! */
  CHECK(leanqbe_brep_bsp3d_point_in_tree(merged, out.count,  5, 5, 5) == BREP_BSP3D_IN,
        "flush union inside A");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(merged, out.count, 15, 5, 5) == BREP_BSP3D_IN,
        "flush union inside B");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(merged, out.count, -1, 5, 5) == BREP_BSP3D_OUT,
        "flush union outside -x");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(merged, out.count, 21, 5, 5) == BREP_BSP3D_OUT,
        "flush union outside +x");

  /* Verify on 11*7*7 = 539 off-plane odd-scaled points (scaled by 2: A=[0,20]^3, B=[20,40]x[0,20]^2) */
  BrepBsp3DNode sA[8], sB[8], sM[32];
  build_box_tree(sA,  0, 20, 0, 20, 0, 20);
  build_box_tree(sB, 20, 40, 0, 20, 0, 20);
  BrepBsp3DBuf sOut = { sM, 32, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_boolean_merge(sA, 8, sB, 8, BREP_OP_UNION, &sOut) == BREP_OK,
        "scaled flush union merge ok");
  int mismatches = 0;
  for (int64_t ix = -1; ix <= 21; ix += 2) {
    for (int64_t iy = -1; iy <= 11; iy += 2) {
      for (int64_t iz = -1; iz <= 11; iz += 2) {
        int64_t px = 2 * ix + 1, py = 2 * iy + 1, pz = 2 * iz + 1;
        int want = in_box_open(px, py, pz, 0, 40, 0, 20, 0, 20);
        uint64_t got = leanqbe_brep_bsp3d_point_in_tree(sM, sOut.count, px, py, pz);
        if (got != (want ? BREP_BSP3D_IN : BREP_BSP3D_OUT)) mismatches++;
      }
    }
  }
  CHECK(mismatches == 0, "flush union 0/539 grid mismatches");

  /* Boundary face filter: shared wall x=10 MUST be cancelled on BOTH A (+X) and B (-X)! */
  BrepBsp3DPoly fA[6], fB[6], keptA[8], keptB[8];
  BrepBsp3DVert vA[24], vB[24];
  build_box_faces(fA, vA,  0, 10, 0, 10, 0, 10, 0ULL, 100ULL);
  build_box_faces(fB, vB, 10, 20, 0, 10, 0, 10, 1ULL, 200ULL);

  /* Check shared wall faces directly via classify_poly_in_tree */
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&fA[1], vA, 24, boxB, 8, BREP_OP_UNION) ==
        BREP_BSP3D_FACE_DISCARD, "flush union discards A's shared x=10 wall (zero Cond4)");
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&fB[0], vB, 24, boxA, 8, BREP_OP_UNION) ==
        BREP_BSP3D_FACE_DISCARD, "flush union discards B's shared x=10 wall (zero Cond4)");

  BrepBsp3DPolySet setA = { fA, 6, vA, 24 };
  BrepBsp3DPolySet setB = { fB, 6, vB, 24 };
  BrepBsp3DPolyBuf bufA = { keptA, 8, 0, 0 };
  BrepBsp3DPolyBuf bufB = { keptB, 8, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, boxB, 8, BREP_OP_UNION, &bufA) == BREP_OK,
        "flush union filter A ok");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setB, boxA, 8, BREP_OP_UNION, &bufB) == BREP_OK,
        "flush union filter B ok");
  CHECK(bufA.count == 5ULL && bufA.splits == 0ULL, "flush union A keeps 5 outer faces");
  CHECK(bufB.count == 5ULL && bufB.splits == 0ULL, "flush union B keeps 5 outer faces");
  /* Verify no kept face has face_id 101 (A's +X) or 200 (B's -X) */
  int found_internal = 0;
  for (uint64_t i = 0; i < bufA.count; i++) if (keptA[i].face_id == 101ULL) found_internal++;
  for (uint64_t i = 0; i < bufB.count; i++) if (keptB[i].face_id == 200ULL) found_internal++;
  CHECK(found_internal == 0, "flush union emits ZERO internal Cond4 walls");
}

/* 3. Identical box A \ A = empty, A U A = A, A ^ A = A, and half-box coplanar diff */
static void test_identical_and_half_diff(void) {
  BrepBsp3DNode boxA[8], outN[32];
  build_box_tree(boxA, 0, 10, 0, 10, 0, 10);
  BrepBsp3DBuf out = { outN, 32, 0, 0 };

  /* H \ H for a half-space collapses via bottom-up plane-coincidence pruning to 1-node leaf(OUT)! */
  BrepBsp3DNode halfH[3];
  halfH[0] = mk_node(1, 0, 0, -5, 1, 2);
  halfH[1] = mk_leaf(1ULL);
  halfH[2] = mk_leaf(0ULL);
  CHECK(leanqbe_brep_bsp3d_boolean_merge(halfH, 3, halfH, 3, BREP_OP_DIFF, &out) == BREP_OK,
        "H \\ H aliased merge ok");
  CHECK(out.count == 1ULL && outN[0].is_leaf == 1ULL && outN[0].solid == 0ULL,
        "H \\ H prunes to 1-node empty leaf(OUT)");

  /* A \ A with aliased pointers a == b -> exact empty solid across the entire 3D grid! */
  CHECK(leanqbe_brep_bsp3d_boolean_merge(boxA, 8, boxA, 8, BREP_OP_DIFF, &out) == BREP_OK,
        "A \\ A aliased merge ok");
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(outN, out.count) == BREP_OK, "A \\ A WF ok");
  int any_in_aa = 0;
  for (int64_t ix = -1; ix <= 11; ix += 2)
    for (int64_t iy = -1; iy <= 11; iy += 2)
      for (int64_t iz = -1; iz <= 11; iz += 2)
        if (leanqbe_brep_bsp3d_point_in_tree(outN, out.count, ix, iy, iz) == BREP_BSP3D_IN)
          any_in_aa++;
  CHECK(any_in_aa == 0, "A \\ A is strictly empty across entire 3D grid");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 5, 5, 5) == BREP_BSP3D_OUT,
        "A \\ A center is OUT");

  /* Face filter on A \ A: 0 surviving faces from A, 0 from B! */
  BrepBsp3DPoly fA[6], fB[6], kept[8];
  BrepBsp3DVert vA[24], vB[24];
  build_box_faces(fA, vA, 0, 10, 0, 10, 0, 10, 0ULL, 10ULL);
  build_box_faces(fB, vB, 0, 10, 0, 10, 0, 10, 1ULL, 20ULL);
  BrepBsp3DPolySet setA = { fA, 6, vA, 24 };
  BrepBsp3DPolySet setB = { fB, 6, vB, 24 };
  BrepBsp3DPolyBuf buf  = { kept, 8, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, boxA, 8, BREP_OP_DIFF, &buf) == BREP_OK,
        "A \\ A filter A ok");
  CHECK(buf.count == 0ULL && buf.splits == 0ULL, "A \\ A keeps 0 faces from A");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setB, boxA, 8, BREP_OP_DIFF, &buf) == BREP_OK,
        "A \\ A filter B ok");
  CHECK(buf.count == 0ULL && buf.splits == 0ULL, "A \\ A keeps 0 faces from B");

  /* Coplanar tie-breaking on A U A and A ^ A: A keeps all 6, B keeps 0 (ZERO duplicates!) */
  CHECK(leanqbe_brep_bsp3d_boolean_merge(boxA, 8, boxA, 8, BREP_OP_UNION, &out) == BREP_OK,
        "A U A aliased merge ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 5, 5, 5) == BREP_BSP3D_IN,
        "A U A center IN");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 15, 5, 5) == BREP_BSP3D_OUT,
        "A U A ext OUT");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, boxA, 8, BREP_OP_UNION, &buf) == BREP_OK &&
        buf.count == 6ULL, "A U A keeps all 6 faces from A");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setB, boxA, 8, BREP_OP_UNION, &buf) == BREP_OK &&
        buf.count == 0ULL, "A U A keeps 0 faces from B (zero duplicates)");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, boxA, 8, BREP_OP_INTER, &buf) == BREP_OK &&
        buf.count == 6ULL, "A ^ A keeps all 6 faces from A");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setB, boxA, 8, BREP_OP_INTER, &buf) == BREP_OK &&
        buf.count == 0ULL, "A ^ A keeps 0 faces from B (zero duplicates)");

  /* Half-box coplanar diff: [0,10]^3 \ [5,10]x[0,10]^2 = [0,5]x[0,10]^2 */
  BrepBsp3DNode halfB[8];
  build_box_tree(halfB, 5, 10, 0, 10, 0, 10);
  CHECK(leanqbe_brep_bsp3d_boolean_merge(boxA, 8, halfB, 8, BREP_OP_DIFF, &out) == BREP_OK,
        "half-box diff merge ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 2, 5, 5) == BREP_BSP3D_IN,
        "half-box diff left half IN");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 7, 5, 5) == BREP_BSP3D_OUT,
        "half-box diff right half OUT");
  /* B's -X face at x=5 (normal (-1,0,0), d=5) is strictly inside A -> KEPT & FLIPPED to (+1,0,0,-5) */
  BrepBsp3DPoly fH[6];
  BrepBsp3DVert vH[24];
  build_box_faces(fH, vH, 5, 10, 0, 10, 0, 10, 1ULL, 300ULL);
  BrepBsp3DPolySet setH = { fH, 6, vH, 24 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setH, boxA, 8, BREP_OP_DIFF, &buf) == BREP_OK,
        "half-box diff filter B ok");
  CHECK(buf.count == 1ULL && buf.splits == 0ULL, "half-box diff keeps exactly B's cut wall");
  CHECK(kept[0].face_id == 300ULL && kept[0].a == 1 && kept[0].b == 0 &&
        kept[0].c == 0 && kept[0].d == -5, "half-box cut wall flipped to outward +X");
}

/* 4. Kissing-edge L-bracket & kissing-vertex cubes */
static void test_kissing_edge_and_vertex(void) {
  BrepBsp3DNode bA[8], bEdge[8], bVert[8], outN[32];
  build_box_tree(bA,     0, 20,  0, 20, 0, 20);
  build_box_tree(bEdge, 20, 40, 20, 40, 0, 20); /* shares only edge (x=20, y=20, z in [0,20]) */
  build_box_tree(bVert, 20, 40, 20, 40, 20, 40);/* shares only vertex (20,20,20) */
  BrepBsp3DBuf out = { outN, 32, 0, 0 };

  /* Kissing-edge union */
  CHECK(leanqbe_brep_bsp3d_boolean_merge(bA, 8, bEdge, 8, BREP_OP_UNION, &out) == BREP_OK,
        "kissing-edge union ok");
  int bad = 0;
  for (int64_t ix = -1; ix <= 21; ix += 4) {
    for (int64_t iy = -1; iy <= 21; iy += 4) {
      for (int64_t iz = -1; iz <= 11; iz += 4) {
        int64_t px = 2 * ix + 1, py = 2 * iy + 1, pz = 2 * iz + 1;
        int want = in_box_open(px, py, pz, 0, 20, 0, 20, 0, 20) ||
                   in_box_open(px, py, pz, 20, 40, 20, 40, 0, 20);
        uint64_t got = leanqbe_brep_bsp3d_point_in_tree(outN, out.count, px, py, pz);
        if (got != (want ? BREP_BSP3D_IN : BREP_BSP3D_OUT)) bad++;
      }
    }
  }
  CHECK(bad == 0, "kissing-edge union exact on grid");

  /* Kissing-edge intersection = empty (zero-volume contact regularized away!) */
  CHECK(leanqbe_brep_bsp3d_boolean_merge(bA, 8, bEdge, 8, BREP_OP_INTER, &out) == BREP_OK,
        "kissing-edge inter ok");
  int any_in = 0;
  for (int64_t px = 1; px < 40; px += 4)
    for (int64_t py = 1; py < 40; py += 4)
      for (int64_t pz = 1; pz < 20; pz += 4)
        if (leanqbe_brep_bsp3d_point_in_tree(outN, out.count, px, py, pz) == BREP_BSP3D_IN)
          any_in++;
  CHECK(any_in == 0, "kissing-edge inter has empty interior");

  /* Kissing-vertex union & intersection */
  CHECK(leanqbe_brep_bsp3d_boolean_merge(bA, 8, bVert, 8, BREP_OP_UNION, &out) == BREP_OK,
        "kissing-vertex union ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 10, 10, 10) == BREP_BSP3D_IN,
        "kissing-vertex union in A");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 30, 30, 30) == BREP_BSP3D_IN,
        "kissing-vertex union in B");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 30, 10, 10) == BREP_BSP3D_OUT,
        "kissing-vertex union off-diag OUT");
  CHECK(leanqbe_brep_bsp3d_boolean_merge(bA, 8, bVert, 8, BREP_OP_INTER, &out) == BREP_OK,
        "kissing-vertex inter ok");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 10, 10, 10) == BREP_BSP3D_OUT &&
        leanqbe_brep_bsp3d_point_in_tree(outN, out.count, 30, 30, 30) == BREP_BSP3D_OUT,
        "kissing-vertex inter empty");
}

/* 5. Nested hollow box cavity: [0,10]^3 \ [2,8]^3 */
static void test_nested_hollow_cavity(void) {
  BrepBsp3DNode outer[8], inner[8], hollow[32];
  build_box_tree(outer, 0, 10, 0, 10, 0, 10);
  build_box_tree(inner, 2,  8, 2,  8, 2,  8);
  BrepBsp3DBuf out = { hollow, 32, 0, 0 };

  CHECK(leanqbe_brep_bsp3d_boolean_merge(outer, 8, inner, 8, BREP_OP_DIFF, &out) == BREP_OK,
        "hollow cavity merge ok");
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(hollow, out.count) == BREP_OK, "hollow cavity WF ok");

  CHECK(leanqbe_brep_bsp3d_point_in_tree(hollow, out.count,  1, 5, 5) == BREP_BSP3D_IN,
        "hollow cavity wall IN");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(hollow, out.count,  9, 5, 5) == BREP_BSP3D_IN,
        "hollow cavity opposite wall IN");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(hollow, out.count,  5, 5, 5) == BREP_BSP3D_OUT,
        "hollow cavity interior VOID is OUT");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(hollow, out.count, 11, 5, 5) == BREP_BSP3D_OUT,
        "hollow cavity exterior OUT");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(hollow, out.count,  0, 5, 5) == BREP_BSP3D_ON_BNDRY,
        "hollow cavity outer shell ON_BOUNDARY");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(hollow, out.count,  2, 5, 5) == BREP_BSP3D_ON_BNDRY,
        "hollow cavity inner void wall ON_BOUNDARY");

  /* Boundary faces: all 6 outer faces of A + all 6 flipped-normal cavity walls of B = 12 faces! */
  BrepBsp3DPoly fOut[6], fIn[6], kOut[8], kIn[8];
  BrepBsp3DVert vOut[24], vIn[24];
  build_box_faces(fOut, vOut, 0, 10, 0, 10, 0, 10, 0ULL, 1000ULL);
  build_box_faces(fIn,  vIn,  2,  8, 2,  8, 2,  8, 1ULL, 2000ULL);
  BrepBsp3DPolySet setOut = { fOut, 6, vOut, 24 };
  BrepBsp3DPolySet setIn  = { fIn,  6, vIn,  24 };
  BrepBsp3DPolyBuf bufOut = { kOut, 8, 0, 0 };
  BrepBsp3DPolyBuf bufIn  = { kIn,  8, 0, 0 };

  CHECK(leanqbe_brep_bsp3d_filter_faces(&setOut, inner, 8, BREP_OP_DIFF, &bufOut) == BREP_OK,
        "hollow cavity filter outer ok");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setIn,  outer, 8, BREP_OP_DIFF, &bufIn) == BREP_OK,
        "hollow cavity filter inner ok");
  /* Outer -X/+X clear inner's x=2/x=8 planes (2 kept); 4 side walls span x=2 (4 SPLIT_NEEDED). */
  CHECK(bufOut.count == 2ULL && bufOut.splits == 4ULL,
        "hollow unsplit outer: 2 kept (-X/+X), 4 side walls flagged SPLIT_NEEDED");
  /* After splitting an outer side wall (y=0) along x=2 and x=8 into 3 quads, ALL 3 are KEPT! */
  BrepBsp3DVert vSplit[12] = {
    {0, 0, 0, 0}, {2, 0, 0, 0}, {2, 0, 10, 0}, {0, 0, 10, 0},
    {2, 0, 0, 0}, {8, 0, 0, 0}, {8, 0, 10, 0}, {2, 0, 10, 0},
    {8, 0, 0, 0}, {10, 0, 0, 0}, {10, 0, 10, 0}, {8, 0, 10, 0}
  };
  BrepBsp3DPoly pSplit[3] = {
    {0, -1, 0, 0, 0, 4, 0ULL, 1101ULL},
    {0, -1, 0, 0, 4, 4, 0ULL, 1102ULL},
    {0, -1, 0, 0, 8, 4, 0ULL, 1103ULL}
  };
  BrepBsp3DPolySet setSp = { pSplit, 3, vSplit, 12 };
  BrepBsp3DPolyBuf bufSp = { kOut, 8, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setSp, inner, 8, BREP_OP_DIFF, &bufSp) == BREP_OK &&
        bufSp.count == 3ULL && bufSp.splits == 0ULL,
        "hollow split outer -Y wall keeps all 3 sub-quads with 0 splits");
  CHECK(bufIn.count == 6ULL && bufIn.splits == 0ULL, "hollow keeps all 6 inner cavity walls");
  /* Check every inner cavity wall had its plane (a,b,c,d) negated! */
  int all_flipped = 1;
  for (int i = 0; i < 6; i++) {
    if (kIn[i].a != -fIn[i].a || kIn[i].b != -fIn[i].b ||
        kIn[i].c != -fIn[i].c || kIn[i].d != -fIn[i].d) {
      all_flipped = 0;
    }
  }
  CHECK(all_flipped, "hollow cavity flipped all 6 inner wall normals inward");
}

/* 6. 3-step & 4-step chained CSG: ((A U B) \ C) and (((A U B) \ C) ^ bevel) on 1,331-pt oracle */
static void test_chained_csg_oracle(void) {
  /* Scale by 2 so odd grid coords (2*k+1) are strictly off all integer planes!
   * A = [0,20]^3, B = [10,30]x[0,20]^2, C = [6,24]x[6,14]x[-4,24] (through-slot),
   * H = { x + y + z <= 46 } (non-axis-aligned oblique bevel half-space). */
  BrepBsp3DNode bA[8], bB[8], bC[8], bH[3];
  build_box_tree(bA,  0, 20, 0, 20,  0, 20);
  build_box_tree(bB, 10, 30, 0, 20,  0, 20);
  build_box_tree(bC,  6, 24, 6, 14, -4, 24);
  bH[0] = mk_node(1, 1, 1, -46, 1, 2);
  bH[1] = mk_leaf(1ULL);
  bH[2] = mk_leaf(0ULL);

  BrepBsp3DNode tAB[32], tABC[48], tABCH[64];
  BrepBsp3DBuf bufAB   = { tAB,   32, 0, 0 };
  BrepBsp3DBuf bufABC  = { tABC,  48, 0, 0 };
  BrepBsp3DBuf bufABCH = { tABCH, 64, 0, 0 };

  CHECK(leanqbe_brep_bsp3d_boolean_merge(bA, 8, bB, 8, BREP_OP_UNION, &bufAB) == BREP_OK,
        "chained step 1: A U B ok");
  CHECK(leanqbe_brep_bsp3d_boolean_merge(tAB, bufAB.count, bC, 8, BREP_OP_DIFF, &bufABC) ==
        BREP_OK, "chained step 2: (A U B) \\ C ok");
  CHECK(bufABC.count <= 24ULL, "3-step chained CSG linear node count <= 24");
  CHECK(leanqbe_brep_bsp3d_boolean_merge(tABC, bufABC.count, bH, 3, BREP_OP_INTER, &bufABCH) ==
        BREP_OK, "chained step 3: ((A U B) \\ C) ^ bevel ok");
  CHECK(bufABCH.count <= 27ULL, "4-step chained CSG linear node count <= 27");

  /* Exhaustive 11 x 11 x 11 = 1,331 point oracle check on BOTH 3-step and 4-step solids! */
  int total_pts = 0, bad_3step = 0, bad_4step = 0, in_3step = 0, in_4step = 0;
  for (int64_t ix = -1; ix < 10; ix++) {
    for (int64_t iy = -1; iy < 10; iy++) {
      for (int64_t iz = -1; iz < 10; iz++) {
        int64_t px = 4 * ix + 1; /* -3, 1, 5, 9, 13, 17, 21, 25, 29, 33, 37 */
        int64_t py = 2 * iy + 3; /*  1, 3, 5, 7,  9, 11, 13, 15, 17, 19, 21 */
        int64_t pz = 2 * iz + 3;
        int inA = in_box_open(px, py, pz,  0, 20, 0, 20,  0, 20);
        int inB = in_box_open(px, py, pz, 10, 30, 0, 20,  0, 20);
        int inC = in_box_open(px, py, pz,  6, 24, 6, 14, -4, 24);
        int inH = (px + py + pz < 46);
        int want3 = (inA || inB) && !inC;
        int want4 = want3 && inH;
        uint64_t got3 = leanqbe_brep_bsp3d_point_in_tree(tABC, bufABC.count, px, py, pz);
        uint64_t got4 = leanqbe_brep_bsp3d_point_in_tree(tABCH, bufABCH.count, px, py, pz);
        if (got3 != (want3 ? BREP_BSP3D_IN : BREP_BSP3D_OUT)) bad_3step++;
        if (got4 != (want4 ? BREP_BSP3D_IN : BREP_BSP3D_OUT)) bad_4step++;
        if (want3) in_3step++;
        if (want4) in_4step++;
        total_pts++;
      }
    }
  }
  CHECK(total_pts == 1331, "oracle evaluated 1,331 sample points");
  CHECK(in_3step > 200 && in_4step > 100 && in_4step < in_3step,
        "oracle covers non-trivial interior & bevel cut");
  CHECK(bad_3step == 0, "3-step (A U B) \\ C: 1331/1331 exact oracle match");
  CHECK(bad_4step == 0, "4-step ((A U B) \\ C) ^ bevel: 1331/1331 exact oracle match");
}

/* 7. Polygon classification (all 5 tags + sided + SPLIT_NEEDED) */
static void test_poly_classification(void) {
  BrepBsp3DVert verts[12] = {
    /* 0..3: quad on x = 0, y in [0,4], z in [0,4] */
    {0, 0, 0, 0}, {0, 4, 0, 0}, {0, 4, 4, 0}, {0, 0, 4, 0},
    /* 4..7: quad spanning x = 0, x in [-2,2], y = 0, z in [0,4] */
    {-2, 0, 0, 0}, {2, 0, 0, 0}, {2, 0, 4, 0}, {-2, 0, 4, 0},
    /* 8..11: quad strictly in x > 0 (x = 5) */
    {5, 0, 0, 0}, {5, 4, 0, 0}, {5, 4, 4, 0}, {5, 0, 4, 0}
  };
  BrepBsp3DNode plPosX = mk_node(1, 0, 0, 0, 1, 2);
  BrepBsp3DNode plNegX = mk_node(-1, 0, 0, 0, 1, 2);
  BrepBsp3DNode plX10  = mk_node(1, 0, 0, -10, 1, 2);

  BrepBsp3DPoly pOnSame = { 1, 0, 0, 0, 0, 4, 0, 1 };
  BrepBsp3DPoly pOnOpp  = {-1, 0, 0, 0, 0, 4, 0, 2 };
  BrepBsp3DPoly pSpan   = { 0, 1, 0, 0, 4, 4, 0, 3 };
  BrepBsp3DPoly pFront  = { 1, 0, 0, -5, 8, 4, 0, 4 };
  BrepBsp3DPoly pBadDot = { 0, 1, 0, 0, 0, 4, 0, 5 }; /* all verts on x=0, but normal perp to x */

  CHECK(leanqbe_brep_bsp3d_classify_poly(&pOnSame, verts, 12, &plPosX) ==
        BREP_BSP3D_POLY_COPLANAR_SAME, "classify_poly COPLANAR_SAME");
  CHECK(leanqbe_brep_bsp3d_classify_poly(&pOnOpp, verts, 12, &plPosX) ==
        BREP_BSP3D_POLY_COPLANAR_OPP, "classify_poly COPLANAR_OPP");
  CHECK(leanqbe_brep_bsp3d_classify_poly(&pSpan, verts, 12, &plPosX) ==
        BREP_BSP3D_POLY_SPANNING, "classify_poly SPANNING");
  CHECK(leanqbe_brep_bsp3d_classify_poly(&pFront, verts, 12, &plPosX) ==
        BREP_BSP3D_POLY_FRONT, "classify_poly FRONT");
  CHECK(leanqbe_brep_bsp3d_classify_poly(&pFront, verts, 12, &plX10) ==
        BREP_BSP3D_POLY_BACK, "classify_poly BACK");
  CHECK(leanqbe_brep_bsp3d_classify_poly(&pFront, verts, 12, &plNegX) ==
        BREP_BSP3D_POLY_BACK, "classify_poly BACK vs -x");
  CHECK(leanqbe_brep_bsp3d_classify_poly(&pBadDot, verts, 12, &plPosX) ==
        BREP_ERR_CERT_FAIL, "classify_poly rejects perp coplanar dot=0");

  /* Direct check_poly_wf + classify_poly_in_tree + SPLIT_NEEDED in overlapping boxes */
  CHECK(leanqbe_brep_bsp3d_check_poly_wf(&pOnSame, verts, 12) == BREP_OK,
        "check_poly_wf accepts valid quad");
  CHECK(leanqbe_brep_bsp3d_check_poly_wf(&pSpan, verts, 12) == BREP_OK,
        "check_poly_wf accepts valid spanning quad");
  BrepBsp3DNode boxB[8];
  build_box_tree(boxB, 0, 10, 0, 10, 0, 10);
  /* pOnSame sits on x=0 of boxB with normal +x -> -eps OUT (0), +eps IN (1):
   * for src_solid=0: UNION discards (+eps=IN), INTER discards (-eps=OUT), DIFF keeps (-eps=OUT)! */
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&pOnSame, verts, 12, boxB, 8, BREP_OP_UNION) ==
        BREP_BSP3D_FACE_DISCARD, "classify_poly_in_tree +x on x=0 UNION -> DISCARD");
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&pOnSame, verts, 12, boxB, 8, BREP_OP_INTER) ==
        BREP_BSP3D_FACE_DISCARD, "classify_poly_in_tree +x on x=0 INTER -> DISCARD");
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&pOnSame, verts, 12, boxB, 8, BREP_OP_DIFF) ==
        BREP_BSP3D_FACE_KEEP, "classify_poly_in_tree +x on x=0 DIFF -> KEEP");
  /* pSpan crosses x=0 plane of boxB -> SPLIT_NEEDED (2)! */
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&pSpan, verts, 12, boxB, 8, BREP_OP_UNION) ==
        BREP_BSP3D_FACE_SPLIT_NEEDED, "classify_poly_in_tree crossing -> SPLIT_NEEDED");

  /* Grazing-face INTER: [0,10]^3 ^ [10,20]x[0,10]^2 -> 0 interior pts AND 0 surviving faces! */
  BrepBsp3DNode gA[8], gB[8], gM[32];
  build_box_tree(gA,  0, 10, 0, 10, 0, 10);
  build_box_tree(gB, 10, 20, 0, 10, 0, 10);
  BrepBsp3DBuf gOut = { gM, 32, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_boolean_merge(gA, 8, gB, 8, BREP_OP_INTER, &gOut) == BREP_OK,
        "grazing-face INTER merge ok");
  int grazing_in = 0;
  for (int64_t px = -1; px <= 21; px += 2)
    for (int64_t py = -1; py <= 11; py += 2)
      for (int64_t pz = -1; pz <= 11; pz += 2)
        if (leanqbe_brep_bsp3d_point_in_tree(gM, gOut.count, px, py, pz) == BREP_BSP3D_IN)
          grazing_in++;
  CHECK(grazing_in == 0, "grazing-face INTER has 0 interior points");
  BrepBsp3DPoly gfA[6], gfB[6], gKept[8];
  BrepBsp3DVert gvA[24], gvB[24];
  build_box_faces(gfA, gvA,  0, 10, 0, 10, 0, 10, 0ULL, 600ULL);
  build_box_faces(gfB, gvB, 10, 20, 0, 10, 0, 10, 1ULL, 700ULL);
  BrepBsp3DPolySet gSetA = { gfA, 6, gvA, 24 }, gSetB = { gfB, 6, gvB, 24 };
  BrepBsp3DPolyBuf gBuf = { gKept, 8, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&gSetA, gB, 8, BREP_OP_INTER, &gBuf) == BREP_OK &&
        gBuf.count == 0ULL && gBuf.splits == 0ULL, "grazing-face INTER keeps 0 faces from A");
  CHECK(leanqbe_brep_bsp3d_filter_faces(&gSetB, gA, 8, BREP_OP_INTER, &gBuf) == BREP_OK &&
        gBuf.count == 0ULL && gBuf.splits == 0ULL, "grazing-face INTER keeps 0 faces from B");

  /* L-bracket partial-coplanar split: A=[0,10]^3, B=[10,20]x[0,6]x[0,10].
   * A's +X face at x=10 overlaps B on y in [0,6] and protrudes on y in [6,10]! */
  BrepBsp3DNode lB[8];
  build_box_tree(lB, 10, 20, 0, 6, 0, 10);
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&gfA[1], gvA, 24, lB, 8, BREP_OP_UNION) ==
        BREP_BSP3D_FACE_SPLIT_NEEDED, "L-bracket unsplit partial-coplanar +X -> SPLIT_NEEDED");
  BrepBsp3DVert lVerts[8] = {
    {10, 0, 0, 0}, {10, 6, 0, 0}, {10, 6, 10, 0}, {10, 0, 10, 0},
    {10, 6, 0, 0}, {10, 10, 0, 0}, {10, 10, 10, 0}, {10, 6, 10, 0}
  };
  BrepBsp3DPoly lSub[2] = {
    {1, 0, 0, -10, 0, 4, 0ULL, 801ULL}, /* buried wall y in [0,6] -> DISCARD */
    {1, 0, 0, -10, 4, 4, 0ULL, 802ULL}  /* protruding wall y in [6,10] -> KEEP */
  };
  BrepBsp3DPolySet lSet = { lSub, 2, lVerts, 8 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&lSet, lB, 8, BREP_OP_UNION, &gBuf) == BREP_OK &&
        gBuf.count == 1ULL && gBuf.splits == 0ULL && gKept[0].face_id == 802ULL,
        "L-bracket split partial-coplanar +X discards buried [0,6] and keeps exposed [6,10]");

  /* Batch filter_faces reports exact splits count on partially overlapping boxes */
  BrepBsp3DPoly fA[6], kept[8];
  BrepBsp3DVert vA[24];
  build_box_faces(fA, vA, 0, 10, 0, 10, 0, 10, 0ULL, 500ULL);
  BrepBsp3DNode bShift[8];
  build_box_tree(bShift, 5, 15, 0, 10, 0, 10);
  BrepBsp3DPolySet setA = { fA, 6, vA, 24 };
  BrepBsp3DPolyBuf buf  = { kept, 8, 0, 0 };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, bShift, 8, BREP_OP_UNION, &buf) == BREP_OK,
        "overlapping box filter_faces ok");
  /* -X (x=0) is kept (1), +X (x=10) is inside B (discarded), 4 side faces cross x=5 (4 splits)! */
  CHECK(buf.count == 1ULL && buf.splits == 4ULL,
        "overlapping box filter_faces: 1 kept (-X), 1 discarded (+X), 4 split");
}

/* 8. Adversarial fail-closed tests */
static void test_adversarial_fail_closed(void) {
  BrepBsp3DNode bad[4];
  memset(bad, 0, sizeof(bad));
  /* Empty tree */
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 0ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed empty tree n=0");

  /* Self-cycle (child_neg == idx) */
  bad[0] = mk_node(1, 0, 0, 0, 0, 1);
  bad[1] = mk_leaf(0ULL);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 2ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed self-cycle child_neg == 0");

  /* Backward cycle (child_pos < idx) */
  bad[0] = mk_node(1, 0, 0, 0, 1, 2);
  bad[1] = mk_node(0, 1, 0, 0, 2, 0);
  bad[2] = mk_leaf(1ULL);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 3ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed backward cycle child_pos == 0 < 1");

  /* Out-of-bounds child index */
  bad[0] = mk_node(1, 0, 0, 0, 1, 2);
  bad[1] = mk_leaf(0ULL);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 2ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed OOB child_pos == n_nodes");

  /* Zero normal on internal node */
  bad[0] = mk_node(0, 0, 0, 5, 1, 2);
  bad[1] = mk_leaf(0ULL);
  bad[2] = mk_leaf(1ULL);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 3ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed zero normal (0,0,0)");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&bad[0], 0, 0, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects zero normal");

  /* Invalid leaf tags */
  bad[0] = mk_leaf(2ULL);
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 1ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed solid=2 leaf");
  bad[0].is_leaf = 2ULL;
  bad[0].solid = 0ULL;
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(bad, 1ULL) == BREP_ERR_CERT_FAIL,
        "fail-closed is_leaf=2");

  /* Coordinate & plane-d overflow guards */
  BrepBsp3DNode ovfA = mk_node(262145, 0, 0, 0, 1, 2);
  BrepBsp3DNode ovfD = mk_node(1, 0, 0, 274877906945LL, 1, 2);
  CHECK(leanqbe_brep_bsp3d_eval_plane(&ovfA, 0, 0, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects |a| = 2^18 + 1");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&ovfD, 0, 0, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects |d| = 2^38 + 1");
  BrepBsp3DNode okPl = mk_node(1, 0, 0, 0, 1, 2);
  CHECK(leanqbe_brep_bsp3d_eval_plane(&okPl, 262145, 0, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects |x| = 2^18 + 1");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&okPl, 0, -262145, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects |y| = -(2^18 + 1)");

  /* point_in_tree rejects invalid tree and overflow coords */
  BrepBsp3DNode box[8];
  build_box_tree(box, 0, 10, 0, 10, 0, 10);
  CHECK(leanqbe_brep_bsp3d_point_in_tree(box, 8, 262145, 0, 0) == BREP_ERR_CERT_FAIL,
        "point_in_tree rejects |x| > 2^18");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(bad, 1, 0, 0, 0) == BREP_ERR_CERT_FAIL,
        "point_in_tree rejects invalid tree");

  /* Capacity & invalid op guards */
  BrepBsp3DNode smallOut[10];
  memset(smallOut, 0xA5, sizeof(smallOut));
  CHECK(leanqbe_brep_bsp3d_complement(box, 8, smallOut, 7ULL) == BREP_ERR_CAPACITY,
        "complement rejects cap < n_src");
  BrepBsp3DBuf smallBuf = { smallOut, 15ULL, 99ULL, 0ULL };
  CHECK(leanqbe_brep_bsp3d_boolean_merge(box, 8, box, 8, BREP_OP_UNION, &smallBuf) ==
        BREP_ERR_CAPACITY, "boolean_merge rejects cap < n_a + n_b");
  CHECK(smallBuf.count == 99ULL, "boolean_merge leaves out->count untouched on capacity err");
  BrepBsp3DBuf okBuf = { smallOut, 10ULL, 99ULL, 0ULL };
  CHECK(leanqbe_brep_bsp3d_boolean_merge(box, 8, box, 8, 3ULL, &okBuf) == BREP_ERR_CERT_FAIL,
        "boolean_merge rejects invalid op=3");

  /* filter_faces capacity guard, cap=0, degenerate poly, & mid-loop error preservation */
  BrepBsp3DPoly fA[6], tinyKept[2];
  BrepBsp3DVert vA[24];
  build_box_faces(fA, vA, 0, 10, 0, 10, 0, 10, 0ULL, 1ULL);
  BrepBsp3DPolySet setA = { fA, 6, vA, 24 };
  BrepBsp3DPolyBuf tinyBuf = { tinyKept, 2ULL, 77ULL, 88ULL };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, box, 8, BREP_OP_UNION, &tinyBuf) ==
        BREP_ERR_CAPACITY, "filter_faces rejects tiny output cap=2 for 6 kept faces");
  CHECK(tinyBuf.count == 77ULL && tinyBuf.splits == 88ULL,
        "filter_faces preserves out->count/splits on mid-loop capacity err");
  /* out_cap = 0: succeeds when 0 kept (A \ A), fails closed with CAPACITY when >=1 kept */
  BrepBsp3DPolyBuf zeroBuf = { tinyKept, 0ULL, 55ULL, 66ULL };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, box, 8, BREP_OP_DIFF, &zeroBuf) == BREP_OK &&
        zeroBuf.count == 0ULL && zeroBuf.splits == 0ULL,
        "filter_faces cap=0 succeeds when 0 faces kept (A \\ A)");
  zeroBuf.count = 55ULL; zeroBuf.splits = 66ULL;
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, box, 8, BREP_OP_UNION, &zeroBuf) ==
        BREP_ERR_CAPACITY && zeroBuf.count == 55ULL && zeroBuf.splits == 66ULL,
        "filter_faces cap=0 fails closed when kept > 0 without clobbering counts");
  CHECK(leanqbe_brep_bsp3d_complement(box, 8, smallOut, 0ULL) == BREP_ERR_CAPACITY,
        "complement rejects out_cap=0");
  BrepBsp3DBuf zeroMerge = { smallOut, 0ULL, 44ULL, 0ULL };
  CHECK(leanqbe_brep_bsp3d_boolean_merge(box, 8, box, 8, BREP_OP_UNION, &zeroMerge) ==
        BREP_ERR_CAPACITY && zeroMerge.count == 44ULL,
        "boolean_merge rejects out_cap=0");

  /* Mid-loop error in filter_faces (poly 0 valid & kept, poly 1 malformed) preserves counts */
  fA[1].v_count = 2ULL;
  BrepBsp3DPoly bigKept[8];
  BrepBsp3DPolyBuf bigBuf = { bigKept, 8ULL, 123ULL, 456ULL };
  CHECK(leanqbe_brep_bsp3d_filter_faces(&setA, box, 8, BREP_OP_UNION, &bigBuf) ==
        BREP_ERR_CERT_FAIL && bigBuf.count == 123ULL && bigBuf.splits == 456ULL,
        "filter_faces mid-loop cert fail preserves out->count/splits");
  build_box_faces(fA, vA, 0, 10, 0, 10, 0, 10, 0ULL, 1ULL);

  /* [P1-1] 1-node leaf trees (leaf(0) & leaf(1)) MUST reject malformed polygons upfront! */
  BrepBsp3DNode leaf0[1] = { mk_leaf(0ULL) };
  BrepBsp3DNode leaf1[1] = { mk_leaf(1ULL) };
  BrepBsp3DPoly mal_int64min = { INT64_MIN, 0, 0, 0, 0, 4, 1ULL, 901ULL };
  BrepBsp3DPoly mal_vc0      = { 1, 0, 0, 0, 0, 0, 0ULL, 902ULL };
  BrepBsp3DPoly mal_vc1      = { 1, 0, 0, 0, 0, 1, 0ULL, 903ULL };
  BrepBsp3DPoly mal_oob      = { 1, 0, 0, 0, 999999ULL, 4, 0ULL, 904ULL };
  BrepBsp3DPoly mal_znormal  = { 0, 0, 0, 0, 0, 4, 0ULL, 905ULL };
  BrepBsp3DVert badV[4]      = { {262145, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 1, 1, 0} };
  BrepBsp3DPoly mal_vovf     = { 1, 0, 0, 0, 0, 4, 0ULL, 906ULL };
  const BrepBsp3DPoly *mals[5] = {
    &mal_int64min, &mal_vc0, &mal_vc1, &mal_oob, &mal_znormal
  };
  for (int m = 0; m < 5; m++) {
    CHECK(leanqbe_brep_bsp3d_check_poly_wf(mals[m], vA, 24) == BREP_ERR_CERT_FAIL,
          "check_poly_wf rejects malformed polygon");
    CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(mals[m], vA, 24, leaf0, 1, BREP_OP_DIFF) ==
          BREP_ERR_CERT_FAIL, "leaf(0) classify_poly_in_tree rejects malformed polygon");
    CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(mals[m], vA, 24, leaf1, 1, BREP_OP_DIFF) ==
          BREP_ERR_CERT_FAIL, "leaf(1) classify_poly_in_tree rejects malformed polygon");
    BrepBsp3DPolySet mSet = { mals[m], 1, vA, 24 };
    bigBuf.count = 321ULL; bigBuf.splits = 654ULL;
    CHECK(leanqbe_brep_bsp3d_filter_faces(&mSet, leaf0, 1, BREP_OP_DIFF, &bigBuf) ==
          BREP_ERR_CERT_FAIL && bigBuf.count == 321ULL && bigBuf.splits == 654ULL,
          "leaf(0) filter_faces rejects malformed polygon without wraparound");
    CHECK(leanqbe_brep_bsp3d_filter_faces(&mSet, leaf1, 1, BREP_OP_DIFF, &bigBuf) ==
          BREP_ERR_CERT_FAIL && bigBuf.count == 321ULL && bigBuf.splits == 654ULL,
          "leaf(1) filter_faces rejects malformed polygon without wraparound");
  }
  CHECK(leanqbe_brep_bsp3d_check_poly_wf(&mal_vovf, badV, 4) == BREP_ERR_CERT_FAIL,
        "check_poly_wf rejects overflow vertex coordinate");
  CHECK(leanqbe_brep_bsp3d_classify_poly_in_tree(&mal_vovf, badV, 4, leaf1, 1, BREP_OP_UNION) ==
        BREP_ERR_CERT_FAIL, "leaf(1) rejects overflow vertex coordinate");

  /* INT64_MIN / INT64_MAX & UINT64_MAX adversarial extremes */
  BrepBsp3DNode extMin = mk_node(INT64_MIN, 0, 0, 0, 1, 2);
  BrepBsp3DNode extMax = mk_node(0, INT64_MAX, 0, INT64_MAX, 1, 2);
  CHECK(leanqbe_brep_bsp3d_eval_plane(&extMin, 0, 0, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects INT64_MIN normal");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&extMax, 0, 0, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects INT64_MAX normal/d");
  CHECK(leanqbe_brep_bsp3d_eval_plane(&okPl, INT64_MIN, 0, 0) == BREP_BSP3D_EVAL_ERR &&
        leanqbe_brep_bsp3d_eval_plane(&okPl, 0, INT64_MAX, 0) == BREP_BSP3D_EVAL_ERR,
        "eval_plane rejects INT64_MIN/INT64_MAX point coords");
  CHECK(leanqbe_brep_bsp3d_point_in_tree(box, 8, INT64_MIN, 0, 0) == BREP_ERR_CERT_FAIL &&
        leanqbe_brep_bsp3d_point_in_tree(box, 8, 0, 0, INT64_MAX) == BREP_ERR_CERT_FAIL,
        "point_in_tree rejects INT64_MIN/INT64_MAX coords");
  CHECK(leanqbe_brep_bsp3d_check_tree_wf(box, UINT64_MAX) == BREP_ERR_CERT_FAIL &&
        leanqbe_brep_bsp3d_point_in_tree(box, UINT64_MAX, 0, 0, 0) == BREP_ERR_CERT_FAIL &&
        leanqbe_brep_bsp3d_complement(box, UINT64_MAX, smallOut, 10ULL) == BREP_ERR_CERT_FAIL &&
        leanqbe_brep_bsp3d_boolean_merge(box, UINT64_MAX, box, 8, BREP_OP_UNION, &okBuf) ==
          BREP_ERR_CERT_FAIL &&
        leanqbe_brep_bsp3d_classify_poly_in_tree(&fA[0], vA, 24, box, UINT64_MAX, BREP_OP_UNION) ==
          BREP_ERR_CERT_FAIL &&
        leanqbe_brep_bsp3d_filter_faces(&setA, box, UINT64_MAX, BREP_OP_UNION, &bigBuf) ==
          BREP_ERR_CERT_FAIL,
        "all public APIs fail closed on n_nodes = UINT64_MAX");
}

int main(void) {
  test_primitives();
  test_coplanar_flush_union();
  test_identical_and_half_diff();
  test_kissing_edge_and_vertex();
  test_nested_hollow_cavity();
  test_chained_csg_oracle();
  test_poly_classification();
  test_adversarial_fail_closed();

  printf("verified_bsp3d_test: %d passed, %d failed\n", g_pass, g_fail);
  return g_fail == 0 ? 0 : 1;
}
