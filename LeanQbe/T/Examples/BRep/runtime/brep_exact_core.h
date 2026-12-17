#ifndef BREP_EXACT_CORE_H
#define BREP_EXACT_CORE_H

#ifdef __cplusplus
#ifndef _Static_assert
#define _Static_assert static_assert
#endif
#endif
#include "brep_tier0_proto.h"
#include "brep_bsp3d_proto.h"
#include "brep_poly_bool_total_proto.h"
#include "brep_analytic_total_proto.h"
#include "brep_quadric_csg_prod_proto.h"
#include "brep_step_v2_proto.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Status Codes & Operation Flags (Mirrors BRep/Src/Header.lean v2)
 * ============================================================================ */
#define BREP_ERR_OOM         0ULL
#define BREP_OK              1ULL
#define BREP_ERR_BUDGET      2ULL
#define BREP_ERR_DEGENERATE  3ULL
#define BREP_ERR_UNSUPPORTED 4ULL
#define BREP_ERR_CAPACITY    5ULL
#define BREP_ERR_CERT_FAIL   6ULL

#define BREP_OP_UNION        1ULL
#define BREP_OP_INTERSECTION 2ULL
#define BREP_OP_DIFFERENCE   3ULL

#define BREP_PROXY_TORUS     3ULL

/* ============================================================================
 * 2. Arbitrary-Precision Integer & Rational (GMP-free, mirrors BigInt/BigRat)
 *    Fast inline i64 path for small values; dynamic base-2^32 limbs on overflow.
 * ============================================================================ */
typedef struct {
    i32  sign;      /* -1, 0, +1 */
    u32  len;       /* number of active limbs (0 iff sign == 0) */
    u32  cap;       /* allocated capacity (0 if inline_limbs used) */
    u32 *limbs;     /* points to heap array if cap > 0, else inline_limbs */
    u32  inline_limbs[4];
} BrepBigInt;

typedef struct {
    BrepBigInt num;
    BrepBigInt den; /* always strictly positive, gcd(|num|, den) == 1 */
} BrepBigRat;

/* ============================================================================
 * 3. Canonical Single Real Primitive Number Field Q(theta) = Q[z]/(M(z))
 *    Supports:
 *      BREP_NF_Q           : d = 1, M(z) = z
 *      BREP_NF_SQRT2       : d = 2, M(z) = z^2 - 2,           theta = sqrt(2)
 *      BREP_NF_SQRT3       : d = 2, M(z) = z^2 - 3,           theta = sqrt(3)
 *      BREP_NF_SQRT2_SQRT3 : d = 4, M(z) = z^4 - 10z^2 + 1,   theta = sqrt(2)+sqrt(3)
 *      BREP_NF_QUAD_D      : d = 2, M(z) = z^2 - d,           theta = sqrt(d)
 *      BREP_NF_BIQUAD      : d = 4, M(z) = z^4 - 2(d1+d2)z^2 + (d1-d2)^2,
 *                            theta = sqrt(d1) + sqrt(d2) (1 < d1 < d2 square-free)
 *      BREP_NF_PRIMITIVE   : arbitrary real Q[z]/(M(z)), deg in 1..BREP_NF_MAX_DEG (16)
 * ============================================================================ */
#define BREP_NF_INLINE_DEG 4
#define BREP_NF_MAX_DEG    16

typedef enum {
    BREP_NF_Q           = 0,
    BREP_NF_SQRT2       = 1,
    BREP_NF_SQRT3       = 2,
    BREP_NF_SQRT2_SQRT3 = 3,
    BREP_NF_QUAD_D      = 4, /* dynamic Q(sqrt(d)), d > 1 square-free */
    BREP_NF_BIQUAD      = 5, /* dynamic Q(sqrt(d1) + sqrt(d2)), 1 < d1 < d2 square-free */
    BREP_NF_PRIMITIVE   = 6  /* arbitrary real Q[z]/(M(z)), deg in 1..BREP_NF_MAX_DEG (16) */
} BrepNfKind;

typedef struct {
    BrepNfKind kind;
    u32        deg;                                 /* 1..BREP_NF_MAX_DEG */
    u64        quad_d;                              /* 0 for Q; d for deg 2; d1 for deg 4 */
    u64        quad_d2;                             /* 0 for deg <= 2; d2 (> d1) for deg 4 */
    i64        minpoly[BREP_NF_INLINE_DEG + 1];     /* legacy i64 minimal poly when deg <= 4 & fits i64 */
    BrepBigRat theta_lo;                            /* exact certified lower bound for theta */
    BrepBigRat theta_hi;                            /* exact certified upper bound for theta */
    double     theta_approx;                        /* fast preview only */
    BrepBigInt minpoly_bi[BREP_NF_MAX_DEG + 1];     /* exact integer primitive M(z), lc > 0 */
    bool       has_minpoly_bi;                      /* true when minpoly_bi initialized */
} BrepNumField;

typedef struct {
    u32         deg;                                /* field degree (1..BREP_NF_MAX_DEG) */
    BrepBigRat  c[BREP_NF_INLINE_DEG];              /* inline storage for i < 4 (100% source-compat!) */
    BrepBigRat *c_ext;                              /* heap array of (deg - 4) elements iff deg > 4, else NULL */
} BrepNfElem;

static inline BrepBigRat *nfe_at(BrepNfElem *e, u32 i) {
    return (i < BREP_NF_INLINE_DEG) ? &e->c[i] : &e->c_ext[i - BREP_NF_INLINE_DEG];
}

static inline const BrepBigRat *nfe_at_c(const BrepNfElem *e, u32 i) {
    return (i < BREP_NF_INLINE_DEG) ? &e->c[i] : &e->c_ext[i - BREP_NF_INLINE_DEG];
}

typedef struct {
    BrepNfElem x, y, z;
} BrepVec3Nf;

typedef struct {
    BrepNfElem u, v;
} BrepVec2Nf;

/* Exact univariate polynomial over Q(theta): sum_{i=0}^deg c[i] * x^i */
#define BREP_POLY1_MAX_DEG 40
typedef struct {
    i32        deg;                        /* -1 for zero polynomial */
    i32        alloc_deg;                  /* highest initialized slot index (-1 if none) */
    BrepNfElem c[BREP_POLY1_MAX_DEG + 1];
} BrepPoly1;

/* Exact bivariate polynomial over Q(theta): sum c[i][j] * u^i * v^j */
#define BREP_POLY2_MAX_U 8
#define BREP_POLY2_MAX_V 8
typedef struct {
    i32        deg_u;                      /* -1 for zero polynomial */
    i32        deg_v;
    i32        alloc_u;                    /* highest initialized u index (-1 if none) */
    i32        alloc_v;                    /* highest initialized v index (-1 if none) */
    BrepNfElem c[BREP_POLY2_MAX_U + 1][BREP_POLY2_MAX_V + 1];
} BrepPoly2;

/* Exact real algebraic number (root of squarefree P in Q(theta)[x] on [lo, hi])
 * NOTE: poly is heap-allocated ONLY when !is_nf (NULL for all rational/Q(theta) values -> 34x smaller!) */
typedef struct {
    bool       is_nf;       /* true -> exact element val in Q(theta), no root needed */
    BrepNfElem val;         /* valid if is_nf == true */
    BrepPoly1 *poly;        /* squarefree defining poly over Q(theta), allocated iff !is_nf */
    BrepBigRat lo;          /* exact rational isolating lower bound */
    BrepBigRat hi;          /* exact rational isolating upper bound */
    i32        sgn_lo;      /* sign of poly(lo) in {-1, +1} */
    i32        sgn_hi;      /* sign of poly(hi) in {-1, +1} */
} BrepRealAlg;

/* ============================================================================
 * 4. Exact Surface Representation (Pure-Q Stereographic + Q(theta) Implicit)
 * ============================================================================ */
typedef enum {
    BREP_SURF_PLANE       = 1,
    BREP_SURF_CYLINDER    = 2,
    BREP_SURF_SPHERE      = 3,
    BREP_SURF_CONE        = 4,
    BREP_SURF_TORUS       = 5,
    BREP_SURF_HYPERBOLOID = 6
} BrepSurfKind;

typedef struct {
    BrepSurfKind    kind;
    i32             orient;      /* +1: outward normal is +grad(F), -1: -grad(F) */
    bool            certified;   /* true iff num(F(S(u,v))) === 0 verified! */

    /* Canonical frame in Q(theta)^3:
     * PLANE:    origin = O, e1 = U, e2 = V, axis = outward unit-ish normal N,
     *           param: S(u,v) = O + u*U + v*V, F(P) = N.(P - O) = 0
     * CYLINDER: origin = C, e1, e2 = quadrant basis (90 deg arc from e1 to e2),
     *           axis = a, r_major = R, z0, z1 = axial bounds;
     *           param: S(u,v) = C + R*(c(u)*e1 + s(u)*e2) + (z0 + v*(z1-z0))*a
     * SPHERE:   origin = C, e1, e2 = longitude quadrant basis, axis = e3 (north),
     *           r_major = R, hemi = 0 (south, v=0 pole, v=1 eq) or 1 (north, v=0 eq, v=1 pole)
     * CONE:     origin = apex A, e1, e2 = quadrant basis, axis = a,
     *           r_major = slope k = tan(alpha), z0, z1 = axial bounds
     * TORUS:    origin = C, e1, e2 = major quadrant basis, axis = e3,
     *           r_major = R, r_minor = r, minor_quad = 0..3 */
    BrepVec3Nf      origin;
    BrepVec3Nf      e1;
    BrepVec3Nf      e2;
    BrepVec3Nf      axis;
    BrepNfElem      r_major;
    BrepNfElem      r_minor;
    BrepNfElem      z0;
    BrepNfElem      z1;
    i32             hemi;        /* sphere: 0=south, 1=north */
    i32             minor_quad;  /* torus: 0..3 */
    i32             quad_idx;    /* cylinder/sphere/torus longitude quadrant 0..3 */

    /* Exact general implicit quadric/plane coefficients (for Lazard-Petitjean & fast eval):
     * F(x,y,z) = q[0]*x^2 + q[1]*y^2 + q[2]*z^2 + q[3]*xy + q[4]*xz + q[5]*yz
     *          + q[6]*x + q[7]*y + q[8]*z + q[9] */
    BrepNfElem      imp_q[10];

    /* Tier 0 certified centered-form proxy & untrimmed AABB */
    BrepIvSurfProxy proxy;
    BrepIvBox3      bbox;
} BrepSurf;

/* ============================================================================
 * 5. Exact 2D UV Trim Curves, Loops, Faces, & Two-Layer Sheet Topology
 * ============================================================================ */
typedef enum {
    BREP_UV_SEG_LINE  = 1, /* straight line segment in UV (exact) */
    BREP_UV_SEG_POLE  = 2, /* collapsed UV_POLE_EDGE (contracts to 1 GeomVert in 3D!) */
    BREP_UV_SEG_ALG   = 3  /* smooth u-monotone (or v-monotone) branch of alg curve G(u,v)=0 */
} BrepUvSegKind;

typedef struct {
    BrepUvSegKind kind;
    /* Exact endpoints in UV */
    BrepRealAlg   u0, v0;
    BrepRealAlg   u1, v1;
    /* For BREP_UV_SEG_ALG: heap-allocated defining squarefree curve G(u,v)=0 (NULL for LINE/POLE -> 50x smaller!) */
    BrepPoly2    *curve_g;
    bool          u_monotone;    /* true: parameterized by u; false: vertical/v-monotone */
    BrepBigRat    mid_param;     /* exact rational midpoint q_k along monotone axis */
    BrepRealAlg   mid_val;       /* exact root v*(q_k) (or u*(q_k)) on the branch */
    BrepBigRat    mid_lo, mid_hi;/* tight rational bracket around mid_val */
    i32           alg_branch_rank;/* cached branch ordinal rank at mid_param (-1 if uncomputed) */
    /* Linked 3D canonical GeomCurve id & orientation */
    u32           geom_curve_id;
    bool          curve_reversed;
    u32           src_vert_id;   /* GeomVert id at (u0,v0) */
    u32           dst_vert_id;   /* GeomVert id at (u1,v1) */
    /* Cached 2D UV bounding box (Tier 0) */
    BrepIvBox2    uv_box;
} BrepUvSeg;

typedef struct {
    bool       is_hole;   /* false: outer CCW loop; true: inner CW hole loop */
    u32        n_segs;
    u32        cap_segs;
    BrepUvSeg *segs;
} BrepUvLoop;

typedef struct {
    u32        surf_id;       /* index into BrepShell.surfs */
    i32        orient;        /* +1 normal matches surf, -1 flipped */
    u32        sheet_id;      /* owning BrepSheet index */
    u32        origin_shell;  /* 0=A, 1=B (for witness traceability) */
    u32        origin_face;   /* original face index in A or B */

    u32        n_loops;
    u32        cap_loops;
    BrepUvLoop *loops;        /* loops[0] = outer CCW; loops[1..] = CW holes */

    /* Mandatory strictly rational interior witness (u0, v0) in Q^2! */
    BrepBigRat wit_u;
    BrepBigRat wit_v;
    BrepVec3Nf wit_pt3;       /* exact S(wit_u, wit_v) in Q(theta)^3 */

    /* Cached trimmed face 3D AABB (Tier 0) */
    BrepIvBox3 bbox;

    /* Lightweight host CAD face provenance metadata (for live face-picking & styling) */
    u64        user_face_entity; /* e.g. SolveSpace hEntity.v (0 = none) */
    u32        user_color;       /* packed ARGB32 (0 = default) */
    u32        user_tag;         /* optional host tag / group id */
} BrepFace;

/* Canonical 3D Geometric Layer */
typedef struct {
    BrepRealAlg x, y, z;
    double      dx, dy, dz;   /* certified/high-precision double for mesh export */
} BrepGeomVert;

typedef struct {
    u32    v_start;           /* GeomVert id */
    u32    v_end;             /* GeomVert id */
    bool   is_pole;           /* collapsed pole edge */
    /* Single-pass canonical 3D polyline sampling (shared bit-identically by adjacent faces!) */
    u32    n_pts;
    u32    cap_pts;
    double *pts_xyz;          /* 3 * n_pts doubles: pts[0]=v_start, pts[n-1]=v_end */
} BrepGeomCurve;

/* Combinatorial Manifold Sheet Layer (Strictly 2-Manifold per Sheet!) */
typedef struct {
    u32 face_id;
    u32 loop_idx;
    u32 seg_idx;
    u32 geom_curve_id;
    u32 topo_edge_id;
    u32 twin_he;
    u32 next_he;
    u32 prev_he;
    u32 src_topo_vert;
    u32 dst_topo_vert;
    u32 src_geom_vert;
    u32 dst_geom_vert;
    bool is_pole;
} BrepHalfEdge;

typedef struct {
    u32 he0;
    u32 he1;                  /* strictly 2 opposite half-edges! */
    u32 geom_curve_id;
    u32 radial_next;          /* links coincident knife edges sharing geom_curve_id */
} BrepTopoEdge;

typedef struct {
    u32 geom_vert_id;
    u32 rep_he;               /* one outgoing half-edge in this vertex umbrella */
    u32 sheet_id;
} BrepTopoVert;

typedef struct {
    u32  n_faces;
    u32  n_topo_verts;
    u32  n_topo_edges;
    u32  n_hole_rings;        /* R_s */
    i32  euler_chi;           /* V - E + F - R */
    i32  genus;               /* (2 - chi) / 2 >= 0 */
    bool is_cavity;           /* true if interior void cavity (inverted orientation) */
    u32  rep_face_id;         /* representative face for 1-per-sheet ray witness */
    BrepIvBox3 bbox;
} BrepSheet;

typedef struct {
    BrepNumField  nf;

    u32           n_surfs, cap_surfs;
    BrepSurf     *surfs;

    u32           n_faces, cap_faces;
    BrepFace     *faces;

    /* Geometric Layer */
    u32           n_gverts, cap_gverts;
    BrepGeomVert *gverts;

    u32           n_gcurves, cap_gcurves;
    BrepGeomCurve *gcurves;

    /* Combinatorial Sheet Layer */
    u32           n_hes, cap_hes;
    BrepHalfEdge *hes;

    u32           n_tedges, cap_tedges;
    BrepTopoEdge *tedges;

    u32           n_tverts, cap_tverts;
    BrepTopoVert *tverts;

    u32           n_sheets, cap_sheets;
    BrepSheet    *sheets;

    /* Tier -1 / Tier 0 Acceleration Structures */
    BrepIvBox3    bbox;
    BrepDop14     dop14;
    u32           n_bvh_nodes, cap_bvh_nodes;
    BrepBvhNode  *bvh_nodes;
    u32          *bvh_face_ids;
} BrepShell;

/* ============================================================================
 * 6. Proof-Carrying Boolean Witness & 5-Part CertCheck Report (v2 §5.2)
 * ============================================================================ */
typedef enum {
    WIT_NONE                = 0,
    WIT_DISJOINT_BVH_CERT   = 1, /* Zero-bignum fast path (B01, B03, T12+, T19!) */
    WIT_FULL_DUAL_PARTITION = 2  /* Full 5-part dual boundary-partition witness */
} BrepWitKind;

typedef enum {
    PRUNE_AABB          = 1,
    PRUNE_DOP14         = 2,
    PRUNE_IMPLICIT_A    = 3, /* 0 not in F_A(Box_B) */
    PRUNE_IMPLICIT_B    = 4, /* 0 not in F_B(Box_A) */
    PRUNE_SUBBOX_IMP_A  = 5,
    PRUNE_SUBBOX_IMP_B  = 6
} BrepPruneKind;

typedef struct {
    u32           node_a;
    u32           node_b;
    BrepPruneKind kind;
} BrepDisjointItem;

/* Exact System V AMD64 ABI structs matching LeanQbe kernel-verified byteSem
 * CodeImage (`NativeBRepPureGprFull.brepPureGprFullReal`, 43 fns, <= std3, 0 sorry) */
#define BREP_X64_COVER_LEAF    0u
#define BREP_X64_COVER_SPLIT_A 1u
#define BREP_X64_COVER_SPLIT_B 2u

#define BREP_X64_UV_HE_POLE     1u
#define BREP_X64_UV_HE_LINE     2u
#define BREP_X64_UV_HE_BOUNDARY 4u
#define BREP_X64_UV_HE_ACTIVE   8u
#define BREP_X64_UV_LOOP_CW     0u
#define BREP_X64_UV_LOOP_CCW    1u
#define BREP_X64_UV_LOOP_CURVED 1u
#define BREP_X64_UV_LOOP_POLE   2u

typedef struct {
    u32 src_tv, dst_tv, src_gv, dst_gv;
    u32 topo_edge, geom_curve, face_idx, twin;
    u32 next, prev, is_pole, pad;
} BrepX64HalfEdge;
_Static_assert(sizeof(BrepX64HalfEdge) == 48, "BrepX64HalfEdge must be 48 bytes");
_Static_assert(offsetof(BrepX64HalfEdge, topo_edge) == 16, "BrepX64HalfEdge.topo_edge offset");
_Static_assert(offsetof(BrepX64HalfEdge, twin) == 28, "BrepX64HalfEdge.twin offset");
_Static_assert(offsetof(BrepX64HalfEdge, next) == 32, "BrepX64HalfEdge.next offset");
_Static_assert(offsetof(BrepX64HalfEdge, prev) == 36, "BrepX64HalfEdge.prev offset");
_Static_assert(offsetof(BrepX64HalfEdge, is_pole) == 40, "BrepX64HalfEdge.is_pole offset");

typedef struct {
    u32 node_a, node_b, reason, meta32;
    u64 sep_nx, sep_ny, sep_nz;
} BrepX64DisjointItem;
_Static_assert(sizeof(BrepX64DisjointItem) == 40, "BrepX64DisjointItem must be 40 bytes");
_Static_assert(offsetof(BrepX64DisjointItem, sep_nx) == 16, "BrepX64DisjointItem.sep_nx offset");

typedef struct {
    u64                  mode;
    u64                  n_items;
    BrepX64DisjointItem *items;
    u64                  n_sheet_rays;
    u64                 *sheet_rays;
    u32                 *sheet_map;
    u64                  global_sep[2];
} BrepX64DisjointWit;
_Static_assert(sizeof(BrepX64DisjointWit) == 64, "BrepX64DisjointWit must be 64 bytes");
_Static_assert(offsetof(BrepX64DisjointWit, items) == 16, "BrepX64DisjointWit.items offset");
_Static_assert(offsetof(BrepX64DisjointWit, global_sep) == 48, "BrepX64DisjointWit.global_sep offset");

typedef struct {
    const BrepBvhNode     *bvh_a;
    const BrepBvhNode     *bvh_b;
    const BrepIvSurfProxy *surfs_a;
    const BrepIvSurfProxy *surfs_b;
    u64                    n_nodes_a;
    u64                    n_nodes_b;
} BrepX64BvhPairView;
_Static_assert(sizeof(BrepX64BvhPairView) == 48, "BrepX64BvhPairView must be 48 bytes");

typedef struct {
    u32 kind, node_a, node_b, child0, child1, pad0;
    u64 pad1;
} BrepX64BvhCoverStep;
_Static_assert(sizeof(BrepX64BvhCoverStep) == 32, "BrepX64BvhCoverStep must be 32 bytes");

typedef struct {
    u32 origin_shell, origin_sheet, in_other, kept, out_sheet, flip_orient, ray_in_a, ray_in_c;
} BrepX64SheetMapEntry;
_Static_assert(sizeof(BrepX64SheetMapEntry) == 32, "BrepX64SheetMapEntry must be 32 bytes");

typedef struct {
    u32 in_a, in_b, in_c, transverse, inf_wind_a, inf_wind_b, inf_wind_c, cell_id;
} BrepX64RaySample;
_Static_assert(sizeof(BrepX64RaySample) == 32, "BrepX64RaySample must be 32 bytes");

typedef struct {
    u32 origin_shell, origin_face, in_other, kept, out_face, flip_orient, uv_loops_ok, no_cross_ok;
} BrepX64FaceMapEntry;
_Static_assert(sizeof(BrepX64FaceMapEntry) == 32, "BrepX64FaceMapEntry must be 32 bytes");

typedef struct {
    u32 v_from, v_to, twin, next, prev, loop_id, flags, poly_handle;
} BrepX64UvHalfEdge;
_Static_assert(sizeof(BrepX64UvHalfEdge) == 32, "BrepX64UvHalfEdge must be 32 bytes");
_Static_assert(offsetof(BrepX64UvHalfEdge, flags) == 24, "BrepX64UvHalfEdge.flags offset");

typedef struct {
    i64 u, v;
} BrepX64UvVert2;
_Static_assert(sizeof(BrepX64UvVert2) == 16, "BrepX64UvVert2 must be 16 bytes");

typedef struct {
    u32 face_id, orient, enclosing_loop, first_he, edge_cnt, flags, probe_he, min_vert;
} BrepX64UvLoopDesc;
_Static_assert(sizeof(BrepX64UvLoopDesc) == 32, "BrepX64UvLoopDesc must be 32 bytes");

typedef struct {
    u32 surf_id, surf_kind, orient_bit, origin_shell, origin_class, kept, he_first, he_cnt;
} BrepX64CoplanarFaceDesc;
_Static_assert(sizeof(BrepX64CoplanarFaceDesc) == 32, "BrepX64CoplanarFaceDesc must be 32 bytes");

typedef struct {
    u32 surf_kind, n_segs, is_outer, flags;
} BrepX64ExportLoop;
_Static_assert(sizeof(BrepX64ExportLoop) == 16, "BrepX64ExportLoop must be 16 bytes");

typedef struct {
    u32 v0, v1, v2, pad;
} BrepX64TriIdx;
_Static_assert(sizeof(BrepX64TriIdx) == 16, "BrepX64TriIdx must be 16 bytes");

typedef struct {
    i64 u0, v0, u1, v1, u2, v2;
} BrepX64UvTri;
_Static_assert(sizeof(BrepX64UvTri) == 48, "BrepX64UvTri must be 48 bytes");

typedef struct {
    u32 creator_feature, tool_feature, surf_kind, origin_face;
    u32 cell_rank, orient_bit, entity_kind, entity_idx;
} BrepX64TopoName;
_Static_assert(sizeof(BrepX64TopoName) == 32, "BrepX64TopoName must be 32 bytes");
_Static_assert(offsetof(BrepX64TopoName, entity_kind) == 24, "BrepX64TopoName.entity_kind offset");
_Static_assert(offsetof(BrepX64TopoName, entity_idx) == 28, "BrepX64TopoName.entity_idx offset");

typedef struct {
    const BrepX64TopoName *names_a;
    const BrepX64TopoName *names_b;
    const BrepX64TopoName *names_c;
    u64                    n_a;
    u64                    n_b;
    u64                    n_c;
} BrepX64TopoLineageView;
_Static_assert(sizeof(BrepX64TopoLineageView) == 48, "BrepX64TopoLineageView must be 48 bytes");

/* Module IDs & per-function bit IDs (0..42) for live verified x86-64 telemetry */
enum {
    BREP_X64_MOD_TIER0 = 0,
    BREP_X64_MOD_CERT_COND1 = 1,
    BREP_X64_MOD_CERT_V2 = 2,
    BREP_X64_MOD_POINT_IN_FACE = 3,
    BREP_X64_MOD_QUADRIC_MODE_B = 4,
    BREP_X64_MOD_UV_ARRANGE = 5,
    BREP_X64_MOD_SHELL_EXPORT = 6,
    BREP_X64_MOD_TOPONAME = 7,
    BREP_X64_MOD_BSP3D = 8,
    BREP_X64_MOD_STEP_EXPORT_V2 = 9,
    BREP_X64_MOD_STEP_VERIFY = 10,
    BREP_X64_MOD_XFORM_PROD = 11,
    BREP_X64_MOD_MINK_PROD = 12,
    BREP_X64_MOD_POLY_BOOL_TOTAL = 13,
    BREP_X64_MOD_PROFILE_PROD = 14,
    BREP_X64_MOD_ANALYTIC_TOTAL = 15,
    BREP_X64_MOD_QUADRIC_CSG_PROD = 16
};

enum {
    /* Tier0 (0..17) */
    BREP_X64_FN_F64_BITS_TO_KEY = 0,
    BREP_X64_FN_KEY_TO_F64_BITS = 1,
    BREP_X64_FN_IVBOX3_OVERLAPS = 2,
    BREP_X64_FN_IVBOX3_UNION = 3,
    BREP_X64_FN_DOP14_OVERLAPS = 4,
    BREP_X64_FN_FB64_SET_INDET = 5,
    BREP_X64_FN_FB64_PACK = 6,
    BREP_X64_FN_FB64_FROM_I64 = 7,
    BREP_X64_FN_FB64_FROM_F64_BITS = 8,
    BREP_X64_FN_FB64_NEG = 9,
    BREP_X64_FN_FB64_SGN = 10,
    BREP_X64_FN_FB64_ADD = 11,
    BREP_X64_FN_FB64_SUB = 12,
    BREP_X64_FN_FB64_MUL = 13,
    BREP_X64_FN_FB64_SQR = 14,
    BREP_X64_FN_FB64_FROM_KEY_INTERVAL = 15,
    BREP_X64_FN_FB64_IMPLICIT_DISJOINT = 16,
    BREP_X64_FN_ORIENT2D_I128 = 17,
    /* CertCheck (18..20) */
    BREP_X64_FN_CHECK_SHEET_TOPO = 18,
    BREP_X64_FN_CHECK_DISJOINT_ITEM = 19,
    BREP_X64_FN_CHECK_DISJOINT_ITEMS_ALL = 20,
    /* CertCheckV2 (21..25) */
    BREP_X64_FN_CHECK_REGOP_BIT = 21,
    BREP_X64_FN_CHECK_BVH_COVER_TREE = 22,
    BREP_X64_FN_CHECK_DISJOINT_SHEET_MAP = 23,
    BREP_X64_FN_CHECK_RAY_SAMPLES_ALL = 24,
    BREP_X64_FN_CHECK_UV_FACE_COVER = 25,
    /* PointInFace (26) */
    BREP_X64_FN_POINT_IN_POLY_UV_I128 = 26,
    /* QuadricSurf (27) */
    BREP_X64_FN_F64_ULP_WITHIN_2 = 27,
    /* TopoName (28..31) */
    BREP_X64_FN_TOPONAME_CMP = 28,
    BREP_X64_FN_TOPONAME_MAP_CHECK_SORTED = 29,
    BREP_X64_FN_TOPONAME_BSEARCH = 30,
    BREP_X64_FN_TOPONAME_CHECK_LINEAGE = 31,
    /* UvArrange (32..39) */
    BREP_X64_FN_KEY_WIDEN_SAT = 32,
    BREP_X64_FN_IVBOX3_WIDEN_ULP = 33,
    BREP_X64_FN_I64_MUL_EQ_I128 = 34,
    BREP_X64_FN_UV_DCEL_CHECK_TWINS = 35,
    BREP_X64_FN_UV_CAN_MERGE_COLLINEAR = 36,
    BREP_X64_FN_UV_CW_HOLE_PROBE_EDGE = 37,
    BREP_X64_FN_UV_CHECK_FACE_NESTING = 38,
    BREP_X64_FN_COPLANAR_FACES_MERGEABLE = 39,
    /* ShellExport (40..42) */
    BREP_X64_FN_CHECK_EXPORT_LOOPS = 40,
    BREP_X64_FN_CHECK_MESH_WATERTIGHT = 41,
    BREP_X64_FN_CHECK_UV_TRIS_JACOBIAN = 42,
    /* NativeBRepBsp3D (43..52) */
    BREP_X64_FN_BSP3D_EVAL_PLANE = 43,
    BREP_X64_FN_BSP3D_CHECK_TREE_WF = 44,
    BREP_X64_FN_BSP3D_POINT_IN_TREE = 45,
    BREP_X64_FN_BSP3D_COMPLEMENT = 46,
    BREP_X64_FN_BSP3D_PRUNE_INPLACE = 47,
    BREP_X64_FN_BSP3D_BOOLEAN_MERGE = 48,
    BREP_X64_FN_BSP3D_CLASSIFY_POLY = 49,
    BREP_X64_FN_BSP3D_CHECK_POLY_WF = 50,
    BREP_X64_FN_BSP3D_CLASSIFY_POLY_IN_TREE = 51,
    BREP_X64_FN_BSP3D_FILTER_FACES = 52,
    /* NativeBRepStepExport v2 + NativeBRepStepVerify (53..57) */
    BREP_X64_FN_STEP_VALIDATE_VE = 53,
    BREP_X64_FN_STEP_VALIDATE_TOPO = 54,
    BREP_X64_FN_STEP_VALIDATE_LOOPS = 55,
    BREP_X64_FN_STEP_EXPORT_CANONICAL = 56,
    BREP_X64_FN_STEP_VERIFY_BYTES = 57,
    /* NativeBRepXformProd (58..68; 58..63 tracked in 64-bit fn_mask, all 11 in xform_prod_calls) */
    BREP_X64_FN_XFORM_CHECK_ORTHO_MAT = 58,
    BREP_X64_FN_XFORM_MAKE_CAYLEY_ROT_Z = 59,
    BREP_X64_FN_XFORM_MAKE_MIRROR_PLANE = 60,
    BREP_X64_FN_XFORM_PRODUCE_SHELL = 61,
    BREP_X64_FN_XFORM_PRODUCE_LINEAR_ARRAY = 62,
    BREP_X64_FN_XFORM_PRODUCE_POLAR_ARRAY = 63,
    BREP_X64_FN_XFORM_MAKE_CAYLEY_QUAT = 64,
    BREP_X64_FN_XFORM_COMPOSE_MAT = 65,
    BREP_X64_FN_XFORM_APPLY_POINTS = 66,
    BREP_X64_FN_XFORM_APPLY_PLANES = 67,
    BREP_X64_FN_XFORM_CHECK_SHELL_WATERTIGHT = 68,
    /* NativeBRepMinkowskiProd (69..73; tracked in mink_prod_calls) */
    BREP_X64_FN_MINKP_ERODE = 69,
    BREP_X64_FN_MINKP_DILATE = 70,
    BREP_X64_FN_MINKP_CHAMFER = 71,
    BREP_X64_FN_MINKP_SHELL = 72,
    BREP_X64_FN_MINKP_SEP = 73,
    /* NativeBRepProfileProd (74..76; tracked in profile_prod_calls) */
    BREP_X64_FN_PROF_PRODUCE_EXTRUDE = 74,
    BREP_X64_FN_PROF_PRODUCE_REVOLVE = 75,
    BREP_X64_FN_PROF_CHECK_WATERTIGHT = 76,
    /* NativeBRepAnalyticTotal (77..92; tracked in analytic_total_calls) */
    BREP_X64_FN_ATOTAL_JET_VALID = 77,
    BREP_X64_FN_ATOTAL_JET_LT = 78,
    BREP_X64_FN_ATOTAL_SWAP_SECTORS = 79,
    BREP_X64_FN_ATOTAL_SORT_JET_SECTORS = 80,
    BREP_X64_FN_ATOTAL_CHECK_ONE_STACK = 81,
    BREP_X64_FN_ATOTAL_CHECK_CAD3D_WF = 82,
    BREP_X64_FN_ATOTAL_CLASSIFY_OPEN = 83,
    BREP_X64_FN_ATOTAL_PROP_CLOSURE = 84,
    BREP_X64_FN_ATOTAL_REGULARIZE_3D = 85,
    BREP_X64_FN_ATOTAL_EXTRACT_BND = 86,
    BREP_X64_FN_ATOTAL_SORT_BRANCHES = 87,
    BREP_X64_FN_ATOTAL_DECOMPOSE_BRANCH = 88,
    BREP_X64_FN_ATOTAL_DECOMPOSE_ALL = 89,
    BREP_X64_FN_ATOTAL_CHECK_ONE_VERT = 90,
    BREP_X64_FN_ATOTAL_CHECK_TRIPLE_VERT = 91,
    BREP_X64_FN_ATOTAL_RUN_PIPELINE = 92,
    /* NativeBRepQuadricCsgProd (93..105; tracked in qcsg_prod_calls) */
    BREP_X64_FN_QCSG_CHECK_SURF = 93,
    BREP_X64_FN_QCSG_EVAL_SURF_SIGN = 94,
    BREP_X64_FN_QCSG_EVAL_SURF_GRAD = 95,
    BREP_X64_FN_QCSG_POINT_IN_SOLID = 96,
    BREP_X64_FN_QCSG_CLASSIFY_PLANE_QUADRIC = 97,
    BREP_X64_FN_QCSG_CLASSIFY_SSI_PAIR = 98,
    BREP_X64_FN_QCSG_SECTOR_JET_CMP = 99,
    BREP_X64_FN_QCSG_SORT_BRANCH_SECTORS = 100,
    BREP_X64_FN_QCSG_PRODUCE_BOOL_3CELLS = 101,
    BREP_X64_FN_QCSG_EXTRACT_BOOL_FACES = 102,
    BREP_X64_FN_QCSG_DECOMPOSE_SHELLS = 103,
    BREP_X64_FN_QCSG_VERIFY_BRANCH_RING = 104,
    BREP_X64_FN_QCSG_VERIFY_PRODUCED_GRAPH = 105,
    BREP_X64_FN_TOTAL = 106
};

typedef struct {
    u64 tier0;
    u64 cert_cond1;
    u64 cert_v2;
    u64 point_in_face;
    u64 quadric_mode_b;
    u64 uv_arrange;
    u64 shell_export;
    u64 toponame;
    u64 fn_mask;               /* bitmask of distinct verified x86-64 symbols invoked directly live */
    u32 distinct_fns;          /* popcount(fn_mask) + popcount(fn_mask_hi) */
    u32 pad;
    u64 bsp3d_calls;           /* Live verified NativeBRepBsp3D x86-64 calls */
    u64 step_export_v2_calls;  /* Live verified NativeBRepStepExport v2 x86-64 calls */
    u64 step_verify_x64_calls; /* Live verified NativeBRepStepVerify x86-64 calls */
    u64 xform_prod_calls;      /* Live verified NativeBRepXformProd x86-64 calls */
    u64 mink_prod_calls;       /* Live verified NativeBRepMinkowskiProd x86-64 calls */
    u64 pbt_calls;             /* Live verified NativeBRepPolyBoolTotal x86-64 calls */
    u64 profile_prod_calls;    /* Live verified NativeBRepProfileProd x86-64 calls */
    u64 analytic_total_calls;  /* Live verified NativeBRepAnalyticTotal x86-64 calls */
    u64 qcsg_prod_calls;       /* Live verified NativeBRepQuadricCsgProd x86-64 calls */
    u64 fn_mask_hi;            /* bitmask for verified x86-64 symbol IDs 64..127 */
} BrepX64CallStats;
_Static_assert(sizeof(BrepX64CallStats) == 160, "BrepX64CallStats must be 160 bytes");
_Static_assert(offsetof(BrepX64CallStats, pbt_calls) == 120, "BrepX64CallStats.pbt_calls");
_Static_assert(offsetof(BrepX64CallStats, profile_prod_calls) == 128,
               "BrepX64CallStats.profile_prod_calls must be at offset 128");
_Static_assert(offsetof(BrepX64CallStats, analytic_total_calls) == 136,
               "BrepX64CallStats.analytic_total_calls must be at offset 136");
_Static_assert(offsetof(BrepX64CallStats, qcsg_prod_calls) == 144,
               "BrepX64CallStats.qcsg_prod_calls must be at offset 144");
_Static_assert(offsetof(BrepX64CallStats, fn_mask_hi) == 152,
               "BrepX64CallStats.fn_mask_hi must be at offset 152");

#ifdef BREP_LINK_VERIFIED_X64
/* All 43 kernel-verified SysV x86-64 symbols from verified_brep_pure_gpr_full_x64.o */
extern u64  leanqbe_brep_f64_bits_to_key(u64 bits);
extern u64  leanqbe_brep_key_to_f64_bits(u64 key);
extern u64  leanqbe_brep_ivbox3_overlaps(const BrepIvBox3 *a, const BrepIvBox3 *b);
extern void leanqbe_brep_ivbox3_union(BrepIvBox3 *dst, const BrepIvBox3 *a, const BrepIvBox3 *b);
extern u64  leanqbe_brep_dop14_overlaps(const BrepDop14 *a, const BrepDop14 *b);
extern void leanqbe_brep_fb64_set_indet(BrepFb64 *dst);
extern void leanqbe_brep_fb64_pack(BrepFb64 *dst, u64 neg, u64 am, u64 rad, i64 exp);
extern void leanqbe_brep_fb64_from_i64(BrepFb64 *dst, i64 v);
extern void leanqbe_brep_fb64_from_f64_bits(BrepFb64 *dst, u64 bits);
extern void leanqbe_brep_fb64_neg(BrepFb64 *dst, const BrepFb64 *a);
extern i64  leanqbe_brep_fb64_sgn(const BrepFb64 *a);
extern void leanqbe_brep_fb64_add(BrepFb64 *dst, const BrepFb64 *a, const BrepFb64 *b);
extern void leanqbe_brep_fb64_sub(BrepFb64 *dst, const BrepFb64 *a, const BrepFb64 *b);
extern void leanqbe_brep_fb64_mul(BrepFb64 *dst, const BrepFb64 *a, const BrepFb64 *b);
extern void leanqbe_brep_fb64_sqr(BrepFb64 *dst, const BrepFb64 *a);
extern void leanqbe_brep_fb64_from_key_interval(BrepFb64 *dst, u64 lo_k, u64 hi_k, BrepFb64 *scr);
extern u64  leanqbe_brep_fb64_implicit_disjoint(const BrepIvSurfProxy *surf, const BrepIvBox3 *box, BrepFb64 *scr);
extern i64  leanqbe_brep_orient2d_i128(i64 ax, i64 ay, i64 bx, i64 by, i64 cx, i64 cy);

extern u64  leanqbe_brep_check_sheet_topo(const BrepX64HalfEdge *he, u64 n_he,
                                          u64 n_tv, u64 n_te, u64 n_faces, u64 n_rings);
extern u64  leanqbe_brep_check_disjoint_item(const BrepX64BvhPairView *view, const BrepX64DisjointItem *it,
                                             u64 n_surfs_a, u64 n_surfs_b, BrepFb64 *scr);
extern u64  leanqbe_brep_check_disjoint_items_all(const BrepX64BvhPairView *view, const BrepX64DisjointWit *wit,
                                                  u64 n_surfs_a, u64 n_surfs_b, BrepFb64 *scr);

extern u64  leanqbe_brep_check_regop_bit(u64 op, u64 in_a, u64 in_b, u64 in_c);
extern u64  leanqbe_brep_check_bvh_cover_tree(const BrepX64BvhPairView *view,
                                              const BrepX64DisjointItem *items, u64 n_items,
                                              const BrepX64BvhCoverStep *steps, u64 n_steps);
extern u64  leanqbe_brep_check_disjoint_sheet_map(u64 op, const BrepX64SheetMapEntry *map, u64 n_map,
                                                  u64 n_sheets_a, u64 n_sheets_b, u64 n_sheets_c);
extern u64  leanqbe_brep_check_ray_samples_all(u64 op, const BrepX64RaySample *samples, u64 n_samples);
extern u64  leanqbe_brep_check_uv_face_cover(u64 op, const BrepX64FaceMapEntry *fmap,
                                             u64 n_fmap, u64 n_faces_c);

extern u64  leanqbe_brep_point_in_poly_uv_i128(i64 px, i64 py, const i64 *vx, const i64 *vy, u64 n_verts);
extern u64  leanqbe_brep_f64_ulp_within_2(u64 a_bits, u64 b_bits);

extern u64  leanqbe_brep_toponame_cmp(const BrepX64TopoName *a, const BrepX64TopoName *b);
extern u64  leanqbe_brep_toponame_map_check_sorted(const BrepX64TopoName *entries, u64 n);
extern u64  leanqbe_brep_toponame_bsearch(const BrepX64TopoName *entries, u64 n, const BrepX64TopoName *key);
extern u64  leanqbe_brep_toponame_check_lineage(const BrepX64TopoLineageView *view,
                                                const BrepX64FaceMapEntry *fmap, u64 n_fmap, u64 feat_id);

extern u64  leanqbe_brep_key_widen_sat(u64 k, u64 d, u64 is_upper);
extern void leanqbe_brep_ivbox3_widen_ulp(BrepIvBox3 *dst, const BrepIvBox3 *src, u64 delta_ulp);
extern u64  leanqbe_brep_i64_mul_eq_i128(i64 a, i64 b, i64 c, i64 d);
extern u64  leanqbe_brep_uv_dcel_check_twins(const BrepX64UvHalfEdge *hes, u64 n_he, u64 n_verts, u64 n_loops);
extern u64  leanqbe_brep_uv_can_merge_collinear(const BrepX64UvHalfEdge *hes, u64 n_he,
                                                const BrepX64UvVert2 *verts, u64 n_verts, u64 e1);
extern u64  leanqbe_brep_uv_cw_hole_probe_edge(const BrepX64UvHalfEdge *hes, const u64 *slab_keys,
                                               u64 n_he, u64 target_loop, u64 min_vert);
extern u64  leanqbe_brep_uv_check_face_nesting(const BrepX64UvLoopDesc *loops, u64 n_loops,
                                               u64 face_id, u64 face_he_cnt);
extern u64  leanqbe_brep_coplanar_faces_mergeable(const BrepX64CoplanarFaceDesc *f1,
                                                  const BrepX64CoplanarFaceDesc *f2,
                                                  const BrepX64UvHalfEdge *hes, u64 n_he, u64 e1);

extern u64  leanqbe_brep_check_export_loops(const BrepX64ExportLoop *loops, u64 n_loops);
extern u64  leanqbe_brep_check_mesh_watertight(const BrepX64TriIdx *tris, const u32 *twins,
                                               u64 n_tris, u64 n_verts);
extern u64  leanqbe_brep_check_uv_tris_jacobian(const BrepX64UvTri *uv_tris, u64 n_tris, i64 want_sign);
#endif

typedef struct {
    u32        origin_shell;     /* 0 = A, 1 = B */
    u32        origin_face;
    u32        sub_idx;
    bool       kept;
    i32        out_orient;       /* +1 or -1 if kept */
    u32        out_face_id;      /* final post-merge index in shC if kept */
    u32        pre_out_face_id;  /* sequential pre-merge index 0..n_pre_merge_faces-1 if kept */
    BrepBigRat wit_u, wit_v;
    BrepVec3Nf wit_pt3;
    bool       is_coincident;
    i32        coinc_dot;        /* +1 same normal, -1 opposite */
    i32        in_other;         /* 0 outside, 1 inside */
    /* Copy of sub-face loops for Cond 1 boundary-conservation check */
    u32        n_loops;
    BrepUvLoop *loops;
} BrepSubFaceWit;

typedef struct {
    BrepWitKind          kind;
    u64                  op_flags;

    /* For WIT_DISJOINT_BVH_CERT */
    BrepPruneKind        global_prune; /* PRUNE_AABB, PRUNE_DOP14, or 0 for L2 BVH */
    u32                  n_disjoint_items, cap_disjoint_items;
    BrepDisjointItem    *disjoint_items;
    u32                  n_x64_disj_items, cap_x64_disj_items;
    BrepX64DisjointItem *x64_disj_items;
    u32                  n_x64_cover_steps, cap_x64_cover_steps;
    BrepX64BvhCoverStep *x64_cover_steps;
    u32                  n_sheet_a_in_b;
    i32                 *sheet_a_in_b;
    u32                  n_sheet_b_in_a;
    i32                 *sheet_b_in_a;

    /* For WIT_FULL_DUAL_PARTITION */
    u32                  n_subfaces, cap_subfaces;
    BrepSubFaceWit      *subfaces;
    u32                  n_pre_merge_faces;
    u32                  n_merged_coplanar_faces;
} BrepBoolWitness;

typedef struct {
    u64 dcel2d_uv_checks;        /* Per-face DCEL2D UV arrangement checks executed */
    u64 dcel2d_uv_x64_calls;     /* Live verified x86-64 leanqbe_brep_dcel2d_check_all calls */
    u64 bvh_enclosure_checks;    /* Per-face BVH AABB enclosure checks executed */
    u64 bvh_fb64_x64_calls;      /* Live verified x86-64 leanqbe_brep_fb64_* calls in BVH checks */
    u64 bvh_bezier_checks;       /* Bezier control-net box checks executed (x64 or C11 parity) */
    u64 bvh_bezier_x64_calls;    /* Live verified x86-64 leanqbe_brep_bezier_check_ctrl_net_box calls */
    u64 face_side_witness_checks;/* Per-face +-eps*n interior witness checks executed */
    u64 face_side_ray_samples;   /* Certified +-eps*n off-boundary ray samples verified */
    u64 face_side_bsp3d_queries; /* Verified NativeBRepBsp3D point_in_tree probes in ray checks */
    u64 bsp3d_fastpath_hits;     /* Pure-planar CSG Booleans routed through NativeBRepBsp3D */
    u64 bsp3d_x64_calls;         /* Live verified x86-64 leanqbe_brep_bsp3d_* calls */
} BrepLiveBridgeStats;

#ifndef LEANQBE_BREP_DCEL2D_CERT_TYPES_H
#define LEANQBE_BREP_DCEL2D_CERT_TYPES_H
#define BREP_DCEL2D_HE_ACTIVE      1u
#define BREP_DCEL2D_HE_CONIC       2u
#define BREP_DCEL2D_HE_OUTER_CYCLE 4u
#define BREP_DCEL2D_HE_MERGED_SEAM 8u
#define BREP_DCEL2D_CYC_HAS_CONIC  1u
#define BREP_DCEL2D_CYC_UNBOUNDED  2u

typedef struct {
    u32 v_from;
    u32 v_to;
    u32 twin;
    u32 next;
    u32 prev;
    u32 face_id;
    u32 curve_id;
    u32 flags;
} BrepDcel2DHe;
_Static_assert(sizeof(BrepDcel2DHe) == 32, "BrepDcel2DHe must be 32 bytes");
_Static_assert(offsetof(BrepDcel2DHe, twin) == 8, "BrepDcel2DHe.twin");
_Static_assert(offsetof(BrepDcel2DHe, face_id) == 20, "BrepDcel2DHe.face_id");
_Static_assert(offsetof(BrepDcel2DHe, flags) == 28, "BrepDcel2DHe.flags");

typedef struct {
    u32 face_id;
    u32 rep_he;
    u32 cycle_len;
    u32 orient;
    u32 enclosed_face;
    u32 flags;
    u32 he_offset;
    u32 comp_id;
} BrepDcel2DCycle;
_Static_assert(sizeof(BrepDcel2DCycle) == 32, "BrepDcel2DCycle must be 32 bytes");
_Static_assert(offsetof(BrepDcel2DCycle, orient) == 12, "BrepDcel2DCycle.orient");
_Static_assert(offsetof(BrepDcel2DCycle, enclosed_face) == 16, "BrepDcel2DCycle.enclosed_face");
_Static_assert(offsetof(BrepDcel2DCycle, comp_id) == 28, "BrepDcel2DCycle.comp_id");

typedef struct {
    u64 vert_id;
    u64 he_id;
    u64 star_first;
    u64 star_deg;
    i64 tx;
    i64 ty;
    i64 kappa;
    u64 pad;
} BrepDcel2DStarEntry;
_Static_assert(sizeof(BrepDcel2DStarEntry) == 64, "BrepDcel2DStarEntry must be 64 bytes");
_Static_assert(offsetof(BrepDcel2DStarEntry, tx) == 32, "BrepDcel2DStarEntry.tx");
_Static_assert(offsetof(BrepDcel2DStarEntry, kappa) == 48, "BrepDcel2DStarEntry.kappa");

typedef struct {
    u64 n_verts;
    u64 n_he;
    u64 n_faces;
    u64 n_cycles;
    u64 n_components;
    u64 pad0;
    u64 pad1;
    u64 pad2;
} BrepDcel2DEuler;
_Static_assert(sizeof(BrepDcel2DEuler) == 64, "BrepDcel2DEuler must be 64 bytes");
_Static_assert(offsetof(BrepDcel2DEuler, n_components) == 32, "BrepDcel2DEuler.n_components");

typedef struct {
    u32 face_id;
    u32 in_a;
    u32 in_b;
    u32 kept;
    u32 merged_face_id;
    u32 is_unbounded;
    u32 surf_id;
    u32 orient_bit;
} BrepDcel2DMergeEntry;
_Static_assert(sizeof(BrepDcel2DMergeEntry) == 32, "BrepDcel2DMergeEntry must be 32 bytes");
_Static_assert(offsetof(BrepDcel2DMergeEntry, is_unbounded) == 20, "BrepDcel2DMergeEntry.is_unbounded");
#endif

typedef struct {
    u64  status;
    bool cond1_uv_partition_ok;
    bool cond2_cross_disjoint_ok;
    bool cond3_selection_bijection_ok;
    bool cond4_manifold_embedded_ok;
    bool cond5_infinity_orient_ok;
    bool used_zero_bignum_fast_path;
    bool verified_x64_active;
    u64  verified_x64_calls;
    BrepX64CallStats x64_stats;
    u64  bvh_pairs_pruned;
    u64  exact_ssi_pairs;
    BrepLiveBridgeStats live_bridge;
    char fail_reason[256];
} BrepCertReport;

/* ============================================================================
 * 7. Direct Exact Watertight Mesh Output (brep_export_mesh)
 * ============================================================================ */
typedef struct {
    double a[3], b[3], c[3];
    double n[3];
    u32    face_id;
} BrepTri;

typedef struct {
    u32      n_tris;
    u32      cap_tris;
    BrepTri *tris;
} BrepMeshOut;

/* ============================================================================
 * 8. Context & Public C11 ABI (<= 6 GPR args per entrypoint!)
 * ============================================================================ */
typedef struct {
    u64 max_iters;
    u64 max_ssi_deg;
    u64 max_field_deg;
    /* Telemetry counters */
    u64 stat_bvh_pruned;
    u64 stat_ssi_pairs;
    u64 stat_zero_bignum_hits;
    u64 stat_ray_casts;
    u64 stat_verified_x64_calls;
    u64 stat_coplanar_faces_merged;
    BrepX64CallStats x64_stats;
} BrepCtx;

/* Live Verified x86-64 Call Telemetry & Safe Fallback Wrappers */
void brep_x64_stats_record(BrepCtx *ctx, u32 fn_id, u32 mod_id);
void brep_x64_stats_merge(BrepX64CallStats *dst, const BrepX64CallStats *src);
u32  brep_x64_stats_distinct(const BrepX64CallStats *st);
u64  brep_x64_stats_total(const BrepX64CallStats *st);
void brep_x64_stats_snprint(const BrepX64CallStats *st, char *buf, size_t sz);

u64  brep_x64_f64_ulp_within_2(BrepCtx *ctx, u64 a_bits, u64 b_bits);
u64  brep_x64_check_export_loops(BrepCtx *ctx, const BrepX64ExportLoop *loops, u64 n_loops);
u64  brep_x64_check_mesh_watertight(BrepCtx *ctx, const BrepX64TriIdx *tris, const u32 *twins,
                                    u64 n_tris, u64 n_verts);
u64  brep_x64_verify_mesh_out_watertight(BrepCtx *ctx, const BrepMeshOut *mesh);
u64  brep_x64_toponame_cmp(BrepCtx *ctx, const BrepX64TopoName *a, const BrepX64TopoName *b);
u64  brep_x64_toponame_map_check_sorted(BrepCtx *ctx, const BrepX64TopoName *entries, u64 n);
u64  brep_x64_toponame_bsearch(BrepCtx *ctx, const BrepX64TopoName *entries, u64 n,
                               const BrepX64TopoName *key);
u64  brep_x64_toponame_check_lineage(BrepCtx *ctx, const BrepX64TopoLineageView *view,
                                     const BrepX64FaceMapEntry *fmap, u64 n_fmap, u64 feat_id);

/* Live Silicon uv_loops_ok (NativeBRepDcel2D) & hBvhModels (NativeBRepBezierCert + Exact Bounds) */
void brep_live_bridge_stats(BrepLiveBridgeStats *out);
void brep_live_bridge_stats_reset(void);
u64  brep_live_dcel2d_check_all(const BrepDcel2DEuler *eu,
                                const BrepDcel2DHe *hes,
                                const BrepDcel2DCycle *cycles,
                                const BrepDcel2DStarEntry *stars,
                                const BrepDcel2DMergeEntry *faces,
                                u64 op);
u64  brep_live_verify_shell_uv_and_bvh(BrepCtx *ctx, const BrepShell *sh,
                                       char *reason, size_t rsz);
u64  brep_live_verify_bezier_patch_bvh(const BrepNumField *nf,
                                       const BrepVec3Nf *ctrl_pts,
                                       const BrepBigRat *weights,
                                       u32 n_pts,
                                       const BrepIvBox3 *bvh_box,
                                       char *reason, size_t rsz);

/* Lifecycle */
u64  brep_ctx_init(BrepCtx *ctx, u64 flags);
void brep_ctx_reset_stats(BrepCtx *ctx);
void brep_shell_init(BrepShell *sh, BrepNfKind nf_kind);
void brep_shell_init_field(BrepShell *sh, const BrepNumField *nf);
void brep_shell_free(BrepShell *sh);
void brep_witness_init(BrepBoolWitness *wit);
void brep_witness_free(BrepBoolWitness *wit);
void brep_mesh_init(BrepMeshOut *m);
void brep_mesh_free(BrepMeshOut *m);

/* Exact Primitive Constructors (Pure-Q Stereographic & Exact Q(theta) Transforms!) */
u64  brep_make_box_rat(BrepShell *sh,
                       BrepBigRat x0, BrepBigRat y0, BrepBigRat z0,
                       BrepBigRat x1, BrepBigRat y1, BrepBigRat z1);
u64  brep_make_box_i64(BrepShell *sh, i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1);
u64  brep_make_box_f64_exact(BrepShell *sh, double x0, double y0, double z0,
                             double x1, double y1, double z1);
u64  brep_make_box_nf(BrepShell *sh, const BrepNumField *nf,
                      const BrepNfElem *x0, const BrepNfElem *y0, const BrepNfElem *z0,
                      const BrepNfElem *x1, const BrepNfElem *y1, const BrepNfElem *z1);

/* Exact Extruded Simple CCW Polygon Prism along Z (handles wedges T32 & non-convex L-blocks T39a!) */
u64  brep_make_extruded_poly_z_rat(BrepShell *sh, const BrepBigRat *xs, const BrepBigRat *ys,
                                   u32 n_verts, BrepBigRat z0, BrepBigRat z1);
u64  brep_make_extruded_poly_z_i64(BrepShell *sh, const i64 *xs, const i64 *ys,
                                   u32 n_verts, i64 z0, i64 z1);
u64  brep_make_extruded_poly_z_nf(BrepShell *sh, const BrepNumField *nf,
                                  const BrepNfElem *xs, const BrepNfElem *ys, u32 n_verts,
                                  const BrepNfElem *z0, const BrepNfElem *z1);

/* Exact General 3D Planar Extrusion (arbitrary Q^3 frame + outer/hole polygons & full circles!) */
typedef enum {
    BREP_EXTRUDE_LOOP_POLY   = 1,
    BREP_EXTRUDE_LOOP_CIRCLE = 2
} BrepExtrudeLoopKind;

typedef struct {
    BrepExtrudeLoopKind kind;
    bool                is_hole;          /* false: outer CCW; true: inner CW */
    u32                 n_verts;          /* for BREP_EXTRUDE_LOOP_POLY */
    const BrepBigRat   *u;                /* length n_verts */
    const BrepBigRat   *v;                /* length n_verts */
    const u64          *edge_face_entity; /* optional (NULL or length n_verts) */
    BrepBigRat          cu, cv, radius;   /* for BREP_EXTRUDE_LOOP_CIRCLE */
    u64                 circle_face_entity;
} BrepExtrudeLoop2D;

u64  brep_make_extrude_general_rat(BrepShell *sh,
                                   const BrepBigRat origin[3],
                                   const BrepBigRat u_vec[3],
                                   const BrepBigRat v_vec[3],
                                   const BrepBigRat normal[3],
                                   const BrepBigRat tbot[3],
                                   const BrepBigRat ttop[3],
                                   const BrepExtrudeLoop2D *loops,
                                   u32 n_loops,
                                   u64 bot_face_entity,
                                   u64 top_face_entity,
                                   u32 user_color,
                                   u32 user_tag);

/* Runtime capability probe: returns 1 iff linked x64 disjoint_sheet_map (or C11 fallback) supports R3-NEW-P1-1 any_outside==0 */
u64  brep_x64_disjoint_sheet_map_supports_r3_p1_1(void);

/* Exact Cylinder along Z with optional exact phase rotation (cos, sin) in Q(theta)! */
u64  brep_make_cyl_z_nf(BrepShell *sh, BrepNfKind nf_kind,
                        BrepNfElem cx, BrepNfElem cy,
                        BrepNfElem z0, BrepNfElem z1, BrepNfElem r,
                        BrepNfElem cos_phase, BrepNfElem sin_phase);
u64  brep_make_cyl_z_nf_elem(BrepShell *sh, const BrepNumField *nf,
                             const BrepNfElem *cx, const BrepNfElem *cy,
                             const BrepNfElem *z0, const BrepNfElem *z1,
                             const BrepNfElem *r);

/* Exact Sphere (8 pure-Q stereographic octants) */
u64  brep_make_sphere_nf(BrepShell *sh, BrepNfKind nf_kind,
                         BrepNfElem cx, BrepNfElem cy, BrepNfElem cz, BrepNfElem r);

/* Exact Torus (16 pure-Q stereographic patches) */
u64  brep_make_torus_nf(BrepShell *sh, BrepNfKind nf_kind,
                        BrepNfElem R, BrepNfElem r);

/* Exact Right Circular Cone along Z with exact apex pole (4 pure-Q stereographic patches + base disk) */
u64  brep_make_cone_z_nf(BrepShell *sh, BrepNfKind nf_kind,
                         BrepNfElem cx, BrepNfElem cy,
                         BrepNfElem z_base, BrepNfElem z_apex, BrepNfElem r_base);
u64  brep_make_cone_z_nf_elem(BrepShell *sh, const BrepNumField *nf,
                              const BrepNfElem *cx, const BrepNfElem *cy,
                              const BrepNfElem *z0, const BrepNfElem *z1,
                              const BrepNfElem *r0, const BrepNfElem *r1);

/* Exact One-Sheeted Hyperboloid along Z (skew-line revolution, non-orthogonal UV, pure-Q stereographic!) */
u64  brep_make_hyperboloid_z_nf(BrepShell *sh, BrepNfKind nf_kind,
                                BrepNfElem cx, BrepNfElem cy,
                                BrepNfElem z0, BrepNfElem z1,
                                BrepNfElem r0, BrepNfElem slope,
                                BrepNfElem r_bot, BrepNfElem r_top);

/* Exact GeomVert-ID-Keyed STEP AP214 Ed.3 / AP242 Exporter & Disk Round-Trip Verifier (T31 + P6-3) */
typedef struct {
    bool ok;
    u32  n_cartesian_points;
    u32  n_vertex_points;
    u32  n_edge_curves;
    u32  n_oriented_edges;
    u32  n_edge_loops;
    u32  n_advanced_faces;
    u32  n_closed_shells;
    u32  n_degenerate_edges;
    u32  n_naked_edges;
    u32  n_broken_loops;
    u32  n_collapsed_verts;
    char fail_reason[256];
    u64  x64_err_code;   /* NativeBRepStepVerify err_code (0 on BREP_OK) */
    u32  x64_verified;   /* 1 iff live verified x86-64 NativeBRepStepVerify returned BREP_OK */
    u32  used_export_v2; /* reserved; caller-populated by bridge wrappers (0 from brep_verify_step_*) */
} BrepStepVerifyReport;
_Static_assert(offsetof(BrepStepVerifyReport, x64_err_code) == 304, "BrepStepVerifyReport.x64_err_code");
_Static_assert(sizeof(BrepStepVerifyReport) == 320, "BrepStepVerifyReport must be 320 bytes");

bool brep_fmt_step_real(char *buf, size_t n, double v);
bool brep_step_make_temp_path(const char *path, char *out, size_t out_sz);
bool brep_step_v2_export_x64_available(void);
bool brep_step_v2_verify_x64_available(void);
void brep_step_v2_global_stats(u64 *export_v2_calls, u64 *verify_x64_calls);
void brep_step_v2_global_stats_reset(void);

u64  brep_export_step_verified_v2(BrepCtx *ctx, const BrepShell *sh,
                                  const char *path, const char *product_name, u64 flags);
u64  brep_export_step(const BrepShell *sh, const char *path);
u64  brep_export_step_ap214(const BrepShell *sh, const char *path, const char *product_name);
u64  brep_export_step_ap242(const BrepShell *sh, const char *path, const char *product_name);
u64  brep_verify_step_bytes_x64(BrepCtx *ctx, const u8 *buf, size_t len,
                                u64 strict_flags, BrepStepVerifyReport *rep);
u64  brep_verify_step_file_x64(BrepCtx *ctx, const char *path,
                               u64 strict_flags, BrepStepVerifyReport *rep);
u64  brep_verify_step_watertight(const char *path, const BrepShell *ref_sh, BrepStepVerifyReport *rep);

/* Exact Rigid Transformation (3x3 orthogonal matrix + translation over Q(theta)) */
u64  brep_shell_transform_nf(BrepShell *out, const BrepShell *in, BrepNfKind dst_nf,
                             const BrepNfElem rot[3][3], const BrepVec3Nf *trans);
u64  brep_shell_transform_field(BrepShell *out, const BrepShell *in, const BrepNumField *dst_nf,
                                const BrepNfElem rot[3][3], const BrepVec3Nf *trans);

/* Exact Query Geometry Helpers over BrepNumField */
typedef struct {
    u32 face_id;
    u32 surf_id;
    BrepVec3Nf orig, ax_u, ax_v, normal;
    BrepNfElem plane_d;
    double z_approx;
    bool valid;
} BrepQueryFaceResult;

typedef struct {
    BrepVec3Nf p0, p1, dir;
    bool valid;
    bool unique;
} BrepQueryLineResult;

void brep_query_face_result_init(BrepQueryFaceResult *r, u32 deg);
void brep_query_face_result_clear(BrepQueryFaceResult *r);
void brep_query_line_result_init(BrepQueryLineResult *r, u32 deg);
void brep_query_line_result_clear(BrepQueryLineResult *r);

u64  brep_query_extreme_planar_face(const BrepShell *sh, i64 dx, i64 dy, i64 dz,
                                    bool require_unique, BrepQueryFaceResult *out);
u64  brep_query_touch_line(BrepCtx *ctx, const BrepShell *sh_a, const BrepShell *sh_b,
                           BrepQueryLineResult *out);
u64  brep_query_touch_face(BrepCtx *ctx, const BrepShell *sh_a, const BrepShell *sh_b,
                           BrepQueryFaceResult *out, BrepShell *contact_patch_out);

/* Exact Assembly (disjoint union of two shells into one multi-sheet shell) */
u64  brep_shell_assemble(BrepShell *out, const BrepShell *a, const BrepShell *b);

/* Rebuild Tier 0 BVH + 14-DOP + Two-Layer Sheet Topology */
u64  brep_shell_finalize(BrepShell *sh);

/* Exact Core Predicates & Operations */
i32  brep_point_in_solid(BrepCtx *ctx, const BrepShell *sh, const BrepVec3Nf *pt);
u64  brep_boolean_exec(BrepCtx *ctx, BrepShell *out_shell, BrepBoolWitness *wit_out,
                       const BrepShell *shA, const BrepShell *shB, u64 op_flags);
bool brep_pbt_x64_available(void);
bool brep_boolean_exec_poly_bool_total(BrepCtx *ctx, BrepShell *out_shell,
                                       BrepBoolWitness *wit_out,
                                       const BrepShell *shA, const BrepShell *shB,
                                       u64 op_flags);
bool brep_atotal_x64_available(void);
u64  brep_atotal_jet_valid_live(BrepCtx *ctx, const BrepAtotalJetSector *s);
u64  brep_atotal_jet_lt_live(BrepCtx *ctx, const BrepAtotalJetSector *a,
                             const BrepAtotalJetSector *b);
u64  brep_atotal_swap_sectors_live(BrepCtx *ctx, BrepAtotalJetSector *a, BrepAtotalJetSector *b);
u64  brep_atotal_sort_jet_sectors_live(BrepCtx *ctx, BrepAtotalJetSector *sectors, u64 n);
u64  brep_atotal_check_one_stack_live(BrepCtx *ctx, const BrepAtotalCadCell3 *cells3,
                                      u64 sf, u64 sl, u64 base_id, u64 n_cells);
u64  brep_atotal_check_cad3d_wf_live(BrepCtx *ctx, const BrepAtotalBaseCell2D *base_cells,
                                     u64 n_base, const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                     const BrepAtotalCadAdj *adjs, u64 n_adjs);
u64  brep_atotal_classify_open_cells_3d_live(BrepCtx *ctx, const BrepAtotalBaseCell2D *base_cells,
                                             u64 n_base, BrepAtotalCadCell3 *cells3, u64 n_cells,
                                             u64 op);
u64  brep_atotal_propagate_closure_3d_live(BrepCtx *ctx, BrepAtotalCadCell3 *cells3, u64 n_cells,
                                           const BrepAtotalCadAdj *adjs, u64 n_adjs);
u64  brep_atotal_regularize_bool_3d_live(BrepCtx *ctx, BrepAtotalPipelineCtx *ctx_at);
u64  brep_atotal_extract_reg_boundary_live(BrepCtx *ctx, const BrepAtotalCadCell3 *cells3,
                                           u64 n_cells, const BrepAtotalSheet *sheets, u64 n_sheets,
                                           BrepAtotalBndBuf *out);
u64  brep_atotal_sort_all_branches_live(BrepCtx *ctx, const BrepAtotalBranch *branches,
                                        u64 n_branches, BrepAtotalJetSector *sectors, u64 n_sectors,
                                        u64 n_verts);
u64  brep_atotal_decompose_branch_pinch_live(BrepCtx *ctx, const BrepAtotalCadCell3 *cells3,
                                             u64 n_cells, const BrepAtotalJetSector *sectors,
                                             u64 sf, u64 sd, BrepAtotalTwinBuf *out);
u64  brep_atotal_decompose_cellular_pinches_live(BrepCtx *ctx, BrepAtotalPipelineCtx *ctx_at);
u64  brep_atotal_check_one_vertex_star_live(BrepCtx *ctx, const BrepAtotalPipelineCtx *ctx_at,
                                            u64 v_idx);
u64  brep_atotal_check_triple_vertex_star_live(BrepCtx *ctx, const BrepAtotalPipelineCtx *ctx_at);
u64  brep_atotal_run_boolean_pipeline_live(BrepCtx *ctx, BrepAtotalPipelineCtx *ctx_at);
bool brep_qcsg_x64_available(void);
u64  brep_qcsg_prod_live_calls(void);
u64  brep_qcsg_prod_live_pruned_pairs(void);
void brep_qcsg_prod_reset_x64_stats(void);
u64  brep_qcsg_live_check_surf(BrepCtx *ctx, const BrepQcsgSurf *s);
i64  brep_qcsg_live_eval_surf_sign(BrepCtx *ctx, const BrepQcsgSurf *s, i64 x, i64 y, i64 z);
u64  brep_qcsg_live_eval_surf_grad(BrepCtx *ctx, const BrepQcsgSurf *s,
                                   i64 x, i64 y, i64 z, BrepQcsgGradOut *out);
i64  brep_qcsg_live_point_in_analytic_solid(BrepCtx *ctx, const BrepQcsgSurf *surfs,
                                            u64 n_surfs, i64 x, i64 y, i64 z);
u64  brep_qcsg_live_classify_plane_quadric(BrepCtx *ctx, const BrepQcsgSurf *pl,
                                           const BrepQcsgSurf *q, BrepQcsgSsiResult *out);
u64  brep_qcsg_live_classify_ssi_pair(BrepCtx *ctx, const BrepQcsgSurf *sa,
                                      const BrepQcsgSurf *sb, BrepQcsgSsiResult *out);
i64  brep_qcsg_live_sector_jet_cmp(BrepCtx *ctx, const BrepQcsgSector *a,
                                   const BrepQcsgSector *b);
u64  brep_qcsg_live_sort_branch_sectors(BrepCtx *ctx, BrepQcsgSector *sectors,
                                        u64 sec_first, u64 sec_deg, u64 branch_id);
u64  brep_qcsg_live_produce_bool_3cells(BrepCtx *ctx, BrepQcsgCell *cells,
                                        u64 n_cells, u64 op);
u64  brep_qcsg_live_extract_bool_faces(BrepCtx *ctx, const BrepQcsgCell *cells, u64 n_cells,
                                       BrepQcsgFacePatch *patches, u64 n_faces, u64 n_surfs,
                                       BrepQcsgFaceOutBuf *out);
u64  brep_qcsg_live_decompose_cellular_shells(BrepCtx *ctx, const BrepQcsgSector *sectors,
                                              u64 sec_first, u64 sec_deg,
                                              const BrepQcsgCell *cells,
                                              const BrepQcsgFacePatch *patches,
                                              BrepQcsgTwinBuf *out);
u64  brep_qcsg_live_verify_branch_ring(BrepCtx *ctx, const BrepQcsgBranch *br,
                                       const BrepQcsgSector *sectors, u64 n_sectors,
                                       const BrepQcsgFacePatch *patches, u64 n_faces,
                                       u64 n_cells);
u64  brep_qcsg_live_verify_produced_graph(BrepCtx *ctx, const BrepQcsgGraph *g);
u64  brep_cert_check(BrepCtx *ctx, BrepCertReport *report, const BrepBoolWitness *wit,
                     const BrepShell *shC, const BrepShell *shA, const BrepShell *shB);
u64  brep_export_mesh(BrepCtx *ctx, BrepMeshOut *mesh_out, const BrepShell *sh,
                      u32 curve_segs_per_quad, u64 flags);

/* Tier -1 Exact Fixed-Width Determinant (certifies exact coplanarity == 0!) */
i32  brep_orient3d_i64(i64 ax, i64 ay, i64 az,
                       i64 bx, i64 by, i64 bz,
                       i64 cx, i64 cy, i64 cz,
                       i64 dx, i64 dy, i64 dz);

/* Exact Shell Signed Volume (mesh Gauss-Green & exact-surface divergence quadrature!) */
double brep_mesh_signed_volume(const BrepMeshOut *m);
double brep_shell_exact_volume(const BrepShell *sh);

/* Exact Arithmetic Helpers (also exposed for bridge & unit tests) */
void       brep_bi_init(BrepBigInt *a);
void       brep_bi_clear(BrepBigInt *a);
void       brep_bi_set_i64(BrepBigInt *a, i64 v);
void       brep_bi_set_u64(BrepBigInt *a, u64 v);
bool       brep_bi_set_dec_str(BrepBigInt *a, const char *s);
void       brep_bi_copy(BrepBigInt *dst, const BrepBigInt *src);
i32        brep_bi_cmp(const BrepBigInt *a, const BrepBigInt *b);

void       br_init(BrepBigRat *r);
void       br_clear(BrepBigRat *r);
void       br_set_i64(BrepBigRat *r, i64 num, i64 den);
void       br_set_double_exact(BrepBigRat *r, double d);
void       br_snap_from_double(BrepBigRat *r, double d, i64 max_den, double tol);
void       br_copy(BrepBigRat *dst, const BrepBigRat *src);
double     br_to_double(const BrepBigRat *r);
i32        br_cmp(const BrepBigRat *a, const BrepBigRat *b);
bool       br_is_zero(const BrepBigRat *a);
void       br_add(BrepBigRat *out, const BrepBigRat *a, const BrepBigRat *b);
void       br_sub(BrepBigRat *out, const BrepBigRat *a, const BrepBigRat *b);
void       br_mul(BrepBigRat *out, const BrepBigRat *a, const BrepBigRat *b);
void       br_div(BrepBigRat *out, const BrepBigRat *a, const BrepBigRat *b);

u64        brep_squarefree_part(u64 n, u64 *sq_root_out);

void       nf_init_field(BrepNumField *nf, BrepNfKind kind);
void       nf_init_quad_d(BrepNumField *nf, u64 d);
void       nf_init_biquad(BrepNumField *nf, u64 d1, u64 d2);
void       nf_init_primitive(BrepNumField *nf, u32 deg, const BrepBigInt *minpoly_coeffs,
                             const BrepBigRat *theta_lo, const BrepBigRat *theta_hi);
void       nf_copy_field(BrepNumField *dst, const BrepNumField *src);
void       nf_clear_field(BrepNumField *nf);
void       nf_clear(BrepNumField *nf);
int        nf_d5_reduce_factor(BrepNumField *nf, const BrepBigRat *factor, u32 fdeg);
bool       nf_fields_equal(const BrepNumField *a, const BrepNumField *b);
bool       nf_join_fields(BrepNumField *dst, const BrepNumField *a, const BrepNumField *b);
BrepNfKind nf_join_kind(BrepNfKind a, BrepNfKind b);

void       nfe_init(BrepNfElem *e, u32 deg);
void       nfe_clear(BrepNfElem *e);
void       nfe_copy(BrepNfElem *dst, const BrepNfElem *src);
void       nfe_set_i64(BrepNfElem *e, u32 deg, i64 num, i64 den);
void       nfe_set_rat(BrepNfElem *e, u32 deg, const BrepBigRat *r);
void       nfe_set_sqrt2(BrepNfElem *e, BrepNfKind kind);
void       nfe_set_sqrt3(BrepNfElem *e, BrepNfKind kind);
void       nfe_set_sqrt_d(BrepNfElem *e, const BrepNumField *nf, u64 d);
void       nfe_embed(BrepNfElem *dst, BrepNfKind dst_kind, const BrepNfElem *src, BrepNfKind src_kind);
bool       nfe_embed_field(BrepNfElem *dst, const BrepNumField *dst_nf,
                           const BrepNfElem *src, const BrepNumField *src_nf);
bool       nfe_is_zero(const BrepNfElem *e);
i32        nfe_sgn(const BrepNumField *nf, const BrepNfElem *e);
i32        nfe_cmp(const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b);
double     nfe_to_double(const BrepNumField *nf, const BrepNfElem *e);
void       nfe_add(BrepNfElem *out, const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b);
void       nfe_sub(BrepNfElem *out, const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b);
void       nfe_neg(BrepNfElem *out, const BrepNfElem *a);
void       nfe_mul(BrepNfElem *out, const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b);
bool       nfe_inv(BrepNfElem *out, const BrepNumField *nf, const BrepNfElem *a);
bool       nfe_div(BrepNfElem *out, const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b);

/* Helper: exact angle (cos, sin) in canonical Q(theta) for k*pi/4, k*pi/6, or exact Cayley rational! */
void       brep_exact_angle_trig(BrepNfKind nf_kind, i32 deg_mul_15,
                                 BrepNfElem *cos_out, BrepNfElem *sin_out);
void       brep_cayley_angle_trig(BrepNfKind nf_kind, const BrepBigRat *t,
                                  BrepNfElem *cos_out, BrepNfElem *sin_out);

/* Negative-Test Corruption Helpers (for T22 adversarial brep_cert_check verification!) */
u64  brep_corrupt_drop_sheet(BrepShell *sh, u32 sheet_idx);
u64  brep_corrupt_drop_hole(BrepShell *sh, u32 face_idx);
u64  brep_corrupt_flip_face(BrepShell *sh, u32 face_idx);
u64  brep_corrupt_invert_shell(BrepShell *sh);
u64  brep_corrupt_inject_crossing_face(BrepShell *sh);
u64  brep_corrupt_drop_face(BrepShell *sh, u32 face_idx);

#ifdef __cplusplus
}
#endif

#endif /* BREP_EXACT_CORE_H */
