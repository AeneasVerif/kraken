/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Track A `NativeBRepStepImport`
 * — Dual-Arch Verified Pure-GPR ISO 10303-21 STEP Parser & Importer
 * (`35` verified functions, `7` exported symbols, `<= std3`, `0 sorry`, `0` relocations):
 *   1. `leanqbe_brep_stepimp_parse_fixed_s6`
 *   2. `leanqbe_brep_stepimp_index_entities`
 *   3. `leanqbe_brep_stepimp_parse_point3`
 *   4. `leanqbe_brep_stepimp_parse_ax2`
 *   5. `leanqbe_brep_stepimp_parse_surface`
 *   6. `leanqbe_brep_stepimp_parse_edge_curve`
 *   7. `leanqbe_brep_stepimp_extract_scene`
 */
#ifndef LEANQBE_BREP_STEP_IMPORT_PROTO_H
#define LEANQBE_BREP_STEP_IMPORT_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define BREP_STEPIMP_OK           1ULL
#define BREP_STEPIMP_ERR_CAPACITY 5ULL
#define BREP_STEPIMP_ERR_SYNTAX   6ULL
#define BREP_STEPIMP_ERR          0xFFFFFFFFFFFFFFFFULL
#define BREP_STEPIMP_MAX_LEN      0x04000000ULL
#define BREP_STEPIMP_MAX_ENTS     0x00100000ULL
#define BREP_STEPIMP_MAX_OUT      0x00100000ULL
#define BREP_STEPIMP_MAX_S6       999999999999999999ULL
#define BREP_STEPIMP_NONE_IDX     0xFFFFFFFFu

/* Entity kind tags stored in BrepStepImpEnt.kind (0 = unused). */
#define BREP_STEPIMP_K_NONE                   0u
#define BREP_STEPIMP_K_OTHER                  1u
#define BREP_STEPIMP_K_CARTESIAN_POINT        2u
#define BREP_STEPIMP_K_DIRECTION              3u
#define BREP_STEPIMP_K_VECTOR                 4u
#define BREP_STEPIMP_K_AXIS2_PLACEMENT_3D     5u
#define BREP_STEPIMP_K_VERTEX_POINT           6u
#define BREP_STEPIMP_K_LINE                   7u
#define BREP_STEPIMP_K_CIRCLE                 8u
#define BREP_STEPIMP_K_ELLIPSE                9u
#define BREP_STEPIMP_K_BSPLINE_CURVE         10u
#define BREP_STEPIMP_K_SURFACE_CURVE         11u
#define BREP_STEPIMP_K_EDGE_CURVE            12u
#define BREP_STEPIMP_K_ORIENTED_EDGE         13u
#define BREP_STEPIMP_K_EDGE_LOOP             14u
#define BREP_STEPIMP_K_FACE_OUTER_BOUND      15u
#define BREP_STEPIMP_K_FACE_BOUND            16u
#define BREP_STEPIMP_K_PLANE                 17u
#define BREP_STEPIMP_K_CYLINDRICAL_SURFACE   18u
#define BREP_STEPIMP_K_CONICAL_SURFACE       19u
#define BREP_STEPIMP_K_SPHERICAL_SURFACE     20u
#define BREP_STEPIMP_K_TOROIDAL_SURFACE      21u
#define BREP_STEPIMP_K_BSPLINE_SURFACE       22u
#define BREP_STEPIMP_K_SURFACE_OTHER         23u
#define BREP_STEPIMP_K_ADVANCED_FACE         24u
#define BREP_STEPIMP_K_CLOSED_SHELL          25u
#define BREP_STEPIMP_K_ORIENTED_CLOSED_SHELL 26u
#define BREP_STEPIMP_K_MANIFOLD_SOLID_BREP   27u
#define BREP_STEPIMP_K_BREP_WITH_VOIDS       28u
#define BREP_STEPIMP_K_ITEM_DEFINED_XFORM    29u
#define BREP_STEPIMP_K_NAUO                  30u
#define BREP_STEPIMP_K_REP_REL_XFORM         31u
#define BREP_STEPIMP_K_PRODUCT_DEFINITION    32u
#define BREP_STEPIMP_K_STYLED_ITEM           33u
#define BREP_STEPIMP_K_COLOUR_RGB            34u
#define BREP_STEPIMP_K_OPEN_SHELL            35u

/* 16-byte sorted entity index record (LP64 ABI locked). */
typedef struct {
  uint32_t entity_id;
  uint32_t kind;
  uint32_t payload_off;
  uint32_t payload_len;
} BrepStepImpEnt;

/* 32-byte indexed STEP buffer handle (LP64 ABI locked). */
typedef struct {
  const uint8_t        *buf;
  uint64_t              len;
  const BrepStepImpEnt *ents;
  uint64_t              n_ents;
} BrepStepImpIdx;

/* 24-byte 3D S6 (10^-6 mm) vector/point tuple (LP64 ABI locked). */
typedef struct {
  int64_t x_s6;
  int64_t y_s6;
  int64_t z_s6;
} BrepStepImpVec3;

/* 72-byte AXIS2_PLACEMENT_3D struct (LP64 ABI locked). */
typedef struct {
  BrepStepImpVec3 orig;
  BrepStepImpVec3 ax;
  BrepStepImpVec3 ref_dir;
} BrepStepImpAx2;

/* 104-byte resolved canonical surface struct (LP64 ABI locked). */
typedef struct {
  uint32_t       kind;
  uint32_t       aux_u;
  uint32_t       aux_v;
  uint32_t       pad;
  BrepStepImpAx2 ax2;
  int64_t        r1_s6;
  int64_t        r2_s6;
} BrepStepImpSurf;

/* 160-byte resolved EDGE_CURVE struct (LP64 ABI locked). */
typedef struct {
  uint32_t        entity_id;
  uint32_t        curve_kind;
  uint32_t        same_sense;
  uint32_t        bs_deg;
  BrepStepImpVec3 v0;
  BrepStepImpVec3 v1;
  BrepStepImpAx2  ax2;
  int64_t         r1_s6;
  int64_t         r2_s6;
  uint32_t        v0_id;
  uint32_t        v1_id;
} BrepStepImpEdge;

/* 32-byte extracted VERTEX_POINT record (LP64 ABI locked). */
typedef struct {
  uint32_t        entity_id;
  uint32_t        cp_id;
  BrepStepImpVec3 pt;
} BrepStepImpVert;

/* 128-byte extracted ADVANCED_FACE record (LP64 ABI locked). */
typedef struct {
  uint32_t        entity_id;
  uint32_t        shell_idx;
  uint32_t        same_sense;
  uint32_t        n_bounds;
  uint32_t        n_edges;
  uint32_t        edge_start;
  BrepStepImpSurf surf;
} BrepStepImpFace;

/* 24-byte extracted shell record (LP64 ABI locked). */
typedef struct {
  uint32_t entity_id;
  uint32_t solid_idx;
  uint32_t is_void;
  uint32_t orient;
  uint32_t face_start;
  uint32_t face_cnt;
} BrepStepImpShell;

/* 16-byte extracted solid record (LP64 ABI locked). */
typedef struct {
  uint32_t entity_id;
  uint32_t is_voids;
  uint32_t shell_start;
  uint32_t shell_cnt;
} BrepStepImpSolid;

/* 160-byte extracted ITEM_DEFINED_TRANSFORMATION record (LP64 ABI locked). */
typedef struct {
  uint32_t       entity_id;
  uint32_t       from_id;
  uint32_t       to_id;
  uint32_t       pad;
  BrepStepImpAx2 from_ax2;
  BrepStepImpAx2 to_ax2;
} BrepStepImpXform;

/* 144-byte caller-supplied scene output buffer descriptor (LP64 ABI locked). */
typedef struct {
  BrepStepImpVert  *verts;
  uint64_t          cap_verts;
  uint64_t          n_verts;
  BrepStepImpEdge  *edges;
  uint64_t          cap_edges;
  uint64_t          n_edges;
  BrepStepImpFace  *faces;
  uint64_t          cap_faces;
  uint64_t          n_faces;
  BrepStepImpShell *shells;
  uint64_t          cap_shells;
  uint64_t          n_shells;
  BrepStepImpSolid *solids;
  uint64_t          cap_solids;
  uint64_t          n_solids;
  BrepStepImpXform *xforms;
  uint64_t          cap_xforms;
  uint64_t          n_xforms;
} BrepStepImpSceneOut;

#if defined(__cplusplus) && __cplusplus >= 201103L
#define BREP_STEPIMP_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define BREP_STEPIMP_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

#if defined(BREP_STEPIMP_STATIC_ASSERT)
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpEnt) == 16, "BrepStepImpEnt size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpIdx) == 32, "BrepStepImpIdx size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpVec3) == 24, "BrepStepImpVec3 size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpAx2) == 72, "BrepStepImpAx2 size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpSurf) == 104, "BrepStepImpSurf size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpEdge) == 160, "BrepStepImpEdge size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpVert) == 32, "BrepStepImpVert size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpFace) == 128, "BrepStepImpFace size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpShell) == 24, "BrepStepImpShell size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpSolid) == 16, "BrepStepImpSolid size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpXform) == 160, "BrepStepImpXform size");
BREP_STEPIMP_STATIC_ASSERT(sizeof(BrepStepImpSceneOut) == 144, "BrepStepImpSceneOut size");
#undef BREP_STEPIMP_STATIC_ASSERT
#endif

#if defined(BREP_LINK_VERIFIED_STEP_IMPORT_X64)
#define BREP_STEPIMP_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_STEPIMP_ATTR __attribute__((weak))
#else
#define BREP_STEPIMP_ATTR
#endif

/*
 * Common Caller Contracts (all 7 exported symbols):
 * - Return codes:
 *     BREP_STEPIMP_OK           (1): success; output buffers hold exact parsed results.
 *     BREP_STEPIMP_ERR_CAPACITY (5): caller-supplied array capacity exceeded.
 *     BREP_STEPIMP_ERR_SYNTAX   (6): NULL/invalid pointer, out-of-range length/capacity,
 *                                    malformed ISO 10303-21 syntax, missing/wrong-kind ref,
 *                                    or unsupported curve/surface kind.
 * - Bounds: len <= BREP_STEPIMP_MAX_LEN (64 MiB), cap_ents <= BREP_STEPIMP_MAX_ENTS (1M),
 *   all scene output capacities <= BREP_STEPIMP_MAX_OUT (1M). Any buffer pointer whose
 *   corresponding capacity > 0 must be non-NULL and valid for cap * sizeof(elem) bytes.
 * - Non-aliasing: all read-only input buffers (buf, ents, idx) must be disjoint from all
 *   writable output descriptors and arrays, and all writable output pointers/arrays must be
 *   mutually disjoint.
 * - Indexed handle precondition (parse_ax2, parse_surface, parse_edge_curve, extract_scene):
 *   idx->ents[0..idx->n_ents) must be strictly sorted ascending by entity_id with unique IDs
 *   and in-bounds payload slices (payload_off + payload_len <= idx->len), as produced by a
 *   successful leanqbe_brep_stepimp_index_entities() call.
 */

/*
 * 1. Parse an ISO 10303-21 real literal ([+-]?digits(.digits)?([eE][+-]?digits)?) at buf[pos..len)
 *    into exact signed S6 (10^-6 mm) with half-away-from-zero rounding and |val| <= MAX_S6.
 *    Preconditions: buf, out_val, out_end non-NULL and mutually disjoint; len <= MAX_LEN; pos < len.
 *    Returns: BREP_STEPIMP_OK (writes *out_val and *out_end = end offset), or
 *             BREP_STEPIMP_ERR_SYNTAX (writes *out_val = 0 and *out_end = pos when pointers valid;
 *             leaves outputs untouched if any pointer/range guard fails).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_parse_fixed_s6(
    const uint8_t *buf, uint64_t len, uint64_t pos, int64_t *out_val, uint64_t *out_end);

/*
 * 2. Validate ISO-10303-21 framing (HEADER;..ENDSEC; DATA;..ENDSEC; END-ISO-10303-21;), skip
 *    comments and string literals safely, and build a strictly ascending entity_id index in ents[].
 *    Preconditions: out_count non-NULL; buf non-NULL; len <= MAX_LEN; cap_ents <= MAX_ENTS;
 *    if cap_ents > 0 then ents non-NULL for cap_ents records; buf, ents, out_count disjoint.
 *    Returns: BREP_STEPIMP_OK (*out_count = indexed count, ents[0..*out_count) sorted ascending),
 *             BREP_STEPIMP_ERR_CAPACITY (*out_count = 0; ents contents unspecified), or
 *             BREP_STEPIMP_ERR_SYNTAX (*out_count = 0 when out_count non-NULL; ents unspecified).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_index_entities(
    const uint8_t *buf, uint64_t len, BrepStepImpEnt *ents, uint64_t cap_ents,
    uint64_t *out_count);

/*
 * 3. Parse a CARTESIAN_POINT or DIRECTION entity payload starting at buf[off..len) into S6 (x,y,z).
 *    Preconditions: buf and out non-NULL and disjoint; len <= MAX_LEN; off < len.
 *    Returns: BREP_STEPIMP_OK (*out populated) or BREP_STEPIMP_ERR_SYNTAX (*out unspecified).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_parse_point3(
    const uint8_t *buf, uint64_t len, uint64_t off, BrepStepImpVec3 *out);

/*
 * 4. Resolve an AXIS2_PLACEMENT_3D entity (#entity_id) via binary search in idx into *out
 *    (supports both 2-argument default ref_dir=(1,0,0) and 3-argument explicit ref_dir; defaults
 *    axis=(0,0,1) when omitted/$).
 *    Preconditions: idx (sorted ascending) and out non-NULL and disjoint.
 *    Returns: BREP_STEPIMP_OK (*out populated) or BREP_STEPIMP_ERR_SYNTAX (*out unspecified).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_parse_ax2(
    const BrepStepImpIdx *idx, uint64_t entity_id, BrepStepImpAx2 *out);

/*
 * 5. Resolve a surface entity (#entity_id) into canonical *out. Supported kinds: PLANE,
 *    CYLINDRICAL_SURFACE, CONICAL_SURFACE, SPHERICAL_SURFACE, TOROIDAL_SURFACE, and
 *    B_SPLINE_SURFACE_WITH_KNOTS (including complex B_SPLINE_SURFACE records; aux_u/aux_v =
 *    u/v degrees). SURFACE_OTHER or unsupported kinds return BREP_STEPIMP_ERR_SYNTAX.
 *    Preconditions: idx (sorted ascending) and out non-NULL and disjoint.
 *    Returns: BREP_STEPIMP_OK (*out populated) or BREP_STEPIMP_ERR_SYNTAX (*out unspecified).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_parse_surface(
    const BrepStepImpIdx *idx, uint64_t entity_id, BrepStepImpSurf *out);

/*
 * 6. Resolve an EDGE_CURVE entity (#entity_id) into *out, transparently unwrapping SURFACE_CURVE
 *    to its underlying 3D curve. Supported curve kinds: LINE (ax2.orig/ax + r1_s6 = magnitude),
 *    CIRCLE (ax2 + r1_s6 = radius), ELLIPSE (ax2 + r1_s6/r2_s6 = semi-axes), and
 *    B_SPLINE_CURVE_WITH_KNOTS (including complex B_SPLINE_CURVE; bs_deg = degree).
 *    Unsupported curve kinds (e.g. POLYLINE) return BREP_STEPIMP_ERR_SYNTAX.
 *    Preconditions: idx (sorted ascending) and out non-NULL and disjoint.
 *    Returns: BREP_STEPIMP_OK (*out populated) or BREP_STEPIMP_ERR_SYNTAX (*out unspecified).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_parse_edge_curve(
    const BrepStepImpIdx *idx, uint64_t entity_id, BrepStepImpEdge *out);

/*
 * 7. Extract the full B-Rep & assembly scene from an indexed STEP file into caller-supplied buffers
 *    described by *out (zeros all 6 out->n_* counts on entry). Resolves VERTEX_POINT,
 *    MANIFOLD_SOLID_BREP, BREP_WITH_VOIDS (with ORIENTED_CLOSED_SHELL voids), OPEN_SHELL,
 *    ADVANCED_FACE -> FACE_OUTER_BOUND/FACE_BOUND -> EDGE_LOOP -> ORIENTED_EDGE -> EDGE_CURVE,
 *    and ITEM_DEFINED_TRANSFORMATION.
 *    Orientation note: FACE_OUTER_BOUND / FACE_BOUND orientation booleans are syntax-validated
 *    (.T./.F.) during parsing; BrepStepImpEdge.same_sense combines EDGE_CURVE.same_sense with
 *    ORIENTED_EDGE.orientation, while FACE_BOUND.orientation is not folded into edge same_sense.
 *    Preconditions: idx (sorted ascending) and out non-NULL; all out->cap_* <= BREP_STEPIMP_MAX_OUT;
 *    each out->* array pointer non-NULL whenever its cap_* > 0; idx, out, and all 6 arrays disjoint.
 *    Returns: BREP_STEPIMP_OK (out->n_* and array prefixes populated),
 *             BREP_STEPIMP_ERR_CAPACITY (a cap_* was exhausted; partial contents unspecified), or
 *             BREP_STEPIMP_ERR_SYNTAX (invalid descriptor/graph/unsupported entity; partial
 *             contents unspecified).
 */
BREP_STEPIMP_ATTR uint64_t leanqbe_brep_stepimp_extract_scene(
    const BrepStepImpIdx *idx, BrepStepImpSceneOut *out);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_STEP_IMPORT_PROTO_H */
