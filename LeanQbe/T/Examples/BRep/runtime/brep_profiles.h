/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Algebraic 2D Mixed Line+Arc Profiles (Extrude & General Lathe/Revolve),
 * Native Linear Arrays, Arbitrary-Plane Householder Mirroring (det = -1), and
 * ISO 10303-214 AP214 STEP Root Export over `brep_exact_core`.
 */
#ifndef BREP_PROFILES_H
#define BREP_PROFILES_H

#include "brep_exact_core.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Exact 2D Mixed Line + Circular-Arc Profiles (`EntityArc2D` Support)
 * ============================================================================ */

typedef enum {
    BREP_PROF_SEG_LINE = 1,
    BREP_PROF_SEG_ARC  = 2
} BrepProfSegKind;

typedef struct {
    BrepProfSegKind kind;
    BrepBigRat      u0, v0;
    BrepBigRat      u1, v1;
    BrepBigRat      cu, cv;      /* circle center (used when kind == BREP_PROF_SEG_ARC) */
    bool            ccw;         /* arc sweep direction: true=CCW, false=CW */
    u64             face_entity; /* host CAD face provenance tag for extruded/revolved wall */
} BrepProfSeg2D;

typedef enum {
    BREP_PROF_LOOP_SEGMENTS = 1,
    BREP_PROF_LOOP_CIRCLE   = 2
} BrepProfLoopKind;

typedef struct {
    BrepProfLoopKind     kind;
    bool                 is_hole;            /* false: outer loop; true: inner hole loop */
    u32                  n_segs;             /* used when kind == BREP_PROF_LOOP_SEGMENTS */
    const BrepProfSeg2D *segs;
    BrepBigRat           cu, cv, radius;     /* used when kind == BREP_PROF_LOOP_CIRCLE */
    u64                  circle_face_entity; /* provenance tag for full circle wall */
} BrepProfLoop2D;

void brep_prof_seg_init(BrepProfSeg2D *seg);
void brep_prof_seg_clear(BrepProfSeg2D *seg);

void brep_prof_seg_set_line_i64(BrepProfSeg2D *seg,
                                i64 u0, i64 v0, i64 u1, i64 v1,
                                u64 face_entity);
void brep_prof_seg_set_arc_i64(BrepProfSeg2D *seg,
                               i64 u0, i64 v0, i64 u1, i64 v1,
                               i64 cu, i64 cv, bool ccw,
                               u64 face_entity);

void brep_prof_seg_set_line_rat(BrepProfSeg2D *seg,
                                const BrepBigRat *u0, const BrepBigRat *v0,
                                const BrepBigRat *u1, const BrepBigRat *v1,
                                u64 face_entity);
void brep_prof_seg_set_arc_rat(BrepProfSeg2D *seg,
                               const BrepBigRat *u0, const BrepBigRat *v0,
                               const BrepBigRat *u1, const BrepBigRat *v1,
                               const BrepBigRat *cu, const BrepBigRat *cv,
                               bool ccw, u64 face_entity);

/* Snap floating-point arc endpoints & center to exact rationals while enforcing
 * exact algebraic equidistance |P0 - C|^2 === |P1 - C|^2 (projecting C onto the
 * exact rational perpendicular bisector of P0-P1 without moving P0 or P1!). */
bool brep_prof_snap_arc_f64(BrepProfSeg2D *seg,
                            double u0, double v0,
                            double u1, double v1,
                            double cu, double cv,
                            bool ccw, u64 face_entity,
                            i64 max_den, double tol);

void brep_prof_loop_init(BrepProfLoop2D *loop, BrepProfLoopKind kind, bool is_hole);
void brep_prof_loop_clear(BrepProfLoop2D *loop);

/* Exact 3D extrusion of a multi-loop 2D profile mixing lines, convex/concave circular
 * arcs (both rational and Q(sqrt(d)) / biquadratic radii!), and full circles. */
u64 brep_make_extrude_profile_rat(BrepShell *sh,
                                  const BrepBigRat origin[3],
                                  const BrepBigRat u_vec[3],
                                  const BrepBigRat v_vec[3],
                                  const BrepBigRat normal[3],
                                  const BrepBigRat tbot[3],
                                  const BrepBigRat ttop[3],
                                  const BrepProfLoop2D *loops,
                                  u32 n_loops,
                                  u64 bot_face_entity,
                                  u64 top_face_entity,
                                  u32 user_color,
                                  u32 user_tag);

/* ============================================================================
 * 2. Exact General Polygon + Arc `GroupLathe` (360 deg) & `GroupRevolve`
 * ============================================================================ */

typedef enum {
    BREP_REVOLVE_FULL_360   = 0,
    BREP_REVOLVE_DEG_MUL_15 = 1,
    BREP_REVOLVE_CAYLEY_Q   = 2
} BrepRevolveAngleKind;

typedef struct {
    BrepRevolveAngleKind kind;
    i32                  deg_mul_15; /* for DEG_MUL_15: 1..23 (15..345 deg; 24 -> FULL_360) */
    u32                  q_quads;    /* for CAYLEY_Q: 0..3 full 90-deg quadrants */
    BrepBigRat           t_rem;      /* for CAYLEY_Q: tan(rem_angle / 2) in [0, 1) */
} BrepRevolveAngle;

void brep_revolve_angle_init(BrepRevolveAngle *ang);
void brep_revolve_angle_clear(BrepRevolveAngle *ang);
bool brep_revolve_angle_from_deg(BrepRevolveAngle *ang, double deg,
                                 i64 max_den, double tol);

/* Exact revolution (full 360-deg lathe or partial angle with exact planar start/end
 * caps) of arbitrary closed 2D profile(s) in the (r >= 0, z) half-plane around
 * (axis_origin, axis_vec), starting at r_vec and sweeping CCW toward t_vec. */
u64 brep_make_revolve_profile_rat(BrepShell *sh,
                                  const BrepBigRat axis_origin[3],
                                  const BrepBigRat r_vec[3],
                                  const BrepBigRat t_vec[3],
                                  const BrepBigRat axis_vec[3],
                                  const BrepProfLoop2D *loops,
                                  u32 n_loops,
                                  const BrepRevolveAngle *angle,
                                  u64 start_cap_entity,
                                  u64 end_cap_entity,
                                  u32 user_color,
                                  u32 user_tag);

/* ============================================================================
 * 3. Native `GroupLinearArray` & `GroupMirror` (Arbitrary Plane, det = -1)
 * ============================================================================ */

#define BREP_ARRAY_AUTO_UNION    0ULL
#define BREP_ARRAY_FORCE_UNION   1ULL
#define BREP_ARRAY_ASSEMBLE_ONLY 2ULL

/* Exact linear array of `count` translated copies along `step` (preserving src->nf and
 * user_face_entity; encodes instance index k in low 16 bits of user_tag while shifting
 * non-zero base user_tag into high 16 bits). */
u64 brep_make_linear_array_rat(BrepCtx *ctx,
                               BrepShell *out,
                               const BrepShell *src,
                               u32 count,
                               const BrepBigRat step[3],
                               u64 flags);

u64 brep_make_linear_array_nf(BrepCtx *ctx,
                              BrepShell *out,
                              const BrepShell *src,
                              u32 count,
                              const BrepVec3Nf *step,
                              u64 flags);

/* Exact Householder reflection across arbitrary plane (plane_pt, plane_n) with det = -1,
 * restoring strictly right-handed frames and exact u-monotone [0,1]^2 UV charts on ALL
 * 6 surface types (PLANE, CYLINDER, CONE, SPHERE, TORUS, HYPERBOLOID) including
 * post-Boolean curved algebraic trims! Optionally combines with `src` (include_original). */
u64 brep_make_mirror_plane_rat(BrepCtx *ctx,
                               BrepShell *out,
                               const BrepShell *src,
                               const BrepBigRat plane_pt[3],
                               const BrepBigRat plane_n[3],
                               bool include_original,
                               u64 flags);

u64 brep_make_mirror_plane_nf(BrepCtx *ctx,
                              BrepShell *out,
                              const BrepShell *src,
                              const BrepVec3Nf *plane_pt,
                              const BrepVec3Nf *plane_n,
                              bool include_original,
                              u64 flags);

/* ============================================================================
 * 4. ISO 10303-214 AP214 STEP Root Export Helper
 * ============================================================================ */

/* Exports `sh` via `brep_export_step` and appends complete ISO 10303-214 AP214 root
 * entities (APPLICATION_CONTEXT, PRODUCT_DEFINITION_SHAPE, geometric/unit context,
 * ADVANCED_BREP_SHAPE_REPRESENTATION, SHAPE_DEFINITION_REPRESENTATION) referencing all
 * emitted MANIFOLD_SOLID_BREPs before ENDSEC;. */
u64 brep_export_step_ap214(const BrepShell *sh,
                           const char *path,
                           const char *product_name);

#ifdef __cplusplus
}
#endif

#endif /* BREP_PROFILES_H */
