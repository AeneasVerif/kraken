// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
#pragma once
/*
 * Live FreeCAD 1.1.3 + OpenCASCADE 7.9.2 + Verified x86-64 B-Rep Shared Library API
 *
 * Exposes:
 *   1. Clean `extern "C"` ABI for Python `ctypes` inside FreeCAD 1.1.3 Workbenches
 *   2. Direct C++ OpenCASCADE 7.9.2 `TopoDS_Shape` / `.brep` / STEP / STL interop
 *   3. Live 5-part verified x86-64 `brep_cert_check`, `BrepX64CallStats` telemetry,
 *      and persistent `BrepTopoName` TNP provenance (`toponame_map_check_sorted`,
 *      `toponame_check_lineage`, `toponame_bsearch`).
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#include "brep_exact_core.h"

typedef struct FcBrepCtx FcBrepCtx;
typedef struct FcBrepShape FcBrepShape;

/* Context & Live Verified x86-64 Telemetry */
FcBrepCtx *fc_ctx_create(void);
void       fc_ctx_destroy(FcBrepCtx *ctx);
void       fc_ctx_reset_stats(FcBrepCtx *ctx);
void       fc_ctx_get_stats(const FcBrepCtx *ctx, BrepX64CallStats *out_stats,
                            uint64_t *out_total, uint32_t *out_distinct);
int        fc_ctx_stats_string(const FcBrepCtx *ctx, char *buf, size_t sz);
uint64_t   fc_x64_supports_r3_p1_1(void);

/* Live self-test exercising verified_brep_exact_rat_x64.o (47 fns) inside this .so.
 * Returns number of passed sub-checks (expected: 7), or negative on failure. */
int        fc_exact_rat_selftest(void);

/* Exact Primitive Constructors (all return owned FcBrepShape*, free with fc_shape_destroy) */
void         fc_shape_destroy(FcBrepShape *sh);
FcBrepShape *fc_make_box(uint32_t feature_id,
                         double x0, double y0, double z0,
                         double x1, double y1, double z1);
FcBrepShape *fc_make_box_rat(uint32_t feature_id,
                             int64_t x0n, int64_t x0d, int64_t y0n, int64_t y0d, int64_t z0n, int64_t z0d,
                             int64_t x1n, int64_t x1d, int64_t y1n, int64_t y1d, int64_t z1n, int64_t z1d);
FcBrepShape *fc_make_cylinder(uint32_t feature_id,
                              double cx, double cy, double z0, double z1, double r);
FcBrepShape *fc_make_sphere(uint32_t feature_id,
                            double cx, double cy, double cz, double r);
FcBrepShape *fc_make_cone(uint32_t feature_id,
                          double cx, double cy, double z_base, double z_apex, double r_base);
FcBrepShape *fc_make_torus(uint32_t feature_id, double R, double r);
FcBrepShape *fc_make_wedge(uint32_t feature_id,
                           const int64_t *xs, const int64_t *ys, uint32_t n_verts,
                           int64_t z0, int64_t z1);
FcBrepShape *fc_make_wedge_f64(uint32_t feature_id,
                               const double *xs, const double *ys, uint32_t n_verts,
                               double z0, double z1);
FcBrepShape *fc_make_hyperboloid(uint32_t feature_id,
                                 double cx, double cy, double z0, double z1,
                                 double r0, double slope, double r_bot, double r_top);

/* Exact Transforms & Multi-Shell Assembly */
FcBrepShape *fc_transform_z(uint32_t feature_id, const FcBrepShape *in,
                            int nf_kind, int deg_mul_15);
FcBrepShape *fc_transform_axis_angle(uint32_t feature_id, const FcBrepShape *in,
                                     int nf_kind, int axis_idx, int deg_mul_15,
                                     double tx, double ty, double tz);
FcBrepShape *fc_assemble(uint32_t feature_id, const FcBrepShape *a, const FcBrepShape *b);

/* Exact Booleans with Live 5-Part Verified x86-64 brep_cert_check + TNP Lineage */
FcBrepShape *fc_boolean_fuse(FcBrepCtx *ctx, uint32_t feature_id,
                             const FcBrepShape *a, const FcBrepShape *b);
FcBrepShape *fc_boolean_cut(FcBrepCtx *ctx, uint32_t feature_id,
                            const FcBrepShape *a, const FcBrepShape *b);
FcBrepShape *fc_boolean_common(FcBrepCtx *ctx, uint32_t feature_id,
                               const FcBrepShape *a, const FcBrepShape *b);

/* Shape Queries & Cert/Validity Status */
int      fc_shape_is_valid(const FcBrepShape *sh);
int      fc_shape_cert_rc(const FcBrepShape *sh);
int      fc_shape_lineage_rc(const FcBrepShape *sh);
int      fc_shape_sorted_rc(const FcBrepShape *sh);
double   fc_shape_volume(const FcBrepShape *sh);
double   fc_shape_exact_volume(const FcBrepShape *sh);
uint32_t fc_shape_num_faces(const FcBrepShape *sh);
uint32_t fc_shape_num_sheets(const FcBrepShape *sh);
double   fc_shape_last_bool_ms(const FcBrepShape *sh);
double   fc_shape_last_cert_ms(const FcBrepShape *sh);
uint64_t fc_shape_verify_mesh_watertight(FcBrepCtx *ctx, const FcBrepShape *sh, uint32_t curve_segs);

/* Exact Watertight Exports & Native OCCT 7.9.2 TopoDS_Shape Interop */
uint64_t fc_export_stl(FcBrepCtx *ctx, const FcBrepShape *sh, const char *path, uint32_t curve_segs);
uint64_t fc_export_step(const FcBrepShape *sh, const char *path);
uint64_t fc_export_step_ap242(FcBrepCtx *ctx, const FcBrepShape *sh, const char *path);
uint64_t fc_verify_step_watertight(const FcBrepShape *sh, const char *path,
                                   BrepStepVerifyReport *rep);
uint64_t fc_verify_step_file_x64(FcBrepCtx *ctx, const char *path,
                                 uint64_t strict_flags, BrepStepVerifyReport *rep);
/* Builds a native OCCT 7.9.2 TopoDS_Shape, verifies BRepCheck_Analyzer, and writes .brep */
uint64_t fc_export_occt_brep(FcBrepCtx *ctx, const FcBrepShape *sh, const char *path,
                             uint32_t curve_segs, int *out_occt_valid, double *out_occt_vol);
/* Exports raw triangle mesh (9 doubles per tri + face_id per tri) for ctypes consumers */
uint64_t fc_export_mesh_tris(FcBrepCtx *ctx, const FcBrepShape *sh, uint32_t curve_segs,
                             double **out_verts_9, uint32_t **out_face_ids, uint32_t *out_n_tris);
void     fc_free_mesh_buffers(double *verts_9, uint32_t *face_ids);

/* Persistent BrepTopoName & Live Verified x86-64 TNP Provenance Queries */
int      fc_shape_get_face_name_str(const FcBrepShape *sh, uint32_t face_idx, char *buf, size_t sz);
int      fc_shape_get_x64_toponame(const FcBrepShape *sh, uint32_t face_idx,
                                   BrepX64TopoName *out_name);
int32_t  fc_shape_resolve_element_str(const FcBrepShape *sh, const char *elem_name);
int32_t  fc_shape_resolve_element_x64(FcBrepCtx *ctx, const FcBrepShape *sh,
                                      const BrepX64TopoName *key);
uint64_t fc_shape_check_toponame_sorted_x64(FcBrepCtx *ctx, const FcBrepShape *sh);
uint64_t fc_verify_lineage_x64(FcBrepCtx *ctx, const FcBrepShape *a, const FcBrepShape *b,
                               const FcBrepShape *c, uint32_t feature_id);

#ifdef __cplusplus
} // extern "C"

#include <TopoDS_Shape.hxx>

namespace freecad_verified {
/* Direct C++ OpenCASCADE 7.9.2 bridge: converts verified BrepShell -> valid TopoDS_Shape */
TopoDS_Shape shell_to_occt_shape(BrepCtx *ctx, const BrepShell *sh, uint32_t curve_segs = 12,
                                 bool *out_occt_valid = nullptr, double *out_occt_vol = nullptr);
} // namespace freecad_verified
#endif
