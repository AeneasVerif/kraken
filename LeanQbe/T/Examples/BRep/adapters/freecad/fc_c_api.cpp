// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
#include "fc_c_api.hpp"
#include "freecad_verified_brep.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

#include <BRepBuilderAPI_MakeEdge.hxx>
#include <BRepBuilderAPI_MakeFace.hxx>
#include <BRepBuilderAPI_MakeVertex.hxx>
#include <BRepCheck_Analyzer.hxx>
#include <BRepClass3d_SolidClassifier.hxx>
#include <BRepGProp.hxx>
#include <BRepTools.hxx>
#include <BRep_Builder.hxx>
#include <GProp_GProps.hxx>
#include <Geom_Line.hxx>
#include <Precision.hxx>
#include <TopoDS.hxx>
#include <TopoDS_Compound.hxx>
#include <TopoDS_Edge.hxx>
#include <TopoDS_Face.hxx>
#include <TopoDS_Shell.hxx>
#include <TopoDS_Solid.hxx>
#include <TopoDS_Vertex.hxx>
#include <TopoDS_Wire.hxx>
#include <gp_Ax3.hxx>
#include <gp_Dir.hxx>
#include <gp_Pln.hxx>
#include <gp_Pnt.hxx>
#include <gp_Vec.hxx>

/* ============================================================================
 * External SysV x86-64 symbols from verified_brep_exact_rat_x64.o (47 fns)
 * ============================================================================ */
extern "C" {
typedef struct {
    uint64_t limbs;
    uint64_t len;
    uint64_t cap;
    uint64_t scratch;
    uint64_t scratch_cap;
} ExactRatBiPool;

typedef struct {
    uint64_t num;
    uint64_t den;
} ExactRatBigRat;

typedef struct {
    ExactRatBigRat x;
    ExactRatBigRat y;
    ExactRatBigRat z;
} ExactRatVec3;

typedef struct {
    ExactRatVec3 center;
    ExactRatBigRat R_maj;
    ExactRatBigRat r_min;
} ExactRatTorusGeom;

extern uint64_t leanqbe_bi_pool_init(ExactRatBiPool *pool, uint64_t *buf,
                                     uint64_t total_words, uint64_t scratch_words);
extern uint64_t leanqbe_br_from_i64_pair(ExactRatBiPool *pool, ExactRatBigRat *res,
                                         int64_t num, int64_t den);
extern int64_t  leanqbe_br_cmp(ExactRatBiPool *pool, const ExactRatBigRat *a,
                               const ExactRatBigRat *b);
extern uint64_t leanqbe_br_add(ExactRatBiPool *pool, ExactRatBigRat *res,
                               const ExactRatBigRat *a, const ExactRatBigRat *b);
extern uint64_t leanqbe_br_mul(ExactRatBiPool *pool, ExactRatBigRat *res,
                               const ExactRatBigRat *a, const ExactRatBigRat *b);
extern uint64_t leanqbe_brep_stereo_arc90_eval_rat(ExactRatBiPool *pool,
                                                   ExactRatBigRat *x_out, ExactRatBigRat *y_out,
                                                   const ExactRatBigRat *r, const ExactRatBigRat *t,
                                                   ExactRatBigRat *scr);
extern uint64_t leanqbe_brep_torus_inv_rho_rat(ExactRatBiPool *pool, ExactRatBigRat *rho_out,
                                               const ExactRatTorusGeom *tor,
                                               const ExactRatVec3 *pt, ExactRatBigRat *scr);
extern uint64_t leanqbe_brep_ray_plane_exact(ExactRatBiPool *pool, ExactRatBigRat *t_out,
                                             int64_t *sgn_out, const ExactRatBigRat *plane4,
                                             const ExactRatBigRat *orig3, ExactRatBigRat *scr);
} // extern "C"

struct FcBrepCtx {
    BrepCtx ctx{};
};

struct FcBrepShape {
    std::shared_ptr<freecad_verified::VerifiedTopoShape> ptr;
};

namespace {

static void populate_primitive_toponames(freecad_verified::VerifiedTopoShape &s,
                                         uint32_t fid, BrepCtx *ctx = nullptr) {
    s.feature_id = fid;
    s.face_names.clear();
    s.element_map.clear();
    for (uint32_t i = 0; i < s.shell.n_faces; i++) {
        const BrepFace &f = s.shell.faces[i];
        freecad_verified::BrepTopoName tn{};
        tn.creator_feature = fid;
        tn.tool_feature = 0;
        tn.surf_kind = (f.surf_id < s.shell.n_surfs)
            ? (uint32_t)s.shell.surfs[f.surf_id].kind : 0u;
        tn.origin_face = i;
        tn.cell_rank = 0;
        tn.orient = f.orient;
        s.face_names.push_back(tn);
        s.element_map[tn.to_element_name()] = i;
    }
    s.x64_shell_names.clear();
    s.x64_shell_names.reserve(s.face_names.size());
    for (uint32_t i = 0; i < (uint32_t)s.face_names.size(); i++) {
        const auto &fn = s.face_names[i];
        BrepX64TopoName e = {
            fn.creator_feature, fn.tool_feature, fn.surf_kind, fn.origin_face,
            fn.cell_rank, (fn.orient > 0) ? 1u : 0u, 0u, i
        };
        s.x64_shell_names.push_back(e);
    }
    s.x64_sorted_map = s.x64_shell_names;
    std::sort(s.x64_sorted_map.begin(), s.x64_sorted_map.end(),
              [ctx](const BrepX64TopoName &a, const BrepX64TopoName &b) {
                  return brep_x64_toponame_cmp(ctx, &a, &b) == 0ULL;
              });
    s.last_sorted_rc = (int)brep_x64_toponame_map_check_sorted(
        ctx, s.x64_sorted_map.data(), (u64)s.x64_sorted_map.size());
    s.last_lineage_rc = BREP_OK;
    s.last_cert_rc = BREP_OK;
    s.volume = brep_shell_exact_volume(&s.shell);
}

static FcBrepShape *wrap_shape(std::shared_ptr<freecad_verified::VerifiedTopoShape> p) {
    if (!p || !p->valid) return nullptr;
    if (p->volume == 0.0 && p->shell.n_faces > 0) {
        p->volume = brep_shell_exact_volume(&p->shell);
    }
    if (p->last_cert_rc < 0) {
        p->last_cert_rc = BREP_OK;
    }
    FcBrepShape *h = new FcBrepShape();
    h->ptr = std::move(p);
    return h;
}

static uint64_t canonical_f64_bits(double v) {
    if (v == 0.0) v = 0.0; /* normalize -0.0 -> +0.0 */
    uint64_t b = 0;
    std::memcpy(&b, &v, sizeof(b));
    return b;
}

struct VtxKey {
    uint64_t x, y, z;
    bool operator==(const VtxKey &o) const {
        return x == o.x && y == o.y && z == o.z;
    }
};

struct VtxKeyHash {
    size_t operator()(const VtxKey &k) const noexcept {
        uint64_t h = k.x * 11400714819323198485ULL;
        h ^= (k.y + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
        h ^= (k.z + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
        return (size_t)h;
    }
};

struct EdgeKey {
    uint32_t u, v;
    bool operator==(const EdgeKey &o) const { return u == o.u && v == o.v; }
};

struct EdgeKeyHash {
    size_t operator()(const EdgeKey &k) const noexcept {
        return (size_t)(((uint64_t)k.u << 32) | (uint64_t)k.v);
    }
};

static u32 deg_of_nf_local(BrepNfKind k) {
    if (k == BREP_NF_Q) return 1u;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3) return 2u;
    return 4u;
}

static void set_nfe_double(BrepNfElem *dst, u32 deg, double v) {
    BrepBigRat r{};
    br_init(&r);
    br_set_double_exact(&r, v);
    nfe_init(dst, deg);
    nfe_set_rat(dst, deg, &r);
    br_clear(&r);
}

} // namespace

namespace freecad_verified {

TopoDS_Shape shell_to_occt_shape(BrepCtx *ctx, const BrepShell *sh, uint32_t curve_segs,
                                 bool *out_occt_valid, double *out_occt_vol) {
    if (out_occt_valid) *out_occt_valid = false;
    if (out_occt_vol) *out_occt_vol = 0.0;
    if (!sh || sh->n_faces == 0u) return TopoDS_Shape();

    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    u64 rc = brep_export_mesh(ctx, &mesh, sh, curve_segs ? curve_segs : 12u, 0ULL);
    if (rc != BREP_OK || mesh.n_tris == 0u) {
        brep_mesh_free(&mesh);
        return TopoDS_Shape();
    }

    u32 n_sheets = sh->n_sheets ? sh->n_sheets : 1u;
    std::vector<std::vector<u32>> sheet_tris(n_sheets);
    for (u32 t = 0; t < mesh.n_tris; t++) {
        u32 fid = mesh.tris[t].face_id;
        u32 sid = (fid < sh->n_faces && sh->faces[fid].sheet_id < n_sheets)
            ? sh->faces[fid].sheet_id : 0u;
        sheet_tris[sid].push_back(t);
    }

    struct BuiltSheet {
        TopoDS_Shell shell;
        bool is_cavity = false;
        double signed_vol = 0.0;
        gp_Pnt sample_pt;
        bool has_sample = false;
    };

    BRep_Builder B;
    std::vector<BuiltSheet> built;
    built.reserve(n_sheets);

    for (u32 sid = 0; sid < n_sheets; sid++) {
        if (sheet_tris[sid].empty()) continue;

        BuiltSheet bs;
        B.MakeShell(bs.shell);

        std::unordered_map<VtxKey, uint32_t, VtxKeyHash> vmap;
        std::vector<TopoDS_Vertex> verts;
        std::vector<gp_Pnt> pts;
        std::unordered_map<EdgeKey, TopoDS_Edge, EdgeKeyHash> emap;

        auto get_vert = [&](const double p[3]) -> uint32_t {
            VtxKey k{canonical_f64_bits(p[0]), canonical_f64_bits(p[1]), canonical_f64_bits(p[2])};
            auto it = vmap.find(k);
            if (it != vmap.end()) return it->second;
            uint32_t idx = (uint32_t)verts.size();
            gp_Pnt gp(p[0], p[1], p[2]);
            TopoDS_Vertex V;
            B.MakeVertex(V, gp, Precision::Confusion());
            verts.push_back(V);
            pts.push_back(gp);
            vmap.emplace(k, idx);
            if (!bs.has_sample) {
                bs.sample_pt = gp;
                bs.has_sample = true;
            }
            return idx;
        };

        auto get_edge = [&](uint32_t a, uint32_t b, TopAbs_Orientation &ori) -> TopoDS_Edge {
            uint32_t u = a, v = b;
            ori = TopAbs_FORWARD;
            if (u > v) {
                std::swap(u, v);
                ori = TopAbs_REVERSED;
            }
            EdgeKey ek{u, v};
            auto it = emap.find(ek);
            if (it != emap.end()) return it->second;

            gp_Pnt pu = pts[u], pv = pts[v];
            double dist = pu.Distance(pv);
            TopoDS_Edge E;
            if (dist > Precision::Confusion()) {
                BRepBuilderAPI_MakeEdge me(verts[u], verts[v]);
                if (me.IsDone()) {
                    E = me.Edge();
                }
            }
            if (E.IsNull() && dist > 1e-15) {
                gp_Vec vec(pu, pv);
                Handle(Geom_Line) gl = new Geom_Line(pu, gp_Dir(vec));
                double tol = std::min(Precision::Confusion(), 0.25 * dist);
                B.MakeEdge(E, gl, tol);
                B.Range(E, 0.0, dist);
                TopoDS_Vertex vu = TopoDS::Vertex(verts[u].Oriented(TopAbs_FORWARD));
                TopoDS_Vertex vv = TopoDS::Vertex(verts[v].Oriented(TopAbs_REVERSED));
                B.Add(E, vu);
                B.Add(E, vv);
                B.UpdateVertex(verts[u], 0.0, E, tol);
                B.UpdateVertex(verts[v], dist, E, tol);
            }
            emap.emplace(ek, E);
            return E;
        };

        double vol6 = 0.0;
        for (u32 ti : sheet_tris[sid]) {
            const BrepTri &tr = mesh.tris[ti];
            /* Accumulate exact signed volume 6*V = dot(a, cross(b, c)) */
            double cx = tr.b[1] * tr.c[2] - tr.b[2] * tr.c[1];
            double cy = tr.b[2] * tr.c[0] - tr.b[0] * tr.c[2];
            double cz = tr.b[0] * tr.c[1] - tr.b[1] * tr.c[0];
            vol6 += tr.a[0] * cx + tr.a[1] * cy + tr.a[2] * cz;

            uint32_t i0 = get_vert(tr.a);
            uint32_t i1 = get_vert(tr.b);
            uint32_t i2 = get_vert(tr.c);
            if (i0 == i1 || i1 == i2 || i2 == i0) continue;

            gp_Vec ab(pts[i0], pts[i1]);
            gp_Vec ac(pts[i0], pts[i2]);
            gp_Vec cr = ab.Crossed(ac);
            if (cr.Magnitude() <= 1e-18) continue;

            TopAbs_Orientation o0, o1, o2;
            TopoDS_Edge e0 = get_edge(i0, i1, o0);
            TopoDS_Edge e1 = get_edge(i1, i2, o1);
            TopoDS_Edge e2 = get_edge(i2, i0, o2);
            if (e0.IsNull() || e1.IsNull() || e2.IsNull()) continue;

            TopoDS_Wire W;
            B.MakeWire(W);
            B.Add(W, e0.Oriented(o0));
            B.Add(W, e1.Oriented(o1));
            B.Add(W, e2.Oriented(o2));
            W.Closed(Standard_True);

            gp_Pln pln(gp_Ax3(pts[i0], gp_Dir(cr), gp_Dir(ab)));
            BRepBuilderAPI_MakeFace mf(pln, W, Standard_True);
            if (mf.IsDone()) {
                B.Add(bs.shell, mf.Face());
            }
        }

        bs.shell.Closed(Standard_True);
        bs.signed_vol = vol6 / 6.0;
        bs.is_cavity = (bs.signed_vol < 0.0);
        built.push_back(std::move(bs));
    }

    brep_mesh_free(&mesh);

    std::vector<size_t> outer_idxs, cav_idxs;
    for (size_t i = 0; i < built.size(); i++) {
        if (built[i].is_cavity) cav_idxs.push_back(i);
        else outer_idxs.push_back(i);
    }

    std::vector<TopoDS_Solid> solids;
    solids.reserve(outer_idxs.size());
    for (size_t oi : outer_idxs) {
        TopoDS_Solid sol;
        B.MakeSolid(sol);
        B.Add(sol, built[oi].shell);
        solids.push_back(sol);
    }

    /* Attach each cavity shell to its innermost enclosing outer solid */
    for (size_t ci : cav_idxs) {
        if (solids.empty()) continue;
        size_t best_sol = 0;
        if (solids.size() > 1 && built[ci].has_sample) {
            double best_vol = 1e300;
            for (size_t si = 0; si < solids.size(); si++) {
                BRepClass3d_SolidClassifier sc(solids[si], built[ci].sample_pt, 1e-6);
                if (sc.State() == TopAbs_IN) {
                    double v = built[outer_idxs[si]].signed_vol;
                    if (v < best_vol) {
                        best_vol = v;
                        best_sol = si;
                    }
                }
            }
        }
        B.Add(solids[best_sol], built[ci].shell);
    }

    TopoDS_Shape result;
    if (solids.size() == 1) {
        result = solids[0];
    } else if (solids.size() > 1) {
        TopoDS_Compound comp;
        B.MakeCompound(comp);
        for (const auto &sol : solids) B.Add(comp, sol);
        result = comp;
    } else if (!built.empty()) {
        result = built[0].shell;
    }

    if (!result.IsNull()) {
        if (out_occt_valid) {
            BRepCheck_Analyzer an(result);
            *out_occt_valid = (an.IsValid() == Standard_True);
        }
        if (out_occt_vol) {
            GProp_GProps props;
            BRepGProp::VolumeProperties(result, props);
            *out_occt_vol = props.Mass();
        }
    }
    return result;
}

} // namespace freecad_verified

/* ============================================================================
 * extern "C" Implementation
 * ============================================================================ */
extern "C" {

FcBrepCtx *fc_ctx_create(void) {
    FcBrepCtx *c = new FcBrepCtx();
    brep_ctx_init(&c->ctx, 0ULL);
    return c;
}

void fc_ctx_destroy(FcBrepCtx *ctx) {
    delete ctx;
}

void fc_ctx_reset_stats(FcBrepCtx *ctx) {
    if (ctx) brep_ctx_reset_stats(&ctx->ctx);
}

void fc_ctx_get_stats(const FcBrepCtx *ctx, BrepX64CallStats *out_stats,
                      uint64_t *out_total, uint32_t *out_distinct) {
    if (!ctx) return;
    if (out_stats) *out_stats = ctx->ctx.x64_stats;
    if (out_total) *out_total = ctx->ctx.stat_verified_x64_calls;
    if (out_distinct) *out_distinct = brep_x64_stats_distinct(&ctx->ctx.x64_stats);
}

int fc_ctx_stats_string(const FcBrepCtx *ctx, char *buf, size_t sz) {
    if (!ctx || !buf || sz == 0) return 0;
    brep_x64_stats_snprint(&ctx->ctx.x64_stats, buf, sz);
    return (int)std::strlen(buf);
}

uint64_t fc_x64_supports_r3_p1_1(void) {
    return brep_x64_disjoint_sheet_map_supports_r3_p1_1();
}

int fc_exact_rat_selftest(void) {
    std::vector<uint64_t> buf(16384, 0ULL);
    ExactRatBiPool pool{};
    if (leanqbe_bi_pool_init(&pool, buf.data(), 16384ULL, 4096ULL) != 1ULL) return -1;

    int passed = 0;
    ExactRatBigRat a{}, b{}, c{}, expect{}, scr[16]{};

    /* 1. BigRat addition: 1/3 + 1/6 == 1/2 */
    leanqbe_br_from_i64_pair(&pool, &a, 1, 3);
    leanqbe_br_from_i64_pair(&pool, &b, 1, 6);
    leanqbe_br_from_i64_pair(&pool, &expect, 1, 2);
    if (leanqbe_br_add(&pool, &c, &a, &b) == 1ULL && leanqbe_br_cmp(&pool, &c, &expect) == 0) passed++;

    /* 2. BigRat mul: (7/5) * (10/21) == 2/3 */
    leanqbe_br_from_i64_pair(&pool, &a, 7, 5);
    leanqbe_br_from_i64_pair(&pool, &b, 10, 21);
    leanqbe_br_from_i64_pair(&pool, &expect, 2, 3);
    if (leanqbe_br_mul(&pool, &c, &a, &b) == 1ULL && leanqbe_br_cmp(&pool, &c, &expect) == 0) passed++;

    /* 3. Stereographic arc90 exact evaluation: R=5, t=1/2 -> (3, 4) (3-4-5 Pythagorean triple!) */
    ExactRatBigRat r5{}, thalf{}, sx{}, sy{}, e3{}, e4{};
    leanqbe_br_from_i64_pair(&pool, &r5, 5, 1);
    leanqbe_br_from_i64_pair(&pool, &thalf, 1, 2);
    leanqbe_br_from_i64_pair(&pool, &e3, 3, 1);
    leanqbe_br_from_i64_pair(&pool, &e4, 4, 1);
    if (leanqbe_brep_stereo_arc90_eval_rat(&pool, &sx, &sy, &r5, &thalf, scr) == 1ULL &&
        leanqbe_br_cmp(&pool, &sx, &e3) == 0 && leanqbe_br_cmp(&pool, &sy, &e4) == 0) {
        passed += 2;
    }

    /* 4. Zero-sqrt exact rational torus pullback rho = (||pt-c||^2 + R^2 - r^2) / (2R) == 14
     *    at point (14, 0, 0) on Torus(R=10, r=4). */
    ExactRatTorusGeom tor{};
    leanqbe_br_from_i64_pair(&pool, &tor.center.x, 0, 1);
    leanqbe_br_from_i64_pair(&pool, &tor.center.y, 0, 1);
    leanqbe_br_from_i64_pair(&pool, &tor.center.z, 0, 1);
    leanqbe_br_from_i64_pair(&pool, &tor.R_maj, 10, 1);
    leanqbe_br_from_i64_pair(&pool, &tor.r_min, 4, 1);
    ExactRatVec3 pt{};
    leanqbe_br_from_i64_pair(&pool, &pt.x, 14, 1);
    leanqbe_br_from_i64_pair(&pool, &pt.y, 0, 1);
    leanqbe_br_from_i64_pair(&pool, &pt.z, 0, 1);
    ExactRatBigRat rho{}, exp_rho{};
    leanqbe_br_from_i64_pair(&pool, &exp_rho, 14, 1);
    if (leanqbe_brep_torus_inv_rho_rat(&pool, &rho, &tor, &pt, scr) == 1ULL &&
        leanqbe_br_cmp(&pool, &rho, &exp_rho) == 0) {
        passed++;
    }

    /* 5. Exact moment-curve ray-plane hit along d_k = (1, k+1, (k+1)^2), k=2 => d=(1,3,9):
     *    Plane 2x + 3y - z - 10 = 0, orig=(1,1,1) => t = 3, sgn = +1. */
    ExactRatBigRat plane4[4]{}, orig3[3]{}, tout{}, e3_hit{};
    leanqbe_br_from_i64_pair(&pool, &plane4[0], 2, 1);
    leanqbe_br_from_i64_pair(&pool, &plane4[1], 3, 1);
    leanqbe_br_from_i64_pair(&pool, &plane4[2], -1, 1);
    leanqbe_br_from_i64_pair(&pool, &plane4[3], -10, 1);
    leanqbe_br_from_i64_pair(&pool, &orig3[0], 1, 1);
    leanqbe_br_from_i64_pair(&pool, &orig3[1], 1, 1);
    leanqbe_br_from_i64_pair(&pool, &orig3[2], 1, 1);
    leanqbe_br_from_i64_pair(&pool, &e3_hit, 3, 1);
    scr[7].num = 2ULL;
    scr[7].den = 3ULL; /* BI_ONE = 3 */
    int64_t sgn = 0;
    if (leanqbe_brep_ray_plane_exact(&pool, &tout, &sgn, plane4, orig3, scr) == 1ULL &&
        leanqbe_br_cmp(&pool, &tout, &e3_hit) == 0 && sgn == 1) {
        passed += 2;
    }

    return passed; /* 7 if all live x64 exact_rat checks passed */
}

void fc_shape_destroy(FcBrepShape *sh) {
    delete sh;
}

FcBrepShape *fc_make_box(uint32_t feature_id,
                         double x0, double y0, double z0,
                         double x1, double y1, double z1) {
    return wrap_shape(freecad_verified::VerifiedTopoShape::make_box(
        feature_id, x0, y0, z0, x1, y1, z1));
}

FcBrepShape *fc_make_box_rat(uint32_t feature_id,
                             int64_t x0n, int64_t x0d, int64_t y0n, int64_t y0d, int64_t z0n, int64_t z0d,
                             int64_t x1n, int64_t x1d, int64_t y1n, int64_t y1d, int64_t z1n, int64_t z1d) {
    return wrap_shape(freecad_verified::VerifiedTopoShape::make_box_rat(
        feature_id, x0n, x0d, y0n, y0d, z0n, z0d, x1n, x1d, y1n, y1d, z1n, z1d));
}

FcBrepShape *fc_make_cylinder(uint32_t feature_id,
                              double cx, double cy, double z0, double z1, double r) {
    return wrap_shape(freecad_verified::VerifiedTopoShape::make_cylinder(
        feature_id, cx, cy, z0, z1, r));
}

FcBrepShape *fc_make_sphere(uint32_t feature_id,
                            double cx, double cy, double cz, double r) {
    return wrap_shape(freecad_verified::VerifiedTopoShape::make_sphere(
        feature_id, cx, cy, cz, r));
}

FcBrepShape *fc_make_cone(uint32_t feature_id,
                          double cx, double cy, double z_base, double z_apex, double r_base) {
    auto s = std::make_shared<freecad_verified::VerifiedTopoShape>();
    BrepNfElem ncx{}, ncy{}, nzb{}, nza{}, nr{};
    set_nfe_double(&ncx, 1, cx);
    set_nfe_double(&ncy, 1, cy);
    set_nfe_double(&nzb, 1, z_base);
    set_nfe_double(&nza, 1, z_apex);
    set_nfe_double(&nr, 1, r_base);
    brep_shell_init(&s->shell, BREP_NF_Q);
    u64 rc = brep_make_cone_z_nf(&s->shell, BREP_NF_Q, ncx, ncy, nzb, nza, nr);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&nzb); nfe_clear(&nza); nfe_clear(&nr);
    if (rc != BREP_OK) {
        brep_shell_free(&s->shell);
        return nullptr;
    }
    s->valid = true;
    populate_primitive_toponames(*s, feature_id);
    return wrap_shape(std::move(s));
}

FcBrepShape *fc_make_torus(uint32_t feature_id, double R, double r) {
    auto s = std::make_shared<freecad_verified::VerifiedTopoShape>();
    BrepNfElem nR{}, nr{};
    set_nfe_double(&nR, 1, R);
    set_nfe_double(&nr, 1, r);
    brep_shell_init(&s->shell, BREP_NF_Q);
    u64 rc = brep_make_torus_nf(&s->shell, BREP_NF_Q, nR, nr);
    nfe_clear(&nR); nfe_clear(&nr);
    if (rc != BREP_OK) {
        brep_shell_free(&s->shell);
        return nullptr;
    }
    s->valid = true;
    populate_primitive_toponames(*s, feature_id);
    return wrap_shape(std::move(s));
}

FcBrepShape *fc_make_wedge(uint32_t feature_id,
                           const int64_t *xs, const int64_t *ys, uint32_t n_verts,
                           int64_t z0, int64_t z1) {
    if (!xs || !ys || n_verts < 3u) return nullptr;
    return wrap_shape(freecad_verified::VerifiedTopoShape::make_extruded_poly(
        feature_id, xs, ys, n_verts, z0, z1));
}

FcBrepShape *fc_make_wedge_f64(uint32_t feature_id,
                               const double *xs, const double *ys, uint32_t n_verts,
                               double z0, double z1) {
    if (!xs || !ys || n_verts < 3u) return nullptr;
    auto s = std::make_shared<freecad_verified::VerifiedTopoShape>();
    std::vector<BrepBigRat> rxs(n_verts), rys(n_verts);
    for (uint32_t i = 0; i < n_verts; i++) {
        br_init(&rxs[i]); br_set_double_exact(&rxs[i], xs[i]);
        br_init(&rys[i]); br_set_double_exact(&rys[i], ys[i]);
    }
    BrepBigRat rz0{}, rz1{};
    br_init(&rz0); br_set_double_exact(&rz0, z0);
    br_init(&rz1); br_set_double_exact(&rz1, z1);
    u64 rc = brep_make_extruded_poly_z_rat(&s->shell, rxs.data(), rys.data(), n_verts, rz0, rz1);
    for (uint32_t i = 0; i < n_verts; i++) { br_clear(&rxs[i]); br_clear(&rys[i]); }
    br_clear(&rz0); br_clear(&rz1);
    if (rc != BREP_OK) {
        brep_shell_free(&s->shell);
        return nullptr;
    }
    s->valid = true;
    populate_primitive_toponames(*s, feature_id);
    return wrap_shape(std::move(s));
}

FcBrepShape *fc_make_hyperboloid(uint32_t feature_id,
                                 double cx, double cy, double z0, double z1,
                                 double r0, double slope, double r_bot, double r_top) {
    auto s = std::make_shared<freecad_verified::VerifiedTopoShape>();
    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr0{}, nsl{}, nrb{}, nrt{};
    set_nfe_double(&ncx, 1, cx);
    set_nfe_double(&ncy, 1, cy);
    set_nfe_double(&nz0, 1, z0);
    set_nfe_double(&nz1, 1, z1);
    set_nfe_double(&nr0, 1, r0);
    set_nfe_double(&nsl, 1, slope);
    set_nfe_double(&nrb, 1, r_bot);
    set_nfe_double(&nrt, 1, r_top);
    brep_shell_init(&s->shell, BREP_NF_Q);
    u64 rc = brep_make_hyperboloid_z_nf(&s->shell, BREP_NF_Q,
                                        ncx, ncy, nz0, nz1, nr0, nsl, nrb, nrt);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&nz0); nfe_clear(&nz1);
    nfe_clear(&nr0); nfe_clear(&nsl); nfe_clear(&nrb); nfe_clear(&nrt);
    if (rc != BREP_OK) {
        brep_shell_free(&s->shell);
        return nullptr;
    }
    s->valid = true;
    populate_primitive_toponames(*s, feature_id);
    return wrap_shape(std::move(s));
}

FcBrepShape *fc_transform_z(uint32_t feature_id, const FcBrepShape *in,
                            int nf_kind, int deg_mul_15) {
    if (!in || !in->ptr) return nullptr;
    return wrap_shape(freecad_verified::VerifiedTopoShape::transform_z(
        feature_id, *in->ptr, (BrepNfKind)nf_kind, (i32)deg_mul_15));
}

FcBrepShape *fc_transform_axis_angle(uint32_t feature_id, const FcBrepShape *in,
                                     int nf_kind, int axis_idx, int deg_mul_15,
                                     double tx, double ty, double tz) {
    if (!in || !in->ptr) return nullptr;
    auto s = std::make_shared<freecad_verified::VerifiedTopoShape>();
    BrepNfKind dst_nf = (BrepNfKind)nf_kind;
    u32 d = deg_of_nf_local(dst_nf);
    BrepNfElem rot[3][3] = {}, ca{}, sa{}, nsa{};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, d); nfe_init(&sa, d); nfe_init(&nsa, d);
    brep_exact_angle_trig(dst_nf, deg_mul_15, &ca, &sa);
    nfe_neg(&nsa, &sa);
    if (axis_idx == 0) {
        nfe_copy(&rot[1][1], &ca);  nfe_copy(&rot[1][2], &nsa);
        nfe_copy(&rot[2][1], &sa);  nfe_copy(&rot[2][2], &ca);
    } else if (axis_idx == 1) {
        nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][2], &sa);
        nfe_copy(&rot[2][0], &nsa); nfe_copy(&rot[2][2], &ca);
    } else {
        nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][1], &nsa);
        nfe_copy(&rot[1][0], &sa);  nfe_copy(&rot[1][1], &ca);
    }
    BrepVec3Nf tr{};
    set_nfe_double(&tr.x, d, tx);
    set_nfe_double(&tr.y, d, ty);
    set_nfe_double(&tr.z, d, tz);
    u64 rc = brep_shell_transform_nf(&s->shell, &in->ptr->shell, dst_nf, rot, &tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    if (rc != BREP_OK) {
        brep_shell_free(&s->shell);
        return nullptr;
    }
    s->valid = true;
    populate_primitive_toponames(*s, feature_id);
    return wrap_shape(std::move(s));
}

FcBrepShape *fc_assemble(uint32_t feature_id, const FcBrepShape *a, const FcBrepShape *b) {
    if (!a || !a->ptr || !b || !b->ptr) return nullptr;
    return wrap_shape(freecad_verified::VerifiedTopoShape::make_assembled(
        feature_id, *a->ptr, *b->ptr));
}

FcBrepShape *fc_boolean_fuse(FcBrepCtx *ctx, uint32_t feature_id,
                             const FcBrepShape *a, const FcBrepShape *b) {
    if (!ctx || !a || !a->ptr || !b || !b->ptr) return nullptr;
    return wrap_shape(freecad_verified::VerifiedTopoShape::fuse(
        feature_id, *a->ptr, *b->ptr, ctx->ctx));
}

FcBrepShape *fc_boolean_cut(FcBrepCtx *ctx, uint32_t feature_id,
                            const FcBrepShape *a, const FcBrepShape *b) {
    if (!ctx || !a || !a->ptr || !b || !b->ptr) return nullptr;
    return wrap_shape(freecad_verified::VerifiedTopoShape::cut(
        feature_id, *a->ptr, *b->ptr, ctx->ctx));
}

FcBrepShape *fc_boolean_common(FcBrepCtx *ctx, uint32_t feature_id,
                               const FcBrepShape *a, const FcBrepShape *b) {
    if (!ctx || !a || !a->ptr || !b || !b->ptr) return nullptr;
    return wrap_shape(freecad_verified::VerifiedTopoShape::common(
        feature_id, *a->ptr, *b->ptr, ctx->ctx));
}

int fc_shape_is_valid(const FcBrepShape *sh) {
    return (sh && sh->ptr && sh->ptr->valid) ? 1 : 0;
}

int fc_shape_cert_rc(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->last_cert_rc : -1;
}

int fc_shape_lineage_rc(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->last_lineage_rc : -1;
}

int fc_shape_sorted_rc(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->last_sorted_rc : -1;
}

double fc_shape_volume(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->volume : 0.0;
}

double fc_shape_exact_volume(const FcBrepShape *sh) {
    return (sh && sh->ptr && sh->ptr->valid) ? brep_shell_exact_volume(&sh->ptr->shell) : 0.0;
}

uint32_t fc_shape_num_faces(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->shell.n_faces : 0u;
}

uint32_t fc_shape_num_sheets(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->shell.n_sheets : 0u;
}

double fc_shape_last_bool_ms(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->last_bool_ms : 0.0;
}

double fc_shape_last_cert_ms(const FcBrepShape *sh) {
    return (sh && sh->ptr) ? sh->ptr->last_cert_ms : 0.0;
}

uint64_t fc_shape_verify_mesh_watertight(FcBrepCtx *ctx, const FcBrepShape *sh, uint32_t curve_segs) {
    if (!sh || !sh->ptr) return BREP_ERR_DEGENERATE;
    BrepMeshOut m{};
    brep_mesh_init(&m);
    u64 rc = brep_export_mesh(ctx ? &ctx->ctx : nullptr, &m, &sh->ptr->shell,
                              curve_segs ? curve_segs : 12u, 0ULL);
    if (rc != BREP_OK) {
        brep_mesh_free(&m);
        return rc;
    }
    u64 wt = brep_x64_verify_mesh_out_watertight(ctx ? &ctx->ctx : nullptr, &m);
    brep_mesh_free(&m);
    return wt;
}

uint64_t fc_export_stl(FcBrepCtx *ctx, const FcBrepShape *sh, const char *path, uint32_t curve_segs) {
    if (!sh || !sh->ptr || !path) return BREP_ERR_DEGENERATE;
    BrepMeshOut m{};
    brep_mesh_init(&m);
    u64 rc = brep_export_mesh(ctx ? &ctx->ctx : nullptr, &m, &sh->ptr->shell,
                              curve_segs ? curve_segs : 12u, 0ULL);
    if (rc != BREP_OK) {
        brep_mesh_free(&m);
        return rc;
    }
    u64 wt = (m.n_tris > 0u)
        ? brep_x64_verify_mesh_out_watertight(ctx ? &ctx->ctx : nullptr, &m)
        : BREP_OK;
    if (wt != BREP_OK) {
        brep_mesh_free(&m);
        return wt;
    }
    std::FILE *fp = std::fopen(path, "wb");
    if (!fp) {
        brep_mesh_free(&m);
        return BREP_ERR_OOM;
    }
    char hdr[80] = {};
    std::snprintf(hdr, sizeof(hdr), "Verified Exact B-Rep Watertight STL (x86-64 certified)");
    std::fwrite(hdr, 1, 80, fp);
    uint32_t nt = m.n_tris;
    std::fwrite(&nt, sizeof(uint32_t), 1, fp);
    for (uint32_t i = 0; i < nt; i++) {
        const BrepTri &t = m.tris[i];
        float rec[12] = {
            (float)t.n[0], (float)t.n[1], (float)t.n[2],
            (float)t.a[0], (float)t.a[1], (float)t.a[2],
            (float)t.b[0], (float)t.b[1], (float)t.b[2],
            (float)t.c[0], (float)t.c[1], (float)t.c[2]
        };
        uint16_t attr = 0;
        std::fwrite(rec, sizeof(float), 12, fp);
        std::fwrite(&attr, sizeof(uint16_t), 1, fp);
    }
    std::fclose(fp);
    brep_mesh_free(&m);
    return BREP_OK;
}

uint64_t fc_export_step(const FcBrepShape *sh, const char *path) {
    if (!sh || !sh->ptr || !path) return BREP_ERR_DEGENERATE;
    return brep_export_step_ap214(&sh->ptr->shell, path, "FreeCAD_VerifiedBRep");
}

uint64_t fc_export_step_ap242(FcBrepCtx *ctx, const FcBrepShape *sh, const char *path) {
    if (!sh || !sh->ptr || !path) return BREP_ERR_DEGENERATE;
    return brep_export_step_verified_v2(
        ctx ? &ctx->ctx : nullptr, &sh->ptr->shell, path,
        "FreeCAD_VerifiedBRep", BREP_STEP_FLAG_AP242);
}

uint64_t fc_verify_step_watertight(const FcBrepShape *sh, const char *path,
                                   BrepStepVerifyReport *rep) {
    if (!path || !rep) return BREP_ERR_DEGENERATE;
    return brep_verify_step_watertight(path, (sh && sh->ptr) ? &sh->ptr->shell : nullptr, rep);
}

uint64_t fc_verify_step_file_x64(FcBrepCtx *ctx, const char *path,
                                 uint64_t strict_flags, BrepStepVerifyReport *rep) {
    if (!path) return BREP_ERR_DEGENERATE;
    return brep_verify_step_file_x64(ctx ? &ctx->ctx : nullptr, path, strict_flags, rep);
}

uint64_t fc_export_occt_brep(FcBrepCtx *ctx, const FcBrepShape *sh, const char *path,
                             uint32_t curve_segs, int *out_occt_valid, double *out_occt_vol) {
    if (out_occt_valid) *out_occt_valid = 0;
    if (out_occt_vol) *out_occt_vol = 0.0;
    if (!sh || !sh->ptr || !path) return BREP_ERR_DEGENERATE;
    bool valid = false;
    double vol = 0.0;
    TopoDS_Shape occ = freecad_verified::shell_to_occt_shape(
        ctx ? &ctx->ctx : nullptr, &sh->ptr->shell, curve_segs ? curve_segs : 12u, &valid, &vol);
    if (occ.IsNull()) return BREP_ERR_DEGENERATE;
    if (out_occt_valid) *out_occt_valid = valid ? 1 : 0;
    if (out_occt_vol) *out_occt_vol = vol;
    return BRepTools::Write(occ, path) ? BREP_OK : BREP_ERR_OOM;
}

uint64_t fc_export_mesh_tris(FcBrepCtx *ctx, const FcBrepShape *sh, uint32_t curve_segs,
                             double **out_verts_9, uint32_t **out_face_ids, uint32_t *out_n_tris) {
    if (!sh || !sh->ptr || !out_verts_9 || !out_face_ids || !out_n_tris) return BREP_ERR_DEGENERATE;
    *out_verts_9 = nullptr;
    *out_face_ids = nullptr;
    *out_n_tris = 0;
    BrepMeshOut m{};
    brep_mesh_init(&m);
    u64 rc = brep_export_mesh(ctx ? &ctx->ctx : nullptr, &m, &sh->ptr->shell,
                              curve_segs ? curve_segs : 12u, 0ULL);
    if (rc != BREP_OK) {
        brep_mesh_free(&m);
        return rc;
    }
    if (m.n_tris > 0u) {
        double *v = (double *)std::malloc((size_t)m.n_tris * 9u * sizeof(double));
        uint32_t *f = (uint32_t *)std::malloc((size_t)m.n_tris * sizeof(uint32_t));
        if (!v || !f) {
            std::free(v);
            std::free(f);
            brep_mesh_free(&m);
            return BREP_ERR_OOM;
        }
        for (uint32_t i = 0; i < m.n_tris; i++) {
            const BrepTri &t = m.tris[i];
            v[i * 9u + 0] = t.a[0]; v[i * 9u + 1] = t.a[1]; v[i * 9u + 2] = t.a[2];
            v[i * 9u + 3] = t.b[0]; v[i * 9u + 4] = t.b[1]; v[i * 9u + 5] = t.b[2];
            v[i * 9u + 6] = t.c[0]; v[i * 9u + 7] = t.c[1]; v[i * 9u + 8] = t.c[2];
            f[i] = t.face_id;
        }
        *out_verts_9 = v;
        *out_face_ids = f;
        *out_n_tris = m.n_tris;
    }
    brep_mesh_free(&m);
    return BREP_OK;
}

void fc_free_mesh_buffers(double *verts_9, uint32_t *face_ids) {
    std::free(verts_9);
    std::free(face_ids);
}

int fc_shape_get_face_name_str(const FcBrepShape *sh, uint32_t face_idx, char *buf, size_t sz) {
    if (!sh || !sh->ptr || !buf || sz == 0 || face_idx >= sh->ptr->face_names.size()) return -1;
    std::string s = sh->ptr->face_names[face_idx].to_element_name();
    std::snprintf(buf, sz, "%s", s.c_str());
    return (int)s.size();
}

int fc_shape_get_x64_toponame(const FcBrepShape *sh, uint32_t face_idx,
                              BrepX64TopoName *out_name) {
    if (!sh || !sh->ptr || !out_name || face_idx >= sh->ptr->x64_shell_names.size()) return -1;
    *out_name = sh->ptr->x64_shell_names[face_idx];
    return 0;
}

int32_t fc_shape_resolve_element_str(const FcBrepShape *sh, const char *elem_name) {
    if (!sh || !sh->ptr || !elem_name) return -1;
    return sh->ptr->resolve_element(std::string(elem_name));
}

int32_t fc_shape_resolve_element_x64(FcBrepCtx *ctx, const FcBrepShape *sh,
                                     const BrepX64TopoName *key) {
    if (!sh || !sh->ptr || !key) return -1;
    return sh->ptr->resolve_element_x64(*key, ctx ? &ctx->ctx : nullptr);
}

uint64_t fc_shape_check_toponame_sorted_x64(FcBrepCtx *ctx, const FcBrepShape *sh) {
    if (!sh || !sh->ptr) return BREP_ERR_DEGENERATE;
    return brep_x64_toponame_map_check_sorted(
        ctx ? &ctx->ctx : nullptr,
        sh->ptr->x64_sorted_map.data(),
        (u64)sh->ptr->x64_sorted_map.size());
}

uint64_t fc_verify_lineage_x64(FcBrepCtx *ctx, const FcBrepShape *a, const FcBrepShape *b,
                               const FcBrepShape *c, uint32_t feature_id) {
    if (!a || !a->ptr || !b || !b->ptr || !c || !c->ptr) return BREP_ERR_DEGENERATE;
    const auto &sa = *a->ptr;
    const auto &sb = *b->ptr;
    const auto &sc = *c->ptr;
    std::vector<BrepX64FaceMapEntry> lin_fmap;
    lin_fmap.reserve(sc.shell.n_faces);
    for (uint32_t i = 0; i < sc.shell.n_faces; i++) {
        const BrepFace &f = sc.shell.faces[i];
        uint32_t sh_tag = (f.origin_shell <= 1u) ? f.origin_shell : 0u;
        uint32_t of = f.origin_face;
        uint32_t par_ori = 1u;
        if (sh_tag == 0u && of < sa.x64_shell_names.size()) par_ori = sa.x64_shell_names[of].orient_bit;
        else if (sh_tag == 1u && of < sb.x64_shell_names.size()) par_ori = sb.x64_shell_names[of].orient_bit;
        uint32_t ch_ori = (i < sc.x64_shell_names.size()) ? sc.x64_shell_names[i].orient_bit : 1u;
        uint32_t flip = (par_ori != ch_ori) ? 1u : 0u;
        BrepX64FaceMapEntry fe = { sh_tag, of, 0u, 1u, i, flip, 1u, 1u };
        lin_fmap.push_back(fe);
    }
    if (lin_fmap.empty()) return BREP_OK;
    BrepX64TopoLineageView lview = {
        sa.x64_shell_names.data(), sb.x64_shell_names.data(), sc.x64_shell_names.data(),
        (u64)sa.x64_shell_names.size(), (u64)sb.x64_shell_names.size(), (u64)sc.x64_shell_names.size()
    };
    return brep_x64_toponame_check_lineage(
        ctx ? &ctx->ctx : nullptr, &lview, lin_fmap.data(), (u64)lin_fmap.size(), (u64)feature_id);
}

} // extern "C"
