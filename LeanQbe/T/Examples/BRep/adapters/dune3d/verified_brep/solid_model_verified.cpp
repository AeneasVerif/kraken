#include "solid_model_verified.hpp"

#include "canvas/color_palette.hpp"
#include "document/document.hpp"
#include "document/entity/entity.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_bezier2d.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_solid_model_operation.hpp"
#include "logger/logger.hpp"
#include "preferences/preferences.hpp"
#include "util/fs_util.hpp"
#include "util/paths.hpp"
#include "util/step_exporter.hpp"

#include <BRepAdaptor_Surface.hxx>
#include <BRepBuilderAPI_MakeEdge.hxx>
#include <BRepBuilderAPI_MakeFace.hxx>
#include <BRepBuilderAPI_MakeSolid.hxx>
#include <BRepBuilderAPI_MakeVertex.hxx>
#include <BRepBuilderAPI_MakeWire.hxx>
#include <BRepBuilderAPI_Sewing.hxx>
#include <BRepCheck_Analyzer.hxx>
#include <BRepClass_FaceClassifier.hxx>
#include <BRepGProp.hxx>
#include <BRep_Builder.hxx>
#include <GC_MakeArcOfCircle.hxx>
#include <GProp_GProps.hxx>
#include <GeomAPI_PointsToBSpline.hxx>
#include <GeomAPI_ProjectPointOnSurf.hxx>
#include <Geom_BSplineCurve.hxx>
#include <Geom_Circle.hxx>
#include <Geom_ConicalSurface.hxx>
#include <Geom_CylindricalSurface.hxx>
#include <Geom_Plane.hxx>
#include <Geom_SphericalSurface.hxx>
#include <Geom_ToroidalSurface.hxx>
#include <Geom_TrimmedCurve.hxx>
#include <ShapeFix_Face.hxx>
#include <ShapeFix_Solid.hxx>
#include <TColgp_Array1OfPnt.hxx>
#include <TopExp_Explorer.hxx>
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
#include <gp_Pnt.hxx>
#include <gp_Vec.hxx>

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <limits>
#include <sstream>
#include <unordered_map>

namespace dune3d {

namespace {

std::atomic<uint64_t> g_total_verified_x64_calls{0};

uint32_t nf_deg(BrepNfKind k)
{
    if (k == BREP_NF_Q)
        return 1;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3)
        return 2;
    return 4;
}

/* Convert double CAD coordinate to a clean exact rational (eliminating SolveSpace ~1e-15 solver noise) */
void set_coord_rat(BrepBigRat *r, double v)
{
    br_init(r);
    if (std::abs(v) < 1e-12) {
        br_set_i64(r, 0, 1);
        return;
    }
    double rv = std::round(v);
    if (std::abs(v - rv) < 1e-10 && std::abs(rv) < 1e9) {
        br_set_i64(r, (i64)std::llround(rv), 1);
        return;
    }
    double scaled = v * 1000000.0;
    double rscaled = std::round(scaled);
    if (std::abs(scaled - rscaled) < 1e-5 && std::abs(rscaled) < 1e14) {
        br_set_i64(r, (i64)std::llround(rscaled), 1000000);
        return;
    }
    br_set_double_exact(r, v);
}

void set_coord_nfe(BrepNfElem *e, u32 deg, double v)
{
    BrepBigRat r{};
    set_coord_rat(&r, v);
    nfe_set_rat(e, deg, &r);
    br_clear(&r);
}

u64 op_to_brep(IGroupSolidModel::Operation op)
{
    switch (op) {
    case IGroupSolidModel::Operation::UNION:
        return BREP_OP_UNION;
    case IGroupSolidModel::Operation::INTERSECTION:
        return BREP_OP_INTERSECTION;
    case IGroupSolidModel::Operation::DIFFERENCE:
        return BREP_OP_DIFFERENCE;
    }
    return BREP_OP_UNION;
}

void copy_shell_identity(BrepShell *dst, const BrepShell *src)
{
    BrepNfElem rot[3][3] = {};
    uint32_t deg = nf_deg(src->nf.kind);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) {
            nfe_init(&rot[r][c], deg);
            nfe_set_i64(&rot[r][c], deg, (r == c) ? 1 : 0, 1);
        }
    BrepVec3Nf tr{};
    nfe_init(&tr.x, deg);
    nfe_init(&tr.y, deg);
    nfe_init(&tr.z, deg);
    nfe_set_i64(&tr.x, deg, 0, 1);
    nfe_set_i64(&tr.y, deg, 0, 1);
    nfe_set_i64(&tr.z, deg, 0, 1);
    brep_shell_transform_nf(dst, src, src->nf.kind, rot, &tr);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
}

/*
 * Build an EXACT orthogonal 3x3 matrix R in SO(3, Q) (R^T R == I identically!)
 * mapping local (u, v, w) -> world (wu, wv, wn), plus exact translation `origin`.
 */
bool build_exact_rigid_frame_q(const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
                               const glm::dvec3 &origin, BrepNfElem rot[3][3], BrepVec3Nf &tr, bool &is_identity)
{
    is_identity = false;
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_init(&rot[r][c], 1);
    nfe_init(&tr.x, 1);
    nfe_init(&tr.y, 1);
    nfe_init(&tr.z, 1);

    set_coord_nfe(&tr.x, 1, origin.x);
    set_coord_nfe(&tr.y, 1, origin.y);
    set_coord_nfe(&tr.z, 1, origin.z);

    /* Fast path: exact signed axis permutation (covers XY, YZ, ZX, flipped planes!) */
    glm::dvec3 cols[3] = {wu, wv, wn};
    int perm[3][3] = {};
    bool is_signed_perm = true;
    for (int c = 0; c < 3; c++) {
        int nz = 0;
        for (int r = 0; r < 3; r++) {
            double v = cols[c][r];
            if (std::abs(v) < 1e-11) {
                perm[r][c] = 0;
            }
            else if (std::abs(std::abs(v) - 1.0) < 1e-11) {
                perm[r][c] = (v > 0.0) ? 1 : -1;
                nz++;
            }
            else {
                is_signed_perm = false;
                break;
            }
        }
        if (nz != 1)
            is_signed_perm = false;
    }

    if (is_signed_perm) {
        int det = perm[0][0] * (perm[1][1] * perm[2][2] - perm[1][2] * perm[2][1])
                  - perm[0][1] * (perm[1][0] * perm[2][2] - perm[1][2] * perm[2][0])
                  + perm[0][2] * (perm[1][0] * perm[2][1] - perm[1][1] * perm[2][0]);
        if (det == 1) {
            bool id_rot = true;
            for (int r = 0; r < 3; r++)
                for (int c = 0; c < 3; c++) {
                    nfe_set_i64(&rot[r][c], 1, perm[r][c], 1);
                    if (perm[r][c] != (r == c ? 1 : 0))
                        id_rot = false;
                }
            if (id_rot && std::abs(origin.x) < 1e-12 && std::abs(origin.y) < 1e-12 && std::abs(origin.z) < 1e-12)
                is_identity = true;
            return true;
        }
    }

    /* General 3D orientation: exact Euler-Rodrigues rational SO(3, Q) from quantized quaternion! */
    glm::dmat3 m(wu, wv, wn);
    if (glm::determinant(m) < 0.0)
        return false;
    glm::dquat q = glm::normalize(glm::quat_cast(m));
    const double S = 1048576.0; /* 2^20 -> <1e-6 rad accuracy, exact R^T R == I over Q! */
    i64 w = (i64)std::llround(q.w * S);
    i64 x = (i64)std::llround(q.x * S);
    i64 y = (i64)std::llround(q.y * S);
    i64 z = (i64)std::llround(q.z * S);
    i64 norm2 = w * w + x * x + y * y + z * z;
    if (norm2 <= 0)
        return false;

    i64 num[3][3] = {
            {w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)},
            {2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)},
            {2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z},
    };
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_set_i64(&rot[r][c], 1, num[r][c], norm2);
    return true;
}

void clear_rigid_frame(BrepNfElem rot[3][3], BrepVec3Nf &tr)
{
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
}

/* Verify 2-manifold sheet topology via live kernel-verified x86-64 `leanqbe_brep_check_sheet_topo`! */
bool verify_shell_sheets_x64(BrepCtx &ctx, const BrepShell &sh)
{
    if (sh.n_sheets == 0 || sh.n_faces == 0 || sh.n_hes == 0)
        return false;
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0; s < sh.n_sheets; s++) {
        std::vector<u32> he_loc(sh.n_hes, UINT32_MAX);
        std::vector<u32> tv_loc(sh.n_tverts ? sh.n_tverts : 1u, UINT32_MAX);
        std::vector<u32> te_loc(sh.n_tedges ? sh.n_tedges : 1u, UINT32_MAX);
        std::vector<u32> fa_loc(sh.n_faces ? sh.n_faces : 1u, UINT32_MAX);

        u32 n_he_s = 0, l_tv = 0, l_te = 0, l_fa = 0;
        for (u32 h = 0; h < sh.n_hes; h++) {
            u32 fi = sh.hes[h].face_id;
            if (fi >= sh.n_faces || sh.faces[fi].sheet_id != s)
                continue;
            he_loc[h] = n_he_s++;
            if (fa_loc[fi] == UINT32_MAX)
                fa_loc[fi] = l_fa++;
            u32 stv = sh.hes[h].src_topo_vert;
            if (stv < sh.n_tverts && tv_loc[stv] == UINT32_MAX)
                tv_loc[stv] = l_tv++;
            u32 dtv = sh.hes[h].dst_topo_vert;
            if (dtv < sh.n_tverts && tv_loc[dtv] == UINT32_MAX)
                tv_loc[dtv] = l_tv++;
            u32 te = sh.hes[h].topo_edge_id;
            if (te < sh.n_tedges && te_loc[te] == UINT32_MAX)
                te_loc[te] = l_te++;
        }
        if (n_he_s == 0)
            return false;
        std::vector<BrepX64HalfEdge> shes(n_he_s);
        for (u32 h = 0; h < sh.n_hes; h++) {
            u32 lh = he_loc[h];
            if (lh == UINT32_MAX)
                continue;
            const BrepHalfEdge &src = sh.hes[h];
            shes[lh] = BrepX64HalfEdge{
                    (src.src_topo_vert < sh.n_tverts) ? tv_loc[src.src_topo_vert] : UINT32_MAX,
                    (src.dst_topo_vert < sh.n_tverts) ? tv_loc[src.dst_topo_vert] : UINT32_MAX,
                    src.src_geom_vert,
                    src.dst_geom_vert,
                    (src.topo_edge_id < sh.n_tedges) ? te_loc[src.topo_edge_id] : UINT32_MAX,
                    src.geom_curve_id,
                    (src.face_id < sh.n_faces) ? fa_loc[src.face_id] : UINT32_MAX,
                    (src.twin_he < sh.n_hes) ? he_loc[src.twin_he] : UINT32_MAX,
                    (src.next_he < sh.n_hes) ? he_loc[src.next_he] : UINT32_MAX,
                    (src.prev_he < sh.n_hes) ? he_loc[src.prev_he] : UINT32_MAX,
                    src.is_pole ? 1u : 0u,
                    0u,
            };
        }
        u64 rc = leanqbe_brep_check_sheet_topo(shes.data(), (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa,
                                               (u64)sh.sheets[s].n_hole_rings);
        brep_x64_stats_record(&ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (rc != BREP_OK)
            return false;
    }
    return true;
#else
    (void)ctx;
    return true;
#endif
}

/* ---- 2D Contour Extraction & Even-Odd Nesting for GroupExtrude ---- */

struct Loop2D {
    bool is_circle = false;
    glm::dvec2 center{0, 0};
    double radius = 0.0;
    std::vector<glm::dvec2> pts; /* CCW simple polygon when !is_circle */
    int depth = 0;
};

double poly_signed_area(const std::vector<glm::dvec2> &pts)
{
    double a = 0.0;
    size_t n = pts.size();
    for (size_t i = 0; i < n; i++) {
        const auto &p = pts[i];
        const auto &q = pts[(i + 1) % n];
        a += p.x * q.y - q.x * p.y;
    }
    return 0.5 * a;
}

bool segs_proper_intersect(const glm::dvec2 &a, const glm::dvec2 &b, const glm::dvec2 &c, const glm::dvec2 &d)
{
    auto cross2 = [](const glm::dvec2 &u, const glm::dvec2 &v) { return u.x * v.y - u.y * v.x; };
    double d1 = cross2(d - c, a - c);
    double d2 = cross2(d - c, b - c);
    double d3 = cross2(b - a, c - a);
    double d4 = cross2(b - a, d - a);
    const double eps = 1e-9;
    return ((d1 > eps && d2 < -eps) || (d1 < -eps && d2 > eps))
           && ((d3 > eps && d4 < -eps) || (d3 < -eps && d4 > eps));
}

bool poly_is_self_intersecting(const std::vector<glm::dvec2> &pts)
{
    size_t n = pts.size();
    if (n < 4)
        return false;
    for (size_t i = 0; i < n; i++) {
        size_t i2 = (i + 1) % n;
        for (size_t j = i + 2; j < n; j++) {
            if (i == 0 && j == n - 1)
                continue;
            size_t j2 = (j + 1) % n;
            if (segs_proper_intersect(pts[i], pts[i2], pts[j], pts[j2]))
                return true;
        }
    }
    return false;
}

bool point_in_poly2d(const glm::dvec2 &p, const std::vector<glm::dvec2> &pts)
{
    bool inside = false;
    size_t n = pts.size();
    for (size_t i = 0, j = n - 1; i < n; j = i++) {
        const auto &pi = pts[i];
        const auto &pj = pts[j];
        if (((pi.y > p.y) != (pj.y > p.y)) && (p.x < (pj.x - pi.x) * (p.y - pi.y) / (pj.y - pi.y) + pi.x))
            inside = !inside;
    }
    return inside;
}

bool point_in_loop2d(const glm::dvec2 &p, const Loop2D &lp)
{
    if (lp.is_circle) {
        return glm::length(p - lp.center) < lp.radius - 1e-7;
    }
    return point_in_poly2d(p, lp.pts);
}

glm::dvec2 loop_sample_point(const Loop2D &lp)
{
    if (lp.is_circle)
        return lp.center + glm::dvec2(lp.radius, 0.0);
    return lp.pts.front();
}

bool is_axis_aligned_rect(const std::vector<glm::dvec2> &pts, double &x0, double &y0, double &x1, double &y1)
{
    if (pts.size() != 4)
        return false;
    x0 = x1 = pts[0].x;
    y0 = y1 = pts[0].y;
    for (const auto &p : pts) {
        x0 = std::min(x0, p.x);
        x1 = std::max(x1, p.x);
        y0 = std::min(y0, p.y);
        y1 = std::max(y1, p.y);
    }
    if (x1 - x0 < 1e-9 || y1 - y0 < 1e-9)
        return false;
    const double eps = 1e-9;
    for (size_t i = 0; i < 4; i++) {
        const auto &a = pts[i];
        const auto &b = pts[(i + 1) % 4];
        bool horiz = std::abs(a.y - b.y) < eps;
        bool vert = std::abs(a.x - b.x) < eps;
        if (!horiz && !vert)
            return false;
    }
    return true;
}

bool build_loop_extrusion_local(const Loop2D &lp, double z0, double z1, BrepShell &out_sh)
{
    if (z1 <= z0 + 1e-9)
        return false;
    if (lp.is_circle) {
        BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{}, c1{}, s0{};
        set_coord_nfe(&ncx, 1, lp.center.x);
        set_coord_nfe(&ncy, 1, lp.center.y);
        set_coord_nfe(&nz0, 1, z0);
        set_coord_nfe(&nz1, 1, z1);
        set_coord_nfe(&nr, 1, lp.radius);
        nfe_set_i64(&c1, 1, 1, 1);
        nfe_set_i64(&s0, 1, 0, 1);
        u64 rc = brep_make_cyl_z_nf(&out_sh, BREP_NF_Q, ncx, ncy, nz0, nz1, nr, c1, s0);
        nfe_clear(&ncx);
        nfe_clear(&ncy);
        nfe_clear(&nz0);
        nfe_clear(&nz1);
        nfe_clear(&nr);
        nfe_clear(&c1);
        nfe_clear(&s0);
        return rc == BREP_OK;
    }

    double x0, y0, x1, y1;
    if (is_axis_aligned_rect(lp.pts, x0, y0, x1, y1)) {
        BrepBigRat rx0{}, ry0{}, rz0{}, rx1{}, ry1{}, rz1{};
        set_coord_rat(&rx0, x0);
        set_coord_rat(&ry0, y0);
        set_coord_rat(&rz0, z0);
        set_coord_rat(&rx1, x1);
        set_coord_rat(&ry1, y1);
        set_coord_rat(&rz1, z1);
        u64 rc = brep_make_box_rat(&out_sh, rx0, ry0, rz0, rx1, ry1, rz1);
        br_clear(&rx0);
        br_clear(&ry0);
        br_clear(&rz0);
        br_clear(&rx1);
        br_clear(&ry1);
        br_clear(&rz1);
        return rc == BREP_OK;
    }

    u32 nv = (u32)lp.pts.size();
    std::vector<BrepBigRat> xs(nv), ys(nv);
    for (u32 i = 0; i < nv; i++) {
        set_coord_rat(&xs[i], lp.pts[i].x);
        set_coord_rat(&ys[i], lp.pts[i].y);
    }
    BrepBigRat rz0{}, rz1{};
    set_coord_rat(&rz0, z0);
    set_coord_rat(&rz1, z1);
    u64 rc = brep_make_extruded_poly_z_rat(&out_sh, xs.data(), ys.data(), nv, rz0, rz1);
    for (u32 i = 0; i < nv; i++) {
        br_clear(&xs[i]);
        br_clear(&ys[i]);
    }
    br_clear(&rz0);
    br_clear(&rz1);
    return rc == BREP_OK;
}

bool transform_shell_to_world(const BrepShell &local_sh, const BrepNfElem rot[3][3], const BrepVec3Nf &tr,
                              bool is_identity, BrepShell &world_sh)
{
    if (is_identity) {
        copy_shell_identity(&world_sh, &local_sh);
        return world_sh.n_faces > 0;
    }
    u64 rc = brep_shell_transform_nf(&world_sh, &local_sh, BREP_NF_Q, rot, &tr);
    return rc == BREP_OK && world_sh.n_faces > 0;
}

/* Exact quantized vertex key for topological watertightness verification on dune3d::face::Faces */
struct QVertKey {
    int64_t x, y, z;
    bool operator==(const QVertKey &o) const
    {
        return x == o.x && y == o.y && z == o.z;
    }
};
struct QVertHash {
    size_t operator()(const QVertKey &k) const
    {
        return ((size_t)k.x * 73856093ULL) ^ ((size_t)k.y * 19349663ULL) ^ ((size_t)k.z * 83492791ULL);
    }
};
struct DirEdgeKey {
    uint64_t a, b;
    bool operator==(const DirEdgeKey &o) const
    {
        return a == o.a && b == o.b;
    }
};
struct DirEdgeHash {
    size_t operator()(const DirEdgeKey &k) const
    {
        return (size_t)(k.a * 2654435761ULL ^ (k.b + 0x9e3779b97f4a7c15ULL));
    }
};

glm::dvec3 nfv3_to_dvec3(const BrepNumField &nf, const BrepVec3Nf &v)
{
    return {nfe_to_double(&nf, &v.x), nfe_to_double(&nf, &v.y), nfe_to_double(&nf, &v.z)};
}

glm::dvec3 expected_outward_normal(const BrepNumField &nf, const BrepSurf &s, i32 face_orient, const glm::dvec3 &p)
{
    const double sgn = (double)(s.orient * face_orient);
    const glm::dvec3 o = nfv3_to_dvec3(nf, s.origin);
    const glm::dvec3 ax = glm::normalize(nfv3_to_dvec3(nf, s.axis));
    switch (s.kind) {
    case BREP_SURF_PLANE:
        return sgn * ax;
    case BREP_SURF_CYLINDER: {
        glm::dvec3 d = p - o;
        glm::dvec3 rad = d - glm::dot(d, ax) * ax;
        double l = glm::length(rad);
        return (l > 1e-12) ? (sgn * (rad / l)) : ax;
    }
    case BREP_SURF_SPHERE: {
        glm::dvec3 d = p - o;
        double l = glm::length(d);
        return (l > 1e-12) ? (sgn * (d / l)) : ax;
    }
    case BREP_SURF_CONE: {
        double k = nfe_to_double(&nf, &s.r_major);
        glm::dvec3 d = p - o;
        double da = glm::dot(d, ax);
        glm::dvec3 rad = d - da * ax;
        glm::dvec3 g = rad - (k * k * da) * ax;
        double l = glm::length(g);
        return (l > 1e-12) ? (sgn * (g / l)) : ax;
    }
    case BREP_SURF_TORUS: {
        double R = nfe_to_double(&nf, &s.r_major);
        glm::dvec3 d = p - o;
        double da = glm::dot(d, ax);
        glm::dvec3 rad = d - da * ax;
        double rl = glm::length(rad);
        if (rl > 1e-12) {
            glm::dvec3 ring = o + R * (rad / rl);
            glm::dvec3 g = p - ring;
            double gl = glm::length(g);
            if (gl > 1e-12)
                return sgn * (g / gl);
        }
        return sgn * ax;
    }
    default:
        return sgn * ax;
    }
}

bool pts_are_collinear(const gp_Pnt &a, const gp_Pnt &b, const double *pts_xyz, u32 n_pts)
{
    gp_Vec ab(a, b);
    double len = ab.Magnitude();
    if (len < 1e-12)
        return true;
    gp_Dir dir(ab);
    for (u32 k = 1; k + 1 < n_pts; k++) {
        gp_Pnt pk(pts_xyz[3 * k], pts_xyz[3 * k + 1], pts_xyz[3 * k + 2]);
        gp_Vec ap(a, pk);
        double dist = ap.Crossed(gp_Vec(dir)).Magnitude();
        if (dist > 1e-6)
            return false;
    }
    return true;
}

} // namespace

SolidModelVerified::SolidModelVerified() = default;

SolidModelVerified::~SolidModelVerified()
{
    if (m_has_shell)
        brep_shell_free(&m_shell);
    if (m_has_acc)
        brep_shell_free(&m_shell_acc);
}

uint64_t SolidModelVerified::total_verified_x64_calls()
{
    return g_total_verified_x64_calls.load();
}

void SolidModelVerified::reset_total_verified_x64_calls()
{
    g_total_verified_x64_calls.store(0);
}

const TopoDS_Shape &SolidModelVerified::get_occ_shape() const
{
    if (!m_occ_shape_built) {
        if (m_has_shell && m_shell.n_faces > 0)
            m_occ_shape = brep_shell_to_occ(m_shell);
        else if (m_has_acc && m_shell_acc.n_faces > 0)
            m_occ_shape = get_occ_shape_acc();
        m_occ_shape_built = true;
    }
    return m_occ_shape;
}

const TopoDS_Shape &SolidModelVerified::get_occ_shape_acc() const
{
    if (!m_occ_shape_acc_built) {
        if (m_has_acc && m_shell_acc.n_faces > 0)
            m_occ_shape_acc = brep_shell_to_occ(m_shell_acc);
        m_occ_shape_acc_built = true;
    }
    return m_occ_shape_acc;
}

/* ============================================================================
 * Lazy Exact Analytical BrepShell -> OCCT TopoDS_Shape Interop Bridge
 * ============================================================================ */
TopoDS_Shape SolidModelVerified::brep_shell_to_occ(const BrepShell &sh)
{
    if (sh.n_faces == 0 || sh.n_gverts == 0 || sh.n_hes == 0)
        return TopoDS_Shape();

    /* 1. One unique TopoDS_Vertex per canonical GeomVert (0-epsilon shared vertices) */
    std::vector<TopoDS_Vertex> v_occ(sh.n_gverts);
    for (u32 i = 0; i < sh.n_gverts; i++) {
        v_occ[i] = BRepBuilderAPI_MakeVertex(gp_Pnt(sh.gverts[i].dx, sh.gverts[i].dy, sh.gverts[i].dz)).Vertex();
    }

    /* 2. One unique TopoDS_Edge per non-pole canonical GeomCurve */
    std::vector<TopoDS_Edge> e_occ(sh.n_gcurves);
    std::vector<bool> e_valid(sh.n_gcurves, false);
    for (u32 i = 0; i < sh.n_gcurves; i++) {
        const BrepGeomCurve &gc = sh.gcurves[i];
        if (gc.is_pole || gc.v_start >= sh.n_gverts || gc.v_end >= sh.n_gverts)
            continue;
        gp_Pnt pa(sh.gverts[gc.v_start].dx, sh.gverts[gc.v_start].dy, sh.gverts[gc.v_start].dz);
        gp_Pnt pb(sh.gverts[gc.v_end].dx, sh.gverts[gc.v_end].dy, sh.gverts[gc.v_end].dz);
        const TopoDS_Vertex &va = v_occ[gc.v_start];
        const TopoDS_Vertex &vb = v_occ[gc.v_end];

        try {
            if (gc.n_pts <= 2u || pts_are_collinear(pa, pb, gc.pts_xyz, gc.n_pts)) {
                if (pa.Distance(pb) < 1e-9)
                    continue;
                BRepBuilderAPI_MakeEdge me(va, vb);
                if (me.IsDone()) {
                    e_occ[i] = me.Edge();
                    e_valid[i] = true;
                }
            }
            else {
                /* Try exact analytical circular arc via 3 points (p_start, p_mid, p_end) */
                bool built_circle = false;
                u32 mid_idx = gc.n_pts / 2u;
                gp_Pnt pm(gc.pts_xyz[3 * mid_idx], gc.pts_xyz[3 * mid_idx + 1], gc.pts_xyz[3 * mid_idx + 2]);
                if (pa.Distance(pb) > 1e-9 && pa.Distance(pm) > 1e-9 && pb.Distance(pm) > 1e-9) {
                    GC_MakeArcOfCircle mk_arc(pa, pm, pb);
                    if (mk_arc.IsDone()) {
                        Handle(Geom_TrimmedCurve) tc = mk_arc.Value();
                        Handle(Geom_Circle) gc_circ = Handle(Geom_Circle)::DownCast(tc->BasisCurve());
                        if (!gc_circ.IsNull()) {
                            const gp_Circ circ = gc_circ->Circ();
                            const gp_Ax1 ax = circ.Axis();
                            const double R = circ.Radius();
                            bool all_on_circle = true;
                            for (u32 k = 0; k < gc.n_pts; k++) {
                                gp_Pnt pk(gc.pts_xyz[3 * k], gc.pts_xyz[3 * k + 1], gc.pts_xyz[3 * k + 2]);
                                gp_Vec d(circ.Location(), pk);
                                double axial = std::abs(d.Dot(gp_Vec(ax.Direction())));
                                double radial = (d - axial * gp_Vec(ax.Direction())).Magnitude();
                                if (axial > 1e-4 || std::abs(radial - R) > 1e-4) {
                                    all_on_circle = false;
                                    break;
                                }
                            }
                            if (all_on_circle) {
                                BRepBuilderAPI_MakeEdge me(tc, va, vb);
                                if (me.IsDone()) {
                                    e_occ[i] = me.Edge();
                                    e_valid[i] = true;
                                    built_circle = true;
                                }
                            }
                        }
                    }
                }
                if (!built_circle) {
                    /* General smooth intersection curve -> BSpline through exact sampled polyline */
                    TColgp_Array1OfPnt pts(1, (Standard_Integer)gc.n_pts);
                    pts.SetValue(1, pa);
                    for (u32 k = 1; k + 1 < gc.n_pts; k++) {
                        pts.SetValue((Standard_Integer)k + 1,
                                     gp_Pnt(gc.pts_xyz[3 * k], gc.pts_xyz[3 * k + 1], gc.pts_xyz[3 * k + 2]));
                    }
                    pts.SetValue((Standard_Integer)gc.n_pts, pb);
                    GeomAPI_PointsToBSpline approx(pts, 3, 8, GeomAbs_C2, 1e-5);
                    if (approx.IsDone()) {
                        BRepBuilderAPI_MakeEdge me(approx.Curve(), va, vb);
                        if (me.IsDone()) {
                            e_occ[i] = me.Edge();
                            e_valid[i] = true;
                        }
                    }
                }
            }
        }
        catch (...) {
            e_valid[i] = false;
        }
    }

    /* 3. Build analytical TopoDS_Face for each BrepFace, grouped by BrepSheet */
    std::vector<std::vector<TopoDS_Face>> sheet_faces(sh.n_sheets ? sh.n_sheets : 1u);
    std::vector<uint8_t> he_vis(sh.n_hes, 0);

    for (u32 fi = 0; fi < sh.n_faces; fi++) {
        const BrepFace &f = sh.faces[fi];
        const BrepSurf &s = sh.surfs[f.surf_id];
        const glm::dvec3 o = nfv3_to_dvec3(sh.nf, s.origin);
        const glm::dvec3 e1 = nfv3_to_dvec3(sh.nf, s.e1);
        const glm::dvec3 e2 = nfv3_to_dvec3(sh.nf, s.e2);
        const glm::dvec3 ax_raw = nfv3_to_dvec3(sh.nf, s.axis);
        const glm::dvec3 wit3 = nfv3_to_dvec3(sh.nf, f.wit_pt3);
        const glm::dvec3 exp_n = expected_outward_normal(sh.nf, s, f.orient, wit3);

        if (glm::length(ax_raw) < 1e-12 || glm::length(e1) < 1e-12)
            continue;
        glm::dvec3 ax = glm::normalize(ax_raw);
        glm::dvec3 u1 = glm::normalize(e1);
        glm::dvec3 u2 = (glm::length(e2) > 1e-12) ? glm::normalize(e2) : glm::normalize(glm::cross(ax, u1));

        Handle(Geom_Surface) gsurf;
        if (s.kind == BREP_SURF_PLANE) {
            glm::dvec3 pn = glm::normalize(exp_n);
            glm::dvec3 px = u1 - glm::dot(u1, pn) * pn;
            if (glm::length(px) < 1e-9) {
                glm::dvec3 ref = (std::abs(pn.x) < 0.9) ? glm::dvec3(1, 0, 0) : glm::dvec3(0, 1, 0);
                px = glm::cross(pn, ref);
            }
            px = glm::normalize(px);
            gp_Ax3 ax3(gp_Pnt(o.x, o.y, o.z), gp_Dir(pn.x, pn.y, pn.z), gp_Dir(px.x, px.y, px.z));
            gsurf = new Geom_Plane(ax3);
        }
        else {
            /* Rotate periodic surface X-ref by -45 deg (u1 - u2) so 90-deg quadrant stays away from U=0/2pi seam! */
            glm::dvec3 ax_dir = ax;
            if (glm::dot(glm::cross(u1, u2), ax_dir) < 0.0)
                ax_dir = -ax_dir;
            glm::dvec3 xref = u1 - u2;
            xref -= glm::dot(xref, ax_dir) * ax_dir;
            if (glm::length(xref) < 1e-9)
                xref = u1;
            xref = glm::normalize(xref);
            gp_Ax3 ax3(gp_Pnt(o.x, o.y, o.z), gp_Dir(ax_dir.x, ax_dir.y, ax_dir.z),
                       gp_Dir(xref.x, xref.y, xref.z));
            if (s.kind == BREP_SURF_CYLINDER) {
                gsurf = new Geom_CylindricalSurface(ax3, nfe_to_double(&sh.nf, &s.r_major));
            }
            else if (s.kind == BREP_SURF_SPHERE) {
                gsurf = new Geom_SphericalSurface(ax3, nfe_to_double(&sh.nf, &s.r_major));
            }
            else if (s.kind == BREP_SURF_CONE) {
                double ang = std::atan(nfe_to_double(&sh.nf, &s.r_major));
                gsurf = new Geom_ConicalSurface(ax3, ang, 0.0);
            }
            else if (s.kind == BREP_SURF_TORUS) {
                gsurf = new Geom_ToroidalSurface(ax3, nfe_to_double(&sh.nf, &s.r_major),
                                                 nfe_to_double(&sh.nf, &s.r_minor));
            }
            else {
                continue;
            }
        }

        /* Extract outer wire and hole wires from sh.hes */
        std::vector<TopoDS_Wire> outer_wires;
        std::vector<TopoDS_Wire> hole_wires;
        for (u32 h = 0; h < sh.n_hes; h++) {
            if (he_vis[h] || sh.hes[h].face_id != fi)
                continue;
            bool is_hole = (sh.hes[h].loop_idx > 0u);
            BRepBuilderAPI_MakeWire mw;
            u32 cur = h, guard = 0;
            u32 added = 0;
            while (!he_vis[cur] && guard++ <= sh.n_hes) {
                he_vis[cur] = 1;
                u32 gcid = sh.hes[cur].geom_curve_id;
                if (gcid < sh.n_gcurves && e_valid[gcid]) {
                    const BrepGeomCurve &gc = sh.gcurves[gcid];
                    bool fwd = (sh.hes[cur].src_geom_vert == gc.v_start && sh.hes[cur].dst_geom_vert == gc.v_end);
                    TopoDS_Edge ed = e_occ[gcid];
                    ed.Orientation(fwd ? TopAbs_FORWARD : TopAbs_REVERSED);
                    mw.Add(ed);
                    added++;
                }
                cur = sh.hes[cur].next_he;
                if (cur == h)
                    break;
            }
            if (added > 0 && mw.IsDone()) {
                if (is_hole)
                    hole_wires.push_back(mw.Wire());
                else
                    outer_wires.push_back(mw.Wire());
            }
        }
        if (outer_wires.empty())
            continue;

        try {
            TopoDS_Wire ow = outer_wires.front();
            BRepBuilderAPI_MakeFace mf(gsurf, ow, /*Inside=*/true);
            if (!mf.IsDone())
                continue;
            TopoDS_Face face = mf.Face();

            /* Validate outer wire trim domain using the exact interior witness f.wit_pt3! */
            gp_Pnt wp(wit3.x, wit3.y, wit3.z);
            {
                ShapeFix_Face sff(face);
                sff.FixOrientation();
                sff.Perform();
                face = sff.Face();
                BRepClass_FaceClassifier fc(face, wp, 1e-4);
                if (fc.State() == TopAbs_OUT) {
                    BRepBuilderAPI_MakeFace mf2(gsurf, TopoDS::Wire(ow.Reversed()), true);
                    if (mf2.IsDone()) {
                        face = mf2.Face();
                        ShapeFix_Face sff2(face);
                        sff2.Perform();
                        face = sff2.Face();
                    }
                }
            }

            /* Add hole wires and let ShapeFix_Face enforce proper inner orientation */
            if (!hole_wires.empty()) {
                BRepBuilderAPI_MakeFace mf_holes(face);
                for (const auto &hw : hole_wires) {
                    mf_holes.Add(hw);
                }
                if (mf_holes.IsDone()) {
                    face = mf_holes.Face();
                    ShapeFix_Face sff(face);
                    sff.FixOrientation();
                    sff.Perform();
                    face = sff.Face();
                }
            }

            /* Ensure face outward normal matches BrepFace outward normal at f.wit_pt3 */
            {
                GeomAPI_ProjectPointOnSurf proj(wp, gsurf);
                if (proj.NbPoints() > 0) {
                    Standard_Real u = 0.0, v = 0.0;
                    proj.LowerDistanceParameters(u, v);
                    gp_Pnt sp;
                    gp_Vec du, dv;
                    gsurf->D1(u, v, sp, du, dv);
                    gp_Vec n_occt = du.Crossed(dv);
                    if (face.Orientation() == TopAbs_REVERSED)
                        n_occt.Reverse();
                    if (n_occt.Magnitude() > 1e-12) {
                        double dot = n_occt.X() * exp_n.x + n_occt.Y() * exp_n.y + n_occt.Z() * exp_n.z;
                        if (dot < 0.0)
                            face.Reverse();
                    }
                }
            }

            u32 sid = (f.sheet_id < sheet_faces.size()) ? f.sheet_id : 0u;
            sheet_faces[sid].push_back(face);
        }
        catch (...) {
        }
    }

    /* 4. Sew each sheet into a watertight TopoDS_Shell -> TopoDS_Solid */
    std::vector<TopoDS_Shell> outer_shells;
    std::vector<TopoDS_Shell> cavity_shells;
    for (u32 s = 0; s < sheet_faces.size(); s++) {
        if (sheet_faces[s].empty())
            continue;
        try {
            BRepBuilderAPI_Sewing sew(1e-4);
            for (const auto &fc : sheet_faces[s])
                sew.Add(fc);
            sew.Perform();
            TopoDS_Shape sewed = sew.SewedShape();
            TopExp_Explorer ex(sewed, TopAbs_SHELL);
            while (ex.More()) {
                TopoDS_Shell sh_occ = TopoDS::Shell(ex.Current());
                if (s < sh.n_sheets && sh.sheets[s].is_cavity)
                    cavity_shells.push_back(sh_occ);
                else
                    outer_shells.push_back(sh_occ);
                ex.Next();
            }
        }
        catch (...) {
        }
    }

    if (outer_shells.empty())
        return TopoDS_Shape();

    if (outer_shells.size() == 1) {
        try {
            BRepBuilderAPI_MakeSolid ms(outer_shells[0]);
            for (const auto &cav : cavity_shells)
                ms.Add(cav);
            if (ms.IsDone()) {
                TopoDS_Solid solid = ms.Solid();
                ShapeFix_Solid sfs(solid);
                sfs.Perform();
                TopoDS_Shape res = sfs.Solid();
                GProp_GProps props;
                BRepGProp::VolumeProperties(res, props);
                if (props.Mass() < 0.0)
                    res.Reverse();
                return res;
            }
        }
        catch (...) {
        }
        return outer_shells[0];
    }

    BRep_Builder builder;
    TopoDS_Compound comp;
    builder.MakeCompound(comp);
    for (const auto &os : outer_shells) {
        try {
            BRepBuilderAPI_MakeSolid ms(os);
            if (ms.IsDone()) {
                TopoDS_Solid solid = ms.Solid();
                ShapeFix_Solid sfs(solid);
                sfs.Perform();
                TopoDS_Shape res = sfs.Solid();
                GProp_GProps props;
                BRepGProp::VolumeProperties(res, props);
                if (props.Mass() < 0.0)
                    res.Reverse();
                builder.Add(comp, res);
            }
            else {
                builder.Add(comp, os);
            }
        }
        catch (...) {
            builder.Add(comp, os);
        }
    }
    return comp;
}

/* ============================================================================
 * Live Dune 3D Document Feature Builders
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_extrude(
        const Document &doc, GroupExtrude &group, const glm::dvec3 &offset, const glm::dvec3 &dvec,
        std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    if (glm::length(dvec) < 1e-6) {
        fallback_reason = "zero length extrusion vector";
        return nullptr;
    }

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());

    const glm::dvec3 ddir = glm::normalize(dvec);
    if (std::abs(glm::dot(ddir, wn)) < 1.0 - 1e-6) {
        fallback_reason = "oblique extrusion vector";
        return nullptr;
    }

    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) {
        fallback_reason = "no closed sketch paths";
        return nullptr;
    }

    const double off_u = glm::dot(offset, wu);
    const double off_v = glm::dot(offset, wv);
    const double off_z = glm::dot(offset, wn);
    const double dz = glm::dot(dvec, wn);
    const double z0 = std::min(off_z, off_z + dz);
    const double z1 = std::max(off_z, off_z + dz);
    if (z1 - z0 < 1e-6) {
        fallback_reason = "degenerate axial span";
        return nullptr;
    }

    std::vector<Loop2D> loops;
    for (const auto &path : paths.paths) {
        if (path.size() == 1) {
            const auto &edge = path.front().second;
            if (auto circle = dynamic_cast<const EntityCircle2D *>(&edge.entity)) {
                glm::dvec2 c = edge.transform(circle->m_center) + glm::dvec2(off_u, off_v);
                glm::dvec2 cp = edge.transform(circle->m_center + glm::dvec2(circle->m_radius, 0.0))
                                + glm::dvec2(off_u, off_v);
                double r = glm::length(cp - c);
                if (r < 1e-6) {
                    fallback_reason = "degenerate circle radius";
                    return nullptr;
                }
                Loop2D lp;
                lp.is_circle = true;
                lp.center = c;
                lp.radius = r;
                loops.push_back(std::move(lp));
                continue;
            }
            /* Ignore invalid 1-edge non-circle paths */
            continue;
        }

        if (path.size() < 3) {
            for (const auto &[n, e] : path) {
                if (e.entity.of_type(Entity::Type::ARC_2D, Entity::Type::BEZIER_2D)) {
                    fallback_reason = "curved arc/bezier contour";
                    return nullptr;
                }
            }
            continue;
        }

        Loop2D lp;
        lp.is_circle = false;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            if (edge.entity.of_type(Entity::Type::ARC_2D, Entity::Type::BEZIER_2D)) {
                fallback_reason = "curved arc/bezier contour";
                return nullptr;
            }
            if (!edge.entity.of_type(Entity::Type::LINE_2D)) {
                fallback_reason = "unsupported 2D entity in contour";
                return nullptr;
            }
            unsigned int pt = node.get_pt_for_edge(edge);
            glm::dvec2 p = paths::Paths::get_pt(edge.entity, pt, edge.transform_fn) + glm::dvec2(off_u, off_v);
            if (lp.pts.empty() || glm::length(p - lp.pts.back()) > 1e-7)
                lp.pts.push_back(p);
        }
        if (lp.pts.size() >= 2 && glm::length(lp.pts.front() - lp.pts.back()) <= 1e-7)
            lp.pts.pop_back();
        if (lp.pts.size() < 3)
            continue;
        double area = poly_signed_area(lp.pts);
        if (std::abs(area) < 1e-9) {
            fallback_reason = "degenerate zero-area polygon";
            return nullptr;
        }
        if (area < 0.0)
            std::reverse(lp.pts.begin(), lp.pts.end());
        if (poly_is_self_intersecting(lp.pts)) {
            fallback_reason = "self-intersecting polygon";
            return nullptr;
        }
        loops.push_back(std::move(lp));
    }

    if (loops.empty()) {
        fallback_reason = "no valid closed loops";
        return nullptr;
    }

    /* Check nesting depth (Even-Odd rule) */
    for (size_t i = 0; i < loops.size(); i++) {
        glm::dvec2 sample = loop_sample_point(loops[i]);
        int d = 0;
        for (size_t j = 0; j < loops.size(); j++) {
            if (i == j)
                continue;
            if (point_in_loop2d(sample, loops[j]))
                d++;
        }
        loops[i].depth = d;
    }
    std::stable_sort(loops.begin(), loops.end(), [](const Loop2D &a, const Loop2D &b) { return a.depth < b.depth; });

    /* Build exact orthogonal transformation from workplane frame -> world */
    BrepNfElem rot[3][3] = {};
    BrepVec3Nf tr{};
    bool is_identity = false;
    if (!build_exact_rigid_frame_q(wu, wv, wn, wrkpl.m_origin, rot, tr, is_identity)) {
        clear_rigid_frame(rot, tr);
        fallback_reason = "non-rigid workplane frame";
        return nullptr;
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell feature_sh{};
    bool has_feature = false;
    double hole_pad = std::max(1.0, 0.25 * (z1 - z0));

    for (const auto &lp : loops) {
        const bool is_hole = (lp.depth % 2) == 1;
        BrepShell local_sh{};
        double lz0 = is_hole ? (z0 - hole_pad) : z0;
        double lz1 = is_hole ? (z1 + hole_pad) : z1;
        if (!build_loop_extrusion_local(lp, lz0, lz1, local_sh)) {
            if (has_feature)
                brep_shell_free(&feature_sh);
            clear_rigid_frame(rot, tr);
            fallback_reason = "loop prism construction failed";
            return nullptr;
        }
        BrepShell world_sh{};
        if (!transform_shell_to_world(local_sh, rot, tr, is_identity, world_sh)) {
            brep_shell_free(&local_sh);
            if (has_feature)
                brep_shell_free(&feature_sh);
            clear_rigid_frame(rot, tr);
            fallback_reason = "workplane rigid transform failed";
            return nullptr;
        }
        brep_shell_free(&local_sh);

        if (!has_feature) {
            if (is_hole) {
                brep_shell_free(&world_sh);
                clear_rigid_frame(rot, tr);
                fallback_reason = "orphan hole loop";
                return nullptr;
            }
            feature_sh = world_sh;
            has_feature = true;
        }
        else {
            BrepShell next_sh{};
            BrepBoolWitness wit{};
            brep_witness_init(&wit);
            u64 bop = is_hole ? BREP_OP_DIFFERENCE : BREP_OP_UNION;
            u64 rc = brep_boolean_exec(&ctx, &next_sh, &wit, &feature_sh, &world_sh, bop);
            BrepCertReport rep{};
            u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &next_sh, &feature_sh, &world_sh)
                                      : BREP_ERR_CERT_FAIL;
            brep_witness_free(&wit);
            brep_shell_free(&feature_sh);
            brep_shell_free(&world_sh);
            if (rc != BREP_OK || crc != BREP_OK) {
                brep_shell_free(&next_sh);
                clear_rigid_frame(rot, tr);
                fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "sketch hole/multi-loop boolean failed";
                return nullptr;
            }
            feature_sh = next_sh;
        }
    }
    clear_rigid_frame(rot, tr);

    if (!has_feature) {
        fallback_reason = "empty feature shell";
        return nullptr;
    }

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell = feature_sh;
    mod->m_has_shell = true;

    /* Combine with previous solid model in the same body */
    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    if (!last_solid) {
        copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
        auto tc0 = std::chrono::steady_clock::now();
        bool topo_ok = verify_shell_sheets_x64(ctx, mod->m_shell_acc);
        auto tc1 = std::chrono::steady_clock::now();
        mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
        mod->m_stats.x64_sheet_topo_ok = topo_ok;
        mod->m_stats.cert_rc = topo_ok ? (int)BREP_OK : (int)BREP_ERR_CERT_FAIL;
        if (!topo_ok) {
            fallback_reason = "x64 sheet topology check failed";
            return nullptr;
        }
    }
    else if (auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid)) {
        BrepBoolWitness wit{};
        brep_witness_init(&wit);
        u64 op_code = op_to_brep(group.get_operation());
        u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &last_v->m_shell_acc, &mod->m_shell, op_code);
        mod->m_has_acc = true;

        BrepCertReport rep{};
        auto tc0 = std::chrono::steady_clock::now();
        u64 crc = (rc == BREP_OK)
                          ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &last_v->m_shell_acc, &mod->m_shell)
                          : BREP_ERR_CERT_FAIL;
        auto tc1 = std::chrono::steady_clock::now();

        mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
        mod->m_stats.cert_rc = (int)crc;
        mod->m_stats.wit_kind = (int)wit.kind;
        mod->m_stats.x64_sheet_topo_ok = (crc == BREP_OK);
        brep_witness_free(&wit);

        if (rc != BREP_OK || crc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
            fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "verified boolean cert failed";
            return nullptr;
        }
    }
    else {
        fallback_reason = "previous body solid is SolidModelOcc";
        return nullptr;
    }

    auto t1 = std::chrono::steady_clock::now();
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->finish(doc, group, ctx);

    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        fallback_reason = "exported mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_lathe(
        const Document &doc, GroupLathe &group, std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    const glm::dvec3 axis_origin = doc.get_point(group.m_origin);
    auto odir = group.get_direction(doc);
    if (!odir || glm::length(*odir) < 1e-9) {
        fallback_reason = "no lathe axis";
        return nullptr;
    }
    const glm::dvec3 axis_dir = glm::normalize(*odir);

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    if (std::abs(glm::dot(axis_dir, wn)) > 1e-6
        || std::abs(glm::dot(axis_origin - wrkpl.m_origin, wn)) > 1e-5) {
        fallback_reason = "lathe axis not in sketch workplane";
        return nullptr;
    }

    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.size() != 1) {
        fallback_reason = "multi-loop or empty lathe sketch";
        return nullptr;
    }
    const auto &path = paths.paths.front();

    /* Orthonormal revolution basis (r_dir, t_dir, axis_dir) centered at axis_origin */
    glm::dvec3 r_dir = glm::normalize(glm::cross(wn, axis_dir));
    glm::dvec3 t_dir = glm::normalize(glm::cross(axis_dir, r_dir));

    auto to_rz = [&](const glm::dvec2 &p2) -> glm::dvec2 {
        glm::dvec3 p3 = wrkpl.transform(p2) - axis_origin;
        return {glm::dot(p3, r_dir), glm::dot(p3, axis_dir)};
    };

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);
    BrepShell local_sh{};
    bool built_local = false;

    /* Case 1: Circle profile -> Exact Stereographic Torus! */
    if (path.size() == 1) {
        const auto &edge = path.front().second;
        if (auto circle = dynamic_cast<const EntityCircle2D *>(&edge.entity)) {
            glm::dvec2 c_rz = to_rz(edge.transform(circle->m_center));
            if (c_rz.x < 0.0) {
                r_dir = -r_dir;
                t_dir = -t_dir;
                c_rz.x = -c_rz.x;
            }
            double r_min = circle->m_radius;
            double R_maj = c_rz.x;
            if (R_maj <= r_min + 1e-6 || r_min < 1e-6) {
                fallback_reason = "self-intersecting torus profile";
                return nullptr;
            }
            BrepNfElem nR{}, nr{};
            set_coord_nfe(&nR, 1, R_maj);
            set_coord_nfe(&nr, 1, r_min);
            BrepShell tor{};
            u64 rc = brep_make_torus_nf(&tor, BREP_NF_Q, nR, nr);
            nfe_clear(&nR);
            nfe_clear(&nr);
            if (rc != BREP_OK) {
                brep_shell_free(&tor);
                fallback_reason = "torus build failed";
                return nullptr;
            }
            if (std::abs(c_rz.y) > 1e-12) {
                BrepNfElem rot_id[3][3] = {};
                BrepVec3Nf tr_z{};
                bool id_dummy = false;
                build_exact_rigid_frame_q({1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {0, 0, c_rz.y}, rot_id, tr_z, id_dummy);
                rc = brep_shell_transform_nf(&local_sh, &tor, BREP_NF_Q, rot_id, &tr_z);
                clear_rigid_frame(rot_id, tr_z);
                brep_shell_free(&tor);
                built_local = (rc == BREP_OK);
            }
            else {
                local_sh = tor;
                built_local = true;
            }
        }
    }
    /* Case 2: Semicircle (1 Arc2D + 1 Line2D on axis) -> Exact Stereographic Sphere! */
    else if (path.size() == 2) {
        const EntityArc2D *arc = nullptr;
        const EntityLine2D *line = nullptr;
        for (const auto &[node, edge] : path) {
            if (auto a = dynamic_cast<const EntityArc2D *>(&edge.entity))
                arc = a;
            else if (auto l = dynamic_cast<const EntityLine2D *>(&edge.entity))
                line = l;
        }
        if (arc && line) {
            glm::dvec2 c_rz = to_rz(arc->m_center);
            glm::dvec2 p1_rz = to_rz(line->m_p1);
            glm::dvec2 p2_rz = to_rz(line->m_p2);
            double R = arc->get_radius();
            if (std::abs(c_rz.x) < 1e-6 && std::abs(p1_rz.x) < 1e-6 && std::abs(p2_rz.x) < 1e-6 && R > 1e-6) {
                BrepNfElem n0{}, ncz{}, nR{};
                nfe_set_i64(&n0, 1, 0, 1);
                set_coord_nfe(&ncz, 1, c_rz.y);
                set_coord_nfe(&nR, 1, R);
                u64 rc = brep_make_sphere_nf(&local_sh, BREP_NF_Q, n0, n0, ncz, nR);
                nfe_clear(&n0);
                nfe_clear(&ncz);
                nfe_clear(&nR);
                built_local = (rc == BREP_OK);
            }
        }
    }
    /* Case 3/4: Line2D Polygon -> Exact Cylinder / Hollow Cylinder / Cone! */
    else if (path.size() >= 3) {
        bool all_lines = true;
        std::vector<glm::dvec2> rz_pts;
        for (const auto &[node, edge] : path) {
            if (!edge.entity.of_type(Entity::Type::LINE_2D)) {
                all_lines = false;
                break;
            }
            unsigned int pt = node.get_pt_for_edge(edge);
            glm::dvec2 p2 = paths::Paths::get_pt(edge.entity, pt, edge.transform_fn);
            rz_pts.push_back(to_rz(p2));
        }
        if (all_lines && !rz_pts.empty()) {
            double rmin = rz_pts[0].x, rmax = rz_pts[0].x;
            for (const auto &p : rz_pts) {
                rmin = std::min(rmin, p.x);
                rmax = std::max(rmax, p.x);
            }
            if (rmax <= 1e-7 && rmin < -1e-7) {
                r_dir = -r_dir;
                t_dir = -t_dir;
                for (auto &p : rz_pts)
                    p.x = -p.x;
            }
            /* Check all r >= -1e-7 */
            bool all_nonneg = std::all_of(rz_pts.begin(), rz_pts.end(), [](const auto &p) { return p.x >= -1e-7; });
            if (all_nonneg) {
                double r0, z0, r1, z1;
                if (is_axis_aligned_rect(rz_pts, r0, z0, r1, z1)) {
                    BrepNfElem n0{}, nz0{}, nz1{}, nr1{}, c1{}, s0{};
                    nfe_set_i64(&n0, 1, 0, 1);
                    set_coord_nfe(&nz0, 1, z0);
                    set_coord_nfe(&nz1, 1, z1);
                    set_coord_nfe(&nr1, 1, r1);
                    nfe_set_i64(&c1, 1, 1, 1);
                    nfe_set_i64(&s0, 1, 0, 1);
                    if (r0 < 1e-6) {
                        u64 rc = brep_make_cyl_z_nf(&local_sh, BREP_NF_Q, n0, n0, nz0, nz1, nr1, c1, s0);
                        built_local = (rc == BREP_OK);
                    }
                    else {
                        BrepShell outer_cyl{}, inner_cyl{};
                        double pad = std::max(1.0, 0.25 * (z1 - z0));
                        BrepNfElem nz0p{}, nz1p{}, nr0{};
                        set_coord_nfe(&nz0p, 1, z0 - pad);
                        set_coord_nfe(&nz1p, 1, z1 + pad);
                        set_coord_nfe(&nr0, 1, r0);
                        u64 rc1 = brep_make_cyl_z_nf(&outer_cyl, BREP_NF_Q, n0, n0, nz0, nz1, nr1, c1, s0);
                        u64 rc2 = brep_make_cyl_z_nf(&inner_cyl, BREP_NF_Q, n0, n0, nz0p, nz1p, nr0, c1, s0);
                        nfe_clear(&nz0p);
                        nfe_clear(&nz1p);
                        nfe_clear(&nr0);
                        if (rc1 == BREP_OK && rc2 == BREP_OK) {
                            BrepBoolWitness wit{};
                            brep_witness_init(&wit);
                            u64 rc = brep_boolean_exec(&ctx, &local_sh, &wit, &outer_cyl, &inner_cyl,
                                                       BREP_OP_DIFFERENCE);
                            BrepCertReport rep{};
                            u64 crc = (rc == BREP_OK)
                                              ? brep_cert_check(&ctx, &rep, &wit, &local_sh, &outer_cyl, &inner_cyl)
                                              : BREP_ERR_CERT_FAIL;
                            brep_witness_free(&wit);
                            built_local = (rc == BREP_OK && crc == BREP_OK);
                            if (!built_local)
                                brep_shell_free(&local_sh);
                        }
                        brep_shell_free(&outer_cyl);
                        brep_shell_free(&inner_cyl);
                    }
                    nfe_clear(&n0);
                    nfe_clear(&nz0);
                    nfe_clear(&nz1);
                    nfe_clear(&nr1);
                    nfe_clear(&c1);
                    nfe_clear(&s0);
                }
                else if (rz_pts.size() == 3) {
                    /* Right triangle on axis -> Exact Stereographic Cone! */
                    std::vector<glm::dvec2> on_axis, off_axis;
                    for (const auto &p : rz_pts) {
                        if (std::abs(p.x) < 1e-6)
                            on_axis.push_back(p);
                        else
                            off_axis.push_back(p);
                    }
                    if (on_axis.size() == 2 && off_axis.size() == 1) {
                        const auto &p_rad = off_axis[0];
                        double z_base = 0.0, z_apex = 0.0;
                        bool right_tri = false;
                        if (std::abs(on_axis[0].y - p_rad.y) < 1e-6) {
                            z_base = on_axis[0].y;
                            z_apex = on_axis[1].y;
                            right_tri = true;
                        }
                        else if (std::abs(on_axis[1].y - p_rad.y) < 1e-6) {
                            z_base = on_axis[1].y;
                            z_apex = on_axis[0].y;
                            right_tri = true;
                        }
                        if (right_tri && std::abs(z_apex - z_base) > 1e-6 && p_rad.x > 1e-6) {
                            BrepNfElem n0{}, nzb{}, nza{}, nrb{};
                            nfe_set_i64(&n0, 1, 0, 1);
                            set_coord_nfe(&nzb, 1, z_base);
                            set_coord_nfe(&nza, 1, z_apex);
                            set_coord_nfe(&nrb, 1, p_rad.x);
                            u64 rc = brep_make_cone_z_nf(&local_sh, BREP_NF_Q, n0, n0, nzb, nza, nrb);
                            nfe_clear(&n0);
                            nfe_clear(&nzb);
                            nfe_clear(&nza);
                            nfe_clear(&nrb);
                            built_local = (rc == BREP_OK);
                        }
                    }
                }
            }
        }
    }

    if (!built_local) {
        fallback_reason = "lathe profile not a supported exact stereographic primitive";
        return nullptr;
    }

    BrepNfElem rot[3][3] = {};
    BrepVec3Nf tr{};
    bool is_identity = false;
    if (!build_exact_rigid_frame_q(r_dir, t_dir, axis_dir, axis_origin, rot, tr, is_identity)) {
        clear_rigid_frame(rot, tr);
        brep_shell_free(&local_sh);
        fallback_reason = "lathe frame transform failed";
        return nullptr;
    }

    BrepShell world_sh{};
    bool tok = transform_shell_to_world(local_sh, rot, tr, is_identity, world_sh);
    clear_rigid_frame(rot, tr);
    brep_shell_free(&local_sh);
    if (!tok) {
        fallback_reason = "lathe world transform failed";
        return nullptr;
    }

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell = world_sh;
    mod->m_has_shell = true;

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    if (!last_solid) {
        copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
        auto tc0 = std::chrono::steady_clock::now();
        bool topo_ok = verify_shell_sheets_x64(ctx, mod->m_shell_acc);
        auto tc1 = std::chrono::steady_clock::now();
        mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
        mod->m_stats.x64_sheet_topo_ok = topo_ok;
        mod->m_stats.cert_rc = topo_ok ? (int)BREP_OK : (int)BREP_ERR_CERT_FAIL;
        if (!topo_ok) {
            fallback_reason = "x64 sheet topology check failed";
            return nullptr;
        }
    }
    else if (auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid)) {
        BrepBoolWitness wit{};
        brep_witness_init(&wit);
        u64 op_code = op_to_brep(group.get_operation());
        u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &last_v->m_shell_acc, &mod->m_shell, op_code);
        mod->m_has_acc = true;
        BrepCertReport rep{};
        auto tc0 = std::chrono::steady_clock::now();
        u64 crc = (rc == BREP_OK)
                          ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &last_v->m_shell_acc, &mod->m_shell)
                          : BREP_ERR_CERT_FAIL;
        auto tc1 = std::chrono::steady_clock::now();
        mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
        mod->m_stats.cert_rc = (int)crc;
        mod->m_stats.wit_kind = (int)wit.kind;
        mod->m_stats.x64_sheet_topo_ok = (crc == BREP_OK);
        brep_witness_free(&wit);
        if (rc != BREP_OK || crc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
            fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "verified lathe boolean failed";
            return nullptr;
        }
    }
    else {
        fallback_reason = "previous body solid is SolidModelOcc";
        return nullptr;
    }

    auto t1 = std::chrono::steady_clock::now();
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->finish(doc, group, ctx);

    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        fallback_reason = "lathe mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_boolean(
        const Document &doc, GroupSolidModelOperation &group, const SolidModelVerified &arg,
        const SolidModelVerified &tool, std::string &fallback_reason)
{
    if (!arg.m_has_acc || !tool.m_has_acc) {
        fallback_reason = "missing verified shell";
        return nullptr;
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    auto mod = std::make_shared<SolidModelVerified>();
    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    u64 op_code = op_to_brep(group.m_operation);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &arg.m_shell_acc, &tool.m_shell_acc, op_code);
    auto t1 = std::chrono::steady_clock::now();
    mod->m_has_acc = true;

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
                      ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &arg.m_shell_acc, &tool.m_shell_acc)
                      : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    mod->m_stats.cert_rc = (int)crc;
    mod->m_stats.wit_kind = (int)wit.kind;
    mod->m_stats.x64_sheet_topo_ok = (crc == BREP_OK);

    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
        fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "verified boolean op failed";
        return nullptr;
    }

    copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;

    mod->finish(doc, group, ctx);
    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        fallback_reason = "boolean mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

/* ============================================================================
 * Standalone Exact Primitive & Boolean Builders
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_box(
        double x0, double y0, double z0, double x1, double y1, double z1, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    brep_make_box_f64_exact(&mod->m_shell, x0, y0, z0, x1, y1, z1);
    mod->m_has_shell = true;
    if (nf != BREP_NF_Q) {
        BrepNfElem rot[3][3] = {};
        uint32_t deg = nf_deg(nf);
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++) {
                nfe_init(&rot[r][c], deg);
                nfe_set_i64(&rot[r][c], deg, (r == c) ? 1 : 0, 1);
            }
        BrepVec3Nf tr{};
        nfe_init(&tr.x, deg);
        nfe_init(&tr.y, deg);
        nfe_init(&tr.z, deg);
        nfe_set_i64(&tr.x, deg, 0, 1);
        nfe_set_i64(&tr.y, deg, 0, 1);
        nfe_set_i64(&tr.z, deg, 0, 1);
        brep_shell_transform_nf(&mod->m_shell_acc, &mod->m_shell, nf, rot, &tr);
        mod->m_has_acc = true;
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++)
                nfe_clear(&rot[r][c]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }
    else {
        copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_cylinder(
        double cx, double cy, double z0, double z1, double r, int axis, double tilt_rad, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    uint32_t deg = nf_deg(nf);
    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{}, c1{}, s0{};
    set_coord_nfe(&ncx, deg, cx);
    set_coord_nfe(&ncy, deg, cy);
    set_coord_nfe(&nz0, deg, z0);
    set_coord_nfe(&nz1, deg, z1);
    set_coord_nfe(&nr, deg, r);
    nfe_set_i64(&c1, deg, 1, 1);
    nfe_set_i64(&s0, deg, 0, 1);

    BrepShell cyl{};
    brep_make_cyl_z_nf(&cyl, nf, ncx, ncy, nz0, nz1, nr, c1, s0);

    if (axis == 2 && tilt_rad == 0.0) {
        copy_shell_identity(&mod->m_shell, &cyl);
    }
    else {
        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], deg);
                nfe_set_i64(&rot[a][b], deg, 0, 1);
            }
        if (axis == 0) {
            nfe_set_i64(&rot[0][2], deg, 1, 1);
            nfe_set_i64(&rot[1][1], deg, 1, 1);
            nfe_set_i64(&rot[2][0], deg, -1, 1);
        }
        else {
            BrepBigRat t{};
            br_set_double_exact(&t, std::tan(tilt_rad * 0.5));
            BrepNfElem ct{}, st{};
            brep_cayley_angle_trig(nf, &t, &ct, &st);
            nfe_set_i64(&rot[0][0], deg, 1, 1);
            nfe_copy(&rot[1][1], &ct);
            nfe_neg(&rot[1][2], &st);
            nfe_copy(&rot[2][1], &st);
            nfe_copy(&rot[2][2], &ct);
            br_clear(&t);
            nfe_clear(&ct);
            nfe_clear(&st);
        }
        BrepVec3Nf tr{};
        nfe_set_i64(&tr.x, deg, 0, 1);
        nfe_set_i64(&tr.y, deg, 0, 1);
        nfe_set_i64(&tr.z, deg, 0, 1);
        brep_shell_transform_nf(&mod->m_shell, &cyl, nf, rot, &tr);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }
    mod->m_has_shell = true;
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&cyl);
    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&nz0);
    nfe_clear(&nz1);
    nfe_clear(&nr);
    nfe_clear(&c1);
    nfe_clear(&s0);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_sphere(
        double cx, double cy, double cz, double r, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    uint32_t deg = nf_deg(nf);
    BrepNfElem ncx{}, ncy{}, ncz{}, nr{};
    set_coord_nfe(&ncx, deg, cx);
    set_coord_nfe(&ncy, deg, cy);
    set_coord_nfe(&ncz, deg, cz);
    set_coord_nfe(&nr, deg, r);

    brep_make_sphere_nf(&mod->m_shell, nf, ncx, ncy, ncz, nr);
    mod->m_has_shell = true;
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&ncz);
    nfe_clear(&nr);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_torus(
        double cx, double cy, double cz, double R_maj, double r_min, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    uint32_t deg = nf_deg(nf);
    BrepNfElem nR{}, nr{};
    set_coord_nfe(&nR, deg, R_maj);
    set_coord_nfe(&nr, deg, r_min);

    BrepShell tor{};
    brep_make_torus_nf(&tor, nf, nR, nr);

    BrepNfElem rot[3][3] = {};
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++) {
            nfe_init(&rot[a][b], deg);
            nfe_set_i64(&rot[a][b], deg, (a == b) ? 1 : 0, 1);
        }
    BrepVec3Nf tr{};
    set_coord_nfe(&tr.x, deg, cx);
    set_coord_nfe(&tr.y, deg, cy);
    set_coord_nfe(&tr.z, deg, cz);

    brep_shell_transform_nf(&mod->m_shell, &tor, nf, rot, &tr);
    mod->m_has_shell = true;
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&tor);
    nfe_clear(&nR);
    nfe_clear(&nr);
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            nfe_clear(&rot[a][b]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_boolean(
        IGroupSolidModel::Operation op, const SolidModelVerified &arg, const SolidModelVerified &tool, BrepCtx &ctx)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    u64 op_code = op_to_brep(op);
    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &arg.m_shell_acc, &tool.m_shell_acc, op_code);
    auto t1 = std::chrono::steady_clock::now();
    mod->m_has_acc = true;

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
                      ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &arg.m_shell_acc, &tool.m_shell_acc)
                      : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    mod->m_stats.cert_rc = (int)crc;
    mod->m_stats.wit_kind = (int)wit.kind;

    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK)
        return nullptr;

    mod->triangulate_and_find_edges(ctx);
    return mod;
}

/* ============================================================================
 * Watertight Triangulation, Edge Extraction, Finish, STL & Exact STEP Export
 * ============================================================================ */

void SolidModelVerified::triangulate_and_find_edges(BrepCtx &ctx)
{
    m_faces.clear();
    m_edges.clear();

    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    brep_export_mesh(&ctx, &mesh, &m_shell_acc, 8, 0);

    /* LIVE kernel-verified x86-64 watertightness certification on every exported mesh! */
    u64 wt_rc = brep_x64_verify_mesh_out_watertight(&ctx, &mesh);
    m_stats.x64_watertight_ok = (wt_rc == BREP_OK);

    m_stats.volume = brep_mesh_signed_volume(&mesh);
    m_stats.exact_volume = brep_shell_exact_volume(&m_shell_acc);
    m_stats.n_faces = m_shell_acc.n_faces;
    m_stats.n_sheets = m_shell_acc.n_sheets;
    m_stats.n_tris = mesh.n_tris;
    m_stats.verified_x64_calls = ctx.stat_verified_x64_calls;
    m_stats.x64_stats = ctx.x64_stats;
    g_total_verified_x64_calls.fetch_add(ctx.stat_verified_x64_calls);

    std::unordered_map<uint32_t, size_t> face_slot;
    std::unordered_map<QVertKey, uint64_t, QVertHash> vmap;
    std::unordered_map<DirEdgeKey, int, DirEdgeHash> edge_cnt;
    uint64_t next_vid = 0;

    auto get_vid = [&](double x, double y, double z) -> uint64_t {
        QVertKey k{(int64_t)std::llround(x * 1e7), (int64_t)std::llround(y * 1e7), (int64_t)std::llround(z * 1e7)};
        auto it = vmap.find(k);
        if (it != vmap.end())
            return it->second;
        uint64_t id = next_vid++;
        vmap.emplace(k, id);
        return id;
    };

    const face::Color fc(m_color.r, m_color.g, m_color.b);

    for (uint32_t t = 0; t < mesh.n_tris; t++) {
        const BrepTri &tr = mesh.tris[t];
        uint32_t fid = tr.face_id;
        auto it = face_slot.find(fid);
        size_t idx = 0;
        if (it == face_slot.end()) {
            idx = m_faces.size();
            face_slot.emplace(fid, idx);
            face::Face f;
            f.color = fc;
            m_faces.push_back(std::move(f));
        }
        else {
            idx = it->second;
        }
        auto &df = m_faces[idx];
        const double *p0 = tr.a;
        const double *p1 = tr.b;
        const double *p2 = tr.c;
        double nx = tr.n[0], ny = tr.n[1], nz = tr.n[2];

        size_t base = df.vertices.size();
        df.vertices.emplace_back((float)p0[0], (float)p0[1], (float)p0[2]);
        df.vertices.emplace_back((float)p1[0], (float)p1[1], (float)p1[2]);
        df.vertices.emplace_back((float)p2[0], (float)p2[1], (float)p2[2]);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.triangle_indices.emplace_back(base, base + 1, base + 2);

        uint64_t a = get_vid(p0[0], p0[1], p0[2]);
        uint64_t b = get_vid(p1[0], p1[1], p1[2]);
        uint64_t c = get_vid(p2[0], p2[1], p2[2]);
        if (a != b && b != c && c != a) {
            edge_cnt[{a, b}]++;
            edge_cnt[{b, c}]++;
            edge_cnt[{c, a}]++;
        }
    }

    int naked = 0;
    for (const auto &kv : edge_cnt) {
        DirEdgeKey rev{kv.first.b, kv.first.a};
        auto it = edge_cnt.find(rev);
        if (it == edge_cnt.end() || it->second != kv.second)
            naked++;
    }
    m_stats.naked_edges = naked;

    unsigned int eid = 0;
    for (uint32_t gc = 0; gc < m_shell_acc.n_gcurves; gc++) {
        const auto &c = m_shell_acc.gcurves[gc];
        if (c.is_pole || c.n_pts < 2)
            continue;
        std::vector<glm::dvec3> poly;
        poly.reserve(c.n_pts);
        for (uint32_t p = 0; p < c.n_pts; p++) {
            poly.emplace_back(c.pts_xyz[3 * p], c.pts_xyz[3 * p + 1], c.pts_xyz[3 * p + 2]);
        }
        m_edges.emplace(eid++, std::move(poly));
    }
    m_stats.n_edges = (uint32_t)m_edges.size();

    brep_mesh_free(&mesh);

    std::ostringstream oss;
    oss << "VERIFIED (CERT OK · " << m_stats.verified_x64_calls << " x64)";
    m_status_string = oss.str();
}

void SolidModelVerified::finish(const Document &doc, const Group &group, BrepCtx &ctx)
{
    auto body = group.find_body(doc).body;
    if (body.m_color) {
        m_color = *body.m_color;
    }
    else {
        m_color = Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    }

    triangulate_and_find_edges(ctx);
    Logger::log_info(group.m_name + ": " + m_status_string, Logger::Domain::DOCUMENT);
}

void SolidModelVerified::export_stl(const std::filesystem::path &path) const
{
    std::ofstream out(path, std::ios::binary);
    char header[80] = "SolidModelVerified - Exact Algebraic B-Rep Kernel (Dune3D)";
    out.write(header, 80);
    uint32_t total_tris = 0;
    for (const auto &f : m_faces)
        total_tris += (uint32_t)f.triangle_indices.size();
    out.write(reinterpret_cast<const char *>(&total_tris), 4);
    uint16_t attr = 0;
    for (const auto &f : m_faces) {
        for (const auto &tri : f.triangle_indices) {
            auto [i0, i1, i2] = tri;
            float rec[12] = {
                    f.normals[i0].x,  f.normals[i0].y,  f.normals[i0].z,  f.vertices[i0].x,
                    f.vertices[i0].y, f.vertices[i0].z, f.vertices[i1].x, f.vertices[i1].y,
                    f.vertices[i1].z, f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z,
            };
            out.write(reinterpret_cast<const char *>(rec), 48);
            out.write(reinterpret_cast<const char *>(&attr), 2);
        }
    }
}

void SolidModelVerified::export_step(const std::filesystem::path &path) const
{
    if (!m_has_acc)
        throw std::runtime_error("SolidModelVerified::export_step: no verified shell");
    u64 rc = brep_export_step(&m_shell_acc, path_to_string(path).c_str());
    if (rc != BREP_OK)
        throw std::runtime_error("SolidModelVerified::export_step: brep_export_step failed");
}

void SolidModelVerified::add_to_step_exporter(STEPExporter &exporter, const char *name) const
{
    const auto &occ_shape = get_occ_shape_acc();
    if (!occ_shape.IsNull())
        exporter.add_model(name, occ_shape, m_color);
}

} // namespace dune3d
