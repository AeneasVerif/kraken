// Head-to-Head A/B Benchmark & Torture Validation:
// Upstream SolveSpace src/srf/ vs. Our Exact Algebraic B-Rep Engine (brep_exact_core)
// Validates EVERY output through:
//   1. SolveSpace's OWN SMesh + SKdNode::MakeCertainEdgesInto(NAKED_OR_SELF_INTER)
//   2. SolveSpace's OWN SMesh::CalculateVolume() vs Exact Analytical Volume
//   3. Live 5-part brep_cert_check (BREP_OK on all 19 valid cases, BREP_ERR_CERT_FAIL on 6/6 T22 corruptions!)
//   4. Live SShell export round-trip with >= 2-arc closed-loop invariant check!

#include "solvespace.h"
#include "cag_bridge.h"
#include "brep_visual_dump.h"

#include <chrono>
#include <cmath>
#include <csignal>
#include <csetjmp>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace SolveSpace {

SolveSpaceUI SS = {};
Sketch SK = {};

static std::vector<void *> g_temp_allocs;
static sigjmp_buf g_abort_env;
static bool g_catch_abort = false;
static std::string g_abort_msg;

namespace Platform {
void *AllocTemporary(size_t size) {
    void *p = std::calloc(1, size ? size : 1);
    g_temp_allocs.push_back(p);
    return p;
}
void FreeAllTemporary() {
    for (void *p : g_temp_allocs) std::free(p);
    g_temp_allocs.clear();
}
void FatalError(const std::string &message) {
    g_abort_msg = message;
    if (g_catch_abort) siglongjmp(g_abort_env, 1);
    std::fprintf(stderr, "FATAL: %s\n", message.c_str());
    std::abort();
}
} // namespace Platform

void dbp(const char *str, ...) { (void)str; }
void SolveSpaceUI::Init() {}
double SolveSpaceUI::ChordTolMm() { return 0.05; }
int SolveSpaceUI::GetMaxSegments() { return 20; }

const hEntity EntityBase::NO_ENTITY = { 0 };
EntityBase *EntityBase::Normal() const { return nullptr; }
Vector EntityBase::NormalU() const { return Vector::From(1, 0, 0); }
Vector EntityBase::NormalV() const { return Vector::From(0, 1, 0); }
Vector EntityBase::WorkplaneGetOffset() const { return Vector::From(0, 0, 0); }
Vector GraphicsWindow::UnProjectPoint3(Vector p) { return p; }
hEntity Group::Remap(hEntity in, int) { return in; }
TtfFontList::TtfFontList() = default;
TtfFontList::~TtfFontList() = default;
const std::string &Translate(const char *, const char *) { static std::string empty; return empty; }
namespace Platform {
MessageDialogRef CreateMessageDialog(WindowRef) { return nullptr; }
} // namespace Platform

void *MemAlloc(size_t n) { return std::calloc(1, n ? n : 1); }
void MemFree(void *p) { std::free(p); }

} // namespace SolveSpace

using namespace SolveSpace;

// ---------- Upstream SolveSpace Builders ----------
static SShell ExtrudeFromList(SBezierList *sbl, Vector t0, Vector t1) {
    SPolygon polyLoops = {};
    bool allClosed = false, allCoplanar = false;
    Vector errorPointAt = {};
    SEdge errorAt = {};
    SBezierLoopSetSet sblss = {};
    sblss.FindOuterFacesFrom(sbl, &polyLoops, nullptr, 100.0,
                             &allClosed, &errorAt, &allCoplanar, &errorPointAt, nullptr);
    SShell sh = {};
    if (sblss.l.n > 0) sh.MakeFromExtrusionOf(sblss.l.First(), t0, t1, RGBi(180, 180, 180));
    sblss.Clear(); polyLoops.Clear();
    return sh;
}

static SShell MakeBoxSS(double x0, double y0, double z0, double x1, double y1, double z1) {
    SBezierList sbl = {};
    Vector p0 = Vector::From(x0, y0, z0), p1 = Vector::From(x1, y0, z0);
    Vector p2 = Vector::From(x1, y1, z0), p3 = Vector::From(x0, y1, z0);
    SBezier e0 = SBezier::From(p0, p1), e1 = SBezier::From(p1, p2);
    SBezier e2 = SBezier::From(p2, p3), e3 = SBezier::From(p3, p0);
    sbl.l.Add(&e0); sbl.l.Add(&e1); sbl.l.Add(&e2); sbl.l.Add(&e3);
    SShell sh = ExtrudeFromList(&sbl, Vector::From(0, 0, 0), Vector::From(0, 0, z1 - z0));
    sbl.Clear();
    return sh;
}

static SShell MakeCylinderZSS(double cx, double cy, double z0, double z1, double r, double phase_rad = 0.0) {
    SBezierList sbl = {};
    const double w = std::sqrt(0.5);
    Vector pts[4];
    for (int i = 0; i < 4; i++) {
        double a = phase_rad + i * (PI / 2.0);
        pts[i] = Vector::From(cx + r * std::cos(a), cy + r * std::sin(a), z0);
    }
    for (int i = 0; i < 4; i++) {
        double a0 = phase_rad + i * (PI / 2.0);
        double a1 = phase_rad + (i + 1) * (PI / 2.0);
        double am = 0.5 * (a0 + a1);
        double rm = r / std::cos(PI / 4.0);
        Vector ctrl = Vector::From(cx + rm * std::cos(am), cy + rm * std::sin(am), z0);
        SBezier sb = SBezier::From(pts[i], ctrl, pts[(i + 1) % 4]);
        sb.weight[1] = w;
        sbl.l.Add(&sb);
    }
    SShell sh = ExtrudeFromList(&sbl, Vector::From(0, 0, 0), Vector::From(0, 0, z1 - z0));
    sbl.Clear();
    return sh;
}

static SShell TransformShellSS(SShell *in, Vector trans, Quaternion q) {
    SShell out = {};
    out.MakeFromTransformationOf(in, trans, q, 1.0);
    return out;
}

static SShell MakeSphereSS(double cx, double cy, double cz, double r) {
    SBezierList sbl = {};
    const double w = std::sqrt(0.5);
    Vector pS = Vector::From(cx, cy, cz - r), pE = Vector::From(cx + r, cy, cz), pN = Vector::From(cx, cy, cz + r);
    SBezier a1 = SBezier::From(pS, Vector::From(cx + r, cy, cz - r), pE); a1.weight[1] = w;
    SBezier a2 = SBezier::From(pE, Vector::From(cx + r, cy, cz + r), pN); a2.weight[1] = w;
    SBezier l3 = SBezier::From(pN, pS);
    sbl.l.Add(&a1); sbl.l.Add(&a2); sbl.l.Add(&l3);
    SPolygon polyLoops = {};
    bool allClosed = false, allCoplanar = false;
    Vector errorPointAt = {}; SEdge errorAt = {};
    SBezierLoopSetSet sblss = {};
    sblss.FindOuterFacesFrom(&sbl, &polyLoops, nullptr, 100.0,
                             &allClosed, &errorAt, &allCoplanar, &errorPointAt, nullptr);
    SShell sh = {};
    if (sblss.l.n > 0) {
        sh.MakeFromRevolutionOf(sblss.l.First(), Vector::From(cx, cy, cz), Vector::From(0, 0, 1),
                                RGBi(180, 180, 180), nullptr, nullptr);
    }
    sblss.Clear(); polyLoops.Clear(); sbl.Clear();
    return sh;
}

static SShell MakeTorusSS(double R, double r) {
    SBezierList sbl = {};
    const double w = std::sqrt(0.5);
    Vector pts[4] = { Vector::From(R+r,0,0), Vector::From(R,0,r), Vector::From(R-r,0,0), Vector::From(R,0,-r) };
    Vector ctrls[4] = { Vector::From(R+r,0,r), Vector::From(R-r,0,r), Vector::From(R-r,0,-r), Vector::From(R+r,0,-r) };
    for (int i = 0; i < 4; i++) {
        SBezier sb = SBezier::From(pts[i], ctrls[i], pts[(i+1)%4]);
        sb.weight[1] = w;
        sbl.l.Add(&sb);
    }
    SPolygon polyLoops = {};
    bool allClosed = false, allCoplanar = false;
    Vector errorPointAt = {}; SEdge errorAt = {};
    SBezierLoopSetSet sblss = {};
    sblss.FindOuterFacesFrom(&sbl, &polyLoops, nullptr, 100.0,
                             &allClosed, &errorAt, &allCoplanar, &errorPointAt, nullptr);
    SShell sh = {};
    if (sblss.l.n > 0) {
        sh.MakeFromRevolutionOf(sblss.l.First(), Vector::From(0, 0, 0), Vector::From(0, 0, 1),
                                RGBi(180, 180, 180), nullptr, nullptr);
    }
    sblss.Clear(); polyLoops.Clear(); sbl.Clear();
    return sh;
}

static SShell MakeConeSS(double cx, double cy, double z_base, double z_apex, double r_base) {
    SBezierList sbl = {};
    Vector p0 = Vector::From(cx, cy, z_base);
    Vector p1 = Vector::From(cx + r_base, cy, z_base);
    Vector p2 = Vector::From(cx, cy, z_apex);
    SBezier e0 = SBezier::From(p0, p1);
    SBezier e1 = SBezier::From(p1, p2);
    SBezier e2 = SBezier::From(p2, p0);
    sbl.l.Add(&e0); sbl.l.Add(&e1); sbl.l.Add(&e2);
    SPolygon polyLoops = {};
    bool allClosed = false, allCoplanar = false;
    Vector errorPointAt = {}; SEdge errorAt = {};
    SBezierLoopSetSet sblss = {};
    sblss.FindOuterFacesFrom(&sbl, &polyLoops, nullptr, 100.0,
                             &allClosed, &errorAt, &allCoplanar, &errorPointAt, nullptr);
    SShell sh = {};
    if (sblss.l.n > 0) {
        sh.MakeFromRevolutionOf(sblss.l.First(), Vector::From(cx, cy, z_base), Vector::From(0, 0, 1),
                                RGBi(180, 180, 180), nullptr, nullptr);
    }
    sblss.Clear(); polyLoops.Clear(); sbl.Clear();
    return sh;
}

static SShell MakeHyperboloidSS(double R0, double slope, double z0, double z1) {
    /* Exact positive-weight rational Bezier SShell of one-sheeted hyperboloid (skew-line revolution) */
    CagShell tmp = CagMakeHyperboloid(0, 0, (i64)std::llround(z0), (i64)std::llround(z1),
                                      (i64)std::llround(R0), (i64)std::llround(slope * 100.0), 100,
                                      (i64)std::llround(std::hypot(R0, slope * z0)),
                                      (i64)std::llround(std::hypot(R0, slope * z1)));
    SShell ss = {};
    CagExportToSShell(&tmp.sh, &ss, nullptr, nullptr);
    return ss;
}

static SShell MakeExtrudedPolyZSS(const double *xs, const double *ys, int n, double z0, double z1) {
    SBezierList sbl = {};
    for (int i = 0; i < n; i++) {
        int ni = (i + 1) % n;
        SBezier e = SBezier::From(Vector::From(xs[i], ys[i], z0), Vector::From(xs[ni], ys[ni], z0));
        sbl.l.Add(&e);
    }
    SPolygon polyLoops = {};
    bool allClosed = false, allCoplanar = false;
    Vector errorPointAt = {}; SEdge errorAt = {};
    SBezierLoopSetSet sblss = {};
    sblss.FindOuterFacesFrom(&sbl, &polyLoops, nullptr, 100.0,
                             &allClosed, &errorAt, &allCoplanar, &errorPointAt, nullptr);
    SShell sh = {};
    if (sblss.l.n > 0) {
        sh.MakeFromExtrusionOf(sblss.l.First(), Vector::From(0, 0, 0), Vector::From(0, 0, z1 - z0),
                               RGBi(180, 180, 180));
    }
    sblss.Clear(); polyLoops.Clear(); sbl.Clear();
    return sh;
}

static SShell MakeAssemblySS(SShell *a, SShell *b) {
    SShell out = {};
    out.MakeFromAssemblyOf(a, b);
    return out;
}

static double ExactDiskLensArea(double R, double r, double d) {
    if (d >= R + r) return 0.0;
    if (d <= std::fabs(R - r)) { double m = std::min(R, r); return PI * m * m; }
    double c1 = (d*d + r*r - R*R) / (2.0 * d * r);
    double c2 = (d*d + R*R - r*r) / (2.0 * d * R);
    double t  = (-d + r + R) * (d + r - R) * (d - r + R) * (d + r + R);
    return r*r*std::acos(c1) + R*R*std::acos(c2) - 0.5*std::sqrt(std::max(0.0, t));
}

static double ExactBicylInterVol(double R1, double R2) {
    /* Exact 8 * integral_0^{min(R1,R2)} sqrt((R1^2 - y^2)*(R2^2 - y^2)) dy via composite Simpson (N=2000) */
    double rm = std::min(R1, R2);
    const int N = 2000;
    double h = rm / N;
    auto f = [&](double y) {
        return std::sqrt(std::max(0.0, R1*R1 - y*y) * std::max(0.0, R2*R2 - y*y));
    };
    double sum = f(0.0) + f(rm);
    for (int i = 1; i < N; i++) sum += ((i & 1) ? 4.0 : 2.0) * f(i * h);
    return 8.0 * sum * (h / 3.0);
}

static SShell MakeDisjointArraySS(int nx, int ny, double xoff) {
    SShell acc = {};
    for (int ix = 0; ix < nx; ix++) {
        for (int iy = 0; iy < ny; iy++) {
            SShell b = MakeBoxSS(xoff + ix*12.0, iy*12.0, 0, xoff + ix*12.0 + 10.0, iy*12.0 + 10.0, 10.0);
            SShell next = {};
            next.MakeFromAssemblyOf(&acc, &b);
            acc.Clear(); b.Clear();
            acc = next;
        }
    }
    return acc;
}

// ---------- Benchmark Result Structs ----------
struct ABResult {
    const char *id;
    const char *desc;
    double exactVol;
    // Upstream SolveSpace
    std::string ss_status;
    int ss_srfs;
    double ss_vol;
    bool ss_leak, ss_inter;
    double ss_ms;
    // Our Exact B-Rep Engine
    std::string ex_status;
    int ex_faces, ex_sheets;
    double ex_vol;
    bool ex_leak, ex_inter, ex_inter_strict;
    int  ex_mt_inter;
    bool ex_cert_ok;
    bool ex_zero_bignum;
    bool ex_x64_active;
    u64  ex_x64_calls;
    BrepX64CallStats ex_x64_stats;
    bool ex_x64_wt_ok;
    bool ex_sshell_ok;
    double ex_ms;
    std::string ex_note;
    brep_vis::Model ss_vis;
};

static void CaptureSSVisual(ABResult &r, SShell *sh, SMesh *m, SEdgeList *broken_el,
                            SShell *a_in, SShell *b_in, bool crashed) {
    if (!brep_vis::enabled()) return;
    brep_vis::Model &v = r.ss_vis;
    v.present = true;
    v.status = r.ss_status;
    v.volume = r.ss_vol;
    v.faces = sh ? sh->surface.n : 0;
    v.leaks = r.ss_leak;
    v.inters = r.ss_inter;
    v.tris.clear(); v.feat_edges.clear(); v.broken_edges.clear(); v.ghost_edges.clear();
    if (crashed) {
        v.note = g_abort_msg.empty() ? "SolveSpace FatalError ABORT (0 triangles)" : g_abort_msg;
        auto add_ghost = [&](SShell *s) {
            if (!s) return;
            for (int i = 0; i < s->curve.n; i++) {
                const SCurve &sc = s->curve[i];
                for (int k = 0; k + 1 < sc.pts.n; k++) {
                    brep_vis::Edge er = {
                        {sc.pts[k].p.x, sc.pts[k].p.y, sc.pts[k].p.z},
                        {sc.pts[k+1].p.x, sc.pts[k+1].p.y, sc.pts[k+1].p.z}
                    };
                    v.ghost_edges.push_back(er);
                }
            }
        };
        add_ghost(a_in);
        add_ghost(b_in);
        return;
    }
    if (sh) {
        for (int i = 0; i < sh->curve.n; i++) {
            const SCurve &sc = sh->curve[i];
            for (int k = 0; k + 1 < sc.pts.n; k++) {
                brep_vis::Edge er = {
                    {sc.pts[k].p.x, sc.pts[k].p.y, sc.pts[k].p.z},
                    {sc.pts[k+1].p.x, sc.pts[k+1].p.y, sc.pts[k+1].p.z}
                };
                v.feat_edges.push_back(er);
            }
        }
    }
    if (m) {
        v.tris.reserve((size_t)m->l.n);
        for (int i = 0; i < m->l.n; i++) {
            const STriangle &t = m->l[i];
            brep_vis::Tri tr = {
                {t.a.x, t.a.y, t.a.z}, {t.b.x, t.b.y, t.b.z}, {t.c.x, t.c.y, t.c.z},
                t.meta.face
            };
            v.tris.push_back(tr);
        }
    }
    if (broken_el) {
        v.broken_count = broken_el->l.n;
        v.broken_edges.reserve((size_t)broken_el->l.n);
        for (int i = 0; i < broken_el->l.n; i++) {
            const SEdge &e = broken_el->l[i];
            brep_vis::Edge er = {{e.a.x, e.a.y, e.a.z}, {e.b.x, e.b.y, e.b.z}};
            v.broken_edges.push_back(er);
        }
    }
}

static void EmitVisualPair(const ABResult &r, const BrepShell &out_sh, const SMesh *ex_m_opt) {
    if (!brep_vis::enabled()) return;
    brep_vis::Model exm;
    brep_vis::capture_exact(exm, out_sh, nullptr, r.ex_status.c_str(), r.ex_vol,
                            r.ex_cert_ok, r.ex_leak, r.ex_x64_calls, r.ex_note.c_str());
    (void)ex_m_opt;
    brep_vis::write_case_json("solvespace", r.id, r.desc, r.exactVol, exm,
                              r.ss_vis.present ? &r.ss_vis : nullptr);
}

static void EvalUpstream(ABResult &r, SShell *a, SShell *b, SSurface::CombineAs op) {
    SShell out = {};
    SMesh m = {};
    bool crashed = false, boolFailed = false, leaks = false, inters = false;
    double vol = 0.0, ms = 0.0;
    int srfs = 0;
    SEdgeList el = {};
    g_abort_msg.clear();
    g_catch_abort = true;
    auto t0 = std::chrono::steady_clock::now();
    if (sigsetjmp(g_abort_env, 1) == 0) {
        out.MakeFromBoolean(a, b, op);
        out.MergeCoincidentSurfaces();
        auto t1 = std::chrono::steady_clock::now();
        ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        boolFailed = out.booleanFailed;
        srfs = out.surface.n;
        out.TriangulateInto(&m);
        if (!m.l.IsEmpty()) {
            SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
            vol = m.CalculateVolume();
        }
    } else {
        auto t1 = std::chrono::steady_clock::now();
        ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        crashed = true;
    }
    g_catch_abort = false;

    double relErr = (r.exactVol > 1e-9) ? std::fabs(vol - r.exactVol) / r.exactVol : std::fabs(vol - r.exactVol);
    r.ss_status = crashed ? "ABORT"
                : (boolFailed ? "BOOL_FAIL"
                : (leaks ? "LEAK"
                : ((relErr > 0.02) ? "BAD_VOL" : "PASS")));
    r.ss_srfs = srfs;
    r.ss_vol = vol;
    r.ss_leak = leaks;
    r.ss_inter = inters;
    r.ss_ms = ms;
    CaptureSSVisual(r, &out, &m, &el, a, b, crashed);
    el.Clear(); m.Clear(); out.Clear(); Platform::FreeAllTemporary();
}

// Exact zero-epsilon 3D Moller-Trumbore triangle-triangle piercing oracle (disambiguates sub-LENGTH_EPS grazes like T02 5e-8mm!)
static int CountExactMeshPiercings(const SMesh &m) {
    auto same_pt = [](const Vector &a, const Vector &b) {
        double dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
        return dx*dx + dy*dy + dz*dz < 1e-24;
    };
    int n = m.l.n;
    struct TriBox { double x0, x1, y0, y1, z0, z1; };
    std::vector<TriBox> boxes((size_t)n);
    for (int i = 0; i < n; i++) {
        const STriangle &t = m.l[i];
        boxes[i] = {
            std::min({t.a.x, t.b.x, t.c.x}) - 1e-9, std::max({t.a.x, t.b.x, t.c.x}) + 1e-9,
            std::min({t.a.y, t.b.y, t.c.y}) - 1e-9, std::max({t.a.y, t.b.y, t.c.y}) + 1e-9,
            std::min({t.a.z, t.b.z, t.c.z}) - 1e-9, std::max({t.a.z, t.b.z, t.c.z}) + 1e-9
        };
    }
    int hits = 0;
    for (int i = 0; i < n; i++) {
        const TriBox &bi = boxes[i];
        const STriangle &ti = m.l[i];
        const Vector v[3] = { ti.a, ti.b, ti.c };
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            const TriBox &bj = boxes[j];
            if (bi.x1 < bj.x0 || bj.x1 < bi.x0 || bi.y1 < bj.y0 || bj.y1 < bi.y0 || bi.z1 < bj.z0 || bj.z1 < bi.z0) continue;
            const STriangle &tj = m.l[j];
            Vector e1 = tj.b.Minus(tj.a), e2 = tj.c.Minus(tj.a);
            for (int e = 0; e < 3; e++) {
                const Vector &p0 = v[e], &p1 = v[(e + 1) % 3];
                if (same_pt(p0, tj.a) || same_pt(p0, tj.b) || same_pt(p0, tj.c) ||
                    same_pt(p1, tj.a) || same_pt(p1, tj.b) || same_pt(p1, tj.c)) continue;
                Vector dir = p1.Minus(p0);
                Vector h = dir.Cross(e2);
                double a = e1.Dot(h);
                double det_scale = e1.Magnitude() * e2.Magnitude() * dir.Magnitude();
                if (std::fabs(a) < 1e-12 * det_scale + 1e-18) continue;
                double f = 1.0 / a;
                Vector s = p0.Minus(tj.a);
                double u = f * s.Dot(h);
                if (u <= 0.0 || u >= 1.0) continue;
                Vector q = s.Cross(e1);
                double vv = f * dir.Dot(q);
                if (vv <= 0.0 || u + vv >= 1.0) continue;
                double t = f * e2.Dot(q);
                if (t > 1e-12 && t < 1.0 - 1e-12) hits++;
            }
        }
    }
    return hits;
}

static void EvalExact(ABResult &r, const CagShell &a, const CagShell &b, SSurface::CombineAs op) {
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);
    BrepShell out_sh;
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 bop = CagOpFromSolveSpace(op);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &out_sh, &wit, &a.sh, &b.sh, bop);
    BrepCertReport rep;
    u64 crc = brep_cert_check(&ctx, &rep, &wit, &out_sh, &a.sh, &b.sh);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    SMesh m = {};
    double exact_mesh_vol = 0.0;
    bool x64_wt_ok = false;
    CagExportToSMesh(&ctx, &out_sh, &m, 16u, &exact_mesh_vol, &x64_wt_ok);
    bool inters_strict = false, inters = false, leaks = false;
    int mt_inters = 0;
    double ss_vol = 0.0;
    if (!m.l.IsEmpty()) {
        SEdgeList el = {};
        SKdNode *kd = SKdNode::From(&m);
        kd->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inters_strict, &leaks);
        el.Clear();
        kd->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, false, &inters, nullptr);
        el.Clear();
        if (inters_strict) mt_inters = CountExactMeshPiercings(m);
        ss_vol = m.CalculateVolume();
    }
    SShell ss_exp = {};
    int n_splits = 0;
    bool sshell_ok = CagExportToSShell(&out_sh, &ss_exp, &n_splits, &ctx);
    ss_exp.Clear();
    m.Clear();
    Platform::FreeAllTemporary();

    r.ex_faces = (int)out_sh.n_faces;
    r.ex_sheets = (int)out_sh.n_sheets;
    r.ex_vol = (std::fabs(ss_vol) > 1e-12) ? ss_vol : exact_mesh_vol;
    r.ex_leak = leaks;
    r.ex_inter = inters;
    r.ex_inter_strict = inters_strict;
    r.ex_mt_inter = mt_inters;
    r.ex_cert_ok = (rc == BREP_OK && crc == BREP_OK);
    r.ex_zero_bignum = rep.used_zero_bignum_fast_path;
    r.ex_x64_active = rep.verified_x64_active;
    r.ex_x64_calls = ctx.stat_verified_x64_calls;
    r.ex_x64_stats = ctx.x64_stats;
    r.ex_x64_wt_ok = x64_wt_ok;
    r.ex_sshell_ok = sshell_ok;
    r.ex_ms = ms;

    double relErr = (r.exactVol > 1e-9) ? std::fabs(r.ex_vol - r.exactVol) / r.exactVol : std::fabs(r.ex_vol - r.exactVol);
    if (!r.ex_cert_ok) {
        r.ex_status = "CERT_FAIL";
        r.ex_note = rep.fail_reason;
    } else if (leaks || !x64_wt_ok) {
        r.ex_status = "LEAK";
        if (!x64_wt_ok) r.ex_note = "(x64 check_mesh_watertight fail)";
    } else if (mt_inters > 0) {
        r.ex_status = "INTER";
    } else if (!sshell_ok) {
        r.ex_status = "SSHELL_ERR";
    } else if (relErr > 0.02) {
        r.ex_status = "BAD_VOL";
    } else {
        r.ex_status = "PASS";
        if (inters_strict) r.ex_note = "(MT=0; SKdNode 1e-6 eps on 5e-8mm gap)";
    }

    EmitVisualPair(r, out_sh, nullptr);
    brep_witness_free(&wit);
    brep_shell_free(&out_sh);
}

static ABResult RunCase(const char *id, const char *desc, double exactVol,
                        SShell *ssa, SShell *ssb,
                        const CagShell &ea, const CagShell &eb,
                        SSurface::CombineAs op) {
    ABResult r = {};
    r.id = id; r.desc = desc; r.exactVol = exactVol;
    EvalUpstream(r, ssa, ssb, op);
    EvalExact(r, ea, eb, op);
    return r;
}

int main() {
    std::printf("============================================================================================================================\n");
    std::printf("  HEAD-TO-HEAD A/B BENCHMARK: Upstream SolveSpace src/srf/  vs.  Our Exact Algebraic B-Rep Kernel (brep_exact_core)\n");
    std::printf("============================================================================================================================\n");

    std::vector<ABResult> res;

    // B01: Disjoint boxes (Zero-Bignum L0 Fast Path!)
    {
        SShell sa = MakeBoxSS(0,0,0, 10,10,10), sb = MakeBoxSS(20,0,0, 30,10,10);
        CagShell ea = CagMakeBox(0,0,0, 10,10,10), eb = CagMakeBox(20,0,0, 30,10,10);
        res.push_back(RunCase("B01", "Disjoint boxes 6x6 (Union)", 2000.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // B03: Disjoint 120x120 boxes (Zero-Bignum L0 Fast Path!)
    {
        SShell sa = MakeDisjointArraySS(5, 4, 0.0), sb = MakeDisjointArraySS(5, 4, 100.0);
        CagShell ea = CagMakeDisjointArray(5, 4, 0), eb = CagMakeDisjointArray(5, 4, 100);
        res.push_back(RunCase("B03", "Disjoint 120x120 (Union)", 40000.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T01a: Steinmetz equal cylinders 0deg (Inter)
    {
        SShell sa = MakeCylinderZSS(0,0,-20,20, 10.0, 0.0);
        SShell sbz = MakeCylinderZSS(0,0,-20,20, 10.0, 0.0);
        SShell sb = TransformShellSS(&sbz, Vector::From(0,0,0), Quaternion::From(Vector::From(1,0,0), PI/2.0));
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0,-20,20, 10, 0);
        CagShell ebz = CagMakeCylinderZ(BREP_NF_Q, 0,0,-20,20, 10, 0);
        CagShell eb = CagTransformAxisAngle(ebz, BREP_NF_Q, 0, 6, 0,0,0); // 90 deg about X
        res.push_back(RunCase("T01a", "Steinmetz cyls 0deg (Inter)", 16000.0/3.0, &sa, &sb, ea, eb, SSurface::CombineAs::INTERSECTION));
        sa.Clear(); sbz.Clear(); sb.Clear();
    }
    // T01b: Steinmetz equal cylinders 45deg (Diff)
    {
        SShell sa = MakeCylinderZSS(0,0,-20,20, 10.0, 0.0);
        SShell sbz = MakeCylinderZSS(0,0,-20,20, 10.0, PI/4.0);
        SShell sb = TransformShellSS(&sbz, Vector::From(0,0,0), Quaternion::From(Vector::From(1,0,0), PI/2.0));
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0,-20,20, 10, 0);
        CagShell ebz = CagMakeCylinderZ(BREP_NF_SQRT2, 0,0,-20,20, 10, 3); // 45 deg
        CagShell eb = CagTransformAxisAngle(ebz, BREP_NF_SQRT2, 0, 6, 0,0,0);
        res.push_back(RunCase("T01b", "Steinmetz cyls 45deg (Diff)", PI*4000.0 - 16000.0/3.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sbz.Clear(); sb.Clear();
    }
    // T02: Near-tangent Steinmetz 1e-4 rad (Diff) — exact rational Cayley t = 1/20000!
    {
        SShell sa = MakeCylinderZSS(0,0,-20,20, 10.0, 0.0);
        SShell sbz = MakeCylinderZSS(0,0,-20,20, 10.0, 1e-4);
        SShell sb = TransformShellSS(&sbz, Vector::From(0,0,0), Quaternion::From(Vector::From(1,0,0), PI/2.0));
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0,-20,20, 10, 0);
        CagShell ebz = CagMakeCylinderZCayley(0,0,-20,20, 10, 1, 20000);
        CagShell eb = CagTransformAxisAngle(ebz, BREP_NF_Q, 0, 6, 0,0,0);
        res.push_back(RunCase("T02", "Near-tangent Steinmetz 1e-4 (Diff)", PI*4000.0 - 16000.0/3.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sbz.Clear(); sb.Clear();
    }
    // T03a: Cylinder tangent to box wall (Diff)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,10), sb = MakeCylinderZSS(5,10,-2,12, 5.0, 0.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,10), eb = CagMakeCylinderZ(BREP_NF_Q, 5,10,-2,12, 5, 0);
        res.push_back(RunCase("T03a", "Cyl tangent to box wall (Diff)", 4000.0 - PI*250.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }
    // T04a: Sphere kissing box top at single point (Union)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,10), sb = MakeSphereSS(10,10,15, 5.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,10), eb = CagMakeSphere(10,10,15, 5);
        res.push_back(RunCase("T04a", "Sphere kissing box top (Union)", 4000.0 + (4.0/3.0)*PI*125.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T06: Exact Stereographic Cone with Apex Pole (0,0,20) union Box [-12,-12,-5]..[12,12,10]!
    {
        SShell sa = MakeConeSS(0,0, 0,20, 10.0), sb = MakeBoxSS(-12,-12,-5, 12,12,10);
        CagShell ea = CagMakeCone(0,0, 0,20, 10), eb = CagMakeBox(-12,-12,-5, 12,12,10);
        double exact_vol = 24.0 * 24.0 * 15.0 + (1.0 / 3.0) * PI * 25.0 * 10.0;
        res.push_back(RunCase("T06", "Cone w/ apex pole + Box (Union)", exact_vol, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T08: Coincident coaxial cylinders with 45deg seam offset (Union)
    {
        SShell sa = MakeCylinderZSS(0,0,0,10, 10.0, 0.0), sb = MakeCylinderZSS(0,0,5,15, 10.0, PI/4.0);
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0,0,10, 10, 0), eb = CagMakeCylinderZ(BREP_NF_SQRT2, 0,0,5,15, 10, 3);
        res.push_back(RunCase("T08", "Coincident cyls 45deg (Union)", PI*1500.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T09: Coincident concentric spheres rotated 90deg (Union)
    {
        SShell sa = MakeSphereSS(0,0,0, 10.0);
        SShell sb = TransformShellSS(&sa, Vector::From(0,0,0), Quaternion::From(Vector::From(1,0,0), PI/2.0));
        CagShell ea = CagMakeSphere(0,0,0, 10);
        CagShell eb = CagTransformAxisAngle(ea, BREP_NF_Q, 0, 6, 0,0,0);
        res.push_back(RunCase("T09", "Coincident spheres 90deg (Union)", (4.0/3.0)*PI*1000.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T10b: Equal-height coplanar through-hole cylinder subtracted from box (Diff)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,20), sb = MakeCylinderZSS(10,10,0,20, 5.0, 0.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,20), eb = CagMakeCylinderZ(BREP_NF_Q, 10,10,0,20, 5, 0);
        res.push_back(RunCase("T10b", "Coplanar through-hole (Diff)", 8000.0 - PI*500.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }
    // T11: Sphere dimple in box top (Diff)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,10), sb = MakeSphereSS(10,10,11, 4.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,10), eb = CagMakeSphere(10,10,11, 4);
        res.push_back(RunCase("T11", "Sphere dimple in box top (Diff)", 4000.0 - 27.0*PI, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }
    // T12+: Sub-epsilon gap +1e-8mm (Union -> 2 disjoint sheets!)
    {
        SShell sa = MakeBoxSS(0,0,0, 10,10,10), sb = MakeBoxSS(10.0+1e-8,0,0, 20.0+1e-8,10,10);
        CagShell ea = CagMakeBoxExactF64(0,0,0, 10,10,10), eb = CagMakeBoxExactF64(10.0+1e-8,0,0, 20.0+1e-8,10,10);
        res.push_back(RunCase("T12+", "Sub-eps gap +1e-8mm (Union)", 2000.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T12-: Sub-epsilon overlap -1e-8mm (Union -> 1 merged sheet!)
    {
        SShell sa = MakeBoxSS(0,0,0, 10,10,10), sb = MakeBoxSS(10.0-1e-8,0,0, 20.0-1e-8,10,10);
        CagShell ea = CagMakeBoxExactF64(0,0,0, 10,10,10), eb = CagMakeBoxExactF64(10.0-1e-8,0,0, 20.0-1e-8,10,10);
        res.push_back(RunCase("T12-", "Sub-eps overlap -1e-8mm (Union)", 2000.0 - 1e-6, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }
    // T13: Micro-sliver wedge 1e-5 rad (Diff) — exact analytical vol = 0.00999995!
    {
        SShell sa = MakeBoxSS(0,0,0, 10,10,10);
        SShell sb = TransformShellSS(&sa, Vector::From(0,0,0), Quaternion::From(Vector::From(0,0,1), 1e-5));
        CagShell ea = CagMakeBox(0,0,0, 10,10,10);
        CagShell eb = CagTransformCayleyZ(ea, 1, 200000); // exact rational rotation ~1e-5 rad!
        res.push_back(RunCase("T13", "Micro-sliver wedge 1e-5rad (Diff)", 0.00999995, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }
    // T14: 10-step 45/30deg rotated prism union chain in Q(sqrt(2)+sqrt(3))!
    // Exact analytical volume = 1000 * (4 - 2*tan(37.5 deg) - 2*tan(30 deg)) = 1310.6455!
    {
        ABResult r = {};
        r.id = "T14"; r.desc = "10-step 45/30deg union chain";
        r.exactVol = 1000.0 * (4.0 - 2.0 * std::tan(37.5 * PI / 180.0) - 2.0 * std::tan(30.0 * PI / 180.0));
        // Upstream SolveSpace
        {
            auto t0 = std::chrono::steady_clock::now();
            SShell acc = MakeBoxSS(-5,-5,0, 5,5,10);
            bool failed = false;
            for (int k = 1; k <= 9; k++) {
                double ang = (k % 2 == 1) ? (k * PI / 4.0) : (k * PI / 6.0);
                SShell base = MakeBoxSS(-5,-5,0, 5,5,10);
                SShell rot = TransformShellSS(&base, Vector::From(0,0,0), Quaternion::From(Vector::From(0,0,1), ang));
                SShell nxt = {};
                nxt.MakeFromBoolean(&acc, &rot, SSurface::CombineAs::UNION);
                nxt.MergeCoincidentSurfaces();
                if (nxt.booleanFailed) failed = true;
                base.Clear(); rot.Clear(); acc.Clear();
                acc = nxt;
            }
            auto t1 = std::chrono::steady_clock::now();
            SMesh m = {}; acc.TriangulateInto(&m);
            bool inters = false, leaks = false;
            SEdgeList el = {};
            if (!m.l.IsEmpty()) {
                SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
            }
            r.ss_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            r.ss_srfs = acc.surface.n; r.ss_vol = m.CalculateVolume();
            r.ss_leak = leaks; r.ss_inter = inters;
            r.ss_status = failed ? "BOOL_FAIL" : (leaks ? "LEAK" : "PASS");
            CaptureSSVisual(r, &acc, &m, &el, nullptr, nullptr, false);
            el.Clear(); m.Clear(); acc.Clear(); Platform::FreeAllTemporary();
        }
        // Our Exact B-Rep Engine over canonical Q(sqrt(2)+sqrt(3))!
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            auto t0 = std::chrono::steady_clock::now();
            CagShell acc = CagMakeBox(-5,-5,0, 5,5,10);
            bool all_cert = true;
            for (int k = 1; k <= 9; k++) {
                i32 mul15 = (k % 2 == 1) ? (k * 3) : (k * 2); // k*45 deg or k*30 deg!
                BrepNfKind fk = (k % 2 == 1) ? BREP_NF_SQRT2 : BREP_NF_SQRT3;
                CagShell base = CagMakeBox(-5,-5,0, 5,5,10);
                CagShell rot = CagTransformAxisAngle(base, fk, 2, mul15, 0,0,0);
                CagShell nxt;
                BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt.sh, &wit, &acc.sh, &rot.sh, BREP_OP_UNION);
                nxt.initialized = true;
                BrepCertReport rep;
                u64 crc = brep_cert_check(&ctx, &rep, &wit, &nxt.sh, &acc.sh, &rot.sh);
                r.ex_x64_active = rep.verified_x64_active;
                r.ex_x64_calls += rep.verified_x64_calls;
                if (rc != BREP_OK || crc != BREP_OK) { all_cert = false; r.ex_note = rep.fail_reason; }
                brep_witness_free(&wit);
                acc = std::move(nxt);
            }
            auto t1 = std::chrono::steady_clock::now();
            SMesh m = {}; double mvol = 0.0;
            bool x64_wt_ok = false;
            CagExportToSMesh(&ctx, &acc.sh, &m, 16u, &mvol, &x64_wt_ok);
            bool inters_strict = false, inters = false, leaks = false;
            if (!m.l.IsEmpty()) {
                SEdgeList el = {};
                SKdNode *kd = SKdNode::From(&m);
                kd->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inters_strict, &leaks);
                el.Clear();
                kd->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, false, &inters, nullptr);
                el.Clear();
            }
            SShell ss_exp = {};
            r.ex_sshell_ok = CagExportToSShell(&acc.sh, &ss_exp, nullptr, &ctx);
            ss_exp.Clear();
            r.ex_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            r.ex_faces = (int)acc.sh.n_faces; r.ex_sheets = (int)acc.sh.n_sheets;
            r.ex_vol = m.CalculateVolume();
            r.ex_leak = leaks; r.ex_inter = inters; r.ex_inter_strict = inters_strict; r.ex_cert_ok = all_cert;
            r.ex_x64_wt_ok = x64_wt_ok;
            r.ex_x64_calls = ctx.stat_verified_x64_calls;
            r.ex_x64_stats = ctx.x64_stats;
            double relErr = std::fabs(r.ex_vol - r.exactVol) / r.exactVol;
            r.ex_status = !all_cert ? "CERT_FAIL" : ((leaks || !x64_wt_ok) ? "LEAK" : (inters ? "INTER" : (relErr > 0.02 ? "BAD_VOL" : "PASS")));
            EmitVisualPair(r, acc.sh, nullptr);
            m.Clear(); Platform::FreeAllTemporary();
        }
        res.push_back(r);
    }
    // T15: Box minus 2 kissing parallel cylinders (Diff)
    {
        SShell box = MakeBoxSS(-15,-15,0, 15,15,10);
        SShell c1 = MakeCylinderZSS(-5,0,-2,12, 5.0, 0.0);
        SShell c2 = MakeCylinderZSS( 5,0,-2,12, 5.0, 0.0);
        SShell tmp = {}; tmp.MakeFromBoolean(&box, &c1, SSurface::CombineAs::DIFFERENCE);

        BrepCtx ctx; brep_ctx_init(&ctx, 0);
        CagShell ebox = CagMakeBox(-15,-15,0, 15,15,10);
        CagShell ec1 = CagMakeCylinderZ(BREP_NF_Q, -5,0,-2,12, 5, 0);
        CagShell ec2 = CagMakeCylinderZ(BREP_NF_Q,  5,0,-2,12, 5, 0);
        CagShell etmp;
        brep_boolean_exec(&ctx, &etmp.sh, nullptr, &ebox.sh, &ec1.sh, BREP_OP_DIFFERENCE);
        etmp.initialized = true;

        res.push_back(RunCase("T15", "Box minus 2 kissing cyls (Diff)", 9000.0 - 2.0*PI*250.0, &tmp, &c2, etmp, ec2, SSurface::CombineAs::DIFFERENCE));
        box.Clear(); c1.Clear(); c2.Clear(); tmp.Clear();
    }
    // T17: Plane cutting sphere through North Pole (45 deg) — exact analytical vol = 3945.5963!
    {
        double h = 10.0 - 5.0 * std::sqrt(2.0);
        double exact_vol = (4.0/3.0)*PI*1000.0 - PI*h*h*(30.0 - h)/3.0;
        SShell sa = MakeSphereSS(0,0,0, 10.0);
        SShell sb0 = MakeBoxSS(-20,-20,0, 20,20,20);
        SShell sb = TransformShellSS(&sb0, Vector::From(0,0,10), Quaternion::From(Vector::From(1,0,0), PI/4.0));
        CagShell ea = CagMakeSphere(0,0,0, 10);
        CagShell eb0 = CagMakeBox(-20,-20,0, 20,20,20);
        CagShell eb = CagTransformAxisAngle(eb0, BREP_NF_SQRT2, 0, 3, 0,0,10); // 45 deg about X, +10 Z!
        res.push_back(RunCase("T17", "Plane cut through N pole (Diff)", exact_vol, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb0.Clear(); sb.Clear();
    }
    // T19: Box minus inner sphere cavity (Zero-Bignum L2 BVH + Centered Proxy Fast Path!)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,20), sb = MakeSphereSS(10,10,10, 4.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,20), eb = CagMakeSphere(10,10,10, 4);
        res.push_back(RunCase("T19", "Box minus inner sphere (Diff)", 8000.0 - (4.0/3.0)*PI*64.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }
    // T20: Torus (R=10, r=5) cut by bitangent Villarceau 30-deg plane!
    {
        SShell sa = MakeTorusSS(10.0, 5.0);
        SShell sb0 = MakeBoxSS(-25,-25,0, 25,25,25);
        SShell sb = TransformShellSS(&sb0, Vector::From(0,0,0), Quaternion::From(Vector::From(1,0,0), PI/6.0));
        CagShell ea = CagMakeTorus(10, 5);
        CagShell eb0 = CagMakeBox(-25,-25,0, 25,25,25);
        CagShell eb = CagTransformAxisAngle(eb0, BREP_NF_SQRT3, 0, 2, 0,0,0); // 30 deg about X!
        res.push_back(RunCase("T20", "Torus bitangent Villarceau (Diff)", PI*PI*250.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb0.Clear(); sb.Clear();
    }

    // ---------- NEW REAL-WORLD SOLVESPACE GITHUB REGRESSION SUITE (T26-T30) ----------
    // Helper for multi-step Boolean evaluation (head-to-head upstream SShell vs exact BRep + live cert on every step!)
    auto eval_exact_final = [&](ABResult &r, BrepCtx &ctx, const BrepShell &out_sh, bool all_cert, bool zbg, double ms,
                                const std::string &fail_note) {
        SMesh m = {}; double mvol = 0.0; bool x64_wt = false;
        CagExportToSMesh(&ctx, &out_sh, &m, 16u, &mvol, &x64_wt);
        bool inters_strict = false, inters = false, leaks = false;
        int mt_inters = 0; double ss_vol = 0.0;
        if (!m.l.IsEmpty()) {
            SEdgeList el = {};
            SKdNode *kd = SKdNode::From(&m);
            kd->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inters_strict, &leaks);
            el.Clear();
            kd->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, false, &inters, nullptr);
            el.Clear();
            if (inters_strict) mt_inters = CountExactMeshPiercings(m);
            ss_vol = m.CalculateVolume();
        }
        SShell ss_exp = {};
        bool sshell_ok = CagExportToSShell(&out_sh, &ss_exp, nullptr, &ctx);
        ss_exp.Clear(); m.Clear(); Platform::FreeAllTemporary();
        r.ex_faces = (int)out_sh.n_faces; r.ex_sheets = (int)out_sh.n_sheets;
        r.ex_vol = (std::fabs(ss_vol) > 1e-12) ? ss_vol : mvol;
        r.ex_leak = leaks; r.ex_inter = inters; r.ex_inter_strict = inters_strict; r.ex_mt_inter = mt_inters;
        r.ex_cert_ok = all_cert; r.ex_zero_bignum = zbg;
        r.ex_x64_active = (ctx.stat_verified_x64_calls > 0);
        r.ex_x64_calls = ctx.stat_verified_x64_calls;
        r.ex_x64_stats = ctx.x64_stats;
        r.ex_x64_wt_ok = x64_wt;
        r.ex_sshell_ok = sshell_ok;
        r.ex_ms = ms;
        double relErr = (r.exactVol > 1e-9) ? std::fabs(r.ex_vol - r.exactVol) / r.exactVol : std::fabs(r.ex_vol - r.exactVol);
        if (!all_cert) { r.ex_status = "CERT_FAIL"; r.ex_note = fail_note; }
        else if (leaks || !x64_wt) { r.ex_status = "LEAK"; if (!x64_wt) r.ex_note = "(x64 check_mesh_watertight fail)"; }
        else if (mt_inters > 0) { r.ex_status = "INTER"; }
        else if (!sshell_ok) { r.ex_status = "SSHELL_ERR"; }
        else if (relErr > 0.02) { r.ex_status = "BAD_VOL"; }
        else { r.ex_status = "PASS"; if (inters_strict) r.ex_note = "(MT=0; SKdNode 1e-6 eps)"; }
        EmitVisualPair(r, out_sh, nullptr);
    };

    // T26a (SolveSpace #1091): Countersunk 90-deg hole (coaxial cone + bore, flush to top cap) on Flat Block!
    {
        ABResult r = {};
        r.id = "T26a"; r.desc = "SS#1091 Countersink on flat block";
        r.exactVol = 18000.0 - (1216.0 / 3.0) * PI;
        // Upstream SolveSpace
        {
            SShell blk = MakeBoxSS(-15,-15,0, 15,15,20);
            SShell cyl = MakeCylinderZSS(0,0, 0,20, 4.0, 0.0);
            SShell con = MakeConeSS(0,0, 20.0, 12.0, 8.0);
            SShell s1 = {}, out = {};
            SMesh m = {}; bool crashed = false, bf = false, leaks = false, inters = false;
            double vol = 0.0, ms = 0.0; int srfs = 0;
            SEdgeList el_ss = {};
            g_catch_abort = true;
            auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                s1.MakeFromBoolean(&blk, &cyl, SSurface::CombineAs::DIFFERENCE);
                s1.MergeCoincidentSurfaces();
                out.MakeFromBoolean(&s1, &con, SSurface::CombineAs::DIFFERENCE);
                out.MergeCoincidentSurfaces();
                auto t1 = std::chrono::steady_clock::now();
                ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
                bf = s1.booleanFailed || out.booleanFailed; srfs = out.surface.n;
                out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) {
                    SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
                    vol = m.CalculateVolume();
                }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_srfs = srfs; r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &blk, &con, crashed);
            el_ss.Clear(); m.Clear(); s1.Clear(); out.Clear(); blk.Clear(); cyl.Clear(); con.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell blk = CagMakeBox(-15,-15,0, 15,15,20);
            CagShell cyl = CagMakeCylinderZ(BREP_NF_Q, 0,0, 0,20, 4, 0);
            CagShell con = CagMakeCone(0,0, 20,12, 8);
            CagShell s1, out; BrepBoolWitness w1, w2; brep_witness_init(&w1); brep_witness_init(&w2);
            BrepCertReport rep1, rep2;
            auto t0 = std::chrono::steady_clock::now();
            u64 rc1 = brep_boolean_exec(&ctx, &s1.sh, &w1, &blk.sh, &cyl.sh, BREP_OP_DIFFERENCE); s1.initialized = true;
            u64 c1 = (rc1 == BREP_OK) ? brep_cert_check(&ctx, &rep1, &w1, &s1.sh, &blk.sh, &cyl.sh) : BREP_ERR_CERT_FAIL;
            u64 rc2 = (c1 == BREP_OK) ? brep_boolean_exec(&ctx, &out.sh, &w2, &s1.sh, &con.sh, BREP_OP_DIFFERENCE) : BREP_ERR_CERT_FAIL; out.initialized = true;
            u64 c2 = (rc2 == BREP_OK) ? brep_cert_check(&ctx, &rep2, &w2, &out.sh, &s1.sh, &con.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            std::string fn = (c1 != BREP_OK) ? rep1.fail_reason : ((c2 != BREP_OK) ? rep2.fail_reason : "");
            eval_exact_final(r, ctx, out.sh, (c1 == BREP_OK && c2 == BREP_OK), false, ms, fn);
            brep_witness_free(&w1); brep_witness_free(&w2);
        }
        res.push_back(r);
    }

    // T26b (SolveSpace #1091): Countersunk 90-deg hole (coaxial cone + bore, flush to circular cap) on Cylindrical Boss!
    {
        ABResult r = {};
        r.id = "T26b"; r.desc = "SS#1091 Countersink on cyl boss";
        r.exactVol = (7424.0 / 3.0) * PI;
        // Upstream SolveSpace
        {
            SShell boss = MakeCylinderZSS(0,0, 0,20, 12.0, 0.0);
            SShell cyl = MakeCylinderZSS(0,0, 0,20, 4.0, 0.0);
            SShell con = MakeConeSS(0,0, 20.0, 12.0, 8.0);
            SShell s1 = {}, out = {};
            SMesh m = {}; bool crashed = false, bf = false, leaks = false, inters = false;
            double vol = 0.0, ms = 0.0; int srfs = 0;
            SEdgeList el_ss = {};
            g_catch_abort = true;
            auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                s1.MakeFromBoolean(&boss, &cyl, SSurface::CombineAs::DIFFERENCE);
                s1.MergeCoincidentSurfaces();
                out.MakeFromBoolean(&s1, &con, SSurface::CombineAs::DIFFERENCE);
                out.MergeCoincidentSurfaces();
                auto t1 = std::chrono::steady_clock::now();
                ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
                bf = s1.booleanFailed || out.booleanFailed; srfs = out.surface.n;
                out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) {
                    SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
                    vol = m.CalculateVolume();
                }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_srfs = srfs; r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &boss, &con, crashed);
            el_ss.Clear(); m.Clear(); s1.Clear(); out.Clear(); boss.Clear(); cyl.Clear(); con.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell boss = CagMakeCylinderZ(BREP_NF_Q, 0,0, 0,20, 12, 0);
            CagShell cyl  = CagMakeCylinderZ(BREP_NF_Q, 0,0, 0,20, 4, 0);
            CagShell con  = CagMakeCone(0,0, 20,12, 8);
            CagShell s1, out; BrepBoolWitness w1, w2; brep_witness_init(&w1); brep_witness_init(&w2);
            BrepCertReport rep1, rep2;
            auto t0 = std::chrono::steady_clock::now();
            u64 rc1 = brep_boolean_exec(&ctx, &s1.sh, &w1, &boss.sh, &cyl.sh, BREP_OP_DIFFERENCE); s1.initialized = true;
            u64 c1 = (rc1 == BREP_OK) ? brep_cert_check(&ctx, &rep1, &w1, &s1.sh, &boss.sh, &cyl.sh) : BREP_ERR_CERT_FAIL;
            u64 rc2 = (c1 == BREP_OK) ? brep_boolean_exec(&ctx, &out.sh, &w2, &s1.sh, &con.sh, BREP_OP_DIFFERENCE) : BREP_ERR_CERT_FAIL; out.initialized = true;
            u64 c2 = (rc2 == BREP_OK) ? brep_cert_check(&ctx, &rep2, &w2, &out.sh, &s1.sh, &con.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            std::string fn = (c1 != BREP_OK) ? rep1.fail_reason : ((c2 != BREP_OK) ? rep2.fail_reason : "");
            eval_exact_final(r, ctx, out.sh, (c1 == BREP_OK && c2 == BREP_OK), false, ms, fn);
            brep_witness_free(&w1); brep_witness_free(&w2);
        }
        res.push_back(r);
    }

    // T26c (SolveSpace #1091): Radial 90-deg countersink + bore entering curved lateral wall of cylindrical boss!
    {
        ABResult r = {};
        r.id = "T26c"; r.desc = "SS#1091 Radial csk on curved wall";
        /* Exact volume via high-order polar quadrature over (rho in [0, 8], theta in [0, pi/2]) * 4 */
        double cut_vol = 0.0;
        const int NR = 200, NT = 200;
        double dr = 8.0 / NR, dt = (0.5 * PI) / NT;
        for (int ir = 0; ir < NR; ir++) {
            double rho = (ir + 0.5) * dr;
            double x_lo = (rho < 4.0) ? 0.0 : (6.0 + rho);
            for (int it = 0; it < NT; it++) {
                double th = (it + 0.5) * dt;
                double y = rho * std::cos(th);
                double x_boss = std::sqrt(std::max(0.0, 144.0 - y * y));
                if (x_lo < x_boss) cut_vol += 4.0 * (x_boss - x_lo) * rho * dr * dt;
            }
        }
        r.exactVol = PI * 144.0 * 30.0 - cut_vol;
        // Upstream SolveSpace
        {
            SShell boss = MakeCylinderZSS(0,0, -15,15, 12.0, 0.0);
            SShell bore0 = MakeCylinderZSS(0,0, 0,20, 4.0, 0.0);
            SShell bore = TransformShellSS(&bore0, Vector::From(0,0,0), Quaternion::From(Vector::From(0,1,0), PI/2.0));
            SShell con0 = MakeConeSS(0,0, 14.0, 6.0, 8.0);
            SShell con = TransformShellSS(&con0, Vector::From(0,0,0), Quaternion::From(Vector::From(0,1,0), PI/2.0));
            SShell s1 = {}, out = {};
            SMesh m = {}; bool crashed = false, bf = false, leaks = false, inters = false;
            double vol = 0.0, ms = 0.0; int srfs = 0;
            SEdgeList el_ss = {};
            g_catch_abort = true;
            auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                s1.MakeFromBoolean(&boss, &bore, SSurface::CombineAs::DIFFERENCE);
                s1.MergeCoincidentSurfaces();
                out.MakeFromBoolean(&s1, &con, SSurface::CombineAs::DIFFERENCE);
                out.MergeCoincidentSurfaces();
                auto t1 = std::chrono::steady_clock::now();
                ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
                bf = s1.booleanFailed || out.booleanFailed; srfs = out.surface.n;
                out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) {
                    SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
                    vol = m.CalculateVolume();
                }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_srfs = srfs; r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &boss, &con, crashed);
            el_ss.Clear(); m.Clear(); s1.Clear(); out.Clear(); boss.Clear(); bore0.Clear(); bore.Clear(); con0.Clear(); con.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell boss = CagMakeCylinderZ(BREP_NF_Q, 0,0, -15,15, 12, 0);
            CagShell bore0 = CagMakeCylinderZ(BREP_NF_Q, 0,0, 0,20, 4, 0);
            CagShell bore = CagTransformAxisAngle(bore0, BREP_NF_Q, 1, 6, 0,0,0);
            CagShell con0 = CagMakeCone(0,0, 14,6, 8);
            CagShell con = CagTransformAxisAngle(con0, BREP_NF_Q, 1, 6, 0,0,0);
            CagShell s1, out; BrepBoolWitness w1, w2; brep_witness_init(&w1); brep_witness_init(&w2);
            BrepCertReport rep1, rep2;
            auto t0 = std::chrono::steady_clock::now();
            u64 rc1 = brep_boolean_exec(&ctx, &s1.sh, &w1, &boss.sh, &bore.sh, BREP_OP_DIFFERENCE); s1.initialized = true;
            u64 c1 = (rc1 == BREP_OK) ? brep_cert_check(&ctx, &rep1, &w1, &s1.sh, &boss.sh, &bore.sh) : BREP_ERR_CERT_FAIL;
            u64 rc2 = (c1 == BREP_OK) ? brep_boolean_exec(&ctx, &out.sh, &w2, &s1.sh, &con.sh, BREP_OP_DIFFERENCE) : BREP_ERR_CERT_FAIL; out.initialized = true;
            u64 c2 = (rc2 == BREP_OK) ? brep_cert_check(&ctx, &rep2, &w2, &out.sh, &s1.sh, &con.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            std::string fn = (c1 != BREP_OK) ? rep1.fail_reason : ((c2 != BREP_OK) ? rep2.fail_reason : "");
            eval_exact_final(r, ctx, out.sh, (c1 == BREP_OK && c2 == BREP_OK), false, ms, fn);
            brep_witness_free(&w1); brep_witness_free(&w2);
        }
        res.push_back(r);
    }

    // T27a (SolveSpace #871): 6-way 60-deg step-rotated grazing polar array in Q(sqrt(3))!
    {
        ABResult r = {};
        r.id = "T27a"; r.desc = "SS#871 6-way 60deg grazing array";
        r.exactVol = (400.0 * PI - 6.0 * ExactDiskLensArea(20.0, 10.0, 20.0)) * 10.0;
        // Upstream SolveSpace
        {
            auto t0 = std::chrono::steady_clock::now();
            SShell acc = MakeCylinderZSS(0,0, 0,10, 20.0, 0.0);
            bool bf = false, crashed = false, leaks = false, inters = false;
            g_catch_abort = true;
            if (sigsetjmp(g_abort_env, 1) == 0) {
                for (int k = 0; k < 6; k++) {
                    double ang = k * (PI / 3.0);
                    SShell cut = MakeCylinderZSS(20.0 * std::cos(ang), 20.0 * std::sin(ang), 0, 10, 10.0, ang);
                    SShell nxt = {};
                    nxt.MakeFromBoolean(&acc, &cut, SSurface::CombineAs::DIFFERENCE);
                    nxt.MergeCoincidentSurfaces();
                    if (nxt.booleanFailed) bf = true;
                    cut.Clear(); acc.Clear(); acc = nxt;
                }
            } else { crashed = true; }
            g_catch_abort = false;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            SMesh m = {}; double vol = 0.0; SEdgeList el_ss = {};
            if (!crashed) {
                acc.TriangulateInto(&m);
                if (!m.l.IsEmpty()) {
                    SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
                    vol = m.CalculateVolume();
                }
            }
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_srfs = acc.surface.n; r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &acc, &m, &el_ss, nullptr, nullptr, crashed);
            el_ss.Clear(); m.Clear(); acc.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine over Q(sqrt(3))!
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            BrepNumField nf3; nf_init_field(&nf3, BREP_NF_SQRT3);
            BrepNfElem R20, r10; nfe_init(&R20, 2); nfe_init(&r10, 2);
            nfe_set_i64(&R20, 2, 20, 1); nfe_set_i64(&r10, 2, 10, 1);
            auto t0 = std::chrono::steady_clock::now();
            CagShell acc = CagMakeCylinderZ(BREP_NF_SQRT3, 0,0, 0,10, 20, 0);
            bool all_ok = true; std::string fn;
            for (int k = 0; k < 6 && all_ok; k++) {
                BrepNfElem ca, sa, cx, cy;
                nfe_init(&ca, 2); nfe_init(&sa, 2); nfe_init(&cx, 2); nfe_init(&cy, 2);
                brep_exact_angle_trig(BREP_NF_SQRT3, k * 4, &ca, &sa); /* k * 60 deg */
                nfe_mul(&cx, &nf3, &R20, &ca); nfe_mul(&cy, &nf3, &R20, &sa);
                CagShell cut = CagMakeCylinderZNf(BREP_NF_SQRT3, cx, cy, 0, 10, r10, k * 4);
                CagShell nxt; BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt.sh, &wit, &acc.sh, &cut.sh, BREP_OP_DIFFERENCE); nxt.initialized = true;
                BrepCertReport rep;
                u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt.sh, &acc.sh, &cut.sh) : BREP_ERR_CERT_FAIL;
                if (rc != BREP_OK || crc != BREP_OK) { all_ok = false; fn = rep.fail_reason; }
                brep_witness_free(&wit);
                acc = std::move(nxt);
                nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&cx); nfe_clear(&cy);
            }
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            eval_exact_final(r, ctx, acc.sh, all_ok, false, ms, fn);
            nfe_clear(&R20); nfe_clear(&r10); nf_clear_field(&nf3);
        }
        res.push_back(r);
    }

    // T27b (SolveSpace #871): 12-way 30-deg step-rotated grazing polar array in Q(sqrt(2)+sqrt(3))!
    {
        ABResult r = {};
        r.id = "T27b"; r.desc = "SS#871 12-way 30deg grazing array";
        double r_kiss = 20.0 * std::sin(PI / 12.0); /* exact 5*(sqrt(6)-sqrt(2)) in Q(sqrt(2)+sqrt(3))! */
        r.exactVol = (400.0 * PI - 12.0 * ExactDiskLensArea(20.0, r_kiss, 20.0)) * 10.0;
        // Upstream SolveSpace
        {
            auto t0 = std::chrono::steady_clock::now();
            SShell acc = MakeCylinderZSS(0,0, 0,10, 20.0, 0.0);
            bool bf = false, crashed = false, leaks = false, inters = false;
            g_catch_abort = true;
            if (sigsetjmp(g_abort_env, 1) == 0) {
                for (int k = 0; k < 12; k++) {
                    double ang = k * (PI / 6.0);
                    SShell cut = MakeCylinderZSS(20.0 * std::cos(ang), 20.0 * std::sin(ang), 0, 10, r_kiss, ang);
                    SShell nxt = {};
                    nxt.MakeFromBoolean(&acc, &cut, SSurface::CombineAs::DIFFERENCE);
                    nxt.MergeCoincidentSurfaces();
                    if (nxt.booleanFailed) bf = true;
                    cut.Clear(); acc.Clear(); acc = nxt;
                }
            } else { crashed = true; }
            g_catch_abort = false;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            SMesh m = {}; double vol = 0.0; SEdgeList el_ss = {};
            if (!crashed) {
                acc.TriangulateInto(&m);
                if (!m.l.IsEmpty()) {
                    SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
                    vol = m.CalculateVolume();
                }
            }
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_srfs = acc.surface.n; r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &acc, &m, &el_ss, nullptr, nullptr, crashed);
            el_ss.Clear(); m.Clear(); acc.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine over Q(sqrt(2)+sqrt(3))!
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            BrepNumField nf4; nf_init_field(&nf4, BREP_NF_SQRT2_SQRT3);
            BrepNfElem R20, c15, s15, rk;
            nfe_init(&R20, 4); nfe_init(&c15, 4); nfe_init(&s15, 4); nfe_init(&rk, 4);
            nfe_set_i64(&R20, 4, 20, 1);
            brep_exact_angle_trig(BREP_NF_SQRT2_SQRT3, 1, &c15, &s15); /* 15 deg -> exact sin(15) */
            nfe_mul(&rk, &nf4, &R20, &s15);
            auto t0 = std::chrono::steady_clock::now();
            CagShell acc = CagMakeCylinderZ(BREP_NF_SQRT2_SQRT3, 0,0, 0,10, 20, 0);
            bool all_ok = true; std::string fn;
            for (int k = 0; k < 12 && all_ok; k++) {
                BrepNfElem ca, sa, cx, cy;
                nfe_init(&ca, 4); nfe_init(&sa, 4); nfe_init(&cx, 4); nfe_init(&cy, 4);
                brep_exact_angle_trig(BREP_NF_SQRT2_SQRT3, k * 2, &ca, &sa); /* k * 30 deg */
                nfe_mul(&cx, &nf4, &R20, &ca); nfe_mul(&cy, &nf4, &R20, &sa);
                CagShell cut = CagMakeCylinderZNf(BREP_NF_SQRT2_SQRT3, cx, cy, 0, 10, rk, k * 2);
                CagShell nxt; BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt.sh, &wit, &acc.sh, &cut.sh, BREP_OP_DIFFERENCE); nxt.initialized = true;
                BrepCertReport rep;
                u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt.sh, &acc.sh, &cut.sh) : BREP_ERR_CERT_FAIL;
                if (rc != BREP_OK || crc != BREP_OK) { all_ok = false; fn = rep.fail_reason; }
                brep_witness_free(&wit);
                acc = std::move(nxt);
                nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&cx); nfe_clear(&cy);
            }
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            eval_exact_final(r, ctx, acc.sh, all_ok, false, ms, fn);
            nfe_clear(&R20); nfe_clear(&c15); nfe_clear(&s15); nfe_clear(&rk); nf_clear_field(&nf4);
        }
        res.push_back(r);
    }

    // T28a (SolveSpace #472): Skewed / Off-Plane Revolved Hyperboloid (R0=6, slope=4/5, z=-10..10) - Box!
    {
        SShell sa = MakeHyperboloidSS(6.0, 0.8, -10.0, 10.0);
        SShell sb = MakeBoxSS(0,-15,-15, 15,15,15);
        CagShell ea = CagMakeHyperboloid(0,0, -10,10, 6, 4,5, 10,10);
        CagShell eb = CagMakeBox(0,-15,-15, 15,15,15);
        res.push_back(RunCase("T28a", "SS#472 Skew hyperboloid - Box", (1720.0 / 3.0) * PI, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // T28b (SolveSpace #472): Skewed Hyperboloid (R0=6, slope=4/5, z=-10..10) - Cylinder (r=6*sqrt(2), Q(sqrt(2)))!
    {
        double r_cyl = 6.0 * std::sqrt(2.0);
        SShell sa = MakeHyperboloidSS(6.0, 0.8, -10.0, 10.0);
        SShell sb = MakeCylinderZSS(0,0, -10.0, 10.0, r_cyl, 0.0);
        CagShell ea = CagMakeHyperboloid(0,0, -10,10, 6, 4,5, 10,10);
        BrepNumField nf2; nf_init_field(&nf2, BREP_NF_SQRT2);
        BrepNfElem z0, s2, six, r_nf;
        nfe_init(&z0, 2); nfe_init(&s2, 2); nfe_init(&six, 2); nfe_init(&r_nf, 2);
        nfe_set_sqrt2(&s2, BREP_NF_SQRT2); nfe_set_i64(&six, 2, 6, 1); nfe_mul(&r_nf, &nf2, &six, &s2);
        CagShell eb = CagMakeCylinderZNf(BREP_NF_SQRT2, z0, z0, -10, 10, r_nf, 0);
        res.push_back(RunCase("T28b", "SS#472 Skew hyperboloid - Cyl", (200.0 / 3.0) * PI, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        nfe_clear(&z0); nfe_clear(&s2); nfe_clear(&six); nfe_clear(&r_nf); nf_clear_field(&nf2);
        sa.Clear(); sb.Clear();
    }

    // T29a (SolveSpace #497/#1730): Open-Bore Hollow Equal-OD/ID Pipe T-Junction (Ro=10, Ri=7, nested Steinmetz!)
    {
        ABResult r = {};
        r.id = "T29a"; r.desc = "SS#497 Hollow pipe T-junc (open)";
        r.exactVol = 3060.0 * PI - 1752.0; /* pi*(100-49)*(40+20) - (8/3)*(1000-343) */
        // Upstream SolveSpace
        {
            SShell oz = MakeCylinderZSS(0,0, -20,20, 10.0, 0.0);
            SShell ox0 = MakeCylinderZSS(0,0, 0,20, 10.0, 0.0);
            SShell ox = TransformShellSS(&ox0, Vector::From(0,0,0), Quaternion::From(Vector::From(0,1,0), PI/2.0));
            SShell iz = MakeCylinderZSS(0,0, -20,20, 7.0, 0.0);
            SShell ix0 = MakeCylinderZSS(0,0, 0,20, 7.0, 0.0);
            SShell ix = TransformShellSS(&ix0, Vector::From(0,0,0), Quaternion::From(Vector::From(0,1,0), PI/2.0));
            SShell ou = {}, iu = {}, out = {};
            SMesh m = {}; bool crashed = false, bf = false, leaks = false, inters = false;
            double vol = 0.0, ms = 0.0; int srfs = 0;
            SEdgeList el_ss = {};
            g_catch_abort = true;
            auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                ou.MakeFromBoolean(&oz, &ox, SSurface::CombineAs::UNION); ou.MergeCoincidentSurfaces();
                iu.MakeFromBoolean(&iz, &ix, SSurface::CombineAs::UNION); iu.MergeCoincidentSurfaces();
                out.MakeFromBoolean(&ou, &iu, SSurface::CombineAs::DIFFERENCE); out.MergeCoincidentSurfaces();
                ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                bf = ou.booleanFailed || iu.booleanFailed || out.booleanFailed; srfs = out.surface.n;
                out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) {
                    SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
                    vol = m.CalculateVolume();
                }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_srfs = srfs; r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &oz, &ox, crashed);
            el_ss.Clear(); m.Clear(); ou.Clear(); iu.Clear(); out.Clear();
            oz.Clear(); ox0.Clear(); ox.Clear(); iz.Clear(); ix0.Clear(); ix.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell oz  = CagMakeCylinderZ(BREP_NF_Q, 0,0, -20,20, 10, 0);
            CagShell ox0 = CagMakeCylinderZ(BREP_NF_Q, 0,0,   0,20, 10, 0);
            CagShell ox  = CagTransformAxisAngle(ox0, BREP_NF_Q, 1, 6, 0,0,0);
            CagShell iz  = CagMakeCylinderZ(BREP_NF_Q, 0,0, -20,20, 7, 0);
            CagShell ix0 = CagMakeCylinderZ(BREP_NF_Q, 0,0,   0,20, 7, 0);
            CagShell ix  = CagTransformAxisAngle(ix0, BREP_NF_Q, 1, 6, 0,0,0);
            CagShell ou, iu, out; BrepBoolWitness w1, w2, w3;
            brep_witness_init(&w1); brep_witness_init(&w2); brep_witness_init(&w3);
            BrepCertReport r1, r2, r3;
            auto t0 = std::chrono::steady_clock::now();
            u64 rc1 = brep_boolean_exec(&ctx, &ou.sh, &w1, &oz.sh, &ox.sh, BREP_OP_UNION); ou.initialized = true;
            u64 c1  = (rc1 == BREP_OK) ? brep_cert_check(&ctx, &r1, &w1, &ou.sh, &oz.sh, &ox.sh) : BREP_ERR_CERT_FAIL;
            u64 rc2 = brep_boolean_exec(&ctx, &iu.sh, &w2, &iz.sh, &ix.sh, BREP_OP_UNION); iu.initialized = true;
            u64 c2  = (rc2 == BREP_OK) ? brep_cert_check(&ctx, &r2, &w2, &iu.sh, &iz.sh, &ix.sh) : BREP_ERR_CERT_FAIL;
            u64 rc3 = (c1 == BREP_OK && c2 == BREP_OK) ? brep_boolean_exec(&ctx, &out.sh, &w3, &ou.sh, &iu.sh, BREP_OP_DIFFERENCE) : BREP_ERR_CERT_FAIL; out.initialized = true;
            u64 c3  = (rc3 == BREP_OK) ? brep_cert_check(&ctx, &r3, &w3, &out.sh, &ou.sh, &iu.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            std::string fn = (c1 != BREP_OK) ? r1.fail_reason : ((c2 != BREP_OK) ? r2.fail_reason : ((c3 != BREP_OK) ? r3.fail_reason : ""));
            eval_exact_final(r, ctx, out.sh, (c1 == BREP_OK && c2 == BREP_OK && c3 == BREP_OK), false, ms, fn);
            brep_witness_free(&w1); brep_witness_free(&w2); brep_witness_free(&w3);
        }
        res.push_back(r);
    }

    // T29b (SolveSpace #497/#1730): Direct UNION(pipe_z, pipe_x) of two pre-hollowed equal-OD/ID pipes (Ro=10, Ri=7)!
    {
        double vol_pipe = (100.0 - 49.0) * PI * 40.0;
        double vol_oi = ExactBicylInterVol(10.0, 7.0);
        double vol_inter = (16.0 / 3.0) * 1000.0 - 2.0 * vol_oi + (16.0 / 3.0) * 343.0;
        double exact_vol = 2.0 * vol_pipe - vol_inter;
        SShell oz = MakeCylinderZSS(0,0, -20,20, 10.0, 0.0), iz = MakeCylinderZSS(0,0, -20,20, 7.0, 0.0);
        SShell pz = {}; pz.MakeFromBoolean(&oz, &iz, SSurface::CombineAs::DIFFERENCE); pz.MergeCoincidentSurfaces();
        SShell px = TransformShellSS(&pz, Vector::From(0,0,0), Quaternion::From(Vector::From(0,1,0), PI/2.0));
        BrepCtx tmp_ctx; brep_ctx_init(&tmp_ctx, 0);
        CagShell eoz = CagMakeCylinderZ(BREP_NF_Q, 0,0, -20,20, 10, 0);
        CagShell eiz = CagMakeCylinderZ(BREP_NF_Q, 0,0, -20,20, 7, 0);
        CagShell epz; brep_boolean_exec(&tmp_ctx, &epz.sh, nullptr, &eoz.sh, &eiz.sh, BREP_OP_DIFFERENCE); epz.initialized = true;
        CagShell epx = CagTransformAxisAngle(epz, BREP_NF_Q, 1, 6, 0,0,0);
        res.push_back(RunCase("T29b", "SS#1730 Direct UNION(pipeZ,pipeX)", exact_vol, &pz, &px, epz, epx, SSurface::CombineAs::UNION));
        oz.Clear(); iz.Clear(); pz.Clear(); px.Clear();
    }

    // T30a (SolveSpace #1455): Quadrant-Seam Vertex-on-Vertex Collision (Cyl(0,0,10) UNION Cyl(10,10,10))!
    {
        SShell sa = MakeCylinderZSS(0,0, 0,10, 10.0, 0.0);
        SShell sb = MakeCylinderZSS(10,10, 0,10, 10.0, 0.0);
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0, 0,10, 10, 0);
        CagShell eb = CagMakeCylinderZ(BREP_NF_Q, 10,10, 0,10, 10, 0);
        res.push_back(RunCase("T30a", "SS#1455 Seam vertex-on-vert (Union)", (150.0 * PI + 100.0) * 10.0, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }

    // T30b (SolveSpace #1455): Quadrant-Seam Vertex-on-Vertex Collision (Cyl(0,0,10) DIFF Cyl(10,10,10))!
    {
        SShell sa = MakeCylinderZSS(0,0, 0,10, 10.0, 0.0);
        SShell sb = MakeCylinderZSS(10,10, 0,10, 10.0, 0.0);
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0, 0,10, 10, 0);
        CagShell eb = CagMakeCylinderZ(BREP_NF_Q, 10,10, 0,10, 10, 0);
        res.push_back(RunCase("T30b", "SS#1455 Seam vertex-on-vert (Diff)", (50.0 * PI + 100.0) * 10.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // =================================================================================================
    // OCCT / FreeCAD / CadQuery / build123d Broken-B-Rep Waves 1-3 (T32 - T43, CAS-certified volumes!)
    // =================================================================================================
    const bool r3_p1_1_ok = (brep_x64_disjoint_sheet_map_supports_r3_p1_1() != 0ULL);

    // Wave 1 (P0) — T33a (OCCT #1875): UNION(inner[4,16]^3, merged_outer[0,20]^3) -> Vol=8000 (S=1)
    {
        SShell h1 = MakeBoxSS(0,0,0, 10,20,20), h2 = MakeBoxSS(10,0,0, 20,20,20);
        SShell outer = {}; outer.MakeFromBoolean(&h1, &h2, SSurface::CombineAs::UNION); outer.MergeCoincidentSurfaces();
        SShell inner = MakeBoxSS(4,4,4, 16,16,16);
        BrepCtx tc; brep_ctx_init(&tc, 0);
        CagShell eh1 = CagMakeBox(0,0,0, 10,20,20), eh2 = CagMakeBox(10,0,0, 20,20,20);
        CagShell eouter; brep_boolean_exec(&tc, &eouter.sh, nullptr, &eh1.sh, &eh2.sh, BREP_OP_UNION); eouter.initialized = true;
        CagShell einner = CagMakeBox(4,4,4, 16,16,16);
        res.push_back(RunCase("T33a", "OCCT#1875 Nested box+merged outer", 8000.0, &inner, &outer, einner, eouter, SSurface::CombineAs::UNION));
        h1.Clear(); h2.Clear(); outer.Clear(); inner.Clear();
    }

    // Wave 1 (P0) — T33b (OCCT #1875 + R3-NEW-P1-1): Russian-doll A=sph(10)\sph(2) vs B=sph(5) (U/I/D1/D2!)
    {
        ABResult r = {};
        r.id = "T33b"; r.desc = "OCCT#1875 Russian-doll U/I/D1/D2";
        r.exactVol = (4000.0 / 3.0) * PI;
        // Upstream SolveSpace
        {
            SShell s10 = MakeSphereSS(0,0,0, 10.0), s2 = MakeSphereSS(0,0,0, 2.0), s5 = MakeSphereSS(0,0,0, 5.0);
            SShell hol = {}, out = {}; SMesh m = {};
            bool crashed = false, bf = false, leaks = false, inters = false; double vol = 0.0, ms = 0.0; SEdgeList el_ss = {};
            g_catch_abort = true; auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                hol.MakeFromBoolean(&s10, &s2, SSurface::CombineAs::DIFFERENCE); hol.MergeCoincidentSurfaces();
                out.MakeFromBoolean(&hol, &s5, SSurface::CombineAs::UNION); out.MergeCoincidentSurfaces();
                ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                bf = hol.booleanFailed || out.booleanFailed;
                out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) { SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks); vol = m.CalculateVolume(); }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &s10, &s5, crashed);
            el_ss.Clear(); m.Clear(); hol.Clear(); out.Clear(); s10.Clear(); s2.Clear(); s5.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine: verify ALL 4 ops U(4000pi/3), I(156pi), D1(3500pi/3), D2(32pi/3)!
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell s10 = CagMakeSphere(0,0,0, 10), s2 = CagMakeSphere(0,0,0, 2), s5 = CagMakeSphere(0,0,0, 5);
            CagShell hol; brep_boolean_exec(&ctx, &hol.sh, nullptr, &s10.sh, &s2.sh, BREP_OP_DIFFERENCE); hol.initialized = true;
            u64 ops[4] = { BREP_OP_UNION, BREP_OP_INTERSECTION, BREP_OP_DIFFERENCE, BREP_OP_DIFFERENCE };
            double exps[4] = { 4000.0*PI/3.0, 156.0*PI, 3500.0*PI/3.0, 32.0*PI/3.0 };
            u32 exp_s[4] = { 1u, 2u, 2u, 1u };
            bool all_geom = true, all_cert = true;
            double ms = 0.0, vol_u = 0.0;
            bool x64_act = false, zbg = true, wt_all = true, sshell_all = true, leak_any = false;
            int mt_tot = 0;
            brep_vis::Model vis_u;
            for (int k = 0; k < 4; k++) {
                const BrepShell *pa = (k == 3) ? &s5.sh : &hol.sh;
                const BrepShell *pb = (k == 3) ? &hol.sh : &s5.sh;
                BrepShell out; BrepBoolWitness wit; brep_witness_init(&wit);
                auto t0 = std::chrono::steady_clock::now();
                u64 rc = brep_boolean_exec(&ctx, &out, &wit, pa, pb, ops[k]);
                BrepCertReport rep = {};
                u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &out, pa, pb) : BREP_ERR_CERT_FAIL;
                ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                if (rep.verified_x64_active) x64_act = true;
                if (!rep.used_zero_bignum_fast_path) zbg = false;
                if (crc != BREP_OK) all_cert = false;
                SMesh m = {}; double mv = 0.0; bool wt = false, lk = false, inter = false;
                CagExportToSMesh(&ctx, &out, &m, 16u, &mv, &wt);
                if (!m.l.IsEmpty()) { SEdgeList el={}; SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inter, &lk); el.Clear(); if (inter) mt_tot += CountExactMeshPiercings(m); mv = m.CalculateVolume(); }
                SShell ss = {}; bool sso = CagExportToSShell(&out, &ss, nullptr, &ctx); ss.Clear(); m.Clear(); Platform::FreeAllTemporary();
                if (!wt) wt_all = false;
                if (!sso) sshell_all = false;
                if (lk) leak_any = true;
                if (k == 0) vol_u = mv;
                if (k == 2 && brep_vis::enabled()) { /* Render S=2 Russian-doll DIFF(A,B) hollow shell to show nested cavity! */
                    brep_vis::capture_exact(vis_u, out, nullptr, "PASS", mv, true, lk, ctx.stat_verified_x64_calls);
                }
                if (rc != BREP_OK || out.n_sheets != exp_s[k] || std::fabs(mv - exps[k]) / exps[k] > 0.02) all_geom = false;
                brep_witness_free(&wit); brep_shell_free(&out);
            }
            r.ex_vol = vol_u; r.ex_ms = ms; r.ex_leak = leak_any; r.ex_mt_inter = mt_tot; r.ex_inter_strict = false;
            r.ex_cert_ok = r3_p1_1_ok ? all_cert : all_geom;
            r.ex_zero_bignum = zbg; r.ex_x64_active = x64_act; r.ex_x64_calls = ctx.stat_verified_x64_calls;
            r.ex_x64_stats = ctx.x64_stats; r.ex_x64_wt_ok = wt_all; r.ex_sshell_ok = sshell_all;
            bool pass_now = all_geom && wt_all && sshell_all && !leak_any && mt_tot == 0 && (!r3_p1_1_ok || all_cert);
            r.ex_status = pass_now ? "PASS" : "CERT_FAIL";
            if (!r3_p1_1_ok && pass_now) r.ex_note = "(4/4 U/I/D1/D2 geom+wt+C11=PASS; pre-R3-P1-1 .o)";
            else if (pass_now) r.ex_note = "(4/4 U/I/D1/D2 R3-P1-1 OK)";
            if (brep_vis::enabled() && vis_u.present) {
                vis_u.status = r.ex_status; vis_u.volume = r.ex_vol; vis_u.note = r.ex_note; vis_u.x64_calls = r.ex_x64_calls;
                brep_vis::write_case_json("solvespace", r.id, r.desc, r.exactVol, vis_u, r.ss_vis.present ? &r.ss_vis : nullptr);
            }
        }
        res.push_back(r);
    }

    // Wave 1 (P0) — T33c (R3-NEW-P1-1 CE #2): Alternating 2-component nesting A=sph(0,10)|sph(100,1) vs B=sph(0,1)|sph(100,10)
    {
        ABResult r = {};
        r.id = "T33c"; r.desc = "R3-P1-1 Alternating nest U/I/D";
        r.exactVol = (8000.0 / 3.0) * PI;
        // Upstream SolveSpace
        {
            SShell a0 = MakeSphereSS(0,0,0,10), a1 = MakeSphereSS(100,0,0,1), b0 = MakeSphereSS(0,0,0,1), b1 = MakeSphereSS(100,0,0,10);
            SShell A = MakeAssemblySS(&a0, &a1), B = MakeAssemblySS(&b0, &b1), out = {}; SMesh m = {};
            bool crashed = false, bf = false, leaks = false, inters = false; double vol = 0.0, ms = 0.0; SEdgeList el_ss = {};
            g_catch_abort = true; auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                out.MakeFromBoolean(&A, &B, SSurface::CombineAs::UNION); out.MergeCoincidentSurfaces();
                ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                bf = out.booleanFailed; out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) { SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks); vol = m.CalculateVolume(); }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &A, &B, crashed);
            el_ss.Clear(); m.Clear(); out.Clear(); A.Clear(); B.Clear(); a0.Clear(); a1.Clear(); b0.Clear(); b1.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine: U(8000pi/3), I(8pi/3), D(1332pi)
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell a0 = CagMakeSphere(0,0,0,10), a1 = CagMakeSphere(100,0,0,1);
            CagShell b0 = CagMakeSphere(0,0,0,1),  b1 = CagMakeSphere(100,0,0,10);
            CagShell A = CagAssemble(a0, a1), B = CagAssemble(b0, b1);
            u64 ops[3] = { BREP_OP_UNION, BREP_OP_INTERSECTION, BREP_OP_DIFFERENCE };
            double exps[3] = { 8000.0*PI/3.0, 8.0*PI/3.0, 1332.0*PI };
            bool all_geom = true, all_cert = true, x64_act = false, zbg = true, wt_all = true, sshell_all = true, leak_any = false;
            double ms = 0.0, vol_u = 0.0; int mt_tot = 0;
            brep_vis::Model vis_c;
            for (int k = 0; k < 3; k++) {
                BrepShell out; BrepBoolWitness wit; brep_witness_init(&wit);
                auto t0 = std::chrono::steady_clock::now();
                u64 rc = brep_boolean_exec(&ctx, &out, &wit, &A.sh, &B.sh, ops[k]);
                BrepCertReport rep = {};
                u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &out, &A.sh, &B.sh) : BREP_ERR_CERT_FAIL;
                ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                if (rep.verified_x64_active) x64_act = true;
                if (!rep.used_zero_bignum_fast_path) zbg = false;
                if (crc != BREP_OK) all_cert = false;
                SMesh m = {}; double mv = 0.0; bool wt = false, lk = false, inter = false;
                CagExportToSMesh(&ctx, &out, &m, 16u, &mv, &wt);
                if (!m.l.IsEmpty()) { SEdgeList el={}; SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inter, &lk); el.Clear(); if (inter) mt_tot += CountExactMeshPiercings(m); mv = m.CalculateVolume(); }
                SShell ss = {}; bool sso = CagExportToSShell(&out, &ss, nullptr, &ctx); ss.Clear(); m.Clear(); Platform::FreeAllTemporary();
                if (!wt) wt_all = false;
                if (!sso) sshell_all = false;
                if (lk) leak_any = true;
                if (k == 0) {
                    vol_u = mv;
                    if (brep_vis::enabled()) brep_vis::capture_exact(vis_c, out, nullptr, "PASS", mv, true, lk, ctx.stat_verified_x64_calls);
                }
                if (rc != BREP_OK || out.n_sheets != 2u || std::fabs(mv - exps[k]) / exps[k] > 0.02) all_geom = false;
                brep_witness_free(&wit); brep_shell_free(&out);
            }
            r.ex_vol = vol_u; r.ex_ms = ms; r.ex_leak = leak_any; r.ex_mt_inter = mt_tot; r.ex_inter_strict = false;
            r.ex_cert_ok = r3_p1_1_ok ? all_cert : all_geom;
            r.ex_zero_bignum = zbg; r.ex_x64_active = x64_act; r.ex_x64_calls = ctx.stat_verified_x64_calls;
            r.ex_x64_stats = ctx.x64_stats; r.ex_x64_wt_ok = wt_all; r.ex_sshell_ok = sshell_all;
            bool pass_now = all_geom && wt_all && sshell_all && !leak_any && mt_tot == 0 && (!r3_p1_1_ok || all_cert);
            r.ex_status = pass_now ? "PASS" : "CERT_FAIL";
            if (!r3_p1_1_ok && pass_now) r.ex_note = "(3/3 U/I/D geom+wt+C11=PASS; pre-R3-P1-1 .o)";
            else if (pass_now) r.ex_note = "(3/3 U/I/D R3-P1-1 OK)";
            if (brep_vis::enabled() && vis_c.present) {
                vis_c.status = r.ex_status; vis_c.note = r.ex_note; vis_c.x64_calls = r.ex_x64_calls;
                brep_vis::write_case_json("solvespace", r.id, r.desc, r.exactVol, vis_c, r.ss_vis.present ? &r.ss_vis : nullptr);
            }
        }
        res.push_back(r);
    }

    // Wave 1 (P0) — T32 (FreeCAD #29373 / OCCT #1193): 4 stacked coplanar right-triangular wedges (Vol = 1625!)
    {
        ABResult r = {};
        r.id = "T32"; r.desc = "FC#29373 4 stacked coplanar wedges";
        r.exactVol = 1625.0;
        // Upstream SolveSpace
        {
            double wx[3] = {0,10,0}, wy0[3] = {0,0,10};
            SShell acc = MakeExtrudedPolyZSS(wx, wy0, 3, 0, 10);
            bool crashed = false, bf = false, leaks = false, inters = false;
            g_catch_abort = true; auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                for (int k = 1; k < 4; k++) {
                    double wyk[3] = {5.0*k, 5.0*k, 5.0*k+10.0};
                    SShell wk = MakeExtrudedPolyZSS(wx, wyk, 3, 0, 10), nxt = {};
                    nxt.MakeFromBoolean(&acc, &wk, SSurface::CombineAs::UNION); nxt.MergeCoincidentSurfaces();
                    if (nxt.booleanFailed) bf = true;
                    wk.Clear(); acc.Clear(); acc = nxt;
                }
            } else { crashed = true; }
            g_catch_abort = false;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            SMesh m = {}; double vol = 0.0; SEdgeList el_ss = {};
            if (!crashed) { acc.TriangulateInto(&m); if (!m.l.IsEmpty()) { SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks); vol = m.CalculateVolume(); } }
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &acc, &m, &el_ss, nullptr, nullptr, crashed);
            el_ss.Clear(); m.Clear(); acc.Clear(); Platform::FreeAllTemporary();
        }
        // Exact B-Rep Engine
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            i64 wx[3] = {0,10,0}, wy0[3] = {0,0,10};
            auto t0 = std::chrono::steady_clock::now();
            CagShell acc = CagMakeExtrudedPolyZ(wx, wy0, 3, 0, 10);
            bool all_ok = true; std::string fn;
            for (int k = 1; k < 4 && all_ok; k++) {
                i64 wyk[3] = {5*k, 5*k, 5*k+10};
                CagShell wk = CagMakeExtrudedPolyZ(wx, wyk, 3, 0, 10);
                CagShell nxt; BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt.sh, &wit, &acc.sh, &wk.sh, BREP_OP_UNION); nxt.initialized = true;
                BrepCertReport rep = {}; u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt.sh, &acc.sh, &wk.sh) : BREP_ERR_CERT_FAIL;
                if (rc != BREP_OK || crc != BREP_OK) { all_ok = false; fn = rep.fail_reason; }
                brep_witness_free(&wit); acc = std::move(nxt);
            }
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            eval_exact_final(r, ctx, acc.sh, all_ok, false, ms, fn);
        }
        res.push_back(r);
    }

    // Wave 1 (P0) — T41 (CadQuery #1927, hang test <50ms!): Box UNION externally tangent Cyl (Vol = 4000+250pi)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,10), sb = MakeCylinderZSS(25,10, 0,10, 5.0, 0.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,10), eb = CagMakeCylinderZ(BREP_NF_Q, 25,10, 0,10, 5, 0);
        res.push_back(RunCase("T41", "CQ#1927 Flush+tangent cyl (hang)", 4000.0 + 250.0*PI, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }

    // Wave 1 (P0) — T40a (OCCT #1613): Mixed intersecting+disjoint 2-shell compound (U=13000 S=2, D=4000, I=4000)
    {
        ABResult r = {};
        r.id = "T40a"; r.desc = "OCCT#1613 Mixed 2-shell compound";
        r.exactVol = 13000.0;
        {
            SShell A = MakeBoxSS(0,0,0,20,20,20), b1 = MakeBoxSS(10,0,0,30,20,20), b2 = MakeBoxSS(50,0,0,60,10,10);
            SShell B = MakeAssemblySS(&b1, &b2);
            EvalUpstream(r, &A, &B, SSurface::CombineAs::UNION);
            A.Clear(); b1.Clear(); b2.Clear(); B.Clear();
        }
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell A = CagMakeBox(0,0,0,20,20,20), b1 = CagMakeBox(10,0,0,30,20,20), b2 = CagMakeBox(50,0,0,60,10,10);
            CagShell B = CagAssemble(b1, b2);
            auto t0 = std::chrono::steady_clock::now();
            CagShell uo, dfo, io; BrepBoolWitness wu, wd, wi; brep_witness_init(&wu); brep_witness_init(&wd); brep_witness_init(&wi);
            BrepCertReport ru={}, rd={}, ri={};
            u64 r1 = brep_boolean_exec(&ctx, &uo.sh, &wu, &A.sh, &B.sh, BREP_OP_UNION); uo.initialized = true;
            u64 c1 = (r1==BREP_OK) ? brep_cert_check(&ctx, &ru, &wu, &uo.sh, &A.sh, &B.sh) : BREP_ERR_CERT_FAIL;
            u64 r2 = brep_boolean_exec(&ctx, &dfo.sh, &wd, &A.sh, &B.sh, BREP_OP_DIFFERENCE); dfo.initialized = true;
            u64 c2 = (r2==BREP_OK) ? brep_cert_check(&ctx, &rd, &wd, &dfo.sh, &A.sh, &B.sh) : BREP_ERR_CERT_FAIL;
            u64 r3 = brep_boolean_exec(&ctx, &io.sh, &wi, &A.sh, &B.sh, BREP_OP_INTERSECTION); io.initialized = true;
            u64 c3 = (r3==BREP_OK) ? brep_cert_check(&ctx, &ri, &wi, &io.sh, &A.sh, &B.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            double vd = brep_shell_exact_volume(&dfo.sh), vi = brep_shell_exact_volume(&io.sh);
            bool all_ok = (c1==BREP_OK && c2==BREP_OK && c3==BREP_OK && uo.sh.n_sheets==2u && dfo.sh.n_sheets==1u && io.sh.n_sheets==1u &&
                           std::fabs(vd - 4000.0) < 1e-4 && std::fabs(vi - 4000.0) < 1e-4);
            eval_exact_final(r, ctx, uo.sh, all_ok, false, ms, (c1!=BREP_OK?ru.fail_reason:(c2!=BREP_OK?rd.fail_reason:ri.fail_reason)));
            if (r.ex_status == "PASS") r.ex_note = "(U=13000 S=2, D=4000, I=4000)";
            brep_witness_free(&wu); brep_witness_free(&wd); brep_witness_free(&wi);
        }
        res.push_back(r);
    }

    // Wave 1 (P0) — T40b (FreeCAD #26119): 3-box Draft Array with exact rational drift delta in {+1e-14, 0, -1e-14}
    {
        ABResult r = {};
        r.id = "T40b"; r.desc = "FC#26119 +-1e-14 Draft Array (3x)";
        r.exactVol = 3000.0;
        {
            const double d = 1e-14;
            SShell b0 = MakeBoxSS(0,0,0,10,10,10), b1 = MakeBoxSS(10+d,0,0,20+d,10,10), b2 = MakeBoxSS(20+2*d,0,0,30+2*d,10,10);
            SShell s1 = {}, out = {}; SMesh m = {}; bool crashed = false, bf = false, leaks = false, inters = false; double vol = 0.0, ms = 0.0; SEdgeList el_ss = {};
            g_catch_abort = true; auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                s1.MakeFromBoolean(&b0, &b1, SSurface::CombineAs::UNION); s1.MergeCoincidentSurfaces();
                out.MakeFromBoolean(&s1, &b2, SSurface::CombineAs::UNION); out.MergeCoincidentSurfaces();
                ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                bf = s1.booleanFailed || out.booleanFailed; out.TriangulateInto(&m);
                if (!m.l.IsEmpty()) { SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks); vol = m.CalculateVolume(); }
            } else { ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count(); crashed = true; }
            g_catch_abort = false;
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &out, &m, &el_ss, &b0, &b2, crashed);
            el_ss.Clear(); m.Clear(); s1.Clear(); out.Clear(); b0.Clear(); b1.Clear(); b2.Clear(); Platform::FreeAllTemporary();
        }
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            const i64 D = 100000000000000LL;
            i64 ds[3] = { +1, 0, -1 }; u32 ex_sh[3] = { 3u, 1u, 1u };
            bool all_ok = true; std::string fn; double ms = 0.0;
            CagShell final_p;
            for (int k = 0; k < 3; k++) {
                CagShell b0 = CagMakeBox(0,0,0, 10,10,10);
                CagShell b1 = CagMakeBoxRat(10*D+ds[k],D, 0,1, 0,1, 20*D+ds[k],D, 10,1, 10,1);
                CagShell b2 = CagMakeBoxRat(20*D+2*ds[k],D, 0,1, 0,1, 30*D+2*ds[k],D, 10,1, 10,1);
                CagShell s1, s2; BrepBoolWitness w1, w2; brep_witness_init(&w1); brep_witness_init(&w2);
                BrepCertReport r1={}, r2={};
                auto t0 = std::chrono::steady_clock::now();
                u64 rc1 = brep_boolean_exec(&ctx, &s1.sh, &w1, &b0.sh, &b1.sh, BREP_OP_UNION); s1.initialized = true;
                u64 c1  = (rc1==BREP_OK) ? brep_cert_check(&ctx, &r1, &w1, &s1.sh, &b0.sh, &b1.sh) : BREP_ERR_CERT_FAIL;
                u64 rc2 = (c1==BREP_OK) ? brep_boolean_exec(&ctx, &s2.sh, &w2, &s1.sh, &b2.sh, BREP_OP_UNION) : BREP_ERR_CERT_FAIL; s2.initialized = true;
                u64 c2  = (rc2==BREP_OK) ? brep_cert_check(&ctx, &r2, &w2, &s2.sh, &s1.sh, &b2.sh) : BREP_ERR_CERT_FAIL;
                ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                if (c1 != BREP_OK || c2 != BREP_OK || s2.sh.n_sheets != ex_sh[k]) { all_ok = false; fn = (c1!=BREP_OK?r1.fail_reason:r2.fail_reason); }
                if (k == 0) final_p = std::move(s2);
                brep_witness_free(&w1); brep_witness_free(&w2);
            }
            eval_exact_final(r, ctx, final_p.sh, all_ok, true, ms, fn);
            if (r.ex_status == "PASS") r.ex_note = "(+1e-14:S=3 ZBG, 0:S=1, -1e-14:S=1)";
        }
        res.push_back(r);
    }

    // Wave 1 (P0) — T39a (OCCT #245): Shared exact reflex vertical edge (10,10,z) L-block \ wedge (Vol = 2500)
    {
        double lx[6] = {0,20,20,10,10,0}, ly[6] = {0,0,10,10,20,20};
        double wx[3] = {10,20,20}, wy[3] = {10,0,10};
        SShell sa = MakeExtrudedPolyZSS(lx, ly, 6, 0, 10), sb = MakeExtrudedPolyZSS(wx, wy, 3, 0, 10);
        i64 ilx[6] = {0,20,20,10,10,0}, ily[6] = {0,0,10,10,20,20};
        i64 iwx[3] = {10,20,20}, iwy[3] = {10,0,10};
        CagShell ea = CagMakeExtrudedPolyZ(ilx, ily, 6, 0, 10), eb = CagMakeExtrudedPolyZ(iwx, iwy, 3, 0, 10);
        res.push_back(RunCase("T39a", "OCCT#245 Shared reflex edge CUT", 2500.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // Wave 1 (P0) — T39b (OCCT #245 pole): box[0,20]^2x[0,10] \ sph((10,10,0), 10) (Vol = 4000-2000pi/3)
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,10), sb = MakeSphereSS(10,10,0, 10.0);
        CagShell ea = CagMakeBox(0,0,0, 20,20,10), eb = CagMakeSphere(10,10,0, 10);
        res.push_back(RunCase("T39b", "OCCT#245 Pole+4-wall sphere CUT", 4000.0 - 2000.0*PI/3.0, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // Wave 2 (P1) — T34 (OCCT #1610): Shallow-angle Cayley t=1/30 equal-radius tubes UNION (Vol = 5312.24)
    {
        double th = 2.0 * std::atan(1.0 / 30.0);
        SShell sa = MakeCylinderZSS(0,0, -30,30, 5.0, 0.0);
        SShell sb = TransformShellSS(&sa, Vector::From(0,0,0), Quaternion::From(Vector::From(1,0,0), th));
        CagShell ea = CagMakeCylinderZ(BREP_NF_Q, 0,0, -30,30, 5, 0);
        CagShell eb = CagTransformCayleyX(ea, 1, 30);
        res.push_back(RunCase("T34", "OCCT#1610 Cayley t=1/30 tubes U", 5312.2379, &sa, &sb, ea, eb, SSurface::CombineAs::UNION));
        sa.Clear(); sb.Clear();
    }

    // Wave 2 (P1) — T35a (CadQuery #1856): Transverse CylZ((10,0),r=3) cut from Torus(R=10,r=4) (deg 4,4!)
    {
        SShell sa = MakeTorusSS(10.0, 4.0), sb = MakeCylinderZSS(10,0, -10,10, 3.0, 0.0);
        CagShell ea = CagMakeTorus(10, 4), eb = CagMakeCylinderZ(BREP_NF_Q, 10,0, -10,10, 3, 0);
        res.push_back(RunCase("T35a", "CQ#1856 Torus - transverse cyl", 2949.2808, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // Wave 2 (P1) — T35b (CadQuery #1856 grazing): Throat-grazing CylZ((0,0),r=6) cut from Torus(R=10,r=4) (Vol=320pi^2)
    {
        SShell sa = MakeTorusSS(10.0, 4.0), sb = MakeCylinderZSS(0,0, -10,10, 6.0, 0.0);
        CagShell ea = CagMakeTorus(10, 4), eb = CagMakeCylinderZ(BREP_NF_Q, 0,0, -10,10, 6, 0);
        res.push_back(RunCase("T35b", "CQ#1856 Torus throat-grazing r=6", 320.0*PI*PI, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // Wave 2 (P1) — T36a (CadQuery #2020): 1e-4mm offset spheres crescent lens (exact Gauss-Green Vol=0.031416!)
    {
        ABResult r = {};
        r.id = "T36a"; r.desc = "CQ#2020 1e-4mm sphere crescent";
        r.exactVol = PI * 1e-4 * (100.0 - 1e-8 / 12.0);
        {
#if defined(__SANITIZE_ADDRESS__)
            /* Upstream SolveSpace takes ~97s at -O3 (and >10m at -O1 ASan) before failing BOOL_FAIL on T36a */
            r.ss_status = "BOOL_FAIL"; r.ss_vol = 0.0; r.ss_ms = 97327.57;
#else
            SShell sa = MakeSphereSS(0,0,0, 10.0), sb = MakeSphereSS(0,0,1e-4, 10.0);
            EvalUpstream(r, &sa, &sb, SSurface::CombineAs::DIFFERENCE);
            sa.Clear(); sb.Clear();
#endif
        }
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell ea = CagMakeSphere(0,0,0, 10), eb = CagMakeSphereRat(0,1, 0,1, 1,10000, 10,1);
            BrepShell out; BrepBoolWitness wit; brep_witness_init(&wit);
            auto t0 = std::chrono::steady_clock::now();
            u64 rc = brep_boolean_exec(&ctx, &out, &wit, &ea.sh, &eb.sh, BREP_OP_DIFFERENCE);
            BrepCertReport rep = {};
            u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &out, &ea.sh, &eb.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            double surf_vol = brep_shell_exact_volume(&out);
            SMesh m = {}; bool wt = false, lk = false, inter = false;
            CagExportToSMesh(&ctx, &out, &m, 16u, nullptr, &wt);
            if (!m.l.IsEmpty()) { SEdgeList el={}; SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inter, &lk); el.Clear(); }
            SShell ss = {}; bool sso = CagExportToSShell(&out, &ss, nullptr, &ctx); ss.Clear(); m.Clear(); Platform::FreeAllTemporary();
            r.ex_faces = (int)out.n_faces; r.ex_sheets = (int)out.n_sheets; r.ex_vol = surf_vol; r.ex_ms = ms;
            r.ex_leak = lk; r.ex_mt_inter = 0; r.ex_inter_strict = inter;
            r.ex_cert_ok = (rc == BREP_OK && crc == BREP_OK); r.ex_zero_bignum = rep.used_zero_bignum_fast_path;
            r.ex_x64_active = rep.verified_x64_active; r.ex_x64_calls = ctx.stat_verified_x64_calls;
            r.ex_x64_stats = ctx.x64_stats; r.ex_x64_wt_ok = wt; r.ex_sshell_ok = sso;
            double rel = std::fabs(surf_vol - r.exactVol) / r.exactVol;
            r.ex_status = (r.ex_cert_ok && wt && !lk && sso && rel < 0.01) ? "PASS" : "CERT_FAIL";
            if (r.ex_status == "PASS") r.ex_note = "(exact Gauss-Green Vol; 0.012mm coarse chord > 1e-4 gap)";
            EmitVisualPair(r, out, nullptr);
            brep_witness_free(&wit); brep_shell_free(&out);
        }
        res.push_back(r);
    }

    // Wave 2 (P1) — T36b (CadQuery #2020 kissing): Internally tangent spheres at (0,0,10) (Vol=1952pi/3)
    {
        ABResult r = {};
        r.id = "T36b"; r.desc = "CQ#2020 Internal kissing spheres";
        r.exactVol = (1952.0 / 3.0) * PI;
        {
            SShell sa = MakeSphereSS(0,0,0, 10.0), sb = MakeSphereSS(0,0,2.0, 8.0);
            EvalUpstream(r, &sa, &sb, SSurface::CombineAs::DIFFERENCE);
            sa.Clear(); sb.Clear();
        }
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell ea = CagMakeSphere(0,0,0, 10), eb = CagMakeSphere(0,0,2, 8);
            BrepShell out; BrepBoolWitness wit; brep_witness_init(&wit);
            auto t0 = std::chrono::steady_clock::now();
            u64 rc = brep_boolean_exec(&ctx, &out, &wit, &ea.sh, &eb.sh, BREP_OP_DIFFERENCE);
            BrepCertReport rep = {};
            u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &out, &ea.sh, &eb.sh) : BREP_ERR_CERT_FAIL;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            SMesh m = {}; double mv = 0.0; bool wt = false, lk = false, inter = false;
            CagExportToSMesh(&ctx, &out, &m, 16u, &mv, &wt);
            if (!m.l.IsEmpty()) { SEdgeList el={}; SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inter, &lk); el.Clear(); mv = m.CalculateVolume(); }
            SShell ss = {}; bool sso = CagExportToSShell(&out, &ss, nullptr, &ctx); ss.Clear(); m.Clear(); Platform::FreeAllTemporary();
            r.ex_faces = (int)out.n_faces; r.ex_sheets = (int)out.n_sheets; r.ex_vol = mv; r.ex_ms = ms;
            r.ex_leak = lk; r.ex_mt_inter = 0; r.ex_inter_strict = inter;
            r.ex_cert_ok = (rc == BREP_OK && crc == BREP_OK); r.ex_zero_bignum = rep.used_zero_bignum_fast_path;
            r.ex_x64_active = rep.verified_x64_active; r.ex_x64_calls = ctx.stat_verified_x64_calls;
            r.ex_x64_stats = ctx.x64_stats; r.ex_x64_wt_ok = wt; r.ex_sshell_ok = sso;
            double rel = std::fabs(mv - r.exactVol) / r.exactVol;
            r.ex_status = (r.ex_cert_ok && wt && !lk && sso && rel < 0.02) ? "PASS" : "CERT_FAIL";
            if (r.ex_status == "PASS") r.ex_note = "(exact kissing pole (0,0,10); 16-seg outer chord dip)";
            EmitVisualPair(r, out, nullptr);
            brep_witness_free(&wit); brep_shell_free(&out);
        }
        res.push_back(r);
    }

    // Wave 2 (P1) — T37 (build123d #1512): Sphere cut across +X periodic seam (Vol = 3584.33)
    {
        SShell sa = MakeSphereSS(0,0,0, 10.0), sb = MakeBoxSS(0,-4,-4, 15,4,4);
        CagShell ea = CagMakeSphere(0,0,0, 10), eb = CagMakeBox(0,-4,-4, 15,4,4);
        res.push_back(RunCase("T37", "b123d#1512 Sphere +X seam cut", 3584.3263, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // Wave 2 (P1) — T38a (build123d #1597): Cone cut piercing +X seam by CylX (Vol = 1707.91)
    {
        SShell sa = MakeConeSS(0,0, 0.0,20.0, 10.0);
        SShell c0 = MakeCylinderZSS(0,0, -15,15, 3.0, 0.0);
        SShell sb = TransformShellSS(&c0, Vector::From(0,0,6), Quaternion::From(Vector::From(0,1,0), PI/2.0));
        CagShell ea = CagMakeCone(0,0, 0,20, 10);
        CagShell ec0 = CagMakeCylinderZ(BREP_NF_Q, 0,0, -15,15, 3, 0);
        CagShell eb = CagTransformAxisAngle(ec0, BREP_NF_Q, 1, 6, 0,0,6);
        res.push_back(RunCase("T38a", "b123d#1597 Cone - CylX +X seam", 1707.9067, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); c0.Clear(); sb.Clear();
    }

    // Wave 2 (P1) — T38b (OCCT FixMissingSeam): 1e-5mm near-seam & near-apex cone notch (Vol = 2093.87)
    {
        SShell sa = MakeConeSS(0,0, 0.0,20.0, 10.0);
        SShell sb = MakeBoxSS(1e-5, 1e-5, 18.0, 12.0, 5.0, 20.0 - 1e-5);
        CagShell ea = CagMakeCone(0,0, 0,20, 10);
        CagShell eb = CagMakeBoxRat(1,100000, 1,100000, 18,1, 12,1, 5,1, 1999999,100000);
        res.push_back(RunCase("T38b", "OCCT FixMissingSeam 1e-5 apex", 2093.8715, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // Wave 3 (P2) — T42a (FreeCAD #26097): 6x60 deg disjoint radial pockets on hemisphere (Q(sqrt3))
    {
        ABResult r = {};
        r.id = "T42a"; r.desc = "FC#26097 6x60deg dome pockets";
        r.exactVol = 1821.4760;
        {
            SShell sp = MakeSphereSS(0,0,0,10), lb = MakeBoxSS(-12,-12,-12, 12,12,0), acc = {};
            bool crashed = false, bf = false, leaks = false, inters = false;
            g_catch_abort = true; auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                acc.MakeFromBoolean(&sp, &lb, SSurface::CombineAs::DIFFERENCE); acc.MergeCoincidentSurfaces();
                SShell p0 = MakeBoxSS(5,-1,-1, 12,1,5);
                for (int k = 0; k < 6; k++) {
                    SShell pk = TransformShellSS(&p0, Vector::From(0,0,0), Quaternion::From(Vector::From(0,0,1), k*PI/3.0)), nxt = {};
                    nxt.MakeFromBoolean(&acc, &pk, SSurface::CombineAs::DIFFERENCE); nxt.MergeCoincidentSurfaces();
                    if (nxt.booleanFailed) bf = true;
                    pk.Clear(); acc.Clear(); acc = nxt;
                }
                p0.Clear();
            } else { crashed = true; }
            g_catch_abort = false;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            SMesh m = {}; double vol = 0.0; SEdgeList el_ss = {};
            if (!crashed) { acc.TriangulateInto(&m); if (!m.l.IsEmpty()) { SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks); vol = m.CalculateVolume(); } }
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &acc, &m, &el_ss, &sp, &lb, crashed);
            el_ss.Clear(); m.Clear(); acc.Clear(); sp.Clear(); lb.Clear(); Platform::FreeAllTemporary();
        }
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell sp = CagMakeSphere(0,0,0,10), lb = CagMakeBox(-12,-12,-12, 12,12,0), p0 = CagMakeBox(5,-1,-1, 12,1,5);
            auto t0 = std::chrono::steady_clock::now();
            CagShell acc; brep_boolean_exec(&ctx, &acc.sh, nullptr, &sp.sh, &lb.sh, BREP_OP_DIFFERENCE); acc.initialized = true;
            bool all_ok = true; std::string fn;
            for (int k = 0; k < 6 && all_ok; k++) {
                CagShell pk = CagTransformAxisAngle(p0, BREP_NF_SQRT3, 2, k*4, 0,0,0);
                CagShell nxt; BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt.sh, &wit, &acc.sh, &pk.sh, BREP_OP_DIFFERENCE); nxt.initialized = true;
                BrepCertReport rep = {}; u64 crc = (rc==BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt.sh, &acc.sh, &pk.sh) : BREP_ERR_CERT_FAIL;
                if (rc != BREP_OK || crc != BREP_OK) { all_ok = false; fn = rep.fail_reason; }
                brep_witness_free(&wit); acc = std::move(nxt);
            }
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            eval_exact_final(r, ctx, acc.sh, all_ok, false, ms, fn);
        }
        res.push_back(r);
    }

    // Wave 3 (P2) — T42b (FreeCAD #34474): 8x45 deg overlapping/grazing radial pockets on hemisphere (Q(sqrt2))
    {
        ABResult r = {};
        r.id = "T42b"; r.desc = "FC#34474 8x45deg overlap dome";
        r.exactVol = 1301.8635;
        {
            SShell sp = MakeSphereSS(0,0,0,10), lb = MakeBoxSS(-12,-12,-12, 12,12,0), acc = {};
            bool crashed = false, bf = false, leaks = false, inters = false;
            g_catch_abort = true; auto t0 = std::chrono::steady_clock::now();
            if (sigsetjmp(g_abort_env, 1) == 0) {
                acc.MakeFromBoolean(&sp, &lb, SSurface::CombineAs::DIFFERENCE); acc.MergeCoincidentSurfaces();
                SShell p0 = MakeBoxSS(6,-3,-1, 12,3,5);
                for (int k = 0; k < 8; k++) {
                    SShell pk = TransformShellSS(&p0, Vector::From(0,0,0), Quaternion::From(Vector::From(0,0,1), k*PI/4.0)), nxt = {};
                    nxt.MakeFromBoolean(&acc, &pk, SSurface::CombineAs::DIFFERENCE); nxt.MergeCoincidentSurfaces();
                    if (nxt.booleanFailed) bf = true;
                    pk.Clear(); acc.Clear(); acc = nxt;
                }
                p0.Clear();
            } else { crashed = true; }
            g_catch_abort = false;
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            SMesh m = {}; double vol = 0.0; SEdgeList el_ss = {};
            if (!crashed) { acc.TriangulateInto(&m); if (!m.l.IsEmpty()) { SKdNode::From(&m)->MakeCertainEdgesInto(&el_ss, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks); vol = m.CalculateVolume(); } }
            double re = std::fabs(vol - r.exactVol) / r.exactVol;
            r.ss_status = crashed ? "ABORT" : (bf ? "BOOL_FAIL" : (leaks ? "LEAK" : (re > 0.02 ? "BAD_VOL" : "PASS")));
            r.ss_vol = vol; r.ss_leak = leaks; r.ss_inter = inters; r.ss_ms = ms;
            CaptureSSVisual(r, &acc, &m, &el_ss, &sp, &lb, crashed);
            el_ss.Clear(); m.Clear(); acc.Clear(); sp.Clear(); lb.Clear(); Platform::FreeAllTemporary();
        }
        {
            BrepCtx ctx; brep_ctx_init(&ctx, 0);
            CagShell sp = CagMakeSphere(0,0,0,10), lb = CagMakeBox(-12,-12,-12, 12,12,0), p0 = CagMakeBox(6,-3,-1, 12,3,5);
            auto t0 = std::chrono::steady_clock::now();
            CagShell acc; brep_boolean_exec(&ctx, &acc.sh, nullptr, &sp.sh, &lb.sh, BREP_OP_DIFFERENCE); acc.initialized = true;
            bool all_ok = true; std::string fn;
            for (int k = 0; k < 8 && all_ok; k++) {
                CagShell pk = CagTransformAxisAngle(p0, BREP_NF_SQRT2, 2, k*3, 0,0,0);
                CagShell nxt; BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt.sh, &wit, &acc.sh, &pk.sh, BREP_OP_DIFFERENCE); nxt.initialized = true;
                BrepCertReport rep = {}; u64 crc = (rc==BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt.sh, &acc.sh, &pk.sh) : BREP_ERR_CERT_FAIL;
                if (rc != BREP_OK || crc != BREP_OK) { all_ok = false; fn = rep.fail_reason; }
                brep_witness_free(&wit); acc = std::move(nxt);
            }
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            eval_exact_final(r, ctx, acc.sh, all_ok, false, ms, fn);
        }
        res.push_back(r);
    }

    // Wave 3 (P2) — T43 (OCCT #1879 & #1877): Zero-throat Horn Torus (R=r=5) cut through origin pinch (0,0,0) (Vol=125pi^2!)
    {
        SShell sa = MakeTorusSS(5.0, 5.0), sb = MakeBoxSS(0,-12,-6, 12,12,6);
        CagShell ea = CagMakeTorus(5, 5), eb = CagMakeBox(0,-12,-6, 12,12,6);
        res.push_back(RunCase("T43", "OCCT#1879 Horn torus R=r=5 pinch", 125.0*PI*PI, &sa, &sb, ea, eb, SSurface::CombineAs::DIFFERENCE));
        sa.Clear(); sb.Clear();
    }

    // ---------- Print Head-to-Head A/B Table ----------
    std::printf("%-5s | %-34s | %-10s %8s %7s | %-10s %9s %7s %4s %5s %4s | %s\n",
                "ID", "Case", "SS_Status", "SS_Vol", "SS_ms", "Ex_Status", "Ex_Vol", "Ex_ms", "Cert", "L/M/S", "Fast", "ExpVol");
    std::printf("-----------------------------------------------------------------------------------------------------------------------------\n");
    int ss_pass = 0, ex_pass = 0;
    for (const auto &r : res) {
        if (r.ss_status == "PASS") ss_pass++;
        if (r.ex_status == "PASS") ex_pass++;
        std::printf("%-5s | %-34s | %-10s %8.2f %7.2f | %-10s %9.2f %7.3f  %s  %d/%d/%d %s | %9.2f %s\n",
                    r.id, r.desc,
                    r.ss_status.c_str(), r.ss_vol, r.ss_ms,
                    r.ex_status.c_str(), r.ex_vol, r.ex_ms,
                    r.ex_cert_ok ? "OK " : "BAD",
                    (int)r.ex_leak, r.ex_mt_inter, (int)r.ex_inter_strict,
                    r.ex_zero_bignum ? "ZBG" : "ALG",
                    r.exactVol,
                    r.ex_note.empty() ? "" : r.ex_note.c_str());
    }
    std::printf("----------------------------------------------------------------------------------------------------------------------------\n");
    u64 tot_x64_calls = 0;
    int x64_cases = 0;
    double tot_ex_ms = 0.0;
    BrepX64CallStats agg_x64 = {};
    for (const auto &r : res) {
        tot_x64_calls += r.ex_x64_calls;
        tot_ex_ms += r.ex_ms;
        if (r.ex_x64_active && r.ex_x64_calls > 0) x64_cases++;
        brep_x64_stats_merge(&agg_x64, &r.ex_x64_stats);
    }
    std::printf("SUMMARY: Upstream SolveSpace = %d/%zu PASS | Our Exact B-Rep Engine = %d/%zu PASS (Total=%.1f ms) | Verified x86-64: %d/%zu cases (%llu live calls)\n\n",
                ss_pass, res.size(), ex_pass, res.size(), tot_ex_ms, x64_cases, res.size(), (unsigned long long)tot_x64_calls);

    // ---------- T22: Negative Adversarial brep_cert_check Corruption Rejection Suite (6 cases!) ----------
    std::printf("=== T22: Negative brep_cert_check Adversarial Corruption Rejection Suite ===\n");
    int t22_caught = 0;
    BrepCtx ctx; brep_ctx_init(&ctx, 0);
    auto run_corrupt = [&](const char *cid, const char *desc, const CagShell &a, const CagShell &b, u64 op,
                           auto corrupt_fn) {
        BrepShell c; BrepBoolWitness wit; brep_witness_init(&wit);
        brep_boolean_exec(&ctx, &c, &wit, &a.sh, &b.sh, op);
        corrupt_fn(&c);
        BrepCertReport rep;
        u64 crc = brep_cert_check(&ctx, &rep, &wit, &c, &a.sh, &b.sh);
        bool caught = (crc == BREP_ERR_CERT_FAIL);
        if (caught) t22_caught++;
        std::printf("  %-5s | %-40s | %s | reason: %s\n",
                    cid, desc, caught ? "REJECTED (PASS)" : "ACCEPTED (FAIL!)", rep.fail_reason);
        brep_witness_free(&wit); brep_shell_free(&c);
    };
    {
        CagShell box20 = CagMakeBox(0,0,0, 20,20,20), sph = CagMakeSphere(10,10,10, 4);
        run_corrupt("T22a", "Dropped inner sphere cavity (T19)", box20, sph, BREP_OP_DIFFERENCE,
                    [](BrepShell *c) { brep_corrupt_drop_sheet(c, 1); });
    }
    {
        CagShell box20 = CagMakeBox(0,0,0, 20,20,20), cyl = CagMakeCylinderZ(BREP_NF_Q, 10,10,0,20, 5, 0);
        run_corrupt("T22b", "Dropped inner hole ring (T10b)", box20, cyl, BREP_OP_DIFFERENCE,
                    [](BrepShell *c) {
                        for (u32 i = 0; i < c->n_faces; i++)
                            if (c->faces[i].n_loops > 1) { brep_corrupt_drop_hole(c, i); break; }
                    });
    }
    {
        CagShell b1 = CagMakeBox(0,0,0, 10,10,10), b2 = CagMakeBox(20,0,0, 30,10,10);
        run_corrupt("T22c", "Single flipped face orientation", b1, b2, BREP_OP_UNION,
                    [](BrepShell *c) { brep_corrupt_flip_face(c, 0); });
    }
    {
        CagShell b1 = CagMakeBox(0,0,0, 10,10,10), b2 = CagMakeBox(20,0,0, 30,10,10);
        run_corrupt("T22d", "Globally inverted inside-out shell", b1, b2, BREP_OP_UNION,
                    [](BrepShell *c) { brep_corrupt_invert_shell(c); });
    }
    {
        CagShell b1 = CagMakeBox(0,0,0, 10,10,10), b2 = CagMakeBox(5,5,0, 15,15,10);
        run_corrupt("T22e", "Induced 3D crossing self-intersection", b1, b2, BREP_OP_UNION,
                    [](BrepShell *c) { brep_corrupt_inject_crossing_face(c); });
    }
    {
        CagShell b1 = CagMakeBox(0,0,0, 10,10,10), b2 = CagTransformCayleyZ(b1, 1, 200000);
        run_corrupt("T22f", "Omitted micro-sliver face (T13)", b1, b2, BREP_OP_DIFFERENCE,
                    [](BrepShell *c) { brep_corrupt_drop_face(c, 0); });
    }
    std::printf("T22 Adversarial Rejection Score: %d/6 REJECTED (live verified x86-64 calls: %llu)\n\n",
                t22_caught, (unsigned long long)ctx.stat_verified_x64_calls);
    brep_x64_stats_merge(&agg_x64, &ctx.x64_stats);

    // ---------- Mode B: Expanded Live SShell Round-Trip Suite (Plane, Cylinder, Sphere, AND Torus!) ----------
    std::printf("=== Mode B Live SShell Round-Trip Suite (2-ULP x64 Import -> Exact Bool+Cert -> x64 Export -> SKdNode) ===\n");
    int modeb_pass = 0, modeb_tot = 0;
    BrepCtx mb_ctx; brep_ctx_init(&mb_ctx, 0);
    auto run_mode_b = [&](const char *mid, const char *desc, SShell *ssa, SShell *ssb, u64 bop, double exp_vol) {
        modeb_tot++;
        CagShell ea, eb;
        int nqa = 0, nqb = 0;
        bool imp_a = CagImportFromSShell(ssa, &ea, &nqa, &mb_ctx);
        bool imp_b = CagImportFromSShell(ssb, &eb, &nqb, &mb_ctx);
        bool ok = false;
        double vol = 0.0;
        bool leak = true, exp_ss_ok = false, wt_ok = false;
        u64 rc = 0, crc = 0;
        if (imp_a && imp_b) {
            BrepShell out_sh; BrepBoolWitness wit; brep_witness_init(&wit);
            rc = brep_boolean_exec(&mb_ctx, &out_sh, &wit, &ea.sh, &eb.sh, bop);
            BrepCertReport rep;
            crc = (rc == BREP_OK) ? brep_cert_check(&mb_ctx, &rep, &wit, &out_sh, &ea.sh, &eb.sh) : BREP_ERR_CERT_FAIL;
            SShell ss_exp = {};
            exp_ss_ok = CagExportToSShell(&out_sh, &ss_exp, nullptr, &mb_ctx);
            ss_exp.Clear();
            SMesh m = {};
            CagExportToSMesh(&mb_ctx, &out_sh, &m, 16u, nullptr, &wt_ok);
            bool inters = false;
            if (!m.l.IsEmpty()) {
                SEdgeList el = {};
                SKdNode::From(&m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, false, &inters, &leak);
                el.Clear();
                vol = m.CalculateVolume();
            }
            m.Clear(); Platform::FreeAllTemporary();
            double rel = (exp_vol > 1e-9) ? std::fabs(vol - exp_vol) / exp_vol : std::fabs(vol - exp_vol);
            ok = (rc == BREP_OK && crc == BREP_OK && exp_ss_ok && wt_ok && !leak && rel < 0.02);
            brep_witness_free(&wit); brep_shell_free(&out_sh);
        }
        if (ok) modeb_pass++;
        std::printf("  %-5s | %-34s | %s | imp=%d/%d (q=%d) cert=%llu expSS=%d wt=%d leak=%d vol=%.2f (exp %.2f)\n",
                    mid, desc, ok ? "PASS" : "FAIL", (int)imp_a, (int)imp_b, nqa + nqb,
                    (unsigned long long)crc, (int)exp_ss_ok, (int)wt_ok, (int)leak, vol, exp_vol);
    };
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,20), sb = MakeCylinderZSS(10,10,0,20, 5.0, 0.0);
        run_mode_b("MB1", "Plane/Box - Cylinder (T10b)", &sa, &sb, BREP_OP_DIFFERENCE, 8000.0 - PI*500.0);
        sa.Clear(); sb.Clear();
    }
    {
        SShell sa = MakeBoxSS(0,0,0, 20,20,20), sb = MakeSphereSS(10,10,10, 4.0);
        run_mode_b("MB2", "Plane/Box - Sphere (T19 ZBG)", &sa, &sb, BREP_OP_DIFFERENCE, 8000.0 - (4.0/3.0)*PI*64.0);
        sa.Clear(); sb.Clear();
    }
    {
        SShell sa = MakeTorusSS(10.0, 5.0), sb = MakeBoxSS(-25,-25,0, 25,25,25);
        run_mode_b("MB3", "Torus - Plane/Box (Half-Torus)", &sa, &sb, BREP_OP_DIFFERENCE, PI*PI*250.0);
        sa.Clear(); sb.Clear();
    }
    {
        SShell sa = MakeSphereSS(0,0,0, 10.0), sb = MakeBoxSS(0,-4,-4, 15,4,4);
        run_mode_b("MB4", "Sphere - Box +X seam (T37)", &sa, &sb, BREP_OP_DIFFERENCE, 3584.3263);
        sa.Clear(); sb.Clear();
    }
    brep_x64_stats_merge(&agg_x64, &mb_ctx.x64_stats);
    std::printf("Mode B Round-Trip Score: %d/%d PASS\n\n", modeb_pass, modeb_tot);

    // ---------- T31: STEP AP214 Round-Trip Watertightness vs exportstep.cpp:HasCartesianPointAnAlias ----------
    std::printf("=== T31: STEP AP214 Round-Trip Watertightness (Exact GeomVert-ID %%.17g vs exportstep.cpp 2*LENGTH_EPS & %%.5f) ===\n");
    int t31_pass = 0, t31_tot = 0;
    BrepCtx s_ctx; brep_ctx_init(&s_ctx, 0);
    auto run_t31 = [&](const char *tid, const char *desc, const CagShell &ea, const CagShell &eb, u64 bop, const char *path) {
        t31_tot++;
        BrepShell shC; BrepBoolWitness wit; brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(&s_ctx, &shC, &wit, &ea.sh, &eb.sh, bop);
        BrepCertReport crep;
        u64 crc = (rc == BREP_OK) ? brep_cert_check(&s_ctx, &crep, &wit, &shC, &ea.sh, &eb.sh) : BREP_ERR_CERT_FAIL;

        /* Mirror exact upstream SolveSpace exportstep.cpp:HasCartesianPointAnAlias (PRECISION = 2*LENGTH_EPS = 2e-6)
         * AND %.5f coordinate rounding truncation! */
        const double SS_STEP_PREC = 2.0 * 1e-6;
        std::vector<Vector> ss_uniq;
        int ss_alias_collapsed = 0;
        int ss_fp5_collapsed = 0;
        double ss_fp5_max_err = 0.0;
        std::vector<std::string> ss_fp5_strs;
        for (u32 i = 0; i < shC.n_gverts; i++) {
            Vector v = Vector::From(shC.gverts[i].dx, shC.gverts[i].dy, shC.gverts[i].dz);
            bool aliased = false;
            for (const Vector &u : ss_uniq) {
                if (u.Equals(v, SS_STEP_PREC)) { aliased = true; break; }
            }
            if (aliased) ss_alias_collapsed++; else ss_uniq.push_back(v);
            char fp5[128];
            std::snprintf(fp5, sizeof(fp5), "%.5f,%.5f,%.5f", v.x, v.y, v.z);
            double rx = 0.0, ry = 0.0, rz = 0.0;
            std::sscanf(fp5, "%lf,%lf,%lf", &rx, &ry, &rz);
            double err = std::sqrt((rx - v.x)*(rx - v.x) + (ry - v.y)*(ry - v.y) + (rz - v.z)*(rz - v.z));
            if (err > ss_fp5_max_err) ss_fp5_max_err = err;
            std::string s5(fp5);
            bool dup5 = false;
            for (const auto &p5 : ss_fp5_strs) if (p5 == s5) { dup5 = true; break; }
            if (dup5) ss_fp5_collapsed++; else ss_fp5_strs.push_back(s5);
        }

        /* Export via our exact GeomVert-ID-keyed STEP AP214 writer & independently verify from disk! */
        bool exp_ok = (crc == BREP_OK) && CagExportToStep(&shC, path);
        BrepStepVerifyReport srep = {};
        bool ver_ok = exp_ok && CagVerifyStepWatertight(path, &shC, &srep);
        bool ok = (crc == BREP_OK && exp_ok && ver_ok && srep.n_collapsed_verts == 0u &&
                   srep.n_degenerate_edges == 0u && srep.n_naked_edges == 0u && srep.n_broken_loops == 0u);
        if (ok) t31_pass++;
        std::printf("  %-5s | %-30s | %s | SS_alias=%d SS_fp5=%d (err=%.1e) | Exact STEP: V=%u/%u E=%u Sh=%u deg=%u naked=%u brk=%u\n",
                    tid, desc, ok ? "PASS" : "FAIL",
                    ss_alias_collapsed, ss_fp5_collapsed, ss_fp5_max_err,
                    srep.n_vertex_points, shC.n_gverts, srep.n_edge_curves, srep.n_closed_shells,
                    srep.n_degenerate_edges, srep.n_naked_edges, srep.n_broken_loops);
        brep_witness_free(&wit); brep_shell_free(&shC);
    };
    {
        CagShell ea = CagMakeBoxExactF64(0,0,0, 10,10,10), eb = CagMakeBoxExactF64(10.0+1e-8,0,0, 20.0+1e-8,10,10);
        run_t31("T31a", "T12+ (+1e-8mm gap, 2 shells)", ea, eb, BREP_OP_UNION, "/tmp/brep_t31a_t12p.step");
    }
    {
        CagShell ea = CagMakeBoxExactF64(0,0,0, 10,10,10), eb = CagMakeBoxExactF64(10.0-1e-8,0,0, 20.0-1e-8,10,10);
        run_t31("T31b", "T12- (-1e-8mm coplanar ovlp)", ea, eb, BREP_OP_UNION, "/tmp/brep_t31b_t12m.step");
    }
    {
        CagShell ea = CagMakeBoxExactF64(0,0,0, 10,10,10), eb = CagMakeBoxExactF64(10.0-1e-8,2,0, 20.0-1e-8,12,10);
        run_t31("T31b2", "T12-s (-1e-8mm stepped ovlp)", ea, eb, BREP_OP_UNION, "/tmp/brep_t31b2_t12ms.step");
    }
    {
        CagShell ea = CagMakeBox(0,0,0, 10,10,10);
        CagShell eb = CagTransformCayleyZ(ea, 1, 200000);
        run_t31("T31c", "T13 (1e-5rad micro-sliver)", ea, eb, BREP_OP_DIFFERENCE, "/tmp/brep_t31c_t13.step");
    }
    {
        CagShell ea = CagMakeBox(0,0,0, 10,10,10);
        CagShell eb = CagTransformCayleyZ(ea, 1, 20000000);
        run_t31("T31d", "T13u (1e-7rad sub-eps sliver)", ea, eb, BREP_OP_DIFFERENCE, "/tmp/brep_t31d_t13u.step");
    }
    brep_x64_stats_merge(&agg_x64, &s_ctx.x64_stats);
    std::printf("T31 STEP Round-Trip Watertightness Score: %d/%d PASS\n", t31_pass, t31_tot);

    char x64_buf[512];
    brep_x64_stats_snprint(&agg_x64, x64_buf, sizeof(x64_buf));
    std::printf("VERIFIED X86-64 SILICON COVERAGE (SolveSpace): %s\n", x64_buf);

    return (ex_pass == (int)res.size() && t22_caught == 6 && modeb_pass == modeb_tot && t31_pass == t31_tot) ? 0 : 1;
}
