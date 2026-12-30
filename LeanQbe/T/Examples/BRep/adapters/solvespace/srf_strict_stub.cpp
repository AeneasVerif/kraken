/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Clean-room Stage V5d-2 Strict Verified-Only `src/srf/` Replacement (`srf_strict_stub.cpp`):
 * Compiled ONLY under `-DSOLVESPACE_STRICT_VERIFIED_ONLY=ON` (`-DBREP_STRICT_VERIFIED_ONLY`),
 * replacing ALL 9 unverified upstream `src/srf/` `.cpp` files (`boolean.cpp`, `surfinter.cpp`,
 * `curve.cpp`, `surface.cpp`, `merge.cpp`, `ratpoly.cpp`, `raycast.cpp`, `shell.cpp`,
 * `triangulate.cpp`).
 *
 * Implements ONLY:
 *   1. 2D/3D sketch curve data utilities (`SBezier`, `SBezierList`, `SBezierLoop`,
 *      `SBezierLoopSet`, `SBezierLoopSetSet`) needed by SolveSpace's 2D sketcher & renderer;
 *   2. 2D sketch polygon fill triangulation (`SPolygon::TriangulateInto`) powered by
 *      kernel-verified x86-64 `leanqbe_brep_vk_bridge_and_earclip_face`;
 *   3. Minimal container-only `SShell`/`SSurface`/`SCurve` Clear/Copy/IsEmpty/FromPlane glue.
 *
 * Contains ZERO unverified 3D B-Rep Boolean, intersection, surface-generation, or
 * raycast implementations (`UNVERIFIED_SRF_BOOL_SYMS = 0`).
 */
#include "solvespace.h"
#include "vkernel_strict_core.hpp"

#include <algorithm>
#include <cmath>
#include <vector>

namespace SolveSpace {

namespace {

constexpr double kCurveEps = LENGTH_EPS * 1e-2;

double eval_bernstein(int k, int deg, double t) {
    double s = 1.0 - t;
    if (deg == 1) return (k == 0) ? s : t;
    if (deg == 2) {
        if (k == 0) return s * s;
        if (k == 1) return 2.0 * s * t;
        return t * t;
    }
    if (deg == 3) {
        if (k == 0) return s * s * s;
        if (k == 1) return 3.0 * s * s * t;
        if (k == 2) return 3.0 * s * t * t;
        return t * t * t;
    }
    return (k == 0) ? 1.0 : 0.0;
}

double eval_bernstein_deriv(int k, int deg, double t) {
    double s = 1.0 - t;
    if (deg == 1) return (k == 0) ? -1.0 : 1.0;
    if (deg == 2) {
        if (k == 0) return -2.0 * s;
        if (k == 1) return 2.0 * (s - t);
        return 2.0 * t;
    }
    if (deg == 3) {
        if (k == 0) return -3.0 * s * s;
        if (k == 1) return 3.0 * s * (s - 2.0 * t);
        if (k == 2) return 3.0 * t * (2.0 * s - t);
        return 3.0 * t * t;
    }
    return 0.0;
}

} // namespace

/* ============================================================================
 * 1. 2D/3D Sketch Curve Utilities (`SBezier`, `SBezierList`, `SBezierLoop*`)
 * ============================================================================ */

SBezier SBezier::From(Vector4 p0, Vector4 p1) {
    SBezier r = {};
    r.deg = 1;
    r.weight[0] = p0.w; r.ctrl[0] = p0.PerspectiveProject();
    r.weight[1] = p1.w; r.ctrl[1] = p1.PerspectiveProject();
    return r;
}

SBezier SBezier::From(Vector4 p0, Vector4 p1, Vector4 p2) {
    SBezier r = {};
    r.deg = 2;
    r.weight[0] = p0.w; r.ctrl[0] = p0.PerspectiveProject();
    r.weight[1] = p1.w; r.ctrl[1] = p1.PerspectiveProject();
    r.weight[2] = p2.w; r.ctrl[2] = p2.PerspectiveProject();
    return r;
}

SBezier SBezier::From(Vector4 p0, Vector4 p1, Vector4 p2, Vector4 p3) {
    SBezier r = {};
    r.deg = 3;
    r.weight[0] = p0.w; r.ctrl[0] = p0.PerspectiveProject();
    r.weight[1] = p1.w; r.ctrl[1] = p1.PerspectiveProject();
    r.weight[2] = p2.w; r.ctrl[2] = p2.PerspectiveProject();
    r.weight[3] = p3.w; r.ctrl[3] = p3.PerspectiveProject();
    return r;
}

SBezier SBezier::From(Vector p0, Vector p1) {
    return SBezier::From(p0.Project4d(), p1.Project4d());
}

SBezier SBezier::From(Vector p0, Vector p1, Vector p2) {
    return SBezier::From(p0.Project4d(), p1.Project4d(), p2.Project4d());
}

SBezier SBezier::From(Vector p0, Vector p1, Vector p2, Vector p3) {
    return SBezier::From(p0.Project4d(), p1.Project4d(), p2.Project4d(), p3.Project4d());
}

Vector SBezier::Start() const  { return ctrl[0]; }
Vector SBezier::Finish() const { return ctrl[deg]; }

void SBezier::Reverse() {
    for (int i = 0; i < (deg + 1) / 2; i++) {
        std::swap(ctrl[i], ctrl[deg - i]);
        std::swap(weight[i], weight[deg - i]);
    }
}

void SBezier::ScaleSelfBy(double s) {
    for (int i = 0; i <= deg; i++) ctrl[i] = ctrl[i].ScaledBy(s);
}

void SBezier::GetBoundingProjd(Vector u, Vector orig, double *umin, double *umax) const {
    for (int i = 0; i <= deg; i++) {
        double ut = ctrl[i].Minus(orig).Dot(u);
        if (ut < *umin) *umin = ut;
        if (ut > *umax) *umax = ut;
    }
}

SBezier SBezier::TransformedBy(Vector t, Quaternion q, double scale) const {
    SBezier r = *this;
    for (int i = 0; i <= deg; i++) {
        r.ctrl[i] = q.Rotate(r.ctrl[i].ScaledBy(scale)).Plus(t);
    }
    return r;
}

bool SBezier::IsInPlane(Vector n, double d) const {
    for (int i = 0; i <= deg; i++) {
        if (std::fabs(ctrl[i].Dot(n) - d) > LENGTH_EPS) return false;
    }
    return true;
}

bool SBezier::IsCircle(Vector axis, Vector *center, double *r) const {
    if (deg != 2) return false;
    if (ctrl[1].DistanceToLine(ctrl[0], ctrl[2].Minus(ctrl[0])) < LENGTH_EPS) return false;
    Vector t0 = ctrl[0].Minus(ctrl[1]);
    Vector t2 = ctrl[2].Minus(ctrl[1]);
    Vector r0 = axis.Cross(t0);
    Vector r2 = axis.Cross(t2);
    *center = Vector::AtIntersectionOfLines(ctrl[0], ctrl[0].Plus(r0),
                                            ctrl[2], ctrl[2].Plus(r2),
                                            nullptr, nullptr, nullptr);
    double rd0 = center->Minus(ctrl[0]).Magnitude();
    double rd2 = center->Minus(ctrl[2]).Magnitude();
    if (std::fabs(rd0 - rd2) > LENGTH_EPS) return false;
    *r = rd0;

    Vector u = r0.WithMagnitude(1.0);
    Vector v = axis.Cross(u).WithMagnitude(1.0);
    Point2d c2  = center->Project2d(u, v);
    Point2d pa2 = ctrl[0].Project2d(u, v).Minus(c2);
    Point2d pb2 = ctrl[2].Project2d(u, v).Minus(c2);
    double ta = std::atan2(pa2.y, pa2.x);
    double tb = std::atan2(pb2.y, pb2.x);
    double dt = WRAP_NOT_0(tb - ta, 2.0 * PI);
    if (dt > PI) dt = 2.0 * PI - dt;
    return std::fabs(weight[1] - std::cos(dt * 0.5)) <= LENGTH_EPS;
}

bool SBezier::IsRational() const {
    for (int i = 0; i <= deg; i++) {
        if (std::fabs(weight[i] - 1.0) > LENGTH_EPS) return true;
    }
    return false;
}

SBezier SBezier::InPerspective(Vector u, Vector v, Vector n,
                               Vector origin, double cameraTan) const {
    (void)n;
    Quaternion q = Quaternion::From(u, v).Inverse();
    SBezier r = TransformedBy(q.Rotate(origin).ScaledBy(-1.0), q, 1.0);
    for (int i = 0; i <= deg; i++) {
        Vector4 ct = Vector4::From(r.weight[i], r.ctrl[i]);
        ct.w -= ct.z * cameraTan;
        r.ctrl[i] = ct.PerspectiveProject();
        r.weight[i] = ct.w;
    }
    return r;
}

bool SBezier::Equals(SBezier *b) const {
    if (deg != b->deg) return false;
    for (int i = 0; i <= deg; i++) {
        if (!ctrl[i].Equals(b->ctrl[i])) return false;
        if (std::fabs(weight[i] - b->weight[i]) > LENGTH_EPS) return false;
    }
    return true;
}

Vector SBezier::PointAt(double t) const {
    Vector num = {};
    double den = 0.0;
    for (int i = 0; i <= deg; i++) {
        double wB = eval_bernstein(i, deg, t) * weight[i];
        num = num.Plus(ctrl[i].ScaledBy(wB));
        den += wB;
    }
    return (std::fabs(den) > 1e-18) ? num.ScaledBy(1.0 / den) : ctrl[0];
}

Vector SBezier::TangentAt(double t) const {
    Vector num = {}, dnum = {};
    double den = 0.0, dden = 0.0;
    for (int i = 0; i <= deg; i++) {
        double wB  = eval_bernstein(i, deg, t) * weight[i];
        double wBp = eval_bernstein_deriv(i, deg, t) * weight[i];
        num  = num.Plus(ctrl[i].ScaledBy(wB));
        den += wB;
        dnum = dnum.Plus(ctrl[i].ScaledBy(wBp));
        dden += wBp;
    }
    double d2 = den * den;
    if (d2 < 1e-30) return {};
    return dnum.ScaledBy(den).Minus(num.ScaledBy(dden)).ScaledBy(1.0 / d2);
}

void SBezier::ClosestPointTo(Vector p, double *t, bool mustConverge) const {
    double best_d = VERY_POSITIVE;
    *t = 0.0;
    int samples = (deg <= 2) ? 7 : 20;
    for (int i = 0; i < samples; i++) {
        double tr = static_cast<double>(i) / static_cast<double>(samples);
        double d = PointAt(tr).Minus(p).Magnitude();
        if (d < best_d) { best_d = d; *t = tr; }
    }
    int iters = mustConverge ? 15 : 5;
    for (int i = 0; i < iters; i++) {
        Vector p0 = PointAt(*t);
        if (p0.Equals(p, kCurveEps)) return;
        Vector dp = TangentAt(*t);
        if (dp.Magnitude() < 1e-15) return;
        Vector pc = p.ClosestPointOnLine(p0, dp);
        *t += pc.Minus(p0).DivProjected(dp);
    }
}

bool SBezier::PointOnThisAndCurve(const SBezier *sbb, Vector *p) const {
    double ta = 0.0, tb = 0.0;
    ClosestPointTo(*p, &ta, false);
    sbb->ClosestPointTo(*p, &tb, false);
    for (int i = 0; i < 20; i++) {
        Vector pa = PointAt(ta), pb = sbb->PointAt(tb);
        if (pa.Equals(pb, kCurveEps)) { *p = pa; return true; }
        Vector da = TangentAt(ta), db = sbb->TangentAt(tb);
        double tta = 0.0, ttb = 0.0;
        Vector::ClosestPointBetweenLines(pa, da, pb, db, &tta, &ttb);
        ta += tta; tb += ttb;
    }
    return false;
}

bool SBezier::PointOnNonparallelCurve(const SBezier *curve, Vector *p) const {
    if (deg + curve->deg == 2) {
        Vector d1 = ctrl[1].Minus(ctrl[0]).WithMagnitude(1.0);
        Vector d2 = curve->ctrl[1].Minus(curve->ctrl[0]).WithMagnitude(1.0);
        if (d1.Cross(d2).Magnitude() < LENGTH_EPS) return false;
    }
    if (!PointOnThisAndCurve(curve, p)) return false;
    double ta = 0.0, tb = 0.0;
    ClosestPointTo(*p, &ta, false);
    curve->ClosestPointTo(*p, &tb, false);
    Vector da = TangentAt(ta).WithMagnitude(1.0);
    Vector db = curve->TangentAt(tb).WithMagnitude(1.0);
    return da.Cross(db).Magnitude() >= LENGTH_EPS;
}

void SBezier::SplitAt(double t, SBezier *bef, SBezier *aft) const {
    Vector4 ct[4];
    for (int i = 0; i <= deg; i++) ct[i] = Vector4::From(weight[i], ctrl[i]);
    if (deg == 1) {
        Vector4 m = Vector4::Blend(ct[0], ct[1], t);
        *bef = SBezier::From(ct[0], m);
        *aft = SBezier::From(m, ct[1]);
    } else if (deg == 2) {
        Vector4 c01 = Vector4::Blend(ct[0], ct[1], t);
        Vector4 c12 = Vector4::Blend(ct[1], ct[2], t);
        Vector4 m   = Vector4::Blend(c01, c12, t);
        *bef = SBezier::From(ct[0], c01, m);
        *aft = SBezier::From(m, c12, ct[2]);
    } else {
        Vector4 c01   = Vector4::Blend(ct[0], ct[1], t);
        Vector4 c12   = Vector4::Blend(ct[1], ct[2], t);
        Vector4 c23   = Vector4::Blend(ct[2], ct[3], t);
        Vector4 c0112 = Vector4::Blend(c01, c12, t);
        Vector4 c1223 = Vector4::Blend(c12, c23, t);
        Vector4 m     = Vector4::Blend(c0112, c1223, t);
        *bef = SBezier::From(ct[0], c01, c0112, m);
        *aft = SBezier::From(m, c1223, c23, ct[3]);
    }
}

void SBezier::MakePwlWorker(List<Vector> *l, double ta, double tb,
                            double chordTol, double max_dt) const {
    Vector pa = PointAt(ta), pb = PointAt(tb), pm = PointAt(0.5 * (ta + tb));
    double d = pm.DistanceToLine(pa, pb.Minus(pa));
    double step = 1.0 / SS.GetMaxSegments();
    if (((tb - ta) < step || d < chordTol) && ((tb - ta) <= max_dt)) {
        l->Add(&pb);
    } else {
        double tm = 0.5 * (ta + tb);
        MakePwlWorker(l, ta, tm, chordTol, max_dt);
        MakePwlWorker(l, tm, tb, chordTol, max_dt);
    }
}

void SBezier::MakePwlInitialWorker(List<Vector> *l, double ta, double tb,
                                   double chordTol, double max_dt) const {
    Vector pa = PointAt(ta), pb = PointAt(tb), dir = pb.Minus(pa);
    double d1 = PointAt(ta + (tb - ta) * 0.25).DistanceToLine(pa, dir);
    double d2 = PointAt(ta + (tb - ta) * 0.50).DistanceToLine(pa, dir);
    double d3 = PointAt(ta + (tb - ta) * 0.75).DistanceToLine(pa, dir);
    double d = std::max({d1, d2, d3});
    double step = 1.0 / SS.GetMaxSegments();
    if (((tb - ta) < step || d < chordTol) && ((tb - ta) <= max_dt)) {
        l->Add(&pb);
    } else {
        double tm = 0.5 * (ta + tb);
        MakePwlWorker(l, ta, tm, chordTol, max_dt);
        MakePwlWorker(l, tm, tb, chordTol, max_dt);
    }
}

void SBezier::MakePwlInto(List<Vector> *l, double chordTol, double max_dt) const {
    if (EXACT(chordTol == 0.0)) chordTol = SS.ChordTolMm();
    if (EXACT(max_dt == 0.0)) max_dt = (deg == 1) ? 1.0 : 0.25;
    l->Add(&ctrl[0]);
    if (deg == 1 && max_dt >= 1.0) {
        l->Add(&ctrl[1]);
    } else {
        MakePwlInitialWorker(l, 0.0, 0.5, chordTol, max_dt);
        MakePwlInitialWorker(l, 0.5, 1.0, chordTol, max_dt);
    }
}

void SBezier::MakePwlInto(SEdgeList *sel, double chordTol, double max_dt) const {
    List<Vector> lv = {};
    MakePwlInto(&lv, chordTol, max_dt);
    for (int i = 1; i < lv.n; i++) sel->AddEdge(lv[i - 1], lv[i]);
    lv.Clear();
}

void SBezier::MakePwlInto(List<SCurvePt> *l, double chordTol, double max_dt) const {
    List<Vector> lv = {};
    MakePwlInto(&lv, chordTol, max_dt);
    for (int i = 0; i < lv.n; i++) {
        SCurvePt pt = {};
        pt.p = lv[i];
        pt.vertex = (i == 0 || i == lv.n - 1);
        l->Add(&pt);
    }
    lv.Clear();
}

void SBezier::MakePwlInto(SContour *sc, double chordTol, double max_dt) const {
    List<Vector> lv = {};
    MakePwlInto(&lv, chordTol, max_dt);
    for (int i = 0; i < lv.n; i++) sc->AddPoint(lv[i]);
    lv.Clear();
}

void SBezier::MakeNonrationalCubicInto(SBezierList *bl, double tolerance, int depth) const {
    Vector t0 = TangentAt(0.0), t1 = TangentAt(1.0);
    SBezier bnr = SBezier::From(Start(),
                                Start().Plus(t0.ScaledBy(1.0 / 3.0)),
                                Finish().Minus(t1.ScaledBy(1.0 / 3.0)),
                                Finish());
    bool ok = true;
    for (int i = 1; i <= 3; i++) {
        double t = static_cast<double>(i) * 0.25;
        if (PointAt(t).Minus(bnr.PointAt(t)).Magnitude() > tolerance) ok = false;
    }
    if (ok || depth > 3) {
        bl->l.Add(this);
    } else {
        SBezier bef, aft;
        SplitAt(0.5, &bef, &aft);
        bef.MakeNonrationalCubicInto(bl, tolerance, depth + 1);
        aft.MakeNonrationalCubicInto(bl, tolerance, depth + 1);
    }
}

void SBezier::AllIntersectionsWith(const SBezier *sbb, SPointList *spl) const {
    SPointList raw = {};
    SEdgeList ea = {}, eb = {};
    MakePwlInto(&ea);
    sbb->MakePwlInto(&eb);
    for (SEdge *e = ea.l.First(); e; e = ea.l.NextAfter(e)) {
        eb.AnyEdgeCrossings(e->a, e->b, nullptr, &raw);
    }
    for (SPoint *sp = raw.l.First(); sp; sp = raw.l.NextAfter(sp)) {
        Vector p = sp->p;
        if (PointOnThisAndCurve(sbb, &p) && !spl->ContainsPoint(p)) spl->Add(p);
    }
    ea.Clear(); eb.Clear(); raw.Clear();
}

void SBezierList::Clear() { l.Clear(); }

void SBezierList::ScaleSelfBy(double s) {
    for (SBezier *b = l.First(); b; b = l.NextAfter(b)) b->ScaleSelfBy(s);
}

void SBezierList::CullIdenticalBeziers(bool both) {
    l.ClearTags();
    for (int i = 0; i < l.n; i++) {
        SBezier *bi = &l[i];
        SBezier bir = *bi;
        bir.Reverse();
        for (int j = i + 1; j < l.n; j++) {
            SBezier *bj = &l[j];
            if (bj->Equals(bi) || bj->Equals(&bir)) {
                if (both) bi->tag = 1;
                bj->tag = 1;
            }
        }
    }
    l.RemoveTagged();
}

void SBezierList::AllIntersectionsWith(SBezierList *sblb, SPointList *spl) const {
    for (const SBezier *a = l.First(); a; a = l.NextAfter(a)) {
        for (const SBezier *b = sblb->l.First(); b; b = sblb->l.NextAfter(b)) {
            b->AllIntersectionsWith(a, spl);
        }
    }
}

bool SBezierList::GetPlaneContainingBeziers(Vector *p, Vector *u, Vector *v,
                                            Vector *notCoplanarAt) const {
    Vector pt = l.IsEmpty() ? Vector{0, 0, 0} : l[0].Start();
    Vector ptFar = pt, ptOff = pt;
    double farMax = VERY_NEGATIVE;
    for (const SBezier *sb = l.First(); sb; sb = l.NextAfter(sb)) {
        for (int i = 0; i <= sb->deg; i++) {
            double m = pt.Minus(sb->ctrl[i]).Magnitude();
            if (m > farMax) { farMax = m; ptFar = sb->ctrl[i]; }
        }
    }
    if (ptFar.Equals(pt)) {
        *p = pt; *u = {1, 0, 0}; *v = {0, 1, 0};
        return true;
    }
    Vector dp = ptFar.Minus(pt);
    double offMax = VERY_NEGATIVE;
    for (const SBezier *sb = l.First(); sb; sb = l.NextAfter(sb)) {
        for (int i = 0; i <= sb->deg; i++) {
            double m = sb->ctrl[i].DistanceToLine(pt, dp);
            if (m > offMax) { offMax = m; ptOff = sb->ctrl[i]; }
        }
    }
    *p = pt;
    if (offMax < LENGTH_EPS) {
        *u = dp.WithMagnitude(1.0);
        *v = u->Normal(0).WithMagnitude(1.0);
    } else {
        Vector n = dp.Cross(ptOff.Minus(pt));
        *u = n.Normal(0).WithMagnitude(1.0);
        *v = n.Normal(1).WithMagnitude(1.0);
    }
    Vector n = u->Cross(*v).WithMagnitude(1.0);
    double d = p->Dot(n);
    for (const SBezier *sb = l.First(); sb; sb = l.NextAfter(sb)) {
        for (int i = 0; i <= sb->deg; i++) {
            if (std::fabs(n.Dot(sb->ctrl[i]) - d) > LENGTH_EPS) {
                if (notCoplanarAt) *notCoplanarAt = sb->ctrl[i];
                return false;
            }
        }
    }
    return true;
}

SBezierLoop SBezierLoop::FromCurves(SBezierList *sbl, bool *allClosed, SEdge *errorAt) {
    SBezierLoop loop = {};
    if (sbl->l.n < 1) { *allClosed = false; return loop; }
    sbl->l.ClearTags();
    SBezier *first = &sbl->l[0];
    first->tag = 1;
    loop.l.Add(first);
    Vector start = first->Start(), hanging = first->Finish();
    int auxA = first->auxA;
    sbl->l.RemoveTagged();

    while (!sbl->l.IsEmpty() && !hanging.Equals(start)) {
        bool found = false;
        for (int i = 0; i < sbl->l.n; i++) {
            SBezier *test = &sbl->l[i];
            if (test->Finish().Equals(hanging) && test->auxA == auxA) test->Reverse();
            if (test->Start().Equals(hanging) && test->auxA == auxA) {
                test->tag = 1;
                loop.l.Add(test);
                hanging = test->Finish();
                sbl->l.RemoveTagged();
                found = true;
                break;
            }
        }
        if (!found) {
            if (errorAt) { errorAt->a = hanging; errorAt->b = start; }
            *allClosed = false;
            return loop;
        }
    }
    if (hanging.Equals(start)) {
        *allClosed = true;
    } else {
        if (errorAt) { errorAt->a = hanging; errorAt->b = start; }
        *allClosed = false;
    }
    return loop;
}

void SBezierLoop::Reverse() {
    l.Reverse();
    for (SBezier *sb = l.First(); sb; sb = l.NextAfter(sb)) sb->Reverse();
}

void SBezierLoop::GetBoundingProjd(Vector u, Vector orig, double *umin, double *umax) const {
    for (const SBezier *sb = l.First(); sb; sb = l.NextAfter(sb)) {
        sb->GetBoundingProjd(u, orig, umin, umax);
    }
}

void SBezierLoop::MakePwlInto(SContour *sc, double chordTol) const {
    for (const SBezier *sb = l.First(); sb; sb = l.NextAfter(sb)) {
        sb->MakePwlInto(sc, chordTol);
        if (l.NextAfter(sb) != nullptr) sc->l.RemoveLast(1);
    }
    if (!sc->l.IsEmpty() && sc->l.Last()->p.Equals(sc->l.First()->p)) {
        *sc->l.Last() = *sc->l.First();
    }
}

bool SBezierLoop::IsClosed() const {
    return !l.IsEmpty() && l.First()->Start().Equals(l.Last()->Finish());
}

SBezierLoopSet SBezierLoopSet::From(SBezierList *sbl, SPolygon *poly, double chordTol,
                                    bool *allClosed, SEdge *errorAt,
                                    SBezierLoopSet *openContours) {
    SBezierLoopSet ret = {};
    *allClosed = true;
    while (!sbl->l.IsEmpty()) {
        bool thisClosed = false;
        SBezierLoop lp = SBezierLoop::FromCurves(sbl, &thisClosed, errorAt);
        if (!thisClosed) {
            *allClosed = false;
            if (openContours) openContours->l.Add(&lp);
            else lp.Clear();
        } else {
            ret.l.Add(&lp);
            poly->AddEmptyContour();
            lp.MakePwlInto(poly->l.Last(), chordTol);
        }
    }
    poly->normal = poly->ComputeNormal();
    ret.normal = poly->normal;
    ret.point = (poly->l.n > 0) ? poly->AnyPoint() : Vector{0, 0, 0};
    return ret;
}

void SBezierLoopSet::GetBoundingProjd(Vector u, Vector orig, double *umin, double *umax) const {
    for (const SBezierLoop *sbl = l.First(); sbl; sbl = l.NextAfter(sbl)) {
        sbl->GetBoundingProjd(u, orig, umin, umax);
    }
}

double SBezierLoopSet::SignedArea() {
    if (EXACT(area == 0.0)) {
        SPolygon sp = {};
        MakePwlInto(&sp);
        sp.normal = sp.ComputeNormal();
        area = sp.SignedArea();
        sp.Clear();
    }
    return area;
}

void SBezierLoopSet::MakePwlInto(SPolygon *sp) const {
    for (const SBezierLoop *sbl = l.First(); sbl; sbl = l.NextAfter(sbl)) {
        sp->AddEmptyContour();
        sbl->MakePwlInto(sp->l.Last());
    }
}

void SBezierLoopSet::Clear() {
    for (int i = 0; i < l.n; i++) l[i].Clear();
    l.Clear();
}

void SBezierLoopSetSet::FindOuterFacesFrom(SBezierList *sbl, SPolygon *spxyz,
                                           SSurface *srfuv, double chordTol,
                                           bool *allClosed, SEdge *notClosedAt,
                                           bool *allCoplanar, Vector *notCoplanarAt,
                                           SBezierLoopSet *openContours) {
    SSurface srfPlane = {};
    if (!srfuv) {
        Vector p, u, v;
        bool cop = sbl->GetPlaneContainingBeziers(&p, &u, &v, notCoplanarAt);
        if (allCoplanar) *allCoplanar = cop;
        if (!cop) {
            if (openContours) {
                for (SBezier *sb = sbl->l.First(); sb; sb = sbl->l.NextAfter(sb)) {
                    SBezierLoop lp = {};
                    lp.l.Add(sb);
                    openContours->l.Add(&lp);
                }
            }
            return;
        }
        srfPlane = SSurface::FromPlane(p, u, v);
        srfuv = &srfPlane;
    }

    SBezierLoopSet sbls = SBezierLoopSet::From(sbl, spxyz, chordTol,
                                               allClosed, notClosedAt, openContours);
    if (sbls.l.n != spxyz->l.n) return;

    SPolygon spuv = {};
    for (SContour *sc = spxyz->l.First(); sc; sc = spxyz->l.NextAfter(sc)) {
        spuv.AddEmptyContour();
        for (SPoint *pt = sc->l.First(); pt; pt = sc->l.NextAfter(pt)) {
            double uu = 0.0, vv = 0.0;
            srfuv->ClosestPointTo(pt->p, &uu, &vv);
            spuv.l.Last()->AddPoint({uu, vv, 0.0});
        }
    }
    spuv.normal = {0, 0, 1};
    spuv.FixContourDirections();

    static constexpr int OUTER_LOOP = 10, INNER_LOOP = 20, USED_LOOP = 30;
    for (int i = 0; i < spuv.l.n; i++) {
        SContour *c = &spuv.l[i];
        SBezierLoop *bl = &sbls.l[i];
        if (c->tag) bl->Reverse();
        bl->tag = c->IsClockwiseProjdToNormal(spuv.normal) ? INNER_LOOP : OUTER_LOOP;
    }

    bool remaining = true;
    while (remaining) {
        remaining = false;
        for (int i = 0; i < sbls.l.n; i++) {
            SBezierLoop *loop = &sbls.l[i];
            if (loop->tag != OUTER_LOOP) continue;
            bool has_nested_outer = false;
            for (int j = 0; j < sbls.l.n; j++) {
                if (i == j || sbls.l[j].tag != OUTER_LOOP) continue;
                Vector p = spuv.l[j].AnyEdgeMidpoint();
                if (spuv.l[i].ContainsPointProjdToNormal(spuv.normal, p)) {
                    has_nested_outer = true;
                    break;
                }
            }
            if (has_nested_outer) continue;

            SBezierLoopSet group = {};
            remaining = true;
            loop->tag = USED_LOOP;
            group.l.Add(loop);
            int auxA = (loop->l.n > 0) ? loop->l[0].auxA : 0;
            for (int j = 0; j < sbls.l.n; j++) {
                SBezierLoop *inner = &sbls.l[j];
                if (inner->tag != INNER_LOOP || inner->l.n < 1) continue;
                if (inner->l[0].auxA != auxA) continue;
                Vector p = spuv.l[j].AnyEdgeMidpoint();
                if (spuv.l[i].ContainsPointProjdToNormal(spuv.normal, p)) {
                    group.l.Add(inner);
                    inner->tag = USED_LOOP;
                }
            }
            group.point = srfuv->PointAt(0.0, 0.0);
            group.normal = srfuv->NormalAt(0.0, 0.0);
            l.Add(&group);
        }
    }

    for (int i = 0; i < sbls.l.n; i++) {
        SBezierLoop *loop = &sbls.l[i];
        if (loop->tag == USED_LOOP) continue;
        if (openContours) openContours->l.Add(loop);
        else loop->Clear();
    }
    sbls.l.Clear();
    spuv.Clear();
}

void SBezierLoopSetSet::AddOpenPath(SBezier *sb) {
    SBezierLoop lp = {};
    lp.l.Add(sb);
    SBezierLoopSet ls = {};
    ls.l.Add(&lp);
    l.Add(&ls);
}

void SBezierLoopSetSet::Clear() {
    for (SBezierLoopSet *sbls = l.First(); sbls; sbls = l.NextAfter(sbls)) sbls->Clear();
    l.Clear();
}

/* ============================================================================
 * 2. 2D Sketch Fill Triangulation (`SPolygon::TriangulateInto` via VKernelPoly)
 * ============================================================================ */

void SPolygon::TriangulateInto(SMesh *m) const {
    if (!m || l.IsEmpty()) return;
    Vector n = normal.Equals({0, 0, 0}) ? ComputeNormal() : normal;
    if (n.Magnitude() < LENGTH_EPS || !std::isfinite(n.x) || !std::isfinite(n.y) || !std::isfinite(n.z)) {
        return;
    }
    n = n.WithMagnitude(1.0);
    Vector u = n.Normal(0).WithMagnitude(1.0);
    Vector v = n.Normal(1).WithMagnitude(1.0);
    /* Enforce right-handed (u, v, n) so CCW in (u, v) matches +n! */
    if (u.Cross(v).Dot(n) < 0.0) v = v.ScaledBy(-1.0);

    struct Cont2D {
        std::vector<Vector>                    pts3;
        std::vector<std::pair<double, double>> uv;
        int                                    depth = 0;
        int                                    parent = -1;
    };
    std::vector<Cont2D> conts;
    for (int ci = 0; ci < l.n; ci++) {
        const SContour &c = l[ci];
        int np = c.l.n;
        if (np >= 2 && c.l[0].p.Equals(c.l[np - 1].p)) np--;
        if (np < 3) continue;
        Cont2D cur;
        bool finite_ok = true;
        for (int k = 0; k < np; k++) {
            Vector p = c.l[k].p;
            if (!std::isfinite(p.x) || !std::isfinite(p.y) || !std::isfinite(p.z)) {
                finite_ok = false;
                break;
            }
            double uu = p.Dot(u), vv = p.Dot(v);
            if (!std::isfinite(uu) || !std::isfinite(vv)) { finite_ok = false; break; }
            cur.pts3.push_back(p);
            cur.uv.push_back({uu, vv});
        }
        if (!finite_ok || cur.uv.size() < 3) continue;
        double area2 = 0.0;
        for (size_t i = 0; i < cur.uv.size(); i++) {
            size_t j = (i + 1) % cur.uv.size();
            area2 += cur.uv[i].first * cur.uv[j].second - cur.uv[j].first * cur.uv[i].second;
        }
        if (!std::isfinite(area2) || std::fabs(area2) < 1e-12) continue;
        /* Normalize initially CCW in (u, v); holes will be flipped CW per island below. */
        if (area2 < 0.0) {
            std::reverse(cur.pts3.begin(), cur.pts3.end());
            std::reverse(cur.uv.begin(), cur.uv.end());
        }
        conts.push_back(std::move(cur));
    }
    if (conts.empty()) return;

    auto pt_in_poly = [](double px, double py, const std::vector<std::pair<double, double>> &poly) -> bool {
        bool in = false;
        for (size_t i = 0, j = poly.size() - 1; i < poly.size(); j = i++) {
            double xi = poly[i].first, yi = poly[i].second;
            double xj = poly[j].first, yj = poly[j].second;
            if (((yi > py) != (yj > py)) && (px < (xj - xi) * (py - yi) / (yj - yi) + xi)) in = !in;
        }
        return in;
    };

    /* P1-1: Group contours into (CCW outer, contained CW holes) islands by nesting parity! */
    for (size_t i = 0; i < conts.size(); i++) {
        for (size_t j = 0; j < conts.size(); j++) {
            if (i != j && pt_in_poly(conts[i].uv[0].first, conts[i].uv[0].second, conts[j].uv)) {
                conts[i].depth++;
            }
        }
    }
    for (size_t i = 0; i < conts.size(); i++) {
        if ((conts[i].depth & 1) == 0) continue;
        for (size_t j = 0; j < conts.size(); j++) {
            if (i != j && conts[j].depth == conts[i].depth - 1
                && pt_in_poly(conts[i].uv[0].first, conts[i].uv[0].second, conts[j].uv)) {
                conts[i].parent = static_cast<int>(j);
                break;
            }
        }
    }

    for (size_t oi = 0; oi < conts.size(); oi++) {
        if ((conts[oi].depth & 1) != 0) continue;
        std::vector<Vector> all3;
        std::vector<std::pair<double, double>> uv;
        std::vector<VkPolyLoop2> lps2;
        auto push_loop = [&](const Cont2D &ct, bool reverse_cw) {
            size_t st = all3.size();
            const size_t cnt = ct.uv.size();
            for (size_t k = 0; k < cnt; k++) {
                size_t idx = reverse_cw ? (cnt - 1 - k) : k;
                all3.push_back(ct.pts3[idx]);
                uv.push_back(ct.uv[idx]);
            }
            lps2.push_back({st, cnt});
        };
        push_loop(conts[oi], /*reverse_cw=*/false);
        for (size_t hi = 0; hi < conts.size(); hi++) {
            if ((conts[hi].depth & 1) == 1 && conts[hi].parent == static_cast<int>(oi)) {
                push_loop(conts[hi], /*reverse_cw=*/true);
            }
        }
        double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
        for (const auto &p : uv) {
            umin = std::min(umin, p.first); umax = std::max(umax, p.first);
            vmin = std::min(vmin, p.second); vmax = std::max(vmax, p.second);
        }
        double span = std::max({umax - umin, vmax - vmin, 1e-9});
        if (!std::isfinite(span) || span <= 0.0) continue;
        double sc = 131072.0 / span;
        double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
        if (!std::isfinite(sc) || !std::isfinite(uc) || !std::isfinite(vc)) continue;

        std::vector<VkPolyPt2> pts2(uv.size());
        bool round_ok = true;
        for (size_t i = 0; i < uv.size(); i++) {
            double su = (uv[i].first - uc) * sc, sv = (uv[i].second - vc) * sc;
            if (!std::isfinite(su) || !std::isfinite(sv)
                || std::fabs(su) > static_cast<double>(VKPOLY_COORD_BOUND)
                || std::fabs(sv) > static_cast<double>(VKPOLY_COORD_BOUND)) {
                round_ok = false;
                break;
            }
            pts2[i] = {static_cast<int64_t>(std::llround(su)),
                       static_cast<int64_t>(std::llround(sv))};
        }
        if (!round_ok) continue;

        std::vector<VkPolyTri2> tris;
        int64_t a2 = 0;
        if (!slvs_vkstrict::earclip_face_2d(pts2, lps2, tris, a2)) continue;
        for (const auto &t : tris) {
            STriangle st = {};
            st.a = all3[static_cast<size_t>(t.i0)];
            st.b = all3[static_cast<size_t>(t.i1)];
            st.c = all3[static_cast<size_t>(t.i2)];
            if ((st.b.Minus(st.a)).Cross(st.c.Minus(st.a)).Dot(n) < 0.0) {
                std::swap(st.b, st.c);
            }
            st.an = st.bn = st.cn = n;
            m->AddTriangle(&st);
        }
    }
}

/* ============================================================================
 * 3. Minimal Container-Only `SSurface` / `SCurve` / `SShell` Glue
 *    (ZERO unverified B-Rep Booleans, intersections, or surface generators!)
 * ============================================================================ */

SSurface SSurface::FromPlane(Vector pt, Vector u, Vector v) {
    SSurface r = {};
    r.degm = 1;
    r.degn = 1;
    r.ctrl[0][0] = pt;
    r.ctrl[1][0] = pt.Plus(u);
    r.ctrl[0][1] = pt.Plus(v);
    r.ctrl[1][1] = pt.Plus(u).Plus(v);
    r.weight[0][0] = r.weight[1][0] = r.weight[0][1] = r.weight[1][1] = 1.0;
    return r;
}

Vector SSurface::PointAt(double u, double v) const {
    Vector p00 = ctrl[0][0], p10 = ctrl[1][0], p01 = ctrl[0][1], p11 = ctrl[1][1];
    return p00.ScaledBy((1.0 - u) * (1.0 - v))
        .Plus(p10.ScaledBy(u * (1.0 - v)))
        .Plus(p01.ScaledBy((1.0 - u) * v))
        .Plus(p11.ScaledBy(u * v));
}

Vector SSurface::PointAt(Point2d puv) const { return PointAt(puv.x, puv.y); }

Vector SSurface::NormalAt(double u, double v) const {
    (void)u; (void)v;
    Vector du = ctrl[1][0].Minus(ctrl[0][0]);
    Vector dv = ctrl[0][1].Minus(ctrl[0][0]);
    return du.Cross(dv);
}

Vector SSurface::NormalAt(Point2d puv) const { return NormalAt(puv.x, puv.y); }

void SSurface::ClosestPointTo(Vector p, double *u, double *v, bool mustConverge) {
    (void)mustConverge;
    Vector du = ctrl[1][0].Minus(ctrl[0][0]);
    Vector dv = ctrl[0][1].Minus(ctrl[0][0]);
    Vector dp = p.Minus(ctrl[0][0]);
    double du2 = du.Dot(du), dv2 = dv.Dot(dv);
    *u = (du2 > 1e-18) ? (dp.Dot(du) / du2) : 0.0;
    *v = (dv2 > 1e-18) ? (dp.Dot(dv) / dv2) : 0.0;
}

void SSurface::ClosestPointTo(Vector p, Point2d *puv, bool mustConverge) {
    ClosestPointTo(p, &puv->x, &puv->y, mustConverge);
}

void SSurface::ScaleSelfBy(double s) {
    for (int i = 0; i <= degm; i++) {
        for (int j = 0; j <= degn; j++) ctrl[i][j] = ctrl[i][j].ScaledBy(s);
    }
}

void SSurface::Reverse() {
    for (int i = 0; i <= degm; i++) {
        for (int j = 0; j < (degn + 1) / 2; j++) {
            std::swap(ctrl[i][j], ctrl[i][degn - j]);
            std::swap(weight[i][j], weight[i][degn - j]);
        }
    }
}

void SSurface::Clear() {
    trim.Clear();
    edges.Clear();
    bsp = nullptr;
}

void SSurface::MakeSectionEdgesInto(SShell *shell, SEdgeList *sel, SBezierList *sbl) {
    (void)shell; (void)sel; (void)sbl;
}

void SCurve::Clear() { pts.Clear(); }

bool SShell::IsEmpty() const { return surface.IsEmpty(); }

void SShell::Clear() {
    for (SSurface &s : surface) s.Clear();
    surface.Clear();
    for (SCurve &c : curve) c.Clear();
    curve.Clear();
    booleanFailed = false;
}

void SShell::MakeFromCopyOf(SShell *a) {
    Clear();
    if (!a) return;
    booleanFailed = a->booleanFailed;
    for (SCurve &sc : a->curve) {
        SCurve nc = sc;
        nc.pts = {};
        for (SCurvePt *pt = sc.pts.First(); pt; pt = sc.pts.NextAfter(pt)) nc.pts.Add(pt);
        curve.Add(&nc);
    }
    for (SSurface &ss : a->surface) {
        SSurface ns = ss;
        ns.trim = {};
        ns.edges = {};
        ns.bsp = nullptr;
        for (STrimBy *tb = ss.trim.First(); tb; tb = ss.trim.NextAfter(tb)) ns.trim.Add(tb);
        surface.Add(&ns);
    }
}

void SShell::MakeEdgesInto(SEdgeList *sel) { (void)sel; }

void SShell::MakeSectionEdgesInto(Vector n, double d, SEdgeList *sel, SBezierList *sbl) {
    (void)n; (void)d; (void)sel; (void)sbl;
}

void SShell::TriangulateInto(SMesh *sm) { (void)sm; }

} // namespace SolveSpace
