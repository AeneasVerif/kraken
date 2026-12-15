/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_hlr_silh.inc — Exact Analytical Silhouette / Occluding-Contour
 * Extraction (n(u,v) . N = 0) for CYLINDER, CONE, SPHERE, TORUS (axial,
 * equatorial, and bisected oblique branches), and HYPERBOLOID (analytical
 * v=0/v=1 crossings + UV-trim bisection), plus quadrant arc pre-merging.
 * Included directly inside `brep_hlr.c`.
 */

/* Clip a vertical constant-u ruling (u = u_sil, v in [0, 1]) against exact face UV trim loops! */
static void hlr_clip_ruling_v(const HlrFaceCache *fc, double u_sil,
                              double *v_ints_out, u32 *n_ints_out, u32 max_ints) {
    *n_ints_out = 0u;
    if (fc->is_unit_sq) {
        if (u_sil >= -1e-9 && u_sil <= 1.0 + 1e-9 && max_ints >= 1u) {
            v_ints_out[0] = 0.0; v_ints_out[1] = 1.0;
            *n_ints_out = 1u;
        }
        return;
    }
    double vs[128];
    u32 nv = 0u;
    vs[nv++] = 0.0;
    vs[nv++] = 1.0;
    for (u32 li = 0; li < fc->n_loops; li++) {
        const HlrUvLoopCache *lc = &fc->loops[li];
        for (u32 si = 0; si < lc->n_segs; si++) {
            const HlrUvSegCache *ec = &lc->segs[si];
            if (u_sil < ec->umin - 1e-9 || u_sil > ec->umax + 1e-9) continue;
            for (u32 k = 0; k + 1u < ec->n_pts; k++) {
                double a0 = ec->uv[2u * k], b0 = ec->uv[2u * k + 1u];
                double a1 = ec->uv[2u * (k + 1u)], b1 = ec->uv[2u * (k + 1u) + 1u];
                if ((a0 <= u_sil + 1e-12 && a1 >= u_sil - 1e-12) ||
                    (a1 <= u_sil + 1e-12 && a0 >= u_sil - 1e-12)) {
                    double du = a1 - a0;
                    double vc = (fabs(du) > 1e-14) ? (b0 + (b1 - b0) * (u_sil - a0) / du) : 0.5 * (b0 + b1);
                    if (ec->has_poly) {
                        for (int it = 0; it < 10; it++) {
                            double g, gu, gv;
                            hlr_poly2_eval_grad(ec, u_sil, vc, &g, &gu, &gv);
                            if (fabs(g) < 1e-14 || fabs(gv) < 1e-14) break;
                            vc -= g / gv;
                        }
                    }
                    if (vc > 0.0 && vc < 1.0 && nv < 128u) vs[nv++] = vc;
                }
            }
        }
    }
    for (u32 i = 0; i < nv; i++)
        for (u32 j = i + 1u; j < nv; j++)
            if (vs[j] < vs[i]) { double tmp = vs[i]; vs[i] = vs[j]; vs[j] = tmp; }
    u32 nu = 0u;
    for (u32 i = 0; i < nv; i++) {
        if (nu == 0u || vs[i] - vs[nu - 1u] > 1e-9) vs[nu++] = vs[i];
    }
    for (u32 i = 0; i + 1u < nu && *n_ints_out < max_ints; i++) {
        double vm = 0.5 * (vs[i] + vs[i + 1u]);
        double u_test = u_sil;
        if (u_test < 1e-8) u_test = 1e-7;
        else if (u_test > 1.0 - 1e-8) u_test = 1.0 - 1e-7;
        if (hlr_uv_point_in_face(fc, u_test, vm, 1e-10) >= 0) {
            u32 idx = (*n_ints_out)++;
            v_ints_out[2u * idx + 0u] = vs[i];
            v_ints_out[2u * idx + 1u] = vs[i + 1u];
        }
    }
}

/* Clip an angular interval [0, 2*pi) by half-space A*cos(t) + B*sin(t) >= -eps */
static void hlr_clip_circle_halfspace(double *iv_a, double *iv_b, u32 *n_iv,
                                      double A, double B) {
    double r = hypot(A, B);
    if (r < 1e-14) return;
    double phi = atan2(B, A);
    double h0 = hlr_wrap_2pi(phi - 0.5 * BREP_HLR_PI);
    double h1 = h0 + BREP_HLR_PI;
    double out_a[16], out_b[16];
    u32 out_n = 0u;
    for (u32 i = 0; i < *n_iv; i++) {
        for (int shift = -1; shift <= 1; shift++) {
            double s0 = h0 + (double)shift * BREP_HLR_TWO_PI;
            double s1 = h1 + (double)shift * BREP_HLR_TWO_PI;
            double lo = fmax(iv_a[i], s0);
            double hi = fmin(iv_b[i], s1);
            if (hi - lo > 1e-13 && out_n < 16u) {
                out_a[out_n] = lo; out_b[out_n] = hi; out_n++;
            }
        }
    }
    *n_iv = out_n;
    for (u32 i = 0; i < out_n; i++) { iv_a[i] = out_a[i]; iv_b[i] = out_b[i]; }
}

/* Clip a 3D great-circle / circle arc P(t) = C + R*(cos(t)*M + sin(t)*K) for t in [ta, tb]
 * against exact face UV trim loops using dense bracketing + 48-step bisection! */
static void hlr_emit_clipped_circle_silh(const HlrSurfCache *s, const HlrFaceCache *fc,
                                         const BrepHlrProj *proj, HlrRawList *out,
                                         u32 sh_idx, u32 fi,
                                         const double c3[3], double r3,
                                         const double m3[3], const double k3[3],
                                         const double ax3[3],
                                         double ta, double tb) {
    if (tb - ta <= 1e-13) return;
    if (fc->is_unit_sq) {
        double tm = 0.5 * (ta + tb);
        double p0[3], pm[3], p1[3];
        for (int c = 0; c < 3; c++) {
            p0[c] = c3[c] + r3 * (cos(ta) * m3[c] + sin(ta) * k3[c]);
            pm[c] = c3[c] + r3 * (cos(tm) * m3[c] + sin(tm) * k3[c]);
            p1[c] = c3[c] + r3 * (cos(tb) * m3[c] + sin(tb) * k3[c]);
        }
        hlr_raw_push_circle_arc(out, proj, c3, r3, ax3, p0, pm, p1,
                                BREP_HLR_EDGE_OUTLINE, sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
        return;
    }

    const int NS = 96;
    double ts[97];
    bool in_f[97];
    for (int i = 0; i <= NS; i++) {
        double t = ta + (tb - ta) * ((double)i / (double)NS);
        ts[i] = t;
        double pt[3], uu = 0.0, vv = 0.0;
        for (int c = 0; c < 3; c++) pt[c] = c3[c] + r3 * (cos(t) * m3[c] + sin(t) * k3[c]);
        in_f[i] = hlr_surf_inv_uv(s, pt, &uu, &vv) && (hlr_uv_point_in_face(fc, uu, vv, 1e-10) >= 0);
    }
    bool active = in_f[0];
    double seg_a = ta;
    for (int i = 0; i < NS; i++) {
        if (in_f[i] != in_f[i + 1]) {
            double lo = ts[i], hi = ts[i + 1];
            bool lo_in = in_f[i];
            for (int it = 0; it < 48; it++) {
                double mid = 0.5 * (lo + hi);
                double pt[3], uu = 0.0, vv = 0.0;
                for (int c = 0; c < 3; c++) pt[c] = c3[c] + r3 * (cos(mid) * m3[c] + sin(mid) * k3[c]);
                bool mid_in = hlr_surf_inv_uv(s, pt, &uu, &vv) && (hlr_uv_point_in_face(fc, uu, vv, 1e-10) >= 0);
                if (mid_in == lo_in) lo = mid; else hi = mid;
            }
            double tcross = 0.5 * (lo + hi);
            if (!active) {
                seg_a = tcross;
                active = true;
            } else {
                if (tcross - seg_a > 1e-12) {
                    double tm = 0.5 * (seg_a + tcross);
                    double p0[3], pm[3], p1[3];
                    for (int c = 0; c < 3; c++) {
                        p0[c] = c3[c] + r3 * (cos(seg_a) * m3[c] + sin(seg_a) * k3[c]);
                        pm[c] = c3[c] + r3 * (cos(tm) * m3[c] + sin(tm) * k3[c]);
                        p1[c] = c3[c] + r3 * (cos(tcross) * m3[c] + sin(tcross) * k3[c]);
                    }
                    hlr_raw_push_circle_arc(out, proj, c3, r3, ax3, p0, pm, p1,
                                            BREP_HLR_EDGE_OUTLINE, sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
                }
                active = false;
            }
        }
    }
    if (active && tb - seg_a > 1e-12) {
        double tm = 0.5 * (seg_a + tb);
        double p0[3], pm[3], p1[3];
        for (int c = 0; c < 3; c++) {
            p0[c] = c3[c] + r3 * (cos(seg_a) * m3[c] + sin(seg_a) * k3[c]);
            pm[c] = c3[c] + r3 * (cos(tm) * m3[c] + sin(tm) * k3[c]);
            p1[c] = c3[c] + r3 * (cos(tb) * m3[c] + sin(tb) * k3[c]);
        }
        hlr_raw_push_circle_arc(out, proj, c3, r3, ax3, p0, pm, p1,
                                BREP_HLR_EDGE_OUTLINE, sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
    }
}

static bool hlr_eval_torus_oblique_pt(const HlrSurfCache *s, const HlrFaceCache *fc,
                                      double ne1, double ne2, double na,
                                      double qbase, double sgn, double phi,
                                      double pt_out[3]) {
    double A = cos(phi) * ne1 + sin(phi) * ne2;
    double psi = atan2(-sgn * A, sgn * na);
    if (psi < 0.0) psi += BREP_HLR_TWO_PI;
    double dpsi = psi - qbase;
    if (dpsi < -BREP_HLR_PI) dpsi += BREP_HLR_TWO_PI;
    if (dpsi >  BREP_HLR_PI) dpsi -= BREP_HLR_TWO_PI;
    if (dpsi < -1e-9 || dpsi > 0.5 * BREP_HLR_PI + 1e-9) return false;
    double u_val = tan(0.5 * phi);
    double v_val = tan(0.5 * fmax(0.0, fmin(0.5 * BREP_HLR_PI, dpsi)));
    if (hlr_uv_point_in_face(fc, u_val, v_val, 1e-9) < 0) return false;
    if (pt_out) hlr_surf_eval(s, u_val, v_val, pt_out);
    return true;
}

static bool hlr_eval_hyp_silh_pt(const HlrSurfCache *s, const HlrFaceCache *fc,
                                 double ne1, double ne2, double na,
                                 double phi, double pt_out[3]) {
    double k = s->r_minor;
    double span = s->z1 - s->z0;
    if (fabs(span) <= 1e-15) return false;
    double cp = cos(phi), sp = sin(phi);
    double num = -s->r_major * (cp * ne1 + sp * ne2);
    double den = k * (-sp * ne1 + cp * ne2) - k * k * na;
    if (fabs(den) <= 1e-12) return false;
    double zv = num / den;
    double v_val = (zv - s->z0) / span;
    if (v_val < -1e-9 || v_val > 1.0 + 1e-9) return false;
    double u_val = tan(0.5 * phi);
    double vc = fmax(0.0, fmin(1.0, v_val));
    if (hlr_uv_point_in_face(fc, u_val, vc, 1e-9) < 0) return false;
    if (pt_out) hlr_surf_eval(s, u_val, vc, pt_out);
    return true;
}

static void hlr_sort_dedup_grid(double *grid, u32 *n_io) {
    u32 n = *n_io;
    for (u32 a = 0; a < n; a++)
        for (u32 b = a + 1u; b < n; b++)
            if (grid[b] < grid[a]) { double t = grid[a]; grid[a] = grid[b]; grid[b] = t; }
    u32 nu = 0u;
    for (u32 a = 0; a < n; a++) {
        if (nu == 0u || grid[a] - grid[nu - 1u] > 1e-12) grid[nu++] = grid[a];
    }
    *n_io = nu;
}

static void hlr_extract_silhouettes(const HlrShellCache *sc, u32 sh_idx,
                                    const BrepHlrProj *proj, HlrRawList *out) {
    if (!proj->include_outlines) return;
    const double *N = proj->view_dir;

    for (u32 fi = 0; fi < sc->n_faces; fi++) {
        const HlrFaceCache *fc = &sc->faces[fi];
        if (fc->surf_id >= sc->n_surfs) continue;
        const HlrSurfCache *s = &sc->surfs[fc->surf_id];
        if (s->kind == BREP_SURF_PLANE) continue;

        double ne1 = hlr_dot3(s->e1_u, N);
        double ne2 = hlr_dot3(s->e2_u, N);
        double na  = hlr_dot3(s->unit_n, N);
        double rho_n = hypot(ne1, ne2);

        if (s->kind == BREP_SURF_CYLINDER) {
            if (rho_n < 1e-12) continue;
            double phis[2] = { atan2(-ne1, ne2), atan2(ne1, -ne2) };
            for (int k = 0; k < 2; k++) {
                double phi = phis[k];
                if (phi < -1e-11) phi += BREP_HLR_TWO_PI;
                if (phi < -1e-11 || phi > 0.5 * BREP_HLR_PI + 1e-11) continue;
                if (phi < 0.0) phi = 0.0;
                if (phi > 0.5 * BREP_HLR_PI) phi = 0.5 * BREP_HLR_PI;
                double u_sil = tan(0.5 * phi);
                double v_ints[64];
                u32 n_ints = 0u;
                hlr_clip_ruling_v(fc, u_sil, v_ints, &n_ints, 32u);
                for (u32 iv = 0; iv < n_ints; iv++) {
                    double p0[3], p1[3];
                    hlr_surf_eval(s, u_sil, v_ints[2u * iv + 0u], p0);
                    hlr_surf_eval(s, u_sil, v_ints[2u * iv + 1u], p1);
                    hlr_raw_push_line(out, proj, p0, p1, BREP_HLR_EDGE_OUTLINE,
                                      sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
                }
            }
        } else if (s->kind == BREP_SURF_CONE) {
            if (rho_n < 1e-12) continue;
            double rhs = (s->r_major * na) / rho_n;
            if (fabs(rhs) >= 1.0 - 1e-12) continue;
            double phi_n = atan2(ne2, ne1);
            double delta = acos(rhs);
            double phis[2] = { phi_n + delta, phi_n - delta };
            for (int k = 0; k < 2; k++) {
                double phi = hlr_wrap_2pi(phis[k]);
                if (phi > BREP_HLR_TWO_PI - 1e-11) phi = 0.0;
                if (phi < -1e-11 || phi > 0.5 * BREP_HLR_PI + 1e-11) continue;
                if (phi < 0.0) phi = 0.0;
                if (phi > 0.5 * BREP_HLR_PI) phi = 0.5 * BREP_HLR_PI;
                double u_sil = tan(0.5 * phi);
                double v_ints[64];
                u32 n_ints = 0u;
                hlr_clip_ruling_v(fc, u_sil, v_ints, &n_ints, 32u);
                for (u32 iv = 0; iv < n_ints; iv++) {
                    double p0[3], p1[3];
                    hlr_surf_eval(s, u_sil, v_ints[2u * iv + 0u], p0);
                    hlr_surf_eval(s, u_sil, v_ints[2u * iv + 1u], p1);
                    hlr_raw_push_line(out, proj, p0, p1, BREP_HLR_EDGE_OUTLINE,
                                      sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
                }
            }
        } else if (s->kind == BREP_SURF_SPHERE) {
            double iv_a[16] = { 0.0 }, iv_b[16] = { BREP_HLR_TWO_PI };
            u32 n_iv = 1u;
            double h_sgn = (s->hemi == 0) ? -1.0 : 1.0;
            hlr_clip_circle_halfspace(iv_a, iv_b, &n_iv,
                                      hlr_dot3(proj->axis_u, s->e1_u),
                                      hlr_dot3(proj->axis_v, s->e1_u));
            hlr_clip_circle_halfspace(iv_a, iv_b, &n_iv,
                                      hlr_dot3(proj->axis_u, s->e2_u),
                                      hlr_dot3(proj->axis_v, s->e2_u));
            hlr_clip_circle_halfspace(iv_a, iv_b, &n_iv,
                                      h_sgn * hlr_dot3(proj->axis_u, s->unit_n),
                                      h_sgn * hlr_dot3(proj->axis_v, s->unit_n));
            for (u32 iv = 0; iv < n_iv; iv++) {
                hlr_emit_clipped_circle_silh(s, fc, proj, out, sh_idx, fi,
                                             s->origin, s->r_major,
                                             proj->axis_u, proj->axis_v, proj->view_dir,
                                             iv_a[iv], iv_b[iv]);
            }
        } else if (s->kind == BREP_SURF_TORUS) {
            int qv = s->minor_quad & 3;
            if (rho_n < 1e-11) {
                /* Axial view (N || a): emit outer equator on qv in {0,3} & inner equator on qv in {1,2}
                 * so partial toroidal fillets (e.g. rounded cylinder rims) never drop equators! */
                if (qv == 0 || qv == 3) {
                    double rad = s->r_major + s->r_minor;
                    if (rad > 1e-12) {
                        hlr_emit_clipped_circle_silh(s, fc, proj, out, sh_idx, fi,
                                                     s->origin, rad,
                                                     s->e1_u, s->e2_u, s->unit_n,
                                                     0.0, 0.5 * BREP_HLR_PI);
                    }
                }
                if (qv == 1 || qv == 2) {
                    double rad = s->r_major - s->r_minor;
                    if (rad > 1e-12) {
                        hlr_emit_clipped_circle_silh(s, fc, proj, out, sh_idx, fi,
                                                     s->origin, rad,
                                                     s->e1_u, s->e2_u, s->unit_n,
                                                     0.0, 0.5 * BREP_HLR_PI);
                    }
                }
            } else if (fabs(na) < 1e-11) {
                /* Equatorial view (N _|_ a): top crown on qv in {0,1}, bottom crown on qv in {2,3},
                 * plus meridian circles A(phi)=0! */
                double zoff = (qv == 0 || qv == 1) ? s->r_minor : -s->r_minor;
                double cc_crown[3];
                for (int c = 0; c < 3; c++) cc_crown[c] = s->origin[c] + zoff * s->unit_n[c];
                hlr_emit_clipped_circle_silh(s, fc, proj, out, sh_idx, fi,
                                             cc_crown, s->r_major,
                                             s->e1_u, s->e2_u, s->unit_n,
                                             0.0, 0.5 * BREP_HLR_PI);
                double phis[2] = { atan2(-ne1, ne2), atan2(ne1, -ne2) };
                for (int k = 0; k < 2; k++) {
                    double phi = hlr_wrap_2pi(phis[k]);
                    if (phi > BREP_HLR_TWO_PI - 1e-11) phi = 0.0;
                    if (phi < -1e-11 || phi > 0.5 * BREP_HLR_PI + 1e-11) continue;
                    double cp = cos(phi), sp = sin(phi);
                    double rhat[3], cc[3], m_ax[3];
                    for (int c = 0; c < 3; c++) {
                        rhat[c] = cp * s->e1_u[c] + sp * s->e2_u[c];
                        cc[c] = s->origin[c] + s->r_major * rhat[c];
                        m_ax[c] = -sp * s->e1_u[c] + cp * s->e2_u[c];
                    }
                    double qbase = 0.5 * BREP_HLR_PI * (double)qv;
                    hlr_emit_clipped_circle_silh(s, fc, proj, out, sh_idx, fi,
                                                 cc, s->r_minor,
                                                 rhat, s->unit_n, m_ax,
                                                 qbase, qbase + 0.5 * BREP_HLR_PI);
                }
            } else {
                /* General oblique view: exact explicit psi(phi) + exact A(phi)=0 + 48-step UV trim bisection! */
                u32 nsub = (proj->curve_subdivs >= 16u) ? proj->curve_subdivs : 48u;
                if (nsub > 250u) nsub = 250u;
                double qbase = 0.5 * BREP_HLR_PI * (double)qv;
                double phis_grid[264];
                u32 n_grid = 0u;
                for (u32 step = 0; step <= nsub; step++) {
                    phis_grid[n_grid++] = 0.5 * BREP_HLR_PI * ((double)step / (double)nsub);
                }
                double p_zero[2] = { hlr_wrap_2pi(atan2(-ne1, ne2)), hlr_wrap_2pi(atan2(ne1, -ne2)) };
                for (int kz = 0; kz < 2; kz++) {
                    if (p_zero[kz] > 1e-12 && p_zero[kz] < 0.5 * BREP_HLR_PI - 1e-12 && n_grid < 262u) {
                        phis_grid[n_grid++] = p_zero[kz];
                    }
                }
                hlr_sort_dedup_grid(phis_grid, &n_grid);
                for (int br = 0; br < 2; br++) {
                    double sgn = (br == 0) ? 1.0 : -1.0;
                    double *pts = (double *)hlr_xcalloc(((size_t)n_grid + 8u) * 3u, sizeof(double));
                    u32 np = 0u;
                    bool prev_ok = false;
                    double prev_phi = phis_grid[0];
                    for (u32 step = 0; step < n_grid; step++) {
                        double phi = phis_grid[step];
                        double pt[3];
                        bool cur_ok = hlr_eval_torus_oblique_pt(s, fc, ne1, ne2, na, qbase, sgn, phi, pt);
                        if (step > 0u && cur_ok != prev_ok) {
                            /* 48-step bisection to exact trim / quadrant boundary! */
                            double lo = prev_phi, hi = phi;
                            for (int it = 0; it < 48; it++) {
                                double mid = 0.5 * (lo + hi);
                                if (hlr_eval_torus_oblique_pt(s, fc, ne1, ne2, na, qbase, sgn, mid, NULL) == prev_ok)
                                    lo = mid;
                                else hi = mid;
                            }
                            double b_pt[3];
                            double b_phi = cur_ok ? hi : lo;
                            if (hlr_eval_torus_oblique_pt(s, fc, ne1, ne2, na, qbase, sgn, b_phi, b_pt)) {
                                memcpy(&pts[3u * np], b_pt, 3u * sizeof(double));
                                np++;
                            }
                            if (prev_ok && !cur_ok) {
                                if (np >= 2u) {
                                    hlr_raw_push_polyline(out, proj, pts, np, BREP_HLR_EDGE_OUTLINE,
                                                          sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
                                }
                                np = 0u;
                            }
                        }
                        if (cur_ok) {
                            memcpy(&pts[3u * np], pt, 3u * sizeof(double));
                            np++;
                        }
                        prev_ok = cur_ok;
                        prev_phi = phi;
                    }
                    if (prev_ok && np >= 2u) {
                        hlr_raw_push_polyline(out, proj, pts, np, BREP_HLR_EDGE_OUTLINE,
                                              sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
                    }
                    free(pts);
                }
            }
        } else if (s->kind == BREP_SURF_HYPERBOLOID) {
            /* Hyperboloid silhouette: clamped nsub (P0-2 fix!) + exact v=0/v=1 analytical
             * crossings + 48-step UV trim bisection (P1-4 fix!) */
            double span = s->z1 - s->z0;
            if (fabs(span) <= 1e-15) continue;
            u32 nsub = (proj->curve_subdivs >= 16u) ? proj->curve_subdivs : 48u;
            if (nsub > 250u) nsub = 250u;
            double phis_grid[264];
            u32 n_grid = 0u;
            for (u32 step = 0; step <= nsub; step++) {
                phis_grid[n_grid++] = 0.5 * BREP_HLR_PI * ((double)step / (double)nsub);
            }
            /* Insert exact analytical v=0 (z=z0) & v=1 (z=z1) boundary angles */
            double z_ends[2] = { s->z0, s->z1 };
            double k = s->r_minor;
            for (int ze = 0; ze < 2; ze++) {
                double zt = z_ends[ze];
                double cc = s->r_major * ne1 + k * zt * ne2;
                double cs = s->r_major * ne2 - k * zt * ne1;
                double rc = hypot(cc, cs);
                if (rc > 1e-12) {
                    double rhs = (k * k * zt * na) / rc;
                    if (fabs(rhs) <= 1.0) {
                        double base = atan2(cs, cc);
                        double del = acos(fmax(-1.0, fmin(1.0, rhs)));
                        double cands[2] = { hlr_wrap_2pi(base + del), hlr_wrap_2pi(base - del) };
                        for (int kc = 0; kc < 2; kc++) {
                            if (cands[kc] > 1e-12 && cands[kc] < 0.5 * BREP_HLR_PI - 1e-12 && n_grid < 262u) {
                                phis_grid[n_grid++] = cands[kc];
                            }
                        }
                    }
                }
            }
            hlr_sort_dedup_grid(phis_grid, &n_grid);
            double *pts = (double *)hlr_xcalloc(((size_t)n_grid + 8u) * 3u, sizeof(double));
            u32 np = 0u;
            bool prev_ok = false;
            double prev_phi = phis_grid[0];
            for (u32 step = 0; step < n_grid; step++) {
                double phi = phis_grid[step];
                double pt[3];
                bool cur_ok = hlr_eval_hyp_silh_pt(s, fc, ne1, ne2, na, phi, pt);
                if (step > 0u && cur_ok != prev_ok) {
                    double lo = prev_phi, hi = phi;
                    for (int it = 0; it < 48; it++) {
                        double mid = 0.5 * (lo + hi);
                        if (hlr_eval_hyp_silh_pt(s, fc, ne1, ne2, na, mid, NULL) == prev_ok) lo = mid;
                        else hi = mid;
                    }
                    double b_pt[3];
                    double b_phi = cur_ok ? hi : lo;
                    if (hlr_eval_hyp_silh_pt(s, fc, ne1, ne2, na, b_phi, b_pt)) {
                        memcpy(&pts[3u * np], b_pt, 3u * sizeof(double));
                        np++;
                    }
                    if (prev_ok && !cur_ok) {
                        if (np >= 2u) {
                            hlr_raw_push_polyline(out, proj, pts, np, BREP_HLR_EDGE_OUTLINE,
                                                  sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
                        }
                        np = 0u;
                    }
                }
                if (cur_ok) {
                    memcpy(&pts[3u * np], pt, 3u * sizeof(double));
                    np++;
                }
                prev_ok = cur_ok;
                prev_phi = phi;
            }
            if (prev_ok && np >= 2u) {
                hlr_raw_push_polyline(out, proj, pts, np, BREP_HLR_EDGE_OUTLINE,
                                      sh_idx, fi, UINT32_MAX, UINT32_MAX, false, true);
            }
            free(pts);
        }
    }
}

/* Pre-merge contiguous ARC/ELLIPSE segments lying on the exact same 3D circle
 * (eliminating artificial quadrant/octant seam splits on T60-T62!). */
static void hlr_premerge_same_circle_arcs(HlrRawList *l) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (u32 i = 0; i < l->n; i++) {
            HlrRawCurve *a = &l->items[i];
            if (a->kind != BREP_HLR_ARC && a->kind != BREP_HLR_ELLIPSE) continue;
            if (fabs(a->a1 - a->a0) >= BREP_HLR_TWO_PI - 1e-9) continue;
            for (u32 j = i + 1u; j < l->n; j++) {
                HlrRawCurve *b = &l->items[j];
                if (b->kind != a->kind || b->edge_class != a->edge_class || b->shell_idx != a->shell_idx) continue;
                double rtol = 1e-8 * fmax(1.0, a->r3);
                if (fabs(a->r3 - b->r3) > rtol) continue;
                if (hlr_dist3(a->c3, b->c3) > rtol) continue;
                if (fabs(hlr_dot3(a->c_axis, b->c_axis)) < 1.0 - 1e-9) continue;
                if (hlr_dot3(a->m3, b->m3) < 1.0 - 1e-9 || hlr_dot3(a->n3, b->n3) < 1.0 - 1e-9) continue;
                double a_lo = fmin(a->a0, a->a1), a_hi = fmax(a->a0, a->a1);
                double b_lo = fmin(b->a0, b->a1), b_hi = fmax(b->a0, b->a1);
                double a_span = a_hi - a_lo, b_span = b_hi - b_lo;
                if (a_span + b_span > BREP_HLR_TWO_PI + 1e-7) continue;

                double eps_a = 1e-8;
                bool merged = false;
                double new_lo = a_lo, new_hi = a_hi;
                if (fabs(hlr_wrap_2pi(b_lo - a_hi)) < eps_a || fabs(hlr_wrap_2pi(a_hi - b_lo)) < eps_a) {
                    new_lo = a_lo; new_hi = a_hi + b_span; merged = true;
                } else if (fabs(hlr_wrap_2pi(a_lo - b_hi)) < eps_a || fabs(hlr_wrap_2pi(b_hi - a_lo)) < eps_a) {
                    new_lo = b_lo; new_hi = b_hi + a_span; merged = true;
                }
                if (merged) {
                    if (new_hi - new_lo > BREP_HLR_TWO_PI) new_hi = new_lo + BREP_HLR_TWO_PI;
                    a->a0 = new_lo;
                    a->a1 = new_hi;
                    hlr_raw_eval(a, 0.0, a->p0_2d, a->p0_3d);
                    hlr_raw_eval(a, 1.0, a->p1_2d, a->p1_3d);
                    for (u32 k = 0; k < b->n_own_faces; k++) hlr_raw_add_own_face(a, b->own_faces[k]);
                    hlr_raw_compute_bbox(a);
                    hlr_raw_curve_free(b);
                    l->items[j] = l->items[l->n - 1u];
                    l->n--;
                    changed = true;
                    break;
                }
            }
        }
    }
}
