/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_step.inc — FreeCAD 1.1.3 / OCCT 7.9.2 AP214 STEP Exporter for
 * BrepFreeformSolid and Raw Exact BrepShell Planar Builder / Boolean Helpers.
 * Included directly inside `brep_freeform.c`.
 */

/* ============================================================================
 * 6. FreeCAD 1.1.3 / OCCT 7.9.2 AP214 STEP Exporter for BrepFreeformSolid
 * ============================================================================ */

static bool ff_fmt_step_real(double v, char *buf, size_t sz) {
    if (!isfinite(v)) return false;
    if (v == 0.0) { snprintf(buf, sz, "0."); return true; }
    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp), "%.17g", v);
    if (n <= 0) return false;
    size_t len = (size_t)n;
    if (len >= sizeof(tmp)) len = sizeof(tmp) - 1u;
    size_t e_idx = len;
    bool has_dot = false;
    for (size_t i = 0; i < len; i++) {
        if (tmp[i] == ',') tmp[i] = '.';
        if (tmp[i] == 'e') tmp[i] = 'E';
        if (tmp[i] == 'E' && e_idx == len) e_idx = i;
        if (tmp[i] == '.') has_dot = true;
    }
    size_t out = 0u;
    for (size_t i = 0; i < len && out + 1u < sz; i++) {
        if (!has_dot && i == e_idx && out + 2u < sz) buf[out++] = '.';
        buf[out++] = tmp[i];
    }
    if (!has_dot && e_idx == len && out + 1u < sz) buf[out++] = '.';
    buf[out] = '\0';
    return true;
}

static void ff_step_escape_str(const char *src, char *dst, size_t sz) {
    if (sz == 0u) return;
    if (!src || !*src) { snprintf(dst, sz, "LeanQbe_Freeform"); return; }
    size_t j = 0u;
    for (size_t i = 0u; src[i] != '\0' && j + 2u < sz; i++) {
        unsigned char ch = (unsigned char)src[i];
        if (ch < 32u || ch >= 127u) continue;
        if (ch == '\'') {
            if (j + 3u >= sz) break;
            dst[j++] = '\''; dst[j++] = '\'';
        } else {
            dst[j++] = (char)ch;
        }
    }
    dst[j] = '\0';
    if (j == 0u) snprintf(dst, sz, "LeanQbe_Freeform");
}

static bool ff_step_pt3(FILE *fp, u32 id, const char *lbl, double x, double y, double z) {
    char sx[64], sy[64], sz[64];
    if (!ff_fmt_step_real(x, sx, sizeof(sx)) ||
        !ff_fmt_step_real(y, sy, sizeof(sy)) ||
        !ff_fmt_step_real(z, sz, sizeof(sz))) return false;
    fprintf(fp, "#%u=CARTESIAN_POINT('%s',(%s,%s,%s));\n", id, lbl, sx, sy, sz);
    return true;
}

static bool ff_step_dir3(FILE *fp, u32 id, double x, double y, double z) {
    char sx[64], sy[64], sz[64];
    if (!ff_fmt_step_real(x, sx, sizeof(sx)) ||
        !ff_fmt_step_real(y, sy, sizeof(sy)) ||
        !ff_fmt_step_real(z, sz, sizeof(sz))) return false;
    fprintf(fp, "#%u=DIRECTION('',(%s,%s,%s));\n", id, sx, sy, sz);
    return true;
}

static u64 ff_export_step_impl(const BrepFreeformSolid *sol,
                               const char *path,
                               const char *model_name,
                               bool is_ap242) {
    if (!sol || !path || sol->n_faces == 0u) return BREP_ERR_DEGENERATE;
    /* Pre-validate curves & patches before opening output file (P2-4: never emit #0 or NaN!) */
    for (u32 i = 0; i < sol->n_curves; i++) {
        if (!sol->curves[i].has_exact_curve ||
            sol->curves[i].v0 >= sol->n_verts || sol->curves[i].v1 >= sol->n_verts ||
            sol->curves[i].exact_curve.deg < 1 || sol->curves[i].exact_curve.deg > 3) {
            return BREP_ERR_DEGENERATE;
        }
    }
    for (u32 fi = 0; fi < sol->n_faces; fi++) {
        if (sol->faces[fi].patch_id >= sol->n_patches) return BREP_ERR_DEGENERATE;
    }

    size_t tlen = strlen(path) + 64u;
    char *tmp_path = (char *)malloc(tlen);
    bool use_tmp = (tmp_path != NULL && brep_step_make_temp_path(path, tmp_path, tlen));
    const char *write_path = use_tmp ? tmp_path : path;
    FILE *fp = fopen(write_path, "wb");
    if (!fp) {
        free(tmp_path);
        return BREP_ERR_OOM;
    }
    char safe_path[256], safe_name[128];
    ff_step_escape_str(path, safe_path, sizeof(safe_path));
    ff_step_escape_str((model_name && *model_name) ? model_name : "LeanQbe_Freeform",
                       safe_name, sizeof(safe_name));
    bool ok = true;

    fprintf(fp, "ISO-10303-21;\nHEADER;\n");
    fprintf(fp, "FILE_DESCRIPTION(('LeanQbe Freeform Exact Rational B-Rep %s'),'2;1');\n",
            is_ap242 ? "AP242" : "AP214 Ed3");
    fprintf(fp, "FILE_NAME('%s','2026-12-15T00:00:00',('leanqbe'),(''),'','','');\n", safe_path);
    fprintf(fp, "FILE_SCHEMA(('%s'));\n",
            is_ap242 ? "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }"
                     : "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }");
    fprintf(fp, "ENDSEC;\nDATA;\n");

    fprintf(fp, "#1=APPLICATION_CONTEXT('%s');\n",
            is_ap242 ? "managed model based 3d engineering" : "automotive design");
    fprintf(fp, "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','%s',%d,#1);\n",
            is_ap242 ? "ap242_managed_model_based_3d_engineering_mim_lf" : "automotive_design",
            is_ap242 ? 2013 : 2010);
    fprintf(fp, "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n");
    fprintf(fp, "#4=PRODUCT('%s','%s','',(#3));\n", safe_name, safe_name);
    fprintf(fp, "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n");
    fprintf(fp, "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n");
    fprintf(fp, "#7=PRODUCT_DEFINITION('design','',#5,#6);\n");
    fprintf(fp, "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n");
    fprintf(fp, "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n");
    fprintf(fp, "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n");
    fprintf(fp, "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n");
    fprintf(fp, "#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9,'distance_accuracy_value','confusion accuracy');\n");
    fprintf(fp, "#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))REPRESENTATION_CONTEXT('Context #1','3D Context'));\n");
    fprintf(fp, "#14=CARTESIAN_POINT('',(0.,0.,0.));\n");
    fprintf(fp, "#15=DIRECTION('',(0.,0.,1.));\n");
    fprintf(fp, "#16=DIRECTION('',(1.,0.,0.));\n");
    fprintf(fp, "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n");

    u32 next_id = 20u;
    u32 *face_surf_id = (u32 *)ff_xcalloc(sol->n_faces, sizeof(u32));
    for (u32 fi = 0; fi < sol->n_faces && ok; fi++) {
        const BrepFfPatch *p = &sol->patches[sol->faces[fi].patch_id];
        if (p->kind == BREP_FF_PATCH_PLANAR) {
            double o[3], e1[3], ax[3];
            ff_v3_to_dbl(&sol->nf, &p->origin, o);
            ff_v3_to_dbl(&sol->nf, &p->e1, e1);
            ff_v3_to_dbl(&sol->nf, &p->axis, ax);
            ok &= ff_unit3(ax, ax) && ff_unit3(e1, e1);
            u32 cp = next_id++, da = next_id++, dr = next_id++, a2 = next_id++, sid = next_id++;
            ok &= ff_step_pt3(fp, cp, "", o[0], o[1], o[2]);
            ok &= ff_step_dir3(fp, da, ax[0], ax[1], ax[2]);
            ok &= ff_step_dir3(fp, dr, e1[0], e1[1], e1[2]);
            fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", a2, cp, da, dr);
            fprintf(fp, "#%u=PLANE('f_%u',#%u);\n", sid, fi, a2);
            face_surf_id[fi] = sid;
        } else {
            u32 cp_ids[4][4] = {{0}};
            for (int i = 0; i <= p->deg_u && ok; i++) {
                for (int j = 0; j <= p->deg_v && ok; j++) {
                    double q[3]; ff_v3_to_dbl(&sol->nf, &p->ctrl[i][j], q);
                    cp_ids[i][j] = next_id++;
                    ok &= ff_step_pt3(fp, cp_ids[i][j], "", q[0], q[1], q[2]);
                }
            }
            u32 sid = next_id++;
            if (!p->is_rational) {
                fprintf(fp, "#%u=B_SPLINE_SURFACE_WITH_KNOTS('f_%u',%d,%d,(", sid, fi, p->deg_u, p->deg_v);
                for (int i = 0; i <= p->deg_u; i++) {
                    fprintf(fp, "(");
                    for (int j = 0; j <= p->deg_v; j++)
                        fprintf(fp, "#%u%s", cp_ids[i][j], (j < p->deg_v) ? "," : "");
                    fprintf(fp, ")%s", (i < p->deg_u) ? "," : "");
                }
                fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,.F.,(%d,%d),(%d,%d),(0.,1.),(0.,1.),.UNSPECIFIED.);\n",
                        p->deg_u + 1, p->deg_u + 1, p->deg_v + 1, p->deg_v + 1);
            } else {
                fprintf(fp, "#%u=(BOUNDED_SURFACE()B_SPLINE_SURFACE(%d,%d,(", sid, p->deg_u, p->deg_v);
                for (int i = 0; i <= p->deg_u; i++) {
                    fprintf(fp, "(");
                    for (int j = 0; j <= p->deg_v; j++)
                        fprintf(fp, "#%u%s", cp_ids[i][j], (j < p->deg_v) ? "," : "");
                    fprintf(fp, ")%s", (i < p->deg_u) ? "," : "");
                }
                fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,.F.)B_SPLINE_SURFACE_WITH_KNOTS((%d,%d),(%d,%d),(0.,1.),(0.,1.),.UNSPECIFIED.)"
                            "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE((",
                        p->deg_u + 1, p->deg_u + 1, p->deg_v + 1, p->deg_v + 1);
                for (int i = 0; i <= p->deg_u; i++) {
                    fprintf(fp, "(");
                    for (int j = 0; j <= p->deg_v; j++) {
                        char sw[64];
                        double wd = br_to_double(&p->w[i][j]);
                        ok &= (wd > 0.0) && ff_fmt_step_real(wd, sw, sizeof(sw));
                        fprintf(fp, "%s%s", ok ? sw : "1.", (j < p->deg_v) ? "," : "");
                    }
                    fprintf(fp, ")%s", (i < p->deg_u) ? "," : "");
                }
                fprintf(fp, "))REPRESENTATION_ITEM('f_%u')SURFACE());\n", fi);
            }
            face_surf_id[fi] = sid;
        }
    }

    u32 *gv_cp = (u32 *)ff_xcalloc(sol->n_verts ? sol->n_verts : 1u, sizeof(u32));
    u32 *gv_vp = (u32 *)ff_xcalloc(sol->n_verts ? sol->n_verts : 1u, sizeof(u32));
    for (u32 i = 0; i < sol->n_verts && ok; i++) {
        gv_cp[i] = next_id++; gv_vp[i] = next_id++;
        char lbl[32]; snprintf(lbl, sizeof(lbl), "gv_%u", i);
        ok &= ff_step_pt3(fp, gv_cp[i], lbl, sol->verts[i].x, sol->verts[i].y, sol->verts[i].z);
        fprintf(fp, "#%u=VERTEX_POINT('vp_%u',#%u);\n", gv_vp[i], i, gv_cp[i]);
    }

    u32 *gc_ec = (u32 *)ff_xcalloc(sol->n_curves ? sol->n_curves : 1u, sizeof(u32));
    for (u32 i = 0; i < sol->n_curves && ok; i++) {
        const BrepFfCurve *gc = &sol->curves[i];
        u32 crv_id = 0u;
        if (gc->exact_curve.deg == 1) {
            double dx = sol->verts[gc->v1].x - sol->verts[gc->v0].x;
            double dy = sol->verts[gc->v1].y - sol->verts[gc->v0].y;
            double dz = sol->verts[gc->v1].z - sol->verts[gc->v0].z;
            double len = sqrt(dx * dx + dy * dy + dz * dz);
            if (!isfinite(len) || len <= 1e-15) { ok = false; break; }
            double inv = 1.0 / len;
            u32 dir_id = next_id++, vec_id = next_id++;
            crv_id = next_id++;
            ok &= ff_step_dir3(fp, dir_id, dx * inv, dy * inv, dz * inv);
            char sl[64]; ok &= ff_fmt_step_real(len, sl, sizeof(sl));
            fprintf(fp, "#%u=VECTOR('',#%u,%s);\n", vec_id, dir_id, ok ? sl : "1.");
            fprintf(fp, "#%u=LINE('gc_%u',#%u,#%u);\n", crv_id, i, gv_cp[gc->v0], vec_id);
        } else {
            const BrepFfRatCurve3 *ec = &gc->exact_curve;
            u32 cp_ids[4] = { gv_cp[gc->v0], 0u, 0u, 0u };
            cp_ids[ec->deg] = gv_cp[gc->v1];
            for (int k = 1; k < ec->deg && ok; k++) {
                double p[3]; ff_v3_to_dbl(&sol->nf, &ec->ctrl[k], p);
                cp_ids[k] = next_id++;
                ok &= ff_step_pt3(fp, cp_ids[k], "", p[0], p[1], p[2]);
            }
            crv_id = next_id++;
            if (!ec->is_rational) {
                fprintf(fp, "#%u=B_SPLINE_CURVE_WITH_KNOTS('gc_%u',%d,(", crv_id, i, ec->deg);
                for (int k = 0; k <= ec->deg; k++) fprintf(fp, "#%u%s", cp_ids[k], (k < ec->deg) ? "," : "");
                fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,(%d,%d),(0.,1.),.UNSPECIFIED.);\n", ec->deg + 1, ec->deg + 1);
            } else {
                fprintf(fp, "#%u=(BOUNDED_CURVE()B_SPLINE_CURVE(%d,(", crv_id, ec->deg);
                for (int k = 0; k <= ec->deg; k++) fprintf(fp, "#%u%s", cp_ids[k], (k < ec->deg) ? "," : "");
                fprintf(fp, "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((%d,%d),(0.,1.),.UNSPECIFIED.)"
                            "CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((",
                        ec->deg + 1, ec->deg + 1);
                for (int k = 0; k <= ec->deg; k++) {
                    char sw[64];
                    double wd = br_to_double(&ec->w[k]);
                    ok &= (wd > 0.0) && ff_fmt_step_real(wd, sw, sizeof(sw));
                    fprintf(fp, "%s%s", ok ? sw : "1.", (k < ec->deg) ? "," : "");
                }
                fprintf(fp, "))REPRESENTATION_ITEM('gc_%u'));\n", i);
            }
        }
        gc_ec[i] = next_id++;
        fprintf(fp, "#%u=EDGE_CURVE('ec_%u',#%u,#%u,#%u,.T.);\n",
                gc_ec[i], i, gv_vp[gc->v0], gv_vp[gc->v1], crv_id);
    }

    u32 *af_ids = (u32 *)ff_xcalloc(sol->n_faces, sizeof(u32));
    for (u32 fi = 0; fi < sol->n_faces; fi++) {
        const BrepFfFace *f = &sol->faces[fi];
        u32 *fb_ids = (u32 *)ff_xcalloc(f->n_loops ? f->n_loops : 1u, sizeof(u32));
        for (u32 l = 0; l < f->n_loops; l++) {
            const BrepFfFaceLoop *lp = &f->loops[l];
            u32 *oe_ids = (u32 *)ff_xcalloc(lp->n_curves ? lp->n_curves : 1u, sizeof(u32));
            bool rev_loop = (f->orient < 0);
            for (u32 step = 0; step < lp->n_curves; step++) {
                u32 k = rev_loop ? (lp->n_curves - 1u - step) : step;
                bool edge_rev = lp->reversed[k] ^ rev_loop;
                oe_ids[step] = next_id++;
                fprintf(fp, "#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n",
                        oe_ids[step], gc_ec[lp->curve_ids[k]], edge_rev ? ".F." : ".T.");
            }
            u32 el_id = next_id++, fb_id = next_id++;
            fprintf(fp, "#%u=EDGE_LOOP('',(", el_id);
            for (u32 k = 0; k < lp->n_curves; k++) fprintf(fp, "#%u%s", oe_ids[k], (k + 1u < lp->n_curves) ? "," : "");
            fprintf(fp, "));\n");
            fprintf(fp, "#%u=%s('',#%u,.T.);\n", fb_id, lp->is_hole ? "FACE_BOUND" : "FACE_OUTER_BOUND", el_id);
            fb_ids[l] = fb_id;
            free(oe_ids);
        }
        af_ids[fi] = next_id++;
        fprintf(fp, "#%u=ADVANCED_FACE('af_%u',(", af_ids[fi], fi);
        for (u32 l = 0; l < f->n_loops; l++) fprintf(fp, "#%u%s", fb_ids[l], (l + 1u < f->n_loops) ? "," : "");
        fprintf(fp, "),#%u,%s);\n", face_surf_id[fi], (f->orient >= 0) ? ".T." : ".F.");
        free(fb_ids);
    }

    u32 cs_id = next_id++, msb_id = next_id++, absr_id = next_id++, sdr_id = next_id++;
    fprintf(fp, "#%u=CLOSED_SHELL('sheet_0',(", cs_id);
    for (u32 fi = 0; fi < sol->n_faces; fi++) fprintf(fp, "#%u%s", af_ids[fi], (fi + 1u < sol->n_faces) ? "," : "");
    fprintf(fp, "));\n");
    fprintf(fp, "#%u=MANIFOLD_SOLID_BREP('%s',#%u);\n", msb_id, safe_name, cs_id);
    fprintf(fp, "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('%s',(#17,#%u),#13);\n", absr_id, safe_name, msb_id);
    fprintf(fp, "#%u=SHAPE_DEFINITION_REPRESENTATION(#8,#%u);\n", sdr_id, absr_id);
    fprintf(fp, "ENDSEC;\nEND-ISO-10303-21;\n");
    if (ferror(fp) != 0) ok = false;
    if (fclose(fp) != 0) ok = false;

    free(af_ids); free(gc_ec); free(gv_cp); free(gv_vp); free(face_surf_id);
    if (!ok) {
        remove(write_path);
        free(tmp_path);
        return BREP_ERR_DEGENERATE;
    }
    if (brep_step_v2_verify_x64_available()) {
        BrepStepVerifyReport vrep;
        u64 vrc = brep_verify_step_file_x64(NULL, write_path, BREP_STEPV_FLAG_STRICT, &vrep);
        if (vrc != BREP_OK || !vrep.ok) {
            remove(write_path);
            free(tmp_path);
            return BREP_ERR_CERT_FAIL;
        }
    }
    if (use_tmp && rename(tmp_path, path) != 0) {
        remove(tmp_path);
        free(tmp_path);
        return BREP_ERR_OOM;
    }
    free(tmp_path);
    return BREP_OK;
}

u64 brep_freeform_solid_export_step_ap214(const BrepFreeformSolid *sol,
                                          const char *path,
                                          const char *model_name) {
    return ff_export_step_impl(sol, path, model_name, false);
}

u64 brep_freeform_solid_export_step_ap242(const BrepFreeformSolid *sol,
                                          const char *path,
                                          const char *model_name) {
    return ff_export_step_impl(sol, path, model_name, true);
}

/* ============================================================================
 * 7. Shared Exact BrepShell Raw Builder & Certified Boolean Helpers
 * ============================================================================ */

static void ff_ra_init(BrepRealAlg *r, u32 deg) {
    memset(r, 0, sizeof(*r));
    r->is_nf = true;
    nfe_init(&r->val, deg);
    br_init(&r->lo); br_init(&r->hi);
}

static u32 ff_raw_add_surf(BrepShell *raw, BrepSurf **out_ptr) {
    if (raw->n_surfs == raw->cap_surfs) {
        u32 nc = raw->cap_surfs ? raw->cap_surfs * 2u : 16u;
        raw->surfs = (BrepSurf *)ff_xrealloc(raw->surfs, (size_t)nc * sizeof(BrepSurf));
        raw->cap_surfs = nc;
    }
    u32 id = raw->n_surfs++;
    BrepSurf *s = &raw->surfs[id];
    u32 d = raw->nf.deg;
    memset(s, 0, sizeof(*s));
    s->kind = BREP_SURF_PLANE; s->orient = 1;
    ff_v3_init(&s->origin, d); ff_v3_init(&s->e1, d);
    ff_v3_init(&s->e2, d); ff_v3_init(&s->axis, d);
    nfe_init(&s->r_major, d); nfe_init(&s->r_minor, d);
    nfe_init(&s->z0, d); nfe_init(&s->z1, d);
    for (int i = 0; i < 10; i++) nfe_init(&s->imp_q[i], d);
    if (out_ptr) *out_ptr = s;
    return id;
}

/* Add exact planar polygon face from >= 3 CCW vertices in Q^3 (auto-computes frame & witness!) */
static bool ff_raw_add_planar_poly_q(BrepShell *raw, const BrepBigRat (*pts)[3], u32 n_pts) {
    if (!raw || !pts || n_pts < 3u || raw->nf.deg != 1u) return false;
    BrepVec3Nf v0, v1, v2, e1, e2, nrm;
    ff_v3_init(&v0, 1u); ff_v3_init(&v1, 1u); ff_v3_init(&v2, 1u);
    ff_v3_init(&e1, 1u); ff_v3_init(&e2, 1u); ff_v3_init(&nrm, 1u);

    /* Find first non-collinear triple (pts[0], pts[a], pts[b]) */
    bool found = false;
    ff_v3_set_rat3(&v0, 1u, pts[0]);
    for (u32 a = 1u; a + 1u < n_pts && !found; a++) {
        ff_v3_set_rat3(&v1, 1u, pts[a]);
        ff_v3_sub(&e1, &raw->nf, &v1, &v0);
        for (u32 b = a + 1u; b < n_pts && !found; b++) {
            ff_v3_set_rat3(&v2, 1u, pts[b]);
            ff_v3_sub(&e2, &raw->nf, &v2, &v0);
            ff_v3_cross(&nrm, &raw->nf, &e1, &e2);
            if (!nfe_is_zero(&nrm.x) || !nfe_is_zero(&nrm.y) || !nfe_is_zero(&nrm.z)) {
                found = true;
            }
        }
    }
    if (!found) {
        ff_v3_clear(&v0); ff_v3_clear(&v1); ff_v3_clear(&v2);
        ff_v3_clear(&e1); ff_v3_clear(&e2); ff_v3_clear(&nrm);
        return false;
    }

    /* Compute exact Newell normal to verify CCW orientation of (e1 x e2) */
    double nn[3] = { 0.0, 0.0, 0.0 };
    for (u32 i = 0; i < n_pts; i++) {
        u32 j = (i + 1u) % n_pts;
        double a[3] = { br_to_double(&pts[i][0]), br_to_double(&pts[i][1]), br_to_double(&pts[i][2]) };
        double b[3] = { br_to_double(&pts[j][0]), br_to_double(&pts[j][1]), br_to_double(&pts[j][2]) };
        nn[0] += (a[1] - b[1]) * (a[2] + b[2]);
        nn[1] += (a[2] - b[2]) * (a[0] + b[0]);
        nn[2] += (a[0] - b[0]) * (a[1] + b[1]);
    }
    double n0[3]; ff_v3_to_dbl(&raw->nf, &nrm, n0);
    if (ff_dot3(n0, nn) < 0.0) {
        /* Swap e1 and e2 so e1 x e2 aligns with exact polygon CCW normal! */
        BrepVec3Nf tmp; ff_v3_init(&tmp, 1u);
        ff_v3_copy(&tmp, &e1); ff_v3_copy(&e1, &e2); ff_v3_copy(&e2, &tmp);
        ff_v3_clear(&tmp);
        ff_v3_cross(&nrm, &raw->nf, &e1, &e2);
    }

    /* Canonicalize plane basis (e1, e2, axis) to be strictly orthogonal in Q (and exact unit
     * cardinal axes for +-X, +-Y, +-Z planes so cylinder/sphere intersections stay rational!). */
    if (nfe_is_zero(&nrm.x) && nfe_is_zero(&nrm.y)) {
        i32 sz = nfe_sgn(&raw->nf, &nrm.z);
        ff_v3_set_i64(&e1,  1u, 1, 0, 0);
        ff_v3_set_i64(&e2,  1u, 0, (sz > 0) ? 1 : -1, 0);
        ff_v3_set_i64(&nrm, 1u, 0, 0, (sz > 0) ? 1 : -1);
    } else if (nfe_is_zero(&nrm.y) && nfe_is_zero(&nrm.z)) {
        i32 sx = nfe_sgn(&raw->nf, &nrm.x);
        ff_v3_set_i64(&e1,  1u, 0, 1, 0);
        ff_v3_set_i64(&e2,  1u, 0, 0, (sx > 0) ? 1 : -1);
        ff_v3_set_i64(&nrm, 1u, (sx > 0) ? 1 : -1, 0, 0);
    } else if (nfe_is_zero(&nrm.x) && nfe_is_zero(&nrm.z)) {
        i32 sy = nfe_sgn(&raw->nf, &nrm.y);
        ff_v3_set_i64(&e1,  1u, 0, 0, 1);
        ff_v3_set_i64(&e2,  1u, (sy > 0) ? 1 : -1, 0, 0);
        ff_v3_set_i64(&nrm, 1u, 0, (sy > 0) ? 1 : -1, 0);
    } else {
        /* Exact rational Gram-Schmidt orthogonalization: e2 := (e1.e1)*e2 - (e1.e2)*e1 */
        BrepNfElem d11, d12;
        nfe_init(&d11, 1u); nfe_init(&d12, 1u);
        ff_v3_dot(&d11, &raw->nf, &e1, &e1);
        ff_v3_dot(&d12, &raw->nf, &e1, &e2);
        if (!nfe_is_zero(&d12)) {
            BrepVec3Nf a_v, b_v; ff_v3_init(&a_v, 1u); ff_v3_init(&b_v, 1u);
            ff_v3_scale_rat(&a_v, &raw->nf, &e2, &d11.c[0]);
            ff_v3_scale_rat(&b_v, &raw->nf, &e1, &d12.c[0]);
            ff_v3_sub(&e2, &raw->nf, &a_v, &b_v);
            ff_v3_clear(&a_v); ff_v3_clear(&b_v);
            ff_v3_cross(&nrm, &raw->nf, &e1, &e2);
        }
        nfe_clear(&d11); nfe_clear(&d12);
    }

    /* Solve exact UV coords for each vertex via Gram matrix [e1.e1, e1.e2; e1.e2, e2.e2] */
    BrepNfElem g11, g12, g22, det, p1, p2;
    nfe_init(&g11, 1u); nfe_init(&g12, 1u); nfe_init(&g22, 1u);
    nfe_init(&det, 1u); nfe_init(&p1, 1u); nfe_init(&p2, 1u);
    ff_v3_dot(&g11, &raw->nf, &e1, &e1);
    ff_v3_dot(&g12, &raw->nf, &e1, &e2);
    ff_v3_dot(&g22, &raw->nf, &e2, &e2);
    nfe_mul(&p1, &raw->nf, &g11, &g22);
    nfe_mul(&p2, &raw->nf, &g12, &g12);
    nfe_sub(&det, &raw->nf, &p1, &p2);
    if (nfe_is_zero(&det)) {
        nfe_clear(&g11); nfe_clear(&g12); nfe_clear(&g22);
        nfe_clear(&det); nfe_clear(&p1); nfe_clear(&p2);
        ff_v3_clear(&v0); ff_v3_clear(&v1); ff_v3_clear(&v2);
        ff_v3_clear(&e1); ff_v3_clear(&e2); ff_v3_clear(&nrm);
        return false;
    }

    BrepSurf *s = NULL;
    u32 sid = ff_raw_add_surf(raw, &s);
    s->kind = BREP_SURF_PLANE; s->orient = 1;
    ff_v3_copy(&s->origin, &v0);
    ff_v3_copy(&s->e1, &e1);
    ff_v3_copy(&s->e2, &e2);
    ff_v3_copy(&s->axis, &nrm);

    if (raw->n_faces == raw->cap_faces) {
        u32 nc = raw->cap_faces ? raw->cap_faces * 2u : 16u;
        raw->faces = (BrepFace *)ff_xrealloc(raw->faces, (size_t)nc * sizeof(BrepFace));
        raw->cap_faces = nc;
    }
    BrepFace *f = &raw->faces[raw->n_faces++];
    memset(f, 0, sizeof(*f));
    f->surf_id = sid; f->orient = 1;
    br_init(&f->wit_u); br_init(&f->wit_v);
    ff_v3_init(&f->wit_pt3, 1u);
    f->n_loops = 1u; f->cap_loops = 1u;
    f->loops = (BrepUvLoop *)ff_xcalloc(1u, sizeof(BrepUvLoop));
    BrepUvLoop *lp = &f->loops[0];
    lp->is_hole = false; lp->n_segs = n_pts; lp->cap_segs = n_pts;
    lp->segs = (BrepUvSeg *)ff_xcalloc(n_pts, sizeof(BrepUvSeg));

    BrepBigRat *us = (BrepBigRat *)ff_xcalloc(n_pts, sizeof(BrepBigRat));
    BrepBigRat *vs = (BrepBigRat *)ff_xcalloc(n_pts, sizeof(BrepBigRat));
    BrepVec3Nf dp; ff_v3_init(&dp, 1u);
    BrepNfElem b1, b2, un, vn, t1, t2;
    nfe_init(&b1, 1u); nfe_init(&b2, 1u); nfe_init(&un, 1u); nfe_init(&vn, 1u);
    nfe_init(&t1, 1u); nfe_init(&t2, 1u);
    BrepBigRat umin, umax, vmin, vmax, du, dv;
    br_init(&umin); br_init(&umax); br_init(&vmin); br_init(&vmax); br_init(&du); br_init(&dv);
    for (u32 i = 0; i < n_pts; i++) {
        br_init(&us[i]); br_init(&vs[i]);
        ff_v3_set_rat3(&dp, 1u, pts[i]);
        ff_v3_sub(&dp, &raw->nf, &dp, &v0);
        ff_v3_dot(&b1, &raw->nf, &dp, &e1);
        ff_v3_dot(&b2, &raw->nf, &dp, &e2);
        nfe_mul(&t1, &raw->nf, &g22, &b1); nfe_mul(&t2, &raw->nf, &g12, &b2);
        nfe_sub(&un, &raw->nf, &t1, &t2); nfe_div(&un, &raw->nf, &un, &det);
        nfe_mul(&t1, &raw->nf, &g11, &b2); nfe_mul(&t2, &raw->nf, &g12, &b1);
        nfe_sub(&vn, &raw->nf, &t1, &t2); nfe_div(&vn, &raw->nf, &vn, &det);
        br_copy(&us[i], &un.c[0]); br_copy(&vs[i], &vn.c[0]);
        if (i == 0u || br_cmp(&us[i], &umin) < 0) br_copy(&umin, &us[i]);
        if (i == 0u || br_cmp(&us[i], &umax) > 0) br_copy(&umax, &us[i]);
        if (i == 0u || br_cmp(&vs[i], &vmin) < 0) br_copy(&vmin, &vs[i]);
        if (i == 0u || br_cmp(&vs[i], &vmax) > 0) br_copy(&vmax, &vs[i]);
    }
    /* Remap (s->origin, s->e1, s->e2) to clean power-of-2 integer-aligned [umin, umin+du]
     * enclosing all face vertices inside (0, 1)^2 so rational coordinates stay dyadic & exact! */
    br_sub(&du, &umax, &umin);
    br_sub(&dv, &vmax, &vmin);
    if (du.num.sign > 0 && dv.num.sign > 0) {
        double d_umin = br_to_double(&umin), d_umax = br_to_double(&umax);
        double d_vmin = br_to_double(&vmin), d_vmax = br_to_double(&vmax);
        double span_u = d_umax - d_umin, span_v = d_vmax - d_vmin;
        double pu2 = 1.0, pv2 = 1.0;
        while (pu2 < span_u * 1.125 && pu2 < 1e9) pu2 *= 2.0;
        while (pv2 < span_v * 1.125 && pv2 < 1e9) pv2 *= 2.0;
        if (pu2 >= span_u * 1.05 && pv2 >= span_v * 1.05) {
            i64 iu0 = (i64)floor(0.5 * (d_umin + d_umax - pu2));
            i64 iv0 = (i64)floor(0.5 * (d_vmin + d_vmax - pv2));
            if ((double)iu0 < d_umin && (double)iu0 + pu2 > d_umax &&
                (double)iv0 < d_vmin && (double)iv0 + pv2 > d_vmax) {
                br_set_i64(&umin, iu0, 1); br_set_i64(&du, (i64)pu2, 1);
                br_set_i64(&vmin, iv0, 1); br_set_i64(&dv, (i64)pv2, 1);
            }
        }

        BrepVec3Nf sh1, sh2; ff_v3_init(&sh1, 1u); ff_v3_init(&sh2, 1u);
        ff_v3_scale_rat(&sh1, &raw->nf, &s->e1, &umin);
        ff_v3_scale_rat(&sh2, &raw->nf, &s->e2, &vmin);
        ff_v3_add(&s->origin, &raw->nf, &s->origin, &sh1);
        ff_v3_add(&s->origin, &raw->nf, &s->origin, &sh2);
        ff_v3_scale_rat(&s->e1, &raw->nf, &s->e1, &du);
        ff_v3_scale_rat(&s->e2, &raw->nf, &s->e2, &dv);
        ff_v3_clear(&sh1); ff_v3_clear(&sh2);
        for (u32 i = 0; i < n_pts; i++) {
            br_sub(&us[i], &us[i], &umin); br_div(&us[i], &us[i], &du);
            br_sub(&vs[i], &vs[i], &vmin); br_div(&vs[i], &vs[i], &dv);
        }
    }
    br_clear(&umin); br_clear(&umax); br_clear(&vmin); br_clear(&vmax); br_clear(&du); br_clear(&dv);
    for (u32 i = 0; i < n_pts; i++) {
        u32 j = (i + 1u) % n_pts;
        BrepUvSeg *seg = &lp->segs[i];
        seg->kind = BREP_UV_SEG_LINE;
        ff_ra_init(&seg->u0, 1u); ff_ra_init(&seg->v0, 1u);
        ff_ra_init(&seg->u1, 1u); ff_ra_init(&seg->v1, 1u);
        nfe_set_rat(&seg->u0.val, 1u, &us[i]); br_copy(&seg->u0.lo, &us[i]); br_copy(&seg->u0.hi, &us[i]);
        nfe_set_rat(&seg->v0.val, 1u, &vs[i]); br_copy(&seg->v0.lo, &vs[i]); br_copy(&seg->v0.hi, &vs[i]);
        nfe_set_rat(&seg->u1.val, 1u, &us[j]); br_copy(&seg->u1.lo, &us[j]); br_copy(&seg->u1.hi, &us[j]);
        nfe_set_rat(&seg->v1.val, 1u, &vs[j]); br_copy(&seg->v1.lo, &vs[j]); br_copy(&seg->v1.hi, &vs[j]);
        br_init(&seg->mid_param); ff_ra_init(&seg->mid_val, 1u);
        br_init(&seg->mid_lo); br_init(&seg->mid_hi);
        seg->alg_branch_rank = -1;
        seg->geom_curve_id = UINT32_MAX; seg->src_vert_id = UINT32_MAX; seg->dst_vert_id = UINT32_MAX;
    }
    /* Pick strict interior rational witness (ear centroid handles both convex & non-convex polygons!) */
    bool wit_ok = false;
    double *puv = (double *)ff_xcalloc((size_t)n_pts * 2u, sizeof(double));
    for (u32 i = 0; i < n_pts; i++) { puv[2u * i] = br_to_double(&us[i]); puv[2u * i + 1u] = br_to_double(&vs[i]); }
    BrepBigRat r3; br_init(&r3); br_set_i64(&r3, 3, 1);
    for (u32 i = 0; i < n_pts && !wit_ok; i++) {
        u32 ip = (i + n_pts - 1u) % n_pts, in = (i + 1u) % n_pts;
        double ax = puv[2u*ip], ay = puv[2u*ip+1u], bx = puv[2u*i], by = puv[2u*i+1u], cx = puv[2u*in], cy = puv[2u*in+1u];
        if (ff_cross2d(ax, ay, bx, by, cx, cy) <= 1e-12) continue;
        bool clean = true;
        for (u32 j = 0; j < n_pts; j++) {
            if (j == ip || j == i || j == in) continue;
            if (ff_pt_in_tri2d(puv[2u*j], puv[2u*j+1u], ax, ay, bx, by, cx, cy)) { clean = false; break; }
        }
        if (clean) {
            br_add(&f->wit_u, &us[ip], &us[i]); br_add(&f->wit_u, &f->wit_u, &us[in]); br_div(&f->wit_u, &f->wit_u, &r3);
            br_add(&f->wit_v, &vs[ip], &vs[i]); br_add(&f->wit_v, &f->wit_v, &vs[in]); br_div(&f->wit_v, &f->wit_v, &r3);
            wit_ok = true;
        }
    }
    if (!wit_ok) {
        BrepBigRat rn; br_init(&rn); br_set_i64(&rn, (i64)n_pts, 1);
        br_set_i64(&f->wit_u, 0, 1); br_set_i64(&f->wit_v, 0, 1);
        for (u32 i = 0; i < n_pts; i++) { br_add(&f->wit_u, &f->wit_u, &us[i]); br_add(&f->wit_v, &f->wit_v, &vs[i]); }
        br_div(&f->wit_u, &f->wit_u, &rn); br_div(&f->wit_v, &f->wit_v, &rn);
        br_clear(&rn);
    }
    br_clear(&r3); free(puv);
    for (u32 i = 0; i < n_pts; i++) { br_clear(&us[i]); br_clear(&vs[i]); }
    free(us); free(vs);
    ff_v3_clear(&dp); nfe_clear(&b1); nfe_clear(&b2); nfe_clear(&un); nfe_clear(&vn);
    nfe_clear(&t1); nfe_clear(&t2);
    nfe_clear(&g11); nfe_clear(&g12); nfe_clear(&g22); nfe_clear(&det); nfe_clear(&p1); nfe_clear(&p2);
    ff_v3_clear(&v0); ff_v3_clear(&v1); ff_v3_clear(&v2);
    ff_v3_clear(&e1); ff_v3_clear(&e2); ff_v3_clear(&nrm);
    return true;
}

static u64 ff_raw_finalize_certified(BrepShell *out, BrepShell *raw) {
    memset(out, 0, sizeof(*out));
    u32 d = raw->nf.deg;
    BrepNfElem I[3][3];
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) { nfe_init(&I[r][c], d); nfe_set_i64(&I[r][c], d, (r == c) ? 1 : 0, 1); }
    BrepVec3Nf zt; ff_v3_init(&zt, d);
    u64 rc = brep_shell_transform_field(out, raw, &raw->nf, I, &zt);
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&I[r][c]);
    ff_v3_clear(&zt);
    brep_shell_free(raw);
    if (rc != BREP_OK) { brep_shell_free(out); return rc; }
    for (u32 i = 0; i < out->n_surfs; i++) {
        if (!out->surfs[i].certified) { brep_shell_free(out); return BREP_ERR_CERT_FAIL; }
    }
    return BREP_OK;
}

static u64 ff_shell_clone(BrepShell *out, const BrepShell *in) {
    memset(out, 0, sizeof(*out));
    u32 d = in->nf.deg;
    BrepNfElem I[3][3];
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) { nfe_init(&I[r][c], d); nfe_set_i64(&I[r][c], d, (r == c) ? 1 : 0, 1); }
    BrepVec3Nf zt; ff_v3_init(&zt, d);
    u64 rc = brep_shell_transform_field(out, in, &in->nf, I, &zt);
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&I[r][c]);
    ff_v3_clear(&zt);
    if (rc != BREP_OK) brep_shell_free(out);
    return rc;
}

static u64 ff_certified_bool(BrepCtx *ctx, BrepShell *out,
                             const BrepShell *a, const BrepShell *b,
                             u64 op, u32 *n_cert_passed) {
    memset(out, 0, sizeof(*out));
    BrepBoolWitness w;
    brep_witness_init(&w);
    u64 rc = brep_boolean_exec(ctx, out, &w, a, b, op);
    if (rc == BREP_OK) {
        BrepCertReport crep; memset(&crep, 0, sizeof(crep));
        u64 crc = brep_cert_check(ctx, &crep, &w, out, a, b);
        if (crc != BREP_OK || crep.status != BREP_OK) {
            brep_shell_free(out);
            rc = BREP_ERR_CERT_FAIL;
        } else if (n_cert_passed) {
            (*n_cert_passed)++;
        }
    }
    brep_witness_free(&w);
    return rc;
}

static u64 ff_verify_shell_into_report(BrepCtx *ctx, const BrepShell *sh,
                                       u32 n_cert_passed, BrepFfReport *rep) {
    BrepMinkowskiReport mrep;
    memset(&mrep, 0, sizeof(mrep));
    u64 rc = brep_minkowski_verify_shell(ctx, sh, &mrep);
    if (rep) {
        memset(rep, 0, sizeof(*rep));
        rep->status = rc;
        rep->topo_ok = mrep.topo_watertight_ok;
        rep->mesh_watertight_ok = mrep.mesh_watertight_ok;
        rep->bezier_cert_ok = true;
        rep->n_faces = sh ? sh->n_faces : 0u;
        rep->n_sheets = sh ? sh->n_sheets : 0u;
        rep->euler_chi = (sh && sh->n_sheets > 0u) ? sh->sheets[0].euler_chi : 0;
        rep->n_cert_passed = n_cert_passed;
        rep->volume = mrep.exact_volume;
        snprintf(rep->detail, sizeof(rep->detail), "%.250s", mrep.detail);
    }
    return rc;
}
