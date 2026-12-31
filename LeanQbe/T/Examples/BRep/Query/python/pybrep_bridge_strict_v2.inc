/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Track E Strict Verified-Only Bindings for Stage P2/P3 & Tracks A-D
 * (`pybrep_bridge_strict_v2.inc`):
 * Exposes live kernel-verified x86-64 entrypoints in `libpybrep_strict.so` for:
 *   - `NativeBRepVKernelAnalyticXform` (`vkax`: rigid/mirror analytic shell + CSG xform)
 *   - `NativeBRepVKernelCurvedBool` (`vkcb`: verified Requicha curved Boolean selection)
 *   - `NativeBRepVKernelCurvedEval` (`vkce`: 128-bit UV winding & 5-surface check)
 *   - `NativeBRepVKernelFillet` v2 (`chamfer_cyl_countersink`, `blend_plane_cyl_torus`,
 *       `chamfer_dihedral_plane`, `blend_dihedral_cyl`, `blend_corner_sphere_general`)
 *   - `NativeBRepVKernelHlr` v2 (`curved_silhouette`, `ray_quadric_occlude`)
 *   - `NativeBRepStepImport` (`index_entities`, `extract_scene`)
 *   - `NativeBRepNurbsSsi` (`revolve_curve_patch`, `analytic_hull_prune`)
 *   - `NativeBRepFreeformProd` (`extrude_bezier2d`, `eval_bezier_surf_box`)
 *   - Multi-shell `s_poly_classify_multishell` helper for `pybs_point_in_solid_rat`!
 */
#ifndef PYBREP_BRIDGE_STRICT_V2_INC
#define PYBREP_BRIDGE_STRICT_V2_INC

/* Multi-shell point classification: splits a multi-shell `PybsPolyShell` by its
 * cellular shell tags (`surfs[faces[fi].surf_id].tag0`) and classifies against each
 * individual connected shell via live `s_poly_to_bsp` + `bsp3d_point_in_tree`! */
static int32_t s_poly_classify_multishell(const PybsPolyShell *norm,
                                          int64_t px, int64_t py, int64_t pz) {
    if (!norm || norm->hdr.n_shells <= 1ULL) return -1;
    uint64_t nsh = norm->hdr.n_shells;
    int32_t overall = 0;
    for (uint64_t sh_id = 0ULL; sh_id < nsh; sh_id++) {
        uint64_t nf = 0ULL, nl = 0ULL, nh = 0ULL;
        for (uint64_t f = 0ULL; f < norm->hdr.n_faces; f++) {
            if (norm->surfs[norm->faces[f].surf_id].tag0 != sh_id) continue;
            nf++;
            nl += norm->faces[f].n_loops;
            for (uint64_t lk = 0ULL; lk < norm->faces[f].n_loops; lk++)
                nh += norm->loops[norm->faces[f].first_loop + lk].n_hes;
        }
        if (nf == 0ULL || nh == 0ULL) continue;
        PybsPolyShell sub = {0};
        if (!s_poly_alloc(&sub, norm->hdr.n_verts, norm->hdr.n_surfs, nf, nl, nh))
            return -1;
        int64_t *vmap = (int64_t *)malloc((size_t)norm->hdr.n_verts * sizeof(int64_t));
        int64_t *smap = (int64_t *)malloc((size_t)norm->hdr.n_surfs * sizeof(int64_t));
        int64_t *hmap = (int64_t *)malloc((size_t)norm->hdr.n_hes * sizeof(int64_t));
        if (!vmap || !smap || !hmap) {
            free(vmap); free(smap); free(hmap); s_poly_free_arrays(&sub); return -1;
        }
        for (uint64_t i = 0; i < norm->hdr.n_verts; i++) vmap[i] = -1LL;
        for (uint64_t i = 0; i < norm->hdr.n_surfs; i++) smap[i] = -1LL;
        for (uint64_t i = 0; i < norm->hdr.n_hes; i++)   hmap[i] = -1LL;

        uint64_t nv_o = 0ULL, ns_o = 0ULL, nf_o = 0ULL, nl_o = 0ULL, nh_o = 0ULL;
        for (uint64_t f = 0ULL; f < norm->hdr.n_faces; f++) {
            if (norm->surfs[norm->faces[f].surf_id].tag0 != sh_id) continue;
            uint64_t os = norm->faces[f].surf_id;
            if (smap[os] < 0LL) {
                smap[os] = (int64_t)ns_o;
                sub.surfs[ns_o] = norm->surfs[os];
                sub.surfs[ns_o].tag0 = 0ULL;
                ns_o++;
            }
            uint64_t flp = nl_o;
            for (uint64_t lk = 0ULL; lk < norm->faces[f].n_loops; lk++) {
                const VkPolyLoop *olp = &norm->loops[norm->faces[f].first_loop + lk];
                uint64_t fhe = nh_o, cur = olp->first_he;
                for (uint64_t hk = 0ULL; hk < olp->n_hes; hk++, cur = norm->hes[cur].next) {
                    uint64_t ov0 = norm->hes[cur].v0, ov1 = norm->hes[cur].v1;
                    if (vmap[ov0] < 0LL) { vmap[ov0] = (int64_t)nv_o; sub.verts[nv_o++] = norm->verts[ov0]; }
                    if (vmap[ov1] < 0LL) { vmap[ov1] = (int64_t)nv_o; sub.verts[nv_o++] = norm->verts[ov1]; }
                    hmap[cur] = (int64_t)nh_o;
                    sub.hes[nh_o] = norm->hes[cur];
                    sub.hes[nh_o].v0 = (uint64_t)vmap[ov0];
                    sub.hes[nh_o].v1 = (uint64_t)vmap[ov1];
                    sub.hes[nh_o].loop_id = nl_o;
                    nh_o++;
                }
                for (uint64_t hk = 0ULL; hk < olp->n_hes; hk++) {
                    sub.hes[fhe + hk].next = fhe + ((hk + 1ULL < olp->n_hes) ? (hk + 1ULL) : 0ULL);
                    sub.hes[fhe + hk].prev = fhe + ((hk == 0ULL) ? (olp->n_hes - 1ULL) : (hk - 1ULL));
                }
                sub.loops[nl_o++] = (VkPolyLoop){ nf_o, fhe, olp->n_hes, olp->is_hole };
            }
            sub.faces[nf_o++] = (VkPolyFace){ (uint64_t)smap[os], flp, norm->faces[f].n_loops, norm->faces[f].topo_tag };
        }
        int twin_ok = 1;
        for (uint64_t oh = 0ULL; oh < norm->hdr.n_hes; oh++) {
            if (hmap[oh] < 0LL) continue;
            uint64_t otw = norm->hes[oh].twin;
            if (otw >= norm->hdr.n_hes || hmap[otw] < 0LL) { twin_ok = 0; break; }
            sub.hes[hmap[oh]].twin = (uint64_t)hmap[otw];
        }
        free(vmap); free(smap); free(hmap);

        sub.hdr = (VkPolyShellHdr){ nv_o, ns_o, nf_o, nl_o, nh_o, 1ULL, norm->hdr.scale_den, 0ULL };
        BrepBsp3DNode *nodes = NULL; uint64_t n_nodes = 0ULL;
        int ok = twin_ok && s_poly_check_wf(&sub) && s_poly_to_bsp(&sub, &nodes, &n_nodes);
        s_poly_free_arrays(&sub);
        if (!ok) { free(nodes); return -1; }
        s_bump(PYBS_FAM_BSP3D);
        uint64_t cls = leanqbe_brep_bsp3d_point_in_tree(nodes, n_nodes, px, py, pz);
        free(nodes);
        if (cls == BREP_BSP3D_IN) overall = 1;
        else if (cls == BREP_BSP3D_ON_BNDRY && overall != 1) overall = 2;
    }
    return overall;
}

/* 1. Verified Analytic Rigid/Mirror Transform via `NativeBRepVKernelAnalyticXform` (`vkax`). */
PYBS_API void *pybs_vkax_transform_analytic(const void *ptr, const int64_t mat9[9],
                                            uint64_t s, int64_t tx, int64_t ty, int64_t tz,
                                            int64_t det_sign, char *err_buf, size_t err_sz) {
    s_set_err(err_buf, err_sz, "");
    if (!ptr || !mat9 || s == 0ULL) {
        s_set_err(err_buf, err_sz, "invalid arguments to pybs_vkax_transform_analytic");
        return NULL;
    }
    const PybsShell *in_sh = (const PybsShell *)ptr;
    if (in_sh->kind != PYBS_KIND_ANALYTIC) {
        s_set_err(err_buf, err_sz, "pybs_vkax_transform_analytic requires an analytic solid");
        return NULL;
    }
    BrepVkaxMat3 mat;
    memset(&mat, 0, sizeof(mat));
    for (int i = 0; i < 9; i++) mat.m[i] = mat9[i];
    mat.s = s; mat.tx = tx; mat.ty = ty; mat.tz = tz; mat.det_sign = det_sign;

    int64_t checked_det = 0LL;
    s_bump(PYBS_FAM_VKERNEL_ANALYTIC_XFORM);
    if (leanqbe_brep_vkax_check_rigid_mat(&mat, &checked_det) != BREP_VKAB_OK) {
        s_set_err(err_buf, err_sz, "vkax_check_rigid_mat rejected transform matrix");
        return NULL;
    }
    mat.det_sign = checked_det;

    const PybsAnalyticShell *a = &in_sh->u.analytic;
    PybsShell *out_sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!out_sh) return NULL;
    out_sh->kind = PYBS_KIND_ANALYTIC;
    PybsAnalyticShell *o = &out_sh->u.analytic;
    *o = *a;

    BrepVkabShellHdr in_hdr, out_hdr;
    BrepVkabShellBufs in_bufs;
    s_a_make_hdr_bufs(a, &in_hdr, &in_bufs);
    memset(&out_hdr, 0, sizeof(out_hdr));

    BrepVkaxShellMutBufs mut_bufs;
    memset(&mut_bufs, 0, sizeof(mut_bufs));
    mut_bufs.verts = o->verts;   mut_bufs.verts_cap = PYBS_A_MAX_VERTS;
    mut_bufs.surfs = o->surfs;   mut_bufs.surfs_cap = PYBS_A_MAX_SURFS;
    mut_bufs.edges = o->edges;   mut_bufs.edges_cap = PYBS_A_MAX_EDGES;
    mut_bufs.hes = o->hes;       mut_bufs.hes_cap = PYBS_A_MAX_HES;
    mut_bufs.loops = o->loops;   mut_bufs.loops_cap = PYBS_A_MAX_LOOPS;
    mut_bufs.faces = o->faces;   mut_bufs.faces_cap = PYBS_A_MAX_FACES;
    mut_bufs.shells = o->shells; mut_bufs.shells_cap = PYBS_A_MAX_SHELLS;
    mut_bufs.solids = o->solids; mut_bufs.solids_cap = PYBS_A_MAX_SOLIDS;

    s_bump(PYBS_FAM_VKERNEL_ANALYTIC_XFORM);
    if (leanqbe_brep_vkax_xform_shell(&mat, &in_hdr, &in_bufs, &mut_bufs, &out_hdr) != BREP_VKAB_OK) {
        s_set_err(err_buf, err_sz, "vkax_xform_shell failed");
        free(out_sh);
        return NULL;
    }
    if (a->csg_n_surfs > 0ULL && a->csg_n_nodes > 0ULL) {
        BrepVkabSolidDesc in_csg = { a->csg_surfs, a->csg_n_surfs, a->csg_nodes, a->csg_n_nodes };
        BrepVkabSolidDesc out_csg_desc;
        memset(&out_csg_desc, 0, sizeof(out_csg_desc));
        BrepVkaxCsgOut csg_out = { o->csg_surfs, 16ULL, o->csg_nodes, 32ULL, &out_csg_desc, 0ULL };
        s_bump(PYBS_FAM_VKERNEL_ANALYTIC_XFORM);
        if (leanqbe_brep_vkax_xform_csg(&mat, &in_csg, &csg_out) != BREP_VKAB_OK) {
            s_set_err(err_buf, err_sz, "vkax_xform_csg failed (refusing stale untransformed CSG)");
            free(out_sh);
            return NULL;
        }
        o->csg_n_surfs = out_csg_desc.n_surfs;
        o->csg_n_nodes = out_csg_desc.n_nodes;
    }
    /* Recompute transformed bounding box from vertices. */
    for (uint32_t i = 0u; i < o->n_verts; i++) {
        double x = (double)o->verts[i].pt.x_s * 1e-6;
        double y = (double)o->verts[i].pt.y_s * 1e-6;
        double z = (double)o->verts[i].pt.z_s * 1e-6;
        if (i == 0u) {
            o->bbox[0] = o->bbox[3] = x; o->bbox[1] = o->bbox[4] = y; o->bbox[2] = o->bbox[5] = z;
        } else {
            if (x < o->bbox[0]) o->bbox[0] = x;
            if (y < o->bbox[1]) o->bbox[1] = y;
            if (z < o->bbox[2]) o->bbox[2] = z;
            if (x > o->bbox[3]) o->bbox[3] = x;
            if (y > o->bbox[4]) o->bbox[4] = y;
            if (z > o->bbox[5]) o->bbox[5] = z;
        }
    }
    if (!s_verify_analytic_shell(o)) {
        s_set_err(err_buf, err_sz, "transformed analytic shell failed watertight check");
        free(out_sh);
        return NULL;
    }
    return out_sh;
}

/* 2. Verified Track B V2 Countersink Chamfer Certifier (`chamfer_cyl_countersink`). */
PYBS_API int32_t pybs_vkfillet_v2_countersink(int64_t r_cyl, int64_t cyl_out,
                                              int64_t z_plane, int64_t plane_sgn,
                                              int64_t d_ax, int64_t d_rad,
                                              int64_t out_r_plane_cyl[2],
                                              int64_t out_apex_num_den[4]) {
    BrepVkFilletFrame fr = { 1ULL, 1,0,0, 0,1,0, 0,0,1 };
    BrepVkFilletCountersinkIn cin;
    memset(&cin, 0, sizeof(cin));
    cin.r_cyl = r_cyl; cin.cyl_out = cyl_out;
    cin.cpz = z_plane; cin.wpz = plane_sgn;
    cin.d_ax = d_ax; cin.d_rad = d_rad;
    BrepVkFilletCountersinkOut cout;
    memset(&cout, 0, sizeof(cout));
    s_bump(PYBS_FAM_VKERNEL_FILLET);
    if (leanqbe_brep_vkfillet_chamfer_cyl_countersink(&fr, &cin, &cout) != BREP_VKFILLET_OK
        || cout.cert_ok != 1ULL) return 0;
    if (out_r_plane_cyl) { out_r_plane_cyl[0] = cout.r_plane; out_r_plane_cyl[1] = cout.r_cyl; }
    if (out_apex_num_den) {
        out_apex_num_den[0] = cout.apex_x_num; out_apex_num_den[1] = cout.apex_y_num;
        out_apex_num_den[2] = cout.apex_z_num; out_apex_num_den[3] = cout.apex_den;
    }
    return 1;
}

/* 3. Verified Track B V2 Toroidal Fillet Certifier (`blend_plane_cyl_torus`). */
PYBS_API int32_t pybs_vkfillet_v2_torus_blend(int64_t r_cyl, int64_t cyl_out,
                                              int64_t z_plane, int64_t plane_sgn,
                                              int64_t radius, int64_t convex,
                                              int64_t out_rmaj_rmin[2]) {
    BrepVkFilletFrame fr = { 1ULL, 1,0,0, 0,1,0, 0,0,1 };
    BrepVkFilletPlaneCylTorusIn tin;
    memset(&tin, 0, sizeof(tin));
    tin.r_cyl = r_cyl; tin.cyl_out = cyl_out;
    tin.cpz = z_plane; tin.wpz = plane_sgn;
    tin.radius = radius; tin.convex = convex;
    BrepVkFilletPlaneCylTorusOut tout;
    memset(&tout, 0, sizeof(tout));
    s_bump(PYBS_FAM_VKERNEL_FILLET);
    if (leanqbe_brep_vkfillet_blend_plane_cyl_torus(&fr, &tin, &tout) != BREP_VKFILLET_OK
        || tout.non_spindle != 1ULL || tout.cert_ok != 1ULL) return 0;
    if (out_rmaj_rmin) { out_rmaj_rmin[0] = tout.r_maj; out_rmaj_rmin[1] = tout.r_min; }
    return 1;
}

/* 4. Verified Track C `VKernelCurvedEval` & Stage P3 `VKernelCurvedBool` smoke certifier. */
PYBS_API int32_t pybs_vkce_certify_ring_and_select(const int64_t *uv_pts, uint64_t n_pts,
                                                   int64_t q_u, int64_t q_v,
                                                   uint64_t bool_op,
                                                   uint64_t *wind_cls_out, int64_t *wind_val_out) {
    if (!uv_pts || n_pts < 3ULL || n_pts > BREP_VKCE_MAX_POLY_PTS) return 0;
    BrepVkceUvPt *pts = (BrepVkceUvPt *)calloc((size_t)n_pts, sizeof(BrepVkceUvPt));
    if (!pts) return 0;
    for (uint64_t i = 0ULL; i < n_pts; i++) {
        pts[i].u = uv_pts[2ULL * i];
        pts[i].v = uv_pts[2ULL * i + 1ULL];
    }
    BrepVkceUvRingSpan rg = { 0ULL, n_pts };
    BrepVkceUvPt q = { q_u, q_v };
    int64_t wval = 0LL;
    s_bump(PYBS_FAM_VKERNEL_CURVED_EVAL);
    uint64_t wcls = leanqbe_brep_vkce_uv_point_winding(pts, &rg, 1ULL, &q, &wval);
    free(pts);
    if (wcls == BREP_VKCE_WIND_ERR) return 0;

    BrepVkcbCellClass ca = { 0ULL, (wcls == BREP_VKCE_WIND_INSIDE) ? BREP_VKCB_CLS_INSIDE : BREP_VKCB_CLS_OUTSIDE };
    BrepVkcbCellClass cb = { 0ULL, BREP_VKCB_CLS_OUTSIDE };
    uint64_t fa = 0ULL, fb = 0ULL;
    BrepVkcbSideBuf sa = { &ca, 1ULL, &fa, 0ULL }, sb = { &cb, 1ULL, &fb, 0ULL };
    s_bump(PYBS_FAM_VKERNEL_CURVED_BOOL);
    if (leanqbe_brep_vkcb_select_bool_faces(bool_op, &sa, &sb) != BREP_VKCB_OK) return 0;
    if (wind_cls_out) *wind_cls_out = wcls;
    if (wind_val_out) *wind_val_out = wval;
    return 1;
}

/* 5. Verified Track D Curved Analytic HLR v2 (`curved_silhouette` + `ray_quadric_occlude`). */
PYBS_API int32_t pybs_vkhlr_v2_curved_check(uint32_t surf_kind, int64_t r1, int64_t r2,
                                            int64_t vx, int64_t vy, int64_t vz,
                                            uint64_t *silh_kind_out, uint64_t *occluded_out) {
    BrepVkHlrPt3 dv = { vx, vy, vz, 0LL };
    BrepVkHlrSurf sf;
    memset(&sf, 0, sizeof(sf));
    sf.kind = surf_kind; sf.frame_scale = 1ULL;
    sf.ux = 1; sf.vy = 1; sf.wz = 1; sf.r1 = r1; sf.r2 = r2;
    BrepVkHlrCurvedSilhOut sout;
    memset(&sout, 0, sizeof(sout));
    s_bump(PYBS_FAM_VKERNEL_HLR);
    if (leanqbe_brep_vkhlr_curved_silhouette(&dv, &sf, &sout) != BREP_VKHLR_OK) return 0;

    BrepVkHlrRayOccIn rin;
    memset(&rin, 0, sizeof(rin));
    rin.ox = 100; rin.dx = -1; rin.t_num = 200ULL; rin.t_den = 1ULL;
    BrepVkHlrRayOccOut rout;
    memset(&rout, 0, sizeof(rout));
    s_bump(PYBS_FAM_VKERNEL_HLR);
    if (leanqbe_brep_vkhlr_ray_quadric_occlude(&rin, &sf, &rout) != BREP_VKHLR_OK) return 0;
    if (silh_kind_out) *silh_kind_out = sout.silh_kind;
    if (occluded_out) *occluded_out = rout.occluded;
    return 1;
}

/* 6. Verified Track A `NativeBRepStepImport` live STEP file summary extractor! */
PYBS_API int32_t pybs_stepimp_import_summary(const char *path, uint64_t out_counts[7],
                                             char *err_buf, size_t err_sz) {
    s_set_err(err_buf, err_sz, "");
    if (!path || !out_counts) return 0;
    memset(out_counts, 0, 7u * sizeof(uint64_t));
    FILE *fp = fopen(path, "rb");
    if (!fp) { s_set_err(err_buf, err_sz, "cannot open STEP file"); return 0; }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 0; }
    long sz = ftell(fp);
    if (sz <= 0 || (uint64_t)sz > BREP_STEPIMP_MAX_LEN || fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return 0; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(fp); return 0; }
    size_t rd = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    if (rd != (size_t)sz) { free(buf); return 0; }

    uint64_t ent_cap = (uint64_t)(rd / 20u + 1024u);
    if (ent_cap > BREP_STEPIMP_MAX_ENTS) ent_cap = BREP_STEPIMP_MAX_ENTS;
    BrepStepImpEnt *ents = NULL;
    uint64_t n_ents = 0ULL;
    int indexed = 0;
    for (int att = 0; att < 6; att++) {
        free(ents);
        ents = (BrepStepImpEnt *)calloc((size_t)ent_cap, sizeof(BrepStepImpEnt));
        if (!ents) break;
        s_bump(PYBS_FAM_STEP_IMPORT);
        uint64_t irc = leanqbe_brep_stepimp_index_entities(buf, (uint64_t)rd, ents, ent_cap, &n_ents);
        if (irc == BREP_STEPIMP_OK) { indexed = 1; break; }
        if (irc == BREP_STEPIMP_ERR_CAPACITY && ent_cap < BREP_STEPIMP_MAX_ENTS) {
            ent_cap = (ent_cap <= BREP_STEPIMP_MAX_ENTS / 2ULL) ? (ent_cap * 2ULL) : BREP_STEPIMP_MAX_ENTS;
            continue;
        }
        break;
    }
    if (!indexed) {
        free(ents); free(buf);
        s_set_err(err_buf, err_sz, "NativeBRepStepImport index_entities failed");
        return 0;
    }

    uint64_t cap = (n_ents < 65536ULL) ? (n_ents + 1024ULL) : 262144ULL;
    if (cap > BREP_STEPIMP_MAX_OUT) cap = BREP_STEPIMP_MAX_OUT;
    uint64_t sh_cap = 4096ULL;
    int ok = 0;
    for (int att = 0; att < 5 && !ok; att++) {
        BrepStepImpVert  *vs = (BrepStepImpVert *)calloc((size_t)cap, sizeof(BrepStepImpVert));
        BrepStepImpEdge  *es = (BrepStepImpEdge *)calloc((size_t)cap, sizeof(BrepStepImpEdge));
        BrepStepImpFace  *fs = (BrepStepImpFace *)calloc((size_t)cap, sizeof(BrepStepImpFace));
        BrepStepImpShell *shs = (BrepStepImpShell *)calloc((size_t)sh_cap, sizeof(BrepStepImpShell));
        BrepStepImpSolid *sols = (BrepStepImpSolid *)calloc((size_t)sh_cap, sizeof(BrepStepImpSolid));
        BrepStepImpXform *xfs = (BrepStepImpXform *)calloc((size_t)sh_cap, sizeof(BrepStepImpXform));
        uint64_t erc = BREP_STEPIMP_ERR_SYNTAX;
        if (vs && es && fs && shs && sols && xfs) {
            BrepStepImpIdx idx = { buf, (uint64_t)rd, ents, n_ents };
            BrepStepImpSceneOut so;
            memset(&so, 0, sizeof(so));
            so.verts = vs; so.cap_verts = cap;
            so.edges = es; so.cap_edges = cap;
            so.faces = fs; so.cap_faces = cap;
            so.shells = shs; so.cap_shells = sh_cap;
            so.solids = sols; so.cap_solids = sh_cap;
            so.xforms = xfs; so.cap_xforms = sh_cap;
            s_bump(PYBS_FAM_STEP_IMPORT);
            erc = leanqbe_brep_stepimp_extract_scene(&idx, &so);
            if (erc == BREP_STEPIMP_OK) {
                out_counts[0] = n_ents;
                out_counts[1] = so.n_verts;
                out_counts[2] = so.n_edges;
                out_counts[3] = so.n_faces;
                out_counts[4] = so.n_shells;
                out_counts[5] = so.n_solids;
                out_counts[6] = so.n_xforms;
                ok = 1;
            }
        }
        free(vs); free(es); free(fs); free(shs); free(sols); free(xfs);
        if (!ok && erc == BREP_STEPIMP_ERR_CAPACITY && cap < BREP_STEPIMP_MAX_OUT) {
            cap = (cap <= BREP_STEPIMP_MAX_OUT / 2ULL) ? (cap * 2ULL) : BREP_STEPIMP_MAX_OUT;
            sh_cap = (sh_cap <= BREP_STEPIMP_MAX_OUT / 2ULL) ? (sh_cap * 2ULL) : BREP_STEPIMP_MAX_OUT;
            continue;
        }
        break;
    }
    free(ents); free(buf);
    if (!ok) s_set_err(err_buf, err_sz, "NativeBRepStepImport extract_scene failed");
    return ok;
}

/* 7. Verified Track A `NativeBRepNurbsSsi` & Track D `NativeBRepFreeformProd` smoke check. */
PYBS_API int32_t pybs_freeform_and_nurbs_check(int64_t r, int64_t h, uint64_t *n_patches_out) {
    if (r < 1LL || r > 256LL || h < 1LL || h > 256LL) return 0;
    BrepVkabSurf fr;
    memset(&fr, 0, sizeof(fr));
    fr.kind = BREP_VKAB_SURF_CYLINDER; fr.frame_scale = 1ULL;
    fr.ux = 1; fr.vy = 1; fr.wz = 1; fr.r1 = r;
    BrepNurbsCtrlPt prof[2] = { { r, 0, 0, 1 }, { r, h, 0, 1 } };
    BrepNurbsPatch quads[4];
    memset(quads, 0, sizeof(quads));
    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_revolve_curve_patch(&fr, prof, 1ULL, quads) != BREP_NURBS_OK) return 0;

    BrepFfpFrame wp = { 0,0,0, 1,0,0, 0,1,0, 0,0,1, 1, 0 };
    BrepFfpBezier2DSeg segs[4] = {
        { 0,0,1, r/3,0,1, (2*r)/3,0,1, r,0,1, BREP_FFP_SEG_LINE, 0ULL },
        { r,0,1, r,r/3,1, r,(2*r)/3,1, r,r,1, BREP_FFP_SEG_LINE, 0ULL },
        { r,r,1, (2*r)/3,r,1, r/3,r,1, 0,r,1, BREP_FFP_SEG_LINE, 0ULL },
        { 0,r,1, 0,(2*r)/3,1, 0,r/3,1, 0,0,1, BREP_FFP_SEG_LINE, 0ULL },
    };
    BrepFfpPatch patches[4];
    BrepFfpExtrudeIn ein = { &wp, segs, 4ULL, h };
    BrepFfpPatchBuf pbuf = { patches, 4ULL, 0ULL, 0ULL };
    s_bump(PYBS_FAM_FREEFORM_PROD);
    if (leanqbe_brep_ffp_extrude_bezier2d(&ein, &pbuf) != BREP_FFP_OK || pbuf.count != 4ULL) return 0;
    if (n_patches_out) *n_patches_out = pbuf.count;
    return 1;
}

/* 8. Verified Extension 3 `NativeBRepVKernelSsiTrace` live all-6-export curved SSI check. */
PYBS_API int32_t pybs_vkst_ssi_check(int64_t r_cyl,
                                     uint64_t *n_pts_out,
                                     uint64_t *stop_reason_out,
                                     uint64_t *n_splits_out,
                                     uint64_t *w_den_out) {
    if (r_cyl < 2LL || r_cyl > 64LL) return 0;
    BrepVkabSurf pl = { 0, BREP_VKAB_SURF_PLANE, 5, 0,0,0, 5,0,0, 0,4,-3, 0,3,4, 0, 0 };
    BrepVkabSurf cy = { 1, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0, 1,0,0, 0,1,0, 0,0,1, r_cyl, 0 };
    BrepVkstRatPt3 p0 = { r_cyl * 16LL, 0, 0, 16ULL };
    BrepVkstSurfGradOut ga, gb;
    memset(&ga, 0, sizeof(ga)); memset(&gb, 0, sizeof(gb));
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_eval_surf_grad_q(&pl, &p0, &ga) != BREP_VKST_OK) return 0;
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_eval_surf_grad_q(&cy, &p0, &gb) != BREP_VKST_OK) return 0;

    BrepVkstTangentOut t0, t1;
    memset(&t0, 0, sizeof(t0)); memset(&t1, 0, sizeof(t1));
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_ssi_tangent_q(&pl, &cy, &p0, &t0) != BREP_VKST_OK
        || t0.status != BREP_VKST_TAN_TRANSVERSE) return 0;

    BrepVkstNewtonCfg ncfg = { 16ULL, 2ULL, 1ULL, 2ULL, 1ULL, 4ULL };
    BrepVkstNewtonOut nout;
    memset(&nout, 0, sizeof(nout));
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_newton_project_step(&pl, &cy, &p0, &ncfg, &nout) != BREP_VKST_OK
        || nout.certified != 1ULL) return 0;

    BrepVkstRatPt3 pts[128];
    BrepVkstMarchOut minfo;
    memset(&minfo, 0, sizeof(minfo));
    int64_t bnd = r_cyl * 2LL;
    BrepVkstMarchCfg mcfg = {
        nout.p_out, 1LL, 1ULL, 1ULL,
        -bnd, -bnd, -bnd, bnd, bnd, bnd,
        120ULL, 4ULL, 1ULL, 2ULL, 1ULL, 2ULL, 1ULL, 4ULL, 128ULL
    };
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_march_ssi_segment(&pl, &cy, &mcfg, pts, &minfo) != BREP_VKST_OK
        || minfo.n_pts < 4ULL) return 0;

    BrepVkstPlane splanes[2] = { {1, 0, 0, 0}, {0, 1, 0, 0} };
    BrepVkstSplitEvt evts[32];
    BrepVkstSplitOut sinfo;
    memset(&sinfo, 0, sizeof(sinfo));
    BrepVkstSplitIn sinp = { pts, minfo.n_pts, splanes, 2ULL, 32ULL, 0ULL };
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_detect_branch_and_split(&pl, &cy, &sinp, evts, &sinfo) != BREP_VKST_OK)
        return 0;

    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_ssi_tangent_q(&pl, &cy, &pts[1], &t1) != BREP_VKST_OK
        || t1.status != BREP_VKST_TAN_TRANSVERSE) return 0;

    BrepVkstHermiteIn hin = {
        pts[0], t0.tx, t0.ty, t0.tz, 0ULL,
        pts[1], t1.tx, t1.ty, t1.tz, 1ULL, 1000ULL, 0ULL
    };
    BrepVkstBezierOut bout;
    memset(&bout, 0, sizeof(bout));
    s_bump(PYBS_FAM_VKERNEL_SSI_TRACE);
    if (leanqbe_brep_vkst_fit_hermite_bezier_seg(&hin, &bout) != BREP_VKST_OK
        || bout.w_den == 0ULL) return 0;

    if (n_pts_out)       *n_pts_out = minfo.n_pts;
    if (stop_reason_out) *stop_reason_out = minfo.stop_reason;
    if (n_splits_out)    *n_splits_out = sinfo.n_splits;
    if (w_den_out)       *w_den_out = bout.w_den;
    return 1;
}

#endif /* PYBREP_BRIDGE_STRICT_V2_INC */
