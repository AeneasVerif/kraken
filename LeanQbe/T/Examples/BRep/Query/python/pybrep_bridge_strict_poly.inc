/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Polyhedral shell, BSP/PBT promotion, and XformProd helpers for `pybrep_bridge_strict.c`.
 */
#ifndef PYBREP_BRIDGE_STRICT_POLY_INC
#define PYBREP_BRIDGE_STRICT_POLY_INC

static void s_poly_free_arrays(PybsPolyShell *p) {
    free(p->verts); free(p->surfs); free(p->faces); free(p->loops); free(p->hes);
    memset(p, 0, sizeof(*p));
}

static int s_poly_alloc(PybsPolyShell *p, uint64_t nv, uint64_t ns, uint64_t nf,
                        uint64_t nl, uint64_t nh) {
    s_poly_free_arrays(p);
    if (nv < 16ULL) nv = 16ULL;
    if (ns < 16ULL) ns = 16ULL;
    if (nf < 16ULL) nf = 16ULL;
    if (nl < 16ULL) nl = 16ULL;
    if (nh < 64ULL) nh = 64ULL;
    p->verts = (VkPolyVert *)calloc((size_t)nv, sizeof(VkPolyVert));
    p->surfs = (VkPolySurf *)calloc((size_t)ns, sizeof(VkPolySurf));
    p->faces = (VkPolyFace *)calloc((size_t)nf, sizeof(VkPolyFace));
    p->loops = (VkPolyLoop *)calloc((size_t)nl, sizeof(VkPolyLoop));
    p->hes   = (VkPolyHe *)calloc((size_t)nh, sizeof(VkPolyHe));
    if (!p->verts || !p->surfs || !p->faces || !p->loops || !p->hes) {
        s_poly_free_arrays(p);
        return 0;
    }
    p->verts_cap = nv; p->surfs_cap = ns; p->faces_cap = nf; p->loops_cap = nl; p->hes_cap = nh;
    return 1;
}

static VkPolyShellBufs s_poly_bufs(const PybsPolyShell *p) {
    VkPolyShellBufs b = {
        p->verts, p->verts_cap, p->surfs, p->surfs_cap,
        p->faces, p->faces_cap, p->loops, p->loops_cap,
        p->hes,   p->hes_cap
    };
    return b;
}

static int s_poly_check_wf(const PybsPolyShell *p) {
    if (!p || p->hdr.n_faces == 0ULL || p->hdr.n_verts == 0ULL || p->hdr.n_hes == 0ULL) return 0;
    VkPolyShellBufs b = s_poly_bufs(p);
    s_bump(PYBS_FAM_VKERNEL_POLY);
    return leanqbe_brep_vk_check_shell_wf(&p->hdr, &b) == BREP_OK;
}

static double s_poly_signed_vol(const PybsPolyShell *p) {
    if (!p || p->hdr.n_faces == 0ULL) return 0.0;
    int all_w1 = 1;
    for (uint64_t i = 0; i < p->hdr.n_verts && all_w1; i++) {
        if (p->verts[i].w != 1LL || s_uabs64(p->verts[i].x) > VKPOLY_COORD_BOUND ||
            s_uabs64(p->verts[i].y) > VKPOLY_COORD_BOUND ||
            s_uabs64(p->verts[i].z) > VKPOLY_COORD_BOUND) all_w1 = 0;
    }
    if (all_w1) {
        VkPolyShellBufs b = s_poly_bufs(p);
        VkPolyI128 v6 = { 0ULL, 0LL };
        s_bump(PYBS_FAM_VKERNEL_POLY);
        if (leanqbe_brep_vk_shell_signed_vol6(&p->hdr, &b, &v6) == BREP_OK) {
            long double sd = (long double)p->hdr.scale_den;
            return (double)(((long double)v6.hi * 18446744073709551616.0L + (long double)v6.lo) /
                            (6.0L * sd * sd * sd));
        }
    }
    double v6 = 0.0;
    for (uint64_t f = 0; f < p->hdr.n_faces; f++) {
        uint64_t flp = p->faces[f].first_loop;
        const VkPolyVert *va = &p->verts[p->hes[p->loops[flp].first_he].v0];
        double da = (double)va->w * (double)p->hdr.scale_den;
        double ax = (double)va->x / da, ay = (double)va->y / da, az = (double)va->z / da;
        for (uint64_t lk = 0; lk < p->faces[f].n_loops; lk++) {
            const VkPolyLoop *lp = &p->loops[flp + lk];
            uint64_t cur = lp->first_he;
            for (uint64_t hk = 0; hk < lp->n_hes; hk++, cur = p->hes[cur].next) {
                const VkPolyVert *vu = &p->verts[p->hes[cur].v0];
                const VkPolyVert *vv = &p->verts[p->hes[cur].v1];
                double du = (double)vu->w * (double)p->hdr.scale_den;
                double dv = (double)vv->w * (double)p->hdr.scale_den;
                double ux = (double)vu->x / du, uy = (double)vu->y / du, uz = (double)vu->z / du;
                double vx = (double)vv->x / dv, vy = (double)vv->y / dv, vz = (double)vv->z / dv;
                v6 += ax*(uy*vz - uz*vy) - ay*(ux*vz - uz*vx) + az*(ux*vy - uy*vx);
            }
        }
    }
    return v6 / 6.0;
}

static int s_validate_loop_dcel2d(uint64_t n_pts) {
    if (n_pts < 3ULL || n_pts > 4096ULL) return 0;
    uint32_t n = (uint32_t)n_pts;
    BrepDcel2DHe *hes = (BrepDcel2DHe *)calloc((size_t)(2u * n), sizeof(BrepDcel2DHe));
    if (!hes) return 0;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t nxt = (i + 1u) % n, prv = (i + n - 1u) % n;
        hes[i]     = (BrepDcel2DHe){ i, nxt, n + i, nxt, prv, 1u, i, 5u };
        hes[n + i] = (BrepDcel2DHe){ nxt, i, i, n + prv, n + nxt, 0u, i, 1u };
    }
    BrepDcel2DCycle cycs[2] = {
        { 1u, 0u, n, 1u, 1u, 0u, 0u, 0u },
        { 0u, n,  n, 0u, 0u, 2u, n,  0u }
    };
    BrepDcel2DEuler eu = { n_pts, 2ULL * n_pts, 2ULL, 2ULL, 1ULL, 0ULL, 0ULL, 0ULL };
    s_bump(PYBS_FAM_DCEL2D); s_bump(PYBS_FAM_DCEL2D); s_bump(PYBS_FAM_DCEL2D);
    int ok = (leanqbe_brep_dcel2d_check_twins(hes, 2ULL * n_pts, n_pts, 2ULL) == BREP_OK) &&
             (leanqbe_brep_dcel2d_check_cycles(hes, 2ULL * n_pts, cycs, 2ULL, 2ULL, 1ULL) == BREP_OK) &&
             (leanqbe_brep_dcel2d_check_euler_components(&eu, cycs, 2ULL) == BREP_OK);
    free(hes);
    return ok;
}

static int s_produce_extrude_poly(const BrepProfLoop *loops, uint64_t n_loops,
                                  const BrepProfSeg *segs, uint64_t n_segs,
                                  int64_t z0, int64_t z1, int64_t scale_den,
                                  PybsPolyShell *out) {
    if (!loops || !segs || n_loops == 0ULL || n_segs < 3ULL || scale_den < 1LL || z0 >= z1) return 0;
    for (uint64_t l = 0; l < n_loops; l++) {
        if (!s_validate_loop_dcel2d(loops[l].seg_count)) return 0;
    }
    BrepProfInput inp = { loops, n_loops, segs, n_segs };
    BrepProfExtrudeParams ext = { z0, z1, 100ULL, 101ULL };
    uint64_t vcap = 2ULL * n_segs + 32ULL, scap = n_segs + 32ULL, hcap = 6ULL * n_segs + 64ULL;
    BrepProfVert3 *pv = NULL; BrepProfSurf *ps = NULL; BrepProfFace *pf = NULL; BrepProfHe *ph = NULL;
    BrepProfCounts pc;
    memset(&pc, 0, sizeof(pc));
    uint64_t rc = BREP_ERR_CAPACITY;
    for (int att = 0; att < 5; att++, vcap *= 2ULL, scap *= 2ULL, hcap *= 2ULL) {
        free(pv); free(ps); free(pf); free(ph);
        pv = (BrepProfVert3 *)calloc((size_t)vcap, sizeof(BrepProfVert3));
        ps = (BrepProfSurf *)calloc((size_t)scap, sizeof(BrepProfSurf));
        pf = (BrepProfFace *)calloc((size_t)scap, sizeof(BrepProfFace));
        ph = (BrepProfHe *)calloc((size_t)hcap, sizeof(BrepProfHe));
        if (!pv || !ps || !pf || !ph) { rc = BREP_ERR_OOM; break; }
        BrepProfOutBufs pb = { pv, vcap, ps, scap, pf, scap, ph, hcap };
        s_bump(PYBS_FAM_PROFILE_PROD);
        rc = leanqbe_brep_prof_produce_extrude(&inp, &ext, &pb, &pc);
        if (rc == BREP_OK || rc != BREP_ERR_CAPACITY) break;
    }
    int ok = 0;
    if (rc == BREP_OK) {
        s_bump(PYBS_FAM_PROFILE_PROD);
        if (leanqbe_brep_prof_check_shell_watertight(ph, pc.n_hes, pc.n_verts, pc.n_faces) == BREP_OK) {
            BrepProfOutBufs pb = { pv, vcap, ps, scap, pf, scap, ph, hcap };
            uint64_t nv = pc.n_verts + 16ULL, ns = pc.n_surfs + 16ULL;
            uint64_t nl = 2ULL * n_loops + n_segs + 32ULL, nh = pc.n_hes + 64ULL;
            for (int att = 0; att < 5; att++, nv *= 2ULL, ns *= 2ULL, nl *= 2ULL, nh *= 2ULL) {
                if (!s_poly_alloc(out, nv, ns, ns, nl, nh)) break;
                VkPolyShellBufs ob = s_poly_bufs(out);
                s_bump(PYBS_FAM_VKERNEL_POLY);
                uint64_t krc = leanqbe_brep_vk_from_profile_prod(&inp, &pb, &pc, &ob, &out->hdr);
                if (krc == BREP_OK) {
                    out->hdr.scale_den = scale_den;
                    ok = s_poly_check_wf(out);
                    break;
                }
                if (krc != BREP_ERR_CAPACITY) break;
            }
        }
    }
    free(pv); free(ps); free(pf); free(ph);
    if (!ok) s_poly_free_arrays(out);
    return ok;
}

static int s_rescale_poly_to_w1(const PybsPolyShell *in, int64_t target_sd, PybsPolyShell *out) {
    if (!in || target_sd < 1LL || target_sd > (int64_t)VKPOLY_COORD_BOUND ||
        (target_sd % in->hdr.scale_den) != 0LL) return 0;
    if (!s_poly_alloc(out, in->hdr.n_verts, in->hdr.n_surfs, in->hdr.n_faces,
                      in->hdr.n_loops, in->hdr.n_hes)) return 0;
    out->hdr = in->hdr;
    memcpy(out->verts, in->verts, (size_t)in->hdr.n_verts * sizeof(VkPolyVert));
    memcpy(out->surfs, in->surfs, (size_t)in->hdr.n_surfs * sizeof(VkPolySurf));
    memcpy(out->faces, in->faces, (size_t)in->hdr.n_faces * sizeof(VkPolyFace));
    memcpy(out->loops, in->loops, (size_t)in->hdr.n_loops * sizeof(VkPolyLoop));
    memcpy(out->hes,   in->hes,   (size_t)in->hdr.n_hes   * sizeof(VkPolyHe));
    int64_t k_sd = target_sd / in->hdr.scale_den;
    for (uint64_t i = 0; i < out->hdr.n_verts; i++) {
        int64_t w = out->verts[i].w;
        if (w < 1LL || (k_sd % w) != 0LL) { s_poly_free_arrays(out); return 0; }
        int64_t m = k_sd / w;
        __int128 nx = (__int128)out->verts[i].x * m;
        __int128 ny = (__int128)out->verts[i].y * m;
        __int128 nz = (__int128)out->verts[i].z * m;
        if (nx < -(int64_t)VKPOLY_COORD_BOUND || nx > (int64_t)VKPOLY_COORD_BOUND ||
            ny < -(int64_t)VKPOLY_COORD_BOUND || ny > (int64_t)VKPOLY_COORD_BOUND ||
            nz < -(int64_t)VKPOLY_COORD_BOUND || nz > (int64_t)VKPOLY_COORD_BOUND) {
            s_poly_free_arrays(out); return 0;
        }
        out->verts[i] = (VkPolyVert){ (int64_t)nx, (int64_t)ny, (int64_t)nz, 1LL };
    }
    for (uint64_t s = 0; s < out->hdr.n_surfs; s++) {
        if (out->surfs[s].kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = (__int128)out->surfs[s].p3 * k_sd;
        if (pd < -(int64_t)VKPOLY_PLANE_D_BOUND || pd > (int64_t)VKPOLY_PLANE_D_BOUND) {
            s_poly_free_arrays(out); return 0;
        }
        int64_t a = out->surfs[s].p0, b = out->surfs[s].p1, c = out->surfs[s].p2, d = (int64_t)pd;
        s_gcd_reduce4(&a, &b, &c, &d);
        out->surfs[s].p0 = a; out->surfs[s].p1 = b; out->surfs[s].p2 = c; out->surfs[s].p3 = d;
    }
    out->hdr.scale_den = target_sd;
    if (!s_poly_check_wf(out)) { s_poly_free_arrays(out); return 0; }
    return 1;
}

static int64_t s_poly_w1_sd(const PybsPolyShell *p) {
    uint64_t lw = 1ULL;
    for (uint64_t i = 0; i < p->hdr.n_verts; i++) {
        lw = s_lcm_capped(lw, (uint64_t)p->verts[i].w, VKPOLY_COORD_BOUND);
        if (!lw) return 0LL;
    }
    uint64_t sd = lw * (uint64_t)p->hdr.scale_den;
    return (sd > VKPOLY_COORD_BOUND) ? 0LL : (int64_t)sd;
}

static int s_poly_to_bsp(const PybsPolyShell *p, BrepBsp3DNode **out_nodes, uint64_t *out_cnt) {
    *out_nodes = NULL; *out_cnt = 0ULL;
    uint64_t ncap = p->hdr.n_faces * 8ULL + 64ULL;
    uint64_t pcap = p->hdr.n_faces * 32ULL + 512ULL;
    for (int att = 0; att < 4; att++, ncap *= 2ULL, pcap *= 2ULL) {
        BrepBsp3DNode *nodes = (BrepBsp3DNode *)calloc((size_t)ncap, sizeof(BrepBsp3DNode));
        uint64_t *fpool = (uint64_t *)calloc((size_t)pcap, sizeof(uint64_t));
        uint64_t *sn = (uint64_t *)calloc(512u, sizeof(uint64_t));
        uint64_t *ss = (uint64_t *)calloc(512u, sizeof(uint64_t));
        uint64_t *sl = (uint64_t *)calloc(512u, sizeof(uint64_t));
        VkPolyPt2   *ep = (VkPolyPt2 *)calloc(1024u, sizeof(VkPolyPt2));
        VkPolyLoop2 *el = (VkPolyLoop2 *)calloc(64u, sizeof(VkPolyLoop2));
        uint64_t    *ev = (uint64_t *)calloc(1024u, sizeof(uint64_t));
        uint64_t    *er = (uint64_t *)calloc(2048u, sizeof(uint64_t));
        uint64_t    *ho = (uint64_t *)calloc(64u, sizeof(uint64_t));
        uint64_t    *hr = (uint64_t *)calloc(64u, sizeof(uint64_t));
        VkPolyTri2  *et = (VkPolyTri2 *)calloc(2048u, sizeof(VkPolyTri2));
        if (!nodes || !fpool || !sn || !ss || !sl || !ep || !el || !ev || !er || !ho || !hr || !et) {
            free(nodes); free(fpool); free(sn); free(ss); free(sl);
            free(ep); free(el); free(ev); free(er); free(ho); free(hr); free(et);
            return 0;
        }
        VkPolyEarOut eo = { er, 2048ULL, ho, hr, 64ULL, et, 2048ULL, 0ULL, 0LL, 0ULL };
        VkPolyBspWork wk;
        memset(&wk, 0, sizeof(wk));
        wk.face_pool = fpool; wk.pool_cap = pcap;
        wk.stk_node = sn; wk.stk_start = ss; wk.stk_len = sl; wk.stk_cap = 512ULL;
        wk.ear_pts = ep; wk.ear_loops = el; wk.ear_vids = ev; wk.ear_out = &eo;
        wk.ear_pts_cap = 1024ULL; wk.ear_loops_cap = 64ULL;
        BrepBsp3DBuf bbuf = { nodes, ncap, 0ULL, 0ULL };
        VkPolyShellBufs pb = s_poly_bufs(p);
        s_bump(PYBS_FAM_VKERNEL_POLY);
        uint64_t rc = leanqbe_brep_vk_shell_to_bsp(&p->hdr, &pb, &wk, &bbuf);
        free(fpool); free(sn); free(ss); free(sl);
        free(ep); free(el); free(ev); free(er); free(ho); free(hr); free(et);
        if (rc == BREP_OK) {
            s_bump(PYBS_FAM_BSP3D);
            if (leanqbe_brep_bsp3d_check_tree_wf(nodes, bbuf.count) == BREP_OK) {
                *out_nodes = nodes;
                *out_cnt = bbuf.count;
                return 1;
            }
            free(nodes);
            return 0;
        }
        free(nodes);
        if (rc != BREP_ERR_CAPACITY) return 0;
    }
    return 0;
}

/* Wave G5: Verified `VkPolyShell + Bsp3D -> BrepPbtArena` promoter via live x86-64
 * `leanqbe_brep_vkcad3d_promote_poly_to_pbt` (replaces unverified C11 limb/BSP/face packing!). */
static int s_promote_shell_pbt(const PybsPolyShell *sh, const BrepBsp3DNode *bnodes,
                               uint64_t n_nodes, uint64_t solid_id, BrepPbtCtx *ctx,
                               BrepPbtHomPlane *planes, uint64_t *n_planes_io, uint64_t pl_cap,
                               BrepPbtBspNode *pbt_nodes, BrepPbtPoly *pbt_polys,
                               uint64_t poly_cap, uint64_t *n_polys_out) {
    if (!sh || !bnodes || n_nodes == 0ULL || n_nodes > BREP_VKCAD3D_MAX_POLY || solid_id > 1ULL) return 0;
    _Static_assert(sizeof(BrepVkcad3dPolyVert) == sizeof(VkPolyVert), "PolyVert ABI");
    _Static_assert(sizeof(BrepVkcad3dPolySurf) == sizeof(VkPolySurf), "PolySurf ABI");
    _Static_assert(sizeof(BrepVkcad3dPolyFace) == sizeof(VkPolyFace), "PolyFace ABI");
    _Static_assert(sizeof(BrepVkcad3dPolyLoop) == sizeof(VkPolyLoop), "PolyLoop ABI");
    _Static_assert(sizeof(BrepVkcad3dPolyHe) == sizeof(VkPolyHe), "PolyHe ABI");
    _Static_assert(sizeof(BrepVkcad3dBspNode) == sizeof(BrepBsp3DNode), "BspNode ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtHomPt) == sizeof(BrepPbtHomPt), "PbtHomPt ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtPlane) == sizeof(BrepPbtHomPlane), "PbtPlane ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtBspNode) == sizeof(BrepPbtBspNode), "PbtBspNode ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtPoly) == sizeof(BrepPbtPoly), "PbtPoly ABI");

    int all_single = 1;
    for (uint64_t f = 0; f < sh->hdr.n_faces; f++) {
        if (sh->faces[f].n_loops != 1ULL) { all_single = 0; break; }
    }

    uint64_t ef_cap = all_single ? sh->hdr.n_faces : (sh->hdr.n_faces + sh->hdr.n_hes + 64ULL);
    uint64_t eh_cap = all_single ? sh->hdr.n_hes : (sh->hdr.n_hes * 4ULL + 128ULL);
    if (ef_cap > BREP_VKCAD3D_MAX_POLY) ef_cap = BREP_VKCAD3D_MAX_POLY;

    BrepVkcad3dPolyVert   *cv = (BrepVkcad3dPolyVert *)calloc((size_t)sh->hdr.n_verts, sizeof(BrepVkcad3dPolyVert));
    BrepVkcad3dPolySurf   *cs = (BrepVkcad3dPolySurf *)calloc((size_t)sh->hdr.n_surfs, sizeof(BrepVkcad3dPolySurf));
    BrepVkcad3dPolyFace   *cf = (BrepVkcad3dPolyFace *)calloc((size_t)ef_cap, sizeof(BrepVkcad3dPolyFace));
    BrepVkcad3dPolyLoop   *cl = (BrepVkcad3dPolyLoop *)calloc((size_t)ef_cap, sizeof(BrepVkcad3dPolyLoop));
    BrepVkcad3dPolyHe     *ch = (BrepVkcad3dPolyHe *)calloc((size_t)eh_cap, sizeof(BrepVkcad3dPolyHe));
    BrepVkcad3dBspNode    *cb = (BrepVkcad3dBspNode *)calloc((size_t)n_nodes, sizeof(BrepVkcad3dBspNode));
    uint64_t              *ofid = (uint64_t *)calloc((size_t)ef_cap, sizeof(uint64_t));
    BrepVkcad3dPbtHomPt   *cpv = (BrepVkcad3dPbtHomPt *)calloc((size_t)ctx->v_cap, sizeof(BrepVkcad3dPbtHomPt));
    BrepVkcad3dPbtPlane   *cpl = (BrepVkcad3dPbtPlane *)calloc((size_t)pl_cap, sizeof(BrepVkcad3dPbtPlane));
    BrepVkcad3dPbtBspNode *cpn = (BrepVkcad3dPbtBspNode *)calloc((size_t)n_nodes, sizeof(BrepVkcad3dPbtBspNode));
    BrepVkcad3dPbtPoly    *cpp = (BrepVkcad3dPbtPoly *)calloc((size_t)poly_cap, sizeof(BrepVkcad3dPbtPoly));
    int ok = 0;

    if (cv && cs && cf && cl && ch && cb && ofid && cpv && cpl && cpn && cpp) {
        memcpy(cv, sh->verts, (size_t)sh->hdr.n_verts * sizeof(BrepVkcad3dPolyVert));
        memcpy(cs, sh->surfs, (size_t)sh->hdr.n_surfs * sizeof(BrepVkcad3dPolySurf));
        memcpy(cb, bnodes, (size_t)n_nodes * sizeof(BrepVkcad3dBspNode));
        uint64_t nf = 0ULL, nl = 0ULL, nh = 0ULL;
        int prep_ok = 1;
        if (all_single) {
            nf = sh->hdr.n_faces; nl = sh->hdr.n_loops; nh = sh->hdr.n_hes;
            memcpy(cf, sh->faces, (size_t)nf * sizeof(BrepVkcad3dPolyFace));
            memcpy(cl, sh->loops, (size_t)nl * sizeof(BrepVkcad3dPolyLoop));
            memcpy(ch, sh->hes, (size_t)nh * sizeof(BrepVkcad3dPolyHe));
        } else {
            for (uint64_t f = 0; f < sh->hdr.n_faces && prep_ok; f++) {
                const VkPolyFace *fc = &sh->faces[f];
                if (fc->n_loops == 1ULL) {
                    const VkPolyLoop *lp = &sh->loops[fc->first_loop];
                    if (nf >= ef_cap || nl >= ef_cap || nh + lp->n_hes > eh_cap) { prep_ok = 0; break; }
                    uint64_t fhe = nh, cur = lp->first_he;
                    for (uint64_t k = 0; k < lp->n_hes; k++, cur = sh->hes[cur].next) {
                        uint64_t nxt = fhe + ((k + 1ULL < lp->n_hes) ? (k + 1ULL) : 0ULL);
                        uint64_t prv = fhe + ((k == 0ULL) ? (lp->n_hes - 1ULL) : (k - 1ULL));
                        ch[nh++] = (BrepVkcad3dPolyHe){ sh->hes[cur].v0, sh->hes[cur].v1, 0ULL, nxt, prv, nl };
                    }
                    cl[nl] = (BrepVkcad3dPolyLoop){ nf, fhe, lp->n_hes, 0ULL };
                    cf[nf] = (BrepVkcad3dPolyFace){ fc->surf_id, nl, 1ULL, fc->topo_tag };
                    ofid[nf] = f;
                    nf++; nl++;
                } else {
                    const VkPolySurf *sf = &sh->surfs[fc->surf_id];
                    int64_t pa = sf->p0, pb = sf->p1, pc = sf->p2;
                    if (sf->orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
                    uint64_t tot_pts = 0ULL;
                    for (uint64_t lk = 0; lk < fc->n_loops; lk++) tot_pts += sh->loops[fc->first_loop + lk].n_hes;
                    if (tot_pts > 512ULL || fc->n_loops > 32ULL) { prep_ok = 0; break; }
                    VkPolyPt2 pts2[512]; VkPolyLoop2 lps2[32]; uint64_t vmap[512];
                    uint64_t ring[1024], ho[32], hr[32]; VkPolyTri2 tris[1024];
                    uint64_t idx = 0ULL;
                    int64_t aa = (pa < 0 ? -pa : pa), ab = (pb < 0 ? -pb : pb), ac = (pc < 0 ? -pc : pc);
                    uint64_t proj = (ac >= aa && ac >= ab) ? (pc > 0 ? 0ULL : 1ULL)
                                  : (ab >= aa && ab > ac)  ? (pb > 0 ? 2ULL : 3ULL)
                                                           : (pa > 0 ? 4ULL : 5ULL);
                    static const int ku[6] = { 0, 1, 2, 0, 1, 2 }, kv[6] = { 1, 0, 0, 2, 2, 1 };
                    for (uint64_t lk = 0; lk < fc->n_loops; lk++) {
                        const VkPolyLoop *lp = &sh->loops[fc->first_loop + lk];
                        lps2[lk] = (VkPolyLoop2){ idx, lp->n_hes };
                        uint64_t cur = lp->first_he;
                        for (uint64_t k = 0; k < lp->n_hes; k++, cur = sh->hes[cur].next) {
                            const VkPolyVert *v = &sh->verts[sh->hes[cur].v0];
                            int64_t c3[3] = { v->x, v->y, v->z };
                            pts2[idx] = (VkPolyPt2){ c3[ku[proj]], c3[kv[proj]] };
                            vmap[idx++] = sh->hes[cur].v0;
                        }
                    }
                    VkPolyEarOut eo = { ring, 1024ULL, ho, hr, 32ULL, tris, 1024ULL, 0ULL, 0LL, 0ULL };
                    s_bump(PYBS_FAM_VKERNEL_POLY);
                    if (leanqbe_brep_vk_bridge_and_earclip_face(pts2, idx, lps2, fc->n_loops, &eo) != BREP_OK) {
                        prep_ok = 0; break;
                    }
                    for (uint64_t t = 0; t < eo.n_tris; t++) {
                        if (nf >= ef_cap || nl >= ef_cap || nh + 3ULL > eh_cap) { prep_ok = 0; break; }
                        uint64_t fhe = nh;
                        uint64_t v0 = vmap[tris[t].i0], v1 = vmap[tris[t].i1], v2 = vmap[tris[t].i2];
                        ch[nh++] = (BrepVkcad3dPolyHe){ v0, v1, 0ULL, fhe + 1ULL, fhe + 2ULL, nl };
                        ch[nh++] = (BrepVkcad3dPolyHe){ v1, v2, 0ULL, fhe + 2ULL, fhe + 0ULL, nl };
                        ch[nh++] = (BrepVkcad3dPolyHe){ v2, v0, 0ULL, fhe + 0ULL, fhe + 1ULL, nl };
                        cl[nl] = (BrepVkcad3dPolyLoop){ nf, fhe, 3ULL, 0ULL };
                        cf[nf] = (BrepVkcad3dPolyFace){ fc->surf_id, nl, 1ULL, fc->topo_tag };
                        ofid[nf] = f;
                        nf++; nl++;
                    }
                }
            }
        }
        if (prep_ok && nf > 0ULL && nf <= poly_cap) {
            uint64_t init_vlen = ctx->v_len, init_plen = *n_planes_io;
            if (init_vlen > 0ULL) memcpy(cpv, ctx->verts, (size_t)init_vlen * sizeof(BrepVkcad3dPbtHomPt));
            if (init_plen > 0ULL) memcpy(cpl, planes, (size_t)init_plen * sizeof(BrepVkcad3dPbtPlane));
            BrepVkcad3dPolyHdr chdr = { sh->hdr.n_verts, sh->hdr.n_surfs, nf, nl, nh,
                                        sh->hdr.scale_den, sh->hdr.n_shells, sh->hdr.flags };
            BrepVkcad3dPolyBufs cbufs = { cv, sh->hdr.n_verts, cs, sh->hdr.n_surfs,
                                          cf, ef_cap, cl, ef_cap, ch, eh_cap };
            BrepVkcad3dPromoteIn inp = { &chdr, &cbufs, cb, n_nodes, solid_id, 0ULL };
            BrepVkcad3dPbtNum ar_tmp, eval_dummy;
            BrepVkcad3dPbtPoly poly_dummy;
            memset(&ar_tmp, 0, sizeof(ar_tmp)); memset(&eval_dummy, 0, sizeof(eval_dummy));
            memset(&poly_dummy, 0, sizeof(poly_dummy));
            BrepVkcad3dPbtArena car = { ctx->arena->limbs, ctx->arena->len, ctx->arena->cap, &ar_tmp };
            BrepVkcad3dPbtCtx cpctx = { &car, cpv, init_vlen, ctx->v_cap, &eval_dummy, 1ULL, &poly_dummy, 0ULL };
            BrepVkcad3dPromoteOut out = { &cpctx, cpl, pl_cap, init_plen, cpn, n_nodes, cpp, poly_cap, 0ULL, 0ULL };
            s_bump(PYBS_FAM_VKERNEL_CAD3D);
            if (leanqbe_brep_vkcad3d_promote_poly_to_pbt(&inp, &out) == BREP_VKCAD3D_OK) {
                ctx->arena->len = car.len;
                if (cpctx.v_len > init_vlen) {
                    memcpy(ctx->verts + init_vlen, cpv + init_vlen,
                           (size_t)(cpctx.v_len - init_vlen) * sizeof(BrepPbtHomPt));
                }
                ctx->v_len = cpctx.v_len;
                if (out.n_planes > 0ULL) memcpy(planes, cpl, (size_t)out.n_planes * sizeof(BrepPbtHomPlane));
                *n_planes_io = out.n_planes;
                memcpy(pbt_nodes, cpn, (size_t)n_nodes * sizeof(BrepPbtBspNode));
                if (out.n_polys > 0ULL) memcpy(pbt_polys, cpp, (size_t)out.n_polys * sizeof(BrepPbtPoly));
                if (!all_single) {
                    for (uint64_t i = 0; i < out.n_polys; i++) pbt_polys[i].face_id = ofid[i];
                }
                *n_polys_out = out.n_polys;
                ok = 1;
            }
        }
    }
    free(cv); free(cs); free(cf); free(cl); free(ch); free(cb); free(ofid);
    free(cpv); free(cpl); free(cpn); free(cpp);
    return ok;
}

static int s_run_poly_xform(const PybsPolyShell *in, const BrepXformMat3 *mat,
                            int is_linear_arr, int64_t dx, int64_t dy, int64_t dz,
                            uint64_t n_copies, PybsPolyShell *out) {
    uint64_t nv = in->hdr.n_verts, nf = in->hdr.n_faces, nh = in->hdr.n_hes;
    uint64_t mul = is_linear_arr ? n_copies : 1ULL;
    if (mul == 0ULL || mul > BREP_XFORM_MAX_COPIES) return 0;

    BrepXformVert  *xvi = (BrepXformVert *)calloc((size_t)nv + 4u, sizeof(BrepXformVert));
    BrepXformPlane *xpi = (BrepXformPlane *)calloc((size_t)nf + 4u, sizeof(BrepXformPlane));
    BrepXformHe    *xhi = (BrepXformHe *)calloc((size_t)nh + 4u, sizeof(BrepXformHe));
    BrepXformVert  *xvo = (BrepXformVert *)calloc((size_t)(nv * mul) + 16u, sizeof(BrepXformVert));
    BrepXformPlane *xpo = (BrepXformPlane *)calloc((size_t)(nf * mul) + 16u, sizeof(BrepXformPlane));
    BrepXformHe    *xho = (BrepXformHe *)calloc((size_t)(nh * mul) + 16u, sizeof(BrepXformHe));
    int ok = 0;
    if (xvi && xpi && xhi && xvo && xpo && xho) {
        VkPolyShellBufs ib = s_poly_bufs(in);
        VkPolyXformPackBufs xpb = { xvi, nv + 4ULL, xpi, nf + 4ULL, xhi, nh + 4ULL };
        BrepXformShellIn xin;
        memset(&xin, 0, sizeof(xin));
        s_bump(PYBS_FAM_VKERNEL_POLY);
        if (leanqbe_brep_vk_to_xform_in(&in->hdr, &ib, &xpb, &xin) == BREP_OK) {
            BrepXformShellOut xout;
            memset(&xout, 0, sizeof(xout));
            xout.verts = xvo;  xout.cap_verts = nv * mul + 16ULL;
            xout.planes = xpo; xout.cap_faces = nf * mul + 16ULL;
            xout.hes = xho;    xout.cap_he    = nh * mul + 16ULL;
            s_bump(PYBS_FAM_XFORM_PROD);
            uint64_t rc = is_linear_arr
                ? leanqbe_brep_xform_produce_linear_array(&xin, dx, dy, dz, n_copies, &xout)
                : leanqbe_brep_xform_produce_shell(&xin, mat, 0ULL, &xout);
            if (rc == BREP_OK &&
                s_poly_alloc(out, xout.n_verts + 16ULL, xout.n_faces + 16ULL, xout.n_faces + 16ULL,
                             in->hdr.n_loops * mul + 16ULL, xout.n_he + 32ULL)) {
                VkPolyShellBufs ob = s_poly_bufs(out);
                s_bump(PYBS_FAM_VKERNEL_POLY);
                if (leanqbe_brep_vk_from_xform_out(&xout, &in->hdr, &ib, &ob, &out->hdr) == BREP_OK) {
                    if (in->hdr.n_shells > 1ULL) {
                        for (uint64_t cp = 0; cp < mul; cp++) {
                            for (uint64_t f = 0; f < nf; f++) {
                                out->surfs[out->faces[cp * nf + f].surf_id].tag0 =
                                    cp * in->hdr.n_shells + in->surfs[in->faces[f].surf_id].tag0;
                            }
                        }
                    }
                    out->hdr.scale_den = in->hdr.scale_den;
                    ok = s_poly_check_wf(out);
                }
            }
        }
    }
    free(xvi); free(xpi); free(xhi); free(xvo); free(xpo); free(xho);
    if (!ok) s_poly_free_arrays(out);
    return ok;
}


#endif /* PYBREP_BRIDGE_STRICT_POLY_INC */
