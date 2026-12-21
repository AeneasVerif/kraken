/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Curved analytic solid & Boolean preset builders for `pybrep_bridge_strict.c`.
 * Drives ONLY kernel-verified x86-64 objects:
 *   VKernelCurvedSsi, QuadricCsgProd, AnalyticTotal, VKernelAnalyticBool, StepExportV3.
 */
#ifndef PYBREP_BRIDGE_STRICT_ANALYTIC_INC
#define PYBREP_BRIDGE_STRICT_ANALYTIC_INC

#define PYBS_A_MAX_VERTS  128u
#define PYBS_A_MAX_SURFS  32u
#define PYBS_A_MAX_EDGES  128u
#define PYBS_A_MAX_HES    256u
#define PYBS_A_MAX_LOOPS  64u
#define PYBS_A_MAX_FACES  64u
#define PYBS_A_MAX_SHELLS 8u
#define PYBS_A_MAX_SOLIDS 4u

typedef struct {
    BrepVkabStepVert   verts[PYBS_A_MAX_VERTS];
    uint32_t           n_verts;
    BrepVkabSurf       surfs[PYBS_A_MAX_SURFS];
    uint32_t           n_surfs;
    BrepVkabStepEdge   edges[PYBS_A_MAX_EDGES];
    uint32_t           n_edges;
    BrepVkabStepHe     hes[PYBS_A_MAX_HES];
    uint32_t           n_hes;
    BrepVkabStepLoop   loops[PYBS_A_MAX_LOOPS];
    uint32_t           n_loops;
    BrepVkabFace       faces[PYBS_A_MAX_FACES];
    uint32_t           n_faces;
    BrepVkabStepShell  shells[PYBS_A_MAX_SHELLS];
    uint32_t           n_shells;
    BrepVkabStepSolid  solids[PYBS_A_MAX_SOLIDS];
    uint32_t           n_solids;
    uint64_t           coord_scale;
    double             exact_vol;
    double             bbox[6];
    int32_t            genus;
    int32_t            euler_chi;
    /* CSG solid descriptor for point-in-solid queries (up to 16 nodes) */
    BrepVkabSurf       csg_surfs[16];
    uint64_t           csg_n_surfs;
    BrepVkabCsgNode    csg_nodes[32];
    uint64_t           csg_n_nodes;
    uint32_t           preset_tag;
    int64_t            p0, p1, p2;
    int64_t            csg_scale;
} PybsAnalyticShell;

static inline int64_t s_s6(double v) { return (int64_t)llround(v * 1000000.0); }
static inline uint64_t s_u6(double v) { return (uint64_t)llround(v * 1000000.0); }

static BrepVkabStepVec3 s_av3(int64_t x, int64_t y, int64_t z) {
    BrepVkabStepVec3 v = { x, y, z };
    return v;
}

static BrepVkabStepFrame s_afr(BrepVkabStepVec3 o, BrepVkabStepVec3 ax, BrepVkabStepVec3 ref) {
    BrepVkabStepFrame f = { o, ax, ref };
    return f;
}

static BrepVkabSurf s_asurf_mk(uint32_t id, uint32_t kind, uint64_t sc,
                               int64_t cx, int64_t cy, int64_t cz,
                               int64_t ux, int64_t uy, int64_t uz,
                               int64_t vx, int64_t vy, int64_t vz,
                               int64_t wx, int64_t wy, int64_t wz,
                               int64_t r1, int64_t r2) {
    BrepVkabSurf su;
    su.surf_id = id; su.kind = kind; su.frame_scale = sc;
    su.cx = cx; su.cy = cy; su.cz = cz;
    su.ux = ux; su.uy = uy; su.uz = uz;
    su.vx = vx; su.vy = vy; su.vz = vz;
    su.wx = wx; su.wy = wy; su.wz = wz;
    su.r1 = r1; su.r2 = r2;
    return su;
}

static uint32_t s_a_surf(PybsAnalyticShell *a, uint32_t kind, uint64_t sc,
                         int64_t cx, int64_t cy, int64_t cz,
                         int64_t ux, int64_t uy, int64_t uz,
                         int64_t vx, int64_t vy, int64_t vz,
                         int64_t wx, int64_t wy, int64_t wz,
                         int64_t r1, int64_t r2) {
    uint32_t id = a->n_surfs++;
    a->surfs[id] = s_asurf_mk(id, kind, sc, cx, cy, cz, ux, uy, uz, vx, vy, vz, wx, wy, wz, r1, r2);
    return id;
}

static uint32_t s_a_vert(PybsAnalyticShell *a, int64_t x_s, int64_t y_s, int64_t z_s) {
    uint32_t id = a->n_verts++;
    a->verts[id].geom_vert_id = id;
    a->verts[id].pt = s_av3(x_s, y_s, z_s);
    return id;
}

static uint32_t s_a_edge_line(PybsAnalyticShell *a, uint32_t vs, uint32_t ve, uint64_t p0_s) {
    uint32_t id = a->n_edges++;
    BrepVkabStepEdge *e = &a->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_VKAB_CURVE_LINE;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    int64_t dx = a->verts[ve].pt.x_s - a->verts[vs].pt.x_s;
    int64_t dy = a->verts[ve].pt.y_s - a->verts[vs].pt.y_s;
    int64_t dz = a->verts[ve].pt.z_s - a->verts[vs].pt.z_s;
    int64_t m = llabs(dx);
    if (llabs(dy) > m) m = llabs(dy);
    if (llabs(dz) > m) m = llabs(dz);
    while (m > BREP_VKAB_STEP_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; m /= 2; }
    e->frame.orig = a->verts[vs].pt;
    e->frame.ax = s_av3(dx, dy, dz);
    e->param0_s = p0_s;
    return id;
}

static uint32_t s_a_edge_circle(PybsAnalyticShell *a, uint32_t vs, uint32_t ve,
                                BrepVkabStepFrame fr, uint64_t rad_s) {
    uint32_t id = a->n_edges++;
    BrepVkabStepEdge *e = &a->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_VKAB_CURVE_CIRCLE;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    e->frame = fr;
    e->param0_s = rad_s;
    return id;
}

static uint32_t s_a_edge_ellipse(PybsAnalyticShell *a, uint32_t vs, uint32_t ve,
                                 BrepVkabStepFrame fr, uint64_t a_s, uint64_t b_s) {
    uint32_t id = a->n_edges++;
    BrepVkabStepEdge *e = &a->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_VKAB_CURVE_ELLIPSE;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    e->frame = fr;
    e->param0_s = a_s;
    e->param1_s = b_s;
    return id;
}

static uint32_t s_a_begin_solid(PybsAnalyticShell *a) {
    uint32_t sid = a->n_solids++;
    a->solids[sid].solid_id = sid;
    a->solids[sid].shell_start = a->n_shells;
    a->solids[sid].shell_cnt = 0u;
    a->solids[sid].pad = 0u;
    return sid;
}

static uint32_t s_a_begin_shell(PybsAnalyticShell *a, uint32_t is_void) {
    uint32_t sol_id = a->n_solids - 1u;
    uint32_t sh_id = a->n_shells++;
    a->shells[sh_id].shell_id = sh_id;
    a->shells[sh_id].solid_id = sol_id;
    a->shells[sh_id].is_void = is_void;
    a->shells[sh_id].face_start = a->n_faces;
    a->shells[sh_id].face_cnt = 0u;
    a->shells[sh_id].pad0 = 0u;
    a->shells[sh_id].pad1 = 0ULL;
    a->solids[sol_id].shell_cnt++;
    return sh_id;
}

static uint32_t s_a_add_face(PybsAnalyticShell *a, uint32_t surf_id, uint32_t orient,
                             uint64_t cone_r_s, uint64_t cone_semi_s,
                             const int *signed_edges, uint32_t n_se) {
    uint32_t sh_id = a->n_shells - 1u;
    uint32_t fid = a->n_faces++;
    uint32_t lid = a->n_loops++;
    BrepVkabFace *fc = &a->faces[fid];
    fc->face_id = fid;
    fc->shell_id = sh_id;
    fc->surf_id = surf_id;
    fc->orient = orient;
    fc->loop_start = lid;
    fc->loop_cnt = 1u;
    fc->cone_r_orig_s = cone_r_s;
    fc->cone_semi_s = cone_semi_s;
    a->shells[sh_id].face_cnt++;

    uint32_t he_st = a->n_hes;
    a->loops[lid].he_start = he_st;
    a->loops[lid].he_cnt = n_se;
    a->loops[lid].is_outer = 1u;
    a->loops[lid].face_id = fid;
    for (uint32_t k = 0u; k < n_se; k++) {
        uint32_t hid = a->n_hes++;
        int se = signed_edges[k];
        uint32_t eid = (uint32_t)((se > 0 ? se : -se) - 1);
        uint32_t sense = (se > 0) ? 1u : 0u;
        BrepVkabStepHe *h = &a->hes[hid];
        h->geom_edge_id = eid;
        h->sense = sense;
        h->loop_id = lid;
        h->twin = 0xFFFFFFFFu;
        h->next = he_st + ((k + 1u < n_se) ? (k + 1u) : 0u);
        h->prev = he_st + ((k == 0u) ? (n_se - 1u) : (k - 1u));
        h->shell_id = sh_id;
        h->pad = 0u;
        if (sense == 1u) a->edges[eid].he_pos = hid;
        else a->edges[eid].he_neg = hid;
    }
    return fid;
}

static void s_a_finish_twins(PybsAnalyticShell *a) {
    for (uint32_t e = 0u; e < a->n_edges; e++) {
        uint32_t hp = a->edges[e].he_pos;
        uint32_t hn = a->edges[e].he_neg;
        if (hp < a->n_hes && hn < a->n_hes) {
            a->hes[hp].twin = hn;
            a->hes[hn].twin = hp;
        }
    }
}

static void s_a_make_hdr_bufs(const PybsAnalyticShell *a, BrepVkabShellHdr *hdr,
                              BrepVkabShellBufs *bufs) {
    memset(hdr, 0, sizeof(*hdr));
    hdr->n_verts = a->n_verts;
    hdr->n_surfs = a->n_surfs;
    hdr->n_edges = a->n_edges;
    hdr->n_hes = a->n_hes;
    hdr->n_loops = a->n_loops;
    hdr->n_faces = a->n_faces;
    hdr->n_shells = a->n_shells;
    hdr->n_solids = a->n_solids;
    hdr->coord_scale = a->coord_scale;

    memset(bufs, 0, sizeof(*bufs));
    bufs->verts = a->verts;   bufs->verts_cap = PYBS_A_MAX_VERTS;
    bufs->surfs = a->surfs;   bufs->surfs_cap = PYBS_A_MAX_SURFS;
    bufs->edges = a->edges;   bufs->edges_cap = PYBS_A_MAX_EDGES;
    bufs->hes = a->hes;       bufs->hes_cap = PYBS_A_MAX_HES;
    bufs->loops = a->loops;   bufs->loops_cap = PYBS_A_MAX_LOOPS;
    bufs->faces = a->faces;   bufs->faces_cap = PYBS_A_MAX_FACES;
    bufs->shells = a->shells; bufs->shells_cap = PYBS_A_MAX_SHELLS;
    bufs->solids = a->solids; bufs->solids_cap = PYBS_A_MAX_SOLIDS;
}

static void s_a_append_box(PybsAnalyticShell *a, int64_t x0, int64_t y0, int64_t z0,
                           int64_t x1, int64_t y1, int64_t z1, uint32_t is_void) {
    s_a_begin_shell(a, is_void);
    int64_t sc = (int64_t)a->coord_scale;
    uint32_t v0 = s_a_vert(a, x0*sc, y0*sc, z0*sc), v1 = s_a_vert(a, x1*sc, y0*sc, z0*sc);
    uint32_t v2 = s_a_vert(a, x1*sc, y1*sc, z0*sc), v3 = s_a_vert(a, x0*sc, y1*sc, z0*sc);
    uint32_t v4 = s_a_vert(a, x0*sc, y0*sc, z1*sc), v5 = s_a_vert(a, x1*sc, y0*sc, z1*sc);
    uint32_t v6 = s_a_vert(a, x1*sc, y1*sc, z1*sc), v7 = s_a_vert(a, x0*sc, y1*sc, z1*sc);
    uint32_t e0  = s_a_edge_line(a, v0, v1, (uint64_t)sc), e1  = s_a_edge_line(a, v1, v2, (uint64_t)sc);
    uint32_t e2  = s_a_edge_line(a, v2, v3, (uint64_t)sc), e3  = s_a_edge_line(a, v3, v0, (uint64_t)sc);
    uint32_t e4  = s_a_edge_line(a, v4, v5, (uint64_t)sc), e5  = s_a_edge_line(a, v5, v6, (uint64_t)sc);
    uint32_t e6  = s_a_edge_line(a, v6, v7, (uint64_t)sc), e7  = s_a_edge_line(a, v7, v4, (uint64_t)sc);
    uint32_t e8  = s_a_edge_line(a, v0, v4, (uint64_t)sc), e9  = s_a_edge_line(a, v1, v5, (uint64_t)sc);
    uint32_t e10 = s_a_edge_line(a, v2, v6, (uint64_t)sc), e11 = s_a_edge_line(a, v3, v7, (uint64_t)sc);

    uint32_t sb = s_a_surf(a, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z0,  1,0,0, 0,-1,0,  0,0,-1, 0,0);
    uint32_t st = s_a_surf(a, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z1,  1,0,0, 0, 1,0,  0,0, 1, 0,0);
    uint32_t sf = s_a_surf(a, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z0,  1,0,0, 0, 0,1,  0,-1,0, 0,0);
    uint32_t sk = s_a_surf(a, BREP_VKAB_SURF_PLANE, 1ULL, x0,y1,z0, -1,0,0, 0, 0,1,  0, 1,0, 0,0);
    uint32_t sl = s_a_surf(a, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z0,  0,-1,0,0, 0,1, -1, 0,0, 0,0);
    uint32_t sr = s_a_surf(a, BREP_VKAB_SURF_PLANE, 1ULL, x1,y0,z0,  0, 1,0,0, 0,1,  1, 0,0, 0,0);

    int lb[4] = { -(int)(e3+1), -(int)(e2+1), -(int)(e1+1), -(int)(e0+1) };
    int lt[4] = {  (int)(e4+1),  (int)(e5+1),  (int)(e6+1),  (int)(e7+1) };
    int lf[4] = {  (int)(e0+1),  (int)(e9+1), -(int)(e4+1), -(int)(e8+1) };
    int lk[4] = {  (int)(e2+1),  (int)(e11+1),-(int)(e6+1), -(int)(e10+1)};
    int ll[4] = {  (int)(e3+1),  (int)(e8+1), -(int)(e7+1), -(int)(e11+1)};
    int lr[4] = {  (int)(e1+1),  (int)(e10+1),-(int)(e5+1), -(int)(e9+1) };

    s_a_add_face(a, sb, 1u, 0ULL, 0ULL, lb, 4u);
    s_a_add_face(a, st, 1u, 0ULL, 0ULL, lt, 4u);
    s_a_add_face(a, sf, 1u, 0ULL, 0ULL, lf, 4u);
    s_a_add_face(a, sk, 1u, 0ULL, 0ULL, lk, 4u);
    s_a_add_face(a, sl, 1u, 0ULL, 0ULL, ll, 4u);
    s_a_add_face(a, sr, 1u, 0ULL, 0ULL, lr, 4u);
}

static void s_a_append_sphere(PybsAnalyticShell *a, int64_t cx, int64_t cy, int64_t cz,
                              int64_t R_int, uint32_t is_void) {
    s_a_begin_shell(a, is_void);
    int64_t sc = (int64_t)a->coord_scale;
    int64_t R = R_int * sc, ox = cx * sc, oy = cy * sc, oz = cz * sc;
    uint32_t sp = s_a_surf(a, BREP_VKAB_SURF_SPHERE, 1ULL, cx,cy,cz, 1,0,0, 0,1,0, 0,0,1, R_int, 0);
    uint32_t vpx = s_a_vert(a, ox+R, oy, oz), vpy = s_a_vert(a, ox, oy+R, oz);
    uint32_t vnx = s_a_vert(a, ox-R, oy, oz), vny = s_a_vert(a, ox, oy-R, oz);
    uint32_t vpz = s_a_vert(a, ox, oy, oz+R), vnz = s_a_vert(a, ox, oy, oz-R);
    BrepVkabStepVec3 o = s_av3(ox, oy, oz);
    BrepVkabStepFrame feq = s_afr(o, s_av3(0, 0, sc),  s_av3(sc, 0, 0));
    BrepVkabStepFrame fpx = s_afr(o, s_av3(0, -sc, 0), s_av3(sc, 0, 0));
    BrepVkabStepFrame fpy = s_afr(o, s_av3(sc, 0, 0),  s_av3(0, sc, 0));
    BrepVkabStepFrame fnx = s_afr(o, s_av3(0, sc, 0),  s_av3(-sc, 0, 0));
    BrepVkabStepFrame fny = s_afr(o, s_av3(-sc, 0, 0), s_av3(0, -sc, 0));
    uint32_t eq[4] = {
        s_a_edge_circle(a, vpx, vpy, feq, (uint64_t)R),
        s_a_edge_circle(a, vpy, vnx, feq, (uint64_t)R),
        s_a_edge_circle(a, vnx, vny, feq, (uint64_t)R),
        s_a_edge_circle(a, vny, vpx, feq, (uint64_t)R)
    };
    uint32_t mu[4] = {
        s_a_edge_circle(a, vpx, vpz, fpx, (uint64_t)R),
        s_a_edge_circle(a, vpy, vpz, fpy, (uint64_t)R),
        s_a_edge_circle(a, vnx, vpz, fnx, (uint64_t)R),
        s_a_edge_circle(a, vny, vpz, fny, (uint64_t)R)
    };
    uint32_t ml[4] = {
        s_a_edge_circle(a, vnz, vpx, fpx, (uint64_t)R),
        s_a_edge_circle(a, vnz, vpy, fpy, (uint64_t)R),
        s_a_edge_circle(a, vnz, vnx, fnx, (uint64_t)R),
        s_a_edge_circle(a, vnz, vny, fny, (uint64_t)R)
    };
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lu[3] = { (int)(eq[i]+1), (int)(mu[j]+1), -(int)(mu[i]+1) };
        s_a_add_face(a, sp, 1u, 0ULL, 0ULL, lu, 3u);
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int ll[3] = { -(int)(eq[i]+1), -(int)(ml[i]+1), (int)(ml[j]+1) };
        s_a_add_face(a, sp, 1u, 0ULL, 0ULL, ll, 3u);
    }
}

static void s_a_append_cyl_z(PybsAnalyticShell *a, int64_t cx, int64_t cy,
                             int64_t z0, int64_t z1, int64_t R_int) {
    s_a_begin_shell(a, 0u);
    int64_t sc = (int64_t)a->coord_scale;
    int64_t ox = cx * sc, oy = cy * sc, bz0 = z0 * sc, bz1 = z1 * sc, R = R_int * sc;
    uint32_t s_bot = s_a_surf(a, BREP_VKAB_SURF_PLANE,    1ULL, cx,cy,z0, 1,0,0, 0,-1,0, 0,0,-1, 0, 0);
    uint32_t s_top = s_a_surf(a, BREP_VKAB_SURF_PLANE,    1ULL, cx,cy,z1, 1,0,0, 0, 1,0, 0,0, 1, 0, 0);
    uint32_t s_cyl = s_a_surf(a, BREP_VKAB_SURF_CYLINDER, 1ULL, cx,cy,z0, 1,0,0, 0, 1,0, 0,0, 1, R_int, 0);
    uint32_t vb0 = s_a_vert(a, ox+R, oy, bz0), vb1 = s_a_vert(a, ox-R, oy, bz0);
    uint32_t vt0 = s_a_vert(a, ox+R, oy, bz1), vt1 = s_a_vert(a, ox-R, oy, bz1);
    BrepVkabStepFrame fb = s_afr(s_av3(ox,oy,bz0), s_av3(0,0,sc), s_av3(sc,0,0));
    BrepVkabStepFrame ft = s_afr(s_av3(ox,oy,bz1), s_av3(0,0,sc), s_av3(sc,0,0));
    uint32_t eb0 = s_a_edge_circle(a, vb0, vb1, fb, (uint64_t)R);
    uint32_t eb1 = s_a_edge_circle(a, vb1, vb0, fb, (uint64_t)R);
    uint32_t et0 = s_a_edge_circle(a, vt0, vt1, ft, (uint64_t)R);
    uint32_t et1 = s_a_edge_circle(a, vt1, vt0, ft, (uint64_t)R);
    uint32_t ec0 = s_a_edge_line(a, vb0, vt0, (uint64_t)sc);
    uint32_t ec1 = s_a_edge_line(a, vb1, vt1, (uint64_t)sc);
    int lb[2]  = { -(int)(eb1+1), -(int)(eb0+1) };
    int lt[2]  = {  (int)(et0+1),  (int)(et1+1) };
    int lc0[4] = {  (int)(eb0+1),  (int)(ec1+1), -(int)(et0+1), -(int)(ec0+1) };
    int lc1[4] = {  (int)(eb1+1),  (int)(ec0+1), -(int)(et1+1), -(int)(ec1+1) };
    s_a_add_face(a, s_bot, 1u, 0ULL, 0ULL, lb,  2u);
    s_a_add_face(a, s_top, 1u, 0ULL, 0ULL, lt,  2u);
    s_a_add_face(a, s_cyl, 1u, 0ULL, 0ULL, lc0, 4u);
    s_a_add_face(a, s_cyl, 1u, 0ULL, 0ULL, lc1, 4u);
}

static int s_a_build_steinmetz(PybsAnalyticShell *a, int64_t R_int) {
    if (R_int < 2 || R_int > 4000) return 0;
    memset(a, 0, sizeof(*a));
    a->coord_scale = 1000000ULL;
    a->preset_tag = 1u;
    a->p0 = R_int;
    s_a_begin_solid(a);
    s_a_begin_shell(a, 0u);
    uint32_t scx_p = s_a_surf(a, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  0,-1,0, 0,0,-1, 1,0,0, R_int, 0);
    uint32_t scx_m = s_a_surf(a, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  0, 1,0, 0,0, 1, 1,0,0, R_int, 0);
    uint32_t scy_p = s_a_surf(a, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, -1, 0,0, 0,0, 1, 0,1,0, R_int, 0);
    uint32_t scy_m = s_a_surf(a, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  1, 0,0, 0,0,-1, 0,1,0, R_int, 0);

    int64_t R = s_s6((double)R_int), U = s_s6(1.0);
    uint64_t A_ell = s_u6((double)R_int * sqrt(2.0)), B_ell = (uint64_t)R;
    static const double cs[20] = {
         1.00, 0.96, 0.80, 0.60, 0.28, 0.00, -0.28, -0.60, -0.80, -0.96,
        -1.00,-0.96,-0.80,-0.60,-0.28, 0.00,  0.28,  0.60,  0.80,  0.96
    };
    static const double sn[20] = {
         0.00, 0.28, 0.60, 0.80, 0.96, 1.00,  0.96,  0.80,  0.60,  0.28,
         0.00,-0.28,-0.60,-0.80,-0.96,-1.00, -0.96, -0.80, -0.60, -0.28
    };
    uint32_t v_top = s_a_vert(a, 0, 0, R), v_bot = s_a_vert(a, 0, 0, -R);
    uint32_t vpp[20], vpm[20];
    for (int k = 0; k < 20; k++) {
        if (k == 5) { vpp[k] = v_top; vpm[k] = v_top; }
        else if (k == 15) { vpp[k] = v_bot; vpm[k] = v_bot; }
        else {
            int64_t xc = s_s6((double)R_int * cs[k]), zc = s_s6((double)R_int * sn[k]);
            vpp[k] = s_a_vert(a, xc,  xc, zc);
            vpm[k] = s_a_vert(a, xc, -xc, zc);
        }
    }
    BrepVkabStepFrame fe_pp = s_afr(s_av3(0,0,0), s_av3( U,-U,0), s_av3(U, U,0));
    BrepVkabStepFrame fe_pm = s_afr(s_av3(0,0,0), s_av3(-U,-U,0), s_av3(U,-U,0));
    uint32_t epp[20], epm[20];
    for (int k = 0; k < 20; k++) {
        epp[k] = s_a_edge_ellipse(a, vpp[k], vpp[(k+1)%20], fe_pp, A_ell, B_ell);
        epm[k] = s_a_edge_ellipse(a, vpm[k], vpm[(k+1)%20], fe_pm, A_ell, B_ell);
    }
    int l_cxp[20], l_cxm[20], l_cyp[20], l_cym[20];
    for (int i = 0; i < 10; i++) {
        l_cxp[i]    =  (int)(epm[5 + i] + 1);
        l_cxp[10+i] =  (int)(epp[(15 + i) % 20] + 1);
        l_cxm[i]    = -(int)(epm[(4 - i + 20) % 20] + 1);
        l_cxm[10+i] = -(int)(epp[14 - i] + 1);
        l_cyp[i]    = -(int)(epp[(4 - i + 20) % 20] + 1);
        l_cyp[10+i] =  (int)(epm[(15 + i) % 20] + 1);
        l_cym[i]    =  (int)(epp[5 + i] + 1);
        l_cym[10+i] = -(int)(epm[14 - i] + 1);
    }
    s_a_add_face(a, scx_p, 1u, 0ULL, 0ULL, l_cxp, 20u);
    s_a_add_face(a, scx_m, 1u, 0ULL, 0ULL, l_cxm, 20u);
    s_a_add_face(a, scy_p, 1u, 0ULL, 0ULL, l_cyp, 20u);
    s_a_add_face(a, scy_m, 1u, 0ULL, 0ULL, l_cym, 20u);
    s_a_finish_twins(a);

    a->csg_surfs[0] = s_asurf_mk(0u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, R_int, 0);
    a->csg_surfs[1] = s_asurf_mk(1u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, R_int, 0);
    a->csg_n_surfs = 2ULL;
    a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -R_int-2, R_int+2, 0ULL, 0ULL };
    a->csg_nodes[1] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 1ULL, 0ULL, 1ULL, -R_int-2, R_int+2, 0ULL, 0ULL };
    a->csg_nodes[2] = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 0ULL, 1ULL, 0ULL, 0, 0, 0ULL, 0ULL };
    a->csg_n_nodes = 3ULL;
    a->exact_vol = (16.0 / 3.0) * (double)R_int * (double)R_int * (double)R_int;
    double rd = (double)R_int;
    a->bbox[0] = -rd; a->bbox[1] = -rd; a->bbox[2] = -rd;
    a->bbox[3] =  rd; a->bbox[4] =  rd; a->bbox[5] =  rd;
    a->euler_chi = 2; a->genus = 0;
    return 1;
}

static int s_a_build_torus_sphere_diff(PybsAnalyticShell *a) {
    static const double kPi = 3.14159265358979323846;
    memset(a, 0, sizeof(*a));
    a->coord_scale = 1000000ULL;
    a->preset_tag = 4u;
    s_a_begin_solid(a);
    s_a_begin_shell(a, 0u);
    uint32_t s_sph = s_a_surf(a, BREP_VKAB_SURF_SPHERE, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 20, 0);
    uint32_t s_tor = s_a_surf(a, BREP_VKAB_SURF_TORUS,  1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 21, 13);
    int64_t U = s_s6(1.0), R_s = s_s6(20.0), R_m = s_s6(21.0), r_m = s_s6(13.0);
    int64_t rho = s_s6(16.0), zc = s_s6(12.0);
    uint32_t vpz = s_a_vert(a, 0,0,R_s), vnz = s_a_vert(a, 0,0,-R_s);
    uint32_t vt[4]  = { s_a_vert(a,rho,0,zc), s_a_vert(a,0,rho,zc), s_a_vert(a,-rho,0,zc), s_a_vert(a,0,-rho,zc) };
    uint32_t vbt[4] = { s_a_vert(a,rho,0,-zc),s_a_vert(a,0,rho,-zc),s_a_vert(a,-rho,0,-zc),s_a_vert(a,0,-rho,-zc) };
    BrepVkabStepFrame fct = s_afr(s_av3(0,0, zc), s_av3(0,0,U), s_av3(U,0,0));
    BrepVkabStepFrame fcb = s_afr(s_av3(0,0,-zc), s_av3(0,0,U), s_av3(U,0,0));
    BrepVkabStepFrame fms[4] = {
        s_afr(s_av3(0,0,0), s_av3(0,-U,0), s_av3( U,0,0)),
        s_afr(s_av3(0,0,0), s_av3(U, 0,0), s_av3( 0,U,0)),
        s_afr(s_av3(0,0,0), s_av3(0, U,0), s_av3(-U,0,0)),
        s_afr(s_av3(0,0,0), s_av3(-U,0,0), s_av3( 0,-U,0))
    };
    BrepVkabStepFrame fmt[4] = {
        s_afr(s_av3( R_m,0,0), s_av3(0,-U,0), s_av3( U,0,0)),
        s_afr(s_av3( 0,R_m,0), s_av3(U, 0,0), s_av3( 0,U,0)),
        s_afr(s_av3(-R_m,0,0), s_av3(0, U,0), s_av3(-U,0,0)),
        s_afr(s_av3( 0,-R_m,0),s_av3(-U,0,0), s_av3( 0,-U,0))
    };
    uint32_t ct[4], cb[4], mut[4], mlb[4], tm[4];
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        ct[i]  = s_a_edge_circle(a, vt[i],  vt[j],  fct,    (uint64_t)rho);
        cb[i]  = s_a_edge_circle(a, vbt[i], vbt[j], fcb,    (uint64_t)rho);
        mut[i] = s_a_edge_circle(a, vt[i],  vpz,    fms[i], (uint64_t)R_s);
        mlb[i] = s_a_edge_circle(a, vnz,    vbt[i], fms[i], (uint64_t)R_s);
        tm[i]  = s_a_edge_circle(a, vt[i],  vbt[i], fmt[i], (uint64_t)r_m);
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lt[3] = { (int)(ct[i]+1), (int)(mut[j]+1), -(int)(mut[i]+1) };
        s_a_add_face(a, s_sph, 1u, 0ULL, 0ULL, lt, 3u);
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lb[3] = { -(int)(cb[i]+1), -(int)(mlb[i]+1), (int)(mlb[j]+1) };
        s_a_add_face(a, s_sph, 1u, 0ULL, 0ULL, lb, 3u);
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lw[4] = { (int)(cb[i]+1), -(int)(tm[j]+1), -(int)(ct[i]+1), (int)(tm[i]+1) };
        s_a_add_face(a, s_tor, 0u, 0ULL, 0ULL, lw, 4u);
    }
    s_a_finish_twins(a);
    a->csg_surfs[0] = a->surfs[s_sph];
    a->csg_surfs[1] = a->surfs[s_tor];
    a->csg_n_surfs = 2ULL;
    a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0,0,0,0 };
    a->csg_nodes[1] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 1ULL, 0ULL, 0ULL, 0,0,0,0 };
    a->csg_nodes[2] = (BrepVkabCsgNode){ BREP_VKAB_CSG_DIFF, 0ULL, 1ULL, 0ULL, 0,0,0,0 };
    a->csg_n_nodes = 3ULL;
    double v_inter = 2.0 * kPi * (3549.0 * asin(12.0 / 13.0) - 1260.0);
    a->exact_vol = (4.0 / 3.0) * kPi * 8000.0 - v_inter;
    a->bbox[0] = -16.0; a->bbox[1] = -16.0; a->bbox[2] = -20.0;
    a->bbox[3] =  16.0; a->bbox[4] =  16.0; a->bbox[5] =  20.0;
    a->euler_chi = 2; a->genus = 0;
    return 1;
}

static int s_a_build_cone_cyl_inter(PybsAnalyticShell *a, int64_t R_cyl, int64_t z_mid, int64_t z_top) {
    static const double kPi = 3.14159265358979323846;
    if (R_cyl < 3 || z_mid < 1 || z_top <= z_mid) return 0;
    int64_t dh = z_top - z_mid;
    int64_t r_top = R_cyl - dh;
    if (r_top < 1 || z_top > 2000 || R_cyl > 2000) return 0;
    memset(a, 0, sizeof(*a));
    a->coord_scale = 1000000ULL;
    a->preset_tag = 5u;
    a->p0 = R_cyl; a->p1 = z_mid; a->p2 = z_top;
    s_a_begin_solid(a);
    s_a_begin_shell(a, 0u);
    int64_t U = s_s6(1.0), R6 = s_s6((double)R_cyl), R1 = s_s6((double)r_top);
    int64_t Z4 = s_s6((double)z_mid), Z9 = s_s6((double)z_top);
    uint64_t ang45 = s_u6(kPi / 4.0);
    uint32_t sb = s_a_surf(a, BREP_VKAB_SURF_PLANE,    1ULL, 0,0,0,     1,0,0, 0,-1,0, 0,0,-1, 0, 0);
    uint32_t st = s_a_surf(a, BREP_VKAB_SURF_PLANE,    1ULL, 0,0,z_top, 1,0,0, 0, 1,0, 0,0, 1, 0, 0);
    uint32_t sc = s_a_surf(a, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,     1,0,0, 0, 1,0, 0,0, 1, R_cyl, 0);
    uint32_t sk = s_a_surf(a, BREP_VKAB_SURF_CONE,     1ULL, 0,0,z_top, 1,0,0, 0,-1,0, 0,0,-1, 1, 1);
    uint32_t vb0 = s_a_vert(a, R6,0,0),  vb1 = s_a_vert(a,-R6,0,0);
    uint32_t vm0 = s_a_vert(a, R6,0,Z4), vm1 = s_a_vert(a,-R6,0,Z4);
    uint32_t vt0 = s_a_vert(a, R1,0,Z9), vt1 = s_a_vert(a,-R1,0,Z9);
    BrepVkabStepFrame fb = s_afr(s_av3(0,0,0),  s_av3(0,0,U), s_av3(U,0,0));
    BrepVkabStepFrame fm = s_afr(s_av3(0,0,Z4), s_av3(0,0,U), s_av3(U,0,0));
    BrepVkabStepFrame ft = s_afr(s_av3(0,0,Z9), s_av3(0,0,U), s_av3(U,0,0));
    uint32_t eb0 = s_a_edge_circle(a, vb0, vb1, fb, (uint64_t)R6);
    uint32_t eb1 = s_a_edge_circle(a, vb1, vb0, fb, (uint64_t)R6);
    uint32_t em0 = s_a_edge_circle(a, vm0, vm1, fm, (uint64_t)R6);
    uint32_t em1 = s_a_edge_circle(a, vm1, vm0, fm, (uint64_t)R6);
    uint32_t et0 = s_a_edge_circle(a, vt0, vt1, ft, (uint64_t)R1);
    uint32_t et1 = s_a_edge_circle(a, vt1, vt0, ft, (uint64_t)R1);
    uint32_t ec0 = s_a_edge_line(a, vb0, vm0, (uint64_t)U);
    uint32_t ec1 = s_a_edge_line(a, vb1, vm1, (uint64_t)U);
    uint32_t ek0 = s_a_edge_line(a, vm0, vt0, (uint64_t)U);
    uint32_t ek1 = s_a_edge_line(a, vm1, vt1, (uint64_t)U);
    int lb[2] = { -(int)(eb1+1), -(int)(eb0+1) };
    int lt[2] = {  (int)(et0+1),  (int)(et1+1) };
    int lcy0[4] = { (int)(eb0+1), (int)(ec1+1), -(int)(em0+1), -(int)(ec0+1) };
    int lcy1[4] = { (int)(eb1+1), (int)(ec0+1), -(int)(em1+1), -(int)(ec1+1) };
    int lco0[4] = { (int)(em0+1), (int)(ek1+1), -(int)(et0+1), -(int)(ek0+1) };
    int lco1[4] = { (int)(em1+1), (int)(ek0+1), -(int)(et1+1), -(int)(ek1+1) };
    s_a_add_face(a, sb, 1u, 0ULL, 0ULL, lb, 2u);
    s_a_add_face(a, st, 1u, 0ULL, 0ULL, lt, 2u);
    s_a_add_face(a, sc, 1u, 0ULL, 0ULL, lcy0, 4u);
    s_a_add_face(a, sc, 1u, 0ULL, 0ULL, lcy1, 4u);
    s_a_add_face(a, sk, 1u, (uint64_t)R1, ang45, lco0, 4u);
    s_a_add_face(a, sk, 1u, (uint64_t)R1, ang45, lco1, 4u);
    s_a_finish_twins(a);

    a->csg_surfs[0] = s_asurf_mk(0u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0, 0, 0,             1,0,0, 0, 1,0, 0,0, 1, R_cyl, 0);
    a->csg_surfs[1] = s_asurf_mk(1u, BREP_VKAB_SURF_CONE,     1ULL, 0, 0, z_mid + R_cyl, 1,0,0, 0,-1,0, 0,0,-1, 1,     1);
    a->csg_n_surfs = 2ULL;
    a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, 0LL, z_top,         0ULL, 0ULL };
    a->csg_nodes[1] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 1ULL, 0ULL, 1ULL, 0LL, z_mid + R_cyl, 0ULL, 0ULL };
    a->csg_nodes[2] = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 0ULL, 1ULL, 0ULL, 0LL, 0LL,          0ULL, 0ULL };
    a->csg_n_nodes = 3ULL;
    a->csg_scale = 1LL;

    a->exact_vol = kPi * (double)(R_cyl * R_cyl) * (double)z_mid
                 + (kPi * (double)dh / 3.0) * (double)(R_cyl*R_cyl + R_cyl*r_top + r_top*r_top);
    a->bbox[0] = -(double)R_cyl; a->bbox[1] = -(double)R_cyl; a->bbox[2] = 0.0;
    a->bbox[3] =  (double)R_cyl; a->bbox[4] =  (double)R_cyl; a->bbox[5] = (double)z_top;
    a->euler_chi = 2; a->genus = 0;
    return 1;
}

static int s_a_build_oblique_ellipse(PybsAnalyticShell *a) {
    static const double kPi = 3.14159265358979323846;
    static const double cs12[12] = { 1.0, 0.8, 0.6, 0.0,-0.6,-0.8,-1.0,-0.8,-0.6, 0.0, 0.6, 0.8 };
    static const double sn12[12] = { 0.0, 0.6, 0.8, 1.0, 0.8, 0.6, 0.0,-0.6,-0.8,-1.0,-0.8,-0.6 };
    const double Re = 4.8, Ae = 1.4, Z0 = 10.0;
    memset(a, 0, sizeof(*a));
    a->coord_scale = 100000ULL;
    a->preset_tag = 6u;
    s_a_begin_solid(a);
    s_a_begin_shell(a, 0u);
    int64_t U = s_s6(1.0);
    uint32_t s_bot = s_a_surf(a, BREP_VKAB_SURF_PLANE,     1ULL, 0,0,  0,  1,0,0, 0,-1,0,  0,0,-1, 0, 0);
    uint32_t s_top = s_a_surf(a, BREP_VKAB_SURF_PLANE,    25ULL, 0,0,100, 24,0,7, 0,25,0, -7,0,24, 0, 0);
    uint32_t s_cyl = s_a_surf(a, BREP_VKAB_SURF_CYLINDER,  1ULL, 0,0,  0,  1,0,0, 0, 1,0,  0,0, 1, 48, 0);
    uint32_t vb[12], vt[12], eb[12], et[12], ev[12];
    for (int i = 0; i < 12; i++) {
        vb[i] = s_a_vert(a, s_s6(Re * cs12[i]), s_s6(Re * sn12[i]), 0);
        vt[i] = s_a_vert(a, s_s6(Re * cs12[i]), s_s6(Re * sn12[i]), s_s6(Z0 + Ae * cs12[i]));
    }
    BrepVkabStepFrame fcy = s_afr(s_av3(0,0,0),      s_av3( 0,0, U), s_av3( U,0,0));
    BrepVkabStepFrame fel = s_afr(s_av3(0,0,s_s6(Z0)),s_av3(-7,0,24), s_av3(24,0,7));
    for (int i = 0; i < 12; i++) {
        int j = (i + 1) % 12;
        eb[i] = s_a_edge_circle(a, vb[i], vb[j], fcy, s_u6(Re));
        et[i] = s_a_edge_ellipse(a, vt[i], vt[j], fel, s_u6(5.0), s_u6(Re));
        ev[i] = s_a_edge_line(a, vb[i], vt[i], (uint64_t)U);
    }
    int lb12[12], lt12[12];
    for (int i = 0; i < 12; i++) { lb12[i] = -(int)(eb[11 - i] + 1); lt12[i] = (int)(et[i] + 1); }
    s_a_add_face(a, s_bot, 1u, 0ULL, 0ULL, lb12, 12u);
    s_a_add_face(a, s_top, 1u, 0ULL, 0ULL, lt12, 12u);
    for (int i = 0; i < 12; i++) {
        int j = (i + 1) % 12;
        int lw[4] = { (int)(eb[i]+1), (int)(ev[j]+1), -(int)(et[i]+1), -(int)(ev[i]+1) };
        s_a_add_face(a, s_cyl, 1u, 0ULL, 0ULL, lw, 4u);
    }
    s_a_finish_twins(a);
    /* Exact 5x-scaled integer CSG DAG: cylinder R=24/5 (slab [0,60]) ∩ oblique plane -7*X + 24*(Z-50) <= 0. */
    a->csg_surfs[0] = s_asurf_mk(0u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0, 0,  0,  1,0,0, 0, 1,0,  0,0, 1, 24, 0);
    a->csg_surfs[1] = s_asurf_mk(1u, BREP_VKAB_SURF_PLANE,   25ULL, 0, 0, 50, 24,0,7, 0,25,0, -7,0,24,  0, 0);
    a->csg_n_surfs = 2ULL;
    a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, 0LL, 60LL, 0ULL, 0ULL };
    a->csg_nodes[1] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 1ULL, 0ULL, 0ULL, 0LL,  0LL, 0ULL, 0ULL };
    a->csg_nodes[2] = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 0ULL, 1ULL, 0ULL, 0LL,  0LL, 0ULL, 0ULL };
    a->csg_n_nodes = 3ULL;
    a->csg_scale = 5LL;

    a->exact_vol = kPi * Re * Re * Z0;
    a->bbox[0] = -Re; a->bbox[1] = -Re; a->bbox[2] = 0.0;
    a->bbox[3] =  Re; a->bbox[4] =  Re; a->bbox[5] = Z0 + Ae;
    a->euler_chi = 2; a->genus = 0;
    return 1;
}

#endif /* PYBREP_BRIDGE_STRICT_ANALYTIC_INC */
