/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Verified AP214/AP242 STEP export (gated fail-closed by StepVerify --strict)
 * and display triangulation helpers for `pybrep_bridge_strict.c`.
 */
#ifndef PYBREP_BRIDGE_STRICT_STEP_INC
#define PYBREP_BRIDGE_STRICT_STEP_INC

typedef struct {
    char  *data;
    size_t len;
    size_t cap;
    int    oom;
} PybsStrBuf;

static void s_sb_init(PybsStrBuf *sb, size_t init_cap) {
    sb->data = (char *)malloc(init_cap ? init_cap : 4096u);
    sb->len = 0u;
    sb->cap = sb->data ? (init_cap ? init_cap : 4096u) : 0u;
    sb->oom = sb->data ? 0 : 1;
}

static void s_sb_free(PybsStrBuf *sb) {
    free(sb->data);
    sb->data = NULL; sb->len = 0u; sb->cap = 0u;
}

static void s_sb_reserve(PybsStrBuf *sb, size_t add) {
    if (sb->oom) return;
    if (sb->len + add + 1u <= sb->cap) return;
    size_t nc = sb->cap ? sb->cap : 4096u;
    while (nc < sb->len + add + 1u) {
        if (nc > ((size_t)-1) / 2u) { sb->oom = 1; return; }
        nc *= 2u;
    }
    char *p = (char *)realloc(sb->data, nc);
    if (!p) { sb->oom = 1; return; }
    sb->data = p;
    sb->cap = nc;
}

static void s_sb_append_bytes(PybsStrBuf *sb, const void *src, size_t n) {
    if (sb->oom || n == 0u) return;
    s_sb_reserve(sb, n);
    if (sb->oom) return;
    memcpy(sb->data + sb->len, src, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}

static void s_sb_append_str(PybsStrBuf *sb, const char *s) {
    s_sb_append_bytes(sb, s, strlen(s));
}

static void s_sb_append_u32(PybsStrBuf *sb, uint32_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%u", v);
    if (n > 0) s_sb_append_bytes(sb, tmp, (size_t)n);
}

static void s_fmt_step_real(double v, char *buf, size_t sz) {
    if (fabs(v) < 1e-15) v = 0.0;
    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp), "%.17g", v);
    if (n <= 0) { snprintf(buf, sz, "0."); return; }
    size_t len = (size_t)n;
    if (len >= sizeof(tmp)) len = sizeof(tmp) - 1u;
    size_t e_idx = len;
    int has_dot = 0;
    for (size_t i = 0; i < len; i++) {
        if (tmp[i] == ',') tmp[i] = '.';
        if (tmp[i] == 'e') tmp[i] = 'E';
        if (tmp[i] == 'E' && e_idx == len) e_idx = i;
        if (tmp[i] == '.') has_dot = 1;
    }
    size_t out = 0u;
    for (size_t i = 0; i < len && out + 1u < sz; i++) {
        if (!has_dot && i == e_idx && out + 2u < sz) buf[out++] = '.';
        buf[out++] = tmp[i];
    }
    if (!has_dot && e_idx == len && out + 1u < sz) buf[out++] = '.';
    buf[out] = '\0';
}

static double s_v3_dot(const double a[3], const double b[3]) {
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
}
static void s_v3_cross(const double a[3], const double b[3], double o[3]) {
    o[0] = a[1]*b[2] - a[2]*b[1];
    o[1] = a[2]*b[0] - a[0]*b[2];
    o[2] = a[0]*b[1] - a[1]*b[0];
}
static int s_v3_norm(const double a[3], double o[3]) {
    double l = sqrt(a[0]*a[0] + a[1]*a[1] + a[2]*a[2]);
    if (!(l > 1e-15)) return 0;
    o[0] = a[0]/l; o[1] = a[1]/l; o[2] = a[2]/l;
    return 1;
}
static void s_v3_ortho_x(const double z[3], const double hint[3], double o[3]) {
    double d = s_v3_dot(hint, z);
    double p[3] = { hint[0] - d*z[0], hint[1] - d*z[1], hint[2] - d*z[2] };
    if (s_v3_norm(p, o)) return;
    double fb[3] = { (fabs(z[0]) < 0.9) ? 1.0 : 0.0, (fabs(z[0]) < 0.9) ? 0.0 : 1.0, 0.0 };
    double c[3];
    s_v3_cross(z, fb, c);
    (void)s_v3_norm(c, o);
}

static uint32_t s_fstep_pt(PybsStrBuf *sb, uint32_t *nid, const double p[3]) {
    char sx[64], sy[64], sz[64];
    s_fmt_step_real(p[0], sx, sizeof(sx));
    s_fmt_step_real(p[1], sy, sizeof(sy));
    s_fmt_step_real(p[2], sz, sizeof(sz));
    uint32_t id = (*nid)++;
    s_sb_append_str(sb, "#"); s_sb_append_u32(sb, id);
    s_sb_append_str(sb, "=CARTESIAN_POINT('',(");
    s_sb_append_str(sb, sx); s_sb_append_str(sb, ",");
    s_sb_append_str(sb, sy); s_sb_append_str(sb, ",");
    s_sb_append_str(sb, sz); s_sb_append_str(sb, "));\n");
    return id;
}

static uint32_t s_fstep_dir(PybsStrBuf *sb, uint32_t *nid, const double d[3]) {
    char sx[64], sy[64], sz[64];
    s_fmt_step_real(d[0], sx, sizeof(sx));
    s_fmt_step_real(d[1], sy, sizeof(sy));
    s_fmt_step_real(d[2], sz, sizeof(sz));
    uint32_t id = (*nid)++;
    s_sb_append_str(sb, "#"); s_sb_append_u32(sb, id);
    s_sb_append_str(sb, "=DIRECTION('',(");
    s_sb_append_str(sb, sx); s_sb_append_str(sb, ",");
    s_sb_append_str(sb, sy); s_sb_append_str(sb, ",");
    s_sb_append_str(sb, sz); s_sb_append_str(sb, "));\n");
    return id;
}

static uint32_t s_fstep_ax2(PybsStrBuf *sb, uint32_t *nid,
                            const double o[3], const double z[3], const double x[3]) {
    uint32_t pid = s_fstep_pt(sb, nid, o);
    uint32_t zid = s_fstep_dir(sb, nid, z);
    uint32_t xid = s_fstep_dir(sb, nid, x);
    uint32_t pl = (*nid)++;
    s_sb_append_str(sb, "#"); s_sb_append_u32(sb, pl);
    s_sb_append_str(sb, "=AXIS2_PLACEMENT_3D('',#"); s_sb_append_u32(sb, pid);
    s_sb_append_str(sb, ",#"); s_sb_append_u32(sb, zid);
    s_sb_append_str(sb, ",#"); s_sb_append_u32(sb, xid);
    s_sb_append_str(sb, ");\n");
    return pl;
}

static int s_verify_step_bytes_strict(const uint8_t *bytes, size_t len, int strict,
                                      uint64_t *err_code_out) {
    if (err_code_out) *err_code_out = 999ULL;
    if (!bytes || len == 0u) return 0;
    size_t scap = 16384u;
    for (int att = 0; att < 5; att++, scap *= 2u) {
        if (scap > BREP_STEPV_MAX_SLOTS) scap = BREP_STEPV_MAX_SLOTS;
        BrepStepVSlot *slots = (BrepStepVSlot *)calloc(scap, sizeof(BrepStepVSlot));
        if (!slots) return 0;
        BrepStepVerifyDesc vd;
        memset(&vd, 0, sizeof(vd));
        vd.buf = bytes;
        vd.len = (uint64_t)len;
        vd.slots = slots;
        vd.max_slots = (uint64_t)scap;
        vd.flags = strict ? BREP_STEPV_FLAG_STRICT : BREP_STEPV_FLAG_COMPAT;
        vd.err_code = 999ULL;
        s_bump(PYBS_FAM_STEP_VERIFY);
        uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        free(slots);
        if (err_code_out) *err_code_out = vd.err_code;
        if (vrc == BREP_OK && vd.err_code == 0ULL) return 1;
        if (vrc != BREP_ERR_CAPACITY || scap >= BREP_STEPV_MAX_SLOTS) return 0;
    }
    return 0;
}

static int s_export_fillet_step_mem(const PybsFilletShell *fsh, int is_ap242,
                                    uint8_t **out_bytes, size_t *out_len,
                                    uint64_t *err_code_out, char *err_msg, size_t err_sz) {
    *out_bytes = NULL; *out_len = 0u;
    BrepVkFilletShellBufs fb = {
        (BrepVkFilletVert *)fsh->verts, 64ULL,
        (BrepVkFilletSurf *)fsh->surfs, 64ULL,
        (BrepVkFilletFace *)fsh->faces, 64ULL,
        (BrepVkFilletHe *)fsh->hes,     128ULL
    };
    s_bump(PYBS_FAM_VKERNEL_FILLET);
    if (leanqbe_brep_vkfillet_check_shell_watertight(&fb, &fsh->cnt) != BREP_VKFILLET_OK) {
        s_set_err(err_msg, err_sz, "fillet shell failed watertight check");
        return 0;
    }

    PybsStrBuf sb;
    s_sb_init(&sb, 16384u);
    uint8_t hdr[2048];
    s_bump(PYBS_FAM_STEP_EXPORT);
    uint64_t hlen = is_ap242
        ? leanqbe_brep_step_emit_header_ap242(hdr, sizeof(hdr), 0ULL)
        : leanqbe_brep_step_emit_header(hdr, sizeof(hdr), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > sizeof(hdr)) {
        s_sb_free(&sb);
        s_set_err(err_msg, err_sz, "fillet STEP header emit failed");
        return 0;
    }
    s_sb_append_bytes(&sb, hdr, (size_t)hlen);

    const double inv = 1.0 / (double)fsh->scale_den;
    uint32_t nid = 18u;
    uint32_t vp[64] = {0}, sf[64] = {0}, ec[128] = {0}, af[64] = {0};
    uint64_t ev0[128] = {0}, ev1[128] = {0};
    const uint64_t nv = fsh->cnt.n_verts, nf = fsh->cnt.n_faces, ne = fsh->cnt.n_edges;
    if (nv > 64u || nf > 64u || ne > 128u) {
        s_sb_free(&sb);
        s_set_err(err_msg, err_sz, "fillet topology count exceeds buffer");
        return 0;
    }

    for (uint64_t i = 0; i < nv; i++) {
        double p[3] = { (double)fsh->verts[i].x * inv, (double)fsh->verts[i].y * inv, (double)fsh->verts[i].z * inv };
        uint32_t cp = s_fstep_pt(&sb, &nid, p);
        vp[i] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, vp[i]);
        s_sb_append_str(&sb, "=VERTEX_POINT('',#"); s_sb_append_u32(&sb, cp);
        s_sb_append_str(&sb, ");\n");
    }

    for (uint64_t fi = 0; fi < nf; fi++) {
        const BrepVkFilletFace *f = &fsh->faces[fi];
        const BrepVkFilletSurf *s = &fsh->surfs[f->surf_id];
        double o[3] = { (double)s->ox * inv, (double)s->oy * inv, (double)s->oz * inv };
        double ar[3] = { (double)s->ax, (double)s->ay, (double)s->az };
        double rr[3] = { (double)s->rx, (double)s->ry, (double)s->rz };
        double z[3], x[3];
        char sr[64];
        if (s->kind == BREP_VKFILLET_SURF_PLANE) {
            if (!s_v3_norm(ar, z)) { s_sb_free(&sb); return 0; }
            s_v3_ortho_x(z, rr, x);
            uint32_t pl = s_fstep_ax2(&sb, &nid, o, z, x);
            sf[fi] = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, sf[fi]);
            s_sb_append_str(&sb, "=PLANE('',#"); s_sb_append_u32(&sb, pl); s_sb_append_str(&sb, ");\n");
        } else if (s->kind == BREP_VKFILLET_SURF_CYLINDER) {
            if (!s_v3_norm(ar, z)) { s_sb_free(&sb); return 0; }
            double avg[3] = {0, 0, 0};
            uint64_t cur = f->first_he;
            for (uint64_t k = 0; k < f->n_hes; k++, cur = fsh->hes[cur].next) {
                const BrepVkFilletVert *v = &fsh->verts[fsh->hes[cur].v0];
                double d[3] = { (double)v->x*inv - o[0], (double)v->y*inv - o[1], (double)v->z*inv - o[2] };
                double pr = s_v3_dot(d, z);
                for (int c = 0; c < 3; c++) avg[c] += d[c] - pr * z[c];
            }
            double opp[3] = { -avg[0], -avg[1], -avg[2] };
            s_v3_ortho_x(z, opp, x);
            uint32_t pl = s_fstep_ax2(&sb, &nid, o, z, x);
            s_fmt_step_real((double)s->r_maj * inv, sr, sizeof(sr));
            sf[fi] = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, sf[fi]);
            s_sb_append_str(&sb, "=CYLINDRICAL_SURFACE('',#"); s_sb_append_u32(&sb, pl);
            s_sb_append_str(&sb, ","); s_sb_append_str(&sb, sr); s_sb_append_str(&sb, ");\n");
        } else if (s->kind == BREP_VKFILLET_SURF_SPHERE) {
            double avg[3] = {0, 0, 0};
            uint64_t cur = f->first_he;
            for (uint64_t k = 0; k < f->n_hes && k < 3u; k++, cur = fsh->hes[cur].next) {
                const BrepVkFilletVert *v = &fsh->verts[fsh->hes[cur].v0];
                avg[0] += (double)v->x*inv - o[0]; avg[1] += (double)v->y*inv - o[1]; avg[2] += (double)v->z*inv - o[2];
            }
            z[0] = 0.0; z[1] = 0.0; z[2] = 1.0;
            double opp[3] = { -avg[0], -avg[1], 0.0 };
            s_v3_ortho_x(z, opp, x);
            uint32_t pl = s_fstep_ax2(&sb, &nid, o, z, x);
            s_fmt_step_real((double)s->r_maj * inv, sr, sizeof(sr));
            sf[fi] = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, sf[fi]);
            s_sb_append_str(&sb, "=SPHERICAL_SURFACE('',#"); s_sb_append_u32(&sb, pl);
            s_sb_append_str(&sb, ","); s_sb_append_str(&sb, sr); s_sb_append_str(&sb, ");\n");
        } else {
            s_sb_free(&sb);
            return 0;
        }
    }

    for (uint64_t h = 0; h < fsh->cnt.n_hes; h++) {
        const BrepVkFilletHe *he = &fsh->hes[h];
        uint64_t e = he->edge_id;
        if (e >= ne || ec[e] != 0u) continue;
        ev0[e] = he->v0; ev1[e] = he->v1;
        double p0[3] = { (double)fsh->verts[he->v0].x*inv, (double)fsh->verts[he->v0].y*inv, (double)fsh->verts[he->v0].z*inv };
        double p1[3] = { (double)fsh->verts[he->v1].x*inv, (double)fsh->verts[he->v1].y*inv, (double)fsh->verts[he->v1].z*inv };
        uint32_t crv = 0u;
        if (he->flags == BREP_VKFILLET_HE_LINE) {
            double d[3] = { p1[0]-p0[0], p1[1]-p0[1], p1[2]-p0[2] }, du[3];
            if (!s_v3_norm(d, du)) { s_sb_free(&sb); return 0; }
            uint32_t lpt = s_fstep_pt(&sb, &nid, p0);
            uint32_t ldir = s_fstep_dir(&sb, &nid, du);
            uint32_t lvec = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, lvec);
            s_sb_append_str(&sb, "=VECTOR('',#"); s_sb_append_u32(&sb, ldir); s_sb_append_str(&sb, ",1.);\n");
            crv = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, crv);
            s_sb_append_str(&sb, "=LINE('',#"); s_sb_append_u32(&sb, lpt);
            s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, lvec); s_sb_append_str(&sb, ");\n");
        } else {
            const BrepVkFilletHe *tw = &fsh->hes[he->twin];
            const BrepVkFilletSurf *s0 = &fsh->surfs[fsh->faces[he->face].surf_id];
            const BrepVkFilletSurf *s1 = &fsh->surfs[fsh->faces[tw->face].surf_id];
            double c[3], R = 0.0;
            if (s0->kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = (double)s0->ox*inv; c[1] = (double)s0->oy*inv; c[2] = (double)s0->oz*inv; R = (double)s0->r_maj*inv;
            } else if (s1->kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = (double)s1->ox*inv; c[1] = (double)s1->oy*inv; c[2] = (double)s1->oz*inv; R = (double)s1->r_maj*inv;
            } else {
                const BrepVkFilletSurf *cs = (s0->kind == BREP_VKFILLET_SURF_CYLINDER) ? s0 : s1;
                double co[3] = { (double)cs->ox*inv, (double)cs->oy*inv, (double)cs->oz*inv };
                double car[3] = { (double)cs->ax, (double)cs->ay, (double)cs->az }, ca[3];
                if (!s_v3_norm(car, ca)) { s_sb_free(&sb); return 0; }
                double dp[3] = { p0[0]-co[0], p0[1]-co[1], p0[2]-co[2] };
                double t = s_v3_dot(dp, ca);
                for (int k = 0; k < 3; k++) c[k] = co[k] + t * ca[k];
                R = (double)cs->r_maj * inv;
            }
            double r0[3] = { p0[0]-c[0], p0[1]-c[1], p0[2]-c[2] };
            double r1[3] = { p1[0]-c[0], p1[1]-c[1], p1[2]-c[2] };
            double xr[3], yr[3], nrm[3];
            if (!s_v3_norm(r0, xr) || !s_v3_norm(r1, yr)) { s_sb_free(&sb); return 0; }
            s_v3_cross(xr, yr, nrm);
            if (!s_v3_norm(nrm, nrm)) { s_sb_free(&sb); return 0; }
            uint32_t pl = s_fstep_ax2(&sb, &nid, c, nrm, xr);
            char sr[64];
            s_fmt_step_real(R, sr, sizeof(sr));
            crv = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, crv);
            s_sb_append_str(&sb, "=CIRCLE('',#"); s_sb_append_u32(&sb, pl);
            s_sb_append_str(&sb, ","); s_sb_append_str(&sb, sr); s_sb_append_str(&sb, ");\n");
        }
        ec[e] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, ec[e]);
        s_sb_append_str(&sb, "=EDGE_CURVE('',#"); s_sb_append_u32(&sb, vp[ev0[e]]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, vp[ev1[e]]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, crv);
        s_sb_append_str(&sb, ",.T.);\n");
    }

    for (uint64_t fi = 0; fi < nf; fi++) {
        const BrepVkFilletFace *f = &fsh->faces[fi];
        uint32_t oe[16];
        if (f->n_hes > 16u) { s_sb_free(&sb); return 0; }
        uint64_t cur = f->first_he;
        for (uint64_t k = 0; k < f->n_hes; k++, cur = fsh->hes[cur].next) {
            const BrepVkFilletHe *he = &fsh->hes[cur];
            int same = (he->v0 == ev0[he->edge_id] && he->v1 == ev1[he->edge_id]);
            oe[k] = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oe[k]);
            s_sb_append_str(&sb, "=ORIENTED_EDGE('',*,*,#"); s_sb_append_u32(&sb, ec[he->edge_id]);
            s_sb_append_str(&sb, same ? ",.T.);\n" : ",.F.);\n");
        }
        uint32_t el = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, el); s_sb_append_str(&sb, "=EDGE_LOOP('',(");
        for (uint64_t k = 0; k < f->n_hes; k++) {
            if (k) s_sb_append_str(&sb, ",");
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oe[k]);
        }
        s_sb_append_str(&sb, "));\n");
        uint32_t fb_id = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, fb_id);
        s_sb_append_str(&sb, "=FACE_OUTER_BOUND('',#"); s_sb_append_u32(&sb, el); s_sb_append_str(&sb, ",.T.);\n");
        af[fi] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, af[fi]);
        s_sb_append_str(&sb, "=ADVANCED_FACE('',(#"); s_sb_append_u32(&sb, fb_id);
        s_sb_append_str(&sb, "),#"); s_sb_append_u32(&sb, sf[fi]); s_sb_append_str(&sb, ",.T.);\n");
    }

    uint32_t cs = nid++;
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, cs); s_sb_append_str(&sb, "=CLOSED_SHELL('',(");
    for (uint64_t fi = 0; fi < nf; fi++) {
        if (fi) s_sb_append_str(&sb, ",");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, af[fi]);
    }
    s_sb_append_str(&sb, "));\n");
    uint32_t msb = nid++;
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, msb);
    s_sb_append_str(&sb, "=MANIFOLD_SOLID_BREP('FilletedBox',#"); s_sb_append_u32(&sb, cs); s_sb_append_str(&sb, ");\n");
    uint32_t absr = nid++;
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, absr);
    s_sb_append_str(&sb, "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17,#"); s_sb_append_u32(&sb, msb); s_sb_append_str(&sb, "),#13);\n");
    uint32_t sdr = nid++;
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, sdr);
    s_sb_append_str(&sb, "=SHAPE_DEFINITION_REPRESENTATION(#8,#"); s_sb_append_u32(&sb, absr); s_sb_append_str(&sb, ");\n");

    uint8_t ftr[64];
    s_bump(PYBS_FAM_STEP_EXPORT);
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr)) {
        s_sb_free(&sb);
        s_set_err(err_msg, err_sz, "fillet STEP footer emit failed");
        return 0;
    }
    s_sb_append_bytes(&sb, ftr, (size_t)flen);
    if (sb.oom) {
        s_sb_free(&sb);
        s_set_err(err_msg, err_sz, "out of memory building fillet STEP");
        return 0;
    }

    if (!s_verify_step_bytes_strict((const uint8_t *)sb.data, sb.len, 1, err_code_out)) {
        s_sb_free(&sb);
        s_set_err(err_msg, err_sz, "fillet STEP rejected by StepVerify --strict");
        return 0;
    }
    *out_bytes = (uint8_t *)sb.data;
    *out_len = sb.len;
    return 1;
}

typedef struct {
    double   *pos;
    double   *nrm;
    uint32_t *fid;
    uint32_t  len;
    uint32_t  cap;
    int       oom;
} PybsTriAcc;

static void s_tri_push(PybsTriAcc *acc, const double a[3], const double b[3], const double c[3],
                       uint32_t face_id) {
    if (acc->oom) return;
    if (acc->len >= acc->cap) {
        uint32_t nc = acc->cap ? acc->cap * 2u : 128u;
        double *np = (double *)realloc(acc->pos, (size_t)nc * 9u * sizeof(double));
        double *nn = (double *)realloc(acc->nrm, (size_t)nc * 9u * sizeof(double));
        uint32_t *nf = (uint32_t *)realloc(acc->fid, (size_t)nc * sizeof(uint32_t));
        if (!np || !nn || !nf) {
            acc->oom = 1;
            if (np) acc->pos = np;
            if (nn) acc->nrm = nn;
            if (nf) acc->fid = nf;
            return;
        }
        acc->pos = np; acc->nrm = nn; acc->fid = nf; acc->cap = nc;
    }
    double e1[3] = { b[0]-a[0], b[1]-a[1], b[2]-a[2] };
    double e2[3] = { c[0]-a[0], c[1]-a[1], c[2]-a[2] };
    double n[3];
    s_v3_cross(e1, e2, n);
    if (!s_v3_norm(n, n)) { n[0] = 0.0; n[1] = 0.0; n[2] = 1.0; }
    size_t off = (size_t)acc->len * 9u;
    memcpy(acc->pos + off + 0, a, 3u * sizeof(double));
    memcpy(acc->pos + off + 3, b, 3u * sizeof(double));
    memcpy(acc->pos + off + 6, c, 3u * sizeof(double));
    memcpy(acc->nrm + off + 0, n, 3u * sizeof(double));
    memcpy(acc->nrm + off + 3, n, 3u * sizeof(double));
    memcpy(acc->nrm + off + 6, n, 3u * sizeof(double));
    acc->fid[acc->len++] = face_id;
}

static void s_tri_push_bbox_box(PybsTriAcc *acc, const double bb[6], uint32_t base_fid) {
    double x0 = bb[0], y0 = bb[1], z0 = bb[2], x1 = bb[3], y1 = bb[4], z1 = bb[5];
    double v[8][3] = {
        {x0,y0,z0},{x1,y0,z0},{x1,y1,z0},{x0,y1,z0},
        {x0,y0,z1},{x1,y0,z1},{x1,y1,z1},{x0,y1,z1}
    };
    static const int q[6][4] = {
        {0,3,2,1},{4,5,6,7},{0,1,5,4},{2,3,7,6},{0,4,7,3},{1,2,6,5}
    };
    for (int f = 0; f < 6; f++) {
        s_tri_push(acc, v[q[f][0]], v[q[f][1]], v[q[f][2]], base_fid + (uint32_t)f);
        s_tri_push(acc, v[q[f][0]], v[q[f][2]], v[q[f][3]], base_fid + (uint32_t)f);
    }
}

#endif /* PYBREP_BRIDGE_STRICT_STEP_INC */
