/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track T2b Live Verified x86-64 Runtime Bridge (`NativeBRepAnalyticTotal`)
 * Included by `brep_exact_core.c`:
 *   - NULL-guarded live SysV x86-64 dispatch for all 16 kernel-verified
 *     `leanqbe_brep_atotal_*` symbols (0 relocations, <= std3, 0 sorry).
 *   - Telemetry recorded in `BrepX64CallStats.analytic_total_calls` under
 *     `BREP_X64_MOD_ANALYTIC_TOTAL` ONLY on verified x86-64 silicon execution.
 *   - Exact bit-for-bit C11 reference parity implementation for unlinked /
 *     weak-unlinked builds (never increments `analytic_total_calls`).
 */

static inline bool brep_atotal_x64_syms_present(void) {
#if BREP_ATOTAL_IS_STRONG
    return true;
#elif BREP_ATOTAL_HAVE_DECLS
    return (leanqbe_brep_atotal_jet_valid != NULL &&
            leanqbe_brep_atotal_jet_lt != NULL &&
            leanqbe_brep_atotal_swap_sectors != NULL &&
            leanqbe_brep_atotal_sort_jet_sectors != NULL &&
            leanqbe_brep_atotal_check_one_stack != NULL &&
            leanqbe_brep_atotal_check_cad3d_wf != NULL &&
            leanqbe_brep_atotal_classify_open_cells_3d != NULL &&
            leanqbe_brep_atotal_propagate_closure_3d != NULL &&
            leanqbe_brep_atotal_regularize_bool_3d != NULL &&
            leanqbe_brep_atotal_extract_reg_boundary != NULL &&
            leanqbe_brep_atotal_sort_all_branches != NULL &&
            leanqbe_brep_atotal_decompose_branch_pinch != NULL &&
            leanqbe_brep_atotal_decompose_cellular_pinches != NULL &&
            leanqbe_brep_atotal_check_one_vertex_star != NULL &&
            leanqbe_brep_atotal_check_triple_vertex_star != NULL &&
            leanqbe_brep_atotal_run_boolean_pipeline != NULL);
#else
    return false;
#endif
}

bool brep_atotal_x64_available(void) {
    return brep_atotal_x64_syms_present();
}

/* ---------- Exact C11 Reference Parity Implementations (Unlinked Fallback) ---------- */

static u64 atotal_ref_jet_valid(const BrepAtotalJetSector *s) {
    if (!s) return 0ULL;
    u64 jo = (u64)s->jet_ord;
    if (jo == 0ULL || jo > BREP_ATOTAL_MAX_JET_ORD) return 0ULL;
    i64 tx = s->tx, ty = s->ty;
    if ((u64)tx + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
        (u64)ty + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
        ((u64)tx | (u64)ty) == 0ULL) return 0ULL;
    for (u64 k = 0ULL; k < BREP_ATOTAL_MAX_JET_ORD; k++) {
        i64 ck = s->jet_c[k];
        if ((u64)ck + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX) return 0ULL;
        if (k >= jo && ck != 0LL) return 0ULL;
    }
    return 1ULL;
}

static u64 atotal_ref_jet_lt(const BrepAtotalJetSector *a, const BrepAtotalJetSector *b) {
    if (!a || !b) return 0ULL;
    i64 ax = a->tx, ay = a->ty, bx = b->tx, by = b->ty;
    u64 hpa = (ay > 0LL || (ay == 0LL && ax > 0LL)) ? 0ULL : 1ULL;
    u64 hpb = (by > 0LL || (by == 0LL && bx > 0LL)) ? 0ULL : 1ULL;
    if (hpa != hpb) return (hpa < hpb) ? 1ULL : 0ULL;
    i64 cross = (i64)((u64)ax * (u64)by - (u64)ay * (u64)bx);
    if (cross != 0LL) return (cross > 0LL) ? 1ULL : 0ULL;
    for (u64 k = 0ULL; k < BREP_ATOTAL_MAX_JET_ORD; k++) {
        i64 ca = a->jet_c[k], cb = b->jet_c[k];
        if (ca != cb) return (ca < cb) ? 1ULL : 0ULL;
    }
    return 0ULL;
}

static u64 atotal_ref_swap_sectors(BrepAtotalJetSector *a, BrepAtotalJetSector *b) {
    if (!a || !b) return BREP_ERR_CERT_FAIL;
    BrepAtotalJetSector tmp = *a;
    *a = *b;
    *b = tmp;
    return BREP_OK;
}

static u64 atotal_ref_sort_jet_sectors(BrepAtotalJetSector *sectors, u64 n) {
    if (n < 2ULL || n > BREP_ATOTAL_MAX_SECTORS || !sectors) return BREP_ERR_CERT_FAIL;
    for (u64 i = 0ULL; i < n; i++) {
        if (atotal_ref_jet_valid(&sectors[i]) != 1ULL) return BREP_ERR_CERT_FAIL;
    }
    for (u64 i = 0ULL; i + 1ULL < n; i++) {
        u64 best = i;
        for (u64 j = i + 1ULL; j < n; j++) {
            if (atotal_ref_jet_lt(&sectors[j], &sectors[best]) == 1ULL) best = j;
        }
        if (best != i) (void)atotal_ref_swap_sectors(&sectors[i], &sectors[best]);
    }
    for (u64 i = 0ULL; i + 1ULL < n; i++) {
        if (atotal_ref_jet_lt(&sectors[i], &sectors[i + 1ULL]) != 1ULL) return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 atotal_ref_check_cell_signs(u64 fl, i64 sa, i64 sb, u64 ia, u64 ib, u64 mode) {
    if (mode == 0ULL) {
        if (fl != (u64)BREP_ATOTAL_FLAG_UNBOUNDED) return 0ULL;
        if (sa != 1LL || sb != 1LL || ia != 0ULL || ib != 0ULL) return 0ULL;
        return 1ULL;
    }
    if (fl != (u64)BREP_ATOTAL_FLAG_ACTIVE) return 0ULL;
    if (mode == 1ULL) {
        if ((sa != -1LL && sa != 1LL) || (sb != -1LL && sb != 1LL)) return 0ULL;
        if (ia != ((sa == -1LL) ? 1ULL : 0ULL) || ib != ((sb == -1LL) ? 1ULL : 0ULL)) return 0ULL;
        return 1ULL;
    }
    if (sa < -1LL || sa > 1LL || sb < -1LL || sb > 1LL) return 0ULL;
    if (ia > 1ULL || ib > 1ULL) return 0ULL;
    return 1ULL;
}

static u64 atotal_ref_check_one_stack(const BrepAtotalCadCell3 *cells3, u64 sf, u64 sl,
                                      u64 base_id, u64 n_cells) {
    if (!cells3 || sl == 0ULL || (sl & 1ULL) == 0ULL ||
        n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
        sf > n_cells || sl > n_cells - sf) return BREP_ERR_CERT_FAIL;
    i64 prev_hi = 0LL;
    for (u64 k = 0ULL; k < sl; k++) {
        u64 idx = sf + k;
        const BrepAtotalCadCell3 *c = &cells3[idx];
        u64 is_sec = (u64)c->is_section;
        if ((u64)c->cell_id != idx || (u64)c->base_id != base_id ||
            (u64)c->stack_pos != k || is_sec != (k & 1ULL)) return BREP_ERR_CERT_FAIL;
        i64 zlo = c->z_lo, zhi = c->z_hi;
        if ((u64)zlo + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
            (u64)zhi + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX) return BREP_ERR_CERT_FAIL;
        if (is_sec == 1ULL) {
            if (zlo != zhi) return BREP_ERR_CERT_FAIL;
        } else {
            if (zlo >= zhi) return BREP_ERR_CERT_FAIL;
        }
        if (k > 0ULL && prev_hi != zlo) return BREP_ERR_CERT_FAIL;
        prev_hi = zhi;
        u64 mode = (k == 0ULL || k + 1ULL == sl) ? 0ULL : (is_sec == 0ULL ? 1ULL : 2ULL);
        if (atotal_ref_check_cell_signs((u64)c->flags, (i64)c->sigma_a, (i64)c->sigma_b,
                                        (u64)c->in_a, (u64)c->in_b, mode) != 1ULL) {
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

static u64 atotal_ref_check_cad3d_wf(const BrepAtotalBaseCell2D *base_cells, u64 n_base,
                                     const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                     const BrepAtotalCadAdj *adjs, u64 n_adjs) {
    if (n_base == 0ULL || n_base > BREP_ATOTAL_MAX_BASE ||
        n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
        n_adjs > BREP_ATOTAL_MAX_ADJS || !base_cells || !cells3 ||
        (n_adjs > 0ULL && !adjs)) return BREP_ERR_CERT_FAIL;
    u64 cur = 0ULL;
    for (u64 b = 0ULL; b < n_base; b++) {
        const BrepAtotalBaseCell2D *bc = &base_cells[b];
        u64 d2 = (u64)bc->dim2, sf = (u64)bc->stack_first, sl = (u64)bc->stack_len;
        if ((u64)bc->base_id != b || d2 > 2ULL || (u64)bc->flags != (u64)BREP_ATOTAL_FLAG_ACTIVE ||
            sf != cur || sl == 0ULL || (sl & 1ULL) == 0ULL || sl > n_cells - cur) {
            return BREP_ERR_CERT_FAIL;
        }
        if (atotal_ref_check_one_stack(cells3, sf, sl, b, n_cells) != BREP_OK) {
            return BREP_ERR_CERT_FAIL;
        }
        cur += sl;
    }
    if (cur != n_cells) return BREP_ERR_CERT_FAIL;
    for (u64 a = 0ULL; a < n_adjs; a++) {
        const BrepAtotalCadAdj *ad = &adjs[a];
        u64 lc = (u64)ad->low_cell, oc = (u64)ad->open_cell;
        if (lc >= n_cells || oc >= n_cells || lc == oc || (u64)ad->adj_kind > 5ULL ||
            (u64)ad->flags != (u64)BREP_ATOTAL_FLAG_ACTIVE) return BREP_ERR_CERT_FAIL;
        u64 lb = (u64)cells3[lc].base_id, lsec = (u64)cells3[lc].is_section;
        u64 ob = (u64)cells3[oc].base_id, osec = (u64)cells3[oc].is_section;
        if (lb >= n_base || ob >= n_base) return BREP_ERR_CERT_FAIL;
        if ((u64)base_cells[lb].dim2 == 2ULL && lsec == 0ULL) return BREP_ERR_CERT_FAIL;
        if ((u64)base_cells[ob].dim2 != 2ULL || osec != 0ULL) return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 atotal_ref_classify_open_cells_3d(const BrepAtotalBaseCell2D *base_cells, u64 n_base,
                                             BrepAtotalCadCell3 *cells3, u64 n_cells, u64 op) {
    if (n_base == 0ULL || n_base > BREP_ATOTAL_MAX_BASE ||
        n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS || op > 2ULL ||
        !base_cells || !cells3) return BREP_ERR_CERT_FAIL;
    for (u64 c = 0ULL; c < n_cells; c++) {
        u64 bid = (u64)cells3[c].base_id, is_sec = (u64)cells3[c].is_section;
        u64 ia = (u64)cells3[c].in_a, ib = (u64)cells3[c].in_b;
        if (bid >= n_base || ia > 1ULL || ib > 1ULL) return BREP_ERR_CERT_FAIL;
        u64 kp = 0ULL;
        if ((u64)base_cells[bid].dim2 == 2ULL && is_sec == 0ULL) {
            if (op == 0ULL) kp = ia | ib;
            else if (op == 1ULL) kp = ia & ib;
            else kp = ia & (1ULL - ib);
        }
        cells3[c].keep_3d = (u32)kp;
        cells3[c].in_closure = (u32)kp;
    }
    return BREP_OK;
}

static u64 atotal_ref_propagate_closure_3d(BrepAtotalCadCell3 *cells3, u64 n_cells,
                                           const BrepAtotalCadAdj *adjs, u64 n_adjs) {
    if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS || n_adjs > BREP_ATOTAL_MAX_ADJS ||
        !cells3 || (n_adjs > 0ULL && !adjs)) return BREP_ERR_CERT_FAIL;
    for (u64 a = 0ULL; a < n_adjs; a++) {
        u64 lc = (u64)adjs[a].low_cell, oc = (u64)adjs[a].open_cell;
        if (lc >= n_cells || oc >= n_cells) return BREP_ERR_CERT_FAIL;
        if (cells3[oc].keep_3d != 0u) cells3[lc].in_closure = 1u;
    }
    return BREP_OK;
}

static u64 atotal_ref_regularize_bool_3d(BrepAtotalPipelineCtx *ctx_at) {
    if (!ctx_at) return BREP_ERR_CERT_FAIL;
    u64 rc = atotal_ref_classify_open_cells_3d(ctx_at->base_cells, ctx_at->n_base,
                                               ctx_at->cells3, ctx_at->n_cells, ctx_at->op);
    if (rc != BREP_OK) return rc;
    return atotal_ref_propagate_closure_3d(ctx_at->cells3, ctx_at->n_cells,
                                           ctx_at->adjs, ctx_at->n_adjs);
}

static u64 atotal_ref_extract_reg_boundary(const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                           const BrepAtotalSheet *sheets, u64 n_sheets,
                                           BrepAtotalBndBuf *out) {
    if (!out || n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
        n_sheets > BREP_ATOTAL_MAX_SHEETS || out->cap > BREP_ATOTAL_MAX_SHEETS ||
        !cells3 || (n_sheets > 0ULL && !sheets) || (out->cap > 0ULL && !out->faces)) {
        return BREP_ERR_CERT_FAIL;
    }
    for (u64 c = 0ULL; c < n_cells; c++) {
        if ((u64)cells3[c].keep_3d > 1ULL) return BREP_ERR_CERT_FAIL;
    }
    for (u64 s = 0ULL; s < n_sheets; s++) {
        const BrepAtotalSheet *sh = &sheets[s];
        if ((u64)sh->sheet_id != s || (u64)sh->cell_id >= n_cells ||
            (u64)sh->cell_below >= n_cells || (u64)sh->cell_above >= n_cells ||
            sh->cell_below == sh->cell_above || sh->uv_loop_id == 0u ||
            (sh->flags & 1u) == 0u || (u64)sh->flags > 7ULL) return BREP_ERR_CERT_FAIL;
    }
    u64 cnt = 0ULL;
    for (u64 s = 0ULL; s < n_sheets; s++) {
        const BrepAtotalSheet *sh = &sheets[s];
        u32 kb = cells3[sh->cell_below].keep_3d, ka = cells3[sh->cell_above].keep_3d;
        if (kb != ka) {
            if (cnt >= out->cap) { out->count = cnt; return BREP_ERR_CAPACITY; }
            BrepAtotalBndFace *f = &out->faces[cnt];
            f->out_id = (u32)cnt;
            f->sheet_id = sh->sheet_id;
            f->surf_id = sh->surf_id;
            if (kb == 1u) {
                f->cell_in = sh->cell_below; f->cell_out = sh->cell_above; f->orient = 1;
            }
            else { f->cell_in = sh->cell_above; f->cell_out = sh->cell_below; f->orient = -1; }
            f->uv_loop_id = sh->uv_loop_id;
            f->flags = BREP_ATOTAL_FLAG_ACTIVE;
            cnt++;
        }
    }
    out->count = cnt;
    return BREP_OK;
}

static u64 atotal_ref_sort_all_branches(const BrepAtotalBranch *branches, u64 n_branches,
                                        BrepAtotalJetSector *sectors, u64 n_sectors, u64 n_verts) {
    if (n_branches > BREP_ATOTAL_MAX_BRANCHES || n_sectors > BREP_ATOTAL_MAX_SECTORS ||
        n_verts > BREP_ATOTAL_MAX_VERTS || (n_branches > 0ULL && !branches) ||
        (n_sectors > 0ULL && !sectors)) return BREP_ERR_CERT_FAIL;
    u64 cur = 0ULL;
    for (u64 b = 0ULL; b < n_branches; b++) {
        const BrepAtotalBranch *br = &branches[b];
        u64 sf = (u64)br->sector_first, sd = (u64)br->sector_deg;
        if ((u64)br->branch_id != b || sf != cur || sd < 2ULL || sd > n_sectors - cur ||
            (u64)br->v0 >= n_verts || (u64)br->v1 >= n_verts ||
            (br->flags & 1u) == 0u || (u64)br->flags > 7ULL) return BREP_ERR_CERT_FAIL;
        if (atotal_ref_sort_jet_sectors(sectors + sf, sd) != BREP_OK) return BREP_ERR_CERT_FAIL;
        cur += sd;
    }
    return (cur == n_sectors) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 atotal_ref_decompose_branch_pinch(const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                             const BrepAtotalJetSector *sectors, u64 sf, u64 sd,
                                             BrepAtotalTwinBuf *out) {
    if (!cells3 || !sectors || !out || n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
        sd < 2ULL || sd > BREP_ATOTAL_MAX_SECTORS || sf > BREP_ATOTAL_MAX_SECTORS - sd ||
        out->cap > BREP_ATOTAL_MAX_SECTORS || out->count > out->cap ||
        (out->cap > 0ULL && !out->twins)) return BREP_ERR_CERT_FAIL;
    u64 base_out = out->count, m = 0ULL, first_kb = 0ULL;
    for (u64 k = 0ULL; k < sd; k++) {
        const BrepAtotalJetSector *s = &sectors[sf + k];
        if ((u64)s->cell_below >= n_cells || (u64)s->cell_above >= n_cells ||
            s->cell_below == s->cell_above) return BREP_ERR_CERT_FAIL;
        u64 kb = (u64)cells3[s->cell_below].keep_3d, ka = (u64)cells3[s->cell_above].keep_3d;
        if (kb > 1ULL || ka > 1ULL) return BREP_ERR_CERT_FAIL;
        if (atotal_ref_jet_valid(s) != 1ULL) return BREP_ERR_CERT_FAIL;
        if (k > 0ULL) {
            if (atotal_ref_jet_lt(&sectors[sf + k - 1ULL], s) != 1ULL) return BREP_ERR_CERT_FAIL;
            if (sectors[sf + k - 1ULL].cell_above != s->cell_below) return BREP_ERR_CERT_FAIL;
        }
        if (kb != ka) { if (m == 0ULL) first_kb = kb; m++; }
    }
    if (sectors[sf + sd - 1ULL].cell_above != sectors[sf].cell_below) return BREP_ERR_CERT_FAIL;
    if ((m & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
    if (m > out->cap - base_out) return BREP_ERR_CAPACITY;
    u64 p = 0ULL;
    for (u64 k = 0ULL; k < sd; k++) {
        const BrepAtotalJetSector *s = &sectors[sf + k];
        u32 kb = cells3[s->cell_below].keep_3d, ka = cells3[s->cell_above].keep_3d;
        if (kb != ka) {
            BrepAtotalPinchTwin *tw = &out->twins[base_out + p];
            tw->branch_id = (u32)s->branch_id;
            tw->slot_idx = (u32)p;
            tw->sector_idx = (u32)(sf + k);
            tw->face_id = s->face_id;
            tw->twin_slot = 0u;
            tw->twin_sec = 0u;
            tw->shell_pair = 0u;
            tw->orient = (kb == 1u) ? 1 : -1;
            p++;
        }
    }
    for (u64 pair = 0ULL; pair < (m >> 1ULL); pair++) {
        u64 a = (first_kb == 0ULL) ? (pair * 2ULL) : (pair * 2ULL + 1ULL);
        u64 b = (first_kb == 0ULL) ? (pair * 2ULL + 1ULL) :
                ((pair * 2ULL + 2ULL == m) ? 0ULL : (pair * 2ULL + 2ULL));
        u32 sa = out->twins[base_out + a].sector_idx, sb = out->twins[base_out + b].sector_idx;
        out->twins[base_out + a].twin_slot = (u32)b;
        out->twins[base_out + a].twin_sec = sb;
        out->twins[base_out + a].shell_pair = (u32)pair;
        out->twins[base_out + b].twin_slot = (u32)a;
        out->twins[base_out + b].twin_sec = sa;
        out->twins[base_out + b].shell_pair = (u32)pair;
    }
    out->count = base_out + m;
    return BREP_OK;
}

static u64 atotal_ref_decompose_cellular_pinches(BrepAtotalPipelineCtx *ctx_at) {
    if (!ctx_at || ctx_at->n_cells == 0ULL || ctx_at->n_cells > BREP_ATOTAL_MAX_CELLS ||
        ctx_at->n_branches > BREP_ATOTAL_MAX_BRANCHES ||
        ctx_at->n_sectors > BREP_ATOTAL_MAX_SECTORS ||
        ctx_at->twin_out.cap > BREP_ATOTAL_MAX_SECTORS ||
        !ctx_at->cells3 || (ctx_at->n_branches > 0ULL && !ctx_at->branches) ||
        (ctx_at->n_sectors > 0ULL && !ctx_at->sectors) ||
        (ctx_at->twin_out.cap > 0ULL && !ctx_at->twin_out.twins)) return BREP_ERR_CERT_FAIL;
    ctx_at->twin_out.count = 0ULL;
    u64 cur = 0ULL;
    for (u64 b = 0ULL; b < ctx_at->n_branches; b++) {
        u64 sf = (u64)ctx_at->branches[b].sector_first, sd = (u64)ctx_at->branches[b].sector_deg;
        if (sf != cur || sd < 2ULL || sd > ctx_at->n_sectors - cur) return BREP_ERR_CERT_FAIL;
        u64 rc = atotal_ref_decompose_branch_pinch(ctx_at->cells3, ctx_at->n_cells,
                                                   ctx_at->sectors, sf, sd, &ctx_at->twin_out);
        if (rc != BREP_OK) return rc;
        cur += sd;
    }
    return (cur == ctx_at->n_sectors) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 atotal_ref_check_one_vertex_star(const BrepAtotalPipelineCtx *ctx_at, u64 v_idx) {
    if (!ctx_at || !ctx_at->verts || !ctx_at->cells3 ||
        ctx_at->n_cells == 0ULL || ctx_at->n_cells > BREP_ATOTAL_MAX_CELLS ||
        ctx_at->n_sheets > BREP_ATOTAL_MAX_SHEETS ||
        ctx_at->n_branches > BREP_ATOTAL_MAX_BRANCHES ||
        v_idx >= ctx_at->n_verts || ctx_at->n_verts > BREP_ATOTAL_MAX_VERTS ||
        ctx_at->n_incids > BREP_ATOTAL_MAX_INCIDS) {
        return BREP_ERR_CERT_FAIL;
    }
    const BrepAtotalVertStar *vs = &ctx_at->verts[v_idx];
    u64 ifirst = (u64)vs->inc_first, icnt = (u64)vs->inc_count;
    if ((u64)vs->vert_id != v_idx || (u64)vs->surf_valence < 2ULL ||
        (u64)vs->vert_kind > 3ULL || (u64)vs->flags != (u64)BREP_ATOTAL_FLAG_ACTIVE ||
        ifirst > ctx_at->n_incids || icnt > ctx_at->n_incids - ifirst) return BREP_ERR_CERT_FAIL;
    if (icnt > 0ULL && (!ctx_at->incids || !ctx_at->sheets)) return BREP_ERR_CERT_FAIL;
    for (u64 j = 0ULL; j < icnt; j++) {
        const BrepAtotalVertIncid *inc = &ctx_at->incids[ifirst + j];
        u64 sid = (u64)inc->sheet_id, di = (u64)inc->dir_in, p = (u64)inc->pair_idx;
        if ((u64)inc->vert_id != v_idx || (u64)inc->branch_id >= ctx_at->n_branches ||
            sid >= ctx_at->n_sheets || di > 1ULL ||
            (u64)inc->flags != (u64)BREP_ATOTAL_FLAG_ACTIVE) return BREP_ERR_CERT_FAIL;
        const BrepAtotalSheet *sh = &ctx_at->sheets[sid];
        u64 cb = (u64)sh->cell_below, ca = (u64)sh->cell_above;
        if (cb >= ctx_at->n_cells || ca >= ctx_at->n_cells || cb == ca) {
            return BREP_ERR_CERT_FAIL;
        }
        u64 kb = (u64)ctx_at->cells3[cb].keep_3d, ka = (u64)ctx_at->cells3[ca].keep_3d;
        if (kb > 1ULL || ka > 1ULL) return BREP_ERR_CERT_FAIL;
        if (kb != ka) {
            if (p >= icnt || p == j) return BREP_ERR_CERT_FAIL;
            const BrepAtotalVertIncid *pr = &ctx_at->incids[ifirst + p];
            if ((u64)pr->vert_id != v_idx || (u64)pr->sheet_id != sid ||
                (u64)pr->dir_in != 1ULL - di || (u64)pr->pair_idx != j) return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

static u64 atotal_ref_check_triple_vertex_star(const BrepAtotalPipelineCtx *ctx_at) {
    if (!ctx_at || ctx_at->n_cells == 0ULL || ctx_at->n_cells > BREP_ATOTAL_MAX_CELLS ||
        ctx_at->n_sheets > BREP_ATOTAL_MAX_SHEETS ||
        ctx_at->n_branches > BREP_ATOTAL_MAX_BRANCHES ||
        ctx_at->n_verts > BREP_ATOTAL_MAX_VERTS ||
        ctx_at->n_incids > BREP_ATOTAL_MAX_INCIDS ||
        (ctx_at->n_verts > 0ULL && !ctx_at->verts)) return BREP_ERR_CERT_FAIL;
    u64 cur = 0ULL;
    for (u64 v = 0ULL; v < ctx_at->n_verts; v++) {
        u64 ifirst = (u64)ctx_at->verts[v].inc_first, icnt = (u64)ctx_at->verts[v].inc_count;
        if (ifirst != cur || icnt > ctx_at->n_incids - cur) return BREP_ERR_CERT_FAIL;
        if (atotal_ref_check_one_vertex_star(ctx_at, v) != BREP_OK) return BREP_ERR_CERT_FAIL;
        cur += icnt;
    }
    return (cur == ctx_at->n_incids) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 atotal_ref_run_boolean_pipeline(BrepAtotalPipelineCtx *ctx_at) {
    if (!ctx_at || ctx_at->op > 2ULL || ctx_at->flags != BREP_ATOTAL_CTX_ACTIVE) {
        return BREP_ERR_CERT_FAIL;
    }
    u64 rc = atotal_ref_check_cad3d_wf(ctx_at->base_cells, ctx_at->n_base,
                                       ctx_at->cells3, ctx_at->n_cells,
                                       ctx_at->adjs, ctx_at->n_adjs);
    if (rc != BREP_OK) return rc;
    rc = atotal_ref_regularize_bool_3d(ctx_at);
    if (rc != BREP_OK) return rc;
    rc = atotal_ref_extract_reg_boundary(ctx_at->cells3, ctx_at->n_cells,
                                         ctx_at->sheets, ctx_at->n_sheets, &ctx_at->bnd_out);
    if (rc != BREP_OK) return rc;
    rc = atotal_ref_sort_all_branches(ctx_at->branches, ctx_at->n_branches,
                                      ctx_at->sectors, ctx_at->n_sectors, ctx_at->n_verts);
    if (rc != BREP_OK) return rc;
    rc = atotal_ref_decompose_cellular_pinches(ctx_at);
    if (rc != BREP_OK) return rc;
    return atotal_ref_check_triple_vertex_star(ctx_at);
}

/* ---------- NULL-Guarded Live Verified x86-64 Silicon Dispatch Wrappers ---------- */

static bool atotal_ctx_ptrs_valid(const BrepAtotalPipelineCtx *c) {
    if (!c) return false;
    if (c->n_base > 0ULL && !c->base_cells) return false;
    if (c->n_cells > 0ULL && !c->cells3) return false;
    if (c->n_adjs > 0ULL && !c->adjs) return false;
    if (c->n_sheets > 0ULL && !c->sheets) return false;
    if (c->n_branches > 0ULL && !c->branches) return false;
    if (c->n_sectors > 0ULL && !c->sectors) return false;
    if (c->n_verts > 0ULL && !c->verts) return false;
    if (c->n_incids > 0ULL && !c->incids) return false;
    if (c->bnd_out.cap > 0ULL && !c->bnd_out.faces) return false;
    if (c->twin_out.cap > 0ULL && !c->twin_out.twins) return false;
    return true;
}

u64 brep_atotal_jet_valid_live(BrepCtx *ctx, const BrepAtotalJetSector *s) {
    if (!s) return 0ULL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_JET_VALID, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_jet_valid(s);
    }
#endif
    (void)ctx;
    return atotal_ref_jet_valid(s);
}

u64 brep_atotal_jet_lt_live(BrepCtx *ctx, const BrepAtotalJetSector *a,
                            const BrepAtotalJetSector *b) {
    if (!a || !b || atotal_ref_jet_valid(a) != 1ULL || atotal_ref_jet_valid(b) != 1ULL) {
        return 0ULL;
    }
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_JET_LT, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_jet_lt(a, b);
    }
#endif
    (void)ctx;
    return atotal_ref_jet_lt(a, b);
}

u64 brep_atotal_swap_sectors_live(BrepCtx *ctx, BrepAtotalJetSector *a, BrepAtotalJetSector *b) {
    if (!a || !b) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_SWAP_SECTORS, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_swap_sectors(a, b);
    }
#endif
    (void)ctx;
    return atotal_ref_swap_sectors(a, b);
}

u64 brep_atotal_sort_jet_sectors_live(BrepCtx *ctx, BrepAtotalJetSector *sectors, u64 n) {
    if (n > 0ULL && !sectors) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_SORT_JET_SECTORS,
                              BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_sort_jet_sectors(sectors, n);
    }
#endif
    (void)ctx;
    return atotal_ref_sort_jet_sectors(sectors, n);
}

u64 brep_atotal_check_one_stack_live(BrepCtx *ctx, const BrepAtotalCadCell3 *cells3,
                                     u64 sf, u64 sl, u64 base_id, u64 n_cells) {
    if (!cells3) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_CHECK_ONE_STACK, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_check_one_stack(cells3, sf, sl, base_id, n_cells);
    }
#endif
    (void)ctx;
    return atotal_ref_check_one_stack(cells3, sf, sl, base_id, n_cells);
}

u64 brep_atotal_check_cad3d_wf_live(BrepCtx *ctx, const BrepAtotalBaseCell2D *base_cells,
                                    u64 n_base, const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                    const BrepAtotalCadAdj *adjs, u64 n_adjs) {
    if ((n_base > 0ULL && !base_cells) || (n_cells > 0ULL && !cells3) ||
        (n_adjs > 0ULL && !adjs)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_CHECK_CAD3D_WF, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_check_cad3d_wf(
            base_cells, n_base, cells3, n_cells, adjs, n_adjs);
    }
#endif
    (void)ctx;
    return atotal_ref_check_cad3d_wf(base_cells, n_base, cells3, n_cells, adjs, n_adjs);
}

u64 brep_atotal_classify_open_cells_3d_live(BrepCtx *ctx, const BrepAtotalBaseCell2D *base_cells,
                                            u64 n_base, BrepAtotalCadCell3 *cells3, u64 n_cells,
                                            u64 op) {
    if ((n_base > 0ULL && !base_cells) || (n_cells > 0ULL && !cells3)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_CLASSIFY_OPEN, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_classify_open_cells_3d(base_cells, n_base, cells3, n_cells, op);
    }
#endif
    (void)ctx;
    return atotal_ref_classify_open_cells_3d(base_cells, n_base, cells3, n_cells, op);
}

u64 brep_atotal_propagate_closure_3d_live(BrepCtx *ctx, BrepAtotalCadCell3 *cells3, u64 n_cells,
                                          const BrepAtotalCadAdj *adjs, u64 n_adjs) {
    if ((n_cells > 0ULL && !cells3) || (n_adjs > 0ULL && !adjs)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_PROP_CLOSURE, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_propagate_closure_3d(cells3, n_cells, adjs, n_adjs);
    }
#endif
    (void)ctx;
    return atotal_ref_propagate_closure_3d(cells3, n_cells, adjs, n_adjs);
}

u64 brep_atotal_regularize_bool_3d_live(BrepCtx *ctx, BrepAtotalPipelineCtx *ctx_at) {
    if (!atotal_ctx_ptrs_valid(ctx_at)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_REGULARIZE_3D, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_regularize_bool_3d(ctx_at);
    }
#endif
    (void)ctx;
    return atotal_ref_regularize_bool_3d(ctx_at);
}

u64 brep_atotal_extract_reg_boundary_live(BrepCtx *ctx, const BrepAtotalCadCell3 *cells3,
                                          u64 n_cells, const BrepAtotalSheet *sheets, u64 n_sheets,
                                          BrepAtotalBndBuf *out) {
    if (!out || (n_cells > 0ULL && !cells3) || (n_sheets > 0ULL && !sheets) ||
        (out->cap > 0ULL && !out->faces)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_EXTRACT_BND, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_extract_reg_boundary(cells3, n_cells, sheets, n_sheets, out);
    }
#endif
    (void)ctx;
    return atotal_ref_extract_reg_boundary(cells3, n_cells, sheets, n_sheets, out);
}

u64 brep_atotal_sort_all_branches_live(BrepCtx *ctx, const BrepAtotalBranch *branches,
                                       u64 n_branches, BrepAtotalJetSector *sectors, u64 n_sectors,
                                       u64 n_verts) {
    if ((n_branches > 0ULL && !branches) || (n_sectors > 0ULL && !sectors)) {
        return BREP_ERR_CERT_FAIL;
    }
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_SORT_BRANCHES, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_sort_all_branches(branches, n_branches, sectors, n_sectors,
                                                     n_verts);
    }
#endif
    (void)ctx;
    return atotal_ref_sort_all_branches(branches, n_branches, sectors, n_sectors, n_verts);
}

u64 brep_atotal_decompose_branch_pinch_live(BrepCtx *ctx, const BrepAtotalCadCell3 *cells3,
                                            u64 n_cells, const BrepAtotalJetSector *sectors,
                                            u64 sf, u64 sd, BrepAtotalTwinBuf *out) {
    if (!out || (n_cells > 0ULL && !cells3) || (sd > 0ULL && !sectors) ||
        (out->cap > 0ULL && !out->twins)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_DECOMPOSE_BRANCH,
                              BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_decompose_branch_pinch(cells3, n_cells, sectors, sf, sd, out);
    }
#endif
    (void)ctx;
    return atotal_ref_decompose_branch_pinch(cells3, n_cells, sectors, sf, sd, out);
}

u64 brep_atotal_decompose_cellular_pinches_live(BrepCtx *ctx, BrepAtotalPipelineCtx *ctx_at) {
    if (!atotal_ctx_ptrs_valid(ctx_at)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_DECOMPOSE_ALL, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_decompose_cellular_pinches(ctx_at);
    }
#endif
    (void)ctx;
    return atotal_ref_decompose_cellular_pinches(ctx_at);
}

u64 brep_atotal_check_one_vertex_star_live(BrepCtx *ctx, const BrepAtotalPipelineCtx *ctx_at,
                                           u64 v_idx) {
    if (!atotal_ctx_ptrs_valid(ctx_at) || v_idx >= ctx_at->n_verts) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_CHECK_ONE_VERT, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_check_one_vertex_star(ctx_at, v_idx);
    }
#endif
    (void)ctx;
    return atotal_ref_check_one_vertex_star(ctx_at, v_idx);
}

u64 brep_atotal_check_triple_vertex_star_live(BrepCtx *ctx, const BrepAtotalPipelineCtx *ctx_at) {
    if (!atotal_ctx_ptrs_valid(ctx_at)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_CHECK_TRIPLE_VERT,
                              BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_check_triple_vertex_star(ctx_at);
    }
#endif
    (void)ctx;
    return atotal_ref_check_triple_vertex_star(ctx_at);
}

u64 brep_atotal_run_boolean_pipeline_live(BrepCtx *ctx, BrepAtotalPipelineCtx *ctx_at) {
    if (!atotal_ctx_ptrs_valid(ctx_at)) return BREP_ERR_CERT_FAIL;
#if BREP_ATOTAL_HAVE_DECLS
    if (brep_atotal_x64_syms_present()) {
        brep_x64_stats_record(ctx, BREP_X64_FN_ATOTAL_RUN_PIPELINE, BREP_X64_MOD_ANALYTIC_TOTAL);
        return leanqbe_brep_atotal_run_boolean_pipeline(ctx_at);
    }
#endif
    (void)ctx;
    return atotal_ref_run_boolean_pipeline(ctx_at);
}
