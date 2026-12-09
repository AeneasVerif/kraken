"""Internal V6 C-engine templates for `scripts/opt_pack64_c.py` (100% pure bytecode)."""

_V6_MATCH_AND_LOWER_C = r"""
/* ======================== SLOT RENUMBERING + KERNEL MATCHERS + LOWERING ======================== */
static void renumber_slots_hot_zero_fn(RawProg *rp, size_t fi, uint16_t *io_ns, uint8_t *out_zero, uint8_t *out_sink, uint16_t *out_stride) {
    uint32_t end = (uint32_t)rp->n_ops;
    uint16_t ns = *io_ns, ar = rp->fns[fi].arity, frc = rp->fns[fi].ret_count;
    if (ns >= 250) { *out_sink = 254; *out_zero = 255; *out_stride = ns + 2; return; }

    uint8_t pinned[256] = {0}, written[256] = {0};
    for (uint16_t s = 0; s < ar; s++) pinned[s] = 1;
    for (uint32_t p = 0; p < end; p++) {
        const RawOp *r = &rp->ops[p];
        if (r->tag == RT_CALL && r->tgt < rp->n_fns) {
            uint16_t car = rp->fns[r->tgt].arity, crc = rp->fns[r->tgt].ret_count;
            if (car > 1) for (uint16_t k = 0; k < car && r->s0 + k < 256; k++) pinned[r->s0 + k] = 1;
            if (crc > 1) for (uint16_t k = 0; k < crc && r->s1 + k < 256; k++) pinned[r->s1 + k] = 1;
        } else if (r->tag == RT_RET) {
            if (frc > 1) for (uint16_t k = 0; k < frc && r->s0 + k < 256; k++) pinned[r->s0 + k] = 1;
        }
    }
    uint16_t total_s = ns + 2;
    uint8_t *depth = (uint8_t *)calloc(end + 1, 1);
    for (uint32_t p = 0; p < end; p++) {
        if (raw_is_branch(rp->ops[p].tag) && rp->ops[p].tgt <= p)
            for (uint32_t q = rp->ops[p].tgt; q <= p; q++) if (depth[q] < 4) depth[q]++;
    }
    uint64_t weight[256] = {0};
    for (uint32_t p = 0; p < end; p++) {
        uint64_t w = 1ULL << (depth[p] * 3);
        Live256 od, ou; raw_op_defs_uses(rp, &rp->ops[p], &od, &ou);
        for (int k = 0; k < 4; k++) {
            uint64_t m = od.w[k] | ou.w[k];
            while (m) { int b = __builtin_ctzll(m); weight[(k << 6) + b] += w; m &= m - 1; }
            if (rp->ops[p].tag != RT_CALL) {
                uint64_t dm = od.w[k];
                while (dm) { int b = __builtin_ctzll(dm); written[(k << 6) + b] = 1; dm &= dm - 1; }
            }
        }
    }
    free(depth);
    if (V6_ARM64_K8) {
        for (uint16_t s = 0; s < ns; s++) if (!written[s] && weight[s] > 0) weight[s] += (1ULL << 40);
    }

    uint16_t free_dst[256], free_src[256];
    int nd = 0, nsrc = 0;
    for (uint16_t s = 0; s < total_s; s++) if (!pinned[s]) free_dst[nd++] = s;
    for (uint16_t s = 0; s < ns; s++) if (!pinned[s]) free_src[nsrc++] = s;
    for (int i = 0; i < nsrc; i++) {
        int best = i;
        for (int j = i + 1; j < nsrc; j++) if (weight[free_src[j]] > weight[free_src[best]]) best = j;
        uint16_t t = free_src[i]; free_src[i] = free_src[best]; free_src[best] = t;
    }
    int z_idx = V6_ARM64_K8 ? (nd - 2) : ((nd >= 6) ? 4 : (nd - 2));
    int sk_idx = z_idx + 1;
    *out_zero = (uint8_t)free_dst[z_idx]; *out_sink = (uint8_t)free_dst[sk_idx];
    *out_stride = total_s; *io_ns = total_s;

    uint16_t perm[256];
    for (uint16_t s = 0; s < 256; s++) perm[s] = s;
    int di = 0;
    for (int k = 0; k < nsrc; k++) {
        while (di == z_idx || di == sk_idx) di++;
        perm[free_src[k]] = free_dst[di++];
    }
    for (uint32_t p = 0; p < end; p++) {
        RawOp *r = &rp->ops[p];
        switch (r->tag) {
            case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_AND: case RT_OR: case RT_XOR:
            case RT_SHLM: case RT_LSHR: case RT_ASHR: case RT_ROTL: case RT_ROTR:
            case RT_CMP: case RT_UDIV: case RT_SDIV: case RT_UREM: case RT_SREM: case RT_UDIV0: case RT_SDIV0:
            case RT_LD4X: case RT_LD1X: case RT_LD8X: case RT_ST4X: case RT_ST1X: case RT_ST8X:
                r->s0 = perm[r->s0]; r->s1 = perm[r->s1]; r->s2 = perm[r->s2]; break;
            case RT_NEGM: case RT_NOTM: case RT_ADDI: case RT_SUBI: case RT_MULI: case RT_ANDI: case RT_ORI: case RT_XORI:
            case RT_SHLI: case RT_LSHRI: case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
            case RT_MOV: case RT_ZEXT: case RT_SEXT: case RT_TRUNC: case RT_CMPI:
            case RT_CLZ: case RT_CTZ: case RT_POPCNT: case RT_BSWAP:
            case RT_LD1: case RT_LD2: case RT_LD4: case RT_LD8: case RT_LDBOOL: case RT_LD8D: case RT_LD4D: case RT_LD1D:
            case RT_ST1: case RT_ST2: case RT_ST4: case RT_ST8: case RT_ST8D: case RT_ST4D: case RT_ST1D:
            case RT_JEQ: case RT_JNE: case RT_JULT: case RT_JUGE: case RT_JVGT: case RT_JVGE: case RT_INCJLT:
                r->s0 = perm[r->s0]; r->s1 = perm[r->s1]; break;
            case RT_MOVI: case RT_JNZ: case RT_JEQI: case RT_JNEI: case RT_JTST: case RT_JNTST: case RT_JSGT8: case RT_JSLT8:
                r->s0 = perm[r->s0]; break;
            case RT_SELECT: case RT_UMULW: case RT_SMULW:
                r->s0 = perm[r->s0]; r->s1 = perm[r->s1]; r->s2 = perm[r->s2]; r->s3 = perm[r->s3]; break;
            case RT_ADDC: case RT_SUBB:
                r->s0 = perm[r->s0]; r->s1 = perm[r->s1]; r->s2 = perm[r->s2]; r->s3 = perm[r->s3]; r->s4 = perm[r->s4]; break;
            case RT_CALL:
                if (r->tgt < rp->n_fns) {
                    if (rp->fns[r->tgt].arity == 1) r->s0 = perm[r->s0];
                    if (rp->fns[r->tgt].ret_count == 1) r->s1 = perm[r->s1];
                }
                break;
            case RT_RET: if (frc == 1) r->s0 = perm[r->s0]; break;
            case RT_LIMB_KERN: {
                uint8_t kA = (r->aux1 >> 2) & 3, kB = (r->aux1 >> 4) & 3;
                uint16_t pA = (uint16_t)(r->imm & 0xffffU), lA = (uint16_t)((r->imm >> 16) & 0xffffU);
                uint16_t pB = (uint16_t)((r->imm >> 32) & 0xffffU), lB = (uint16_t)((r->imm >> 48) & 0xffffU);
                r->s0 = perm[r->s0]; r->s1 = perm[r->s1]; r->s2 = perm[r->s2]; r->s3 = perm[r->s3];
                if (kA >= 1) pA = perm[pA];
                if (kA == 2) lA = perm[lA];
                if (kB >= 1) pB = perm[pB];
                if (kB == 2) lB = perm[lB];
                r->imm = (uint64_t)pA | ((uint64_t)lA << 16) | ((uint64_t)pB << 32) | ((uint64_t)lB << 48);
                break;
            }
            default: break;
        }
    }
    if (rp->kernels) {
        for (size_t ki = 0; ki < rp->n_kernels; ki++)
            if (rp->kernels[ki].valid) v6_map_kslots(&rp->kernels[ki], 0, perm);
    }
}

static inline int raw_is_pure_dead_elim(uint8_t tag) {
    switch (tag) {
        case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_NEGM: case RT_NOTM:
        case RT_AND: case RT_OR: case RT_XOR: case RT_SHLM: case RT_LSHR: case RT_ASHR: case RT_ROTL: case RT_ROTR:
        case RT_ADDI: case RT_SUBI: case RT_MULI: case RT_ANDI: case RT_ORI: case RT_XORI:
        case RT_SHLI: case RT_LSHRI: case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
        case RT_MOV: case RT_MOVI: case RT_CMP: case RT_CMPI: case RT_SELECT:
        case RT_ZEXT: case RT_SEXT: case RT_TRUNC: case RT_CLZ: case RT_CTZ: case RT_POPCNT: case RT_BSWAP:
            return 1;
        default: return 0;
    }
}
static inline int raw_produces_u32(const RawOp *r) {
    switch (r->tag) {
        case RT_LD1: case RT_LD2: case RT_LD4: case RT_LDBOOL: case RT_LD4X: case RT_LD1X: case RT_LD4D: case RT_LD1D:
        case RT_CMP: case RT_CMPI: case RT_CLZ: case RT_CTZ: case RT_POPCNT: return 1;
        case RT_MOVI: case RT_ANDI: return r->imm <= 0xffffffffULL;
        case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_ADDI: case RT_SUBI: case RT_MULI:
        case RT_SHLM: case RT_SHLI: case RT_TRUNC: case RT_NEGM: case RT_NOTM: return r->mask <= 0xffffffffULL;
        default: return 0;
    }
}
static inline uint8_t cm_get(const uint8_t *cmap, const uint64_t *dirty, uint16_t s) {
    return (s < 256 && ((dirty[s >> 6] >> (s & 63)) & 1ULL)) ? cmap[s] : (uint8_t)s;
}
static void rewrite_reads(RawOp *r, const uint8_t *cmap, const uint64_t *dirty) {
    switch (r->tag) {
        case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_AND: case RT_OR: case RT_XOR:
        case RT_SHLM: case RT_LSHR: case RT_ASHR: case RT_ROTL: case RT_ROTR:
        case RT_CMP: case RT_UDIV: case RT_SDIV: case RT_UREM: case RT_SREM: case RT_UDIV0: case RT_SDIV0:
        case RT_LD4X: case RT_LD1X: case RT_LD8X: r->s1 = cm_get(cmap, dirty, r->s1); r->s2 = cm_get(cmap, dirty, r->s2); break;
        case RT_NEGM: case RT_NOTM: case RT_ADDI: case RT_SUBI: case RT_MULI: case RT_ANDI: case RT_ORI: case RT_XORI:
        case RT_SHLI: case RT_LSHRI: case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
        case RT_MOV: case RT_ZEXT: case RT_SEXT: case RT_TRUNC: case RT_CMPI:
        case RT_CLZ: case RT_CTZ: case RT_POPCNT: case RT_BSWAP:
        case RT_LD1: case RT_LD2: case RT_LD4: case RT_LD8: case RT_LDBOOL: case RT_LD8D: case RT_LD4D: case RT_LD1D: r->s1 = cm_get(cmap, dirty, r->s1); break;
        case RT_SELECT: r->s1 = cm_get(cmap, dirty, r->s1); r->s2 = cm_get(cmap, dirty, r->s2); r->s3 = cm_get(cmap, dirty, r->s3); break;
        case RT_UMULW: case RT_SMULW: r->s2 = cm_get(cmap, dirty, r->s2); r->s3 = cm_get(cmap, dirty, r->s3); break;
        case RT_ADDC: case RT_SUBB: r->s2 = cm_get(cmap, dirty, r->s2); r->s3 = cm_get(cmap, dirty, r->s3); r->s4 = cm_get(cmap, dirty, r->s4); break;
        case RT_ST1: case RT_ST2: case RT_ST4: case RT_ST8: case RT_ST8D: case RT_ST4D: case RT_ST1D:
        case RT_JEQ: case RT_JNE: case RT_JULT: case RT_JUGE: case RT_JVGT: case RT_JVGE:
            r->s0 = cm_get(cmap, dirty, r->s0); r->s1 = cm_get(cmap, dirty, r->s1); break;
        case RT_ST4X: case RT_ST1X: case RT_ST8X: r->s0 = cm_get(cmap, dirty, r->s0); r->s1 = cm_get(cmap, dirty, r->s1); r->s2 = cm_get(cmap, dirty, r->s2); break;
        case RT_JNZ: case RT_JEQI: case RT_JNEI: case RT_JTST: case RT_JNTST: case RT_JSGT8: case RT_JSLT8:
            r->s0 = cm_get(cmap, dirty, r->s0); break;
        case RT_INCJLT: r->s1 = cm_get(cmap, dirty, r->s1); break;
        default: break;
    }
}

static int v6_region_isolated(const RawProg *rp, uint32_t st, uint32_t len) {
    uint32_t en = st + len;
    for (uint32_t p = 0; p < (uint32_t)rp->n_ops; p++) {
        if (p >= st && p < en) continue;
        if (raw_is_branch(rp->ops[p].tag) && rp->ops[p].tgt > st && rp->ops[p].tgt < en) return 0;
    }
    return 1;
}

static int v6_check_loop_wr(const RawProg *rp, const Live256 *lv_exit, uint32_t st, uint32_t len,
                            const uint16_t *invs, int n_inv, const uint16_t *outs, int n_out) {
    Live256 wr = {{0}};
    for (uint32_t k = 0; k < len; k++) {
        Live256 od, ou; raw_op_defs_uses(rp, &rp->ops[st + k], &od, &ou);
        lv_or_into(&wr, &od);
    }
    for (int i = 0; i < n_inv; i++) if (lv_get(&wr, invs[i])) return 0;
    Live256 allow = {{0}};
    for (int i = 0; i < n_out; i++) lv_set(&allow, outs[i]);
    for (int w = 0; w < 4; w++) if ((wr.w[w] & lv_exit->w[w] & ~allow.w[w]) != 0) return 0;
    return 1;
}

static int v6_unique_defs(const RawProg *rp, const RawOp *o, uint32_t n) {
    Live256 seen = {{0}};
    for (uint32_t p = 0; p < n; p++) {
        Live256 od, ou; raw_op_defs_uses(rp, &o[p], &od, &ou);
        for (int w = 0; w < 4; w++) {
            if (seen.w[w] & od.w[w]) return 0;
            seen.w[w] |= od.w[w];
        }
    }
    return 1;
}

static int v6_no_write(const RawProg *rp, const RawOp *o, uint32_t n, uint16_t slot) {
    for (uint32_t p = 0; p < n; p++) {
        Live256 od, ou; raw_op_defs_uses(rp, &o[p], &od, &ou);
        if (lv_get(&od, slot)) return 0;
    }
    return 1;
}

static int try_emit_std_kernel(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t en, uint8_t sink, UOp *u) {
    uint32_t L = en - st;
    if (L < 4 || L > 22) return 0;
    const RawOp *ops = &rp->ops[st];
    if (ops[L - 1].tgt != st) return 0;
    /* 1. memfill u32/u64 */
    if (L == 4 && ops[0].tag == RT_SHLI && ops[0].mask == ~0ULL && (ops[0].aux1 == 2 || ops[0].aux1 == 3) &&
        ops[1].tag == RT_ADDM && ops[1].mask == ~0ULL && ((ops[1].s1 == ops[0].s0) ^ (ops[1].s2 == ops[0].s0)) &&
        ((ops[0].aux1 == 2 && ops[2].tag == RT_ST4) || (ops[0].aux1 == 3 && ops[2].tag == RT_ST8)) &&
        ops[2].s1 == ops[1].s0 && ops[3].tag == RT_INCJLT && ops[3].s0 == ops[0].s1) {
        uint16_t idx=ops[3].s0, lim=ops[3].s1, base=(ops[1].s1==ops[0].s0)?ops[1].s2:ops[1].s1, val=ops[2].s0, t0=ops[0].s0, ad=ops[1].s0;
        uint16_t invs[3]={lim,base,val}, outs[3]={idx,ad,t0};
        if (idx!=base && idx!=val && idx!=lim && t0!=base && t0!=val && t0!=lim && t0!=idx &&
            ad!=base && ad!=val && ad!=lim && ad!=idx && v6_region_isolated(rp,st,4) &&
            v6_check_loop_wr(rp,&live_out[en-1],st,4,invs,3,outs,3)) {
            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_memfill_loop; u->fb_slots=2; u->fb_broff=-1; u->out_slot=255;
            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)base; u->payload[3]=(uint8_t)val;
            u->payload[4]=(ops[0].aux1==3)?8:4; u->payload[5]=0;
            u->payload[6]=lv_get(&live_out[en-1],ad)?(uint8_t)ad:sink; u->payload[7]=lv_get(&live_out[en-1],t0)?(uint8_t)t0:sink;
            return 1;
        }
    }
    if (L == 5 && ops[0].tag == RT_SHLI && ops[0].mask == ~0ULL && (ops[0].aux1 == 2 || ops[0].aux1 == 3) &&
        ops[1].tag == RT_ADDM && ops[1].mask == ~0ULL && ((ops[1].s1 == ops[0].s0) ^ (ops[1].s2 == ops[0].s0)) &&
        ops[2].tag == RT_MOVI && ops[2].imm <= 0xffffffffULL &&
        ((ops[0].aux1 == 2 && ops[3].tag == RT_ST4) || (ops[0].aux1 == 3 && ops[3].tag == RT_ST8)) &&
        ops[3].s0 == ops[2].s0 && ops[3].s1 == ops[1].s0 && ops[4].tag == RT_INCJLT && ops[4].s0 == ops[0].s1) {
        uint16_t idx=ops[4].s0, lim=ops[4].s1, base=(ops[1].s1==ops[0].s0)?ops[1].s2:ops[1].s1, t0=ops[0].s0, ad=ops[1].s0, vm=ops[2].s0;
        uint16_t invs[2]={lim,base}, outs[4]={idx,ad,t0,vm};
        if (idx!=base && idx!=lim && t0!=base && t0!=lim && t0!=idx && ad!=base && ad!=lim && ad!=idx &&
            vm!=base && vm!=lim && vm!=idx && vm!=ad && vm!=t0 && v6_region_isolated(rp,st,5) &&
            v6_check_loop_wr(rp,&live_out[en-1],st,5,invs,2,outs,4)) {
            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_memfill_loop; u->fb_slots=2; u->fb_broff=-1; u->out_slot=255;
            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)base; u->payload[4]=(ops[0].aux1==3)?8:4; u->payload[5]=1;
            u->payload[6]=lv_get(&live_out[en-1],ad)?(uint8_t)ad:sink; u->payload[7]=lv_get(&live_out[en-1],t0)?(uint8_t)t0:sink;
            put_u32(u->payload+8,(uint32_t)ops[2].imm); u->payload[12]=lv_get(&live_out[en-1],vm)?(uint8_t)vm:sink;
            return 1;
        }
    }
    /* 5. LimbKernel: shl1 */
    if (L == 8 && ops[0].tag == RT_SHLI && ops[0].aux1 == 3 && ops[0].mask == ~0ULL &&
        ops[1].tag == RT_ADDM && ops[1].mask == ~0ULL && ((ops[1].s1 == ops[0].s0) ^ (ops[1].s2 == ops[0].s0)) &&
        ops[2].tag == RT_LD8 && ops[2].mask == ~0ULL && ops[2].s1 == ops[1].s0 &&
        ops[3].tag == RT_SHLI && ops[3].aux1 == 1 && ops[3].mask == ~0ULL && ops[3].s1 == ops[2].s0 &&
        ops[4].tag == RT_OR && ((ops[4].s1 == ops[3].s0) ^ (ops[4].s2 == ops[3].s0)) &&
        ops[5].tag == RT_ST8 && ops[5].s0 == ops[4].s0 && ops[5].s1 == ops[1].s0 &&
        ops[6].tag == RT_LSHRI && ops[6].aux1 == 63 && ops[6].s1 == ops[2].s0 &&
        ops[7].tag == RT_INCJLT && ops[7].s0 == ops[0].s1) {
        uint16_t idx=ops[7].s0, lim=ops[7].s1, base=(ops[1].s1==ops[0].s0)?ops[1].s2:ops[1].s1, carry=(ops[4].s1==ops[3].s0)?ops[4].s2:ops[4].s1;
        uint16_t invs[2]={lim,base}, outs[2]={idx,carry};
        if (ops[6].s0==carry && ops[4].s0==carry && idx!=lim && idx!=base && idx!=carry && base!=carry &&
            v6_unique_defs(rp,ops,4) && v6_no_write(rp,ops,4,idx) && v6_no_write(rp,ops,4,carry) &&
            v6_region_isolated(rp,st,8) && v6_check_loop_wr(rp,&live_out[en-1],st,8,invs,2,outs,2)) {
            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_shl1_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)base; u->payload[3]=(uint8_t)carry;
            return 1;
        }
    }
    /* 6. LimbKernel: subb */
    if (L == 8 && ops[0].tag == RT_SHLI && ops[0].aux1 == 3 && ops[0].mask == ~0ULL &&
        ops[1].tag == RT_ADDM && ops[1].mask == ~0ULL && ((ops[1].s1 == ops[0].s0) ^ (ops[1].s2 == ops[0].s0)) &&
        ops[2].tag == RT_LD8 && ops[2].mask == ~0ULL && ops[2].s1 == ops[1].s0 &&
        ops[3].tag == RT_ADDM && ops[3].mask == ~0ULL && ((ops[3].s1 == ops[0].s0) ^ (ops[3].s2 == ops[0].s0)) &&
        ops[4].tag == RT_LD8 && ops[4].mask == ~0ULL && ops[4].s1 == ops[3].s0 &&
        ops[5].tag == RT_SUBB && ops[5].mask == ~0ULL && ops[5].s2 == ops[2].s0 && ops[5].s3 == ops[4].s0 &&
        ops[5].s1 == ops[5].s4 && ops[6].tag == RT_ST8 && ops[6].s0 == ops[5].s0 && ops[6].s1 == ops[1].s0 &&
        ops[7].tag == RT_INCJLT && ops[7].s0 == ops[0].s1) {
        uint16_t idx=ops[7].s0, lim=ops[7].s1, abase=(ops[1].s1==ops[0].s0)?ops[1].s2:ops[1].s1, bbase=(ops[3].s1==ops[0].s0)?ops[3].s2:ops[3].s1, borrow=ops[5].s1;
        uint16_t invs[3]={lim,abase,bbase}, outs[2]={idx,borrow};
        if (idx!=lim && idx!=abase && idx!=bbase && idx!=borrow && abase!=borrow && bbase!=borrow &&
            v6_unique_defs(rp,ops,6) && v6_no_write(rp,ops,6,idx) && v6_no_write(rp,ops,5,borrow) &&
            ops[5].s0!=ops[1].s0 && borrow!=ops[1].s0 &&
            v6_region_isolated(rp,st,8) && v6_check_loop_wr(rp,&live_out[en-1],st,8,invs,3,outs,2)) {
            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_subb_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)abase; u->payload[3]=(uint8_t)bbase; u->payload[4]=(uint8_t)borrow;
            return 1;
        }
    }
    return 0;
}

static int try_emit_limb_addsub4_v6(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t fn_end, UOp *u) {
    if (st + 37 > fn_end) return 0;
    const RawOp *o = &rp->ops[st];
    if (o[35].tag!=RT_ADDI || o[35].imm!=4 || o[35].mask!=~0ULL || o[35].s0!=o[35].s1 ||
        o[36].tag!=RT_JULT || o[36].tgt!=st || o[36].s0!=o[35].s0) return 0;
    uint8_t op_tag = o[5].tag;
    if (!((op_tag==RT_ADDC && o[5].aux1==64) || op_tag==RT_SUBB) || o[5].mask!=~0ULL) return 0;
    uint16_t idx = o[35].s0, lim = o[36].s1;
    if (o[0].tag!=RT_SHLI || o[0].aux1!=3 || o[0].mask!=~0ULL || o[0].s1!=idx ||
        o[1].tag!=RT_ADDM || o[1].mask!=~0ULL || !((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) ||
        o[2].tag!=RT_LD8 || o[2].mask!=~0ULL || o[2].s1!=o[1].s0 ||
        o[3].tag!=RT_ADDM || o[3].mask!=~0ULL || !((o[3].s1==o[0].s0)^(o[3].s2==o[0].s0)) ||
        o[4].tag!=RT_LD8 || o[4].mask!=~0ULL || o[4].s1!=o[3].s0 ||
        o[6].tag!=RT_ADDM || o[6].mask!=~0ULL || !((o[6].s1==o[0].s0)^(o[6].s2==o[0].s0)) ||
        o[7].tag!=RT_ST8 || o[7].s0!=o[5].s0 || o[7].s1!=o[6].s0) return 0;
    uint16_t abase = (o[1].s1==o[0].s0)?o[1].s2:o[1].s1, bbase = (o[3].s1==o[0].s0)?o[3].s2:o[3].s1, obase = (o[6].s1==o[0].s0)?o[6].s2:o[6].s1;
    uint16_t va0 = o[2].s0, vb0 = o[4].s0, c0 = o[5].s4, ccur = o[5].s1;
    if (op_tag==RT_ADDC ? !((o[5].s2==va0&&o[5].s3==vb0)||(o[5].s2==vb0&&o[5].s3==va0)) : !(o[5].s2==va0&&o[5].s3==vb0)) return 0;
    if (!v6_unique_defs(rp, o, 7) || !v6_no_write(rp, o, 5, c0) || !v6_no_write(rp, o, 35, idx)) return 0;
    for (uint32_t k = 1; k < 4; k++) {
        const RawOp *l = &o[8 + (k - 1) * 9];
        if (l[0].tag!=RT_ADDI || l[0].imm!=k || l[0].mask!=~0ULL || l[0].s1!=idx ||
            l[1].tag!=RT_SHLI || l[1].aux1!=3 || l[1].mask!=~0ULL || l[1].s1!=l[0].s0 ||
            l[2].tag!=RT_ADDM || l[2].mask!=~0ULL || !((l[2].s1==l[1].s0&&l[2].s2==abase)||(l[2].s2==l[1].s0&&l[2].s1==abase)) ||
            l[3].tag!=RT_LD8 || l[3].mask!=~0ULL || l[3].s1!=l[2].s0 ||
            l[4].tag!=RT_ADDM || l[4].mask!=~0ULL || !((l[4].s1==l[1].s0&&l[4].s2==bbase)||(l[4].s2==l[1].s0&&l[4].s1==bbase)) ||
            l[5].tag!=RT_LD8 || l[5].mask!=~0ULL || l[5].s1!=l[4].s0 ||
            l[6].tag!=op_tag || l[6].mask!=~0ULL || (op_tag==RT_ADDC && l[6].aux1!=64) || l[6].s4!=ccur ||
            l[7].tag!=RT_ADDM || l[7].mask!=~0ULL || !((l[7].s1==l[1].s0&&l[7].s2==obase)||(l[7].s2==l[1].s0&&l[7].s1==obase)) ||
            l[8].tag!=RT_ST8 || l[8].s0!=l[6].s0 || l[8].s1!=l[7].s0) return 0;
        uint16_t vak = l[3].s0, vbk = l[5].s0;
        if (op_tag==RT_ADDC ? !((l[6].s2==vak&&l[6].s3==vbk)||(l[6].s2==vbk&&l[6].s3==vak)) : !(l[6].s2==vak&&l[6].s3==vbk)) return 0;
        if (!v6_unique_defs(rp, l, 8) || !v6_no_write(rp, l, 6, ccur)) return 0;
        ccur = l[6].s1;
    }
    if (ccur != c0 || idx == c0 || !v6_region_isolated(rp, st, 37)) return 0;
    uint16_t invs[4] = {lim, abase, bbase, obase}, outs[2] = {idx, c0};
    if (!v6_check_loop_wr(rp, &live_out[st + 36], st, 37, invs, 4, outs, 2)) return 0;
    memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_addsub4_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
    u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)abase; u->payload[3]=(uint8_t)bbase;
    u->payload[4]=(uint8_t)obase; u->payload[5]=(uint8_t)c0; u->payload[6]=(op_tag==RT_SUBB)?1:0;
    return 37;
}

static int try_emit_limb_mul_v6(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t fn_end, UOp *u) {
    const RawOp *o = &rp->ops[st];
    if (st + 9 > fn_end || o[0].tag!=RT_SHLI || o[0].aux1!=3 || o[0].mask!=~0ULL ||
        o[1].tag!=RT_ADDM || o[1].mask!=~0ULL || !((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) ||
        o[2].tag!=RT_LD8 || o[2].mask!=~0ULL || o[2].s1!=o[1].s0 || o[3].tag!=RT_UMULW || o[3].aux1!=64 || o[3].mask!=~0ULL ||
        !((o[3].s2==o[2].s0)^(o[3].s3==o[2].s0))) return 0;
    uint32_t d = (o[4].tag==RT_MOVI && o[4].imm==0) ? 1 : 0;
    uint16_t idx = o[0].s1, bbase = (o[1].s1==o[0].s0)?o[1].s2:o[1].s1, ai = (o[3].s2==o[2].s0)?o[3].s3:o[3].s2;
    uint16_t lo0 = o[3].s0, hi0 = o[3].s1;
    if (st + 9 + d > fn_end || o[4+d].tag!=RT_ADDC || o[4+d].aux1!=64 || o[4+d].mask!=~0ULL ||
        !((o[4+d].s2==lo0)^(o[4+d].s3==lo0)) || o[5+d].tag!=RT_ADDM || o[5+d].mask!=~0ULL ||
        !((o[5+d].s1==o[0].s0)^(o[5+d].s2==o[0].s0)) || o[6+d].tag!=RT_ST8 || o[6+d].s0!=o[4+d].s0 || o[6+d].s1!=o[5+d].s0) return 0;
    uint16_t carry = (o[4+d].s2==lo0)?o[4+d].s3:o[4+d].s2, c0 = o[4+d].s1, z = o[4+d].s4;
    uint16_t obase = (o[5+d].s1==o[0].s0)?o[5+d].s2:o[5+d].s1;
    if (d && z != o[4].s0) return 0;
    if (!v6_unique_defs(rp, o, 7 + d) || !v6_no_write(rp, o, 4 + d, carry)) return 0;
    if (d && (z == idx || z == carry)) return 0;
    /* 1x mul1 (9 or 10 ops) */
    if (o[7+d].tag==RT_ADDC && o[7+d].aux1==64 && o[7+d].mask==~0ULL && o[7+d].s0==carry && o[7+d].s4==c0 &&
        ((o[7+d].s2==hi0&&o[7+d].s3==z)||(o[7+d].s2==z&&o[7+d].s3==hi0)) &&
        o[8+d].tag==RT_INCJLT && o[8+d].tgt==st && o[8+d].s0==idx &&
        v6_no_write(rp, o, 8 + d, idx) && idx!=carry && v6_region_isolated(rp, st, 9 + d)) {
        uint16_t lim = o[8+d].s1; uint32_t L = 9 + d;
        uint16_t invs[5] = {lim, bbase, obase, ai, z}, outs[3] = {idx, carry, z};
        if (v6_check_loop_wr(rp, &live_out[st+L-1], st, L, invs, d ? 4 : 5, outs, d ? 3 : 2)) {
            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_mul1_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)bbase; u->payload[3]=(uint8_t)obase;
            u->payload[4]=(uint8_t)ai; u->payload[5]=(uint8_t)carry; u->payload[6]=(uint8_t)z; u->payload[7]=(uint8_t)d;
            return (int)L;
        }
    }
    /* 4x mul1 (34 or 35 ops) */
    uint32_t L4 = 34 + d;
    if (st + L4 <= fn_end && v6_no_write(rp, o, 32 + d, idx)) {
        uint16_t hprev = hi0, cprev = c0;
        for (uint32_t k = 1; k < 4; k++) {
            const RawOp *l = &o[7 + d + (k - 1) * 8];
            if (l[0].tag!=RT_ADDI || l[0].imm!=k || l[0].mask!=~0ULL || l[0].s1!=idx ||
                l[1].tag!=RT_SHLI || l[1].aux1!=3 || l[1].mask!=~0ULL || l[1].s1!=l[0].s0 ||
                l[2].tag!=RT_ADDM || l[2].mask!=~0ULL || !((l[2].s1==l[1].s0&&l[2].s2==bbase)||(l[2].s2==l[1].s0&&l[2].s1==bbase)) ||
                l[3].tag!=RT_LD8 || l[3].mask!=~0ULL || l[3].s1!=l[2].s0 ||
                l[4].tag!=RT_UMULW || l[4].aux1!=64 || l[4].mask!=~0ULL || !((l[4].s2==l[3].s0&&l[4].s3==ai)||(l[4].s3==l[3].s0&&l[4].s2==ai)) ||
                l[5].tag!=RT_ADDC || l[5].aux1!=64 || l[5].mask!=~0ULL || l[5].s4!=cprev ||
                !((l[5].s2==l[4].s0&&l[5].s3==hprev)||(l[5].s3==l[4].s0&&l[5].s2==hprev)) ||
                l[6].tag!=RT_ADDM || l[6].mask!=~0ULL || !((l[6].s1==l[1].s0&&l[6].s2==obase)||(l[6].s2==l[1].s0&&l[6].s1==obase)) ||
                l[7].tag!=RT_ST8 || l[7].s0!=l[5].s0 || l[7].s1!=l[6].s0) return 0;
            if (!v6_unique_defs(rp, l, 7) || !v6_no_write(rp, l, 6, hprev) || !v6_no_write(rp, l, 5, cprev) || !v6_no_write(rp, l, 7, z)) return 0;
            hprev = l[4].s1; cprev = l[5].s1;
        }
        const RawOp *t = &o[31 + d];
        if (t[0].tag==RT_ADDC && t[0].aux1==64 && t[0].mask==~0ULL && t[0].s0==carry && t[0].s4==cprev &&
            ((t[0].s2==hprev&&t[0].s3==z)||(t[0].s2==z&&t[0].s3==hprev)) &&
            t[1].tag==RT_ADDI && t[1].imm==4 && t[1].mask==~0ULL && t[1].s0==idx && t[1].s1==idx &&
            t[2].tag==RT_JULT && t[2].tgt==st && t[2].s0==idx && idx!=carry && v6_region_isolated(rp, st, L4)) {
            uint16_t lim = t[2].s1;
            uint16_t invs[5] = {lim, bbase, obase, ai, z}, outs[3] = {idx, carry, z};
            if (v6_check_loop_wr(rp, &live_out[st+L4-1], st, L4, invs, d ? 4 : 5, outs, d ? 3 : 2)) {
                memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_mul4_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
                u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)bbase; u->payload[3]=(uint8_t)obase;
                u->payload[4]=(uint8_t)ai; u->payload[5]=(uint8_t)carry; u->payload[6]=(uint8_t)z; u->payload[7]=(uint8_t)d;
                return (int)L4;
            }
        }
    }
    return 0;
}

static int try_emit_mulsub_v6(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t fn_end, UOp *u) {
    const RawOp *o = &rp->ops[st];
    if (st + 12 > fn_end || o[0].tag!=RT_SHLI || o[0].aux1!=3 || o[0].mask!=~0ULL ||
        o[1].tag!=RT_ADDM || o[1].mask!=~0ULL || !((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) ||
        o[2].tag!=RT_LD8 || o[2].mask!=~0ULL || o[2].s1!=o[1].s0 || o[3].tag!=RT_UMULW || o[3].aux1!=64 || o[3].mask!=~0ULL ||
        !((o[3].s2==o[2].s0)^(o[3].s3==o[2].s0)) ||
        o[4].tag!=RT_ADDC || o[4].aux1!=64 || o[4].mask!=~0ULL || !((o[4].s2==o[3].s0)^(o[4].s3==o[3].s0))) return 0;
    uint16_t idx = o[0].s1, bbase = (o[1].s1==o[0].s0)?o[1].s2:o[1].s1, qh = (o[3].s2==o[2].s0)?o[3].s3:o[3].s2;
    uint16_t bo = (o[4].s2==o[3].s0)?o[4].s3:o[4].s2, z = o[4].s4;
    if (!v6_unique_defs(rp, o, 5) || !v6_no_write(rp, o, 4, bo)) return 0;
    /* 1x mulsub (12 ops) */
    if (o[5].tag==RT_ADDM && o[5].mask==~0ULL && ((o[5].s1==o[0].s0)^(o[5].s2==o[0].s0)) &&
        o[6].tag==RT_LD8 && o[6].mask==~0ULL && o[6].s1==o[5].s0 &&
        o[7].tag==RT_SUBB && o[7].mask==~0ULL && o[7].s2==o[6].s0 && o[7].s3==o[4].s0 && o[7].s4==z &&
        o[8].tag==RT_ST8 && o[8].s0==o[7].s0 && o[8].s1==o[5].s0 &&
        o[9].tag==RT_ADDC && o[9].aux1==64 && o[9].mask==~0ULL && o[9].s4==o[4].s1 &&
        ((o[9].s2==o[3].s1&&o[9].s3==z)||(o[9].s2==z&&o[9].s3==o[3].s1)) &&
        o[10].tag==RT_ADDC && o[10].aux1==64 && o[10].mask==~0ULL && o[10].s0==bo && o[10].s4==o[7].s1 &&
        ((o[10].s2==o[9].s0&&o[10].s3==z)||(o[10].s2==z&&o[10].s3==o[9].s0)) &&
        o[11].tag==RT_INCJLT && o[11].tgt==st && o[11].s0==idx && idx!=bo && v6_region_isolated(rp, st, 12)) {
        uint16_t nb = o[11].s1, ubase = (o[5].s1==o[0].s0)?o[5].s2:o[5].s1;
        uint16_t invs[5] = {nb, bbase, ubase, qh, z}, outs[2] = {idx, bo};
        if (v6_unique_defs(rp, o, 10) && v6_no_write(rp, o, 11, idx) && v6_no_write(rp, o, 10, bo) &&
            v6_check_loop_wr(rp, &live_out[st+11], st, 12, invs, 5, outs, 2)) {
            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_mulsub1_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)nb; u->payload[2]=(uint8_t)bbase; u->payload[3]=(uint8_t)ubase;
            u->payload[4]=(uint8_t)qh; u->payload[5]=(uint8_t)bo; u->payload[6]=(uint8_t)z;
            return 12;
        }
    }
    /* 4x mulsub (44 ops) */
    if (st + 44 <= fn_end && v6_no_write(rp, o, 41, idx)) {
        uint16_t shs[4], ps[4], hprev = o[3].s1, cprev = o[4].s1;
        shs[0] = o[0].s0; ps[0] = o[4].s0;
        for (uint32_t k = 1; k < 4; k++) {
            const RawOp *l = &o[5 + (k - 1) * 6];
            if (l[0].tag!=RT_ADDI || l[0].imm!=k || l[0].mask!=~0ULL || l[0].s1!=idx ||
                l[1].tag!=RT_SHLI || l[1].aux1!=3 || l[1].mask!=~0ULL || l[1].s1!=l[0].s0 ||
                l[2].tag!=RT_ADDM || l[2].mask!=~0ULL || !((l[2].s1==l[1].s0&&l[2].s2==bbase)||(l[2].s2==l[1].s0&&l[2].s1==bbase)) ||
                l[3].tag!=RT_LD8 || l[3].mask!=~0ULL || l[3].s1!=l[2].s0 ||
                l[4].tag!=RT_UMULW || l[4].aux1!=64 || l[4].mask!=~0ULL || !((l[4].s2==l[3].s0&&l[4].s3==qh)||(l[4].s3==l[3].s0&&l[4].s2==qh)) ||
                l[5].tag!=RT_ADDC || l[5].aux1!=64 || l[5].mask!=~0ULL || l[5].s4!=cprev ||
                !((l[5].s2==l[4].s0&&l[5].s3==hprev)||(l[5].s3==l[4].s0&&l[5].s2==hprev))) return 0;
            if (!v6_unique_defs(rp, l, 6) || !v6_no_write(rp, l, 6, hprev) || !v6_no_write(rp, l, 5, cprev)) return 0;
            for (uint32_t m = 0; m < k; m++) if (!v6_no_write(rp, l, 6, shs[m]) || !v6_no_write(rp, l, 6, ps[m])) return 0;
            shs[k] = l[1].s0; ps[k] = l[5].s0; hprev = l[4].s1; cprev = l[5].s1;
        }
        if (o[23].tag!=RT_ADDC || o[23].aux1!=64 || o[23].mask!=~0ULL || o[23].s4!=cprev ||
            !((o[23].s2==hprev&&o[23].s3==z)||(o[23].s2==z&&o[23].s3==hprev))) return 0;
        uint16_t chi = o[23].s0, ubase = 0xffff, brp = z;
        for (int m = 0; m < 4; m++) if (chi == shs[m] || chi == ps[m]) return 0;
        for (uint32_t k = 0; k < 4; k++) {
            const RawOp *l = &o[24 + k * 4];
            if (l[0].tag!=RT_ADDM || l[0].mask!=~0ULL || !((l[0].s1==shs[k])^(l[0].s2==shs[k])) ||
                l[1].tag!=RT_LD8 || l[1].mask!=~0ULL || l[1].s1!=l[0].s0 ||
                l[2].tag!=RT_SUBB || l[2].mask!=~0ULL || l[2].s2!=l[1].s0 || l[2].s3!=ps[k] || l[2].s4!=brp ||
                l[3].tag!=RT_ST8 || l[3].s0!=l[2].s0 || l[3].s1!=l[0].s0) return 0;
            if (!v6_unique_defs(rp, l, 3) || !v6_no_write(rp, l, 3, chi) || !v6_no_write(rp, l, 2, brp)) return 0;
            for (uint32_t m = k; m < 4; m++) if (!v6_no_write(rp, l, 3, ps[m]) || (m > k && !v6_no_write(rp, l, 3, shs[m]))) return 0;
            uint16_t ub = (l[0].s1==shs[k])?l[0].s2:l[0].s1;
            if (k == 0) ubase = ub; else if (ub != ubase) return 0;
            brp = l[2].s1;
        }
        if (o[40].tag==RT_ADDC && o[40].aux1==64 && o[40].mask==~0ULL && o[40].s0==bo && o[40].s4==brp &&
            ((o[40].s2==chi&&o[40].s3==z)||(o[40].s2==z&&o[40].s3==chi)) &&
            o[41].tag==RT_ADDI && o[41].imm==4 && o[41].mask==~0ULL && o[41].s0==idx && o[41].s1==idx &&
            o[42].tag==RT_ADDI && o[42].imm==4 && o[42].mask==~0ULL && o[42].s1==idx &&
            o[43].tag==RT_JUGE && o[43].tgt==st && o[43].s1==o[42].s0 && idx!=bo && v6_region_isolated(rp, st, 44)) {
            uint16_t nb = o[43].s0;
            uint16_t invs[5] = {nb, bbase, ubase, qh, z}, outs[2] = {idx, bo};
            if (v6_check_loop_wr(rp, &live_out[st+43], st, 44, invs, 5, outs, 2)) {
                memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_mulsub4_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
                u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)nb; u->payload[2]=(uint8_t)bbase; u->payload[3]=(uint8_t)ubase;
                u->payload[4]=(uint8_t)qh; u->payload[5]=(uint8_t)bo; u->payload[6]=(uint8_t)z;
                return 44;
            }
        }
    }
    return 0;
}

static int try_emit_limb_addc_cond_kernel(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t fn_end, UOp *u) {
    if (st + 17 > fn_end) return 0;
    const RawOp *o = &rp->ops[st];
    if (!(o[0].tag==RT_JULT && o[0].tgt==st+3 && o[1].tag==RT_MOVI && o[1].imm==0 && o[2].tag==RT_JMP && o[2].tgt==st+6 &&
          o[3].tag==RT_SHLI && o[3].aux1==3 && o[3].mask==~0ULL && o[4].tag==RT_ADDM && o[4].mask==~0ULL && o[5].tag==RT_LD8 && o[5].mask==~0ULL && o[5].s1==o[4].s0 &&
          o[6].tag==RT_JULT && o[6].tgt==st+9 && o[7].tag==RT_MOVI && o[7].imm==0 && o[8].tag==RT_JMP && o[8].tgt==st+12 &&
          o[9].tag==RT_SHLI && o[9].aux1==3 && o[9].mask==~0ULL && o[10].tag==RT_ADDM && o[10].mask==~0ULL && o[11].tag==RT_LD8 && o[11].mask==~0ULL && o[11].s1==o[10].s0 &&
          o[12].tag==RT_ADDC && o[12].aux1==64 && o[12].mask==~0ULL &&
          o[13].tag==RT_SHLI && o[13].aux1==3 && o[13].mask==~0ULL && o[14].tag==RT_ADDM && o[14].mask==~0ULL &&
          o[15].tag==RT_ST8 && o[15].s0==o[12].s0 && o[15].s1==o[14].s0 && o[16].tag==RT_INCJLT && o[16].tgt==st)) return 0;
    uint16_t idx=o[16].s0, lim=o[16].s1, alen=o[0].s1, blen=o[6].s1;
    if (o[0].s0!=idx || o[3].s1!=idx || o[6].s0!=idx || o[9].s1!=idx || o[13].s1!=idx) return 0;
    if (!((o[4].s1==o[3].s0)^(o[4].s2==o[3].s0)) || !((o[10].s1==o[9].s0)^(o[10].s2==o[9].s0)) || !((o[14].s1==o[13].s0)^(o[14].s2==o[13].s0))) return 0;
    uint16_t abase=(o[4].s1==o[3].s0)?o[4].s2:o[4].s1, bbase=(o[10].s1==o[9].s0)?o[10].s2:o[10].s1, obase=(o[14].s1==o[13].s0)?o[14].s2:o[14].s1;
    uint16_t va=o[5].s0, vb=o[11].s0, carry=o[12].s1;
    if (o[1].s0!=va || o[7].s0!=vb || va==vb || o[12].s4!=carry || !v6_region_isolated(rp, st, 17)) return 0;
    if (!((o[12].s2==va && o[12].s3==vb) || (o[12].s2==vb && o[12].s3==va))) return 0;
    uint16_t invs[6]={lim,abase,alen,bbase,blen,obase}, outs[2]={idx,carry};
    if (!v6_check_loop_wr(rp, &live_out[st+16], st, 17, invs, 6, outs, 2)) return 0;
    if (!v6_no_write(rp, o, 16, idx) || !v6_no_write(rp, o, 12, carry) || o[12].s0==carry ||
        !v6_unique_defs(rp, &o[3], 3) || !v6_no_write(rp, &o[6], 6, va) || !v6_unique_defs(rp, &o[9], 3) ||
        o[12].s0==o[13].s0 || o[12].s0==o[14].s0) return 0;
    memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_addc_cond_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
    u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)abase; u->payload[3]=(uint8_t)alen;
    u->payload[4]=(uint8_t)bbase; u->payload[5]=(uint8_t)blen; u->payload[6]=(uint8_t)obase; u->payload[7]=(uint8_t)carry;
    return 17;
}

static int try_emit_addmul1_v6(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t fn_end, UOp *u) {
    /* Form 0: 4x-unrolled 43-op & 1x 12/13-op UMULW+4xADDC loops (bn_mul / bn_sqr) */
    if (st + 12 <= fn_end) {
        const RawOp *o = &rp->ops[st];
        if (o[0].tag==RT_SHLI && o[0].aux1==3 && o[0].mask==~0ULL &&
            o[1].tag==RT_ADDM && o[1].mask==~0ULL && ((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) &&
            o[2].tag==RT_LD8 && o[2].mask==~0ULL && o[2].s1==o[1].s0 && o[3].tag==RT_UMULW && o[3].aux1==64 && o[3].mask==~0ULL &&
            ((o[3].s2==o[2].s0)^(o[3].s3==o[2].s0))) {
            uint32_t d = (o[4].tag==RT_MOVI && o[4].imm==0) ? 1 : 0;
            uint16_t idx = o[0].s1, bbase = (o[1].s1==o[0].s0)?o[1].s2:o[1].s1, ai = (o[3].s2==o[2].s0)?o[3].s3:o[3].s2;
            uint16_t lo0 = o[3].s0, hi0 = o[3].s1;
            if (st + 12 + d <= fn_end && o[4+d].tag==RT_ADDC && o[4+d].aux1==64 && o[4+d].mask==~0ULL &&
                ((o[4+d].s2==lo0)^(o[4+d].s3==lo0)) &&
                o[5+d].tag==RT_ADDM && o[5+d].mask==~0ULL && ((o[5+d].s1==o[0].s0)^(o[5+d].s2==o[0].s0)) &&
                o[6+d].tag==RT_LD8 && o[6+d].mask==~0ULL && o[6+d].s1==o[5+d].s0 &&
                o[7+d].tag==RT_ADDC && o[7+d].aux1==64 && o[7+d].mask==~0ULL && o[7+d].s4==o[4+d].s4 &&
                ((o[7+d].s2==o[6+d].s0&&o[7+d].s3==o[4+d].s0)||(o[7+d].s2==o[4+d].s0&&o[7+d].s3==o[6+d].s0)) &&
                o[8+d].tag==RT_ST8 && o[8+d].s0==o[7+d].s0 && o[8+d].s1==o[5+d].s0) {
                uint16_t carry = (o[4+d].s2==lo0)?o[4+d].s3:o[4+d].s2, ca0 = o[4+d].s1, cb0 = o[7+d].s1, z = o[4+d].s4;
                uint16_t obase = (o[5+d].s1==o[0].s0)?o[5+d].s2:o[5+d].s1;
                if ((!d || (z == o[4].s0 && z != idx && z != carry)) &&
                    v6_unique_defs(rp, o, 9 + d) && v6_no_write(rp, o, 4 + d, carry)) {
                    /* 12-op or 13-op 1x addmul1 */
                    uint32_t L1 = 12 + d;
                    if (o[9+d].tag==RT_ADDC && o[9+d].aux1==64 && o[9+d].mask==~0ULL && o[9+d].s4==ca0 &&
                        ((o[9+d].s2==hi0&&o[9+d].s3==z)||(o[9+d].s2==z&&o[9+d].s3==hi0)) &&
                        o[9+d].s0!=cb0 && o[9+d].s0!=z &&
                        o[10+d].tag==RT_ADDC && o[10+d].aux1==64 && o[10+d].mask==~0ULL && o[10+d].s0==carry && o[10+d].s4==cb0 &&
                        ((o[10+d].s2==o[9+d].s0&&o[10+d].s3==z)||(o[10+d].s2==z&&o[10+d].s3==o[9+d].s0)) &&
                        o[11+d].tag==RT_INCJLT && o[11+d].tgt==st && o[11+d].s0==idx &&
                        v6_no_write(rp, o, 11 + d, idx) && idx!=carry && v6_region_isolated(rp, st, L1)) {
                        uint16_t lim = o[11+d].s1;
                        uint16_t invs[5] = {lim, bbase, obase, ai, z}, outs[3] = {idx, carry, z};
                        if (v6_check_loop_wr(rp, &live_out[st+L1-1], st, L1, invs, d ? 4 : 5, outs, d ? 3 : 2)) {
                            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_addmul1_z_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
                            u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)bbase; u->payload[3]=(uint8_t)obase;
                            u->payload[4]=(uint8_t)ai; u->payload[5]=(uint8_t)carry; u->payload[6]=(uint8_t)z; u->payload[7]=(uint8_t)d;
                            return (int)L1;
                        }
                    }
                    /* 43-op 4x addmul1 */
                    if (!d && st + 43 <= fn_end && v6_no_write(rp, o, 41, idx)) {
                        uint16_t hprev = hi0, cap = ca0, cbp = cb0;
                        int ok4 = 1;
                        for (uint32_t k = 1; k < 4 && ok4; k++) {
                            const RawOp *l = &o[9 + (k - 1) * 10];
                            if (l[0].tag!=RT_ADDI || l[0].imm!=k || l[0].mask!=~0ULL || l[0].s1!=idx ||
                                l[1].tag!=RT_SHLI || l[1].aux1!=3 || l[1].mask!=~0ULL || l[1].s1!=l[0].s0 ||
                                l[2].tag!=RT_ADDM || l[2].mask!=~0ULL || !((l[2].s1==l[1].s0&&l[2].s2==bbase)||(l[2].s2==l[1].s0&&l[2].s1==bbase)) ||
                                l[3].tag!=RT_LD8 || l[3].mask!=~0ULL || l[3].s1!=l[2].s0 ||
                                l[4].tag!=RT_UMULW || l[4].aux1!=64 || l[4].mask!=~0ULL || !((l[4].s2==l[3].s0&&l[4].s3==ai)||(l[4].s3==l[3].s0&&l[4].s2==ai)) ||
                                l[5].tag!=RT_ADDC || l[5].aux1!=64 || l[5].mask!=~0ULL || l[5].s4!=cap ||
                                !((l[5].s2==l[4].s0&&l[5].s3==hprev)||(l[5].s3==l[4].s0&&l[5].s2==hprev)) ||
                                l[6].tag!=RT_ADDM || l[6].mask!=~0ULL || !((l[6].s1==l[1].s0&&l[6].s2==obase)||(l[6].s2==l[1].s0&&l[6].s1==obase)) ||
                                l[7].tag!=RT_LD8 || l[7].mask!=~0ULL || l[7].s1!=l[6].s0 ||
                                l[8].tag!=RT_ADDC || l[8].aux1!=64 || l[8].mask!=~0ULL || l[8].s4!=cbp ||
                                !((l[8].s2==l[7].s0&&l[8].s3==l[5].s0)||(l[8].s3==l[7].s0&&l[8].s2==l[5].s0)) ||
                                l[9].tag!=RT_ST8 || l[9].s0!=l[8].s0 || l[9].s1!=l[6].s0 ||
                                !v6_unique_defs(rp, l, 9) || !v6_no_write(rp, l, 8, cbp) || !v6_no_write(rp, l, 6, cap) || !v6_no_write(rp, l, 6, hprev)) { ok4 = 0; break; }
                            hprev = l[4].s1; cap = l[5].s1; cbp = l[8].s1;
                        }
                        if (ok4 && o[39].tag==RT_ADDC && o[39].aux1==64 && o[39].mask==~0ULL && o[39].s4==cap &&
                            ((o[39].s2==hprev&&o[39].s3==z)||(o[39].s2==z&&o[39].s3==hprev)) && o[39].s0!=cbp &&
                            o[40].tag==RT_ADDC && o[40].aux1==64 && o[40].mask==~0ULL && o[40].s0==carry && o[40].s4==cbp &&
                            ((o[40].s2==o[39].s0&&o[40].s3==z)||(o[40].s2==z&&o[40].s3==o[39].s0)) &&
                            o[41].tag==RT_ADDI && o[41].imm==4 && o[41].mask==~0ULL && o[41].s0==idx && o[41].s1==idx &&
                            o[42].tag==RT_JULT && o[42].tgt==st && o[42].s0==idx && idx!=carry && v6_region_isolated(rp, st, 43)) {
                            uint16_t lim = o[42].s1;
                            uint16_t invs[5] = {lim, bbase, obase, ai, z}, outs[2] = {idx, carry};
                            if (v6_check_loop_wr(rp, &live_out[st+42], st, 43, invs, 5, outs, 2)) {
                                memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_addmul4_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
                                u->payload[0]=(uint8_t)idx; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)bbase; u->payload[3]=(uint8_t)obase;
                                u->payload[4]=(uint8_t)ai; u->payload[5]=(uint8_t)carry; u->payload[6]=(uint8_t)z;
                                return 43;
                            }
                        }
                    }
                }
            }
        }
    }
    /* Form A: 17-op branchless ifOpt trunc(1) form */
    if (st + 17 <= fn_end) {
        const RawOp *o = &rp->ops[st];
        if (o[16].tag==RT_INCJLT && o[16].tgt==st && o[0].tag==RT_SHLI && o[0].aux1==3 && o[0].mask==~0ULL &&
            o[1].tag==RT_ADDM && o[1].mask==~0ULL && o[2].tag==RT_LD8 && o[2].mask==~0ULL && o[2].s1==o[1].s0 &&
            o[3].tag==RT_UMULW && o[3].aux1==64 && o[3].mask==~0ULL && o[4].tag==RT_ADDM && o[4].mask==~0ULL &&
            o[5].tag==RT_SHLI && o[5].aux1==3 && o[5].mask==~0ULL && o[5].s1==o[4].s0 &&
            o[6].tag==RT_ADDM && o[6].mask==~0ULL && o[7].tag==RT_LD8 && o[7].mask==~0ULL && o[7].s1==o[6].s0 &&
            o[8].tag==RT_MOVI && o[8].imm==0 && o[9].tag==RT_ADDC && o[9].aux1==64 && o[9].mask==~0ULL && o[9].s4==o[8].s0 &&
            o[10].tag==RT_ADDC && o[10].aux1==64 && o[10].mask==~0ULL && o[10].s4==o[8].s0 &&
            o[11].tag==RT_ST8 && o[11].s0==o[10].s0 && o[11].s1==o[6].s0 &&
            o[12].tag==RT_TRUNC && (o[12].mask==1ULL||o[12].mask==~0ULL) && o[13].tag==RT_ADDM && o[13].mask==~0ULL &&
            o[14].tag==RT_TRUNC && (o[14].mask==1ULL||o[14].mask==~0ULL) && o[15].tag==RT_ADDM && o[15].mask==~0ULL) {
            uint16_t j=o[16].s0, lim=o[16].s1;
            if (o[0].s1==j && ((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) && ((o[3].s2==o[2].s0)^(o[3].s3==o[2].s0)) &&
                ((o[4].s1==j)^(o[4].s2==j)) && ((o[6].s1==o[5].s0)^(o[6].s2==o[5].s0))) {
                uint16_t bbase=(o[1].s1==o[0].s0)?o[1].s2:o[1].s1, ai=(o[3].s2==o[2].s0)?o[3].s3:o[3].s2;
                uint16_t lo=o[3].s0, hi=o[3].s1, ioff=(o[4].s1==j)?o[4].s2:o[4].s1, obase=(o[6].s1==o[5].s0)?o[6].s2:o[6].s1, ov=o[7].s0;
                if (((o[9].s2==ov && o[9].s3==lo)||(o[9].s2==lo && o[9].s3==ov)) && ((o[10].s2==o[9].s0)^(o[10].s3==o[9].s0))) {
                    uint16_t carry=(o[10].s2==o[9].s0)?o[10].s3:o[10].s2, c1=o[9].s1, c2=o[10].s1;
                    if (o[12].s1==c1 && o[14].s1==c2 &&
                        ((o[13].s1==hi && o[13].s2==o[12].s0)||(o[13].s1==o[12].s0 && o[13].s2==hi)) &&
                        ((o[15].s1==o[13].s0 && o[15].s2==o[14].s0)||(o[15].s1==o[14].s0 && o[15].s2==o[13].s0)) &&
                        o[15].s0==carry && v6_region_isolated(rp, st, 17)) {
                        uint16_t invs[5]={lim,bbase,obase,ioff,ai}, outs[2]={j,carry};
                        if (j!=carry && v6_unique_defs(rp, o, 15) && v6_no_write(rp, o, 15, carry) &&
                            v6_no_write(rp, o, 16, j) && v6_check_loop_wr(rp, &live_out[st+16], st, 17, invs, 5, outs, 2)) {
                            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_addmul1_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
                            u->payload[0]=(uint8_t)j; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)bbase;
                            u->payload[3]=(uint8_t)obase; u->payload[4]=(uint8_t)ioff; u->payload[5]=(uint8_t)ai; u->payload[6]=(uint8_t)carry;
                            return 17;
                        }
                    }
                }
            }
        }
    }
    /* Form B: 23-op jnz carry-diamond form */
    if (st + 23 <= fn_end) {
        const RawOp *o = &rp->ops[st];
        if (o[22].tag==RT_INCJLT && o[22].tgt==st && o[0].tag==RT_SHLI && o[0].aux1==3 && o[0].mask==~0ULL &&
            o[1].tag==RT_ADDM && o[1].mask==~0ULL && o[2].tag==RT_LD8 && o[2].mask==~0ULL && o[2].s1==o[1].s0 &&
            o[3].tag==RT_UMULW && o[3].aux1==64 && o[3].mask==~0ULL && o[4].tag==RT_ADDM && o[4].mask==~0ULL &&
            o[5].tag==RT_SHLI && o[5].aux1==3 && o[5].mask==~0ULL && o[5].s1==o[4].s0 &&
            o[6].tag==RT_ADDM && o[6].mask==~0ULL && o[7].tag==RT_LD8 && o[7].mask==~0ULL && o[7].s1==o[6].s0 &&
            o[8].tag==RT_MOVI && o[8].imm==0 && o[9].tag==RT_ADDC && o[9].aux1==64 && o[9].mask==~0ULL && o[9].s4==o[8].s0 &&
            o[10].tag==RT_ADDC && o[10].aux1==64 && o[10].mask==~0ULL && o[10].s4==o[8].s0 &&
            o[11].tag==RT_ST8 && o[11].s0==o[10].s0 && o[11].s1==o[6].s0 &&
            o[12].tag==RT_JNZ && o[12].tgt==st+15 && o[13].tag==RT_MOVI && o[13].imm==0 &&
            o[14].tag==RT_JMP && o[14].tgt==st+16 && o[15].tag==RT_MOVI && o[15].imm==1 && o[16].tag==RT_ADDM && o[16].mask==~0ULL &&
            o[17].tag==RT_JNZ && o[17].tgt==st+20 && o[18].tag==RT_MOVI && o[18].imm==0 &&
            o[19].tag==RT_JMP && o[19].tgt==st+21 && o[20].tag==RT_MOVI && o[20].imm==1 && o[21].tag==RT_ADDM && o[21].mask==~0ULL) {
            uint16_t j=o[22].s0, lim=o[22].s1;
            if (o[0].s1==j && ((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) && ((o[3].s2==o[2].s0)^(o[3].s3==o[2].s0)) &&
                ((o[4].s1==j)^(o[4].s2==j)) && ((o[6].s1==o[5].s0)^(o[6].s2==o[5].s0))) {
                uint16_t bbase=(o[1].s1==o[0].s0)?o[1].s2:o[1].s1, ai=(o[3].s2==o[2].s0)?o[3].s3:o[3].s2;
                uint16_t lo=o[3].s0, hi=o[3].s1, ioff=(o[4].s1==j)?o[4].s2:o[4].s1, obase=(o[6].s1==o[5].s0)?o[6].s2:o[6].s1, ov=o[7].s0;
                if (((o[9].s2==ov && o[9].s3==lo)||(o[9].s2==lo && o[9].s3==ov)) && ((o[10].s2==o[9].s0)^(o[10].s3==o[9].s0))) {
                    uint16_t sum1=o[9].s0, c1=o[9].s1, carry=(o[10].s2==sum1)?o[10].s3:o[10].s2, c2=o[10].s1;
                    uint16_t t1=o[13].s0, t2=o[16].s0, t3=o[18].s0;
                    if (o[12].s0==c1 && o[15].s0==t1 && ((o[16].s1==hi&&o[16].s2==t1)||(o[16].s1==t1&&o[16].s2==hi)) &&
                        o[17].s0==c2 && o[20].s0==t3 && ((o[21].s1==t2&&o[21].s2==t3)||(o[21].s1==t3&&o[21].s2==t2)) &&
                        o[21].s0==carry && v6_region_isolated(rp, st, 23)) {
                        uint16_t invs[5]={lim,bbase,obase,ioff,ai}, outs[2]={j,carry};
                        if (j!=carry && v6_unique_defs(rp, o, 11) && v6_no_write(rp, o, 12, carry) && v6_no_write(rp, o, 22, j) &&
                            t1!=hi && t1!=c2 && t1!=carry && t2!=c2 && t1!=t2 && t3!=t2 &&
                            v6_check_loop_wr(rp, &live_out[st+22], st, 23, invs, 5, outs, 2)) {
                            memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_limb_addmul1_loop; u->fb_slots=1; u->fb_broff=-1; u->out_slot=255;
                            u->payload[0]=(uint8_t)j; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)bbase;
                            u->payload[3]=(uint8_t)obase; u->payload[4]=(uint8_t)ioff; u->payload[5]=(uint8_t)ai; u->payload[6]=(uint8_t)carry;
                            return 23;
                        }
                    }
                }
            }
        }
    }
    return 0;
}

static int try_emit_scan_kernel(const RawProg *rp, const Live256 *live_out, uint32_t st, uint32_t fn_end, uint8_t sink, UOp *u, uint32_t *br2_tgt, uint32_t *br3_tgt) {
    *br2_tgt = UINT32_MAX; *br3_tgt = UINT32_MAX;
    if (st + 7 <= fn_end) {
        const RawOp *o = &rp->ops[st];
        if (o[0].tag==RT_SHLI && o[0].aux1==3 && o[0].mask==~0ULL &&
            o[1].tag==RT_ADDM && o[1].mask==~0ULL && ((o[1].s1==o[0].s0)^(o[1].s2==o[0].s0)) &&
            o[2].tag==RT_LD8 && o[2].mask==~0ULL && o[2].s1==o[1].s0 && o[3].tag==RT_AND && ((o[3].s1==o[2].s0)^(o[3].s2==o[2].s0)) &&
            (o[4].tag==RT_JNZ || (o[4].tag==RT_JNEI && o[4].imm==0)) && o[4].s0==o[3].s0 &&
            o[5].tag==RT_ADDI && o[5].imm==1 && o[5].mask==0xffffffffULL && o[5].s0==o[0].s1 && o[5].s1==o[0].s1 &&
            o[6].tag==RT_JULT && o[6].s0==o[0].s1 && o[6].tgt==st) {
            uint16_t i=o[0].s1, lim=o[6].s1, base=(o[1].s1==o[0].s0)?o[1].s2:o[1].s1, mask=(o[3].s1==o[2].s0)?o[3].s2:o[3].s1;
            uint16_t t0=o[0].s0, t1=o[1].s0, t2=o[2].s0, t3=o[3].s0; uint32_t ftgt=o[4].tgt;
            if ((ftgt<st||ftgt>=st+7) && i!=lim && i!=base && i!=mask && t0!=i && t0!=lim && t0!=base && t0!=mask &&
                t1!=i && t1!=lim && t1!=base && t1!=mask && t2!=i && t2!=lim && t2!=base && t2!=mask &&
                t3!=i && t3!=lim && t3!=base && t3!=mask && v6_region_isolated(rp, st, 7)) {
                const Live256 *lv_e=&live_out[st+6], *lv_f=&live_out[st+4];
                uint16_t chk[3]={t0,t1,t2}; int ok=1;
                for (int k=0;k<3;k++) if (chk[k]!=t3 && (lv_get(lv_e,chk[k])||lv_get(lv_f,chk[k]))) ok=0;
                if (ok) {
                    memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_scan_u64_and_nz; u->fb_slots=2; u->fb_broff=8; u->br_tgt=ftgt; u->out_slot=255;
                    u->payload[0]=(uint8_t)i; u->payload[1]=(uint8_t)lim; u->payload[2]=(uint8_t)base; u->payload[3]=(uint8_t)mask;
                    u->payload[4]=(lv_get(lv_e,t3)||lv_get(lv_f,t3))?(uint8_t)t3:sink;
                    return 7;
                }
            }
        }
    }
    if (st + 8 <= fn_end) {
        const RawOp *o = &rp->ops[st];
        if (o[0].tag==RT_JEQ && o[1].tag==RT_LD1 && (o[1].mask & 0xffULL)==0xffULL && o[2].tag==RT_ADDI && o[2].imm==1 && o[2].mask==~0ULL &&
            o[3].tag==RT_CMPI && o[3].aux1==0 && o[3].imm==0x20 && o[3].s1==o[1].s0 &&
            o[4].tag==RT_SUBI && o[4].imm==9 && o[4].mask==~0ULL && o[4].s1==o[1].s0 &&
            o[5].tag==RT_CMPI && o[5].aux1==2 && o[5].imm==5 && o[5].s1==o[4].s0 &&
            o[6].tag==RT_OR && ((o[6].s1==o[3].s0&&o[6].s2==o[5].s0)||(o[6].s1==o[5].s0&&o[6].s2==o[3].s0)) &&
            o[7].tag==RT_JNZ && o[7].s0==o[6].s0) {
            uint16_t p=o[1].s1;
            if (o[2].s1==p && ((o[0].s0==p)^(o[0].s1==p))) {
                uint16_t end_s=(o[0].s0==p)?o[0].s1:o[0].s0, c=o[1].s0, p1=o[2].s0; uint32_t ct=o[7].tgt;
                if (ct+2<=fn_end && (ct+2<=st || ct>=st+8) && (o[0].tgt<st || o[0].tgt>=st+8) &&
                    rp->ops[ct].tag==RT_MOV && rp->ops[ct].s0==p && rp->ops[ct].s1==p1 &&
                    rp->ops[ct+1].tag==RT_JMP && rp->ops[ct+1].tgt==st && p!=end_s && p!=c && p!=p1 && end_s!=c && end_s!=p1 && c!=p1 &&
                    o[3].s0!=p && o[3].s0!=end_s && o[3].s0!=c && o[3].s0!=p1 && o[4].s0!=p && o[4].s0!=end_s && o[4].s0!=c && o[4].s0!=p1 &&
                    o[5].s0!=p && o[5].s0!=end_s && o[5].s0!=c && o[5].s0!=p1 && o[6].s0!=p && o[6].s0!=end_s && o[6].s0!=c && o[6].s0!=p1 &&
                    v6_region_isolated(rp, st, 8) && v6_region_isolated(rp, ct, 2)) {
                    const Live256 *lv_ft=&live_out[st+7], *lv_eof=&live_out[st];
                    if (!lv_get(lv_ft,o[3].s0)&&!lv_get(lv_ft,o[4].s0)&&!lv_get(lv_ft,o[5].s0)&&!lv_get(lv_ft,o[6].s0)&&
                        !lv_get(lv_eof,o[3].s0)&&!lv_get(lv_eof,o[4].s0)&&!lv_get(lv_eof,o[5].s0)&&!lv_get(lv_eof,o[6].s0)) {
                        memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_scan_u8_ws; u->fb_slots=2; u->fb_broff=8;
                        u->br_tgt=o[0].tgt; *br2_tgt=st+8; u->out_slot=255;
                        u->payload[0]=(uint8_t)p; u->payload[1]=(uint8_t)end_s;
                        u->payload[2]=(lv_get(lv_ft,c)||lv_get(lv_eof,c))?(uint8_t)c:sink;
                        u->payload[3]=(lv_get(lv_ft,p1)||lv_get(lv_eof,p1))?(uint8_t)p1:sink;
                        return 8;
                    }
                }
            }
        }
    }
    if (st + 4 <= fn_end) {
        const RawOp *o = &rp->ops[st];
        if (o[0].tag==RT_LD1 && (o[0].mask & 0xffULL)==0xffULL && o[1].tag==RT_SUBI && o[1].imm==0x30ULL && o[1].mask==~0ULL && o[1].s1==o[0].s0 &&
            o[2].tag==RT_CMPI && o[2].aux1==2 && o[2].imm==10ULL && o[2].s1==o[1].s0 && o[3].tag==RT_JNZ && o[3].s0==o[2].s0) {
            uint32_t bt = o[3].tgt;
            if (bt + 6 <= fn_end && (bt + 6 <= st || bt >= st + 4)) {
                const RawOp *b = &rp->ops[bt];
                if (b[0].tag==RT_MULI && b[0].imm==10ULL && b[0].mask==~0ULL && b[0].s0==b[0].s1 &&
                    b[1].tag==RT_ADDM && b[1].mask==~0ULL && b[1].s0==b[0].s0 && ((b[1].s1==b[0].s0&&b[1].s2==o[1].s0)||(b[1].s2==b[0].s0&&b[1].s1==o[1].s0)) &&
                    b[2].tag==RT_CMPI && b[2].aux1==2 && b[2].imm<=0xffffffffULL && b[2].s1==b[0].s0 &&
                    b[3].tag==RT_JEQI && b[3].imm==0 && b[3].s0==b[2].s0 &&
                    b[4].tag==RT_ADDI && b[4].imm==1 && b[4].mask==~0ULL && b[4].s0==o[0].s1 && b[4].s1==o[0].s1 &&
                    b[5].tag==RT_JNE && b[5].tgt==st && ((b[5].s0==o[0].s1)^(b[5].s1==o[0].s1))) {
                    uint16_t p=o[0].s1, end_s=(b[5].s0==p)?b[5].s1:b[5].s0, val=b[0].s0, c=o[0].s0, d=o[1].s0;
                    if (p!=end_s && p!=val && p!=c && p!=d && end_s!=val && end_s!=c && end_s!=d && val!=c && val!=d && c!=d &&
                        o[2].s0!=p && o[2].s0!=end_s && o[2].s0!=val && o[2].s0!=c && o[2].s0!=d &&
                        b[2].s0!=p && b[2].s0!=end_s && b[2].s0!=val && b[2].s0!=c && b[2].s0!=d &&
                        v6_region_isolated(rp, st, 4) && v6_region_isolated(rp, bt, 6) &&
                        !lv_get(&live_out[st+3],o[2].s0) && !lv_get(&live_out[bt+3],o[2].s0) && !lv_get(&live_out[bt+5],o[2].s0) &&
                        !lv_get(&live_out[st+3],b[2].s0) && !lv_get(&live_out[bt+3],b[2].s0) && !lv_get(&live_out[bt+5],b[2].s0)) {
                        memset(u,0,sizeof(*u)); u->kind=UK_FALLBACK; u->fb_fn=h_scan_u8_dec; u->fb_slots=2;
                        u->fb_broff=12; u->br_tgt=st+4; *br2_tgt=b[3].tgt; *br3_tgt=bt+6; u->out_slot=255;
                        u->payload[0]=(uint8_t)p; u->payload[1]=(uint8_t)end_s; u->payload[2]=(uint8_t)val; u->payload[3]=(uint8_t)c; u->payload[4]=(uint8_t)d;
                        put_u32(u->payload+8, (uint32_t)b[2].imm);
                        return 4;
                    }
                }
            }
        }
    }
    return 0;
}

static void emit_ld_gen(const RawOp *r, uint8_t w, uint8_t sh, uint8_t has_idx, UOp *u) {
    u->fb_fn = h_c_ld_gen; u->fb_slots = 2; u->out_slot = 255;
    u->payload[0] = (uint8_t)r->s0; u->payload[1] = (uint8_t)r->s1; u->payload[2] = (uint8_t)r->s2;
    u->payload[3] = w; u->payload[4] = sh; u->payload[5] = has_idx;
    put_u64(u->payload + 8, r->mask); put_u64(u->payload + 16, r->imm);
}

static void emit_fallback_uop(const RawProg *rp, const RawOp *r, uint16_t stride, uint16_t fn_rc, UOp *u) {
    memset(u, 0, sizeof(*u)); u->kind = UK_FALLBACK; u->fb_slots = 1; u->fb_broff = -1; u->out_slot = 255;
    uint8_t *b = u->payload;
    switch (r->tag) {
        case RT_ADDM: u->fb_fn=h_c_addM_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_SUBM: u->fb_fn=h_c_subM_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_MULM: b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; if (r->mask==~0ULL) u->fb_fn=h_c_mulM64; else if (r->mask==0xffffffffULL) u->fb_fn=h_c_mulM32; else { u->fb_fn=h_c_mulM_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_NEGM: b[0]=r->s0; b[1]=r->s1; if (r->mask==~0ULL) u->fb_fn=h_c_negM64; else { u->fb_fn=h_c_negM_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_NOTM: b[0]=r->s0; b[1]=r->s1; if (r->mask==~0ULL) u->fb_fn=h_c_notM64; else { u->fb_fn=h_c_notM_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_SHLM: b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; if (r->aux1==64&&r->mask==~0ULL) u->fb_fn=h_c_shlM64; else if (r->aux1==32&&r->mask==0xffffffffULL) u->fb_fn=h_c_shlM32; else { u->fb_fn=h_c_shlM_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_LSHR: b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; u->fb_fn=(r->aux1==64)?h_c_lshr64:((r->aux1==32)?h_c_lshr32:h_c_lshr_gen); break;
        case RT_ASHR: u->fb_fn=h_c_ashr_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_ROTL: u->fb_fn=h_c_rotl_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_ROTR: u->fb_fn=h_c_rotr_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_ADDI: b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; if (r->mask==~0ULL) u->fb_fn=h_c_addI64_w; else { u->fb_fn=h_c_addI_gen; put_u64(b+16,r->mask); } break;
        case RT_SUBI: b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; if (r->mask==~0ULL) u->fb_fn=h_c_subI64_w; else { u->fb_fn=h_c_subI_gen; put_u64(b+16,r->mask); } break;
        case RT_MULI: b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; if (r->mask==~0ULL) u->fb_fn=h_c_mulI64_w; else { u->fb_fn=h_c_mulI_gen; put_u64(b+16,r->mask); } break;
        case RT_ANDI: u->fb_fn=h_c_andI64; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ORI:  u->fb_fn=h_c_orI64;  b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_XORI: u->fb_fn=h_c_xorI64; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_SHLI: u->fb_fn=h_c_shlI_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_ASHRI: b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; b[3]=r->aux2; if (r->mask==~0ULL) u->fb_fn=h_c_ashrI64; else { u->fb_fn=h_c_ashrI_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_ROTLI: u->fb_fn=h_c_rotlI_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; b[3]=r->aux2; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_ROTRI: u->fb_fn=h_c_rotrI_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; b[3]=r->aux2; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_MOVI: u->fb_fn=h_c_movI64; b[0]=r->s0; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_TRUNC: u->fb_fn=h_c_trunc_gen; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_SEXT: b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; if (r->mask==~0ULL) u->fb_fn=h_c_sext64; else { u->fb_fn=h_c_sext_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_SELECT: u->fb_fn=h_c_select; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->s3; break;
        case RT_CMP: u->fb_fn=h_c_cmp_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; b[4]=r->aux2; break;
        case RT_CMPI: u->fb_fn=h_c_cmpI_gen64; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; b[3]=r->aux2; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ADDC: b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->s3; b[4]=r->s4; b[5]=r->aux1; if (r->aux1==64&&r->mask==~0ULL) u->fb_fn=h_c_addc64; else { u->fb_fn=h_c_addc_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_SUBB: b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->s3; b[4]=r->s4; if (r->mask==~0ULL) u->fb_fn=h_c_subb64; else { u->fb_fn=h_c_subb_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_UMULW: b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->s3; b[4]=r->aux1; if (r->aux1==64&&r->mask==~0ULL) u->fb_fn=h_c_umulw64; else { u->fb_fn=h_c_umulw_gen; put_u64(b+8,r->mask); u->fb_slots=2; } break;
        case RT_SMULW: u->fb_fn=h_c_smulw_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->s3; b[4]=r->aux1; b[5]=r->aux2; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_UDIV: u->fb_fn=h_c_udiv; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; break;
        case RT_UREM: u->fb_fn=h_c_urem; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; break;
        case RT_UDIV0: u->fb_fn=h_c_udiv0; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; break;
        case RT_SDIV: u->fb_fn=h_c_sdiv_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_SREM: u->fb_fn=h_c_srem_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_SDIV0: u->fb_fn=h_c_sdiv0_gen; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; b[3]=r->aux1; put_u64(b+8,r->mask); u->fb_slots=2; break;
        case RT_CLZ: u->fb_fn=h_c_clz; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; break;
        case RT_CTZ: u->fb_fn=h_c_ctz; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; break;
        case RT_POPCNT: u->fb_fn=h_c_popcnt; b[0]=r->s0; b[1]=r->s1; break;
        case RT_BSWAP: u->fb_fn=h_c_bswap; b[0]=r->s0; b[1]=r->s1; b[2]=r->aux1; break;
        case RT_LD1: emit_ld_gen(r, 1, 0, 0, u); break;
        case RT_LD2: if ((r->mask & 0xffffULL) == 0xffffULL) { u->fb_fn=h_c_ld2; b[0]=r->s0; b[1]=r->s1; } else emit_ld_gen(r, 2, 0, 0, u); break;
        case RT_LD4: emit_ld_gen(r, 4, 0, 0, u); break;
        case RT_LD8: emit_ld_gen(r, 8, 0, 0, u); break;
        case RT_LDBOOL: u->fb_fn=h_c_ldBool; b[0]=r->s0; b[1]=r->s1; break;
        case RT_ST2: u->fb_fn=h_c_st2; b[0]=r->s0; b[1]=r->s1; break;
        case RT_LD4X: if ((r->mask & 0xffffffffULL) == 0xffffffffULL) { u->fb_fn=h_c_ld4x_u; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->imm); u->fb_slots=2; } else emit_ld_gen(r, 4, 2, 1, u); break;
        case RT_LD1X: if ((r->mask & 0xffULL) == 0xffULL) { u->fb_fn=h_c_ld1x_u; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->imm); u->fb_slots=2; } else emit_ld_gen(r, 1, 0, 1, u); break;
        case RT_LD8D: if (r->mask == ~0ULL) { u->fb_fn=h_c_ld8d_u; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; } else emit_ld_gen(r, 8, 0, 0, u); break;
        case RT_LD8X: emit_ld_gen(r, 8, 3, 1, u); break;
        case RT_LD4D: emit_ld_gen(r, 4, 0, 0, u); break;
        case RT_LD1D: emit_ld_gen(r, 1, 0, 0, u); break;
        case RT_ST4X: u->fb_fn=h_c_st4x_u; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ST1X: u->fb_fn=h_c_st1x_u; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ST8D: u->fb_fn=h_c_st8d_u; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ST8X: u->fb_fn=h_c_st8x_u; b[0]=r->s0; b[1]=r->s1; b[2]=r->s2; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ST4D: u->fb_fn=h_c_st4d_u; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_ST1D: u->fb_fn=h_c_st1d_u; b[0]=r->s0; b[1]=r->s1; put_u64(b+8,r->imm); u->fb_slots=2; break;
        case RT_JEQI: u->fb_fn=h_c_jeqI64; b[0]=r->s0; put_u64(b+8,r->imm); u->fb_slots=2; u->fb_broff=4; u->br_tgt=r->tgt; break;
        case RT_JNEI: u->fb_fn=h_c_jneI64; b[0]=r->s0; put_u64(b+8,r->imm); u->fb_slots=2; u->fb_broff=4; u->br_tgt=r->tgt; break;
        case RT_JTST: u->fb_fn=h_c_jtst64; b[0]=r->s0; put_u64(b+8,r->imm); u->fb_slots=2; u->fb_broff=4; u->br_tgt=r->tgt; break;
        case RT_JNTST: u->fb_fn=h_c_jntst64; b[0]=r->s0; put_u64(b+8,r->imm); u->fb_slots=2; u->fb_broff=4; u->br_tgt=r->tgt; break;
        case RT_JVGT: u->fb_fn=h_c_jvgt; b[0]=r->s0; b[1]=r->s1; u->fb_broff=4; u->br_tgt=r->tgt; break;
        case RT_JVGE: u->fb_fn=h_c_jvge; b[0]=r->s0; b[1]=r->s1; u->fb_broff=4; u->br_tgt=r->tgt; break;
        case RT_CALL:
            if (r->tgt >= rp->n_fns) { u->fb_fn=h_c_trap; break; }
            u->fb_fn=h_call; b[0]=r->s0; b[1]=r->s1; b[2]=(uint8_t)(stride&0xff); b[3]=(uint8_t)(stride>>8); put_u32(b+4,r->tgt); break;
        case RT_RET: u->fb_fn=(fn_rc==0)?h_ret0:((fn_rc==1)?h_ret:((fn_rc==2)?h_ret2:h_ret_slow)); b[0]=r->s0; break;
        case RT_LIMB_KERN:
            u->fb_fn=h_limb_desc_loop; u->fb_slots=2; u->fb_broff=12; u->br_tgt=r->tgt;
            b[0]=(uint8_t)r->s0; b[1]=(uint8_t)r->s1; b[2]=(uint8_t)r->s2; b[3]=(uint8_t)r->s3; b[4]=r->aux1;
            b[5]=(uint8_t)(r->imm&0xffU); b[6]=(uint8_t)((r->imm>>16)&0xffU);
            b[7]=(uint8_t)((r->imm>>32)&0xffU); b[8]=(uint8_t)((r->imm>>48)&0xffU); break;
        default: u->fb_fn=h_c_trap; break;
    }
}

static inline int fits_i32(uint64_t x) { return (int64_t)x >= -0x80000000LL && (int64_t)x <= 0x7fffffffLL; }

static size_t lower_bb_to_uops(const RawProg *rp, uint16_t stride, uint16_t fn_rc,
                               const RawOp *seq, const Live256 *lv, size_t n, uint8_t sink, uint8_t zero, UOp *uops) {
    size_t nu = 0, prev_nu = 0;
    for (size_t i = 0; i < n; ) {
        if (nu > prev_nu) { for (size_t q = prev_nu; q < nu; q++) uops[q].lv_after = lv[i - 1]; }
        prev_nu = nu;
        const RawOp *r0 = &seq[i];
        UOp *u = &uops[nu]; memset(u, 0, sizeof(*u)); memset(&u->lv_after, 0xff, sizeof(u->lv_after));
        u->kind = UK_FALLBACK; u->out_slot = 255;

        size_t wp = v6_try_w5_peep(seq, lv, i, n, sink, u);
        if (wp) { nu++; i += wp; continue; }

        if (i + 3 < n && r0->tag==RT_SEXT && r0->aux1==32 && r0->mask==~0ULL &&
            seq[i+1].tag==RT_ASHRI && seq[i+1].aux1==63 && seq[i+1].aux2==0 && seq[i+1].mask==~0ULL && seq[i+1].s1==r0->s0 &&
            seq[i+2].tag==RT_XOR && ((seq[i+2].s1==r0->s0&&seq[i+2].s2==seq[i+1].s0)||(seq[i+2].s2==r0->s0&&seq[i+2].s1==seq[i+1].s0)) &&
            seq[i+3].tag==RT_SUBM && seq[i+3].mask==~0ULL && seq[i+3].s1==seq[i+2].s0 && seq[i+3].s2==seq[i+1].s0 &&
            r0->s0!=seq[i+1].s0 && (!lv_get(&lv[i+3],seq[i+2].s0)||seq[i+2].s0==seq[i+3].s0)) {
            u->fb_fn=h_c_abs32; u->fb_slots=1; u->fb_broff=-1; u->out_slot=(uint8_t)seq[i+3].s0;
            u->payload[0]=(uint8_t)seq[i+3].s0; u->payload[1]=(uint8_t)r0->s1;
            u->payload[2]=(lv_get(&lv[i+3],r0->s0)&&r0->s0!=seq[i+3].s0)?(uint8_t)r0->s0:sink;
            u->payload[3]=(lv_get(&lv[i+3],seq[i+1].s0)&&seq[i+1].s0!=seq[i+3].s0)?(uint8_t)seq[i+1].s0:sink;
            nu++; i += 4; continue;
        }
        if (i + 2 < n && r0->tag==RT_SEXT && r0->aux1==56 && r0->mask==~0ULL &&
            seq[i+1].tag==RT_XOR && ((seq[i+1].s1==r0->s0)^(seq[i+1].s2==r0->s0)) &&
            seq[i+2].tag==RT_SUBM && seq[i+2].mask==~0ULL && seq[i+2].s1==seq[i+1].s0) {
            uint16_t m = (seq[i+1].s1==r0->s0)?seq[i+1].s2:seq[i+1].s1;
            if (seq[i+2].s2==m && m!=r0->s0 && m!=seq[i+1].s0 &&
                (!lv_get(&lv[i+2],r0->s0)||r0->s0==seq[i+2].s0) && (!lv_get(&lv[i+2],seq[i+1].s0)||seq[i+1].s0==seq[i+2].s0)) {
                u->fb_fn=h_c_sext8_cneg; u->fb_slots=1; u->fb_broff=-1; u->out_slot=(uint8_t)seq[i+2].s0;
                u->payload[0]=(uint8_t)seq[i+2].s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)m;
                nu++; i += 3; continue;
            }
        }
        if (i + 1 < n && (r0->tag==RT_CMP||r0->tag==RT_CMPI) && r0->aux1<6 &&
            seq[i+1].tag==RT_SELECT && seq[i+1].s1==r0->s0 && !lv_get(&lv[i+1],r0->s0)) {
            uint8_t op=r0->aux1; uint16_t tv=seq[i+1].s2, fv=seq[i+1].s3;
            if (r0->tag == RT_CMP) {
                uint16_t ca=r0->s1, cb=r0->s2; u->out_slot=(uint8_t)seq[i+1].s0;
                if (op==0||op==1) { u->kind=UK_CMOV_EQ; u->payload[0]=(uint8_t)seq[i+1].s0; u->payload[1]=(uint8_t)ca; u->payload[2]=(uint8_t)cb; u->payload[3]=(uint8_t)(op==0?tv:fv); u->payload[4]=(uint8_t)(op==0?fv:tv); }
                else { int sw=(op==3||op==4), inv=(op==3||op==5); u->kind=UK_CMOV_LT; u->payload[0]=(uint8_t)seq[i+1].s0; u->payload[1]=(uint8_t)(sw?cb:ca); u->payload[2]=(uint8_t)(sw?ca:cb); u->payload[3]=(uint8_t)(inv?fv:tv); u->payload[4]=(uint8_t)(inv?tv:fv); }
                nu++; i += 2; continue;
            } else if (r0->imm < 256) {
                if (op==0||op==1) { u->kind=UK_CMOV_EQI8; u->out_slot=(uint8_t)seq[i+1].s0; u->payload[0]=(uint8_t)seq[i+1].s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)r0->imm; u->payload[3]=(uint8_t)(op==0?tv:fv); u->payload[4]=(uint8_t)(op==0?fv:tv); nu++; i+=2; continue; }
                else if (op==2||op==5) { u->kind=UK_CMOV_LTI8; u->out_slot=(uint8_t)seq[i+1].s0; u->payload[0]=(uint8_t)seq[i+1].s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)r0->imm; u->payload[3]=(uint8_t)(op==2?tv:fv); u->payload[4]=(uint8_t)(op==2?fv:tv); nu++; i+=2; continue; }
                else if ((op==3||op==4) && r0->imm < 255) { u->kind=UK_CMOV_LTI8; u->out_slot=(uint8_t)seq[i+1].s0; u->payload[0]=(uint8_t)seq[i+1].s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)(r0->imm+1); u->payload[3]=(uint8_t)(op==3?tv:fv); u->payload[4]=(uint8_t)(op==3?fv:tv); nu++; i+=2; continue; }
            }
        }
        if (i + 2 < n && r0->tag==RT_SHLI && r0->mask==~0ULL && seq[i+1].tag==RT_ADDM && seq[i+1].mask==~0ULL && ((seq[i+1].s1==r0->s0)^(seq[i+1].s2==r0->s0))) {
            const RawOp *r1=&seq[i+1], *r2=&seq[i+2]; uint16_t base=(r1->s1==r0->s0)?r1->s2:r1->s1;
            if (base != r0->s0) {
                int mld4=(r2->tag==RT_LD4 && (r2->mask&0xffffffffULL)==0xffffffffULL && r0->aux1==2 && r2->s1==r1->s0);
                int mld8=(r2->tag==RT_LD8 && r2->mask==~0ULL && r0->aux1==3 && r2->s1==r1->s0);
                if (mld4||mld8) {
                    int t0l=lv_get(&lv[i+2],r0->s0)&&r0->s0!=r1->s0&&r0->s0!=r2->s0, adl=lv_get(&lv[i+2],r1->s0)&&r1->s0!=r2->s0;
                    u->out_slot=(uint8_t)r2->s0;
                    if (!t0l&&!adl) { u->kind=mld4?UK_LD4:UK_LD8; u->payload[0]=(uint8_t)r2->s0; u->payload[1]=(uint8_t)base; u->payload[2]=(uint8_t)r0->s1; put_i32(u->payload+4,0); }
                    else { u->kind=mld4?UK_LD4S:UK_LD8S; u->payload[0]=(uint8_t)r2->s0; u->payload[1]=(uint8_t)base; u->payload[2]=(uint8_t)r0->s1; u->payload[4]=adl?(uint8_t)r1->s0:sink; u->payload[5]=t0l?(uint8_t)r0->s0:sink; put_i16(u->payload+6,0); }
                    nu++; i += 3; continue;
                }
                int mst4=(r2->tag==RT_ST4&&r0->aux1==2&&r2->s1==r1->s0&&r2->s0!=r0->s0&&r2->s0!=r1->s0);
                int mst8=(r2->tag==RT_ST8&&r0->aux1==3&&r2->s1==r1->s0&&r2->s0!=r0->s0&&r2->s0!=r1->s0);
                if (mst4||mst8) {
                    int t0l=lv_get(&lv[i+2],r0->s0)&&r0->s0!=r1->s0, adl=lv_get(&lv[i+2],r1->s0);
                    if (!t0l&&!adl) { u->kind=mst4?UK_ST4:UK_ST8; u->payload[0]=(uint8_t)r2->s0; u->payload[1]=(uint8_t)base; u->payload[2]=(uint8_t)r0->s1; put_i32(u->payload+4,0); nu++; i+=3; continue; }
                    else if (mst4) { u->kind=UK_ST4S; u->payload[0]=(uint8_t)r2->s0; u->payload[1]=(uint8_t)base; u->payload[2]=(uint8_t)r0->s1; u->payload[4]=adl?(uint8_t)r1->s0:sink; u->payload[5]=t0l?(uint8_t)r0->s0:sink; put_i16(u->payload+6,0); nu++; i+=3; continue; }
                }
                if (i+3<n && r2->tag==RT_MOVI && r2->imm<=0xffffffffULL && r0->aux1<64 && seq[i+3].tag==RT_ST4 && seq[i+3].s0==r2->s0 && seq[i+3].s1==r1->s0 &&
                    r2->s0!=r0->s0 && r2->s0!=r1->s0 && !lv_get(&lv[i+3],r0->s0) && !lv_get(&lv[i+3],r1->s0)) {
                    u->kind=UK_ST4I; u->payload[0]=(uint8_t)base; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=r0->aux1;
                    u->payload[3]=lv_get(&lv[i+3],r2->s0)?(uint8_t)r2->s0:sink; put_u32(u->payload+4,(uint32_t)r2->imm); nu++; i+=4; continue;
                }
            }
        }
        if (i + 2 < n && r0->tag==RT_ADDM && r0->mask==~0ULL && seq[i+1].tag==RT_MOVI && seq[i+1].imm<=0xffffffffULL &&
            (seq[i+2].tag==RT_ST4||seq[i+2].tag==RT_ST1) && seq[i+2].s0==seq[i+1].s0 && seq[i+2].s1==r0->s0 && seq[i+1].s0!=r0->s0 && !lv_get(&lv[i+2],r0->s0)) {
            if (seq[i+2].tag==RT_ST4) { u->kind=UK_ST4I; u->payload[0]=(uint8_t)r0->s1; u->payload[1]=(uint8_t)r0->s2; u->payload[2]=0; u->payload[3]=lv_get(&lv[i+2],seq[i+1].s0)?(uint8_t)seq[i+1].s0:sink; put_u32(u->payload+4,(uint32_t)seq[i+1].imm); nu++; i+=3; continue; }
            else if (!lv_get(&lv[i+2],seq[i+1].s0)) { u->kind=UK_ST1I; u->payload[0]=(uint8_t)seq[i+1].imm; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)r0->s2; put_i32(u->payload+4,0); nu++; i+=3; continue; }
        }
        if (i + 1 < n && r0->tag==RT_ADDM && r0->mask==~0ULL) {
            const RawOp *r1=&seq[i+1];
            if (r1->tag==RT_LD1 && (r1->mask&0xffULL)==0xffULL && r1->s1==r0->s0) {
                int adl=lv_get(&lv[i+1],r0->s0)&&r0->s0!=r1->s0; u->out_slot=(uint8_t)r1->s0;
                if (!adl) { u->kind=UK_LD1; u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)r0->s2; put_i32(u->payload+4,0); }
                else { u->kind=UK_LD1S; u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)r0->s2; u->payload[4]=(uint8_t)r0->s0; put_i16(u->payload+6,0); }
                nu++; i+=2; continue;
            }
            if (r1->tag==RT_ST1 && r1->s1==r0->s0 && r1->s0!=r0->s0 && !lv_get(&lv[i+1],r0->s0)) {
                u->kind=UK_ST1; u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=(uint8_t)r0->s2; put_i32(u->payload+4,0); nu++; i+=2; continue;
            }
        }
        if (i + 1 < n && r0->tag==RT_ADDI && r0->mask==~0ULL && fits_i32(r0->imm)) {
            const RawOp *r1=&seq[i+1]; int64_t sdisp = (int64_t)r0->imm;
            if (((r1->tag==RT_LD4 && (r1->mask&0xffffffffULL)==0xffffffffULL)||(r1->tag==RT_LD8 && r1->mask==~0ULL)||(r1->tag==RT_LD1 && (r1->mask&0xffULL)==0xffULL)) && r1->s1==r0->s0) {
                int adl=lv_get(&lv[i+1],r0->s0)&&r0->s0!=r1->s0; u->out_slot=(uint8_t)r1->s0;
                if (!adl) { u->kind=(r1->tag==RT_LD4)?UK_LD4D:((r1->tag==RT_LD8)?UK_LD8D:UK_LD1D); u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)sdisp); nu++; i+=2; continue; }
                else if (sdisp >= -32768 && sdisp <= 32767) { u->kind=(r1->tag==RT_LD4)?UK_LD4S:((r1->tag==RT_LD8)?UK_LD8S:UK_LD1S); u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=zero; u->payload[4]=(uint8_t)r0->s0; u->payload[5]=sink; put_i16(u->payload+6,(int16_t)sdisp); nu++; i+=2; continue; }
            }
            if ((r1->tag==RT_ST4||r1->tag==RT_ST8||r1->tag==RT_ST1) && r1->s1==r0->s0 && r1->s0!=r0->s0 && !lv_get(&lv[i+1],r0->s0)) {
                u->kind=(r1->tag==RT_ST4)?UK_ST4:((r1->tag==RT_ST8)?UK_ST8:UK_ST1); u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)sdisp); nu++; i+=2; continue;
            }
        }
        if (i + 1 < n && r0->tag==RT_MOVI && r0->imm<=0xffffffffULL) {
            const RawOp *r1=&seq[i+1];
            if (r1->tag==RT_ST4 && r1->s0==r0->s0 && r1->s1!=r0->s0) { u->kind=UK_ST4I; u->payload[0]=(uint8_t)r1->s1; u->payload[1]=zero; u->payload[2]=0; u->payload[3]=lv_get(&lv[i+1],r0->s0)?(uint8_t)r0->s0:sink; put_u32(u->payload+4,(uint32_t)r0->imm); nu++; i+=2; continue; }
            if (r1->tag==RT_ST1 && r1->s0==r0->s0 && r1->s1!=r0->s0 && !lv_get(&lv[i+1],r0->s0)) { u->kind=UK_ST1I; u->payload[0]=(uint8_t)r0->imm; u->payload[1]=(uint8_t)r1->s1; u->payload[2]=zero; put_i32(u->payload+4,0); nu++; i+=2; continue; }
        }
        if (i + 1 < n && r0->tag==RT_SHLI && r0->mask==~0ULL && r0->aux1<64 && seq[i+1].tag==RT_ADDM && seq[i+1].mask==~0ULL && ((seq[i+1].s1==r0->s0)^(seq[i+1].s2==r0->s0))) {
            uint16_t base=(seq[i+1].s1==r0->s0)?seq[i+1].s2:seq[i+1].s1;
            if (base!=r0->s0 && (!lv_get(&lv[i+1],r0->s0)||r0->s0==seq[i+1].s0)) {
                if (i+2<n && (seq[i+2].tag==RT_ADDI||seq[i+2].tag==RT_SUBI) && seq[i+2].mask==~0ULL && seq[i+2].imm<=0x7fffffffULL &&
                    seq[i+2].s1==seq[i+1].s0 && (!lv_get(&lv[i+2],seq[i+1].s0)||seq[i+1].s0==seq[i+2].s0) && (!lv_get(&lv[i+2],r0->s0)||r0->s0==seq[i+2].s0)) {
                    int32_t dp=(seq[i+2].tag==RT_ADDI)?(int32_t)seq[i+2].imm:-(int32_t)seq[i+2].imm;
                    u->kind=UK_LEA64; u->out_slot=(uint8_t)seq[i+2].s0; u->payload[0]=(uint8_t)seq[i+2].s0; u->payload[1]=(uint8_t)base; u->payload[2]=(uint8_t)r0->s1; u->payload[3]=r0->aux1; put_i32(u->payload+4,dp); nu++; i+=3; continue;
                }
                u->kind=UK_LEA64; u->out_slot=(uint8_t)seq[i+1].s0; u->payload[0]=(uint8_t)seq[i+1].s0; u->payload[1]=(uint8_t)base; u->payload[2]=(uint8_t)r0->s1; u->payload[3]=r0->aux1; put_i32(u->payload+4,0); nu++; i+=2; continue;
            }
        }
        if (i + 1 < n && r0->mask==~0ULL && (r0->tag==RT_ADDM||(r0->tag==RT_SHLI&&r0->aux1<64)) &&
            (seq[i+1].tag==RT_ADDI||seq[i+1].tag==RT_SUBI) && seq[i+1].mask==~0ULL && seq[i+1].imm<=0x7fffffffULL &&
            seq[i+1].s1==r0->s0 && (!lv_get(&lv[i+1],r0->s0)||r0->s0==seq[i+1].s0)) {
            int32_t dp=(seq[i+1].tag==RT_ADDI)?(int32_t)seq[i+1].imm:-(int32_t)seq[i+1].imm;
            u->kind=UK_LEA64; u->out_slot=(uint8_t)seq[i+1].s0; u->payload[0]=(uint8_t)seq[i+1].s0;
            u->payload[1]=(r0->tag==RT_ADDM)?(uint8_t)r0->s1:zero; u->payload[2]=(r0->tag==RT_ADDM)?(uint8_t)r0->s2:(uint8_t)r0->s1; u->payload[3]=(r0->tag==RT_ADDM)?0:r0->aux1; put_i32(u->payload+4,dp); nu++; i+=2; continue;
        }
        if (i + 1 < n && r0->mask==0xffffffffULL && (r0->tag==RT_ADDM||(r0->tag==RT_SHLI&&r0->aux1<32)) &&
            (seq[i+1].tag==RT_ADDI||seq[i+1].tag==RT_SUBI) && seq[i+1].mask==0xffffffffULL && seq[i+1].imm<=0xffffffffULL &&
            seq[i+1].s1==r0->s0 && (!lv_get(&lv[i+1],r0->s0)||r0->s0==seq[i+1].s0)) {
            uint32_t dp=(seq[i+1].tag==RT_ADDI)?(uint32_t)seq[i+1].imm:(uint32_t)(0U-(uint32_t)seq[i+1].imm);
            u->kind=UK_LEA32; u->out_slot=(uint8_t)seq[i+1].s0; u->payload[0]=(uint8_t)seq[i+1].s0;
            u->payload[1]=(r0->tag==RT_ADDM)?(uint8_t)r0->s1:zero; u->payload[2]=(r0->tag==RT_ADDM)?(uint8_t)r0->s2:(uint8_t)r0->s1; u->payload[3]=(r0->tag==RT_ADDM)?0:r0->aux1; put_u32(u->payload+4,dp); nu++; i+=2; continue;
        }
        if (i + 1 < n && r0->tag==RT_LSHRI && r0->aux1<64 && seq[i+1].s1==r0->s0 && (!lv_get(&lv[i+1],r0->s0)||r0->s0==seq[i+1].s0)) {
            const RawOp *r1=&seq[i+1];
            if ((r1->tag==RT_ANDI&&r1->imm<=0xffffffffULL)||(r1->tag==RT_TRUNC&&r1->mask<=0xffffffffULL)) { u->kind=UK_SHRAND; u->out_slot=(uint8_t)r1->s0; u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=r0->aux1; u->payload[3]=0; put_u32(u->payload+4,(uint32_t)(r1->tag==RT_ANDI?r1->imm:r1->mask)); nu++; i+=2; continue; }
            if (r1->tag==RT_XORI&&r1->imm<=0xffffffffULL) { u->kind=UK_SHRXOR; u->out_slot=(uint8_t)r1->s0; u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=r0->aux1; put_u32(u->payload+4,(uint32_t)r1->imm); nu++; i+=2; continue; }
            if (r1->tag==RT_ORI&&r1->imm<=0xffffffffULL)  { u->kind=UK_SHROR;  u->out_slot=(uint8_t)r1->s0; u->payload[0]=(uint8_t)r1->s0; u->payload[1]=(uint8_t)r0->s1; u->payload[2]=r0->aux1; put_u32(u->payload+4,(uint32_t)r1->imm); nu++; i+=2; continue; }
        }
        if (i + 1 < n && (r0->tag==RT_CMP||r0->tag==RT_CMPI) &&
            (seq[i+1].tag==RT_JNZ||((seq[i+1].tag==RT_JEQI||seq[i+1].tag==RT_JNEI)&&seq[i+1].imm==0)) &&
            seq[i+1].s0==r0->s0 && !lv_get(&lv[i+1],r0->s0)) {
            uint8_t op=r0->aux1;
            if (seq[i+1].tag==RT_JEQI && op<10) { static const uint8_t inv_op[10]={1,0,5,4,3,2,9,8,7,6}; op=inv_op[op]; }
            if (op < 6) {
                if (r0->tag==RT_CMP) {
                    if (op==0||op==1) { u->kind=UK_JEQ_RR; u->payload[0]=r0->s1; u->payload[1]=r0->s2; u->payload[2]=(op==1); u->br_tgt=seq[i+1].tgt; }
                    else { int sw=(op==3||op==4); u->kind=UK_JLT_RR; u->payload[0]=sw?r0->s2:r0->s1; u->payload[1]=sw?r0->s1:r0->s2; u->payload[2]=(op==5||op==3); u->br_tgt=seq[i+1].tgt; }
                    nu++; i+=2; continue;
                } else if (r0->imm < 256) {
                    if (op==0||op==1) { u->kind=UK_JEQ_RI8; u->payload[0]=r0->s1; u->payload[1]=(op==1); u->payload[2]=(uint8_t)r0->imm; u->br_tgt=seq[i+1].tgt; }
                    else { u->kind=UK_JLT_RI8; u->payload[0]=r0->s1; u->payload[1]=(op==5||op==3); u->payload[2]=(uint8_t)r0->imm; u->payload[3]=(op==3||op==4); u->br_tgt=seq[i+1].tgt; }
                    nu++; i+=2; continue;
                } else if (r0->imm <= 0xffffffffULL) {
                    if (op==0||op==1) { u->kind=UK_JEQ_RI32; u->payload[0]=r0->s1; u->payload[1]=(op==1); put_u32(u->payload+8,(uint32_t)r0->imm); u->br_tgt=seq[i+1].tgt; }
                    else { u->kind=UK_JLT_RI32; u->payload[0]=r0->s1; u->payload[1]=(op==5||op==3); u->payload[2]=(op==3||op==4); put_u32(u->payload+8,(uint32_t)r0->imm); u->br_tgt=seq[i+1].tgt; }
                    nu++; i+=2; continue;
                } else if (op >= 2) {
                    if (op == 2) { u->kind=UK_JULT_RI64; u->payload[0]=r0->s1; put_u64(u->payload+8, r0->imm); u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue; }
                    if (op == 3) {
                        if (r0->imm == ~0ULL) { u->kind=UK_JMP; u->br_tgt=seq[i+1].tgt; }
                        else { u->kind=UK_JULT_RI64; u->payload[0]=r0->s1; put_u64(u->payload+8, r0->imm + 1); u->br_tgt=seq[i+1].tgt; }
                        nu++; i+=2; continue;
                    }
                    if (op == 4) { u->kind=UK_JUGT_RI64; u->payload[0]=r0->s1; put_u64(u->payload+8, r0->imm); u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue; }
                    if (op == 5) { u->kind=UK_JUGT_RI64; u->payload[0]=r0->s1; put_u64(u->payload+8, r0->imm - 1); u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue; }
                }
            }
            if (r0->tag==RT_CMPI && r0->aux2==56 && op>=6 && op<=9) {
                static const uint8_t js_map[4]={2,1,0,3}; int8_t jc=-1;
                if (r0->imm==0) jc=(int8_t)js_map[op-6];
                else if (r0->imm==1) { if (op==9) jc=0; else if (op==6) jc=1; }
                else if (r0->imm==0xffULL||r0->imm==~0ULL) { if (op==8) jc=3; else if (op==7) jc=2; }
                if (jc>=0) { u->kind=UK_JS8; u->payload[0]=r0->s1; u->payload[1]=(uint8_t)jc; u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue; }
            }
            if (r0->tag==RT_CMPI && r0->aux2==32 && op>=6 && op<=9) {
                if ((r0->imm==0&&(op==6||op==9))||((r0->imm==0xffffffffULL||r0->imm==~0ULL)&&(op==7||op==8))) {
                    u->kind=UK_JTST32; u->payload[0]=r0->s1; u->payload[1]=(op==6||op==7)?0:1; put_u32(u->payload+8,0x80000000U); u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue;
                }
            }
            if (r0->tag==RT_CMPI && r0->aux2==0 && op>=6 && op<=9) {
                static const uint8_t js_map[4]={2,1,0,3}; int8_t jc=-1;
                if (r0->imm==0) jc=(int8_t)js_map[op-6];
                else if (r0->imm==1) { if (op==9) jc=0; else if (op==6) jc=1; }
                else if (r0->imm==~0ULL) { if (op==8) jc=3; else if (op==7) jc=2; }
                if (jc>=0) { u->kind=UK_JS64; u->payload[0]=r0->s1; u->payload[1]=(uint8_t)jc; u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue; }
            }
            if (r0->tag==RT_CMP) { u->fb_fn=h_c_jcmp_gen; u->fb_slots=1; u->fb_broff=4; u->br_tgt=seq[i+1].tgt; u->payload[0]=r0->s1; u->payload[1]=r0->s2; u->payload[2]=op; u->payload[3]=r0->aux2; nu++; i+=2; continue; }
            else { u->fb_fn=h_c_jcmpI_gen; u->fb_slots=2; u->fb_broff=4; u->br_tgt=seq[i+1].tgt; u->payload[0]=r0->s1; u->payload[1]=op; u->payload[2]=r0->aux2; put_u64(u->payload+8,r0->imm); nu++; i+=2; continue; }
        }
        if (i+1<n && r0->tag==RT_ADDI && r0->mask==0xffffffffULL && r0->imm==1 && r0->s0==r0->s1 && seq[i+1].tag==RT_JULT && seq[i+1].s0==r0->s0 && seq[i+1].s1!=r0->s0) {
            u->kind=UK_INCJLT; u->payload[0]=r0->s0; u->payload[1]=seq[i+1].s1; u->payload[2]=1; u->br_tgt=seq[i+1].tgt; nu++; i+=2; continue;
        }
        if (r0->tag==RT_JVGT || r0->tag==RT_JVGE) {
            u->kind=UK_LD1; u->out_slot=sink; u->payload[0]=sink; u->payload[1]=(uint8_t)r0->s0; u->payload[2]=(uint8_t)r0->s1; put_i32(u->payload+4,0); nu++;
            UOp *u2=&uops[nu]; memset(u2,0,sizeof(*u2)); memset(&u2->lv_after,0xff,sizeof(u2->lv_after)); u2->out_slot=255; u2->kind=UK_JS8; u2->payload[0]=sink; u2->payload[1]=(r0->tag==RT_JVGT)?0:3; u2->br_tgt=r0->tgt; nu++; i+=1; continue;
        }
        switch (r0->tag) {
            case RT_ADDM: if (r0->mask==~0ULL) { u->kind=UK_LEA64; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=0; put_i32(u->payload+4,0); } else if (r0->mask==0xffffffffULL) { u->kind=UK_LEA32; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=0; put_u32(u->payload+4,0); } break;
            case RT_SUBM: if (r0->mask==~0ULL) { u->kind=UK_SUB64; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; } else if (r0->mask==0xffffffffULL) { u->kind=UK_SUB32; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; } break;
            case RT_ADDI: if (r0->mask==~0ULL && fits_i32(r0->imm)) { u->kind=UK_ADD64I; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; put_i32(u->payload+4,(int32_t)r0->imm); } else if (r0->mask==0xffffffffULL && r0->imm<=0xffffffffULL) { u->kind=UK_ADD32I; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; put_u32(u->payload+4,(uint32_t)r0->imm); } break;
            case RT_SUBI: if (r0->mask==~0ULL && r0->imm<=0x7fffffffULL) { u->kind=UK_ADD64I; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; put_i32(u->payload+4,-(int32_t)r0->imm); } else if (r0->mask==0xffffffffULL && r0->imm<=0xffffffffULL) { u->kind=UK_ADD32I; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; put_u32(u->payload+4,(uint32_t)(0U-(uint32_t)r0->imm)); } break;
            case RT_MULI: if (r0->mask==0xffffffffULL && r0->imm<=0xffffffffULL) { u->kind=UK_MULI32; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; put_u32(u->payload+4,(uint32_t)r0->imm); } break;
            case RT_SHLI: if (r0->mask==~0ULL&&r0->aux1<64) { u->kind=UK_LEA64; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=zero; u->payload[2]=r0->s1; u->payload[3]=r0->aux1; put_i32(u->payload+4,0); } else if (r0->mask==0xffffffffULL&&r0->aux1<32) { u->kind=UK_LEA32; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=zero; u->payload[2]=r0->s1; u->payload[3]=r0->aux1; put_u32(u->payload+4,0); } break;
            case RT_LSHRI: if (r0->aux1<64) { u->kind=UK_SHRAND; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->aux1; u->payload[3]=(uint8_t)(int8_t)-1; put_u32(u->payload+4,0xffffffffU); } break;
            case RT_ANDI: if (r0->imm<=0xffffffffULL) { u->kind=UK_SHRAND; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; u->payload[3]=0; put_u32(u->payload+4,(uint32_t)r0->imm); } break;
            case RT_XORI: if (r0->imm<=0xffffffffULL) { u->kind=UK_SHRXOR; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; put_u32(u->payload+4,(uint32_t)r0->imm); } break;
            case RT_ORI:  if (r0->imm<=0xffffffffULL) { u->kind=UK_SHROR;  u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; put_u32(u->payload+4,(uint32_t)r0->imm); } break;
            case RT_TRUNC: if (r0->mask<=0xffffffffULL) { u->kind=UK_SHRAND; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; u->payload[3]=0; put_u32(u->payload+4,(uint32_t)r0->mask); } break;
            case RT_AND: u->kind=UK_BITR; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=1; break;
            case RT_XOR: u->kind=UK_BITR; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=2; break;
            case RT_OR:  u->kind=UK_BITR; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=3; break;
            case RT_MOV: case RT_ZEXT: u->kind=UK_ADD64I; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; put_i32(u->payload+4,0); break;
            case RT_MOVI: if (r0->imm<=0xffffffffULL) { u->kind=UK_MOVI32; u->out_slot=r0->s0; u->payload[0]=r0->s0; put_u32(u->payload+4,(uint32_t)r0->imm); } break;
            case RT_SELECT: u->kind=UK_SELECT; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=r0->s3; break;
            case RT_CMP:  if (r0->aux1<6) { u->kind=UK_CMP_RR; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; u->payload[3]=r0->aux1; } break;
            case RT_CMPI: if (r0->aux1<6 && r0->imm<256) { u->kind=UK_CMP_RI8; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=(uint8_t)r0->imm; u->payload[3]=r0->aux1; } break;
            case RT_LD4: if ((r0->mask&0xffffffffULL)==0xffffffffULL) { u->kind=UK_LD4; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,0); } break;
            case RT_LD8: if (r0->mask==~0ULL) { u->kind=UK_LD8; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,0); } break;
            case RT_LD1: if ((r0->mask&0xffULL)==0xffULL) { u->kind=UK_LD1; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,0); } break;
            case RT_LD4X: if (fits_i32(r0->imm) && (r0->mask&0xffffffffULL)==0xffffffffULL) { u->kind=UK_LD4; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_LD1X: if (fits_i32(r0->imm) && (r0->mask&0xffULL)==0xffULL) { u->kind=UK_LD1; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_LD8D: if (fits_i32(r0->imm) && r0->mask==~0ULL) { u->kind=UK_LD8; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_LD8X: if (fits_i32(r0->imm) && r0->mask==~0ULL) { u->kind=UK_LD8; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_LD4D: if (fits_i32(r0->imm) && (r0->mask&0xffffffffULL)==0xffffffffULL) { u->kind=UK_LD4; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_LD1D: if (fits_i32(r0->imm) && (r0->mask&0xffULL)==0xffULL) { u->kind=UK_LD1; u->out_slot=r0->s0; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_ST4: u->kind=UK_ST4; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,0); break;
            case RT_ST8: u->kind=UK_ST8; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,0); break;
            case RT_ST1: u->kind=UK_ST1; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,0); break;
            case RT_ST4X: if (fits_i32(r0->imm)) { u->kind=UK_ST4; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_ST1X: if (fits_i32(r0->imm)) { u->kind=UK_ST1; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_ST8D: if (fits_i32(r0->imm)) { u->kind=UK_ST8; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_ST8X: if (fits_i32(r0->imm)) { u->kind=UK_ST8; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=r0->s2; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_ST4D: if (fits_i32(r0->imm)) { u->kind=UK_ST4; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_ST1D: if (fits_i32(r0->imm)) { u->kind=UK_ST1; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=zero; put_i32(u->payload+4,(int32_t)r0->imm); } break;
            case RT_JEQ:  u->kind=UK_JEQ_RR; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; u->br_tgt=r0->tgt; break;
            case RT_JNE:  u->kind=UK_JEQ_RR; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=1; u->br_tgt=r0->tgt; break;
            case RT_JULT: u->kind=UK_JLT_RR; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; u->br_tgt=r0->tgt; break;
            case RT_JUGE: u->kind=UK_JLT_RR; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=1; u->br_tgt=r0->tgt; break;
            case RT_JNZ:  u->kind=UK_JEQ_RI8; u->payload[0]=r0->s0; u->payload[1]=1; u->payload[2]=0; u->br_tgt=r0->tgt; break;
            case RT_JSGT8: u->kind=UK_JS8; u->payload[0]=r0->s0; u->payload[1]=0; u->br_tgt=r0->tgt; break;
            case RT_JSLT8: u->kind=UK_JS8; u->payload[0]=r0->s0; u->payload[1]=2; u->br_tgt=r0->tgt; break;
            case RT_JEQI: if (r0->imm<256) { u->kind=UK_JEQ_RI8; u->payload[0]=r0->s0; u->payload[1]=0; u->payload[2]=(uint8_t)r0->imm; u->br_tgt=r0->tgt; } else if (r0->imm<=0xffffffffULL) { u->kind=UK_JEQ_RI32; u->payload[0]=r0->s0; u->payload[1]=0; put_u32(u->payload+8,(uint32_t)r0->imm); u->br_tgt=r0->tgt; } break;
            case RT_JNEI: if (r0->imm<256) { u->kind=UK_JEQ_RI8; u->payload[0]=r0->s0; u->payload[1]=1; u->payload[2]=(uint8_t)r0->imm; u->br_tgt=r0->tgt; } else if (r0->imm<=0xffffffffULL) { u->kind=UK_JEQ_RI32; u->payload[0]=r0->s0; u->payload[1]=1; put_u32(u->payload+8,(uint32_t)r0->imm); u->br_tgt=r0->tgt; } break;
            case RT_JTST: if (r0->imm<256) { u->kind=UK_JTST8; u->payload[0]=r0->s0; u->payload[1]=0; u->payload[2]=(uint8_t)r0->imm; u->br_tgt=r0->tgt; } else if (r0->imm<=0xffffffffULL) { u->kind=UK_JTST32; u->payload[0]=r0->s0; u->payload[1]=0; put_u32(u->payload+8,(uint32_t)r0->imm); u->br_tgt=r0->tgt; } break;
            case RT_JNTST: if (r0->imm<256) { u->kind=UK_JTST8; u->payload[0]=r0->s0; u->payload[1]=1; u->payload[2]=(uint8_t)r0->imm; u->br_tgt=r0->tgt; } else if (r0->imm<=0xffffffffULL) { u->kind=UK_JTST32; u->payload[0]=r0->s0; u->payload[1]=1; put_u32(u->payload+8,(uint32_t)r0->imm); u->br_tgt=r0->tgt; } break;
            case RT_INCJLT: u->kind=UK_INCJLT; u->payload[0]=r0->s0; u->payload[1]=r0->s1; u->payload[2]=0; u->br_tgt=r0->tgt; break;
            case RT_JMP: u->kind=UK_JMP; u->br_tgt=r0->tgt; break;
            default: break;
        }
        if (u->kind == UK_FALLBACK) emit_fallback_uop(rp, r0, stride, fn_rc, u);
        nu++; i += 1;
    }
    if (nu > prev_nu && n > 0) { for (size_t q = prev_nu; q < nu; q++) uops[q].lv_after = lv[n - 1]; }
    return nu;
}

static size_t opt_and_lower_single_bb(const RawProg *rp, uint16_t stride, uint16_t fn_rc,
                                      RawOp *bb_seq, Live256 *bb_lv, uint8_t *dead_buf, size_t slen,
                                      uint8_t sink, uint8_t zero, UOp *out_uops) {
    uint8_t cmap[256];
    uint64_t cmap_dirty_w[4] = {0, 0, 0, 0}, is_u32_w[4] = {0, 0, 0, 0};
    for (size_t k = 0; k < slen; k++) {
        RawOp *r = &bb_seq[k];
        if ((cmap_dirty_w[0] | cmap_dirty_w[1] | cmap_dirty_w[2] | cmap_dirty_w[3]) &&
            r->tag != RT_CALL && r->tag != RT_RET && r->tag != RT_LIMB_KERN) {
            rewrite_reads(r, cmap, cmap_dirty_w);
        }
        if (r->tag == RT_TRUNC && (r->mask == ~0ULL || (r->mask == 0xffffffffULL && ((is_u32_w[r->s1 >> 6] >> (r->s1 & 63)) & 1ULL)))) r->tag = RT_MOV;
        Live256 od, ou; raw_op_defs_uses(rp, r, &od, &ou);
        for (int w = 0; w < 4; w++) {
            uint64_t m = od.w[w];
            while (m) {
                int ds = (w << 6) + __builtin_ctzll(m);
                if (cmap_dirty_w[0] | cmap_dirty_w[1] | cmap_dirty_w[2] | cmap_dirty_w[3]) {
                    for (int dw = 0; dw < 4; dw++) {
                        uint64_t dm = cmap_dirty_w[dw];
                        while (dm) {
                            int b = __builtin_ctzll(dm);
                            int s = (dw << 6) + b;
                            if (cmap[s] == ds) cmap_dirty_w[dw] &= ~(1ULL << b);
                            dm &= dm - 1;
                        }
                    }
                }
                cmap_dirty_w[ds >> 6] &= ~(1ULL << (ds & 63));
                is_u32_w[ds >> 6] &= ~(1ULL << (ds & 63));
                m &= m - 1;
            }
        }
        if (r->tag == RT_MOV || r->tag == RT_ZEXT) {
            uint8_t dst = (uint8_t)r->s0, src = cm_get(cmap, cmap_dirty_w, r->s1);
            if (src != dst) { cmap[dst] = src; cmap_dirty_w[dst >> 6] |= (1ULL << (dst & 63)); }
            else cmap_dirty_w[dst >> 6] &= ~(1ULL << (dst & 63));
            if ((is_u32_w[r->s1 >> 6] >> (r->s1 & 63)) & 1ULL) is_u32_w[dst >> 6] |= (1ULL << (dst & 63));
            else is_u32_w[dst >> 6] &= ~(1ULL << (dst & 63));
        } else if (raw_produces_u32(r)) is_u32_w[r->s0 >> 6] |= (1ULL << (r->s0 & 63));
    }
    v6_sink_local_addr(rp, bb_seq, slen);
    /* Local cmp-sinking: sink RT_CMP/RT_CMPI past 1..3 pure ops right up to RT_SELECT */
    for (size_t k = 0; k + 2 < slen; k++) {
        RawOp *rc = &bb_seq[k];
        if ((rc->tag != RT_CMP && rc->tag != RT_CMPI) || rc->aux1 >= 6) continue;
        uint16_t cd = rc->s0, ca = rc->s1, cb = (rc->tag == RT_CMP) ? rc->s2 : 0xffff;
        for (size_t j = k + 2; j < slen && j <= k + 4; j++) {
            if (bb_seq[j].tag == RT_SELECT && bb_seq[j].s1 == cd) {
                int ok = 1;
                for (size_t t = k + 1; t < j; t++) {
                    if (!raw_is_pure_dead_elim(bb_seq[t].tag)) { ok = 0; break; }
                    Live256 od, ou; raw_op_defs_uses(rp, &bb_seq[t], &od, &ou);
                    if (lv_get(&ou,cd)||lv_get(&od,cd)||lv_get(&od,ca)||(cb<256&&lv_get(&od,cb))) { ok = 0; break; }
                }
                if (ok) {
                    RawOp tmp = *rc;
                    for (size_t t = k; t < j - 1; t++) bb_seq[t] = bb_seq[t + 1];
                    bb_seq[j - 1] = tmp;
                }
                break;
            }
        }
    }
    if (slen > 0) {
        Live256 cur_lv = bb_lv[slen - 1];
        memset(dead_buf, 0, slen);
        for (int k = (int)slen - 1; k >= 0; k--) {
            bb_lv[k] = cur_lv;
            const RawOp *r = &bb_seq[k];
            if ((raw_is_pure_dead_elim(r->tag) && !lv_get(&cur_lv, r->s0)) || ((r->tag == RT_MOV || r->tag == RT_ZEXT) && r->s0 == r->s1)) {
                dead_buf[k] = 1; continue;
            }
            Live256 od, ou; raw_op_defs_uses(rp, r, &od, &ou);
            for (int w = 0; w < 4; w++) cur_lv.w[w] = (cur_lv.w[w] & ~od.w[w]) | ou.w[w];
        }
        size_t nlen = 0;
        for (size_t k = 0; k < slen; k++) if (!dead_buf[k]) { if (nlen != k) { bb_seq[nlen] = bb_seq[k]; bb_lv[nlen] = bb_lv[k]; } nlen++; }
        slen = nlen;
    }
    /* Bitwise & equality commutative canonicalization */
    for (size_t k = 1; k < slen; k++) {
        const RawOp *prev = &bb_seq[k - 1];
        if (raw_is_branch(prev->tag) || prev->tag==RT_ST1 || prev->tag==RT_ST2 || prev->tag==RT_ST4 ||
            prev->tag==RT_ST8 || prev->tag==RT_ST4X || prev->tag==RT_ST1X || prev->tag==RT_ST8D ||
            prev->tag==RT_ST8X || prev->tag==RT_ST4D || prev->tag==RT_ST1D ||
            prev->tag==RT_CALL || prev->tag==RT_RET || prev->tag==RT_TRAP) continue;
        uint16_t pd = prev->s0; RawOp *cur = &bb_seq[k];
        if ((cur->tag==RT_AND||cur->tag==RT_OR||cur->tag==RT_XOR) && cur->s2==pd && cur->s1!=pd) { uint16_t t=cur->s1; cur->s1=cur->s2; cur->s2=t; }
        else if ((cur->tag==RT_JEQ||cur->tag==RT_JNE) && cur->s1==pd && cur->s0!=pd) { uint16_t t=cur->s0; cur->s0=cur->s1; cur->s1=t; }
    }
    return lower_bb_to_uops(rp, stride, fn_rc, bb_seq, bb_lv, slen, sink, zero, out_uops);
}
"""
