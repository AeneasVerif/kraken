"""Verified opcode-130 stdlib kernel C templates for `scripts/opt_pack64_c.py` (100% pure bytecode)."""

_V6_STD_KERNEL_TYPES_AND_PARSE_C = r"""
/* ===== VERIFIED PURE-BYTECODE STDLIB KERNELS (OPCODE 130) ===== */
extern lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_packStdKernelFlat(lean_object*);

typedef struct V6InvStep { uint8_t op; uint64_t imm, mask; } V6InvStep;
typedef struct V6InvExpr { uint8_t leaf_kind, n_steps; uint16_t leaf_slot; uint64_t leaf_imm; V6InvStep steps[8]; } V6InvExpr;
typedef struct V6BitAddr { V6InvExpr base, off; uint8_t has_off, off32; uint64_t disp; } V6BitAddr;
typedef struct V6BitExtra { V6BitAddr ba_dst, ba_src0, ba_src1; V6InvExpr inv_arg; } V6BitExtra;
typedef struct V6StdKernel {
  uint8_t subop, real_subop, kind, width, op_sub, flags, flags2, valid;
  uint16_t s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12;
  uint32_t tgt0, tgt1, tgt2;
  uint64_t u0, u1, u2, u3;
  V6BitExtra *bx;
} V6StdKernel;

typedef struct V6Rd { const uint8_t *p; size_t pos, len; } V6Rd;
static inline int v6r_u8(V6Rd *r, uint8_t *o) { if (r->pos + 1 > r->len) return 0; *o = r->p[r->pos++]; return 1; }
static inline int v6r_u16(V6Rd *r, uint16_t *o) { if (r->pos + 2 > r->len) return 0; memcpy(o, r->p + r->pos, 2); r->pos += 2; return 1; }
static inline int v6r_u32(V6Rd *r, uint32_t *o) { if (r->pos + 4 > r->len) return 0; memcpy(o, r->p + r->pos, 4); r->pos += 4; return 1; }
static inline int v6r_u64(V6Rd *r, uint64_t *o) { if (r->pos + 8 > r->len) return 0; memcpy(o, r->p + r->pos, 8); r->pos += 8; return 1; }

static int v6r_inv(V6Rd *r, V6InvExpr *e) {
  memset(e, 0, sizeof(*e));
  V6InvStep tmp[8]; uint8_t ns = 0, tag = 0;
  for (;;) {
    if (!v6r_u8(r, &tag)) return 0;
    if (tag == 0) { e->leaf_kind = 0; if (!v6r_u16(r, &e->leaf_slot)) return 0; break; }
    if (tag == 1) { e->leaf_kind = 1; if (!v6r_u64(r, &e->leaf_imm)) return 0; break; }
    if (tag == 5) { e->leaf_kind = 5; if (!v6r_u16(r, &e->leaf_slot) || !v6r_u64(r, &e->leaf_imm)) return 0; break; }
    if (tag < 2 || tag > 4 || ns >= 8) return 0;
    tmp[ns].op = tag;
    if (!v6r_u64(r, &tmp[ns].imm) || !v6r_u64(r, &tmp[ns].mask)) return 0;
    ns++;
  }
  e->n_steps = ns;
  for (uint8_t i = 0; i < ns; i++) e->steps[i] = tmp[ns - 1 - i];
  return 1;
}
static int v6r_baddr(V6Rd *r, V6BitAddr *a) {
  memset(a, 0, sizeof(*a)); uint8_t fl = 0;
  if (!v6r_u8(r, &fl) || !v6r_u64(r, &a->disp) || !v6r_inv(r, &a->base)) return 0;
  a->has_off = fl & 1; a->off32 = (fl >> 1) & 1;
  return !a->has_off || v6r_inv(r, &a->off);
}
static void v6_free_kernels(V6StdKernel *ks, size_t n) {
  if (!ks) return;
  for (size_t i = 0; i < n; i++) free(ks[i].bx);
  free(ks);
}
static int v6_parse_std_kernel_fn(const uint8_t *buf, size_t len, uint32_t expected_fi, uint32_t fn_len, V6StdKernel *k) {
  memset(k, 0, sizeof(*k)); k->tgt0 = k->tgt1 = k->tgt2 = UINT32_MAX;
  V6Rd r = { buf, 0, len }; uint32_t fi = 0, t0 = 0, t1 = 0, t2 = 0, t3 = 0; uint8_t sub = 0;
  if (!v6r_u32(&r, &fi) || !v6r_u8(&r, &sub) || fi != expected_fi) return 0;
  k->subop = (sub == 6 || sub == 7) ? 2 : sub;
  k->real_subop = sub;
  if (sub == 0) {
    if (!v6r_u8(&r,&k->width)||!v6r_u8(&r,&k->kind)||!v6r_u8(&r,&k->flags)||!v6r_u8(&r,&k->flags2)||
        !v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||!v6r_u16(&r,&k->s3)||
        !v6r_u64(&r,&k->u0)||!v6r_u64(&r,&k->u1)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||
        !v6r_u64(&r,&k->u3)||!v6r_u16(&r,&k->s6)||!v6r_u16(&r,&k->s7)||!v6r_u64(&r,&k->u2)||
        !v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||t2>=fn_len) return 0;
    k->tgt0 = t2; k->valid = 1; return 1;
  } else if (sub == 1) {
    if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
        !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||
        !v6r_u16(&r,&k->s7)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||t1>=fn_len) return 0;
    k->tgt0 = t1; k->valid = 1; return 1;
  } else if (sub == 2) {
    if (!v6r_u8(&r, &k->kind)) return 0;
    if (k->kind == 0) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||
          !v6r_u32(&r,&t2)||t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    } else if (k->kind == 1) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||
          t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    } else if (k->kind == 2) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||
          !v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||!v6r_u32(&r,&t3)||t1>=fn_len||t2>=fn_len||t3>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->tgt2 = t3; k->valid = 1; return 1;
    } else if (k->kind == 3) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||
          t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    } else if (k->kind == 4) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||
          t1>=fn_len) return 0;
      k->tgt0 = t1; k->valid = 1; return 1;
    } else if (k->kind == 5) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u8(&r,&k->width)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||
          !v6r_u16(&r,&k->s2)||!v6r_u16(&r,&k->s3)||!v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||
          !v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    }
    return 0;
  } else if (sub == 3) {
    if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
        !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||
        !v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||!v6r_u32(&r,&t3)||
        t2>=fn_len||t3>=fn_len) return 0;
    k->tgt0 = t2; k->tgt1 = t3; k->valid = 1; return 1;
  } else if (sub == 4) {
    if (!v6r_u8(&r,&k->width)||!v6r_u8(&r,&k->kind)||!v6r_u8(&r,&k->op_sub)||!v6r_u8(&r,&k->flags)||
        !v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||
        !v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||t2>=fn_len) return 0;
    V6BitExtra *bx = (V6BitExtra *)calloc(1, sizeof(V6BitExtra));
    if (!bx) return 0;
    int ok = (!(k->flags & 1) || v6r_baddr(&r, &bx->ba_dst)) && v6r_baddr(&r, &bx->ba_src0);
    if (ok && k->kind == 1) ok = v6r_inv(&r, &bx->inv_arg);
    else if (ok && k->kind == 2) ok = v6r_baddr(&r, &bx->ba_src1);
    else if (ok && k->kind == 3) { ok = v6r_inv(&r, &bx->inv_arg) && v6r_u32(&r, &t3) && t3 < fn_len; if (ok) k->tgt1 = t3; }
    else if (k->kind != 0) ok = 0;
    if (!ok) { free(bx); return 0; }
    k->bx = bx; k->tgt0 = t2; k->valid = 1; return 1;
  } else if (sub == 5) { k->valid = 1; return 1;
  } else if (sub == 6) {
    if (!v6r_u8(&r, &k->kind)) return 0;
    if (k->kind == 0) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u8(&r,&k->op_sub)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||
          !v6r_u16(&r,&k->s2)||!v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||
          !v6r_u16(&r,&k->s6)||!v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||
          !v6r_u32(&r,&t2)||t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    } else if (k->kind == 1) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||
          !v6r_u16(&r,&k->s7)||!v6r_u16(&r,&k->s8)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||
          !v6r_u32(&r,&t2)||!v6r_u32(&r,&t3)||t1>=fn_len||t2>=fn_len||((k->flags&1)&&t3>=fn_len)) return 0;
      k->tgt0 = t1; k->tgt1 = t2; if (k->flags & 1) k->tgt2 = t3; k->valid = 1; return 1;
    } else if (k->kind == 2) {
      if (!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||t1>=fn_len) return 0;
      k->tgt0 = t1; k->valid = 1; return 1;
    } else if (k->kind == 3) {
      if (!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||!v6r_u16(&r,&k->s3)||
          !v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||!v6r_u16(&r,&k->s7)||
          !v6r_u64(&r,&k->u0)||!v6r_u64(&r,&k->u1)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||
          !v6r_u32(&r,&t2)||t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    } else if (k->kind == 4) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||
          !v6r_u16(&r,&k->s7)||!v6r_u16(&r,&k->s8)||!v6r_u16(&r,&k->s9)||!v6r_u16(&r,&k->s10)||
          !v6r_u16(&r,&k->s11)||!v6r_u16(&r,&k->s12)||!v6r_u64(&r,&k->u0)||!v6r_u64(&r,&k->u1)||
          !v6r_u64(&r,&k->u2)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||
          t1>=fn_len||t2>=fn_len) return 0;
      k->tgt0 = t1; k->tgt1 = t2; k->valid = 1; return 1;
    }
    return 0;
  } else if (sub == 7) {
    if (!v6r_u8(&r,&k->width)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
        !v6r_u16(&r,&k->s3)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||t1>=fn_len) return 0;
    k->tgt0 = t1; k->valid = 1; return 1;
  } else if (sub == 8) {
    if (!v6r_u8(&r, &k->kind) || k->kind > 1) return 0;
    k->valid = 1; return 1;
  }
  return 0;
}
#define V6_MS(x) ((x) = perm ? (((x) < 256) ? perm[(x)] : (x)) : (uint16_t)((x) + add))
static inline void v6_map_inv(V6InvExpr *e, uint16_t add, const uint16_t *perm) {
  if (e->leaf_kind == 0 || e->leaf_kind == 5) V6_MS(e->leaf_slot);
}
static inline void v6_map_ba(V6BitAddr *a, uint16_t add, const uint16_t *perm) {
  v6_map_inv(&a->base, add, perm); if (a->has_off) v6_map_inv(&a->off, add, perm);
}
static void v6_map_kslots(V6StdKernel *k, uint16_t add, const uint16_t *perm) {
  uint8_t rs = k->real_subop;
  if (rs == 0) {
    V6_MS(k->s0); if (k->flags & 8) V6_MS(k->s1); if (!(k->flags & 32)) V6_MS(k->s2);
    if (k->flags & 16) V6_MS(k->s3); V6_MS(k->s4); if (k->flags & 64) V6_MS(k->s5);
    if (k->kind >= 1) V6_MS(k->s6); if (k->kind == 2 && (k->flags2 & 1)) V6_MS(k->s7);
  } else if (rs == 1) {
    V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); if (k->flags & 1) V6_MS(k->s3);
    V6_MS(k->s4); if (k->flags & 2) V6_MS(k->s5); V6_MS(k->s6); V6_MS(k->s7);
  } else if (rs == 2) {
    V6_MS(k->s0); V6_MS(k->s1);
    if (k->kind == 1 || k->kind == 3) { if (k->flags & 1) V6_MS(k->s2); if (k->flags & 2) V6_MS(k->s3); }
    else if (k->kind == 5) { V6_MS(k->s2); V6_MS(k->s3); }
    else { V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4); }
  } else if (rs == 3) {
    V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4); V6_MS(k->s5); V6_MS(k->s6);
  } else if (rs == 4 && k->bx) {
    V6_MS(k->s0); if (!(k->flags & 2)) V6_MS(k->s1);
    if (k->flags & 1) v6_map_ba(&k->bx->ba_dst, add, perm);
    v6_map_ba(&k->bx->ba_src0, add, perm);
    if (k->kind == 2) v6_map_ba(&k->bx->ba_src1, add, perm);
    if (k->kind == 1 || k->kind == 3) v6_map_inv(&k->bx->inv_arg, add, perm);
  } else if (rs == 6) {
    if (k->kind == 0) {
      V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4);
      if (k->flags & 2) V6_MS(k->s5); if (k->flags & 4) V6_MS(k->s6);
    } else if (k->kind == 1) {
      V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4);
      V6_MS(k->s5); V6_MS(k->s6); V6_MS(k->s7); if (k->flags & 1) V6_MS(k->s8);
    } else if (k->kind == 2) {
      V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2);
    } else if (k->kind == 3) {
      V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3);
      V6_MS(k->s4); V6_MS(k->s5); V6_MS(k->s6); V6_MS(k->s7);
    } else if (k->kind == 4) {
      V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4);
      V6_MS(k->s5); V6_MS(k->s6); V6_MS(k->s7); V6_MS(k->s8);
      if (k->flags & 2) V6_MS(k->s9); if (k->flags & 4) V6_MS(k->s10);
      if (k->flags & 8) V6_MS(k->s11); if (k->flags & 16) V6_MS(k->s12);
    }
  } else if (rs == 7) {
    V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3);
  }
}
#undef V6_MS
"""

_V6_STD_KERNEL_HANDLERS_C = r"""
/* Generic stdlib kernels (.text.vm_cold, 0B hot L1i) */
H_COLD static lean_object* h_memfill_loop(H_ARGS) {
    uint64_t idx = slots[pc->b[0]], lim = slots[pc->b[1]], base = slots[pc->b[2]];
    uint64_t val = pc->b[5] ? (uint64_t)p_u32(pc->b + 8) : slots[pc->b[3]];
    uint8_t esz = pc->b[4]; uint64_t sh = (esz == 8) ? 3 : ((esz == 4) ? 2 : 0);
    if (idx < lim) {
        uint64_t cnt = lim - idx; uint8_t *dst = mem + base + (idx << sh);
        if (val == 0) memset(dst, 0, cnt * esz);
        else if (esz == 1) memset(dst, (int)(val & 0xff), cnt);
        else if (esz == 4) { uint32_t v32 = (uint32_t)val; for (uint64_t k = 0; k < cnt; k++) wr32(dst + k * 4, v32); }
        else { for (uint64_t k = 0; k < cnt; k++) wr64(dst + k * 8, val); }
        uint64_t last_t0 = (lim - 1) << sh;
        slots[pc->b[7]] = last_t0; slots[pc->b[6]] = base + last_t0;
        if (pc->b[5]) slots[pc->b[12]] = val;
        slots[pc->b[0]] = lim;
    } else {
        uint64_t t0 = idx << sh, ad = base + t0;
        slots[pc->b[7]] = t0; slots[pc->b[6]] = ad;
        if (pc->b[5]) slots[pc->b[12]] = val;
        if (esz == 1) mem[ad] = (uint8_t)val; else if (esz == 4) wr32(mem + ad, (uint32_t)val); else wr64(mem + ad, val);
        slots[pc->b[0]] = idx + 1;
    }
    NEXT2();
}

H_COLD static lean_object* h_memcpy_loop(H_ARGS) {
    uint64_t idx = slots[pc->b[0]], lim = slots[pc->b[1]], dbase = slots[pc->b[2]], sbase = slots[pc->b[3]];
    uint8_t esz = pc->b[4]; uint64_t doff = pc->b[5] ? slots[pc->b[8]] : 0; uint64_t sh = (esz == 8) ? 3 : 2;
    if (idx < lim && (!pc->b[5] || (uint32_t)doff + (lim - idx) <= 0x100000000ULL)) {
        uint64_t cnt = lim - idx, d_st = pc->b[5] ? (uint64_t)(uint32_t)(doff + idx) : idx;
        uint64_t dst_off = dbase + (d_st << sh), src_off = sbase + (idx << sh);
        if (dst_off + cnt * esz <= src_off || src_off + cnt * esz <= dst_off) memcpy(mem + dst_off, mem + src_off, cnt * esz);
        else { for (uint64_t k = 0; k < cnt; k++) { if (esz == 4) wr32(mem + dst_off + k * 4, rd32(mem + src_off + k * 4)); else wr64(mem + dst_off + k * 8, rd64(mem + src_off + k * 8)); } }
        uint64_t last_i = lim - 1, last_di = pc->b[5] ? (uint64_t)(uint32_t)(doff + last_i) : last_i, last_t0 = last_di << sh;
        slots[pc->b[12]] = last_t0; slots[pc->b[6]] = dbase + last_t0; slots[pc->b[7]] = sbase + (last_i << sh);
        slots[pc->b[13]] = (esz == 4) ? (uint64_t)rd32(mem + sbase + (last_i << sh)) : rd64(mem + sbase + (last_i << sh));
        slots[pc->b[0]] = pc->b[14] ? (uint32_t)lim : lim;
    } else {
        do {
            uint64_t di = pc->b[5] ? (uint64_t)(uint32_t)(doff + idx) : idx, t0 = di << sh;
            uint64_t dad = dbase + t0, sad = sbase + (idx << sh);
            slots[pc->b[12]] = t0; slots[pc->b[6]] = dad; slots[pc->b[7]] = sad;
            uint64_t v = (esz == 4) ? (uint64_t)rd32(mem + sad) : rd64(mem + sad);
            slots[pc->b[13]] = v;
            if (esz == 4) wr32(mem + dad, (uint32_t)v); else wr64(mem + dad, v);
            idx = pc->b[14] ? (uint32_t)(idx + 1) : (idx + 1);
        } while (idx < lim);
        slots[pc->b[0]] = idx;
    }
    NEXT2();
}

H_COLD static lean_object* h_memcpy4_loop(H_ARGS) {
    uint64_t di = slots[pc->b[0]], si = slots[pc->b[1]], lim = slots[pc->b[2]];
    uint64_t d0 = slots[pc->b[3]], s0 = slots[pc->b[4]], d1 = slots[pc->b[5]], s1 = slots[pc->b[6]];
    uint64_t d2 = slots[pc->b[7]], s2 = slots[pc->b[8]], d3 = slots[pc->b[9]], s3 = slots[pc->b[10]];
    uint64_t cnt = (si < lim) ? (lim - si) : 0;
    int fast_ok = (cnt > 0 && (uint64_t)(uint32_t)di + cnt <= 0x100000000ULL);
    if (fast_ok) {
        uint64_t db[4] = { d0 + (di << 2), d1 + (di << 3), d2 + (di << 3), d3 + (di << 3) };
        uint64_t sb[4] = { s0 + (si << 2), s1 + (si << 3), s2 + (si << 3), s3 + (si << 3) };
        uint64_t ln[4] = { cnt * 4, cnt * 8, cnt * 8, cnt * 8 };
        for (int a = 0; a < 4 && fast_ok; a++)
            for (int b = 0; b < 4 && fast_ok; b++) {
                if (a != b && !(db[a] + ln[a] <= sb[b] || sb[b] + ln[b] <= db[a])) fast_ok = 0;
                if (a < b  && !(db[a] + ln[a] <= db[b] || db[b] + ln[b] <= db[a])) fast_ok = 0;
            }
    }
    if (fast_ok) {
        memmove(mem + d0 + (di << 2), mem + s0 + (si << 2), cnt * 4);
        memmove(mem + d1 + (di << 3), mem + s1 + (si << 3), cnt * 8);
        memmove(mem + d2 + (di << 3), mem + s2 + (si << 3), cnt * 8);
        memmove(mem + d3 + (di << 3), mem + s3 + (si << 3), cnt * 8);
        slots[pc->b[0]] = (uint32_t)(di + cnt); slots[pc->b[1]] = (uint32_t)lim;
    } else {
        do {
            wr32(mem + d0 + (di << 2), rd32(mem + s0 + (si << 2)));
            wr64(mem + d1 + (di << 3), rd64(mem + s1 + (si << 3)));
            wr64(mem + d2 + (di << 3), rd64(mem + s2 + (si << 3)));
            wr64(mem + d3 + (di << 3), rd64(mem + s3 + (si << 3)));
            di = (uint32_t)(di + 1); si = (uint32_t)(si + 1);
        } while (si < lim);
        slots[pc->b[0]] = di; slots[pc->b[1]] = si;
    }
    NEXT2();
}

H_COLD static lean_object* h_limb_shl1_loop(H_ARGS) {
    uint64_t idx = slots[pc->b[0]], lim = slots[pc->b[1]], base = slots[pc->b[2]], carry = slots[pc->b[3]];
    do { uint64_t ad = base + (idx << 3), x = rd64(mem + ad); wr64(mem + ad, (x << 1) | carry); carry = x >> 63; idx++; } while (idx < lim);
    slots[pc->b[0]] = idx; slots[pc->b[3]] = carry; NEXT1();
}
H_COLD static lean_object* h_limb_subb_loop(H_ARGS) {
    uint64_t idx = slots[pc->b[0]], lim = slots[pc->b[1]], abase = slots[pc->b[2]], bbase = slots[pc->b[3]], borrow = slots[pc->b[4]] != 0;
    do {
        uint64_t va = rd64(mem + abase + (idx << 3)), vb = rd64(mem + bbase + (idx << 3));
        uint64_t bout = (va < vb) | ((va == vb) & borrow);
        wr64(mem + abase + (idx << 3), va - vb - borrow); borrow = bout; idx++;
    } while (idx < lim);
    slots[pc->b[0]] = idx; slots[pc->b[4]] = borrow; NEXT1();
}
H_COLD static lean_object* h_limb_addc_cond_loop(H_ARGS) {
    uint64_t idx = slots[pc->b[0]], lim = slots[pc->b[1]], abase = slots[pc->b[2]], alen = slots[pc->b[3]];
    uint64_t bbase = slots[pc->b[4]], blen = slots[pc->b[5]], obase = slots[pc->b[6]], carry = slots[pc->b[7]] != 0;
    do {
        uint64_t va = (idx < alen) ? rd64(mem + abase + (idx << 3)) : 0;
        uint64_t vb = (idx < blen) ? rd64(mem + bbase + (idx << 3)) : 0;
        uint64_t s1 = va + vb, s2 = s1 + carry;
        carry = (s1 < va) | (s2 < s1); wr64(mem + obase + (idx << 3), s2); idx++;
    } while (idx < lim);
    slots[pc->b[0]] = idx; slots[pc->b[7]] = carry; NEXT1();
}
H_COLD static lean_object* h_limb_addmul1_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], lim = slots[pc->b[1]], bbase = slots[pc->b[2]], obase = slots[pc->b[3]];
    uint64_t ioff = slots[pc->b[4]], ai = slots[pc->b[5]], carry = slots[pc->b[6]];
    do {
        uint64_t bj = rd64(mem + bbase + (j << 3)), oaddr = obase + ((ioff + j) << 3), ov = rd64(mem + oaddr);
        unsigned __int128 sum = (unsigned __int128)ai * (unsigned __int128)bj + (unsigned __int128)ov + (unsigned __int128)carry;
        wr64(mem + oaddr, (uint64_t)sum); carry = (uint64_t)(sum >> 64); j++;
    } while (j < lim);
    slots[pc->b[0]] = j; slots[pc->b[6]] = carry; NEXT1();
}
H_COLD static lean_object* h_scan_u64_and_nz(H_ARGS) {
    uint64_t i = slots[pc->b[0]], lim = slots[pc->b[1]], base = slots[pc->b[2]], mask = slots[pc->b[3]];
    const uint8_t *p = mem + base;
    do {
        uint64_t v = rd64(p + (i << 3)) & mask;
        if (v != 0) { slots[pc->b[0]] = i; slots[pc->b[4]] = v; JUMP_REL(p_i32(pc->b + 8)); }
        i = (uint32_t)(i + 1);
    } while (i < lim);
    slots[pc->b[0]] = i; slots[pc->b[4]] = 0; NEXT2();
}
H_COLD static lean_object* h_scan_u8_ws(H_ARGS) {
    uint64_t p = slots[pc->b[0]], end = slots[pc->b[1]], last_c = slots[pc->b[2]], last_p1 = slots[pc->b[3]];
    while (p != end) {
        uint8_t c = mem[p]; last_c = (uint64_t)c; last_p1 = p + 1;
        if (c == 0x20 || (uint8_t)(c - 9) < 5) { p++; continue; }
        slots[pc->b[0]] = p; slots[pc->b[2]] = last_c; slots[pc->b[3]] = last_p1; JUMP_REL(p_i32(pc->b + 12));
    }
    slots[pc->b[0]] = p; slots[pc->b[2]] = last_c; slots[pc->b[3]] = last_p1; JUMP_REL(p_i32(pc->b + 8));
}
H_COLD static lean_object* h_scan_u8_dec(H_ARGS) {
    uint64_t p = slots[pc->b[0]], end = slots[pc->b[1]], val = slots[pc->b[2]], lim = (uint64_t)p_u32(pc->b + 8);
    for (;;) {
        uint8_t c = mem[p]; uint64_t d = (uint64_t)c - 0x30ULL;
        if (d >= 10ULL) { slots[pc->b[0]] = p; slots[pc->b[2]] = val; slots[pc->b[3]] = (uint64_t)c; slots[pc->b[4]] = d; JUMP_REL(p_i32(pc->b + 12)); }
        val = val * 10ULL + d;
        if (val >= lim) { slots[pc->b[0]] = p; slots[pc->b[2]] = val; slots[pc->b[3]] = (uint64_t)c; slots[pc->b[4]] = d; JUMP_REL(p_i32(pc->b + 16)); }
        p++;
        if (p == end) { slots[pc->b[0]] = p; slots[pc->b[2]] = val; slots[pc->b[3]] = (uint64_t)c; slots[pc->b[4]] = d; JUMP_REL(p_i32(pc->b + 20)); }
    }
}

/* ===== 6 VERIFIED STDLIB KERNEL COLD HANDLERS (.text.vm_cold) ===== */
#define K8_JMP(o) do { K8_RELOAD(slots); JUMP_REL(o); } while (0)
static inline int v6_trip(uint64_t i0, uint64_t lim, int incl, int i32, int rot, uint64_t *n, uint64_t *end) {
  uint64_t mx = i32 ? 0xffffffffULL : ~0ULL, eff;
  if (incl) { if (lim >= mx) return 0; eff = lim + 1; }
  else { if (i32 && lim > mx) return 0; eff = lim; }
  if (rot) {
    if (i0 >= mx) return 0;
    uint64_t i1 = i0 + 1;
    if (i1 < eff) { *n = eff - i0; *end = eff; } else { *n = 1; *end = i1; }
  } else {
    if (i0 < eff) { *n = eff - i0; *end = eff; } else { *n = 0; *end = i0; }
  }
  return 1;
}
static inline int v6_arange(uint64_t sz, uint8_t sh, uint64_t i0, uint64_t n, uint64_t b, uint64_t o, uint64_t d, int ho, int o32, uint64_t *st) {
  uint64_t e0, eE;
  if (ho) {
    if (o > ~0ULL - i0) return 0;
    e0 = o + i0; if (n > ~0ULL - e0) return 0; eE = e0 + n;
    if (o32 && eE > 0x100000000ULL) return 0;
  } else { if (n > ~0ULL - i0) return 0; e0 = i0; eE = i0 + n; }
  if (b > sz || d > sz - b) return 0;
  uint64_t bd = b + d;
  if (eE > ((sz - bd) >> sh)) return 0;
  *st = bd + (e0 << sh); return 1;
}
static inline int v6_disj(uint64_t a, uint64_t al, uint64_t b, uint64_t bl) { return (a + al <= b) || (b + bl <= a); }
static inline int v6_einv(const V6InvExpr *e, const uint64_t *sl, const uint8_t *mem, uint64_t sz, uint64_t *out) {
  uint64_t v = 0;
  if (e->leaf_kind == 0) v = sl[e->leaf_slot];
  else if (e->leaf_kind == 1) v = e->leaf_imm;
  else if (e->leaf_kind == 5) {
    uint64_t p = sl[e->leaf_slot], d = e->leaf_imm;
    if (p > sz || d > sz - p || 8ULL > sz - (p + d)) return 0;
    v = rd64(mem + p + d);
  } else return 0;
  for (uint8_t i = 0; i < e->n_steps; i++) {
    uint8_t op = e->steps[i].op; uint64_t im = e->steps[i].imm, mk = e->steps[i].mask;
    if (op == 2) v = (v * im) & mk; else if (op == 3) v = (v - im) & mk; else if (op == 4) v = (v + im) & mk;
  }
  *out = v; return 1;
}
static inline int v6_eba(const V6BitAddr *a, const uint64_t *sl, const uint8_t *mem, uint64_t sz, uint8_t sh, uint64_t i0, uint64_t n, uint64_t *st) {
  uint64_t b = 0, o = 0;
  if (!v6_einv(&a->base, sl, mem, sz, &b)) return 0;
  if (a->has_off && !v6_einv(&a->off, sl, mem, sz, &o)) return 0;
  return v6_arange(sz, sh, i0, n, b, o, a->disp, a->has_off, a->off32, st);
}
static inline int v6_idj(const V6InvExpr *e, const uint64_t *sl, uint64_t d, uint64_t dl) {
  return e->leaf_kind != 5 || v6_disj(d, dl, sl[e->leaf_slot] + e->leaf_imm, 8);
}
static inline int v6_bdj(const V6BitAddr *a, const uint64_t *sl, uint64_t d, uint64_t dl) {
  return v6_idj(&a->base, sl, d, dl) && (!a->has_off || v6_idj(&a->off, sl, d, dl));
}

H_COLD static lean_object* h_k_mem(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, i0 = slots[k->s0], n = 0, iE = 0;
  uint64_t lim = (k->flags & 32) ? k->u0 : slots[k->s2];
  int i32 = (k->flags >> 1) & 1;
  if (!v6_trip(i0, lim, k->flags & 1, i32, (k->flags >> 2) & 1, &n, &iE)) { NEXT2(); }
  if (n == 0) { K8_JMP(p_i32(pc->b + 8)); }
  uint64_t di0 = (k->flags & 8) ? slots[k->s1] : i0;
  if ((k->flags & 8) && (i32 ? (di0 > 0xffffffffULL || n > 0xffffffffULL - di0) : (n > ~0ULL - di0))) { NEXT2(); }
  uint8_t sh = (k->width == 2) ? 3 : ((k->width == 1) ? 2 : 0);
  uint64_t dst = 0, blen = n << sh, doff = (k->flags & 64) ? slots[k->s5] : 0;
  if (!v6_arange(sz, sh, di0, n, slots[k->s4], doff, k->u3, (k->flags >> 6) & 1, (k->flags >> 7) & 1, &dst)) { NEXT2(); }
  if (k->kind == 2) {
    uint64_t src = 0, soff = (k->flags2 & 1) ? slots[k->s7] : 0;
    if (!v6_arange(sz, sh, i0, n, slots[k->s6], soff, k->u2, k->flags2 & 1, (k->flags2 >> 1) & 1, &src)) { NEXT2(); }
    if (dst != src && !v6_disj(dst, blen, src, blen)) { NEXT2(); }
    if (dst != src) memcpy(mem + dst, mem + src, (size_t)blen);
  } else {
    uint64_t v = (k->kind == 0) ? k->u2 : slots[k->s6];
    uint64_t mk = (k->width == 2) ? ~0ULL : ((k->width == 1) ? 0xffffffffULL : 0xffULL);
    if ((v & mk) == 0) memset(mem + dst, 0, (size_t)blen);
    else if (k->width == 0) memset(mem + dst, (int)(v & 0xff), (size_t)blen);
    else if (k->width == 1) {
      uint32_t v32 = (uint32_t)v; uint64_t v64 = (uint64_t)v32 | ((uint64_t)v32 << 32);
      uint8_t *d = mem + dst; uint64_t q = 0;
      for (; q + 1 < n; q += 2) wr64(d + q * 4, v64);
      if (q < n) wr32(d + q * 4, v32);
    } else { uint8_t *d = mem + dst; for (uint64_t q = 0; q < n; q++) wr64(d + q * 8, v); }
  }
  slots[k->s0] = iE;
  if (k->flags & 8) slots[k->s1] = di0 + n;
  if (k->flags & 16) slots[k->s3] = k->u1;
  K8_JMP(p_i32(pc->b + 8));
}

H_COLD static lean_object* h_k_limb_add(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, i = slots[k->s0], lim = slots[k->s1];
  uint64_t ab = slots[k->s2], al = (k->flags & 1) ? slots[k->s3] : 0;
  uint64_t bb = slots[k->s4], bl = (k->flags & 2) ? slots[k->s5] : 0, ob = slots[k->s6], c = slots[k->s7] != 0;
  int ca = k->flags & 1, cb = (k->flags >> 1) & 1;
  if (i == ~0ULL) { NEXT2(); }
  uint64_t a0 = ab + (i << 3), b0 = bb + (i << 3), o0 = ob + (i << 3), i1 = i + 1;
  if (o0 > sz || sz - o0 < 8 || ((!ca || i < al) && (a0 > sz || sz - a0 < 8)) || ((!cb || i < bl) && (b0 > sz || sz - b0 < 8))) { NEXT2(); }
  if (i1 < lim) {
    uint64_t hA = ca ? (al < lim ? al : lim) : lim, hB = cb ? (bl < lim ? bl : lim) : lim;
    if (ob > sz || lim > ((sz - ob) >> 3) || (i1 < hA && (ab > sz || hA > ((sz - ab) >> 3))) || (i1 < hB && (bb > sz || hB > ((sz - bb) >> 3)))) { NEXT2(); }
  }
  do {
    uint64_t va = (!ca || i < al) ? rd64(mem + ab + (i << 3)) : 0, vb = (!cb || i < bl) ? rd64(mem + bb + (i << 3)) : 0;
    uint64_t s1 = va + vb, s2 = s1 + c;
    c = (s1 < va) | (s2 < s1); wr64(mem + ob + (i << 3), s2); i++;
  } while (i < lim);
  slots[k->s0] = i; slots[k->s7] = c; K8_JMP(p_i32(pc->b + 8));
}

H_COLD static lean_object* h_k_scan_in(H_ARGS) {
  const uint8_t *pb = pc->b; uint64_t sz = (uint64_t)ctx->mem_len;
  uint8_t s0 = pb[0], s1 = pb[1], s2 = pb[2], s3 = pb[3], s4 = pb[4], knd = pb[5], fl = pb[6];
  if (knd == 0) {
    uint64_t i = slots[s0], lim = slots[s1], base = slots[s2], mk = slots[s3];
    if ((fl & 1) ? (i >= 0xffffffffULL || lim > 0xffffffffULL) : (i == ~0ULL)) { NEXT2(); }
    uint64_t a0 = base + (i << 3);
    if (a0 > sz || sz - a0 < 8 || (i + 1 < lim && (base > sz || lim > ((sz - base) >> 3)))) { NEXT2(); }
    const uint8_t *p = mem + base;
    do {
      uint64_t v = rd64(p + (i << 3)) & mk;
      if (v != 0) { slots[s0] = i; slots[s4] = v; K8_JMP(p_i32(pb + 8)); }
      i++;
    } while (i < lim);
    slots[s0] = i; slots[s4] = 0; K8_JMP(p_i32(pb + 12));
  } else {
    uint64_t p = slots[s0], end = slots[s1];
    if (p > end || end > sz) { NEXT2(); }
    if (p == end) { K8_JMP(p_i32(pb + 8)); }
    while (p < end) {
      uint8_t c = mem[p];
      if (c == 0x20 || (uint8_t)(c - 9) < 5) { p++; continue; }
      slots[s0] = p; if (fl & 1) slots[s2] = c; if (fl & 2) slots[s3] = p + 1;
      K8_JMP(p_i32(pb + 12));
    }
    slots[s0] = p; if (fl & 1) slots[s2] = mem[p - 1]; if (fl & 2) slots[s3] = p;
    K8_JMP(p_i32(pb + 8));
  }
}
H_COLD static lean_object* h_k_scan_dec(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, p = slots[k->s0], end = slots[k->s1], val = slots[k->s2], lim = k->u0;
  if (((k->flags & 1) ? (p >= end) : (p > end)) || end > sz) { NEXT2(); }
  if (p == end) { K8_JMP(p_i32(pc->b + 16)); }
  while (p < end) {
    uint8_t c = mem[p]; uint64_t d = (uint64_t)c - 48ULL;
    if (d >= 10ULL) { slots[k->s0] = p; slots[k->s2] = val; slots[k->s3] = c; slots[k->s4] = d; K8_JMP(p_i32(pc->b + 8)); }
    val = val * 10ULL + d;
    if (val >= lim) { slots[k->s0] = p; slots[k->s2] = val; slots[k->s3] = c; slots[k->s4] = d; K8_JMP(p_i32(pc->b + 12)); }
    p++;
  }
  uint8_t lc = mem[p - 1];
  slots[k->s0] = p; slots[k->s2] = val; slots[k->s3] = lc; slots[k->s4] = (uint64_t)lc - 48ULL;
  K8_JMP(p_i32(pc->b + 16));
}

H_COLD static lean_object* h_k_leb128(H_ARGS) {
  const uint8_t *pb = pc->b;
  uint8_t s0 = pb[0], s1 = pb[1], s2 = pb[2], s3 = pb[3], fl = pb[4], msh = pb[5];
  uint64_t sz = (uint64_t)ctx->mem_len, ptr = slots[s0], end = slots[s1], acc = slots[s2], sh = slots[s3];
  int cge = fl & 1, rot = (fl >> 1) & 1, sx = (fl >> 2) & 1;
  if (__builtin_expect(msh > 70 || sh > 0xfffffffffffffff8ULL, 0)) { NEXT2(); }
  if (!rot && (cge ? (end <= ptr) : (ptr == end))) { K8_JMP(p_i32(pb + 12)); }
  if (__builtin_expect(ptr >= sz, 0)) { NEXT2(); }
  uint8_t b0 = mem[ptr]; uint64_t p1 = ptr + 1, a1 = acc | (((uint64_t)(b0 & 0x7f)) << (sh & 63));
  if (__builtin_expect((b0 & 0x80) == 0, 1)) {
    if (__builtin_expect(sx && (b0 & 0x40), 0)) { sh += 7; if (sh < 64) a1 |= (~0ULL) << (sh & 63); }
    slots[s0] = p1; slots[s2] = a1; slots[s3] = sh; K8_JMP(p_i32(pb + 8));
  }
  sh += 7;
  if (__builtin_expect(sh >= msh, 0)) { slots[s0] = p1; slots[s2] = a1; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
  if (__builtin_expect((cge ? (p1 < end) : (p1 != end)) && p1 < sz, 1)) {
    uint8_t b1 = mem[p1]; uint64_t p2 = p1 + 1, a2 = a1 | (((uint64_t)(b1 & 0x7f)) << (sh & 63));
    if (__builtin_expect((b1 & 0x80) == 0, 1)) {
      if (__builtin_expect(sx && (b1 & 0x40), 0)) { sh += 7; if (sh < 64) a2 |= (~0ULL) << (sh & 63); }
      slots[s0] = p2; slots[s2] = a2; slots[s3] = sh; K8_JMP(p_i32(pb + 8));
    }
    sh += 7;
    if (sh >= msh) { slots[s0] = p2; slots[s2] = a2; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
    ptr = p2; acc = a2;
  } else { ptr = p1; acc = a1; }
  for (int rem = 9; rem > 0; rem--) {
    if (cge ? (end <= ptr) : (ptr == end)) { slots[s0] = ptr; slots[s2] = acc; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
    if (__builtin_expect(ptr >= sz, 0)) { NEXT2(); }
    uint8_t b = mem[ptr++]; acc |= (((uint64_t)(b & 0x7f)) << (sh & 63));
    if ((b & 0x80) == 0) {
      if (sx && (b & 0x40)) { sh += 7; if (sh < 64) acc |= (~0ULL) << (sh & 63); }
      slots[s0] = ptr; slots[s2] = acc; slots[s3] = sh; K8_JMP(p_i32(pb + 8));
    }
    sh += 7; if (sh >= msh) { slots[s0] = ptr; slots[s2] = acc; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
  }
  NEXT2();
}

#define V6_BU(sz_, rd_, wr_, OP, MV) for (uint64_t q = 0; q < n; q++) wr_(dp + q * (sz_), rd_(sp + q * (sz_)) OP (MV))
#define V6_BB(sz_, rd_, wr_, OP) for (uint64_t q = 0; q < n; q++) wr_(dp + q * (sz_), rd_(sa + q * (sz_)) OP rd_(sb + q * (sz_)))
#define V6_SC(sz_, rd_, COND) for (uint64_t q = 0; q < n; q++) { uint64_t v = (uint64_t)rd_(p + q * (sz_)); if (COND) { slots[k->s0] = i0 + q; K8_JMP(p_i32(pc->b + 12)); } }

H_COLD static lean_object* h_k_membit(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  const V6BitExtra *bx = k->bx; if (!bx) { NEXT2(); }
  uint64_t sz = (uint64_t)ctx->mem_len, i0 = slots[k->s0], n = 0, iE = 0;
  uint64_t lim = (k->flags & 2) ? k->u0 : slots[k->s1];
  if (!v6_trip(i0, lim, (k->flags >> 2) & 1, (k->flags >> 3) & 1, (k->flags >> 4) & 1, &n, &iE)) { NEXT2(); }
  if (n == 0) { slots[k->s0] = i0; K8_JMP(p_i32(pc->b + 8)); }
  uint8_t sh = (k->width == 2) ? 3 : ((k->width == 1) ? 2 : 0), op = k->op_sub;
  uint64_t blen = n << sh, dst = 0, s0 = 0;
  if (k->kind == 3) {
    uint64_t arg = 0;
    if (!v6_eba(&bx->ba_src0, slots, mem, sz, sh, i0, n, &s0) || !v6_einv(&bx->inv_arg, slots, mem, sz, &arg)) { NEXT2(); }
    const uint8_t *p = mem + s0;
    if (k->width == 2) {
      if (op == 0) { V6_SC(8, rd64, (v & arg) != 0); } else if (op == 1) { V6_SC(8, rd64, (v & arg) == 0); }
      else if (op == 2) { V6_SC(8, rd64, v == arg); } else { V6_SC(8, rd64, v != arg); }
    } else {
      if (op == 0) { V6_SC(4, rd32, (v & arg) != 0); } else if (op == 1) { V6_SC(4, rd32, (v & arg) == 0); }
      else if (op == 2) { V6_SC(4, rd32, v == arg); } else { V6_SC(4, rd32, v != arg); }
    }
    slots[k->s0] = iE; K8_JMP(p_i32(pc->b + 8));
  }
  if (!(k->flags & 1) || !v6_eba(&bx->ba_dst, slots, mem, sz, sh, i0, n, &dst) ||
      !v6_eba(&bx->ba_src0, slots, mem, sz, sh, i0, n, &s0) ||
      !v6_bdj(&bx->ba_dst, slots, dst, blen) || !v6_bdj(&bx->ba_src0, slots, dst, blen)) { NEXT2(); }
  if (k->kind == 0) {
    if (dst != s0 && !v6_disj(dst, blen, s0, blen)) { NEXT2(); }
    if (dst != s0) memcpy(mem + dst, mem + s0, (size_t)blen);
  } else if (k->kind == 1) {
    uint64_t mv = 0;
    if (!v6_einv(&bx->inv_arg, slots, mem, sz, &mv) || !v6_idj(&bx->inv_arg, slots, dst, blen)) { NEXT2(); }
    uint8_t *dp = mem + dst; const uint8_t *sp = mem + s0;
    if (k->width == 2) { if (op == 0) V6_BU(8, rd64, wr64, &, mv); else if (op == 1) V6_BU(8, rd64, wr64, |, mv); else V6_BU(8, rd64, wr64, ^, mv); }
    else { uint32_t m32 = (uint32_t)mv; if (op == 0) V6_BU(4, rd32, wr32, &, m32); else if (op == 1) V6_BU(4, rd32, wr32, |, m32); else V6_BU(4, rd32, wr32, ^, m32); }
  } else {
    uint64_t s1 = 0;
    if (!v6_eba(&bx->ba_src1, slots, mem, sz, sh, i0, n, &s1) || !v6_bdj(&bx->ba_src1, slots, dst, blen)) { NEXT2(); }
    uint8_t *dp = mem + dst; const uint8_t *sa = mem + s0, *sb = mem + s1;
    if (k->width == 2) { if (op == 0) V6_BB(8, rd64, wr64, &); else if (op == 1) V6_BB(8, rd64, wr64, |); else V6_BB(8, rd64, wr64, ^); }
    else { if (op == 0) V6_BB(4, rd32, wr32, &); else if (op == 1) V6_BB(4, rd32, wr32, |); else V6_BB(4, rd32, wr32, ^); }
  }
  slots[k->s0] = iE; K8_JMP(p_i32(pc->b + 8));
}
#undef V6_BU
#undef V6_BB
#undef V6_SC

static inline uint64_t v6_gcd64(uint64_t u, uint64_t v) {
  if (!u) return v; if (!v) return u;
  int sh = __builtin_ctzll(u | v); u >>= __builtin_ctzll(u);
  do { v >>= __builtin_ctzll(v); if (u > v) { uint64_t t = u; u = v; v = t; } v -= u; } while (v);
  return u << sh;
}
static int v6_dec_nat(const uint8_t *mem, uint64_t sz, uint64_t w, uint64_t *lp, size_t *no, uint64_t *sc) {
  if (w & 1ULL) { uint64_t v = w >> 1; *sc = v; *lp = 0; *no = v ? 1 : 0; return 1; }
  if (!w || (w & 7ULL) || w > sz || sz - w < 16ULL) return 0;
  uint64_t h = rd64(mem + w), mw = rd64(mem + w + 8), n = mw >> 32;
  if ((h >> 56) != 250ULL || ((h >> 48) & 0xffULL) || (h & 0x80000000ULL) || n != (mw & 0xffffffffULL) || n < 1 || n > 0x01fffffdULL) return 0;
  uint64_t pl = w + 16ULL, nb = n << 3;
  if (pl > sz || nb > sz - pl) return 0;
  uint64_t top = rd64(mem + pl + ((n - 1) << 3));
  if (!top || (n == 1 && top < 0x8000000000000000ULL)) return 0;
  *lp = pl; *no = (size_t)n; *sc = top; return 1;
}
static size_t v6_ltrim(const uint64_t *a, size_t n) { while (n && !a[n - 1]) n--; return n; }
static int v6_lcmp(const uint64_t *a, size_t na, const uint64_t *b, size_t nb) {
  if (na != nb) return na < nb ? -1 : 1;
  for (size_t i = na; i > 0; i--) if (a[i - 1] != b[i - 1]) return a[i - 1] < b[i - 1] ? -1 : 1;
  return 0;
}
static size_t v6_lctz(const uint64_t *a, size_t n) {
  for (size_t i = 0; i < n; i++) if (a[i]) return i * 64 + (size_t)__builtin_ctzll(a[i]);
  return n * 64;
}
static size_t v6_lrsh(uint64_t *a, size_t n, size_t bits) {
  size_t w = bits >> 6, b = bits & 63; if (w >= n) return 0;
  size_t nn = n - w;
  if (!b) memmove(a, a + w, nn * 8);
  else { for (size_t i = 0; i + 1 < nn; i++) a[i] = (a[i + w] >> b) | (a[i + w + 1] << (64 - b)); a[nn - 1] = a[n - 1] >> b; }
  return v6_ltrim(a, nn);
}
static size_t v6_lsub(uint64_t *a, size_t na, const uint64_t *b, size_t nb) {
  uint64_t bw = 0;
  for (size_t i = 0; i < na; i++) { uint64_t av = a[i], bv = i < nb ? b[i] : 0, nb2 = (av < bv) | ((av == bv) & bw); a[i] = av - bv - bw; bw = nb2; }
  return v6_ltrim(a, na);
}
static size_t v6_llsh(uint64_t *a, size_t n, size_t bits) {
  if (!n || !bits) return n;
  size_t w = bits >> 6, b = bits & 63;
  if (!b) { memmove(a + w, a, n * 8); memset(a, 0, w * 8); return n + w; }
  a[n + w] = a[n - 1] >> (64 - b);
  for (size_t i = n; i > 0; i--) a[i - 1 + w] = (a[i - 1] << b) | (i > 1 ? (a[i - 2] >> (64 - b)) : 0);
  memset(a, 0, w * 8); return v6_ltrim(a, n + w + 1);
}
static size_t v6_gcd_limbs(uint64_t *u, size_t nu, uint64_t *v, size_t nv, uint64_t *out) {
  nu = v6_ltrim(u, nu); nv = v6_ltrim(v, nv);
  if (!nu) { memcpy(out, v, nv * 8); return nv; }
  if (!nv) { memcpy(out, u, nu * 8); return nu; }
  size_t ku = v6_lctz(u, nu), kv = v6_lctz(v, nv), k = ku < kv ? ku : kv;
  nu = v6_lrsh(u, nu, ku); nv = v6_lrsh(v, nv, kv);
  while (nu > 1 || nv > 1) {
    int c = v6_lcmp(u, nu, v, nv); if (!c) break;
    if (c > 0) { uint64_t *tp = u; u = v; v = tp; size_t tn = nu; nu = nv; nv = tn; }
    nv = v6_lsub(v, nv, u, nu); if (!nv) break;
    nv = v6_lrsh(v, nv, v6_lctz(v, nv));
  }
  size_t ng = (nu == 1 && nv == 1) ? ((out[0] = v6_gcd64(u[0], v[0])) ? 1 : 0) : (memcpy(out, u, nu * 8), nu);
  return v6_llsh(out, ng, k);
}
static int v6_alloc_mpz(uint8_t *mem, uint64_t sz, uint64_t rt, const uint64_t *g, size_t tg, uint64_t *res) {
  uint64_t nU = (uint64_t)tg, szB = 16ULL + (nU << 3), cls = szB >> 3;
  uint64_t fl = (cls < 64ULL) ? rd64(mem + rt + 33024ULL + (cls << 3)) : rd64(mem + rt + 33536ULL);
  uint64_t cur = rd64(mem + rt + 33552ULL), end_ = rd64(mem + rt + 33560ULL);
  if (nU > 0x01fffffdULL || fl || !cur || (cur & 7ULL) || cur > end_ || szB > end_ - cur ||
      end_ >= 0x1000000000000ULL || !v6_disj(cur, szB, rt, 33688ULL) || cur > sz || szB > sz - cur) return 0;
  uint64_t lv = rd64(mem + rt + 33624ULL) + 1ULL, pk = rd64(mem + rt + 33632ULL);
  wr64(mem + rt + 33552ULL, cur + szB);
  wr64(mem + rt + 33608ULL, rd64(mem + rt + 33608ULL) + 1ULL);
  wr64(mem + rt + 33664ULL, rd64(mem + rt + 33664ULL) + szB);
  wr64(mem + rt + 33624ULL, lv); if (pk < lv) wr64(mem + rt + 33632ULL, lv);
  uint64_t cs = (szB < 65536ULL) ? szB : 0ULL;
  wr64(mem + cur, 1ULL | (cs << 32) | (250ULL << 56));
  wr64(mem + cur + 8, nU | (nU << 32));
  memcpy(mem + cur + 16, g, tg * 8); *res = cur; return 1;
}

H_COLD static lean_object* h_k_natgcd(H_ARGS) {
  if (__builtin_expect(ctx->cur_ret_count != 1, 0)) { NEXT2(); }
  uint64_t sz = (uint64_t)ctx->mem_len, rt = slots[0], pa = 0, pb = 0, sa = 0, sb = 0, res = 1;
  size_t na = 0, nb = 0;
  if (!v6_dec_nat(mem, sz, slots[1], &pa, &na, &sa) || !v6_dec_nat(mem, sz, slots[2], &pb, &nb, &sb)) { NEXT2(); }
  if (na || nb) {
    size_t need = !na ? nb : (!nb ? na : 4 * (na > nb ? na : nb));
    if (!rt || (rt & 7ULL) || rt > sz || sz - rt < 33688ULL) { NEXT2(); }
    uint64_t scr = rd64(mem + rt + 33672ULL), scap = rd64(mem + rt + 33680ULL);
    if (!scr || (scr & 7ULL) || scap < (uint64_t)need || scap >= 0x10000000ULL || scr > sz || (scap << 3) > sz - scr) { NEXT2(); }
    if (na <= 1 && nb <= 1) {
      uint64_t g = v6_gcd64(na ? (pa ? rd64(mem + pa) : sa) : 0, nb ? (pb ? rd64(mem + pb) : sb) : 0);
      if (g < 0x8000000000000000ULL) res = (g << 1) | 1ULL;
      else if (!v6_alloc_mpz(mem, sz, rt, &g, 1, &res)) { NEXT2(); }
    } else {
      size_t m = (na > nb ? na : nb) + 2;
      uint64_t *buf = (uint64_t *)calloc(m * 3, sizeof(uint64_t));
      if (!buf) { NEXT2(); }
      uint64_t *u = buf, *v = buf + m, *g = buf + m * 2;
      if (na) { if (pa) memcpy(u, mem + pa, na * 8); else u[0] = sa; }
      if (nb) { if (pb) memcpy(v, mem + pb, nb * 8); else v[0] = sb; }
      size_t tg = v6_gcd_limbs(u, na, v, nb, g);
      int ok = 1;
      if (!tg) res = 1ULL;
      else if (tg == 1 && g[0] < 0x8000000000000000ULL) res = (g[0] << 1) | 1ULL;
      else ok = v6_alloc_mpz(mem, sz, rt, g, tg, &res);
      free(buf); if (!ok) { NEXT2(); }
    }
  }
  if (__builtin_expect(csp == ctx->cstack_base, 0)) { slots[0] = res; return build_ret_pair_cold(ctx, slots, 0, 1); }
  csp--; uint64_t *cs = csp->caller_slots; cs[csp->ret_base] = res;
  ctx->cur_ret_count = csp->caller_ret_count; K8_RELOAD(cs); TAIL_CALL(csp->ret_pc, cs);
}

/* ===== WAVE-5 VERIFIED STDLIB KERNEL COLD HANDLERS (.text.vm_cold, 0B hot L1i) ===== */
H_COLD static lean_object* h_k_scan_v2(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len;
  if (k->kind == 3) {
    uint64_t p = slots[k->s0], end = slots[k->s1];
    if (p >= end || end > sz) { NEXT2(); }
    while (p < end) {
      uint8_t c = mem[p];
      if (c == 0x20 || (uint8_t)(c - 9) < 5) { p++; continue; }
      slots[k->s0] = p; if (k->flags & 1) slots[k->s2] = c; K8_JMP(p_i32(pc->b + 12));
    }
    slots[k->s0] = p; if (k->flags & 1) slots[k->s2] = mem[p - 1]; K8_JMP(p_i32(pc->b + 8));
  } else if (k->kind == 4) {
    uint64_t i = slots[k->s0], lim = slots[k->s1], base = slots[k->s2], tgt = slots[k->s3], acc = slots[k->s4];
    int i32 = k->flags & 1;
    if (i32 ? (i >= 0xffffffffULL || lim > 0xffffffffULL) : (i == ~0ULL)) { NEXT2(); }
    uint64_t a0 = base + (i << 2);
    if (a0 > sz || sz - a0 < 4 || (i + 1 < lim && (base > sz || lim > ((sz - base) >> 2)))) { NEXT2(); }
    if ((uint64_t)rd32(mem + a0) == tgt) acc |= 1ULL;
    i++;
    if (i < lim) {
      if (acc & 1ULL) i = lim;
      else {
        const uint8_t *p = mem + base;
        for (; i < lim; i++) if ((uint64_t)rd32(p + (i << 2)) == tgt) { acc |= 1ULL; i = lim; break; }
      }
    }
    slots[k->s0] = i; slots[k->s4] = acc; K8_JMP(p_i32(pc->b + 8));
  } else {
    uint64_t i = slots[k->s0], lim = slots[k->s1], base = slots[k->s2], tgt = slots[k->s3], mk = k->u0;
    uint8_t sh = k->width & 63; int i32 = k->flags & 1, rot = (k->flags >> 1) & 1;
    if (rot) {
      if (i32 ? (i >= 0xffffffffULL || lim > 0xffffffffULL) : (i == ~0ULL)) { NEXT2(); }
      uint64_t a0 = base + (i << 2);
      if (a0 > sz || sz - a0 < 4 || (i + 1 < lim && (base > sz || lim > ((sz - base) >> 2)))) { NEXT2(); }
      if ((((uint64_t)rd32(mem + a0) << sh) & mk) == tgt) { slots[k->s0] = i; K8_JMP(p_i32(pc->b + 8)); }
      i++;
    } else {
      if ((i32 && lim > 0xffffffffULL) || (i < lim && (base > sz || lim > ((sz - base) >> 2)))) { NEXT2(); }
    }
    if (i < lim) {
      const uint8_t *p = mem + base;
      for (; i < lim; i++) if ((((uint64_t)rd32(p + (i << 2)) << sh) & mk) == tgt) { slots[k->s0] = i; K8_JMP(p_i32(pc->b + 8)); }
    }
    slots[k->s0] = i; K8_JMP(p_i32(pc->b + 12));
  }
}

H_COLD static lean_object* h_k_ind_scan(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len;
  if (k->kind == 0) {
    uint64_t i = slots[k->s0], lim = slots[k->s1], arr = slots[k->s2], tbl = slots[k->s3];
    uint64_t off = (k->flags & 2) ? slots[k->s5] : 0, imm = k->u0;
    uint8_t cmp = k->op_sub; int i32 = k->flags & 1, has_off = (k->flags >> 1) & 1, has_val = (k->flags >> 2) & 1;
    for (;;) {
      uint64_t idx = has_off ? (off + i) : i, a4 = arr + (idx << 2);
      if (__builtin_expect(a4 > sz || sz - a4 < 4, 0)) { NEXT2(); }
      uint64_t cand = (uint64_t)rd32(mem + a4), a1 = tbl + cand;
      if (__builtin_expect(a1 >= sz, 0)) { NEXT2(); }
      uint64_t v = (uint64_t)mem[a1];
      int hit = (cmp == 0) ? (v != imm) : (cmp == 1) ? (v == imm) : (cmp == 2) ? ((v & 0x80ULL) == 0) : ((v - 1ULL) < 0x7fULL);
      if (hit) {
        slots[k->s0] = i; slots[k->s4] = cand; if (has_val) slots[k->s6] = v;
        K8_JMP(p_i32(pc->b + 8));
      }
      if (__builtin_expect(i32 ? (i >= 0xffffffffULL) : (i == ~0ULL), 0)) { NEXT2(); }
      i++;
      if (i >= lim) {
        slots[k->s0] = i; slots[k->s4] = cand; if (has_val) slots[k->s6] = v;
        K8_JMP(p_i32(pc->b + 12));
      }
    }
  } else if (k->kind == 1) {
    uint64_t p = slots[k->s0], vb = slots[k->s1], lit32 = slots[k->s2];
    int has_u = k->flags & 1; uint64_t u = has_u ? slots[k->s8] : 0;
    for (int fuel = 65536; fuel > 0; fuel--) {
      int64_t lit_s = (int64_t)(int32_t)(uint32_t)lit32;
      uint64_t lit = (uint64_t)lit_s, sign = (uint64_t)(lit_s >> 63);
      uint64_t idx = vb + ((lit ^ sign) - sign);
      if (__builtin_expect(idx >= sz, 0)) { NEXT2(); }
      int64_t sval = (int64_t)(int8_t)mem[idx];
      uint64_t vo = (((uint64_t)sval) ^ sign) - sign, p1 = p + 4ULL;
      if ((int64_t)vo < 0) {
        if (has_u) {
          uint64_t nl = 0ULL - lit;
          if (u == nl) {
            slots[k->s2] = nl; slots[k->s3] = lit; slots[k->s4] = sign;
            slots[k->s5] = idx; slots[k->s7] = vo; slots[k->s0] = p1; slots[k->s2] = nl;
            K8_JMP(p_i32(pc->b + 16));
          }
        }
        if (__builtin_expect(p1 > sz || sz - p1 < 4, 0)) { NEXT2(); }
        uint64_t nxt = (uint64_t)rd32(mem + p1);
        if (nxt != 0) { p = p1; lit32 = nxt; continue; }
        slots[k->s2] = 0; slots[k->s3] = lit; slots[k->s4] = sign;
        slots[k->s5] = idx; slots[k->s7] = vo; slots[k->s0] = p1; slots[k->s2] = 0;
        K8_JMP(p_i32(pc->b + 12));
      } else {
        slots[k->s2] = lit32; slots[k->s3] = lit; slots[k->s4] = sign;
        slots[k->s5] = idx; slots[k->s7] = vo; slots[k->s0] = p1;
        K8_JMP(p_i32(pc->b + 8));
      }
    }
    NEXT2();
  } else if (k->kind == 2) {
    uint64_t p0 = slots[k->s0], pEnd = slots[k->s1], vb = slots[k->s2];
    if (p0 >= pEnd || pEnd > sz || ((pEnd - p0) & 3ULL)) { NEXT2(); }
    for (uint64_t q = p0; q < pEnd; q += 4ULL) {
      int64_t lit_s = (int64_t)(int32_t)rd32(mem + q);
      uint64_t lit = (uint64_t)lit_s, sign = (uint64_t)(lit_s >> 63), pa = vb + ((lit ^ sign) - sign);
      if (__builtin_expect(pa >= sz || (pa >= p0 && pa < pEnd), 0)) { NEXT2(); }
    }
    for (uint64_t q = p0; q < pEnd; q += 4ULL) {
      int64_t lit_s = (int64_t)(int32_t)rd32(mem + q);
      uint64_t lit = (uint64_t)lit_s, sign = (uint64_t)(lit_s >> 63);
      mem[vb + ((lit ^ sign) - sign)] = 0;
    }
    slots[k->s0] = pEnd; K8_JMP(p_i32(pc->b + 8));
  } else if (k->kind == 3) {
    uint64_t i = slots[k->s0], lim = slots[k->s1], b1 = slots[k->s2], o1 = slots[k->s3];
    uint64_t bnd = slots[k->s4], b2 = slots[k->s5], o2 = slots[k->s6], acc = slots[k->s7];
    uint64_t imm = k->u0, mk = k->u1;
    for (;;) {
      uint64_t a1 = b1 + ((o1 + i) << 2);
      if (__builtin_expect(a1 > sz || sz - a1 < 4, 0)) { NEXT2(); }
      uint64_t c = (uint64_t)rd32(mem + a1);
      int hit = (c < bnd);
      if (hit) {
        uint64_t a2 = b2 + ((o2 + c) << 2);
        if (__builtin_expect(a2 > sz || sz - a2 < 4, 0)) { NEXT2(); }
        if ((uint64_t)rd32(mem + a2) == imm) acc = (acc + 1ULL) & mk;
      }
      if (__builtin_expect(i == ~0ULL, 0)) { NEXT2(); }
      i++;
      if (i >= lim) {
        slots[k->s0] = i; slots[k->s7] = acc;
        K8_JMP(p_i32(pc->b + (hit ? 12 : 8)));
      }
    }
  } else {
    uint64_t w = slots[k->s0], prev = slots[k->s1], vis = slots[k->s2], lnk = slots[k->s3], tbl = slots[k->s4];
    int top = k->flags & 1, has_sk = (k->flags >> 4) & 1;
    uint64_t sk = has_sk ? slots[k->s12] : 0, mk = k->u0, imm = k->u1, sent = k->u2;
    for (int fuel = 65536; fuel > 0; fuel--) {
      if (top && w == sent) {
        slots[k->s0] = w; slots[k->s1] = prev; slots[k->s2] = vis;
        K8_JMP(p_i32(pc->b + 12));
      }
      uint64_t wp0 = (w << 1) & 0xffffffffULL, p0 = lnk + (wp0 << 2);
      if (__builtin_expect(p0 > sz || sz - p0 < 4, 0)) { NEXT2(); }
      uint64_t nxt = (uint64_t)rd32(mem + p0);
      uint64_t wp1 = (wp0 + 1ULL) & 0xffffffffULL, p1 = lnk + (wp1 << 2);
      if (__builtin_expect(p1 > sz || sz - p1 < 4, 0)) { NEXT2(); }
      uint64_t wb = (uint64_t)rd32(mem + p1), vis1 = vis + 1ULL, bv = wb & mk;
      if (has_sk) {
        if (bv == sk) {
          slots[k->s0] = w; slots[k->s1] = prev; slots[k->s2] = vis1;
          slots[k->s5] = nxt; slots[k->s6] = wb; slots[k->s7] = p0; slots[k->s8] = p1;
          K8_JMP(p_i32(pc->b + 8));
        }
        uint64_t pv = tbl + bv;
        if (__builtin_expect(pv >= sz, 0)) { NEXT2(); }
        uint64_t bvv = (uint64_t)mem[pv];
        if (bvv != imm) {
          slots[k->s0] = w; slots[k->s1] = prev; slots[k->s2] = vis1;
          slots[k->s5] = nxt; slots[k->s6] = wb; slots[k->s7] = p0; slots[k->s8] = p1;
          K8_JMP(p_i32(pc->b + 8));
        }
        prev = w; w = nxt; vis = vis1;
      } else {
        uint64_t pv = tbl + bv;
        if (__builtin_expect(pv >= sz, 0)) { NEXT2(); }
        uint64_t bvv = (uint64_t)mem[pv];
        if (bvv == imm) {
          if (nxt == sent) {
            slots[k->s0] = w; slots[k->s1] = prev; slots[k->s2] = vis1;
            slots[k->s5] = nxt; slots[k->s6] = wb; slots[k->s7] = p0; slots[k->s8] = p1;
            if (k->flags & 2) slots[k->s9] = bv; if (k->flags & 4) slots[k->s10] = pv; if (k->flags & 8) slots[k->s11] = bvv;
            K8_JMP(p_i32(pc->b + 12));
          }
          prev = w; w = nxt; vis = vis1;
        } else {
          slots[k->s0] = w; slots[k->s1] = prev; slots[k->s2] = vis1;
          slots[k->s5] = nxt; slots[k->s6] = wb; slots[k->s7] = p0; slots[k->s8] = p1;
          if (k->flags & 2) slots[k->s9] = bv; if (k->flags & 4) slots[k->s10] = pv; if (k->flags & 8) slots[k->s11] = bvv;
          K8_JMP(p_i32(pc->b + 8));
        }
      }
    }
    NEXT2();
  }
}

H_COLD static lean_object* h_k_sort_shift(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, j = slots[k->s0], base = slots[k->s1];
  uint64_t val = slots[k->s2], key = slots[k->s3]; uint8_t sh = k->width & 63;
  if (j == 0 || j >= 0x1fffffffffffffffULL || base > sz || (j + 1ULL) > ((sz - base) >> 3)) { NEXT2(); }
  uint8_t *p = mem + base;
  for (;;) {
    wr64(p + (j << 3), val);
    j--;
    if (j == 0) break;
    uint64_t v = rd64(p + ((j - 1ULL) << 3));
    if (key < (v >> sh)) { val = v; continue; }
    break;
  }
  slots[k->s0] = j; K8_JMP(p_i32(pc->b + 8));
}

static inline uint64_t v6_f64_msb64(uint64_t x) { return x ? (uint64_t)(63 - __builtin_clzll(x)) : 0ULL; }
static inline uint64_t v6_f64_round_pack(uint64_t exp, uint64_t sig55) {
  if (!sig55) return 0ULL;
  if (sig55 >= 72057594037927936ULL) {
    uint64_t sh = v6_f64_msb64(sig55) - 55ULL;
    uint64_t sticky = (sig55 & ((1ULL << sh) - 1ULL)) ? 1ULL : 0ULL;
    exp += sh; sig55 = (sig55 >> sh) | sticky;
  } else if (sig55 < 36028797018963968ULL && exp >= 2ULL) {
    uint64_t need = 55ULL - v6_f64_msb64(sig55), e1 = exp - 1ULL;
    uint64_t sh = (need < e1) ? need : e1;
    exp -= sh; sig55 <<= sh;
  }
  if (exp == 1ULL && sig55 < 36028797018963968ULL) {
    uint64_t rem = sig55 & 7ULL, m = sig55 >> 3;
    if (rem >= 5ULL || (rem == 4ULL && (m & 1ULL))) {
      uint64_t m1 = m + 1ULL; return (m1 == 4503599627370496ULL) ? 4503599627370496ULL : m1;
    }
    return m;
  }
  if (exp >= 2047ULL) return 9218868437227405312ULL;
  uint64_t rem = sig55 & 7ULL, m = sig55 >> 3;
  if (rem >= 5ULL || (rem == 4ULL && (m & 1ULL))) {
    uint64_t m1 = m + 1ULL;
    if (m1 >= 9007199254740992ULL) {
      uint64_t exp2 = exp + 1ULL;
      return (exp2 >= 2047ULL) ? 9218868437227405312ULL : ((exp2 << 52) | ((m1 >> 1) & 4503599627370495ULL));
    }
    return (exp << 52) | (m1 & 4503599627370495ULL);
  }
  return (exp << 52) | (m & 4503599627370495ULL);
}
static inline uint64_t v6_f64_add_slow(uint64_t a, uint64_t b) {
  if (!a) return b; if (!b) return a;
  uint64_t aa = (a < b) ? b : a, bb = (a < b) ? a : b, ea = aa >> 52;
  if (ea >= 2047ULL) return aa;
  uint64_t ma = (ea == 0) ? ((aa & 4503599627370495ULL) << 3) : (((aa & 4503599627370495ULL) | 4503599627370496ULL) << 3);
  uint64_t mb = (bb & 4503599627370495ULL) << 3, dea = ea ? ea : 1ULL, sh = dea - 1ULL;
  if (sh >= 57ULL) return aa;
  uint64_t sb = (sh == 0) ? mb : ((mb >> sh) | ((mb & ((1ULL << sh) - 1ULL)) ? 1ULL : 0ULL));
  uint64_t sum = ma + sb;
  if (ea == 0) return (sum >= 36028797018963968ULL) ? v6_f64_round_pack(1ULL, sum) : (sum >> 3);
  return v6_f64_round_pack(dea, sum);
}
static inline uint64_t v6_f64_add(uint64_t a, uint64_t b) {
  uint64_t aa = (b <= a) ? a : b, bb = (b <= a) ? b : a, ea = aa >> 52, eb = bb >> 52;
  if (eb == 0 || ea >= 2047ULL) return v6_f64_add_slow(aa, bb);
  uint64_t sh = ea - eb; if (sh >= 57ULL) return aa;
  uint64_t ma = ((aa & 4503599627370495ULL) | 4503599627370496ULL) << 3;
  uint64_t mb = ((bb & 4503599627370495ULL) | 4503599627370496ULL) << 3;
  uint64_t sum = ma + ((mb >> sh) | ((mb & ((1ULL << sh) - 1ULL)) ? 1ULL : 0ULL)), exp = ea;
  if (sum >= 72057594037927936ULL) { sum = (sum >> 1) | (sum & 1ULL); exp++; }
  uint64_t m = sum >> 3;
  m += (((sum & 7ULL) + (m & 1ULL)) >= 5ULL) ? 1ULL : 0ULL;
  uint64_t ov = (m >= 9007199254740992ULL) ? 1ULL : 0ULL;
  m >>= ov; exp += ov;
  return (exp >= 2047ULL) ? 9218868437227405312ULL : ((exp << 52) | (m & 4503599627370495ULL));
}
static inline uint64_t v6_f64_mul(uint64_t a, uint64_t b) {
  if (!a || !b) return 0ULL;
  uint64_t ea = a >> 52, eb = b >> 52;
  if (ea >= 2047ULL || eb >= 2047ULL) return 9218868437227405312ULL;
  uint64_t ma = ea ? ((a & 4503599627370495ULL) | 4503599627370496ULL) : (a & 4503599627370495ULL);
  uint64_t mb = eb ? ((b & 4503599627370495ULL) | 4503599627370496ULL) : (b & 4503599627370495ULL);
  uint64_t expBias = (ea ? ea : 1ULL) + (eb ? eb : 1ULL);
  if (!ea) { uint64_t sh = 52ULL - v6_f64_msb64(ma); if (expBias <= sh) return 0ULL; ma <<= sh; expBias -= sh; }
  if (!eb) { uint64_t sh = 52ULL - v6_f64_msb64(mb); if (expBias <= sh) return 0ULL; mb <<= sh; expBias -= sh; }
  uint64_t aHi = ma >> 26, aLo = ma & 67108863ULL, bHi = mb >> 26, bLo = mb & 67108863ULL;
  uint64_t p00 = aLo * bLo, p01 = aLo * bHi, p10 = aHi * bLo, p11 = aHi * bHi;
  uint64_t mid = (p01 + p10) + (p00 >> 26);
  uint64_t st = ((p00 & 67108863ULL) || (mid & 8388607ULL)) ? 1ULL : 0ULL;
  uint64_t sig55 = ((p11 << 3) + (mid >> 23)) | st;
  if (sig55 >= 72057594037927936ULL) { expBias++; sig55 = (sig55 >> 1) | (sig55 & 1ULL); }
  if (expBias < 1024ULL) {
    uint64_t sh = 1024ULL - expBias; if (sh >= 57ULL) return 0ULL;
    return v6_f64_round_pack(1ULL, (sig55 >> sh) | ((sig55 & ((1ULL << sh) - 1ULL)) ? 1ULL : 0ULL));
  }
  uint64_t exp = expBias - 1023ULL; if (exp >= 2047ULL) return 9218868437227405312ULL;
  uint64_t m = sig55 >> 3;
  m += (((sig55 & 7ULL) + (m & 1ULL)) >= 5ULL) ? 1ULL : 0ULL;
  uint64_t ov = (m >= 9007199254740992ULL) ? 1ULL : 0ULL;
  m >>= ov; exp += ov;
  return (exp >= 2047ULL) ? 9218868437227405312ULL : ((exp << 52) | (m & 4503599627370495ULL));
}

H_COLD static lean_object* h_k_float64(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  if (__builtin_expect(ctx->cur_ret_count != 1, 0)) { NEXT2(); }
  uint64_t res = (k->kind == 0) ? v6_f64_add(slots[0], slots[1]) : v6_f64_mul(slots[0], slots[1]);
  if (__builtin_expect(csp == ctx->cstack_base, 0)) { slots[0] = res; return build_ret_pair_cold(ctx, slots, 0, 1); }
  csp--; uint64_t *cs = csp->caller_slots; cs[csp->ret_base] = res;
  ctx->cur_ret_count = csp->caller_ret_count; K8_RELOAD(cs); TAIL_CALL(csp->ret_pc, cs);
}

static Handler v6_emit_std_ins(const V6StdKernel *kd, uint8_t *b) {
  uint8_t rs = kd->real_subop;
  if (rs == 3) {
    b[0]=(uint8_t)kd->s0; b[1]=(uint8_t)kd->s1; b[2]=(uint8_t)kd->s2; b[3]=(uint8_t)kd->s3;
    b[4]=kd->flags; b[5]=(kd->u0 > 70ULL) ? 255 : (uint8_t)kd->u0; return h_k_leb128;
  }
  if (rs == 2 && kd->kind < 2) {
    b[0]=(uint8_t)kd->s0; b[1]=(uint8_t)kd->s1; b[2]=(uint8_t)kd->s2; b[3]=(uint8_t)kd->s3;
    b[4]=(uint8_t)kd->s4; b[5]=kd->kind; b[6]=kd->flags; return h_k_scan_in;
  }
  put_u64(b, (uint64_t)(uintptr_t)kd);
  if (rs == 2 && kd->kind >= 3) return h_k_scan_v2;
  static const Handler t[9] = { h_k_mem, h_k_limb_add, h_k_scan_dec, h_k_leb128, h_k_membit, h_k_natgcd, h_k_ind_scan, h_k_sort_shift, h_k_float64 };
  return (rs < 9) ? t[rs] : NULL;
}
#undef K8_JMP
"""
